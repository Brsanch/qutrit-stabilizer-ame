/*
 * Exact bitset-accelerated Y_2A + BX exhaustive solver for pure [[n, k, 5]]_3 (u = 6, m = 5).
 *
 * For a fixed canonical LC representative G0 (r_T x 2t) and canonical Y[0] orbit rep:
 *   1. Exhaustively enumerates ALL 4-tuples (Y[1] < Y[2] < Y[3] < Y[4]) in F_3^{2t}/G0 satisfying:
 *        - Full S_6 x (Aut(G0) x {-I}) canonicality (orbit_min_img >= rep_id on all Y[b] and Y[j]-Y[i])
 *        - Stab(Y[0]) canonicality on Y[1] (optional toggle for independent cross-check!)
 *        - Exact u=6, d=5 pigeonhole theorem (all 6 columns of AX pairwise distinct)
 *        - ALL D0 = G0^perp dual-word coset-weight constraints (wt(w_T) + coset_wt(U) >= req_wt)
 *      using 64-bit bitset intersections (35 x uint64_t = 2240 bits).
 *   2. For EVERY surviving Y matrix, exhaustively checks ALL 3^9 = 19,683 BX matrices (BX[0][1] = 0
 *      via exact 3x local-Clifford shear) against ALL weight <= 4 dual words with w_Z|_U != 0
 *      (wt_t = 0, 1, 2 — complete one-shot w_X|_U elimination; paper Appendix A).
 *   3. Outputs exact counts (n_y2a, n_bx_pass_wt0, n_bx_pass_wt1, n_sat) and any SAT witness.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_CANDS 2240
#define NWORDS 35 /* 35 * 64 = 2240 >= 2187 */
#define MAX_W 1200
#define MAX_CHK 2048

typedef struct {
    uint64_t w[NWORDS];
} Bitset;

static inline int bs_any(const Bitset *b, int nw) {
    for (int k = 0; k < nw; k++) if (b->w[k]) return 1;
    return 0;
}
static inline int bs_count(const Bitset *b, int nw) {
    int c = 0;
    for (int k = 0; k < nw; k++) c += __builtin_popcountll(b->w[k]);
    return c;
}
static inline void bs_and(Bitset *dst, const Bitset *a, const Bitset *b, int nw) {
    for (int k = 0; k < nw; k++) dst->w[k] = a->w[k] & b->w[k];
}
static inline void bs_andnot_inplace(Bitset *dst, const Bitset *sub, int nw) {
    for (int k = 0; k < nw; k++) dst->w[k] &= ~sub->w[k];
}

/* Data for one orbit (loaded from Python via ctypes!) */
typedef struct {
    int t;          /* n - 6 (3 for [[9,1,5]], 5 for [[11,2,5]]) */
    int r_T;        /* n - k - 6 (2 for [[9,1,5]], 3 for [[11,2,5]]) */
    int M;          /* number of unary-valid candidates */
    int nw;         /* (M + 63) / 64 */
    int W;          /* number of constraining D0 words */
    int n_y1;       /* number of allowed Y[1] positions */
    const int *y1_pos;           /* [n_y1] */
    const uint64_t *pair_ok;     /* [M * NWORDS] bitset of j > i compatible with i */
    const uint64_t *stab_ge;     /* [n_y1 * NWORDS] bitset of j with stab_min[j] >= cands[y1] */
    const uint8_t *S_mat;        /* [M * W] values in {0, 1, 2} */
    const uint8_t *s0_vec;       /* [W] */
    const uint8_t *d0_maxeq;     /* [W] */
    const uint64_t *forb_val;    /* [W * 3 * NWORDS] bitset of cands with S_mat[c, w] == v */
    /* Full Y and AX and G0 data for exact BX checking */
    const uint8_t *Y0_full;      /* [2*t] */
    const uint8_t *cand_Y_full;  /* [M * 2*t] */
    const uint8_t *X0;           /* [r_T * t] */
    const uint8_t *Z0;           /* [r_T * t] */
    const uint8_t *AX0;          /* [r_T] */
    const uint8_t *cand_AX;      /* [M * r_T] */
} OrbitData;

/* Precomputed projective w_Z|_U of weight 2, 3, 4 with sum == 0 mod 3 on u = 6 */
typedef struct {
    int sz;
    int cols[4];
    int wz[6];
    int n_f[3];        /* number of F-sets for wt_t = 0, 1, 2 (f_sz = 4, 3, 2) */
    int f_has5[3][15]; /* whether coord 5 is in F_set */
    int f_nrem[3][15]; /* number of rem_b in {0..4} \ F_set */
    int f_rem[3][15][4];
} WzU;

static WzU g_wzu[128];
static int g_nwzu = 0;

static void init_wzu(void) {
    if (g_nwzu > 0) return;
    int u = 6, m = 5;
    for (int sz = 2; sz <= 4; sz++) {
        int c[4];
        /* combinations of size sz from 0..5 */
        for (int a = 0; a < u; a++) {
            c[0] = a;
            for (int b = a + 1; b < u; b++) {
                c[1] = b;
                if (sz == 2) {
                    /* wz = (1, 2) */
                    WzU *z = &g_wzu[g_nwzu++];
                    z->sz = 2; z->cols[0] = a; z->cols[1] = b;
                    memset(z->wz, 0, sizeof(z->wz));
                    z->wz[a] = 1; z->wz[b] = 2;
                } else {
                    for (int c2 = b + 1; c2 < u; c2++) {
                        c[2] = c2;
                        if (sz == 3) {
                            /* rest in {1,2}^2 with 1 + r1 + r2 == 0 mod 3 -> only (1,1) */
                            WzU *z = &g_wzu[g_nwzu++];
                            z->sz = 3; z->cols[0] = a; z->cols[1] = b; z->cols[2] = c2;
                            memset(z->wz, 0, sizeof(z->wz));
                            z->wz[a] = 1; z->wz[b] = 1; z->wz[c2] = 1;
                        } else {
                            for (int c3 = c2 + 1; c3 < u; c3++) {
                                c[3] = c3;
                                /* 1 + r1 + r2 + r3 == 0 mod 3, r_i in {1,2} */
                                for (int r1 = 1; r1 <= 2; r1++)
                                for (int r2 = 1; r2 <= 2; r2++)
                                for (int r3 = 1; r3 <= 2; r3++) {
                                    if ((1 + r1 + r2 + r3) % 3 != 0) continue;
                                    WzU *z = &g_wzu[g_nwzu++];
                                    z->sz = 4;
                                    z->cols[0] = a; z->cols[1] = b; z->cols[2] = c2; z->cols[3] = c3;
                                    memset(z->wz, 0, sizeof(z->wz));
                                    z->wz[a] = 1; z->wz[b] = r1; z->wz[c2] = r2; z->wz[c3] = r3;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    /* Precompute F-sets for each WzU and wt_t in {0, 1, 2} (f_sz = 4 - wt_t) */
    for (int wi = 0; wi < g_nwzu; wi++) {
        WzU *z = &g_wzu[wi];
        int in_sz[6] = {0};
        for (int k = 0; k < z->sz; k++) in_sz[z->cols[k]] = 1;
        int other[6], no = 0;
        for (int i = 0; i < u; i++) if (!in_sz[i]) other[no++] = i;
        for (int wt_t = 0; wt_t <= 2; wt_t++) {
            z->n_f[wt_t] = 0;
            int f_sz = 4 - wt_t;
            if (wt_t > 4 - z->sz) continue;
            int ex = f_sz - z->sz;
            if (ex == 0) {
                int fi = z->n_f[wt_t]++;
                z->f_has5[wt_t][fi] = in_sz[5];
                int nr = 0;
                for (int b = 0; b < m; b++) if (!in_sz[b]) z->f_rem[wt_t][fi][nr++] = b;
                z->f_nrem[wt_t][fi] = nr;
            } else if (ex == 1) {
                for (int i1 = 0; i1 < no; i1++) {
                    int in_f[6]; memcpy(in_f, in_sz, sizeof(in_f));
                    in_f[other[i1]] = 1;
                    int fi = z->n_f[wt_t]++;
                    z->f_has5[wt_t][fi] = in_f[5];
                    int nr = 0;
                    for (int b = 0; b < m; b++) if (!in_f[b]) z->f_rem[wt_t][fi][nr++] = b;
                    z->f_nrem[wt_t][fi] = nr;
                }
            } else if (ex == 2) {
                for (int i1 = 0; i1 < no; i1++)
                for (int i2 = i1 + 1; i2 < no; i2++) {
                    int in_f[6]; memcpy(in_f, in_sz, sizeof(in_f));
                    in_f[other[i1]] = 1; in_f[other[i2]] = 1;
                    int fi = z->n_f[wt_t]++;
                    z->f_has5[wt_t][fi] = in_f[5];
                    int nr = 0;
                    for (int b = 0; b < m; b++) if (!in_f[b]) z->f_rem[wt_t][fi][nr++] = b;
                    z->f_nrem[wt_t][fi] = nr;
                }
            }
        }
    }
}

static const int NZ_X[8] = {0, 0, 1, 1, 1, 2, 2, 2};
static const int NZ_Z[8] = {1, 2, 0, 1, 2, 0, 1, 2};

/* Check if ANY BX (with BX[0][1] = 0) satisfies all wt_t=0,1,2 dual constraints for fixed Y[0..4]! */
static int check_bx_for_Y(
    const OrbitData *od,
    const uint8_t *Y_rows[5],
    const uint8_t *AX_cols[5],
    uint8_t out_BX[5][5],
    uint64_t *cnt_wt0_pass,
    uint64_t *cnt_wt1_pass
) {
    int t = od->t, r_T = od->r_T;
    /* Symplectic inner products <Y[b], Y[bp]> mod 3 -> BX[bp][b] = (BX[b][bp] + symp[b][bp]) % 3 */
    uint8_t symp[5][5];
    for (int b = 0; b < 5; b++) {
        symp[b][b] = 0;
        for (int bp = b + 1; bp < 5; bp++) {
            int s = 0;
            for (int j = 0; j < t; j++) {
                s += (int)Y_rows[b][j] * (int)Y_rows[bp][t + j] - (int)Y_rows[b][t + j] * (int)Y_rows[bp][j];
            }
            s = ((s % 3) + 3) % 3;
            symp[b][bp] = (uint8_t)s;
            symp[bp][b] = (uint8_t)((3 - s) % 3);
        }
    }

    /* Pre-filter active (wi, w_T) pairs that commute with Block 1 (AX)!
     * Because Y is FIXED, Block 1 commutation is a CONSTANT boolean for every (wi, w_T)!
     * Only ~1/3^{r_T} = 1/27 of all (wi, w_T) pairs survive Block 1!!
     */
    typedef struct {
        uint8_t wi;
        uint8_t wt_t;
        uint8_t y_dot[5];
    } ActiveCheck;

    /* Max active checks: wt_t=0 (<=80), wt_t=1 (<=1400), wt_t=2 (<=1035 on u=6) < MAX_CHK */
    ActiveCheck checks[3][MAX_CHK];
    int n_chk[3] = {0, 0, 0};

    /* Precompute ax_sum[wi][a] = sum_{i in cols, i<5} (-wz[i]) * AX[a][i] mod 3 */
    uint8_t ax_sum[128][4];
    for (int wi = 0; wi < g_nwzu; wi++) {
        const WzU *z = &g_wzu[wi];
        for (int a = 0; a < r_T; a++) {
            int s = 0;
            for (int k = 0; k < z->sz; k++) {
                int col = z->cols[k];
                if (col < 5) s += (3 - z->wz[col]) * (int)AX_cols[col][a];
            }
            ax_sum[wi][a] = (uint8_t)(s % 3);
        }
    }

    /* wt_t = 0 */
    for (int wi = 0; wi < g_nwzu; wi++) {
        int ok = 1;
        for (int a = 0; a < r_T; a++) if (ax_sum[wi][a] != 0) { ok = 0; break; }
        if (ok) {
            ActiveCheck *ac = &checks[0][n_chk[0]++];
            ac->wi = (uint8_t)wi; ac->wt_t = 0;
            memset(ac->y_dot, 0, 5);
        }
    }

    /* wt_t = 1 */
    for (int j = 0; j < t; j++) {
        for (int pi = 0; pi < 8; pi++) {
            int wx = NZ_X[pi], wz = NZ_Z[pi];
            uint8_t c_part[4];
            for (int a = 0; a < r_T; a++) {
                int v = wx * (int)od->Z0[a * t + j] - wz * (int)od->X0[a * t + j];
                c_part[a] = (uint8_t)(((v % 3) + 3) % 3);
            }
            uint8_t yd[5];
            for (int b = 0; b < 5; b++) {
                int v = wx * (int)Y_rows[b][t + j] - wz * (int)Y_rows[b][j];
                yd[b] = (uint8_t)(((v % 3) + 3) % 3);
            }
            for (int wi = 0; wi < g_nwzu; wi++) {
                if (g_wzu[wi].sz > 3) continue;
                int ok = 1;
                for (int a = 0; a < r_T; a++) if ((c_part[a] + ax_sum[wi][a]) % 3 != 0) { ok = 0; break; }
                if (ok) {
                    if (n_chk[1] >= MAX_CHK) abort();
                    ActiveCheck *ac = &checks[1][n_chk[1]++];
                    ac->wi = (uint8_t)wi; ac->wt_t = 1;
                    memcpy(ac->y_dot, yd, 5);
                }
            }
        }
    }

    /* Helper: test one ActiveCheck against a full BX[5][5] matrix; returns 1 if OK (no violator), 0 if violated */
    #define TEST_CHECK(ac_ptr, BX_mat) ({ \
        const WzU *_z = &g_wzu[(ac_ptr)->wi]; \
        int _wt = (ac_ptr)->wt_t; \
        uint8_t _R[5]; \
        for (int _b = 0; _b < 5; _b++) { \
            int _s = (ac_ptr)->y_dot[_b]; \
            for (int _k = 0; _k < _z->sz; _k++) { \
                int _col = _z->cols[_k]; \
                if (_col < 5 && _col != _b) _s += (3 - _z->wz[_col]) * (int)(BX_mat)[_b][_col]; \
            } \
            _R[_b] = (uint8_t)(_s % 3); \
        } \
        int _ok = 1; \
        int _nf = _z->n_f[_wt]; \
        for (int _fi = 0; _fi < _nf; _fi++) { \
            int _nr = _z->f_nrem[_wt][_fi]; \
            if (!_z->f_has5[_wt][_fi]) { \
                int _all0 = 1; \
                for (int _ri = 0; _ri < _nr; _ri++) if (_R[_z->f_rem[_wt][_fi][_ri]] != 0) { _all0 = 0; break; } \
                if (_all0) { _ok = 0; break; } \
            } else { \
                if (_nr <= 1) { _ok = 0; break; } \
                uint8_t _v0 = _R[_z->f_rem[_wt][_fi][0]]; \
                int _alleq = 1; \
                for (int _ri = 1; _ri < _nr; _ri++) if (_R[_z->f_rem[_wt][_fi][_ri]] != _v0) { _alleq = 0; break; } \
                if (_alleq) { _ok = 0; break; } \
            } \
        } \
        _ok; \
    })

    /* Partition checks[0] and checks[1] by max col < 5 appearing in S_Z:
     *   lvl 0: max_col_lt5 <= 0  (only touches BX[*][0] -> ready after b02, b03, b04!)
     *   lvl 1: max_col_lt5 == 1  (touches BX[*][0..1] -> ready after b12, b13, b14!)
     *   lvl 2: max_col_lt5 == 2  (touches BX[*][0..2] -> ready after b23, b24!)
     *   lvl 3: max_col_lt5 >= 3  (ready after b34!)
     * This is mathematically equivalent to checking all constraints at the leaves,
     * with zero approximation and massive early-loop pruning!
     */
    ActiveCheck *lvl_chk[4][2048];
    int n_lvl[4] = {0, 0, 0, 0};
    for (int wt = 0; wt <= 1; wt++) {
        for (int ci = 0; ci < n_chk[wt]; ci++) {
            const WzU *z = &g_wzu[checks[wt][ci].wi];
            int mc = -1;
            for (int k = 0; k < z->sz; k++) {
                if (z->cols[k] < 5 && z->cols[k] > mc) mc = z->cols[k];
            }
            int lv = (mc <= 0) ? 0 : (mc == 1 ? 1 : (mc == 2 ? 2 : 3));
            lvl_chk[lv][n_lvl[lv]++] = &checks[wt][ci];
        }
    }

    int wt2_built = 0;
    uint8_t BX[5][5];
    memset(BX, 0, sizeof(BX));
    BX[0][1] = 0;
    BX[1][0] = symp[0][1];

    /* Level 0: b02, b03, b04 (27 iters) */
    for (int b02 = 0; b02 < 3; b02++) { BX[0][2] = b02; BX[2][0] = (b02 + symp[0][2]) % 3;
    for (int b03 = 0; b03 < 3; b03++) { BX[0][3] = b03; BX[3][0] = (b03 + symp[0][3]) % 3;
    for (int b04 = 0; b04 < 3; b04++) { BX[0][4] = b04; BX[4][0] = (b04 + symp[0][4]) % 3;
        int ok0 = 1;
        for (int ci = 0; ci < n_lvl[0]; ci++) {
            if (!TEST_CHECK(lvl_chk[0][ci], BX)) { ok0 = 0; break; }
        }
        if (!ok0) continue;

        /* Level 1: b12, b13, b14 */
        for (int b12 = 0; b12 < 3; b12++) { BX[1][2] = b12; BX[2][1] = (b12 + symp[1][2]) % 3;
        for (int b13 = 0; b13 < 3; b13++) { BX[1][3] = b13; BX[3][1] = (b13 + symp[1][3]) % 3;
        for (int b14 = 0; b14 < 3; b14++) { BX[1][4] = b14; BX[4][1] = (b14 + symp[1][4]) % 3;
            int ok1 = 1;
            for (int ci = 0; ci < n_lvl[1]; ci++) {
                if (!TEST_CHECK(lvl_chk[1][ci], BX)) { ok1 = 0; break; }
            }
            if (!ok1) continue;

            /* Level 2: b23, b24 */
            for (int b23 = 0; b23 < 3; b23++) { BX[2][3] = b23; BX[3][2] = (b23 + symp[2][3]) % 3;
            for (int b24 = 0; b24 < 3; b24++) { BX[2][4] = b24; BX[4][2] = (b24 + symp[2][4]) % 3;
                int ok2 = 1;
                for (int ci = 0; ci < n_lvl[2]; ci++) {
                    if (!TEST_CHECK(lvl_chk[2][ci], BX)) { ok2 = 0; break; }
                }
                if (!ok2) continue;

                /* Level 3: b34 */
                for (int b34 = 0; b34 < 3; b34++) { BX[3][4] = b34; BX[4][3] = (b34 + symp[3][4]) % 3;
                    int ok3 = 1;
                    for (int ci = 0; ci < n_lvl[3]; ci++) {
                        if (!TEST_CHECK(lvl_chk[3][ci], BX)) { ok3 = 0; break; }
                    }
                    if (!ok3) continue;
                    (*cnt_wt1_pass)++;

                    /* Build wt_t = 2 checks lazily on first BX passing wt_t <= 1! */
                    if (!wt2_built) {
                        wt2_built = 1;
                        for (int j1 = 0; j1 < t; j1++)
                        for (int j2 = j1 + 1; j2 < t; j2++)
                        for (int p1 = 0; p1 < 8; p1++)
                        for (int p2 = 0; p2 < 8; p2++) {
                            int wx1 = NZ_X[p1], wz1 = NZ_Z[p1], wx2 = NZ_X[p2], wz2 = NZ_Z[p2];
                            uint8_t c_part[4];
                            for (int a = 0; a < r_T; a++) {
                                int v = wx1 * (int)od->Z0[a * t + j1] - wz1 * (int)od->X0[a * t + j1]
                                      + wx2 * (int)od->Z0[a * t + j2] - wz2 * (int)od->X0[a * t + j2];
                                c_part[a] = (uint8_t)(((v % 3) + 3) % 3);
                            }
                            for (int wi = 0; wi < g_nwzu; wi++) {
                                if (g_wzu[wi].sz != 2) continue;
                                int okb = 1;
                                for (int a = 0; a < r_T; a++) if ((c_part[a] + ax_sum[wi][a]) % 3 != 0) { okb = 0; break; }
                                if (okb) {
                                    if (n_chk[2] >= MAX_CHK) abort();
                                    ActiveCheck *ac = &checks[2][n_chk[2]++];
                                    ac->wi = (uint8_t)wi; ac->wt_t = 2;
                                    for (int b = 0; b < 5; b++) {
                                        int v = wx1 * (int)Y_rows[b][t + j1] - wz1 * (int)Y_rows[b][j1]
                                              + wx2 * (int)Y_rows[b][t + j2] - wz2 * (int)Y_rows[b][j2];
                                        ac->y_dot[b] = (uint8_t)(((v % 3) + 3) % 3);
                                    }
                                }
                            }
                        }
                    }
                    int ok_wt2 = 1;
                    for (int ci = 0; ci < n_chk[2]; ci++) {
                        if (!TEST_CHECK(&checks[2][ci], BX)) { ok_wt2 = 0; break; }
                    }
                    if (ok_wt2) {
                        memcpy(out_BX, BX, 25);
                        return 1; /* FOUND VALID PURE [[n, k, 5]]_3 CODE!! */
                    }
                }
            }}
        }}}
    }}}
    return 0;
}

/* Main entry point callable via ctypes */
int solve_u6_orbit_exact_c(
    int t, int r_T, int M, int W, int n_y1,
    const int *y1_pos,
    const uint64_t *pair_ok_raw,
    const uint64_t *stab_ge_raw,
    const uint8_t *S_mat,
    const uint8_t *s0_vec,
    const uint8_t *d0_maxeq,
    const uint64_t *forb_val_raw,
    const uint8_t *Y0_full,
    const uint8_t *cand_Y_full,
    const uint8_t *X0,
    const uint8_t *Z0,
    const uint8_t *AX0,
    const uint8_t *cand_AX,
    uint64_t *out_stats, /* [0]=n_y2a, [1]=n_wt0_pass, [2]=n_wt1_pass, [3]=found_sat */
    int *out_sol_idx,    /* [4] = (i1, i2, i3, i4) if found_sat */
    uint8_t *out_sol_bx  /* [25] if found_sat */
) {
    init_wzu();
    if (M > MAX_CANDS || W > MAX_W || r_T > 4 || t <= 0) abort();
    OrbitData od;
    od.t = t; od.r_T = r_T; od.M = M; od.nw = (M + 63) >> 6; od.W = W; od.n_y1 = n_y1;
    od.y1_pos = y1_pos; od.pair_ok = pair_ok_raw; od.stab_ge = stab_ge_raw;
    od.S_mat = S_mat; od.s0_vec = s0_vec; od.d0_maxeq = d0_maxeq; od.forb_val = forb_val_raw;
    od.Y0_full = Y0_full; od.cand_Y_full = cand_Y_full;
    od.X0 = X0; od.Z0 = Z0; od.AX0 = AX0; od.cand_AX = cand_AX;

    int nw = od.nw;
    uint64_t n_y2a = 0, cnt_wt0 = 0, cnt_wt1 = 0;
    uint8_t c0_1[MAX_W], c1_1[MAX_W], c2_1[MAX_W];
    uint8_t c0_2[MAX_W], c1_2[MAX_W], c2_2[MAX_W];
    uint8_t c0_3[MAX_W], c1_3[MAX_W], c2_3[MAX_W];

    for (int yi = 0; yi < n_y1; yi++) {
        int i1 = y1_pos[yi];
        const uint8_t *s1 = S_mat + (size_t)i1 * W;

        /* Base counts for (Y[5]=0, Y[0], Y[1]) and build filtered bitset b1 */
        Bitset b1;
        const Bitset *p1 = (const Bitset *)(pair_ok_raw + (size_t)i1 * NWORDS);
        const Bitset *sg = (const Bitset *)(stab_ge_raw + (size_t)yi * NWORDS);
        bs_and(&b1, p1, sg, nw);

        int dead = 0;
        for (int w = 0; w < W; w++) {
            uint8_t mx = d0_maxeq[w];
            uint8_t v0 = s0_vec[w], v1 = s1[w];
            uint8_t x0 = 1 + (v0 == 0) + (v1 == 0);
            uint8_t x1 = (v0 == 1) + (v1 == 1);
            uint8_t x2 = (v0 == 2) + (v1 == 2);
            if (x0 > mx || x1 > mx || x2 > mx) { dead = 1; break; }
            c0_1[w] = x0; c1_1[w] = x1; c2_1[w] = x2;
            if (x0 == mx) bs_andnot_inplace(&b1, (const Bitset *)(forb_val_raw + ((size_t)w * 3 + 0) * NWORDS), nw);
            if (x1 == mx) bs_andnot_inplace(&b1, (const Bitset *)(forb_val_raw + ((size_t)w * 3 + 1) * NWORDS), nw);
            if (x2 == mx) bs_andnot_inplace(&b1, (const Bitset *)(forb_val_raw + ((size_t)w * 3 + 2) * NWORDS), nw);
        }
        if (dead || bs_count(&b1, nw) < 3) continue;

        /* Iterate i2 in b1 */
        for (int k2 = 0; k2 < nw; k2++) {
            uint64_t m2 = b1.w[k2];
            while (m2) {
                int bit2 = __builtin_ctzll(m2);
                m2 &= m2 - 1;
                int i2 = (k2 << 6) + bit2;
                const uint8_t *s2 = S_mat + (size_t)i2 * W;
                Bitset b2;
                bs_and(&b2, &b1, (const Bitset *)(pair_ok_raw + (size_t)i2 * NWORDS), nw);
                if (!bs_any(&b2, nw)) continue;

                for (int w = 0; w < W; w++) {
                    uint8_t mx = d0_maxeq[w];
                    uint8_t v2 = s2[w];
                    uint8_t x0 = c0_1[w] + (v2 == 0);
                    uint8_t x1 = c1_1[w] + (v2 == 1);
                    uint8_t x2 = c2_1[w] + (v2 == 2);
                    c0_2[w] = x0; c1_2[w] = x1; c2_2[w] = x2;
                    if (v2 == 0 && x0 == mx) bs_andnot_inplace(&b2, (const Bitset *)(forb_val_raw + ((size_t)w * 3 + 0) * NWORDS), nw);
                    else if (v2 == 1 && x1 == mx) bs_andnot_inplace(&b2, (const Bitset *)(forb_val_raw + ((size_t)w * 3 + 1) * NWORDS), nw);
                    else if (v2 == 2 && x2 == mx) bs_andnot_inplace(&b2, (const Bitset *)(forb_val_raw + ((size_t)w * 3 + 2) * NWORDS), nw);
                }
                if (bs_count(&b2, nw) < 2) continue;

                /* Iterate i3 in b2 */
                for (int k3 = 0; k3 < nw; k3++) {
                    uint64_t m3 = b2.w[k3];
                    while (m3) {
                        int bit3 = __builtin_ctzll(m3);
                        m3 &= m3 - 1;
                        int i3 = (k3 << 6) + bit3;
                        const uint8_t *s3 = S_mat + (size_t)i3 * W;
                        Bitset b3;
                        bs_and(&b3, &b2, (const Bitset *)(pair_ok_raw + (size_t)i3 * NWORDS), nw);
                        if (!bs_any(&b3, nw)) continue;

                        for (int w = 0; w < W; w++) {
                            uint8_t mx = d0_maxeq[w];
                            uint8_t v3 = s3[w];
                            uint8_t x0 = c0_2[w] + (v3 == 0);
                            uint8_t x1 = c1_2[w] + (v3 == 1);
                            uint8_t x2 = c2_2[w] + (v3 == 2);
                            c0_3[w] = x0; c1_3[w] = x1; c2_3[w] = x2;
                            if (v3 == 0 && x0 == mx) bs_andnot_inplace(&b3, (const Bitset *)(forb_val_raw + ((size_t)w * 3 + 0) * NWORDS), nw);
                            else if (v3 == 1 && x1 == mx) bs_andnot_inplace(&b3, (const Bitset *)(forb_val_raw + ((size_t)w * 3 + 1) * NWORDS), nw);
                            else if (v3 == 2 && x2 == mx) bs_andnot_inplace(&b3, (const Bitset *)(forb_val_raw + ((size_t)w * 3 + 2) * NWORDS), nw);
                        }
                        if (!bs_any(&b3, nw)) continue;

                        /* Iterate i4 in b3 -> EXACT Y_2A SOLUTION! Check all 3^9 BX! */
                        for (int k4 = 0; k4 < nw; k4++) {
                            uint64_t m4 = b3.w[k4];
                            while (m4) {
                                int bit4 = __builtin_ctzll(m4);
                                m4 &= m4 - 1;
                                int i4 = (k4 << 6) + bit4;
                                n_y2a++;

                                const uint8_t *Y_rows[5] = {
                                    Y0_full,
                                    cand_Y_full + (size_t)i1 * (2 * t),
                                    cand_Y_full + (size_t)i2 * (2 * t),
                                    cand_Y_full + (size_t)i3 * (2 * t),
                                    cand_Y_full + (size_t)i4 * (2 * t),
                                };
                                const uint8_t *AX_cols[5] = {
                                    AX0,
                                    cand_AX + (size_t)i1 * r_T,
                                    cand_AX + (size_t)i2 * r_T,
                                    cand_AX + (size_t)i3 * r_T,
                                    cand_AX + (size_t)i4 * r_T,
                                };
                                uint8_t bx_sol[5][5];
                                if (check_bx_for_Y(&od, Y_rows, AX_cols, bx_sol, &cnt_wt0, &cnt_wt1)) {
                                    out_stats[0] = n_y2a;
                                    out_stats[1] = cnt_wt0;
                                    out_stats[2] = cnt_wt1;
                                    out_stats[3] = 1;
                                    out_sol_idx[0] = i1; out_sol_idx[1] = i2;
                                    out_sol_idx[2] = i3; out_sol_idx[3] = i4;
                                    memcpy(out_sol_bx, bx_sol, 25);
                                    return 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    out_stats[0] = n_y2a;
    out_stats[1] = cnt_wt0;
    out_stats[2] = cnt_wt1;
    out_stats[3] = 0;
    return 0;
}
