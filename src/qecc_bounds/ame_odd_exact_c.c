/* Exact bitset d-clique zero-sum dual-basis enumerator for odd-length qutrit
 * self-dual AME codes [[2d - 1, 0, d]]_3 (d in {5, 6, 8}, i.e. AME(9,3),
 * AME(11,3), AME(15,3)).
 *
 * Mathematical basis:
 *   For n = 2d - 1, t = d - 1, u = d, when A_d = 2 * C(2d - 1, d):
 *   Every d-subset V of [n] supports a unique projective weight-d stabilizer.
 *   Applying this to V_m = T U {m} (m = 0..d-1) forces d signed weight-(d-1)
 *   codewords w^{(0)}, ..., w^{(d-1)} in G_0 (self-dual [[d-1, 0, >=ceil(d/3)]]_3)
 *   satisfying:
 *     1. sum_{m=0}^{d-1} w^{(m)} == 0 in G_0.
 *     2. For all a in F_3^{d-1} \ {0} (with a_{d-1} = 0):
 *          wt_T(sum_{m=0}^{d-2} a_m w^{(m)}) >= max_{v in {0,1,2}} #{m in 0..d-1 : a_m == v}.
 *        In particular:
 *          - Pairwise (i < j): wt(w_i + w_j) >= d - 2 AND wt(w_i - w_j) >= d - 2.
 *          - Triples (i < j < k): wt(w_i +- w_j +- w_k) >= d - 3.
 *
 * Symmetry breaking (sound; see paper Sections 4-5 and Appendix A):
 *   H = Aut(G_0) x {-I} acts on the N signed weight-(d-1) codewords of G_0,
 *   preserving weights and zero-sum. Taking (g*, m*) minimizing the index
 *   i0 = g*(w^{(m*)}) forces i0 in orbit_reps and orbit_min[i_k] >= i0 for all
 *   remaining indices i_1 < ... < i_{d-1} (strictly > i0).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_G0 2187       /* 3^7 for t <= 7 (d <= 8) */
#define MAX_W_N 1024      /* max signed wt-(d-1) codewords (968 at t=7) */
#define NW 16             /* 16 * 64 = 1024 bits */
#define MAX_D 8           /* supports d <= 8 (n <= 15) */

typedef struct {
    int d;
    int g0_size;          /* 3^t <= 2187 */
    int N;                /* number of signed wt-(d-1) words <= 1024 */
    int cw_id[MAX_W_N];
    int8_t wt_tab[MAX_G0];
    const int16_t *add_tab; /* g0_size * g0_size */
    const int16_t *sub_tab; /* g0_size * g0_size */
    int16_t neg_tab[MAX_G0];
    int16_t w_idx_of_id[MAX_G0];
    uint64_t adj[MAX_W_N][NW];

    int64_t nodes_visited;
    int64_t cliques_zerosum;
    int64_t full_valid;
    int n_sols;
    int max_out_sols;
    int32_t *out_sols;
} AmeCtx;

static inline int bs_popcnt(const uint64_t *a, int nw) {
    int c = 0;
    for (int w = 0; w < nw; w++) c += __builtin_popcountll(a[w]);
    return c;
}

static inline int bs_test(const uint64_t *a, int idx) {
    return (int)((a[idx >> 6] >> (idx & 63)) & 1ULL);
}

/* Recursive full 3^{d-1} verification of max_mult(a_0..a_{d-1}) <= wt(a . W) */
static int check_full_rec(
    const AmeCtx *ctx,
    const int *ids,
    int pos,
    int cur_id,
    int c0,
    int c1,
    int c2
) {
    int d = ctx->d;
    if (pos == d - 1) {
        int mm = c0;
        if (c1 > mm) mm = c1;
        if (c2 > mm) mm = c2;
        if (mm < d) {
            if (ctx->wt_tab[cur_id] < mm) return 0;
        }
        return 1;
    }
    int gsz = ctx->g0_size;
    int id_p = ids[pos];
    /* a_pos = 0 */
    if (!check_full_rec(ctx, ids, pos + 1, cur_id, c0 + 1, c1, c2)) return 0;
    /* a_pos = 1 */
    if (!check_full_rec(ctx, ids, pos + 1, ctx->add_tab[cur_id * gsz + id_p], c0, c1 + 1, c2)) return 0;
    /* a_pos = 2 */
    if (!check_full_rec(ctx, ids, pos + 1, ctx->sub_tab[cur_id * gsz + id_p], c0, c1, c2 + 1)) return 0;
    return 1;
}

static int check_full_dtuple(const AmeCtx *ctx, const int *sel) {
    int ids[MAX_D];
    for (int k = 0; k < ctx->d - 1; k++) ids[k] = ctx->cw_id[sel[k]];
    /* a_{d-1} = 0 is fixed -> c0 starts at 1 */
    return check_full_rec(ctx, ids, 0, 0, 1, 0, 0);
}

static inline int check_triples(const AmeCtx *ctx, const int *sel, int depth, int id_v) {
    int gsz = ctx->g0_size;
    int min_wt3 = ctx->d - 3;
    for (int a = 0; a < depth; a++) {
        int ida = ctx->cw_id[sel[a]];
        int ap = ctx->add_tab[ida * gsz + id_v];
        int am = ctx->sub_tab[ida * gsz + id_v];
        for (int b = a + 1; b < depth; b++) {
            int idb = ctx->cw_id[sel[b]];
            if (ctx->wt_tab[ctx->add_tab[ap * gsz + idb]] < min_wt3) return 0;
            if (ctx->wt_tab[ctx->sub_tab[ap * gsz + idb]] < min_wt3) return 0;
            if (ctx->wt_tab[ctx->add_tab[am * gsz + idb]] < min_wt3) return 0;
            if (ctx->wt_tab[ctx->sub_tab[am * gsz + idb]] < min_wt3) return 0;
        }
    }
    return 1;
}

static void dfs(AmeCtx *ctx, int depth, int sel[MAX_D], int cur_sum, const uint64_t *cand, int nw) {
    int d = ctx->d;
    int gsz = ctx->g0_size;

    if (depth == d - 1) {
        int need_id = ctx->neg_tab[cur_sum];
        int last_idx = ctx->w_idx_of_id[need_id];
        if (last_idx > sel[d - 2] && bs_test(cand, last_idx)) {
            if (!check_triples(ctx, sel, d - 1, need_id)) return;
            sel[d - 1] = last_idx;
            ctx->cliques_zerosum++;
            if (check_full_dtuple(ctx, sel)) {
                ctx->full_valid++;
                if (ctx->n_sols >= ctx->max_out_sols) {
                    fprintf(stderr, "FATAL: ame_odd_exact_c out_sols overflow (>%d)\n", ctx->max_out_sols);
                    abort();
                }
                for (int k = 0; k < d; k++) ctx->out_sols[ctx->n_sols * d + k] = sel[k];
                ctx->n_sols++;
            }
        }
        return;
    }

    int need_rem = d - depth;
    if (bs_popcnt(cand, nw) < need_rem) return;

    uint64_t next_cand[NW];
    for (int w = 0; w < nw; w++) {
        uint64_t bits = cand[w];
        while (bits) {
            int b = __builtin_ctzll(bits);
            bits &= bits - 1;
            int v = (w << 6) + b;
            int id_v = ctx->cw_id[v];
            if (depth >= 2 && !check_triples(ctx, sel, depth, id_v)) continue;
            ctx->nodes_visited++;
            sel[depth] = v;
            int pop = 0;
            for (int k = 0; k < w; k++) next_cand[k] = 0;
            for (int k = w; k < nw; k++) {
                uint64_t x = cand[k] & ctx->adj[v][k];
                next_cand[k] = x;
                pop += __builtin_popcountll(x);
            }
            if (pop >= need_rem - 1) {
                dfs(ctx, depth + 1, sel, ctx->add_tab[cur_sum * gsz + id_v], next_cand, nw);
            }
        }
    }
}

void ame_odd_solve_class(
    int d,
    int g0_size,
    int n_w,
    const int32_t *in_cw_id,
    const int8_t *in_wt_tab,
    const int16_t *in_add_tab,
    const int16_t *in_sub_tab,
    const int16_t *in_neg_tab,
    const int32_t *orbit_reps,
    int n_reps,
    const int32_t *orbit_min_w,
    int64_t *out_stats,
    int32_t *out_sols,
    int max_out_sols
) {
    if (d < 4 || d > MAX_D || g0_size <= 0 || g0_size > MAX_G0 || n_w < 0 || n_w > MAX_W_N) {
        fprintf(stderr, "FATAL: ame_odd_exact_c bounds check failed (d=%d g0=%d n_w=%d)\n", d, g0_size, n_w);
        abort();
    }
    AmeCtx *ctx = (AmeCtx *)calloc(1, sizeof(AmeCtx));
    if (!ctx) {
        fprintf(stderr, "FATAL: calloc failed in ame_odd_solve_class\n");
        abort();
    }
    ctx->d = d;
    ctx->g0_size = g0_size;
    ctx->N = n_w;
    ctx->add_tab = in_add_tab;
    ctx->sub_tab = in_sub_tab;
    ctx->max_out_sols = max_out_sols;
    ctx->out_sols = out_sols;
    memcpy(ctx->cw_id, in_cw_id, (size_t)n_w * sizeof(int32_t));
    memcpy(ctx->wt_tab, in_wt_tab, (size_t)g0_size);
    memcpy(ctx->neg_tab, in_neg_tab, (size_t)g0_size * sizeof(int16_t));

    for (int i = 0; i < g0_size; i++) ctx->w_idx_of_id[i] = -1;
    for (int i = 0; i < n_w; i++) {
        if (ctx->cw_id[i] < 0 || ctx->cw_id[i] >= g0_size) {
            fprintf(stderr, "FATAL: ame_odd_exact_c cw_id[%d]=%d out of range [0,%d)\n", i, ctx->cw_id[i], g0_size);
            abort();
        }
        ctx->w_idx_of_id[ctx->cw_id[i]] = (int16_t)i;
    }

    int min_wt2 = d - 2;
    int nw = (n_w + 63) >> 6;
    if (nw > NW) abort();

    for (int i = 0; i < n_w; i++) {
        int idi = ctx->cw_id[i];
        for (int j = i + 1; j < n_w; j++) {
            int idj = ctx->cw_id[j];
            if (ctx->wt_tab[in_add_tab[idi * g0_size + idj]] >= min_wt2 &&
                ctx->wt_tab[in_sub_tab[idi * g0_size + idj]] >= min_wt2) {
                ctx->adj[i][j >> 6] |= (1ULL << (j & 63));
            }
        }
    }

    for (int r = 0; r < n_reps; r++) {
        int i0 = orbit_reps[r];
        if (i0 < 0 || i0 >= n_w) abort();
        uint64_t cand0[NW];
        memset(cand0, 0, sizeof(cand0));
        for (int j = i0 + 1; j < n_w; j++) {
            if (orbit_min_w[j] >= i0 && bs_test(ctx->adj[i0], j)) {
                cand0[j >> 6] |= (1ULL << (j & 63));
            }
        }
        int sel[MAX_D];
        sel[0] = i0;
        dfs(ctx, 1, sel, ctx->cw_id[i0], cand0, nw);
    }

    out_stats[0] = ctx->nodes_visited;
    out_stats[1] = ctx->cliques_zerosum;
    out_stats[2] = ctx->full_valid;
    out_stats[3] = ctx->n_sols;
    free(ctx);
}
