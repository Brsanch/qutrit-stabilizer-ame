"""Exact LC-equivalence classification (Sp(2, F_3)^t rtimes S_t) of self-orthogonal
qutrit stabilizer codes on t qutrits using pynauty canonical graph certificates.

Soundness proof of the 8-vertex Sp(2, F_3) gadget:
- Vertices 0..7 represent the 8 nonzero vectors of F_3^2.
- Directed edge u -> v iff symplectic form <u, v> = u_x v_z - u_z v_x == 1 mod 3.
- Verified by pynauty.autgrp: |Aut(gadget)| = 24 = |Sp(2, F_3)|, so Aut(gadget) = Sp(2, F_3) exactly.
- Code C <= F_3^{2t} is encoded as a directed 2-color graph:
    * Color 0: t disjoint 8-vertex Sp(2, F_3) gadgets (8t vertices)
    * Color 1: one vertex per nonzero codeword c in C \\ {0} (3^r - 1 vertices),
      connected by bidirectional edges to (j, c_j) for all j in supp(c).
- Two self-orthogonal codes C1, C2 <= F_3^{2t} are equivalent under Sp(2, F_3)^t rtimes S_t
  if and only if their pynauty canonical certificates are byte-identical.
"""
from __future__ import annotations

import itertools
import numpy as np
import pynauty

# Canonical ordering of the 8 nonzero vectors (x, z) in F_3^2 \ {(0,0)}
NZ_VECS: list[tuple[int, int]] = [
    (x, z) for x in range(3) for z in range(3) if (x, z) != (0, 0)
]
VEC_TO_IDX: dict[tuple[int, int], int] = {v: i for i, v in enumerate(NZ_VECS)}

# Precomputed directed adjacency of the 8-vertex Sp(2, F_3) gadget
GADGET_ADJ: list[list[int]] = [
    [
        j
        for j, (x2, z2) in enumerate(NZ_VECS)
        if (x1 * z2 - z1 * x2) % 3 == 1
    ]
    for (x1, z1) in NZ_VECS
]


def gf3_rref(mat: np.ndarray) -> tuple[np.ndarray, list[int]]:
    """Row-reduced echelon form over F_3. Returns (rref_mat, pivot_cols)."""
    A = (mat.astype(np.int16) % 3).copy()
    rows, cols = A.shape
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        if A[r, c] == 2:
            A[r] = (A[r] * 2) % 3
        for i in range(rows):
            if i != r and A[i, c] != 0:
                A[i] = (A[i] - A[i, c] * A[r]) % 3
        pivots.append(c)
        r += 1
        if r == rows:
            break
    return A[:r].astype(np.uint8), pivots


def gf3_nullspace(mat: np.ndarray) -> np.ndarray:
    """Return basis rows of {v : mat @ v == 0 mod 3}."""
    rref, pivots = gf3_rref(mat)
    cols = mat.shape[1]
    piv_set = set(pivots)
    free_cols = [c for c in range(cols) if c not in piv_set]
    basis = np.zeros((len(free_cols), cols), dtype=np.uint8)
    for idx, fc in enumerate(free_cols):
        basis[idx, fc] = 1
        for row_i, pc in enumerate(pivots):
            if rref[row_i, fc] != 0:
                basis[idx, pc] = (-int(rref[row_i, fc])) % 3
    return basis


def symplectic_dual_basis(G: np.ndarray) -> np.ndarray:
    """Given r x (2t) generator matrix G = [X | Z], return (2t - r) x (2t) basis of G^perp."""
    r, two_t = G.shape
    t = two_t // 2
    if r == 0:
        return np.eye(two_t, dtype=np.uint8)
    # <u, v> = u_X . v_Z - u_Z . v_X = 0 -> [-Z | X] @ [v_X; v_Z] = 0
    X = G[:, :t].astype(np.int16)
    Z = G[:, t:].astype(np.int16)
    H = np.hstack([(-Z) % 3, X % 3]).astype(np.uint8)
    return gf3_nullspace(H)


def all_codewords(G: np.ndarray) -> np.ndarray:
    """Return all 3^r codewords of r x (2t) generator matrix G over F_3."""
    r, two_t = G.shape
    if r == 0:
        return np.zeros((1, two_t), dtype=np.uint8)
    idx = np.arange(3**r, dtype=np.int32)
    coeffs = np.empty((3**r, r), dtype=np.uint8)
    tmp = idx.copy()
    for j in range(r):
        coeffs[:, j] = tmp % 3
        tmp //= 3
    return ((coeffs.astype(np.int16) @ G.astype(np.int16)) % 3).astype(np.uint8)


def dual_min_distance(G: np.ndarray) -> int:
    """Exact minimum Hamming weight of G^perp \\ {0} (pure distance)."""
    r, two_t = G.shape
    t = two_t // 2
    # Check by weight w = 1..t directly or via dual codewords if 2t - r is small
    D = symplectic_dual_basis(G)
    d_dim = D.shape[0]
    if d_dim == 0:
        return t + 1
    if d_dim <= 9:
        cws = all_codewords(D)
        X = cws[1:, :t]
        Z = cws[1:, t:]
        wts = np.count_nonzero(X | Z, axis=1)
        return int(wts.min())
    # Otherwise check by weight w = 1, 2, ... directly against G
    X = G[:, :t].astype(np.int16)
    Z = G[:, t:].astype(np.int16)
    for w in range(1, t + 1):
        for cols in itertools.combinations(range(t), w):
            # Test all 8^w / 2 projective Paulis on cols
            for p_idx in itertools.product(range(8), repeat=w):
                if p_idx[0] not in (0, 2, 3, 4):  # exact projective half of NZ_VECS: (0,1),(1,0),(1,1),(1,2)
                    continue
                acc = np.zeros(r, dtype=np.int16)
                for col, pi in zip(cols, p_idx):
                    vx, vz = NZ_VECS[pi]
                    acc = (acc + X[:, col] * vz - Z[:, col] * vx) % 3
                if not acc.any():
                    return w
    return t + 1


def _build_lc_graph(G: np.ndarray) -> pynauty.Graph:
    """Build the directed 8-vertex-per-qutrit symplectic gadget graph for code G."""
    r, two_t = G.shape
    t = two_t // 2
    cws = all_codewords(G)
    nz_cws = cws[1:]
    n_cw = nz_cws.shape[0]
    n_verts = 8 * t + n_cw
    adj: dict[int, list[int]] = {}
    for q_i in range(t):
        base = 8 * q_i
        for u in range(8):
            adj[base + u] = [base + v for v in GADGET_ADJ[u]]
    for c_i in range(n_cw):
        cw_v = 8 * t + c_i
        nbrs = []
        row = nz_cws[c_i]
        for q_i in range(t):
            vx, vz = int(row[q_i]), int(row[t + q_i])
            if vx or vz:
                pv = 8 * q_i + VEC_TO_IDX[(vx, vz)]
                nbrs.append(pv)
                adj[pv].append(cw_v)
        adj[cw_v] = nbrs
    coloring = [set(range(8 * t)), set(range(8 * t, n_verts))] if n_cw > 0 else [set(range(8 * t))]
    return pynauty.Graph(number_of_vertices=n_verts, directed=True, adjacency_dict=adj, vertex_coloring=coloring)


def lc_certificate(G: np.ndarray) -> bytes:
    """Exact pynauty canonical certificate of self-orthogonal qutrit code G up to Sp(2,3)^t rtimes S_t."""
    return pynauty.certificate(_build_lc_graph(G))


def lc_aut_order(G: np.ndarray) -> int:
    """Exact order of Aut_LC(G) <= Sp(2, F_3)^t rtimes S_t via pynauty.autgrp."""
    from decimal import Decimal

    _, grpsize1, grpsize2, _, _ = pynauty.autgrp(_build_lc_graph(G))
    val = Decimal(str(grpsize1)) * (Decimal(10) ** int(grpsize2))
    return int(val.to_integral_value())


def exact_isotropic_subspace_count(t: int, r: int, q: int = 3) -> int:
    """Exact number N_iso(t, r; q) of r-dimensional isotropic subspaces of F_q^{2t}."""
    num = 1
    den = 1
    for i in range(r):
        num *= q ** (2 * t - 2 * i) - 1
        den *= q ** (r - i) - 1
    assert num % den == 0
    return num // den


def verify_symplectic_mass_formula(classes: list[np.ndarray], t: int, r: int) -> tuple[int, int]:
    """Verify exact Sp(2, F_3)^t rtimes S_t orbit-size sum equals N_iso(t, r; 3)."""
    import math

    group_order = (24 ** t) * math.factorial(t)
    orbit_sum = 0
    for G in classes:
        aut = lc_aut_order(G)
        assert group_order % aut == 0, f"Aut order {aut} does not divide group order {group_order}"
        orbit_sum += group_order // aut
    expected = exact_isotropic_subspace_count(t, r, 3)
    return orbit_sum, expected


def _r1_classes(t: int) -> list[np.ndarray]:
    """Exact LC-inequivalent 1D self-orthogonal qutrit codes on t qutrits (weights 1..t)."""
    out = []
    for w in range(1, t + 1):
        G = np.zeros((1, 2 * t), dtype=np.uint8)
        G[0, :w] = 1  # X_0 ... X_{w-1}
        out.append(G)
    return out


def _r2_classes_fast(t: int) -> list[np.ndarray]:
    """Exact LC-inequivalent 2D self-orthogonal qutrit codes on t qutrits using
    the stabilizer of g = X_0 ... X_{w-1} to cut candidates from ~30k to ~100 before pynauty!
    """
    seen: dict[bytes, np.ndarray] = {}
    for w in range(1, t + 1):
        g0 = np.zeros(2 * t, dtype=np.uint8)
        g0[:w] = 1
        # On coords 0..w-1: each coord is one of 5 canonical states:
        #   0:(0,0), 1:(1,0), 2:(2,0), 3:(0,1), 4:(0,2)
        # subject to count(3) - count(4) == 0 mod 3 (commutation with g0).
        # Because coords 0..w-1 are permutable by S_w, only the 5 counts (c0,c1,c2,c3,c4) summing to w matter!
        # On coords w..t-1: only the Hamming weight a in 0..(t-w) matters (all (1,0) on first a coords).
        states = [(0, 0), (1, 0), (2, 0), (0, 1), (0, 2)]
        for c0 in range(w + 1):
            for c1 in range(w - c0 + 1):
                for c2 in range(w - c0 - c1 + 1):
                    for c3 in range(w - c0 - c1 - c2 + 1):
                        c4 = w - c0 - c1 - c2 - c3
                        if (c3 - c4) % 3 != 0:
                            continue
                        for a in range(t - w + 1):
                            # Build g1
                            g1 = np.zeros(2 * t, dtype=np.uint8)
                            pos = 0
                            for cnt, (vx, vz) in zip((c0, c1, c2, c3, c4), states):
                                for _ in range(cnt):
                                    g1[pos] = vx
                                    g1[t + pos] = vz
                                    pos += 1
                            for k in range(a):
                                g1[w + k] = 1
                            G = np.vstack([g0, g1])
                            rref, _ = gf3_rref(G)
                            if rref.shape[0] != 2:
                                continue
                            cert = lc_certificate(rref)
                            if cert not in seen:
                                seen[cert] = rref
    return list(seen.values())


def enumerate_self_orthogonal_qutrit_classes(t: int, max_r: int) -> dict[int, list[np.ndarray]]:
    """Enumerate ALL LC-inequivalent self-orthogonal qutrit codes on t qutrits for r = 0..max_r."""
    classes: dict[int, list[np.ndarray]] = {}
    classes[0] = [np.zeros((0, 2 * t), dtype=np.uint8)]
    if max_r >= 1:
        classes[1] = _r1_classes(t)
    if max_r >= 2:
        classes[2] = _r2_classes_fast(t)
    for r in range(2, max_r):
        next_seen: dict[bytes, np.ndarray] = {}
        for G in classes[r]:
            # Compute basis of G^perp / G
            D = symplectic_dual_basis(G)
            # Find rows of D independent of G
            G_rref, G_pivs = gf3_rref(G)
            cur = G_rref.copy()
            quot_basis = []
            for row in D:
                test = np.vstack([cur, row[None, :]])
                tr, _ = gf3_rref(test)
                if tr.shape[0] > cur.shape[0]:
                    cur = tr
                    quot_basis.append(row)
            q_dim = len(quot_basis)
            if q_dim == 0:
                continue
            Q_mat = np.array(quot_basis, dtype=np.uint8)
            # Iterate over all (3^q_dim - 1) / 2 projective nonzero vectors in F_3^{q_dim}
            # Canonical projective vector: first nonzero entry is 1!
            for lead in range(q_dim):
                n_tail = q_dim - 1 - lead
                for tail in itertools.product((0, 1, 2), repeat=n_tail):
                    c = np.zeros(q_dim, dtype=np.int16)
                    c[lead] = 1
                    for j, tv in enumerate(tail):
                        c[lead + 1 + j] = tv
                    v = (c @ Q_mat.astype(np.int16)) % 3
                    G_new = np.vstack([G, v.astype(np.uint8)[None, :]])
                    G_new_rref, _ = gf3_rref(G_new)
                    cert = lc_certificate(G_new_rref)
                    if cert not in next_seen:
                        next_seen[cert] = G_new_rref
        classes[r + 1] = list(next_seen.values())
    return classes


def quotient_aut_group(G0: np.ndarray) -> tuple[list[np.ndarray], list[int]]:
    """Compute the exact induced linear action of Aut(G0) x {-I} on V = F_3^{2t} / rowspace(G0).

    Returns (group_mats, free_cols), where:
      - free_cols are the non-pivot columns of rref(G0) (dim_v = 2t - r_T),
      - group_mats is the list of all distinct invertible dim_v x dim_v matrices over F_3
        (uint8) representing the exact quotient action y -> (M @ y) mod 3 of every element
        in <Aut(G0), -I_U>.
    """
    G0_rref, piv_cols = gf3_rref(G0)
    r_T, two_t = G0_rref.shape
    t = two_t // 2
    piv_set = set(piv_cols)
    free_cols = [c for c in range(two_t) if c not in piv_set]
    dim_v = len(free_cols)

    # Build the exact same 8t + (3^r_T - 1) directed graph used by lc_certificate
    nz_cws = all_codewords(G0_rref)[1:]
    n_cw = nz_cws.shape[0]
    n_verts = 8 * t + n_cw
    adj: dict[int, list[int]] = {}
    for q_i in range(t):
        base = 8 * q_i
        for u in range(8):
            adj[base + u] = [base + v for v in GADGET_ADJ[u]]
    for c_i in range(n_cw):
        cw_v = 8 * t + c_i
        nbrs = []
        row = nz_cws[c_i]
        for q_i in range(t):
            vx, vz = int(row[q_i]), int(row[t + q_i])
            if vx or vz:
                pv = 8 * q_i + VEC_TO_IDX[(vx, vz)]
                nbrs.append(pv)
                adj[pv].append(cw_v)
        adj[cw_v] = nbrs
    coloring = [set(range(8 * t)), set(range(8 * t, n_verts))] if n_cw > 0 else [set(range(8 * t))]
    g = pynauty.Graph(number_of_vertices=n_verts, directed=True, adjacency_dict=adj, vertex_coloring=coloring)
    gens, _g1, _g2, _, _ = pynauty.autgrp(g)

    idx_X = VEC_TO_IDX[(1, 0)]
    idx_Z = VEC_TO_IDX[(0, 1)]

    def reduce_mod_G0(vec: np.ndarray) -> np.ndarray:
        """Reduce a length-2t vector modulo rref(G0) to its unique representative on free_cols."""
        v = (vec.astype(np.int16) % 3).copy()
        for row_i, pc in enumerate(piv_cols):
            if v[pc] != 0:
                v = (v - v[pc] * G0_rref[row_i].astype(np.int16)) % 3
        return v[free_cols].astype(np.uint8)

    def perm_to_full_mat(perm: list[int]) -> np.ndarray:
        """Convert a pynauty vertex automorphism on 0..8t-1 to a 2t x 2t F_3 linear map."""
        M_full = np.zeros((two_t, two_t), dtype=np.uint8)
        for q_in in range(t):
            img_x = perm[8 * q_in + idx_X]
            img_z = perm[8 * q_in + idx_Z]
            q_out = img_x // 8
            assert img_z // 8 == q_out, "BUG: gadget broken across qutrits!"
            xx, xz = NZ_VECS[img_x % 8]
            zx, zz = NZ_VECS[img_z % 8]
            assert (xx * zz - xz * zx) % 3 == 1, "BUG: non-symplectic single-qutrit map!"
            # Action on column vector [v_X; v_Z]: e_{X, q_in} -> xx*e_{X, q_out} + xz*e_{Z, q_out}
            M_full[q_out, q_in] = xx
            M_full[t + q_out, q_in] = xz
            M_full[q_out, t + q_in] = zx
            M_full[t + q_out, t + q_in] = zz
        return M_full

    gen_q_mats: list[np.ndarray] = [((2 * np.eye(dim_v, dtype=np.uint8)) % 3)]  # -I from global -1 on U
    for perm in gens:
        M_full = perm_to_full_mat(perm)
        # Verify M_full preserves rowspace(G0_rref)!
        for row in G0_rref:
            img = (M_full.astype(np.int16) @ row.astype(np.int16)) % 3
            assert not reduce_mod_G0(img).any(), "BUG: Aut(G0) generator does not preserve G0!"
        # Induced dim_v x dim_v matrix on free_cols
        Mq = np.zeros((dim_v, dim_v), dtype=np.uint8)
        for j, fc in enumerate(free_cols):
            e_fc = np.zeros(two_t, dtype=np.uint8)
            e_fc[fc] = 1
            img = (M_full.astype(np.int16) @ e_fc.astype(np.int16)) % 3
            Mq[:, j] = reduce_mod_G0(img)
        gen_q_mats.append(Mq)

    # BFS group closure in GL(dim_v, F_3)
    I_mat = np.eye(dim_v, dtype=np.uint8)
    seen: dict[bytes, np.ndarray] = {I_mat.tobytes(): I_mat}
    queue = [I_mat]
    while queue:
        cur = queue.pop()
        for gm in gen_q_mats:
            nxt = ((gm.astype(np.int16) @ cur.astype(np.int16)) % 3).astype(np.uint8)
            kb = nxt.tobytes()
            if kb not in seen:
                seen[kb] = nxt
                queue.append(nxt)
    return list(seen.values()), free_cols


def compute_quotient_orbits(group_mats: list[np.ndarray], dim_v: int) -> tuple[np.ndarray, np.ndarray]:
    """Compute exact canonical orbit representatives (min-lex vectors) of group_mats on F_3^{dim_v}.

    Returns (rep_vecs, min_img) where:
      - rep_vecs has shape (n_orbits, dim_v) uint8, containing all canonical orbit representatives
      - min_img has shape (3^dim_v,) int32 mapping each vector's lex-int id to its orbit minimum.
    """
    N = 3**dim_v
    pows = 3 ** np.arange(dim_v - 1, -1, -1, dtype=np.int32)
    idx = np.arange(N, dtype=np.int32)
    vecs = np.empty((N, dim_v), dtype=np.uint8)
    tmp = idx.copy()
    for j in range(dim_v - 1, -1, -1):
        vecs[:, j] = tmp % 3
        tmp //= 3
    min_img = idx.copy()
    vecs_i16 = vecs.astype(np.int16)
    for M in group_mats:
        imgs = ((vecs_i16 @ M.T.astype(np.int16)) % 3) @ pows
        min_img = np.minimum(min_img, imgs)
    rep_ids = np.where(min_img == idx)[0]
    return vecs[rep_ids], min_img


