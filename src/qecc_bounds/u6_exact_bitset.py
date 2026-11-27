"""Exact bitset-accelerated Y_2A + exhaustive BX solver for pure [[n, k, 5]]_3 (u = 6, m = 5).

Wraps `u6_exact_c.c` (compiled with `clang -O3 -shared -fPIC`) via ctypes.
Every SAT model is independently verified in Python for exact symplectic commutation,
rank r = n - k, and zero weight <= 4 dual words via `find_low_weight_dual_words`.
"""
from __future__ import annotations

import ctypes
from pathlib import Path
import subprocess
import time
from typing import Any

import numpy as np

from qecc_bounds.qutrit_lc import (
    all_codewords,
    compute_quotient_orbits,
    gf3_rref,
    quotient_aut_group,
    symplectic_dual_basis,
)
from qecc_bounds.qutrit_shorten_sat import find_low_weight_dual_words

NWORDS = 35
_LIB: ctypes.CDLL | None = None


def _load_lib() -> ctypes.CDLL:
    global _LIB
    if _LIB is not None:
        return _LIB
    here = Path(__file__).resolve().parent
    c_src = here / "u6_exact_c.c"
    so_path = here / "libu6_exact.dylib"
    if not so_path.exists() or so_path.stat().st_mtime < c_src.stat().st_mtime:
        subprocess.run(
            ["clang", "-O3", "-shared", "-fPIC", "-o", str(so_path), str(c_src)],
            check=True,
        )
    lib = ctypes.CDLL(str(so_path))
    u64_p = ctypes.POINTER(ctypes.c_uint64)
    u8_p = ctypes.POINTER(ctypes.c_uint8)
    i32_p = ctypes.POINTER(ctypes.c_int32)
    lib.solve_u6_orbit_exact_c.argtypes = (
        [ctypes.c_int] * 5
        + [i32_p, u64_p, u64_p, u8_p, u8_p, u8_p, u64_p]
        + [u8_p] * 6
        + [u64_p, i32_p, u8_p]
    )
    lib.solve_u6_orbit_exact_c.restype = ctypes.c_int
    _LIB = lib
    return lib


def _pack_bitset_rows(bool_mat: np.ndarray) -> np.ndarray:
    R, _M = bool_mat.shape
    padded = np.zeros((R, NWORDS * 8), dtype=np.uint8)
    pb = np.packbits(bool_mat, axis=1, bitorder="little")
    padded[:, : pb.shape[1]] = pb
    return np.ascontiguousarray(padded.view(np.uint64))


def prepare_u6_class_context(n: int, k: int, G0: np.ndarray) -> dict[str, Any]:
    """Precompute class-level lookup tables (G0_rref, D0 words, full_Y, AX, Aut(G0) orbits)."""
    u, d, m = 6, 5, 5
    r = n - k
    t = n - u
    r_T = r - u
    G0_rref, piv_cols = gf3_rref(G0)
    assert G0_rref.shape == (r_T, 2 * t)
    cws_G0 = all_codewords(G0_rref)
    min_g0 = int(np.count_nonzero(cws_G0[1:, :t] | cws_G0[1:, t:], axis=1).min()) if len(cws_G0) > 1 else t + 1
    if min_g0 < 2:
        return {"analytic_unsat": True, "reason": f"min_wt(G0)={min_g0} < 2"}

    gm, free_cols = quotient_aut_group(G0)
    dim_f = len(free_cols)
    reps, min_img = compute_quotient_orbits(gm, dim_f)
    pows_be = 3 ** np.arange(dim_f - 1, -1, -1, dtype=np.int32)

    X0 = np.ascontiguousarray(G0_rref[:, :t], dtype=np.uint8)
    Z0 = np.ascontiguousarray(G0_rref[:, t:], dtype=np.uint8)
    N = 3**dim_f
    vecs = np.empty((N, dim_f), dtype=np.int8)
    tmp = np.arange(N, dtype=np.int32)
    for j in range(dim_f - 1, -1, -1):
        vecs[:, j] = tmp % 3
        tmp //= 3

    full_Y = np.zeros((N, 2 * t), dtype=np.uint8)
    for ic, c in enumerate(free_cols):
        full_Y[:, c] = vecs[:, ic]
    AX_all = (
        (full_Y[:, :t].astype(np.int16) @ Z0.astype(np.int16).T - full_Y[:, t:].astype(np.int16) @ X0.astype(np.int16).T) % 3
    ).astype(np.uint8)
    ax_id = AX_all.astype(np.int32) @ (3 ** np.arange(r_T - 1, -1, -1, dtype=np.int32))

    G0_set = {row.tobytes() for row in cws_G0[1:] if row[np.flatnonzero(row)[0]] == 1}
    d0_words, d0_maxeq = [], []
    for row in all_codewords(symplectic_dual_basis(G0_rref))[1:]:
        if row[np.flatnonzero(row)[0]] != 1:
            continue
        wt = int(np.count_nonzero(row[:t] | row[t:]))
        req = u if row.tobytes() in G0_set else d
        if wt < req:
            max_eq = u - (req - wt)
            if max_eq < 0:
                return {"analytic_unsat": True, "reason": f"D0 word wt={wt} infeasible"}
            d0_words.append(row)
            d0_maxeq.append(max_eq)

    return {
        "analytic_unsat": False,
        "n": n,
        "k": k,
        "r": r,
        "t": t,
        "r_T": r_T,
        "G0_rref": G0_rref,
        "X0": X0,
        "Z0": Z0,
        "gm": gm,
        "free_cols": free_cols,
        "dim_f": dim_f,
        "reps": reps,
        "min_img": min_img,
        "pows_be": pows_be,
        "vecs": vecs,
        "full_Y": full_Y,
        "AX_all": AX_all,
        "ax_id": ax_id,
        "d0_words": np.array(d0_words, dtype=np.int16) if d0_words else np.zeros((0, 2 * t), dtype=np.int16),
        "d0_maxeq": np.ascontiguousarray(d0_maxeq, dtype=np.uint8),
    }


def solve_u6_orbit_exact(ctx: dict[str, Any], oi: int, *, use_stab: bool = True) -> dict[str, Any]:
    """Exhaustively solve one canonical Aut(G0) x {-I} orbit of Y[0] using the C bitset engine."""
    t0 = time.time()
    n, k, r, t, r_T = ctx["n"], ctx["k"], ctx["r"], ctx["t"], ctx["r_T"]
    u, d = 6, 5
    reps, min_img, pows_be = ctx["reps"], ctx["min_img"], ctx["pows_be"]
    vecs, full_Y, AX_all, ax_id = ctx["vecs"], ctx["full_Y"], ctx["AX_all"], ctx["ax_id"]
    X0, Z0, gm = ctx["X0"], ctx["Z0"], ctx["gm"]
    d0_words, d0_maxeq = ctx["d0_words"], ctx["d0_maxeq"]
    N = vecs.shape[0]
    rep = reps[oi]
    rep_id = int(rep.astype(np.int32) @ pows_be)

    if ax_id[rep_id] == 0:
        return {"orb_idx": oi, "status": "UNSAT_AX0", "n_y2a": 0, "n_wt1": 0, "elapsed_s": time.time() - t0}

    diffs0_id = ((vecs - rep[None, :]) % 3).astype(np.int32) @ pows_be
    valid_y = (
        (np.arange(N) > rep_id)
        & (min_img >= rep_id)
        & (ax_id != 0)
        & (ax_id != ax_id[rep_id])
        & (min_img[diffs0_id] >= rep_id)
    )
    cands = np.flatnonzero(valid_y)
    M = len(cands)
    if M < 4:
        return {"orb_idx": oi, "status": "UNSAT_SMALL", "n_y2a": 0, "n_wt1": 0, "elapsed_s": time.time() - t0}

    if use_stab:
        stab = [Mat for Mat in gm if np.array_equal((rep.astype(np.int16) @ Mat.T.astype(np.int16)) % 3, rep)]
        stab_min = np.arange(N, dtype=np.int32)
        v16 = vecs.astype(np.int16)
        for Mat in stab:
            imgs = ((v16 @ Mat.T.astype(np.int16)) % 3) @ pows_be
            stab_min = np.minimum(stab_min, imgs)
    else:
        stab_min = np.arange(N, dtype=np.int32)

    y1_pos = np.array([i for i, c in enumerate(cands) if stab_min[c] == c], dtype=np.int32)
    if len(y1_pos) == 0:
        return {"orb_idx": oi, "status": "UNSAT_SMALL", "n_y2a": 0, "n_wt1": 0, "elapsed_s": time.time() - t0}

    stab_ge_bs = _pack_bitset_rows(stab_min[cands][None, :] >= cands[y1_pos][:, None])
    cand_Y = np.ascontiguousarray(full_Y[cands], dtype=np.uint8)
    cand_AX = np.ascontiguousarray(AX_all[cands], dtype=np.uint8)
    Y0_full = np.ascontiguousarray(full_Y[rep_id], dtype=np.uint8)
    AX0 = np.ascontiguousarray(AX_all[rep_id], dtype=np.uint8)
    W = len(d0_words)
    assert M <= NWORDS * 64, f"M={M} exceeds NWORDS*64={NWORDS*64}"
    assert W <= 1200, f"W={W} exceeds C MAX_W=1200"
    assert r_T <= 4, f"r_T={r_T} exceeds C buffer r_T<=4"

    S_mat = np.ascontiguousarray(
        ((cand_Y[:, t:].astype(np.int16) @ d0_words[:, :t].T - cand_Y[:, :t].astype(np.int16) @ d0_words[:, t:].T) % 3),
        dtype=np.uint8,
    )
    s0_vec = np.ascontiguousarray(
        ((Y0_full[t:].astype(np.int16) @ d0_words[:, :t].T - Y0_full[:t].astype(np.int16) @ d0_words[:, t:].T) % 3),
        dtype=np.uint8,
    )

    cv = vecs[cands].astype(np.int16)
    ca = ax_id[cands]
    diff_mat = ((cv[None, :, :] - cv[:, None, :]) % 3) @ pows_be
    pair_ok_bs = _pack_bitset_rows(np.triu((min_img[diff_mat] >= rep_id) & (ca[:, None] != ca[None, :]), k=1))

    fb = np.empty((W * 3, M), dtype=bool)
    for v in range(3):
        fb[v::3] = S_mat.T == v
    forb_bs = _pack_bitset_rows(fb)

    lib = _load_lib()
    u64_p = ctypes.POINTER(ctypes.c_uint64)
    u8_p = ctypes.POINTER(ctypes.c_uint8)
    i32_p = ctypes.POINTER(ctypes.c_int32)
    stats = np.zeros(4, dtype=np.uint64)
    sol_idx = np.zeros(4, dtype=np.int32)
    sol_bx = np.zeros((5, 5), dtype=np.uint8)

    rc = lib.solve_u6_orbit_exact_c(
        t,
        r_T,
        M,
        W,
        len(y1_pos),
        y1_pos.ctypes.data_as(i32_p),
        pair_ok_bs.ctypes.data_as(u64_p),
        stab_ge_bs.ctypes.data_as(u64_p),
        S_mat.ctypes.data_as(u8_p),
        s0_vec.ctypes.data_as(u8_p),
        d0_maxeq.ctypes.data_as(u8_p),
        forb_bs.ctypes.data_as(u64_p),
        Y0_full.ctypes.data_as(u8_p),
        cand_Y.ctypes.data_as(u8_p),
        X0.ctypes.data_as(u8_p),
        Z0.ctypes.data_as(u8_p),
        AX0.ctypes.data_as(u8_p),
        cand_AX.ctypes.data_as(u8_p),
        stats.ctypes.data_as(u64_p),
        sol_idx.ctypes.data_as(i32_p),
        sol_bx.ctypes.data_as(u8_p),
    )

    out: dict[str, Any] = {
        "orb_idx": oi,
        "status": "SAT" if rc == 1 else "UNSAT_C_EXACT",
        "n_y2a": int(stats[0]),
        "n_wt1": int(stats[2]),
        "elapsed_s": time.time() - t0,
    }
    if rc == 1:
        X_mat = np.zeros((r, n), dtype=np.uint8)
        Z_mat = np.zeros((r, n), dtype=np.uint8)
        X_mat[0, :u] = 1
        Y_list = [Y0_full] + [cand_Y[idx] for idx in sol_idx]
        AX_list = [AX0] + [cand_AX[idx] for idx in sol_idx]
        for a in range(r_T):
            for i in range(5):
                X_mat[1 + a, i] = AX_list[i][a]
            X_mat[1 + a, u:] = X0[a]
            Z_mat[1 + a, u:] = Z0[a]
        for b in range(5):
            ri = 1 + r_T + b
            for i in range(5):
                X_mat[ri, i] = sol_bx[b, i]
            Z_mat[ri, b] = 1
            Z_mat[ri, 5] = 2
            X_mat[ri, u:] = Y_list[b][:t]
            Z_mat[ri, u:] = Y_list[b][t:]
        comm = (X_mat.astype(np.int32) @ Z_mat.T.astype(np.int32) - Z_mat.astype(np.int32) @ X_mat.T.astype(np.int32)) % 3
        assert not comm.any(), "BUG: reconstructed stabilizer does not commute!"
        rref_chk, _ = gf3_rref(np.hstack([X_mat, Z_mat]))
        assert rref_chk.shape[0] == r, f"BUG: rank {rref_chk.shape[0]} != {r}"
        viols = find_low_weight_dual_words(X_mat, Z_mat, d=d, max_words=5)
        assert len(viols) == 0, f"BUG: witness had {len(viols)} weight<{d} dual words!"
        out["X"] = X_mat
        out["Z"] = Z_mat
    return out


def solve_u6_class_exact(n: int, k: int, G0: np.ndarray, *, use_stab: bool = True) -> dict[str, Any]:
    """Exhaustively solve all orbits of a single LC class G0 on 1 core."""
    t0 = time.time()
    ctx = prepare_u6_class_context(n, k, G0)
    if ctx["analytic_unsat"]:
        return {
            "status": "UNSAT_ANALYTIC",
            "n_orbits": 0,
            "total_y2a": 0,
            "total_wt1": 0,
            "elapsed_s": time.time() - t0,
        }
    n_orb = len(ctx["reps"])
    tot_y2a = 0
    tot_wt1 = 0
    for oi in range(n_orb):
        r = solve_u6_orbit_exact(ctx, oi, use_stab=use_stab)
        tot_y2a += r["n_y2a"]
        tot_wt1 += r["n_wt1"]
        if r["status"] == "SAT":
            return {
                "status": "SAT",
                "orb_idx": oi,
                "n_orbits": n_orb,
                "total_y2a": tot_y2a,
                "total_wt1": tot_wt1,
                "elapsed_s": time.time() - t0,
                "X": r["X"],
                "Z": r["Z"],
            }
    return {
        "status": "UNSAT_C_EXACT",
        "n_orbits": n_orb,
        "aut_order": len(ctx["gm"]),
        "total_y2a": tot_y2a,
        "total_wt1": tot_wt1,
        "elapsed_s": time.time() - t0,
    }
