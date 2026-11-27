"""Explicit Z_5-symmetric [[15, 0, 7]]_3 qutrit stabilizer graph states (6-uniform 15-qutrit states).

Paired with the exact nonexistence proof of stabilizer AME(15, 3) = [[15, 0, 8]]_3
(src/qecc_bounds/ame_odd_exact.py), these explicit witnesses completely close Markus Grassl's
codetables.de entry [[15, 0, 6-8]]_3 -> exact optimal distance d = 7 from both sides!

Each witness is a 15 x 15 symmetric adjacency matrix A over F_3 structured as a 3 x 3 block matrix
of 5 x 5 circulant blocks (Z_5-invariant), defining the self-dual qutrit graph state stabilizer
G = [I_15 | A] over F_3^{15 x 30}.

We include two provably LC-inequivalent witnesses:
  - witness_1: A_7 = 900  (3x5 block-circulant)
  - witness_2: A_7 = 990  (loopless: diag(A) = 0 identically; 3x5 block-circulant)
"""

from __future__ import annotations

from fractions import Fraction
import time
from typing import Any

import numpy as np

from qecc_bounds.enumerators import hamming_macwilliams_matrix, hamming_shadow_matrix
from qecc_bounds.qutrit_lc import gf3_rref

# Two provably LC-inequivalent Z_5-symmetric (3 x 5 block-circulant) [[15, 0, 7]]_3 witnesses.
# Each entry specifies the first rows of the 3 symmetric 5x5 diagonal circulants (D0, D1, D2)
# and the 3 off-diagonal 5x5 circulants (B01, B02, B12).
WITNESSES_15_0_7: dict[str, dict[str, Any]] = {
    "witness_1": {
        "description": "Z_5-symmetric 3x5 block-circulant [[15, 0, 7]]_3 graph state (A_7 = 900)",
        "D0": [1, 2, 1, 1, 2],
        "D1": [2, 1, 1, 1, 1],
        "D2": [2, 2, 2, 2, 2],
        "B01": [0, 1, 2, 2, 0],
        "B02": [1, 1, 2, 2, 1],
        "B12": [1, 1, 0, 0, 2],
        "expected_A": [
            1, 0, 0, 0, 0, 0, 0, 900, 8370, 46340, 222516, 820260, 2178960, 4020660, 4599180, 2451720
        ],
    },
    "witness_2": {
        "description": "Loopless (diag=0) Z_5-symmetric 3x5 block-circulant [[15, 0, 7]]_3 graph state (A_7 = 990)",
        "D0": [0, 1, 1, 1, 1],
        "D1": [0, 0, 1, 1, 0],
        "D2": [0, 1, 1, 1, 1],
        "B01": [1, 2, 2, 1, 1],
        "B02": [2, 2, 2, 0, 1],
        "B12": [1, 0, 0, 2, 2],
        "expected_A": [
            1, 0, 0, 0, 0, 0, 0, 990, 7920, 46970, 223146, 817110, 2183370, 4017510, 4600350, 2451540
        ],
    },
}


def _circulant(row: list[int]) -> np.ndarray:
    m = len(row)
    r = np.array(row, dtype=np.uint8) % 3
    return np.array([np.roll(r, i) for i in range(m)], dtype=np.uint8)


def build_block_circulant_15(
    D0: list[int],
    D1: list[int],
    D2: list[int],
    B01: list[int],
    B02: list[int],
    B12: list[int],
) -> np.ndarray:
    """Assemble the 15 x 15 symmetric F_3 adjacency matrix from 3x5 circulant block first rows."""
    C00 = _circulant(D0)
    C11 = _circulant(D1)
    C22 = _circulant(D2)
    C01 = _circulant(B01)
    C02 = _circulant(B02)
    C12 = _circulant(B12)
    A = np.block([
        [C00, C01, C02],
        [C01.T, C11, C12],
        [C02.T, C12.T, C22],
    ]).astype(np.uint8)
    assert A.shape == (15, 15)
    assert np.array_equal(A, A.T), "Block-circulant adjacency matrix is not symmetric!"
    return A


def get_witness_15_0_7_matrix(name: str = "witness_1") -> np.ndarray:
    """Return the 15 x 15 symmetric F_3 adjacency matrix A for the named [[15, 0, 7]]_3 witness."""
    spec = WITNESSES_15_0_7[name]
    return build_block_circulant_15(
        spec["D0"], spec["D1"], spec["D2"], spec["B01"], spec["B02"], spec["B12"]
    )


def _gen_f3_vecs(m: int) -> np.ndarray:
    n_vecs = 3**m
    V = np.empty((n_vecs, m), dtype=np.uint8)
    tmp = np.arange(n_vecs, dtype=np.int32)
    for j in range(m):
        V[:, j] = tmp % 3
        tmp //= 3
    return V


def verify_qutrit_graph_state_15(A: np.ndarray) -> dict[str, Any]:
    """Independently verify a 15-qutrit graph state [I_15 | A] over ALL 3^15 = 14,348,907 codewords.

    Checks:
      1. Shape (15, 15), entries in {0, 1, 2}, exact symmetry A == A^T.
      2. Exact symplectic self-orthogonality X Z^T - Z X^T == 0 mod 3 and F_3-rank 15.
      3. Exhaustive Hamming weight enumerator A_0..A_15 across all 3^15 stabilizer words.
      4. Exact integer MacWilliams self-duality B_w == A_w for all w = 0..15.
      5. Exact non-negative rational Rains shadow S_w >= 0 for all w = 0..15.
    """
    t0 = time.time()
    n = 15
    assert A.shape == (n, n), f"Expected (15, 15), got {A.shape}"
    assert np.all((A == 0) | (A == 1) | (A == 2)), "Entries must be in {0, 1, 2}"
    assert np.array_equal(A, A.T), "Adjacency matrix A must be symmetric"

    X = np.eye(n, dtype=np.uint8)
    Z = A.astype(np.uint8)
    G = np.hstack([X, Z])

    comm = (X.astype(np.int16) @ Z.astype(np.int16).T - Z.astype(np.int16) @ X.astype(np.int16).T) % 3
    assert not comm.any(), "Generator matrix [I | A] is not symplectic self-orthogonal"

    rr, _ = gf3_rref(G)
    assert rr.shape[0] == n, f"Expected rank 15, got {rr.shape[0]}"

    # Exact split-enumeration over ALL 3^15 = 3^7 * 3^8 codewords
    V_hi = _gen_f3_vecs(7)
    V_lo = _gen_f3_vecs(8)
    Z_hi = (V_hi.astype(np.int16) @ A[:7, :].astype(np.int16)) % 3
    Z_lo = (V_lo.astype(np.int16) @ A[7:, :].astype(np.int16)) % 3
    X_hi_nz = V_hi != 0
    X_lo_nz = V_lo != 0

    hist = np.zeros(n + 1, dtype=np.int64)
    for ih in range(len(V_hi)):
        zt = (Z_lo + Z_hi[ih][None, :]) % 3
        nz = zt != 0
        nz[:, :7] |= X_hi_nz[ih][None, :]
        nz[:, 7:] |= X_lo_nz
        hist += np.bincount(np.count_nonzero(nz, axis=1), minlength=n + 1)

    total_words = int(hist.sum())
    assert total_words == 3**n, f"Expected 3^15={3**n} codewords, counted {total_words}"
    A_vec = [int(x) for x in hist.tolist()]
    assert A_vec[0] == 1
    min_d = next(w for w in range(1, n + 1) if A_vec[w] > 0)

    # Exact MacWilliams self-duality and Rains shadow
    M_mw = hamming_macwilliams_matrix(n, 3)
    M_sh = hamming_shadow_matrix(n, 3)
    S_sz = 3**n
    B_num = [sum(M_mw[j][w] * A_vec[w] for w in range(n + 1)) for j in range(n + 1)]
    assert all(x % S_sz == 0 for x in B_num), "MacWilliams numerator not divisible by 3^15"
    B_vec = [x // S_sz for x in B_num]
    assert B_vec == A_vec, "MacWilliams self-duality B == A failed!"

    S_vec = [Fraction(sum(M_sh[j][w] * A_vec[w] for w in range(n + 1)), S_sz) for j in range(n + 1)]
    assert all(s >= 0 for s in S_vec), "Rains shadow has negative entry!"

    # Check Z_5 automorphism invariance (cyclic shift by +1 inside each 5-block)
    perm = [((b * 5) + ((i + 1) % 5)) for b in range(3) for i in range(5)]
    z5_invariant = bool(np.array_equal(A[np.ix_(perm, perm)], A))

    return {
        "n": n,
        "k": 0,
        "q": 3,
        "d": min_d,
        "k_uniform": min_d - 1,
        "loopless": bool(np.all(np.diag(A) == 0)),
        "z5_invariant": z5_invariant,
        "total_codewords_checked": total_words,
        "weight_enumerator_A": A_vec,
        "macwilliams_self_dual": True,
        "shadow_nonnegative": True,
        "elapsed_s": round(time.time() - t0, 3),
    }
