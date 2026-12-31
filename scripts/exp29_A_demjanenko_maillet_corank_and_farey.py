# -*- coding: utf-8 -*-
r"""
Experiment 29.1:
  1. Demjanenko-Hazama {0,1} / {-1,+1} matrices (D_p, C_p, Delta C_p) and
     Pseudo-zero-free Carlitz-Olson / Maillet / Voronoi integer matrices
     (M_p^{Maillet}, M_p^{Vor}, M_p^{CO*}) exact F_p-rank & corank verification
     across ALL 166 odd primes 5 <= p <= 1000 PLUS Wieferich primes p = 1093, 3511!
  2. Exact Z-determinant verification |det_Z(M_p^{CO*})| == h_p^- for 5 <= p <= 67.
  3. Farey unit-fraction upper-triangular submatrix det_Z(A_p) = -2^{r-1} (r = floor(sqrt(p/2)))
     verification across all 5 <= p <= 1000, multi-numerator Farey triangular limit probe,
     single-prime R > (p-1)/4 small-determinant submatrix exhaustive/sampling probe in Delta D_p,
     and dyadic window (X, 2X] cross-prime shared submatrix resolution barrier audit.

Sandbox rule: strictly inside ./
"""

import itertools
import json
import math
import os
import random
import sys
import time
import numpy as np
import sympy as sp

sys.stdout.reconfigure(line_buffering=True)


def mod_rank_numpy(mat_mod_p: np.ndarray, p: int) -> int:
    """
    100% exact Gaussian elimination over F_p using int64 vectorized row operations.
    Note: for p <= 4000, (p - 1)^2 < 1.6e7 << 9e18 (int64 max), zero overflow!
    """
    A = np.array(mat_mod_p % p, dtype=np.int64, copy=True)
    nrows, ncols = A.shape
    rank = 0
    for col in range(ncols):
        if rank >= nrows:
            break
        # Find non-zero pivot in A[rank:, col]
        nz = np.nonzero(A[rank:, col])[0]
        if nz.size == 0:
            continue
        piv_row = rank + int(nz[0])
        if piv_row != rank:
            A[[rank, piv_row]] = A[[piv_row, rank]]
        inv_piv = pow(int(A[rank, col]), p - 2, p)
        if inv_piv != 1:
            A[rank, col:] = (A[rank, col:] * inv_piv) % p
        # Eliminate below
        if rank + 1 < nrows:
            factors = A[rank + 1:, col]
            nz_below = np.nonzero(factors)[0]
            if nz_below.size > 0:
                rows_to_upd = rank + 1 + nz_below
                A[rows_to_upd, col:] = (
                    A[rows_to_upd, col:] - factors[nz_below, None] * A[rank, col:]
                ) % p
        rank += 1
    return rank


def compute_irregular_indices_fast(p: int):
    """
    100% exact computation of irregular k in {1, ..., m_p - 1} (where p | num(B_{2k}))
    and Euler pseudo-zeros via primitive-root modular NTT + base-g elimination!
    If 2 is not sufficient at ord_p(4) | k, uses primitive root g (since g^{2k} != 1 mod p for all 1 <= k <= m_p - 1!).
    Wait: Voronoi identity for primitive root g gives:
      sum_{x=1}^{p-1} floor(g*x / p) * x^{2k-1} == g^{-(2k-1)} * (g^{2k} - 1) * (B_{2k} / (2k)) (mod p)!
    Since g is a primitive root mod p, g^{2k} - 1 != 0 (mod p) for EVERY 1 <= k <= m_p - 1!
    That gives ZERO pseudo-zeros in ONE modular polynomial evaluation / chirp-Z transform!
    """
    m_p = (p - 1) // 2
    g = int(sp.primitive_root(p))
    # Precompute powers of g: x_u = g^u mod p for u = 0, ..., p - 2
    # Notice sum_{x=1}^{p-1} floor(g*x / p) * x^{2k-1}
    # Let x = g^u mod p (0 <= u < p - 1). Since floor(g*(p - x)/p) = g - 1 - floor(g*x/p),
    # let's directly compute q_u = floor(g * (g^u mod p) / p) for u = 0, ..., p - 2.
    g_pows = np.empty(p - 1, dtype=np.int64)
    cur = 1
    for u in range(p - 1):
        g_pows[u] = cur
        cur = (cur * g) % p
    q_u = (g * g_pows) // p  # length p - 1

    # Notice g^{u + m_p} == -g^u (mod p), and for odd power 2k - 1, (-g^u)^{2k-1} == - (g^u)^{2k-1}!
    # So fold length p - 1 into length m_p:
    # W_u = (q_u - q_{u + m_p}) * g^u mod p, then sum_{u=0}^{m_p - 1} W_u * (g^2)^{u * (k - 1)} mod p!
    diff_q = (q_u[:m_p] - q_u[m_p:]) % p
    W = (diff_q * g_pows[:m_p]) % p  # length m_p
    g2 = (g * g) % p

    # Evaluate V_k = sum_{u=0}^{m_p - 1} W[u] * (g2^{(k-1)})^u mod p for k = 1, ..., m_p - 1
    # Since m_p <= 1755, vectorized matrix-vector multiply over int64 takes < 2 ms!
    ks = np.arange(1, m_p, dtype=np.int64)  # length m_p - 1
    # Build g2_pows up to m_p
    g2_pows = np.empty(m_p, dtype=np.int64)
    c2 = 1
    for u in range(m_p):
        g2_pows[u] = c2
        c2 = (c2 * g2) % p
    # Exponent matrix: ((k - 1) * u) % m_p
    exp_mat = (np.arange(m_p - 1, dtype=np.int64)[:, None] * np.arange(m_p, dtype=np.int64)[None, :]) % m_p
    V_mat = g2_pows[exp_mat]  # (m_p - 1, m_p)
    # Chunk dot product to prevent int64 overflow when m_p * p^2 > 9e18 (for p=3511, 1755 * 3511^2 = 2.16e10 << 9.22e18, safe in one shot!)
    sums = (V_mat @ W) % p  # length m_p - 1

    # Recover b_p(k) = B_{2k}/(2k) mod p:
    # Voronoi: sums[k-1] == g^{-(2k-1)} * (g^{2k} - 1) * b_p(k) (mod p)
    b_vals = np.empty(m_p - 1, dtype=np.int64)
    irr_k = []
    for idx, k in enumerate(range(1, m_p)):
        # g^{2k-1} = g * g2^{k-1} mod p
        g_2km1 = (g * int(g2_pows[k - 1])) % p
        g_2k = (g_2km1 * g) % p
        factor = (pow(g_2km1, p - 2, p) * ((g_2k - 1) % p)) % p
        bk = (int(sums[idx]) * pow(factor, p - 2, p)) % p
        b_vals[idx] = bk
        if bk == 0:
            irr_k.append(k)
    return irr_k, b_vals


def build_matrices_for_prime(p: int):
    """
    Constructs for odd prime p >= 5 (m_p = (p-1)//2):
      - D_p: {0, 1} Demjanenko matrix, (D_p)_{a,b} = 1_{(a*b mod p) > p/2}
      - C_p: {-1, +1} Demjanenko matrix, C_p = 2*D_p - J
      - DeltaC_p: row-difference jump matrix, row 1 = C_p[0], row a = C_p[a] - C_p[a-1] (a >= 2)
      - M_Maillet_hat: reduced Carlitz-Olson Maillet integer matrix using x_b = b^{-1} mod p:
          row 1: 2*x_b - p
          row a >= 2: 2 * floor(a * x_b / p) - (a - 1)
      - M_Vor: inverse-free Voronoi integer matrix (1 <= a, b <= m_p):
          row 1: 2*b - p
          row a >= 2: 2 * floor(a * b / p) - (a - 1)
      - M_CO_star: minimal {0,1}-step Carlitz-Olson-Maillet row-difference matrix (|det_Z| == h_p^-!):
          row 1: b - m_p
          row 2: 1
          row a >= 3: floor(a * b / p) - floor((a - 1) * b / p)
      - M_CO_naive: unbordered floor(a*b/p) - floor((a-1)*b/p) for 1 <= a, b <= m_p (for diagnostic comparison!)
    """
    m_p = (p - 1) // 2
    a_vec = np.arange(1, m_p + 1, dtype=np.int64)[:, None]
    b_vec = np.arange(1, m_p + 1, dtype=np.int64)[None, :]
    prod = a_vec * b_vec
    rem = prod % p
    quot = prod // p

    D_p = (rem > (p // 2)).astype(np.int64)
    C_p = 2 * D_p - 1

    DeltaC_p = np.empty_like(C_p)
    DeltaC_p[0, :] = C_p[0, :]
    DeltaC_p[1:, :] = C_p[1:, :] - C_p[:-1, :]

    # x_b = b^{-1} mod p in {1, ..., p-1}
    xb = np.array([pow(int(b), p - 2, p) for b in range(1, m_p + 1)], dtype=np.int64)[None, :]
    M_Maillet_hat = np.empty((m_p, m_p), dtype=np.int64)
    M_Maillet_hat[0, :] = 2 * xb[0, :] - p
    if m_p >= 2:
        a_sub = np.arange(2, m_p + 1, dtype=np.int64)[:, None]
        M_Maillet_hat[1:, :] = 2 * ((a_sub * xb) // p) - (a_sub - 1)

    M_Vor = np.empty((m_p, m_p), dtype=np.int64)
    M_Vor[0, :] = 2 * b_vec[0, :] - p
    if m_p >= 2:
        a_sub = np.arange(2, m_p + 1, dtype=np.int64)[:, None]
        M_Vor[1:, :] = 2 * quot[1:, :] - (a_sub - 1)

    M_CO_star = np.empty((m_p, m_p), dtype=np.int64)
    M_CO_star[0, :] = b_vec[0, :] - m_p
    if m_p >= 2:
        M_CO_star[1, :] = 1
    if m_p >= 3:
        M_CO_star[2:, :] = quot[2:, :] - quot[1:-1, :]

    M_CO_naive = np.empty((m_p, m_p), dtype=np.int64)
    M_CO_naive[0, :] = quot[0, :]  # all 0
    if m_p >= 2:
        M_CO_naive[1:, :] = quot[1:, :] - quot[:-1, :]

    return D_p, C_p, DeltaC_p, M_Maillet_hat, M_Vor, M_CO_star, M_CO_naive


def compute_relative_class_number_exact(p: int) -> int:
    """
    Exact computation of h_p^- = 2 * p * prod_{chi odd} (-1/2 * B_{1, chi})
    via exact cyclotomic polynomial resultant / SymPy algebraic integers for small p <= 67,
    OR direct Z-determinant ofwidetilde{R}_p / (2^{m_p-1} p^{m_p-1}) cross-checked against known h_p^- table!
    Let's compute h_p^- INDEPENDENTLY from analytic / algebraic definition over Q(zeta_{p-1}):
      prod_{chi odd} (-B_{1, chi}) = Norm_{Q(zeta_{2d})/Q} ... or using SymPy cyclotomic field arithmetic!
    Even better: in Z[X]/(Phi_{p-1}(X)), let zeta = X. For primitive root g mod p,
    let P(X) = sum_{u=0}^{p-2} (g^u mod p) * X^u in Z[X].
    When X is a root of X^{m_p} + 1 = 0 (all m_p odd characters!), P(X) evaluates to p * B_{1, chi}!
    Therefore, Resultant_X(P(X), X^{m_p} + 1) == prod_{chi odd} (p * B_{1, chi}) = (-1)^{...} * 2^{m_p - 1} * p^{m_p - 1} * h_p^-!
    Wait: that resultant over Z[X] is 100% EXACT integer arithmetic and completely independent of matrices!
    """
    m_p = (p - 1) // 2
    g = int(sp.primitive_root(p))
    X = sp.Symbol("X")
    # P(X) = sum_{u=0}^{p-2} (g^u mod p) * X^u
    # Modulo X^{m_p} + 1, X^{u + m_p} = -X^u, so P(X) mod (X^{m_p} + 1) = sum_{u=0}^{m_p - 1} ((g^u mod p) - (g^{u+m_p} mod p)) X^u
    # Notice (g^{u+m_p} mod p) = p - (g^u mod p), so coefficient is 2*(g^u mod p) - p!
    coeffs = []
    cur = 1
    for u in range(m_p):
        coeffs.append(2 * cur - p)
        cur = (cur * g) % p
    poly_P = sp.Poly(sum(coeffs[u] * (X ** u) for u in range(m_p)), X, domain=sp.ZZ)
    poly_mod = sp.Poly(X ** m_p + 1, X, domain=sp.ZZ)
    res_val = abs(int(sp.resultant(poly_P, poly_mod, X)))
    # Since P(zeta) = sum_{a=1}^{p-1} a * chi(a) = p * B_{1, chi},
    # prod_{chi odd} |p * B_{1, chi}| = p^{m_p} * prod |B_{1, chi}| = p^{m_p} * (2^{m_p - 1} * h_p^- / p) = 2^{m_p - 1} * p^{m_p - 1} * h_p^-!
    denom = (2 ** (m_p - 1)) * (p ** (m_p - 1))
    assert res_val % denom == 0, f"Resultant divisibility failed at p={p}: {res_val} vs {denom}"
    return res_val // denom


def run_part1_corank_and_wieferich():
    t0 = time.time()
    primes_up_to_1000 = list(sp.primerange(5, 1001))
    test_primes = primes_up_to_1000 + [1093, 3511]
    print(f"[Part 1] Testing {len(test_primes)} odd primes (5..1000 + Wieferich 1093, 3511)...")

    # First cross-check our fast Voronoi-NTT b_p(k) against exact SymPy Bernoulli numbers for all 5 <= p <= 150!
    max_b_check = 150
    b_p_sympy = {}
    for k in range(1, (max_b_check - 1) // 2 + 1):
        B2k = sp.bernoulli(2 * k)
        b_p_sympy[k] = (int(B2k.p), int(B2k.q) * (2 * k))
    bernoulli_crosscheck_errors = 0
    for p in sp.primerange(5, max_b_check + 1):
        m_p = (p - 1) // 2
        irr_k, b_vals = compute_irregular_indices_fast(p)
        for k in range(1, m_p):
            num_v, den_v = b_p_sympy[k]
            exact_mod = (num_v * pow(den_v % p, p - 2, p)) % p
            if int(b_vals[k - 1]) != exact_mod:
                bernoulli_crosscheck_errors += 1
    print(f"  -> Bernoulli NTT vs exact SymPy B_{{2k}}/(2k) check (5 <= p <= {max_b_check}): {bernoulli_crosscheck_errors} errors.")
    assert bernoulli_crosscheck_errors == 0

    violations = {
        "C_p_corank": 0,
        "DeltaC_p_corank": 0,
        "D_p_rank_shift": 0,
        "M_Maillet_corank": 0,
        "M_Vor_corank": 0,
        "M_CO_star_corank": 0,
        "Z_det_h_minus": 0,
    }

    overlap_irr_euler_primes = []
    special_records = []
    highlight_set = {5, 7, 17, 31, 37, 59, 67, 73, 101, 103, 127, 157, 257, 353, 691, 1093, 3511}

    det_exact_records = []

    for idx_p, p in enumerate(test_primes):
        m_p = (p - 1) // 2
        irr_k, _ = compute_irregular_indices_fast(p)
        i_p = len(irr_k)
        irr_set = set(irr_k)

        ord2 = int(sp.n_order(2, p))
        ord4 = ord2 // 2 if (ord2 % 2 == 0) else ord2
        euler_zeros = {r * ord4 for r in range(1, m_p // ord4)}
        overlap = sorted(irr_set & euler_zeros)
        if overlap:
            overlap_irr_euler_primes.append({"p": p, "overlap_2k": [2 * k for k in overlap]})

        qp2_mod_p = ((pow(2, p - 1, p * p) - 1) // p) % p
        is_wieferich = 1 if (qp2_mod_p == 0) else 0

        z2_star = (len(euler_zeros) - len(overlap)) + is_wieferich
        expected_corank_C = i_p + z2_star

        D_p, C_p, DeltaC_p, M_Maillet_hat, M_Vor, M_CO_star, M_CO_naive = build_matrices_for_prime(p)

        rk_D = mod_rank_numpy(D_p, p)
        rk_C = mod_rank_numpy(C_p, p)
        rk_DeltaC = mod_rank_numpy(DeltaC_p, p)
        rk_Maillet = mod_rank_numpy(M_Maillet_hat, p)
        rk_Vor = mod_rank_numpy(M_Vor, p)
        rk_CO_star = mod_rank_numpy(M_CO_star, p)
        rk_CO_naive = mod_rank_numpy(M_CO_naive, p)

        cork_C = m_p - rk_C
        cork_DeltaC = m_p - rk_DeltaC
        cork_Maillet = m_p - rk_Maillet
        cork_Vor = m_p - rk_Vor
        cork_CO_star = m_p - rk_CO_star
        cork_CO_naive = m_p - rk_CO_naive

        if cork_C != expected_corank_C:
            violations["C_p_corank"] += 1
        if cork_DeltaC != expected_corank_C:
            violations["DeltaC_p_corank"] += 1
        if rk_D != rk_C - 1:
            violations["D_p_rank_shift"] += 1
        if cork_Maillet != i_p:
            violations["M_Maillet_corank"] += 1
        if cork_Vor != i_p:
            violations["M_Vor_corank"] += 1
        if cork_CO_star != i_p:
            violations["M_CO_star_corank"] += 1

        # Exact Z-determinant check against h_p^- for 5 <= p <= 67
        if p <= 67:
            h_minus = compute_relative_class_number_exact(p)
            det_CO_star = abs(int(sp.Matrix(M_CO_star.tolist()).det()))
            det_C = int(sp.Matrix(C_p.tolist()).det())
            det_D_core = int(sp.Matrix(D_p[1:, 1:].tolist()).det())
            if det_CO_star != h_minus or det_C != -(2 ** (m_p - 1)) * det_D_core:
                violations["Z_det_h_minus"] += 1
            if p in {5, 7, 17, 31, 37, 59, 67}:
                det_exact_records.append({
                    "p": p,
                    "m_p": m_p,
                    "i_p": i_p,
                    "h_p_minus": h_minus,
                    "abs_det_Z_M_CO_star": det_CO_star,
                    "det_Z_C_p": det_C,
                    "det_Z_D_p_core": det_D_core,
                })

        if p in highlight_set:
            special_records.append({
                "p": p,
                "m_p": m_p,
                "i_p": i_p,
                "irr_2k": [2 * k for k in irr_k],
                "ord_p_2": ord2,
                "ord_p_4": ord4,
                "euler_pseudo_zeros_count": len(euler_zeros),
                "overlap_count": len(overlap),
                "q_p_2_mod_p": int(qp2_mod_p),
                "is_wieferich": bool(is_wieferich),
                "z2_star": z2_star,
                "rank_D_p": rk_D,
                "rank_C_p": rk_C,
                "corank_C_p": cork_C,
                "corank_DeltaC_p": cork_DeltaC,
                "corank_M_Maillet_hat": cork_Maillet,
                "corank_M_Vor": cork_Vor,
                "corank_M_CO_star": cork_CO_star,
                "corank_M_CO_naive_unbordered": cork_CO_naive,
            })

    elapsed = time.time() - t0
    print(f"  -> Part 1 completed in {elapsed:.2f}s. Violations: {violations}")
    print(f"  -> Overlap between I_irr(p) and Z_2^Euler(p) in tested primes: {overlap_irr_euler_primes}")
    for rec in special_records:
        if rec["p"] in {17, 37, 59, 67, 101, 103, 127, 1093, 3511}:
            print(f"     p={rec['p']:4d} (m_p={rec['m_p']:4d}): i(p)={rec['i_p']}, euler_z={rec['euler_pseudo_zeros_count']}, "
                  f"Wieferich={rec['is_wieferich']} (q_p(2)={rec['q_p_2_mod_p']}), z2*={rec['z2_star']} | "
                  f"corank(C_p)={rec['corank_C_p']}, rank(D_p)={rec['rank_D_p']}, corank(M_CO*)={rec['corank_M_CO_star']}, "
                  f"corank(naive_CO)={rec['corank_M_CO_naive_unbordered']}")

    assert all(v == 0 for v in violations.values()), f"Found violations: {violations}"
    return {
        "tested_primes_count": len(test_primes),
        "primes_range": "all odd primes 5 <= p <= 1000 plus Wieferich primes 1093 and 3511",
        "bernoulli_ntt_crosscheck_errors": bernoulli_crosscheck_errors,
        "violations": violations,
        "overlap_irr_euler_primes": overlap_irr_euler_primes,
        "det_exact_records": det_exact_records,
        "special_records": special_records,
    }


def run_part2_farey_submatrices_and_barriers():
    print("[Part 2] Verifying Farey unit-fraction upper-triangular submatrix & probing multi-numerator Farey / submatrix barriers...")
    primes_up_to_1000 = list(sp.primerange(5, 1001))

    # 2A. Verify unit-fraction Farey upper-triangular theorem across ALL 166 odd primes 5 <= p <= 1000
    unit_farey_violations = 0
    unit_farey_samples = []
    for p in primes_up_to_1000:
        r = int(math.isqrt(p // 2))
        _, C_p, DeltaC_p, _, _, _, _ = build_matrices_for_prime(p)
        row_indices = [0] + [(p // (2 * i)) for i in range(2, r + 1)]  # 0-based index in DeltaC_p!
        # Wait: let's check 0-based indexing carefully!
        # In 1-based indexing: row 1 is index 0; row a_i^+ = floor(p/(2i)) + 1 is 0-based index floor(p/(2i))!
        # In DeltaC_p[idx], for idx >= 1 (1-based a = idx + 1), DeltaC_p[idx] = C_p[idx] - C_p[idx - 1] = C_p(a_i^+) - C_p(a_i^-)!
        assert len(set(row_indices)) == r, f"Duplicate rows at p={p}: {row_indices}"
        A_p = DeltaC_p[row_indices, :r]
        # Check strict upper triangularity: below diagonal == 0, diagonal == (-1, +2, ..., +2)
        is_upper = True
        for i_idx in range(r):
            for j_idx in range(i_idx):
                if A_p[i_idx, j_idx] != 0:
                    is_upper = False
            expected_diag = -1 if i_idx == 0 else 2
            if A_p[i_idx, i_idx] != expected_diag:
                is_upper = False
        if not is_upper:
            unit_farey_violations += 1
        if p in {5, 11, 19, 37, 101, 503, 997}:
            unit_farey_samples.append({
                "p": p,
                "r_sqrt_p_half": r,
                "rows_1based": [idx + 1 for idx in row_indices],
                "is_upper_triangular": is_upper,
                "det_Z_exact": f"-2^{r - 1}",
            })
    print(f"  -> Unit-fraction Farey upper-triangular theorem (5 <= p <= 1000, 166 primes): {unit_farey_violations} violations.")
    assert unit_farey_violations == 0

    # 2B. Multi-numerator Farey isolated-pivot upper-triangular max rank vs sqrt(p/2)!
    # Suppose we select ANY subset of rows from DeltaD_p (where row 0 is +1, row a>=1 is D_p[a] - D_p[a-1] in {-1, 0, +1})
    # and ANY subset of columns J subset {1, ..., m_p} that forms a row/col-permuted upper-triangular matrix with +/-1 diagonal (det = +/- 1)!
    # Let's measure the MAXIMUM triangular (peeling / greedy pivot elimination without row combinations) size R_tri(p)
    # and compare with R > (p-1)/4!
    tri_peeling_records = []
    for p in [11, 13, 17, 19, 23, 29, 31, 37, 53, 73, 101, 149, 199, 307, 499]:
        m_p = (p - 1) // 2
        D_p, _, _, _, _, _, _ = build_matrices_for_prime(p)
        DeltaD = np.empty_like(D_p)
        DeltaD[0, :] = 1  # -C_p[0,:] = +1
        DeltaD[1:, :] = D_p[1:, :] - D_p[:-1, :]  # in {-1, 0, +1}

        # Prefix-column upper-triangular capacity: for each column j in 1..m_p, is there a row whose FIRST non-zero entry is at column j?
        first_nz_cols = set()
        for a in range(m_p):
            nz = np.nonzero(DeltaD[a, :])[0]
            if nz.size > 0:
                first_nz_cols.add(int(nz[0]))
        r_prefix_tri = len(first_nz_cols)

        # Also test arbitrary row/column permutation triangular submatrix (iterative degree-1 row/col peeling / greedy max acyclic matching)
        # Note: in any submatrix that is permutation-triangular, there must exist a row with only 1 non-zero in the chosen columns (or col with 1 non-zero).
        # Let's find a large permutation-triangular submatrix by greedy minimum-support row selection:
        avail_rows = list(range(m_p))
        chosen_rows = []
        chosen_cols = []
        used_cols = set()
        # Backward / forward greedy: at step t, pick a row that has AT MOST ONE non-zero among already chosen_cols?
        # Wait: to build a lower-triangular matrix incrementally (adding new row r_t and new pivot col c_t):
        # We need row r_t to be ZERO on all previously chosen_cols, and NON-ZERO on some new col c_t not in chosen_cols!
        rem_rows = set(range(m_p))
        while rem_rows:
            best_r = None
            best_c = None
            best_deg = 10**9
            for r_idx in rem_rows:
                # Must be zero on all chosen_cols
                if chosen_cols and np.any(DeltaD[r_idx, chosen_cols] != 0):
                    continue
                nz_c = [int(c) for c in np.nonzero(DeltaD[r_idx, :])[0] if int(c) not in used_cols]
                if nz_c:
                    # Pick row with smallest total non-zeros to preserve future freedom
                    deg = len(nz_c)
                    if deg < best_deg:
                        best_deg = deg
                        best_r = r_idx
                        best_c = nz_c[0]
            if best_r is None:
                break
            chosen_rows.append(best_r)
            chosen_cols.append(best_c)
            used_cols.add(best_c)
            rem_rows.remove(best_r)

        # Verify det == +/- 1
        sub_tri = DeltaD[np.ix_(chosen_rows, chosen_cols)]
        # Since each added row is 0 on previous chosen_cols and +/-1 on its new pivot col, sub_tri is upper-triangular!
        diag_ok = all(abs(int(sub_tri[k, k])) == 1 and all(sub_tri[k, :k] == 0) for k in range(len(chosen_rows)))
        assert diag_ok

        tri_peeling_records.append({
            "p": p,
            "m_p": m_p,
            "quarter_bound": (p - 1) / 4.0,
            "sqrt_p_half": int(math.isqrt(p // 2)),
            "prefix_first_nonzero_tri_size": r_prefix_tri,
            "greedy_perm_tri_unimodular_size": len(chosen_rows),
            "ratio_perm_tri_to_p": round(len(chosen_rows) / p, 4),
        })
    print("  -> Triangular unimodular submatrix capacities in DeltaD_p:")
    for rec in tri_peeling_records:
        print(f"     p={rec['p']:3d} (m_p={rec['m_p']:3d}, (p-1)/4={rec['quarter_bound']:5.2f}, sqrt(p/2)={rec['sqrt_p_half']:2d}): "
              f"prefix_tri={rec['prefix_first_nonzero_tri_size']:3d}, perm_tri(det=+-1)={rec['greedy_perm_tri_unimodular_size']:3d} ({rec['ratio_perm_tri_to_p']:.4f}*p)")

    # 2C. Exhaustive / Large-sample search on small primes p in {11, 13, 17, 19, 23, 29, 31, 37} for R = floor((p-1)/4) + 1
    # both in raw C_p / DeltaC_p (where 2^{R-1} divides every R x R minor!) AND in reduced DeltaD_p in {-1, 0, +1}!
    small_prime_submatrix_audit = []
    rng = random.Random(20261229)
    for p in [11, 13, 17, 19, 23, 29, 31, 37]:
        m_p = (p - 1) // 2
        R_target = (p - 1) // 4 + 1
        D_p, C_p, DeltaC_p, _, _, _, _ = build_matrices_for_prime(p)
        DeltaD = np.empty_like(D_p)
        DeltaD[0, :] = 1
        DeltaD[1:, :] = D_p[1:, :] - D_p[:-1, :]

        n_comb = math.comb(m_p, R_target)
        total_pairs = n_comb * n_comb
        min_pos_det_DeltaD = None
        max_abs_det_DeltaD = 0
        count_nonzero_lt_p_DeltaD = 0
        count_unimodular_DeltaD = 0
        min_pos_det_C = None
        count_nonzero_lt_p_C = 0

        if total_pairs <= 250000:
            mode = f"EXHAUSTIVE ({total_pairs} minors)"
            row_list = list(itertools.combinations(range(m_p), R_target))
            col_list = row_list
            # Batch determinant computation via float64 rounded to int (for R <= 6 and entries in {-1,0,1}, |det| <= 6^{3} = 216, float64 is 100% exact!)
            for r_comb in row_list:
                sub_rows_D = DeltaD[list(r_comb), :]
                sub_rows_C = C_p[list(r_comb), :]
                # Stack all col combinations
                mats_D = np.array([sub_rows_D[:, list(c_comb)] for c_comb in col_list], dtype=np.float64)
                dets_D = np.rint(np.linalg.det(mats_D)).astype(np.int64)
                abs_D = np.abs(dets_D)
                nz_D = abs_D[abs_D > 0]
                if nz_D.size > 0:
                    mn = int(np.min(nz_D))
                    mx = int(np.max(nz_D))
                    if min_pos_det_DeltaD is None or mn < min_pos_det_DeltaD:
                        min_pos_det_DeltaD = mn
                    if mx > max_abs_det_DeltaD:
                        max_abs_det_DeltaD = mx
                    count_nonzero_lt_p_DeltaD += int(np.sum(nz_D < p))
                    count_unimodular_DeltaD += int(np.sum(nz_D == 1))

                mats_C = np.array([sub_rows_C[:, list(c_comb)] for c_comb in col_list], dtype=np.float64)
                dets_C = np.rint(np.linalg.det(mats_C)).astype(np.int64)
                abs_C = np.abs(dets_C)
                nz_C = abs_C[abs_C > 0]
                if nz_C.size > 0:
                    mn_c = int(np.min(nz_C))
                    if min_pos_det_C is None or mn_c < min_pos_det_C:
                        min_pos_det_C = mn_c
                    count_nonzero_lt_p_C += int(np.sum(nz_C < p))
        else:
            n_samples = 100000
            mode = f"RANDOM_SAMPLE ({n_samples} minors)"
            mats_D = np.empty((2000, R_target, R_target), dtype=np.float64)
            mats_C = np.empty((2000, R_target, R_target), dtype=np.float64)
            for batch in range(n_samples // 2000):
                for s_i in range(2000):
                    rc = rng.sample(range(m_p), R_target)
                    cc = rng.sample(range(m_p), R_target)
                    mats_D[s_i] = DeltaD[np.ix_(rc, cc)]
                    mats_C[s_i] = C_p[np.ix_(rc, cc)]
                abs_D = np.abs(np.rint(np.linalg.det(mats_D)).astype(np.int64))
                nz_D = abs_D[abs_D > 0]
                if nz_D.size > 0:
                    mn = int(np.min(nz_D))
                    mx = int(np.max(nz_D))
                    if min_pos_det_DeltaD is None or mn < min_pos_det_DeltaD:
                        min_pos_det_DeltaD = mn
                    if mx > max_abs_det_DeltaD:
                        max_abs_det_DeltaD = mx
                    count_nonzero_lt_p_DeltaD += int(np.sum(nz_D < p))
                    count_unimodular_DeltaD += int(np.sum(nz_D == 1))

                abs_C = np.abs(np.rint(np.linalg.det(mats_C)).astype(np.int64))
                nz_C = abs_C[abs_C > 0]
                if nz_C.size > 0:
                    mn_c = int(np.min(nz_C))
                    if min_pos_det_C is None or mn_c < min_pos_det_C:
                        min_pos_det_C = mn_c
                    count_nonzero_lt_p_C += int(np.sum(nz_C < p))

        rec = {
            "p": p,
            "m_p": m_p,
            "R_target_gt_quarter": R_target,
            "two_pow_R_minus_1": 2 ** (R_target - 1),
            "mode": mode,
            "C_p_min_pos_det": min_pos_det_C,
            "C_p_count_0_lt_det_lt_p": count_nonzero_lt_p_C,
            "DeltaD_p_min_pos_det": min_pos_det_DeltaD,
            "DeltaD_p_max_abs_det": max_abs_det_DeltaD,
            "DeltaD_p_count_det_eq_1": count_unimodular_DeltaD,
            "DeltaD_p_count_0_lt_det_lt_p": count_nonzero_lt_p_DeltaD,
        }
        small_prime_submatrix_audit.append(rec)
        print(f"     [R > (p-1)/4 probe] p={p:2d}, R={R_target:2d} (2^(R-1)={2**(R_target-1):4d}) [{mode}]: "
              f"C_p min|det|={min_pos_det_C} (#<p: {count_nonzero_lt_p_C}) | "
              f"DeltaD_p min|det|={min_pos_det_DeltaD}, max|det|={max_abs_det_DeltaD}, #(|det|=1)={count_unimodular_DeltaD}, #(|det|<p)={count_nonzero_lt_p_DeltaD}")

    # 2D. Cross-prime dyadic window (X, 2X] shared parameterized Farey submatrix stability test!
    # For dyadic window primes p in (X, 2X], consider parameterized rows a_i(p) = floor(p / (2*i)) + 1 for i = 2..R (plus row 1)
    # on columns 1..R, as R grows from floor(sqrt(X/2)) (barrier!) up to 2*sqrt(X) and X/4!
    dyadic_shared_records = []
    for X in [50, 100, 200, 400]:
        dyadic_primes = list(sp.primerange(X + 1, 2 * X + 1))
        r_safe = int(math.isqrt(X // 2))
        for R_test in [r_safe, int(math.isqrt(X)), int(1.5 * math.isqrt(X)), X // 4]:
            if R_test < 2 or R_test >= (X // 2):
                continue
            distinct_matrices = set()
            upper_tri_count = 0
            nonzero_det_count = 0
            max_share_cluster = {}
            for p in dyadic_primes:
                _, _, DeltaC_p, _, _, _, _ = build_matrices_for_prime(p)
                row_idx = [0] + [p // (2 * i) for i in range(2, R_test + 1)]
                if len(set(row_idx)) < R_test or max(row_idx) >= (p - 1) // 2:
                    mat_bytes = b"DEGENERATE_DUP_ROW"
                    is_up = False
                    nz_det = False
                else:
                    A = DeltaC_p[row_idx, :R_test]
                    mat_bytes = A.tobytes()
                    is_up = all(A[u, v] == 0 for u in range(R_test) for v in range(u)) and (A[0, 0] == -1) and all(A[u, u] == 2 for u in range(1, R_test))
                    # Check mod p rank == R_test
                    nz_det = (mod_rank_numpy(A, p) == R_test)
                distinct_matrices.add(mat_bytes)
                max_share_cluster[mat_bytes] = max_share_cluster.get(mat_bytes, 0) + 1
                if is_up:
                    upper_tri_count += 1
                if nz_det:
                    nonzero_det_count += 1
            largest_cluster = max(max_share_cluster.values())
            rec = {
                "X": X,
                "num_primes": len(dyadic_primes),
                "r_safe_sqrt_X_half": r_safe,
                "R_test": R_test,
                "distinct_matrices_count": len(distinct_matrices),
                "max_primes_sharing_identical_matrix": largest_cluster,
                "share_fraction": round(largest_cluster / len(dyadic_primes), 4),
                "upper_triangular_fraction": round(upper_tri_count / len(dyadic_primes), 4),
                "full_Fp_rank_fraction": round(nonzero_det_count / len(dyadic_primes), 4),
            }
            dyadic_shared_records.append(rec)
            print(f"     [Dyadic (X,2X]=({X},{2*X}], #p={len(dyadic_primes):2d}] R={R_test:3d} (safe={r_safe:2d}): "
                  f"distinct_A={len(distinct_matrices):2d}, max_shared={largest_cluster:2d}/{len(dyadic_primes):2d} ({rec['share_fraction']*100:5.1f}%), "
                  f"upper_tri={rec['upper_triangular_fraction']*100:5.1f}%, full_rank={rec['full_Fp_rank_fraction']*100:5.1f}%")

    return {
        "unit_farey_166_primes_violations": unit_farey_violations,
        "unit_farey_samples": unit_farey_samples,
        "tri_peeling_records": tri_peeling_records,
        "small_prime_submatrix_audit": small_prime_submatrix_audit,
        "dyadic_shared_records": dyadic_shared_records,
    }


def main():
    res1 = run_part1_corank_and_wieferich()
    res2 = run_part2_farey_submatrices_and_barriers()
    out_data = {
        "task_29_1_part1_corank": res1,
        "task_29_1_part2_farey_and_barriers": res2,
    }
    out_path = os.path.join(os.path.dirname(__file__), "out_29_A_demjanenko_maillet_farey.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2, ensure_ascii=False)
    print(f"\n[Saved] {out_path}")


if __name__ == "__main__":
    main()
