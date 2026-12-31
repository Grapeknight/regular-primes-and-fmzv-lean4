# -*- coding: utf-8 -*-
r"""
Experiment 27.1b: Uncovering the Exact Characteristic-0 Formula for Lambda_{u*v}(b_i(X) b_j(X))
and the m^2 Factorization of K_m(I_w^{nu=0} x I_w^{nu=0})!

Sandbox rule: strictly inside ./
"""

import math
import sys
import time
from fractions import Fraction
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices, hoffman_dual
from exp21_task2_nullspace_and_low_nu import (
    stuffle_dict,
    nu_ones,
    precompute_lambda_bl_exact_rational,
    build_K_matrix_exact,
)


def frac_to_qq(f):
    return QQ(f.numerator, f.denominator)


def zeta_trunc(u, n):
    if not u:
        return Fraction(1, 1)
    if n <= len(u):
        return Fraction(0, 1)
    res = Fraction(0, 1)
    last = u[-1]
    pref = u[:-1]
    for nr in range(1, n):
        res += zeta_trunc(pref, nr) / Fraction(nr ** last, 1)
    return res


def zeta_star_trunc(u, n):
    if not u:
        return Fraction(1, 1)
    if n <= 1:
        return Fraction(0, 1)
    res = Fraction(0, 1)
    last = u[-1]
    pref = u[:-1]
    for nr in range(1, n):
        res += zeta_star_trunc(pref, nr + 1) / Fraction(nr ** last, 1)
    return res


def main():
    lam_bl = precompute_lambda_bl_exact_rational(14, 30)

    print("=== 1. Testing Hoffman / Kawashima Binomial Inversion Identities on Lambda_k(b_l) ===")
    test_ks = [(1,), (2,), (1, 1), (3,), (1, 2), (2, 1), (2, 2), (4,), (2, 3), (3, 2)]
    for k in test_ks:
        # Test A: sum_{l=0}^{N-1} binom(N-1, l) * (-1)^l * (zeta_{l+2}(k^v) - zeta_{l+1}(k^v))
        # Recall Hoffman 2004 Theorem 4.2:
        # sum_{n=1}^N (-1)^{n-1} binom(N, n) zeta_n^*(k) = ??? or delta_N(k^v) = ???
        vals_A = []
        vals_B = []
        for N in range(1, 7):
            # Hoffman inversion: what is sum_{a=1}^N (-1)^{a-1} binom(N, a) (zeta_{a+1}(k^v) - zeta_a(k^v))?
            sA = sum(
                Fraction((-1) ** (a - 1) * math.comb(N, a), 1)
                * ( (-1) ** (a - 1 + sum(k) - 1) * lam_bl[k][a - 1] )
                for a in range(1, N + 1)
            )
            # Wait: what is Lambda_k(binom(N - 1 - X, ...)) or Lambda_k(b_l(-X))?
            # Let's evaluate Lambda_k(P_N(X)) for P_N(X) = binom(X + N, N) or binom(N - 1 - X, ...)!
            # Recall b_l(-n) = (-1)^l binom(n + l - 1, l)! That's infinite sum!
            # What about P(X) = binom(N - 1, X)? Not a polynomial!
            # What about evaluating sum_{l=0}^{N-1} binom(N-1, l) Lambda_k(b_l(X)) = Lambda_k((1 + 1)^... no, sum_{l=0}^M binom(M, l) b_l(X) = binom(X + M, M)?? No, Vandermonde: sum_{l=0}^M binom(M, M-l) binom(X, l) = binom(X + M, M)!)
            sB = sum(Fraction(math.comb(N - 1, l), 1) * lam_bl[k][l] for l in range(N))
            vals_A.append(str(sA))
            vals_B.append(str(sB))
        z_diff = [str(zeta_trunc(k, N + 1) - zeta_trunc(k, N)) for N in range(1, 7)]
        zs_diff = [str(zeta_star_trunc(k, N + 1) - zeta_star_trunc(k, N)) for N in range(1, 7)]
        print(f"  k={str(k):8s}:")
        print(f"    sum (-1)^(a-1) C(N,a) Delta_a(k^v) = {vals_A}")
        print(f"    Delta_N(k)                         = {z_diff}")
        print(f"    Delta_N^*(k)                       = {zs_diff}")
        print(f"    sum C(N-1,l) Lambda_k(b_l)         = {vals_B}")

    print("\n=== 2. Pivot Basis & Schur Factorization of K_m(I_6^{nu=0} x I_6^{nu=0}) for m = 2, 3, 4, 5 ===")
    U6 = [k for k in gen_indices(6) if nu_ones(k) == 0]
    U6_c = [{k: Fraction(1, 1)} for k in U6]
    A6 = len(U6)  # 13

    for m in [2, 3, 4, 5]:
        dm = build_K_matrix_exact(U6_c, U6_c, 1, 1, m, lam_bl)
        rref_dm, pivots = dm.rref()
        labels = [(i, U6[a]) for i in range(m) for a in range(A6)]
        piv_labels = [labels[p] for p in pivots]
        print(f"\n  [m = {m}] rank = {len(pivots)} (m^2 = {m*m}), first {len(pivots)} pivot columns:")
        print(f"    pivots = {piv_labels}")
        # Check which indices u appear in the pivot basis!
        u_in_piv = sorted(set(u for _, u in piv_labels), key=lambda x: (sum(x), x))
        print(f"    distinct u in pivots ({len(u_in_piv)}): {u_in_piv}")
        # Check if the m x m block of the FIRST m indices of U6 (ordered by (wt(u), u)) has FULL RANK m^2!!
        Um_first = U6[:m]
        Um_c = [{k: Fraction(1, 1)} for k in Um_first]
        dm_sub = build_K_matrix_exact(Um_c, Um_c, 1, 1, m, lam_bl)
        rk_sub = len(dm_sub.rref()[1])
        print(f"    Submatrix on FIRST m={m} indices {Um_first} (size {m*m}x{m*m}): rank = {rk_sub}/{m*m}!")

    print("\n=== 3. CRITICAL TEST: Why do ALL rows (i, u) collapse onto an m^2-dimensional space?! ===")
    # Wait: look at RREF of K_m for m = 3 on U6 (39 x 39, rank 9)!
    # Each column (j, v) is a linear combination of the 9 pivot columns!
    # Let's print how (j, v) for j = 0, 1, 2 and ALL v in U6 is expressed in terms of the 9 pivot columns!
    m = 3
    dm3 = build_K_matrix_exact(U6_c, U6_c, 1, 1, m, lam_bl)
    rref3, piv3 = dm3.rref()
    labels3 = [(i, U6[a]) for i in range(m) for a in range(A6)]
    piv_labels3 = [labels3[p] for p in piv3]
    rref_lol = rref3.to_list()
    print(f"\n  [m = 3 RREF Coordinates of every (j, v) in terms of 9 pivots {piv_labels3}]:")
    for col_idx, lbl in enumerate(labels3):
        if col_idx in piv3:
            continue
        expr = [(piv_labels3[r], str(rref_lol[r][col_idx])) for r in range(len(piv3)) if rref_lol[r][col_idx] != 0]
        print(f"    col {str(lbl):18s} = {expr}")


if __name__ == "__main__":
    main()
