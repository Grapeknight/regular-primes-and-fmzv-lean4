# -*- coding: utf-8 -*-
r"""
Experiment 27.1d: Testing the EXACT Characteristic-0 Kawashima / Hoffman Inversion Formula
for Lambda_k(b_j(X)) in terms of zeta_n(k) / zeta_n^*(k)!

Sandbox rule: strictly inside ./
"""

import math
import sys
from fractions import Fraction

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices, hoffman_dual
from exp21_task2_nullspace_and_low_nu import precompute_lambda_bl_exact_rational, nu_ones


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
    lam_bl = precompute_lambda_bl_exact_rational(8, 15)
    test_ks = [(1,), (2,), (1, 1), (3,), (1, 2), (2, 1), (2, 2), (4,), (2, 3), (3, 2), (2, 2, 2)]

    print("=== Testing Binomial Sums of zeta_n(k) and zeta_n^*(k) vs Lambda_k(b_j) ===")
    for k in test_ks:
        lam_row = [lam_bl[k][j] for j in range(6)]
        # Formula 1: sum_{n=1}^{j+1} (-1)^{n-1} binom(j+1, n) zeta_n(k) / (j+1)? Or binom(j, n-1)?
        f1 = [sum(Fraction((-1)**(n-1) * math.comb(j+1, n), 1) * zeta_trunc(k, n) for n in range(1, j+2)) for j in range(6)]
        f2 = [sum(Fraction((-1)**(n-1) * math.comb(j, n-1), 1) * zeta_trunc(k, n) for n in range(1, j+2)) for j in range(6)]
        f3 = [sum(Fraction((-1)**(n-1) * math.comb(j+1, n), j+1) * zeta_trunc(k, n+1) for n in range(1, j+2)) for j in range(6)]
        f4 = [sum(Fraction((-1)**(n-1) * math.comb(j, n-1), n) * zeta_star_trunc(k, n+1) for n in range(1, j+2)) for j in range(6)]
        f5 = [sum(Fraction((-1)**(n-1) * math.comb(j+1, n), 1) * zeta_star_trunc(k, n+1) for n in range(1, j+2)) for j in range(6)]
        print(f"\nk = {k} (wt={sum(k)}, rev={tuple(reversed(k))}):")
        print(f"  Lambda_k(b_0..5)                            = {[str(x) for x in lam_row]}")
        print(f"  sum_{{n=1}}^{{j+1}} (-1)^(n-1) C(j+1,n) zeta_n     = {[str(x) for x in f1]}")
        print(f"  sum_{{n=1}}^{{j+1}} (-1)^(n-1) C(j,n-1) zeta_n     = {[str(x) for x in f2]}")
        print(f"  sum_{{n=1}}^{{j+1}} (-1)^(n-1) C(j+1,n)/(j+1) z_{{n+1}} = {[str(x) for x in f3]}")
        print(f"  sum_{{n=1}}^{{j+1}} (-1)^(n-1) C(j,n-1)/n z*_{{n+1}} = {[str(x) for x in f4]}")
        print(f"  sum_{{n=1}}^{{j+1}} (-1)^(n-1) C(j+1,n) z*_{{n+1}}   = {[str(x) for x in f5]}")


if __name__ == "__main__":
    main()
