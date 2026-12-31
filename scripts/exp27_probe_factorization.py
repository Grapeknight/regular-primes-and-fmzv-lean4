# -*- coding: utf-8 -*-
r"""
Experiment 27.1a (Fast DomainMatrix Edition):
Probing the Exact Characteristic-0 Factorization of No-One Pool
K_m(I_w^{nu=0} x I_w^{nu=0}) over QQ using SymPy DomainMatrix(QQ)!

Goal: Find the exact m^2-dimensional natural basis and factorization
      K_m(I_w^{nu=0} x I_w^{nu=0}) = T_{w,m} * G_m * T_{w,m}^T
that explains why rank_QQ(K_m) = m * min(m, F_{w+1}) for ALL w >= 3 and m >= 2
(and rank = 2m for even m, 2m-1 for odd m at w = 2)!

Sandbox rule: strictly inside ./
"""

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


def frac_to_qq(f):
    return QQ(f.numerator, f.denominator)


def main():
    t0 = time.time()
    lam_bl = precompute_lambda_bl_exact_rational(12, 28)
    print(f"Precomputed lam_bl in {time.time()-t0:.2f}s.")

    print("\n=== 1. Exact QQ Rank Table for w = 2..6 and m = 1..9 (DomainMatrix over QQ) ===")
    for w in [2, 3, 4, 5, 6]:
        Uw = [k for k in gen_indices(w) if nu_ones(k) == 0]
        Uw_c = [{k: Fraction(1, 1)} for k in Uw]
        A = len(Uw)
        ranks = []
        for m in range(1, 10):
            dm = build_K_matrix_exact(Uw_c, Uw_c, 1, 1, m, lam_bl)
            rk = len(dm.rref()[1])
            pred = m * min(m, A) if m >= 2 else 0
            ranks.append(f"m={m}:{rk}/{A*m}")
        print(f"  w={w} (A=F_{w+1}={A:2d}): " + ", ".join(ranks))

    print("\n=== 2. Exact Nullspace of K_m(I_5^{nu=0} x I_5^{nu=0}) (A=8) for m = 1, 2, 3, 4 ===")
    U5 = [k for k in gen_indices(5) if nu_ones(k) == 0]
    U5_c = [{k: Fraction(1, 1)} for k in U5]
    print(f"  U5 = {U5}")

    for m in [1, 2, 3, 4]:
        dm = build_K_matrix_exact(U5_c, U5_c, 1, 1, m, lam_bl)
        ns = dm.nullspace().to_list()
        labels = [(i, U5[a]) for i in range(m) for a in range(len(U5))]
        print(f"\n  --- m = {m}, size {8*m}x{8*m}, rank = {len(dm.rref()[1])}, null_dim = {len(ns)} ---")
        for idx, row in enumerate(ns):
            nz = [(labels[p], str(row[p])) for p in range(len(labels)) if row[p] != 0]
            print(f"    null[{idx:2d}]: {nz}")

    print("\n=== 3. Checking Compare with Truncated Zeta Matrix [zeta_n(u)] and [zeta_n^*(u)]! ===")
    for w_test in [5, 6]:
        Uw = [k for k in gen_indices(w_test) if nu_ones(k) == 0]
        print(f"\n  [w={w_test}, A={len(Uw)}] Uw = {Uw}")
        for u in Uw:
            z_v = [str(zeta_trunc(u, n)) for n in range(1, 7)]
            print(f"    u={str(u):12s} | zeta_1..6(u) = {z_v}")

        for m in [2, 3, 4, 5]:
            # Matrix Z_m of shape A x m: Z_m[a, n-1] = zeta_n(u_a) for n = 1..m!
            Z_rows = [[frac_to_qq(zeta_trunc(u, n)) for n in range(1, m + 1)] for u in Uw]
            dm_Z = DomainMatrix(Z_rows, (len(Uw), m), QQ)
            rk_Z = len(dm_Z.rref()[1])
            ns_Z = dm_Z.transpose().nullspace().to_list()
            print(f"    m={m}: rank([zeta_n(u)]_{{u in U_{w_test}, 1<=n<=m}}) = {rk_Z}/{min(len(Uw), m)}")
            if m <= 4:
                for idx, r_vec in enumerate(ns_Z):
                    nz = [(Uw[a], str(r_vec[a])) for a in range(len(Uw)) if r_vec[a] != 0]
                    print(f"      zeta_left_null[{idx}]: {nz}")


if __name__ == "__main__":
    main()
