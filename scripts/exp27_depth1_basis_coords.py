# -*- coding: utf-8 -*-
r"""
Experiment 27.1o: Expressing K_m(I_w^{nu=0} x I_w^{nu=0}) in the PURE DEPTH-1 BASIS
    D_m := { (), (2), (3), ..., (m) }   (size m, total m * m = m^2 basis elements!!)!

Let's check:
1. Prime factorization of det_QQ G_m^{dep1} := det_QQ K_m(D_m x D_m) for m = 2, 3, 4, 5, 6, 7!
2. Exact coordinates T_{w, m}^{dep1} of every (i, u) in {0..m-1} x I_w^{nu=0}
   with respect to the pure depth-1 basis {0..m-1} x {(), (2), (3), ..., (m)}
   (both in binomial basis b_i(X) AND in monomial basis X^i / i! )!

Sandbox rule: strictly inside ./
"""

import math
import sys
from fractions import Fraction
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones, build_K_matrix_exact
from exp27_filtration_secret import precompute_lam_bl_for_needed
from exp27_det_factorization_probe import exact_det_qq_fast, fmt_factored_rat


def main():
    U6 = [k for k in gen_indices(6) if nu_ones(k) == 0]
    D8 = [()] + [(k,) for k in range(2, 9)]
    pool = list(set(U6) | set(D8))
    needed = set()
    for u in pool:
        for v in pool:
            for s_idx in stuffle_dict(u, v).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 20)

    print("=== 1. Exact Determinant of Pure Depth-1 Core G_m^{dep1} = K_m(D_m x D_m) for m = 2..7 ===")
    for m in range(2, 8):
        Dm = [()] + [(k,) for k in range(2, m + 1)]
        Dm_c = [{k: Fraction(1, 1)} for k in Dm]
        dm_G = build_K_matrix_exact(Dm_c, Dm_c, 1, 1, m, lam_bl)
        det_G = exact_det_qq_fast(dm_G)
        print(f"  m = {m} (size {m*m:2d}x{m*m:2d}, D_{m} = {Dm}):")
        print(f"    det(G_{m}^{{dep1}}) = {fmt_factored_rat(det_G)}")

    print("\n=== 2. Exact Coordinates T_{6, m}^{dep1} of (i, u) in Pure Depth-1 Basis {0..m-1} x D_m ===")
    U6_c = [{k: Fraction(1, 1)} for k in U6]
    for m in [2, 3, 4]:
        Dm = [()] + [(k,) for k in range(2, m + 1)]
        Dm_c = [{k: Fraction(1, 1)} for k in Dm]
        dm_G = build_K_matrix_exact(Dm_c, Dm_c, 1, 1, m, lam_bl)
        dm_cross = build_K_matrix_exact(U6_c, Dm_c, 1, 1, m, lam_bl)
        T_dep1 = dm_cross * dm_G.inv()
        # Verify exact zero error on U6 x U6!
        dm_full = build_K_matrix_exact(U6_c, U6_c, 1, 1, m, lam_bl)
        diff = dm_full - T_dep1 * dm_G * T_dep1.transpose()
        ok = all(x == 0 for r in diff.to_list() for x in r)
        print(f"\n  --- m = {m}, ZERO-ERROR FACTORIZATION VIA D_{m} = {ok}! ---")
        d_labels = [(j, Dm[b]) for j in range(m) for b in range(m)]
        t_lol = T_dep1.to_list()
        for i in range(m):
            for a, u in enumerate(U6):
                if u in Dm:
                    continue
                row_v = t_lol[i * len(U6) + a]
                nz = [(d_labels[c], str(row_v[c])) for c in range(m * m) if row_v[c] != 0]
                if nz:
                    print(f"    b_{i}(X) (x) {str(u):10s} = {nz}")


if __name__ == "__main__":
    main()
