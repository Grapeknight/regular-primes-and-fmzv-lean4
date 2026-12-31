# -*- coding: utf-8 -*-
r"""
Experiment 27.1p: Inspecting the Exact Unimodular/Triangular Transformation T_{w, F_{w+1}}^{dep1}
for w = 4 (25x25, det = +-1/3^4!!) and w = 5 (64x64)!!

WE JUST DISCOVERED FOR w = 4 (m0 = 5):
  det K_5(I_4^{nu=0}) = +1 / (2^109 * 3^54 * 5^25 * 7^9)
  det K_5(D_5)        = +1 / (2^109 * 3^46 * 5^25 * 7^9)
  ===> (det T_{4, 5}^{dep1})^2 = 1 / 3^8  ===>  det T_{4, 5}^{dep1} = +- 1 / 3^4 !!
ALL powers of 2, 5, 7 CANCELLED COMPLETELY!
Let's check w = 5 (m0 = 8, 64x64) and print T_{4, 5}^{dep1} to see WHY!

Sandbox rule: strictly inside ./
"""

import sys
from fractions import Fraction

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones, build_K_matrix_exact
from exp27_filtration_secret import precompute_lam_bl_for_needed
from exp27_det_factorization_probe import exact_det_qq_fast, fmt_factored_rat


def main():
    U5 = [k for k in gen_indices(5) if nu_ones(k) == 0]
    D8 = [()] + [(k,) for k in range(2, 9)]
    pool = list(set(U5) | set(D8))
    needed = set()
    for u in pool:
        for v in pool:
            for s_idx in stuffle_dict(u, v).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 18)

    print("=== 1. Comparing det K_8(I_5^{nu=0}) vs det K_8(D_8) (64 x 64) ===")
    U5_c = [{k: Fraction(1, 1)} for k in U5]
    D8_c = [{k: Fraction(1, 1)} for k in D8]
    dm_K8 = build_K_matrix_exact(U5_c, U5_c, 1, 1, 8, lam_bl)
    dm_G8 = build_K_matrix_exact(D8_c, D8_c, 1, 1, 8, lam_bl)
    det_K8 = exact_det_qq_fast(dm_K8)
    det_G8 = exact_det_qq_fast(dm_G8)
    ratio8 = det_K8 / det_G8
    print(f"  det K_8(I_5^{{nu=0}}) = {fmt_factored_rat(det_K8)}")
    print(f"  det K_8(D_8)          = {fmt_factored_rat(det_G8)}")
    print(f"  (det T_{{5, 8}})^2      = {fmt_factored_rat(ratio8)}")

    print("\n=== 2. Printing the Non-Identity Rows of T_{4, 5}^{dep1} (25 x 25, U4 -> D5)! ===")
    U4 = [k for k in gen_indices(4) if nu_ones(k) == 0]  # [(), (2,), (3,), (2,2), (4,)]
    D5 = [()] + [(k,) for k in range(2, 6)]              # [(), (2,), (3,), (4,), (5,)]
    U4_c = [{k: Fraction(1, 1)} for k in U4]
    D5_c = [{k: Fraction(1, 1)} for k in D5]
    dm_G5 = build_K_matrix_exact(D5_c, D5_c, 1, 1, 5, lam_bl)
    dm_cross5 = build_K_matrix_exact(U4_c, D5_c, 1, 1, 5, lam_bl)
    T_45 = dm_cross5 * dm_G5.inv()
    det_T45 = exact_det_qq_fast(T_45)
    print(f"  Exact det(T_{{4, 5}}) = {det_T45} = {fmt_factored_rat(det_T45)}")
    # Note: (), (2), (3), (4) are ALREADY in D5! So 20 of the 25 rows of T_{4, 5} are literally IDENTITY vectors!
    # ONLY the 5 rows corresponding to u = (2, 2) (for i = 0, 1, 2, 3, 4) are non-trivial,
    # and their 5x5 minor on the missing column {(i, (5)) : i = 0..4} equals det(T_{4, 5}) = +- 1/81!!
    d5_labels = [(j, D5[b]) for j in range(5) for b in range(5)]
    t_lol = T_45.to_list()
    idx_22 = U4.index((2, 2))
    idx_5 = D5.index((5,))
    print("\n  The 5 rows for u = (2, 2) (i = 0..4):")
    sub_5x5 = []
    for i in range(5):
        r = t_lol[i * 5 + idx_22]
        nz = [(d5_labels[c], str(r[c])) for c in range(25) if r[c] != 0]
        print(f"    b_{i}(X) (x) (2, 2) = {nz}")
        sub_5x5.append([str(r[j * 5 + idx_5]) for j in range(5)])
    print("\n  5x5 submatrix of coefficients of [b_j(X) (x) (5,)] in [b_i(X) (x) (2, 2)]:")
    for i in range(5):
        print(f"    i={i}: {sub_5x5[i]}")


if __name__ == "__main__":
    main()
