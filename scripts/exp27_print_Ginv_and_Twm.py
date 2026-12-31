# -*- coding: utf-8 -*-
r"""
Experiment 27.1l: Printing G_m^{-1} (Is it an INTEGER matrix?!) and T_{w, m}
for m = 2, 3, 4, 5!

Recall: For m = 2, 3, 4, 5, 6, det(G_m) has numerator +-1!
Just like the inverse of the Hilbert matrix is a pure INTEGER matrix (via shifted Legendre polynomials!),
let's check if G_m^{-1} is an INTEGER matrix and inspect T_{w, m}!

Sandbox rule: strictly inside ./
"""

import sys
from fractions import Fraction

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones, build_K_matrix_exact
from exp27_filtration_secret import precompute_lam_bl_for_needed


def main():
    U6 = [k for k in gen_indices(6) if nu_ones(k) == 0]
    needed = set()
    for u in U6:
        for v in U6:
            for s_idx in stuffle_dict(u, v).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 20)

    B_pool = sorted(U6, key=lambda u: (sum(u), u))
    U6_c = [{k: Fraction(1, 1)} for k in U6]

    for m in [2, 3, 4, 5]:
        Bm = B_pool[:m]
        Bm_c = [{k: Fraction(1, 1)} for k in Bm]
        dm_G = build_K_matrix_exact(Bm_c, Bm_c, 1, 1, m, lam_bl)
        dm_Ginv = dm_G.inv()
        ginv_lol = dm_Ginv.to_list()
        all_int = all(int(x.denominator) == 1 for r in ginv_lol for x in r)
        max_den = max(int(x.denominator) for r in ginv_lol for x in r)
        print(f"\n=== m = {m} (B_{m} = {Bm}, size {m*m}x{m*m}): G_{m}^{{-1}} ALL INTEGERS = {all_int} (max_den = {max_den})! ===")
        if m <= 3:
            labels_B = [(i, Bm[a]) for i in range(m) for a in range(m)]
            print(f"  Labels: {labels_B}")
            for r_idx, r in enumerate(ginv_lol):
                print(f"  Ginv[{str(labels_B[r_idx]):12s}]: {[str(x) for x in r]}")

    # Also check K_{F_{w+1}}(I_w^{nu=0})^{-1} for w = 2, 3, 4, 5!! IS K_{F_{w+1}}^{-1} AN INTEGER MATRIX FOR ALL w?!
    print("\n=== Checking if K_{F_{w+1}}(I_w^{nu=0})^{-1} is a PURE INTEGER MATRIX for w = 2, 3, 4, 5! ===")
    for w in [2, 3, 4, 5]:
        Uw = [k for k in gen_indices(w) if nu_ones(k) == 0]
        Uw_c = [{k: Fraction(1, 1)} for k in Uw]
        m0 = len(Uw)
        dm_K = build_K_matrix_exact(Uw_c, Uw_c, 1, 1, m0, lam_bl)
        dm_Kinv = dm_K.inv()
        kinv_lol = dm_Kinv.to_list()
        all_int = all(int(x.denominator) == 1 for r in kinv_lol for x in r)
        max_den = max(int(x.denominator) for r in kinv_lol for x in r)
        print(f"  w = {w} (m0 = F_{w+1} = {m0}, size {m0*m0}x{m0*m0}): K_{{m0}}^{{-1}} ALL INTEGERS = {all_int} (max_den = {max_den})!!")


if __name__ == "__main__":
    main()
