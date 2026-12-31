# -*- coding: utf-8 -*-
r"""
Experiment 27.1h: Exposing the EXACT Column Relation in (H^{(0)} | ... | H^{(L)})
and the EXACT 6 Relations among the 31 (delta >= 0) Rows of K_5(I_inf^{nu=0})!

Seeing this SINGLE identity will reveal the exact characteristic-0 theorem immediately!

Sandbox rule: strictly inside ./
"""

import math
import sys
from fractions import Fraction
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp27_filtration_secret import gen_no_one_by_codepth, precompute_lam_bl_for_needed
from exp21_task2_nullspace_and_low_nu import stuffle_dict


def main():
    max_l = 8
    U_all = gen_no_one_by_codepth(max_l)
    needed = set()
    for u in U_all:
        eu = sum(u) - len(u)
        for v in U_all:
            ev = sum(v) - len(v)
            if eu + ev <= max_l:
                for s_idx in stuffle_dict(u, v).keys():
                    if s_idx:
                        needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, max_l + 1)

    print("=== 1. Exact Column Relations on Bottom Block (e(u) >= k+1) for L = 5, k = 2 ===")
    # Rows: u with 3 <= e(u) <= 5 (4 + 8 + 16 = 28 rows!)
    # Active columns (l, v) with l <= 5 and l - e(v) >= 3 (7 columns!)
    rows_u = [u for u in U_all if 3 <= (sum(u) - len(u)) <= 5]
    cols_lv = [(l, v) for l in range(3, 6) for v in U_all if (sum(v) - len(v)) <= l - 3]
    print(f"  7 active columns for e(u) >= 3, l <= 5: {cols_lv}")

    mat_rows = []
    for u in rows_u:
        r = []
        for (l, v) in cols_lv:
            val = Fraction(0, 1)
            for s_idx, mult in stuffle_dict(u, v).items():
                if s_idx:
                    val += mult * lam_bl[s_idx][l]
            r.append(QQ(val.numerator, val.denominator))
        mat_rows.append(r)

    dm_sub = DomainMatrix(mat_rows, (len(rows_u), len(cols_lv)), QQ)
    print(f"  Rank of 28 x 7 bottom-right block = {len(dm_sub.rref()[1])} / 7!")
    for idx, vec in enumerate(dm_sub.nullspace().to_list()):
        nz = [(cols_lv[c], str(vec[c])) for c in range(len(cols_lv)) if vec[c] != 0]
        print(f"  COLUMN NULL[{idx}]: {nz}")

    print(f"\n=== 2. GLOBAL Column Relations of (l, v) -> Lambda_{{u*v}}(b_l) holding for ALL u in I_inf^{{nu=0}}! ===")
    for L_test in [2, 3, 4, 5]:
        u_list = [u for u in U_all if (sum(u) - len(u)) <= L_test]
        c_list = [(l, v) for l in range(1, L_test + 1) for v in U_all if (sum(v) - len(v)) <= l]
        sub_r = []
        for u in u_list:
            eu = sum(u) - len(u)
            r = []
            for (l, v) in c_list:
                ev = sum(v) - len(v)
                if eu + ev > l:
                    r.append(QQ(0, 1))
                else:
                    val = Fraction(0, 1)
                    for s_idx, mult in stuffle_dict(u, v).items():
                        if s_idx:
                            val += mult * lam_bl[s_idx][l]
                    r.append(QQ(val.numerator, val.denominator))
            sub_r.append(r)
        dm_t = DomainMatrix(sub_r, (len(u_list), len(c_list)), QQ)
        rk_t = len(dm_t.rref()[1])
        ns_t = dm_t.nullspace().to_list()
        print(f"\n  [L = {L_test}] #cols (l,v) = {len(c_list)}, rank = {rk_t}, #column_relations = {len(ns_t)}:")
        for idx, vec in enumerate(ns_t[:10]):
            nz = [(c_list[c], str(vec[c])) for c in range(len(c_list)) if vec[c] != 0]
            print(f"    col_rel[{idx:2d}]: {nz}")


if __name__ == "__main__":
    main()
