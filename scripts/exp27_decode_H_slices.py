# -*- coding: utf-8 -*-
r"""
Experiment 27.1f: Testing the Rank and Column Space of H^{(l)}_{u, v} := Lambda_{u * v}(b_l(X))
on I_inf^{nu=0} x I_inf^{nu=0} for l = 0, 1, 2, ..., 10!

Wait: Look at (K_m)_{(i, u), (j, v)} = sum_{l = max(i, j)}^{i + j} C_{ij}^l * H^{(l)}_{u, v}!
If H^{(l)} has a miraculous low-rank decomposition in (u, v), we will see it IMMEDIATELY!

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

from exp27_filtration_secret import gen_no_one_by_codepth, precompute_lam_bl_for_needed
from exp21_task2_nullspace_and_low_nu import stuffle_dict


def main():
    max_l = 10
    U_all = gen_no_one_by_codepth(max_l)
    print(f"Generated {len(U_all)} no-one indices with e(u) <= {max_l}.")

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

    print("\n=== 1. Rank of Individual Slice Matrices H^{(l)}_{u, v} = Lambda_{u*v}(b_l(X)) on I_inf^{nu=0} ===")
    H_mats = {}
    for l in range(max_l + 1):
        # Active indices for level l have e(u) <= l
        U_l = [u for u in U_all if (sum(u) - len(u)) <= l]
        n_l = len(U_l)
        rows = []
        for u in U_l:
            eu = sum(u) - len(u)
            r = []
            for v in U_l:
                ev = sum(v) - len(v)
                if eu + ev > l:
                    r.append(QQ(0, 1))
                else:
                    val = Fraction(0, 1)
                    for s_idx, mult in stuffle_dict(u, v).items():
                        if s_idx:
                            val += mult * lam_bl[s_idx][l]
                    r.append(QQ(val.numerator, val.denominator))
            rows.append(r)
        dm_l = DomainMatrix(rows, (n_l, n_l), QQ)
        rk_l = len(dm_l.rref()[1])
        H_mats[l] = (U_l, dm_l)
        print(f"  l = {l:2d}: active indices (e <= {l:2d}) = {n_l:4d},  EXACT RANK(H^({l})) = {rk_l}!")
        if l <= 4:
            print(f"    U_{l} = {U_l}")
            print(f"    H^({l}) = {dm_l.to_Matrix()}")

    print("\n=== 2. Cumulative Joint Column Space of {H^{(0)}, H^{(1)}, ..., H^{(L)}} on I_inf^{nu=0} ===")
    for L in range(1, 9):
        U_L = [u for u in U_all if (sum(u) - len(u)) <= L]
        n_L = len(U_L)
        # Stack H^{(0)}, ..., H^{(L)} horizontally (rows = U_L, cols = (L+1)*n_L)
        stacked_rows = []
        for u in U_L:
            eu = sum(u) - len(u)
            big_r = []
            for l in range(L + 1):
                for v in U_L:
                    ev = sum(v) - len(v)
                    if eu + ev > l:
                        big_r.append(QQ(0, 1))
                    else:
                        val = Fraction(0, 1)
                        for s_idx, mult in stuffle_dict(u, v).items():
                            if s_idx:
                                val += mult * lam_bl[s_idx][l]
                        big_r.append(QQ(val.numerator, val.denominator))
            stacked_rows.append(big_r)
        dm_stack = DomainMatrix(stacked_rows, (n_L, (L + 1) * n_L), QQ)
        rk_joint = len(dm_stack.rref()[1])
        print(f"  Joint rank of (H^(0) | ... | H^({L})) on U_{L} ({n_L:3d} indices): JOINT RANK = {rk_joint}!")


if __name__ == "__main__":
    main()
