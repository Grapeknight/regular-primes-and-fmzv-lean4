# -*- coding: utf-8 -*-
r"""
Experiment 27.1w: Printing the EXACT 6 Linear Relations among the 31 Rows of R_{>=0}
(where i >= e(u)) in K_5(I_inf^{nu=0} x I_inf^{nu=0})!

Recall:
- At m = 3: |R_{>=0}| = 7 < 9, all 7 are linearly independent!
- At m = 4: |R_{>=0}| = 15 < 16, all 15 are linearly independent!
- At m = 5: |R_{>=0}| = 31 > 25, and its rank inside K_5(I_inf^{nu=0}) is EXACTLY 25!!
  So there are EXACTLY 31 - 25 = 6 linear relations among the 31 elements of R_{>=0}!
Let's print those 6 exact relations in Divided-Power Basis p_i(X) = X^i / i! (or b_i(X))!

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
    m = 5
    max_e = 2 * m - 2  # 8
    U_all = gen_no_one_by_codepth(max_e)
    needed = set()
    for u in U_all:
        eu = sum(u) - len(u)
        for v in U_all:
            ev = sum(v) - len(v)
            if eu + ev <= max_e:
                for s_idx in stuffle_dict(u, v).keys():
                    if s_idx:
                        needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, max_e + 1)

    C_bin = [[
        [math.comb(l, i) * math.comb(i, i + j - l) for l in range(i + j + 1)]
        for j in range(m)
    ] for i in range(m)]

    # Rows: ONLY the 31 rows of R_{>=0} = {(i, u) : 0 <= e(u) <= i < 5}!
    R_ge0 = [(i, u) for i in range(m) for u in U_all if (sum(u) - len(u)) <= i]
    # Columns: ALL 496 active columns {(j, v) : 0 <= j < 5, e(v) <= j + 4}!
    C_act = [(j, v) for j in range(m) for v in U_all if (sum(v) - len(v)) <= j + m - 1]
    print(f"m = 5: |R_{{>=0}}| = {len(R_ge0)}, |C_act| = {len(C_act)}")

    rows = []
    for (i, u) in R_ge0:
        eu = sum(u) - len(u)
        r = []
        for (j, v) in C_act:
            ev = sum(v) - len(v)
            if eu + ev > i + j:
                r.append(QQ(0, 1))
            else:
                val = Fraction(0, 1)
                st = stuffle_dict(u, v)
                for l in range(max(i, j, eu + ev), i + j + 1):
                    c = C_bin[i][j][l]
                    if c == 0:
                        continue
                    sl = Fraction(0, 1)
                    for s_idx, mult in st.items():
                        if s_idx:
                            sl += mult * lam_bl[s_idx][l]
                    val += c * sl
                r.append(QQ(val.numerator, val.denominator))
        rows.append(r)

    dm = DomainMatrix(rows, (len(R_ge0), len(C_act)), QQ)
    ns = dm.transpose().nullspace().to_list()
    print(f"Rank of R_{{>=0}} rows = {len(R_ge0) - len(ns)} (Null Dim = {len(ns)}):")
    for idx, vec in enumerate(ns):
        nz = [(R_ge0[p], str(vec[p])) for p in range(len(R_ge0)) if vec[p] != 0]
        print(f"  rel[{idx}]: {nz}")


if __name__ == "__main__":
    main()
