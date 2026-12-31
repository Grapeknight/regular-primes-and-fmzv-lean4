# -*- coding: utf-8 -*-
r"""
Experiment 27.1_NONEMPTY: Checking the Exact Rank of K_m on NON-EMPTY No-One Pool
    I_w^{nu=0} \ { () }   and   D_m \ { () } = { (2), (3), ..., (m) } !
And checking Higher-Depth Filtration:
    What is the rank of K_m restricted to indices with depth >= r (or e(u) >= k)?!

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
from exp21_task2_nullspace_and_low_nu import stuffle_dict, build_K_matrix_exact


def main():
    U_all = gen_no_one_by_codepth(10)
    needed = set()
    for u in U_all:
        eu = sum(u) - len(u)
        for v in U_all:
            ev = sum(v) - len(v)
            if eu + ev <= 10:
                for s_idx in stuffle_dict(u, v).keys():
                    if s_idx:
                        needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 12)

    # Precompute binomial expansion b_i(X) b_j(X) = sum_{l=max(i,j)}^{i+j} c_{i,j,l} b_l(X)
    binom_prod = {}
    for i in range(7):
        for j in range(7):
            # b_i(X) b_j(X) = sum_{r=0}^j binom(i, j-r) binom(i+r, i) b_{i+r}(X) when i>=j
            a, b = max(i, j), min(i, j)
            d = {}
            for r in range(b + 1):
                c = math.comb(a, b - r) * math.comb(a + r, a)
                if c:
                    d[a + r] = QQ(c)
            binom_prod[(i, j)] = d

    def build_K_codepth_safe(sub_u, m):
        A = len(sub_u)
        rows = []
        st_cache = {}
        for u in sub_u:
            for v in sub_u:
                if (sum(u) - len(u)) + (sum(v) - len(v)) <= 2 * m - 2:
                    st_cache[(u, v)] = stuffle_dict(u, v)
        for i in range(m):
            for u in sub_u:
                eu = sum(u) - len(u)
                row = []
                for j in range(m):
                    for v in sub_u:
                        ev = sum(v) - len(v)
                        if eu + ev > i + j:
                            row.append(QQ.zero)
                            continue
                        val = QQ.zero
                        bp = binom_prod[(i, j)]
                        for s_idx, mult in st_cache[(u, v)].items():
                            if not s_idx:
                                continue
                            ls = lam_bl[s_idx]
                            for l, cl in bp.items():
                                if ls[l]:
                                    val += QQ(mult) * cl * QQ(ls[l].numerator, ls[l].denominator)
                        row.append(val)
                rows.append(row)
        return DomainMatrix(rows, (A * m, A * m), QQ)

    for min_e in [0, 1, 2, 3, 4]:
        rks = []
        for m in range(1, 7):
            max_e = max(0, 2 * m - 2 - min_e)
            sub_u = [u for u in U_all if min_e <= (sum(u) - len(u)) <= max_e]
            if not sub_u:
                rks.append(f"m={m}:0")
                continue
            dm = build_K_codepth_safe(sub_u, m)
            rks.append(f"m={m}:{len(dm.rref()[1])}")
        print(f"  Pool {{u in I_inf^{{nu=0}} : e(u) >= {min_e}}}:  " + ",  ".join(rks))

    print("\n--- Pure Depth-1 Pool {d in D_inf : e(d) >= min_e} ---")
    for min_e in [0, 1, 2, 3, 4]:
        rks = []
        for m in range(1, 7):
            sub_u = [()] if min_e == 0 else []
            for a in range(max(2, min_e + 1), 2 * m + 1):
                sub_u.append((a,))
            if not sub_u:
                rks.append(f"m={m}:0")
                continue
            dm = build_K_codepth_safe(sub_u, m)
            rks.append(f"m={m}:{len(dm.rref()[1])}")
        print(f"  Depth-1 {{e(d) >= {min_e}}}:  " + ",  ".join(rks))


if __name__ == "__main__":
    main()
