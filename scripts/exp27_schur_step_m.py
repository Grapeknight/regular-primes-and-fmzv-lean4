# -*- coding: utf-8 -*-
r"""
Experiment 27.1m: Testing the Inductive Block Step from K_{m-1} to K_m!

Note that K_{m-1}(U x U) is LITERALLY a principal submatrix of K_m(U x U)
(corresponding to 0 <= i, j <= m - 2), and K_m adds ONLY the layer i = m - 1 (and j = m - 1):
    K_m = [ K_{m-1}   B_m^T ]
          [ B_m       C_m   ]
Let's check for BOTH U = I_inf^{nu=0} and U = I_w^{nu=0}:
  1. rank(K_{m-1})
  2. rank([K_{m-1} | B_m^T])  --> how many dimensions in B_m lie outside K_{m-1}? (d_1)
  3. rank(Schur complement)   --> d_2, where rank(K_m) = rank(K_{m-1}) + 2*d_1 + d_2!
  4. Rank of the single block row [B_m | C_m] (i.e. fixed i = m - 1, varying u)!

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
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones
from exp27_filtration_secret import gen_no_one_by_codepth, precompute_lam_bl_for_needed


def build_Km_for_pool(U_pool, m, lam_bl):
    C_bin = [[
        [math.comb(l, i) * math.comb(i, i + j - l) for l in range(i + j + 1)]
        for j in range(m)
    ] for i in range(m)]
    A = len(U_pool)
    pair_st = [[stuffle_dict(u, v) for v in U_pool] for u in U_pool]
    # Ordering: group by i = 0, 1, ..., m - 1 so K_{m-1} is top-left (A*(m-1)) x (A*(m-1))!
    rows = []
    for i in range(m):
        for a, u in enumerate(U_pool):
            eu = sum(u) - len(u)
            r = []
            for j in range(m):
                for b, v in enumerate(U_pool):
                    ev = sum(v) - len(v)
                    if eu + ev > i + j:
                        r.append(QQ(0, 1))
                    else:
                        val = Fraction(0, 1)
                        for l in range(max(i, j, eu + ev), i + j + 1):
                            c = C_bin[i][j][l]
                            if c == 0:
                                continue
                            sl = Fraction(0, 1)
                            for s_idx, mult in pair_st[a][b].items():
                                if s_idx:
                                    sl += mult * lam_bl[s_idx][l]
                            val += c * sl
                        r.append(QQ(val.numerator, val.denominator))
            rows.append(r)
    return DomainMatrix(rows, (A * m, A * m), QQ)


def main():
    max_m = 6
    max_e = 2 * max_m - 2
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

    print("=== 1. Inductive Schur Step on Infinite No-One Pool I_inf^{nu=0} for m = 1..5 ===")
    for m in range(2, 6):
        U_m = [u for u in U_all if (sum(u) - len(u)) <= 2 * m - 2]
        A = len(U_m)
        dm_m = build_Km_for_pool(U_m, m, lam_bl)
        cut = A * (m - 1)
        dm_prev = dm_m[:cut, :cut]
        dm_top = dm_m[:cut, :]       # [K_{m-1} | B_m^T]
        dm_bot = dm_m[cut:, :]       # [B_m | C_m] (single i = m - 1 layer!)
        dm_C = dm_m[cut:, cut:]      # C_m

        rk_prev = len(dm_prev.rref()[1])
        rk_top = len(dm_top.rref()[1])
        rk_m = len(dm_m.rref()[1])
        rk_bot = len(dm_bot.rref()[1])
        rk_C = len(dm_C.rref()[1])
        d1 = rk_top - rk_prev
        d2 = rk_m - rk_prev - 2 * d1
        print(f"  m = {m}: rk(K_{m-1})={rk_prev:2d}, rk(K_{m})={rk_m:2d} (gain={rk_m-rk_prev:2d}=2*{d1}+{d2}) | "
              f"d1={d1}, d2={d2} | rk(layer i={m-1})={rk_bot}, rk(C_{m})={rk_C}")

        # Also check rank of EACH individual layer i = 0, 1, ..., m - 1 inside K_m!
        layer_rks = []
        for i_lay in range(m):
            sub_lay = dm_m[i_lay * A:(i_lay + 1) * A, :]
            layer_rks.append(len(sub_lay.rref()[1]))
        print(f"    Individual layer ranks [rk(Row_i) for i=0..{m-1}]: {layer_rks} (sum = {sum(layer_rks)})")

    print("\n=== 2.Wait: Check Individual Indicator Block Ranks [rk(Col_u) for u in I_w^{nu=0}]!! ===")
    for w in [4, 5]:
        Uw = [k for k in gen_indices(w) if nu_ones(k) == 0]
        A = len(Uw)
        for m in range(2, A + 2):
            dm = build_Km_for_pool(Uw, m, lam_bl)
            # Reorder by u first: for each u in Uw, its m rows are [i*A + a for i in range(m)]
            u_rks = []
            for a in range(A):
                rows_u = [dm[i * A + a, :] for i in range(m)]
                # stack
                lol_u = [rows_u[i].to_list()[0] for i in range(m)]
                dm_u = DomainMatrix(lol_u, (m, A * m), QQ)
                u_rks.append(len(dm_u.rref()[1]))
            print(f"  w={w} (A={A}), m={m}: rk(K_m)={len(dm.rref()[1]):2d} | per-u block ranks = {u_rks}")


if __name__ == "__main__":
    main()
