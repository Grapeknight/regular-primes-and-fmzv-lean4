# -*- coding: utf-8 -*-
r"""
Experiment 27.1e: Dissecting the Exact Block Structure & Identity behind rank(K_m) = m^2
for m = 2, 3, 4, 5, 6, 7 on I_w^{nu=0}!

We test:
1. Rank of each delta = i - e(u) slice and cumulative rank by delta!
2. Rank of K_m restricted to ALL no-one indices with e(u) <= 2m - 2 (the infinite-w limit I_inf^{nu=0}!)
   for m = 1, 2, 3, 4, 5, 6!
3. Check the FIRST m indices of I_w^{nu=0} (ordered by e(u) or wt(u)): is the (m^2 x m^2) principal submatrix
   on the FIRST m indices ALWAYS non-singular of rank m^2?!
4. Most importantly: find the EXACT algebraic characterization of the nullspace of K_m(I_inf^{nu=0})!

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

from exp21_task1_ss_remainder import gen_indices, hoffman_dual
from exp21_task2_nullspace_and_low_nu import (
    stuffle_dict,
    nu_ones,
    build_K_matrix_exact,
)


def gen_no_one_by_codepth(max_e):
    """
    Generate ALL indices u with nu(u) = 0 and co-depth e(u) = wt(u) - dep(u) <= max_e!
    Recall: u = (u_1, ..., u_r) with u_a >= 2 <==> c_a = u_a - 1 >= 1 with sum c_a = e(u)!
    So for e = 0: [()]; for e >= 1: compositions of e (there are 2^{e-1} of them, max weight = 2*e)!
    """
    res = [()]
    for e in range(1, max_e + 1):
        # generate all compositions of e
        comps = [[]]
        for _ in range(e):
            new_comps = []
            for c in comps:
                if not c:
                    new_comps.append([1])
                else:
                    new_comps.append(c + [1])
                    new_comps.append(c[:-1] + [c[-1] + 1])
            comps = new_comps
        # convert c_a to u_a = c_a + 1
        level = [tuple(x + 1 for x in c) for c in comps]
        level.sort(key=lambda u: (sum(u), u))
        res.extend(level)
    return res


def precompute_lam_bl_for_needed(needed_indices, max_l):
    """Fast exact rational Lambda_s(b_l) ONLY for needed indices s (via Hoffman duals)!"""
    # Collect all prefixes of s^v for s in needed_indices
    pref_set = {()}
    duals = {}
    for s in needed_indices:
        if not s:
            continue
        sv = hoffman_dual(s)
        duals[s] = sv
        for r in range(1, len(sv) + 1):
            pref_set.add(sv[:r])
    sorted_prefs = sorted(pref_set, key=lambda g: (len(g), sum(g), g))
    zeta_arr = {(): [Fraction(1, 1)] * (max_l + 3)}
    diff_arr = {}
    for gamma in sorted_prefs:
        if not gamma:
            continue
        pref = gamma[:-1]
        last = gamma[-1]
        z_pref = zeta_arr[pref]
        d_cur = [Fraction(0, 1)] * (max_l + 2)
        z_cur = [Fraction(0, 1)] * (max_l + 3)
        acc = Fraction(0, 1)
        for a in range(1, max_l + 2):
            z_cur[a] = acc
            val = z_pref[a] / Fraction(a ** last, 1)
            d_cur[a] = val
            acc = acc + val
        z_cur[max_l + 2] = acc
        zeta_arr[gamma] = z_cur
        diff_arr[gamma] = d_cur

    lam_bl = {(): [Fraction(0, 1)] * (max_l + 1)}
    for s, sv in duals.items():
        w = sum(s)
        dsv = diff_arr[sv]
        arr = [Fraction(0, 1)] * (max_l + 1)
        for l in range(max_l + 1):
            val = dsv[l + 1]
            if (l + w - 1) % 2 == 1:
                val = -val
            arr[l] = val
        lam_bl[s] = arr
    return lam_bl


def main():
    t0 = time.time()
    print("=== 1. Exact Infinite-Weight Limit K_m(I_inf^{nu=0} x I_inf^{nu=0}) for m = 1..5 ===")
    for m in range(1, 6):
        max_e = max(0, 2 * m - 2)
        U_inf_m = gen_no_one_by_codepth(max_e)
        # Only keep active pairs (i, u) with e(u) <= i + m - 1!
        # Wait: let's build on full U_inf_m first or active rows!
        needed = set()
        for u in U_inf_m:
            eu = sum(u) - len(u)
            for v in U_inf_m:
                ev = sum(v) - len(v)
                if eu + ev <= 2 * m - 2:
                    for s_idx in stuffle_dict(u, v).keys():
                        if s_idx:
                            needed.add(s_idx)
        lam_bl = precompute_lam_bl_for_needed(needed, 2 * m)
        # Build active matrix on R_active = [(i, u) : 0 <= i < m, e(u) <= i + m - 1]
        active = [(i, u) for i in range(m) for u in U_inf_m if (sum(u) - len(u)) <= i + m - 1]
        # Group active by delta = i - e(u) from +(m-1) down to -(m-1)
        active.sort(key=lambda iu: (-(iu[0] - (sum(iu[1]) - len(iu[1]))), iu[0], sum(iu[1]), iu[1]))

        N_act = len(active)
        C_bin = [[
            [math.comb(l, i) * math.comb(i, i + j - l) for l in range(i + j + 1)]
            for j in range(m)
        ] for i in range(m)]

        rows_qq = []
        for (i, u) in active:
            eu = sum(u) - len(u)
            r_qq = []
            for (j, v) in active:
                ev = sum(v) - len(v)
                if eu + ev > i + j:
                    r_qq.append(QQ(0, 1))
                else:
                    val = Fraction(0, 1)
                    st = stuffle_dict(u, v)
                    for l in range(max(i, j, eu + ev), i + j + 1):
                        c_ijl = C_bin[i][j][l]
                        if c_ijl == 0:
                            continue
                        s_l = Fraction(0, 1)
                        for s_idx, mult in st.items():
                            if s_idx:
                                s_l += mult * lam_bl[s_idx][l]
                        val += c_ijl * s_l
                    r_qq.append(QQ(val.numerator, val.denominator))
            rows_qq.append(r_qq)

        dm = DomainMatrix(rows_qq, (N_act, N_act), QQ)
        _, pivs = dm.rref()
        rk_tot = len(pivs)

        # Count pivots in each delta = i - e(u) layer!
        layer_counts = {}
        layer_pivs = {}
        for idx, (i, u) in enumerate(active):
            d = i - (sum(u) - len(u))
            layer_counts[d] = layer_counts.get(d, 0) + 1
            if idx in pivs:
                layer_pivs[d] = layer_pivs.get(d, 0) + 1

        print(f"\n  [m = {m}] Total active (i,u) in I_inf^{{nu=0}}: {N_act}, EXACT RANK = {rk_tot} (m^2 = {m*m})!")
        for d in range(m - 1, -m, -1):
            print(f"    delta = {d:+2d}: total_rows = {layer_counts.get(d,0):3d}, pivot_rank_gain = {layer_pivs.get(d,0):2d}")

        # Print exact pivot list for m = 2, 3, 4 when ordered by delta DESCENDING!
        if m <= 4:
            piv_list = [active[p] for p in pivs]
            print(f"    Pivots (ordered by delta desc): {piv_list}")

    print(f"\nDone in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
