# -*- coding: utf-8 -*-
r"""
Experiment 27.1z: Testing the GLOBAL Depth-Reduction Conjecture!

Question: For every L >= 1, do the PURE DEPTH-1 column functionals
    { u |-> Lambda_{u * d}(b_k(X)) : 1 <= k <= L,  d in { (), (2), (3), ..., (k+1) } }
ALREADY span the ENTIRE (1 + floor((L+1)^2 / 4))-dimensional space of ALL functionals
    { u |-> Lambda_{u * v}(b_k(X)) : 1 <= k <= L,  v in I_inf^{nu=0} }
on the infinite no-one pool u in I_inf^{nu=0}?!

Even better: WHICH EXACT (1 + floor((L+1)^2 / 4)) pairs (k, d) form a BASIS?!

Sandbox rule: strictly inside ./
"""

import sys
from fractions import Fraction
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp27_filtration_secret import gen_no_one_by_codepth, precompute_lam_bl_for_needed
from exp21_task2_nullspace_and_low_nu import stuffle_dict


def main():
    max_L = 8
    U_all = gen_no_one_by_codepth(max_L)
    D_all = [()] + [(a,) for a in range(2, max_L + 3)]
    needed = set()
    for u in U_all:
        eu = sum(u) - len(u)
        for v in U_all:
            ev = sum(v) - len(v)
            if eu + ev <= max_L:
                for s_idx in stuffle_dict(u, v).keys():
                    if s_idx:
                        needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, max_L + 1)

    print("=== Testing if PURE DEPTH-1 Columns {(k, d) : d in {(), (2), (3), ...}} Span ALL of (H^(0)|...|H^(L))! ===")
    for L in range(1, max_L + 1):
        U_L = [u for u in U_all if (sum(u) - len(u)) <= L]
        # Pure depth-1 columns (k, d) with 1 <= k <= L and e(d) <= k (plus (0, ()) which is 0, Wait: include (k, (a)) for e(d) <= k!)
        # Wait: what about u = ()? For u = (), Lambda_{() * d}(b_k) = Lambda_d(b_k), which is non-zero!
        # What about v = ()? (k, ()) has Lambda_{u * ()}(b_k) = Lambda_u(b_k), which is 0 at u = ()!
        dep1_cols = [(k, d) for k in range(1, L + 1) for d in ([()] + [(a,) for a in range(2, k + 2)])]
        rows = []
        for u in U_L:
            eu = sum(u) - len(u)
            r = []
            for (k, d) in dep1_cols:
                ed = sum(d) - len(d)
                if eu + ed > k:
                    r.append(QQ(0, 1))
                else:
                    val = Fraction(0, 1)
                    for s_idx, mult in stuffle_dict(u, d).items():
                        if s_idx:
                            val += mult * lam_bl[s_idx][k]
                    r.append(QQ(val.numerator, val.denominator))
            rows.append(r)
        dm_d1 = DomainMatrix(rows, (len(U_L), len(dep1_cols)), QQ)
        _, pivs = dm_d1.rref()
        rk_d1 = len(pivs)
        full_rk = 1 + ((L + 1) ** 2) // 4
        print(f"  L = {L}: #U_L = {len(U_L):3d}, #dep1_cols = {len(dep1_cols):2d} | "
              f"RANK(Pure Depth-1 Cols) = {rk_d1:2d}  vs  FULL JOINT RANK = {full_rk:2d}  (MATCH = {rk_d1 == full_rk})!!")
        if L <= 5:
            print(f"    Pivot (k, d) basis: {[dep1_cols[p] for p in pivs]}")


if __name__ == "__main__":
    main()
