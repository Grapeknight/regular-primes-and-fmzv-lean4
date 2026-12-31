# -*- coding: utf-8 -*-
r"""
Experiment 27.2B: Uncovering the Canonical Map into Q^{m^2}!
1. What are the coordinates of HIGHER pure depth-1 elements b_i(X) (x) (m+1), (m+2), ...
   in the basis {0..m-1} x D_m (for m = 2, 3, 4)?!
2. What is the EXACT relation between (2, 2) and depth-1 elements across ALL m = 2, 3, 4, 5
   before truncating to D_m (i.e., is there an m-INDEPENDENT identity in K_m, or an m-dependent
   projection of a FIXED universal object)?!
3. Check the action of D_Euler(P)(X) = (X+1)P(X+1) - X P(X) on K_m!

Sandbox rule: strictly inside ./
"""

import math
import sys
from fractions import Fraction
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task2_nullspace_and_low_nu import stuffle_dict, build_K_matrix_exact
from exp27_filtration_secret import gen_no_one_by_codepth, precompute_lam_bl_for_needed


def main():
    U_all = gen_no_one_by_codepth(9)
    needed = set()
    for u in U_all:
        eu = sum(u) - len(u)
        for v in U_all:
            ev = sum(v) - len(v)
            if eu + ev <= 10:
                for s_idx in stuffle_dict(u, v).keys():
                    if s_idx:
                        needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 14)

    print("=== 1. Coordinates of Higher Pure Depth-1 Elements (m+1), (m+2), ... in Basis D_m! ===")
    for m in [2, 3, 4]:
        Dm = [()] + [(a,) for a in range(2, m + 1)]
        extra_D = [(a,) for a in range(m + 1, 2 * m + 1)]
        Dm_c = [{k: Fraction(1, 1)} for k in Dm]
        ex_c = [{k: Fraction(1, 1)} for k in extra_D]
        dm_G = build_K_matrix_exact(Dm_c, Dm_c, 1, 1, m, lam_bl)
        dm_cross = build_K_matrix_exact(ex_c, Dm_c, 1, 1, m, lam_bl)
        T_ex = (dm_cross * dm_G.inv()).to_list()
        d_labels = [(j, Dm[b]) for j in range(m) for b in range(m)]
        print(f"\n  --- m = {m} (D_{m} = {Dm}) ---")
        for u_idx, u in enumerate(extra_D):
            for i in range(m):
                r = T_ex[i * len(extra_D) + u_idx]
                nz = [(d_labels[c], str(r[c])) for c in range(m * m) if r[c] != 0]
                if nz:
                    print(f"    b_{i}(X) (x) {str(u):6s} = {nz}")

    print("\n=== 2. Check if EVERY Higher-Depth Element Has an m-INDEPENDENT Pure Depth-1 Expansion! ===")
    # WAIT A SECOND!!
    # Earlier, when m = 4, (2, 2) used (2), (3), (4); when m = 5, (2, 2) used (2), (3), (4), (5)!
    # WHY did the coordinates of b_0(X) (x) (2, 2) change from m = 4 to m = 5?!
    # Because in m = 5, b_0(X) (x) (2, 2) ACTUALLY HAS NON-ZERO PAIRING up to e(v) <= 4 (i.e. up to (5) or (6)),
    # AND in m = 4, (5), (6), (7)... were folded back into D_4 = {(), (2), (3), (4)} via Step 1 above!!
    # HOLD EVERYTHING!! TEST THAT RIGHT NOW!!
    # Does b_i(X) (x) (2, 2) equal an EXACT FINITE (or universal power-series) linear combination of
    #   { b_j(X) (x) (a) : 0 <= j <= i,  a >= 2 }
    # INDEPENDENT OF m (valid simultaneously for ALL m >= 1 when paired against ALL (k, v) with k < m)??!!
    # Wait: for b_0(X) (x) (2, 2) (i = 0!), let's check if Lambda_{(2,2) * v}(b_k(X)) can be expressed as a
    # universal combination of Lambda_{(a) * v}(b_j(X)) for ALL k <= 8 and ALL v in I_inf^{nu=0}!!
    print("  Testing universal (m-independent!) expansion of Lambda_{(2,2) * v}(b_k(X)) in Pure Depth-1 slices:")
    U_test = [v for v in U_all if (sum(v) - len(v)) <= 8]
    for k in range(1, 8):
        # Target row vector over v in U_test: v |-> Lambda_{(2,2) * v}(b_k)
        target = []
        for v in U_test:
            if 2 + (sum(v) - len(v)) > k:
                target.append(QQ.zero)
            else:
                val = sum(mult * lam_bl[s][k] for s, mult in stuffle_dict((2, 2), v).items() if s)
                target.append(QQ(val.numerator, val.denominator))
        # Candidate basis: (j, d) with 1 <= j <= k and d in {(), (2), ..., (j+1)}
        cands = []
        cand_rows = []
        for j in range(1, k + 1):
            for d in ([()] + [(a,) for a in range(2, j + 2)]):
                ed = sum(d) - len(d)
                row_d = []
                for v in U_test:
                    if ed + (sum(v) - len(v)) > j:
                        row_d.append(QQ.zero)
                    else:
                        val = sum(mult * lam_bl[s][j] for s, mult in stuffle_dict(d, v).items() if s)
                        row_d.append(QQ(val.numerator, val.denominator))
                cands.append((j, d))
                cand_rows.append(row_d)
        # Solve cand_rows^T * x = target^T! (First restrict to pivot rows of cand_rows!)
        dm_C = DomainMatrix(cand_rows, (len(cands), len(U_test)), QQ)
        _, piv_cols = dm_C.transpose().rref()
        indep_cands = [cands[p] for p in piv_cols]
        indep_rows = [cand_rows[p] for p in piv_cols]
        # Solve indep_rows^T * coeff = target^T via rref of augmented matrix [indep_rows^T | target^T]
        aug = [ [indep_rows[r][c] for r in range(len(indep_cands))] + [target[c]] for c in range(len(U_test)) ]
        dm_aug = DomainMatrix(aug, (len(U_test), len(indep_cands) + 1), QQ)
        rref_aug, piv_aug = dm_aug.rref()
        consistent = (len(piv_aug) == 0 or piv_aug[-1] < len(indep_cands))
        rref_lol = rref_aug.to_list()
        sol = []
        for idx_c, p_col in enumerate(piv_aug):
            val_c = rref_lol[idx_c][-1]
            if val_c != 0:
                sol.append((indep_cands[p_col], str(val_c)))
        print(f"    k = {k} (consistent={consistent}): Lambda_{{(2,2)*v}}(b_{k}) = {sol}")


if __name__ == "__main__":
    main()
