# -*- coding: utf-8 -*-
r"""
Experiment 27.1x: Transforming G_m^{dep1} into the Vieta Biorthogonal Basis
    { (), eta_1, eta_2, ..., eta_{m-1} }
where Lambda_{eta_k}(b_l(X)) = delta_{k, l}   for all 1 <= k, l <= m - 1 !!

WAIT A SECOND!! Look at Formula (VIETA-1):
  For a >= 2 (let alpha = a - 1 >= 1):
    sum_{alpha=1}^inf Lambda_{(alpha+1)}(b_l) u^alpha = ( binom(u - 1, l) - (-1)^l ) / (l + 1) !
  Write (binom(u - 1, l) - (-1)^l) / (l + 1) = sum_{alpha=1}^l M_{l, alpha} u^alpha.
  Since M is LOWER-TRIANGULAR with diagonal M_{l, l} = 1 / ((l + 1)!),
  its inverse M^{-1} defines explicit combinations eta_k = sum_{alpha=1}^k (M^{-1})_{alpha, k} (alpha + 1)
  such that Lambda_{eta_k}(b_l) = delta_{k, l} for 1 <= l <= m - 1 !!
Let's see what G_m^{dep1} looks like in the basis { (), eta_1, ..., eta_{m-1} } for m = 2, 3, 4!

Sandbox rule: strictly inside ./
"""

import math
import sys
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task2_nullspace_and_low_nu import stuffle_dict, build_K_matrix_exact
from exp27_filtration_secret import precompute_lam_bl_for_needed
from exp27_det_factorization_probe import exact_det_qq_fast, fmt_factored_rat


def main():
    D8 = [()] + [(k,) for k in range(2, 9)]
    needed = set()
    for a in D8:
        for b in D8:
            for s_idx in stuffle_dict(a, b).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 16)

    for m in [2, 3, 4]:
        # Build (m-1) x (m-1) matrix L_mat[alpha-1, l-1] = Lambda_{(alpha+1)}(b_l) for 1 <= alpha, l <= m-1
        L_rows = []
        for alpha in range(1, m):
            L_rows.append([QQ(lam_bl[(alpha + 1,)][l].numerator, lam_bl[(alpha + 1,)][l].denominator)
                           for l in range(1, m)])
        dm_L = DomainMatrix(L_rows, (m - 1, m - 1), QQ)
        # Note: L_rows is UPPER triangular (since alpha > l => Lambda_{(alpha+1)}(b_l) = 0) with diagonal (-1)^0 / (l+1)!
        # Wait: Lambda_{(l+1)}(b_l) = + 1 / (l + 1)! !
        # Define eta_k (for k = 1..m-1) as rows of dm_L^{-1}: sum_{alpha} (L^{-1})_{k, alpha} * Lambda_{(alpha+1)}(b_l) = delta_{k, l}!
        L_inv = dm_L.inv().to_list()
        eta_combos = [{(): Fraction(1, 1)}]
        for k_idx in range(m - 1):
            d = {}
            for a_idx in range(m - 1):
                c = L_inv[k_idx][a_idx]
                if c != 0:
                    d[(a_idx + 2,)] = Fraction(int(c.numerator), int(c.denominator))
            eta_combos.append(d)

        dm_K_eta = build_K_matrix_exact(eta_combos, eta_combos, 1, 1, m, lam_bl)
        det_eta = exact_det_qq_fast(dm_K_eta)
        print(f"\n=== m = {m}: Basis {{(), eta_1..eta_{m-1}}}, det = {fmt_factored_rat(det_eta)} ===")
        for k_idx in range(1, m):
            print(f"  eta_{k_idx} = { {k: str(v) for k, v in eta_combos[k_idx].items()} }")

        # Print block structure of dm_K_eta grouped by indicator first (0 = (), 1..m-1 = eta_k), then i = 0..m-1!
        k_lol = dm_K_eta.to_list()
        # Reorder indices so block 0 is { (i, ()) : i = 0..m-1 }, and block 1..m-1 is { (i, eta_k) }!
        print(f"  Block ( (), eta_k ) for i = 0..{m-1} vs j = 0..{m-1}:")
        for k_idx in range(1, m):
            blk = [[str(k_lol[i * m + 0][j * m + k_idx]) for j in range(m)] for i in range(m)]
            print(f"    ( (), eta_{k_idx} ): {blk}")


if __name__ == "__main__":
    main()
