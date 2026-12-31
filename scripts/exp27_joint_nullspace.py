# -*- coding: utf-8 -*-
r"""
Experiment 27.1g: Printing the EXACT Left Nullspace of (H^{(0)} | ... | H^{(L)})
and the Exact m^2 Basis Representation!

WAIT A SECOND: We just found by hand that (4) + 2*(2,3) + 4*(3,2) + 8*(2,2,2)
is annihilated by H^{(0)}, ..., H^{(4)}! Let's check up to what L it is annihilated,
and print ALL nullspace vectors of (H^{(0)} | ... | H^{(L)}) for L = 2..6!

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
    max_l = 7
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

    for L in range(2, 7):
        U_L = [u for u in U_all if (sum(u) - len(u)) <= L]
        n_L = len(U_L)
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
        ns = dm_stack.transpose().nullspace().to_list()
        print(f"\n=== L = {L} (n_L = {n_L}, Joint Rank = {n_L - len(ns)}, Null Dim = {len(ns)}) ===")
        for idx, vec in enumerate(ns[:12]):
            nz = [(U_L[a], str(vec[a])) for a in range(n_L) if vec[a] != 0]
            print(f"  null[{idx:2d}]: {nz}")

    # Check Lambda_{xi_3}(b_l) for l = 0..7 where xi_3 = (4) + 2*(2,3) + 4*(3,2) + 8*(2,2,2)!
    xi3 = { (4,): 1, (2, 3): 2, (3, 2): 4, (2, 2, 2): 8 }
    vals = [sum(c * lam_bl[k][l] for k, c in xi3.items()) for l in range(max_l + 1)]
    print(f"\nCheck Lambda_{{xi_3}}(b_0..{max_l}) for xi_3 = (4) + 2(2,3) + 4(3,2) + 8(2,2,2):")
    print(f"  {[str(v) for v in vals]}")


if __name__ == "__main__":
    main()
