# -*- coding: utf-8 -*-
r"""
Experiment 27.1u: Testing ALL m-element subsets U of I_6^{nu=0} (A = 13) for m = 2, 3, 4!
Which m-element subsets U of I_6^{nu=0} satisfy det_QQ K_m(U x U) != 0 (full rank m^2)?!
And MORE IMPORTANTLY: For a FIXED subset U of size A, look at the m x m blocks T_{U, m}
mapping U into D_m = {(), (2), ..., (m)}!

Wait: Look at T_{w, m}^{dep1} from Experiment 27.1o!
When u in I_w^{nu=0}, T_{w, m}^{dep1} has shape (A * m) x (m * m).
If we group rows by i = 0..m-1 (or by u in U) and columns by j = 0..m-1 (or by b in D_m),
what is the exact structure of T_{w, m}^{dep1}?!

Sandbox rule: strictly inside ./
"""

import itertools
import sys
from fractions import Fraction

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones, build_K_matrix_exact
from exp27_filtration_secret import precompute_lam_bl_for_needed


def main():
    U6 = [k for k in gen_indices(6) if nu_ones(k) == 0]  # 13 indices
    D6 = [()] + [(k,) for k in range(2, 7)]
    pool = list(set(U6) | set(D6))
    needed = set()
    for u in pool:
        for v in pool:
            for s_idx in stuffle_dict(u, v).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 16)

    U6_c = [{k: Fraction(1, 1)} for k in U6]

    for m in [2, 3, 4]:
        Dm = [()] + [(k,) for k in range(2, m + 1)]
        Dm_c = [{k: Fraction(1, 1)} for k in Dm]
        dm_G = build_K_matrix_exact(Dm_c, Dm_c, 1, 1, m, lam_bl)
        dm_cross = build_K_matrix_exact(U6_c, Dm_c, 1, 1, m, lam_bl)
        T_mat = dm_cross * dm_G.inv()  # shape (13*m) x (m*m)

        # Group the 13*m rows of T_mat into 13 blocks of m rows each (one m x m^2 block per u in U6)!
        u_blocks = {}
        t_lol = T_mat.to_list()
        for a, u in enumerate(U6):
            u_blocks[u] = [t_lol[i * len(U6) + a] for i in range(m)]

        tot = 0
        full_cnt = 0
        fail_examples = []
        from sympy.polys.matrices import DomainMatrix
        from sympy.polys.domains import QQ
        for sub in itertools.combinations(U6, m):
            # Only test subsets containing ()? No, test ALL subsets of size m!
            tot += 1
            rows_sub = []
            for u in sub:
                rows_sub.extend(u_blocks[u])
            dm_sub = DomainMatrix(rows_sub, (m * m, m * m), QQ)
            rk = len(dm_sub.rref()[1])
            if rk == m * m:
                full_cnt += 1
            else:
                if len(fail_examples) < 12:
                    es = [sum(u) - len(u) for u in sub]
                    fail_examples.append((sub, es, rk))
        print(f"\n=== m = {m}: Tested all C(13, {m}) = {tot} subsets of U6: FULL RANK {m*m} = {full_cnt}/{tot}! ===")
        for sub, es, rk in fail_examples:
            print(f"  FAIL: sub={sub} (co-depths e={es}) -> rank={rk}/{m*m}")


if __name__ == "__main__":
    main()
