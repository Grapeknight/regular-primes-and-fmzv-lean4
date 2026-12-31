# -*- coding: utf-8 -*-
r"""
Experiment 27.1q (THE MILLION-DOLLAR EXPERIMENT):
What is the rank of K_m(I_inf^{nu=0} x I_inf^{nu=0}) and (H^{(0)} | ... | H^{(L)})
if we replace Lambda_s(b_l) by a COMPLETELY GENERIC (RANDOM) linear functional Phi_l(s)
satisfying ONLY the co-depth vanishing condition:
    Phi_l(()) = 0   and   Phi_l(s) = 0  whenever  e(s) = wt(s) - dep(s) > l  ?!

If a generic functional gives a LARGER rank than m^2, then m^2 comes from a specific differential/Kawashima identity of Lambda_s(b_l).
If EVEN A GENERIC FUNCTIONAL Phi_l(u * v) gives rank = m^2 (or let's see what rank it gives!), we will know IMMEDIATELY!

Sandbox rule: strictly inside ./
"""

import math
import random
import sys
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp27_filtration_secret import gen_no_one_by_codepth
from exp21_task2_nullspace_and_low_nu import stuffle_dict


def main():
    random.seed(20261229)
    max_l = 8
    U_all = gen_no_one_by_codepth(max_l)
    # Assign random rational numbers to Phi_l(s) ONLY for non-empty s with e(s) <= l!
    needed = set()
    for u in U_all:
        eu = sum(u) - len(u)
        for v in U_all:
            ev = sum(v) - len(v)
            if eu + ev <= max_l:
                for s_idx in stuffle_dict(u, v).keys():
                    if s_idx and (sum(s_idx) - len(s_idx)) <= max_l:
                        needed.add(s_idx)

    phi_rand = {(): [QQ(0, 1)] * (max_l + 1)}
    for s in needed:
        es = sum(s) - len(s)
        arr = []
        for l in range(max_l + 1):
            if l < es:
                arr.append(QQ(0, 1))
            else:
                arr.append(QQ(random.randint(1, 99999), random.randint(1, 999)))
        phi_rand[s] = arr

    print("=== 1. Joint Rank of (H_rand^(0) | ... | H_rand^(L)) for GENERIC Phi_l with e(s) <= l ===")
    for L in range(1, 9):
        U_L = [u for u in U_all if (sum(u) - len(u)) <= L]
        n_L = len(U_L)
        rows = []
        for u in U_L:
            eu = sum(u) - len(u)
            r = []
            for l in range(L + 1):
                for v in U_L:
                    ev = sum(v) - len(v)
                    if eu + ev > l:
                        r.append(QQ(0, 1))
                    else:
                        val = QQ(0, 1)
                        for s_idx, mult in stuffle_dict(u, v).items():
                            if s_idx and (sum(s_idx) - len(s_idx)) <= l:
                                val += mult * phi_rand[s_idx][l]
                        r.append(val)
            rows.append(r)
        dm = DomainMatrix(rows, (n_L, (L + 1) * n_L), QQ)
        print(f"  L = {L}: n_L = {n_L:3d}, GENERIC Joint Rank = {len(dm.rref()[1]):3d}  (True Lambda rank = {1 + ((L+1)**2)//4})")

    print("\n=== 2. Rank of K_m^{rand}(I_inf^{nu=0}) for GENERIC Phi_l with e(s) <= l (m = 1..5) ===")
    for m in range(1, 6):
        max_e = max(0, 2 * m - 2)
        U_m = [u for u in U_all if (sum(u) - len(u)) <= max_e]
        active = [(i, u) for i in range(m) for u in U_m if (sum(u) - len(u)) <= i + m - 1]
        C_bin = [[
            [math.comb(l, i) * math.comb(i, i + j - l) for l in range(i + j + 1)]
            for j in range(m)
        ] for i in range(m)]
        rows = []
        for (i, u) in active:
            eu = sum(u) - len(u)
            r = []
            for (j, v) in active:
                ev = sum(v) - len(v)
                if eu + ev > i + j:
                    r.append(QQ(0, 1))
                else:
                    val = QQ(0, 1)
                    st = stuffle_dict(u, v)
                    for l in range(max(i, j, eu + ev), i + j + 1):
                        c = C_bin[i][j][l]
                        if c == 0:
                            continue
                        sl = QQ(0, 1)
                        for s_idx, mult in st.items():
                            if s_idx and (sum(s_idx) - len(s_idx)) <= l:
                                sl += mult * phi_rand[s_idx][l]
                        val += c * sl
                    r.append(val)
            rows.append(r)
        dm = DomainMatrix(rows, (len(active), len(active)), QQ)
        print(f"  m = {m}: active = {len(active):3d}, GENERIC K_m Rank = {len(dm.rref()[1]):3d}  (True K_m rank = {m*m if m>=2 else 0})")


if __name__ == "__main__":
    main()
