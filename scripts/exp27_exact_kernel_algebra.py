# -*- coding: utf-8 -*-
r"""
Experiment 27.1c: Crystal-Clear Structure of K_m(I_w^{nu=0} x I_w^{nu=0})
in the Monomial Basis {X^i} and Exponential Generating Function F_{u*v}(t)!

Recall: {b_0(X), ..., b_{m-1}(X)} and {1, X, ..., X^{m-1}} span the EXACT same space Q[X]_{<m}!
So rank_QQ(K_m) = rank_QQ(M_m), where
    (M_m)_{(i, u), (j, v)} = Lambda_{u * v}(X^{i + j})!
Even simpler: let f_{u*v, n} := [t^n] F_{u*v}(t) = Lambda_{u*v}(X^n) / n!
Let's inspect the EXACT nullspace and RREF of (M_m)_{(i, u), (j, v)} in the monomial basis!

Sandbox rule: strictly inside ./
"""

import math
import sys
from fractions import Fraction
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices, hoffman_dual
from exp21_task2_nullspace_and_low_nu import (
    stuffle_dict,
    nu_ones,
    precompute_lambda_bl_exact_rational,
)


def frac_to_qq(f):
    return QQ(f.numerator, f.denominator)


def stirling2_table(max_n):
    # X^n = sum_{l=0}^n l! * S(n, l) * b_l(X)
    S = [[0] * (max_n + 1) for _ in range(max_n + 1)]
    S[0][0] = 1
    for n in range(1, max_n + 1):
        for k in range(1, n + 1):
            S[n][k] = k * S[n - 1][k] + S[n - 1][k - 1]
    return S


def main():
    max_w = 14
    max_n = 20
    lam_bl = precompute_lambda_bl_exact_rational(max_w, max_n)
    S2 = stirling2_table(max_n)

    # Precompute Lambda_k(X^n) and f_k[n] = [t^n] F_k(t) = Lambda_k(X^n) / n!
    indices = gen_indices(max_w)
    lam_Xn = {(): [Fraction(0, 1)] * (max_n + 1)}
    f_coeff = {(): [Fraction(0, 1)] * (max_n + 1)}
    for k in indices:
        if not k:
            continue
        arr_X = []
        arr_f = []
        for n in range(max_n + 1):
            val = Fraction(0, 1)
            for l in range(n + 1):
                if S2[n][l] != 0:
                    val += Fraction(math.factorial(l) * S2[n][l], 1) * lam_bl[k][l]
            arr_X.append(val)
            arr_f.append(val / Fraction(math.factorial(n), 1))
        lam_Xn[k] = arr_X
        f_coeff[k] = arr_f

    U6 = [k for k in gen_indices(6) if nu_ones(k) == 0]
    print("=== 1. Exponential Generating Function Taylor Coefficients [t^n] F_k(t) for nu(k)=0 ===")
    for k in U6:
        if not k:
            continue
        e_k = sum(k) - len(k)
        vals = [str(f_coeff[k][n]) for n in range(9)]
        print(f"  k={str(k):10s} (wt={sum(k)}, e={e_k}): [t^0..t^8] F_k(t) = {vals}")

    # Build monomial Hankel-block matrix M_m[(i, u), (j, v)] = Lambda_{u*v}(X^{i+j})!
    def build_monomial_M(Uw, m):
        A = len(Uw)
        pair_st = [[stuffle_dict(u, v) for v in Uw] for u in Uw]
        rows = []
        for i in range(m):
            for a in range(A):
                row = []
                for j in range(m):
                    n = i + j
                    for b in range(A):
                        s_val = Fraction(0, 1)
                        for s_idx, mult in pair_st[a][b].items():
                            if s_idx:
                                s_val += mult * lam_Xn[s_idx][n]
                        row.append(frac_to_qq(s_val))
                rows.append(row)
        return DomainMatrix(rows, (A * m, A * m), QQ)

    print("\n=== 2. Monomial Basis RREF of M_m(I_6^{nu=0} x I_6^{nu=0}) for m = 2, 3, 4 ===")
    for m in [2, 3, 4]:
        dm = build_monomial_M(U6, m)
        rref_dm, pivs = dm.rref()
        labels = [(i, U6[a]) for i in range(m) for a in range(len(U6))]
        piv_lbls = [labels[p] for p in pivs]
        rref_lol = rref_dm.to_list()
        print(f"\n  --- m = {m}, rank = {len(pivs)} (m^2 = {m*m}) ---")
        print(f"  Pivots: {piv_lbls}")
        for col_idx, lbl in enumerate(labels):
            if col_idx in pivs:
                continue
            expr = [(piv_lbls[r], str(rref_lol[r][col_idx])) for r in range(len(pivs)) if rref_lol[r][col_idx] != 0]
            if expr:
                print(f"    X^{lbl[0]} (x) {str(lbl[1]):10s} = {expr}")

    print("\n=== 3. WAIT: Check [t^n] F_{u*v}(t) vs F_u(t) and F_v(t)!! ===")
    # WAIT A SECOND!! What is the relation between F_{u*v}(t), F_u(t), and F_v(t) when nu(u)=nu(v)=0?!
    # Check F_{(2)*(2)}(t) vs F_{(2)}(t)^2, F_{(2)*(3)}(t) vs F_{(2)}(t)*F_{(3)}(t), etc.!!
    pairs_to_check = [((2,), (2,)), ((2,), (3,)), ((3,), (3,)), ((2,), (2, 2)), ((2,), (4,)), ((3,), (2, 2))]
    for u, v in pairs_to_check:
        st = stuffle_dict(u, v)
        f_uv = [sum(mult * f_coeff[s][n] for s, mult in st.items() if s) for n in range(10)]
        # Compute Cauchy product of F_u(t) and F_v(t)!
        fu_fv = [sum(f_coeff[u][a] * f_coeff[v][n - a] for a in range(n + 1)) for n in range(10)]
        print(f"\n  u={u}, v={v} (u*v = {st}):")
        print(f"    F_{{u*v}}(t)   = {[str(x) for x in f_uv[:8]]}")
        print(f"    F_u(t)*F_v(t) = {[str(x) for x in fu_fv[:8]]}")


if __name__ == "__main__":
    main()
