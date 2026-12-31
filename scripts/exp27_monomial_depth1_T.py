# -*- coding: utf-8 -*-
r"""
Experiment 27.1r: Printing T_{w, m}^{dep1} and G_m^{dep1} in the Divided-Power Monomial Basis
    p_i(X) := X^i / i!   (0 <= i < m)
and Shifted Divided-Power Basis (X + 1/2)^i / i! or Bernoulli Basis!

Recall: F_{(k)}(t) = t^k / (k! * (e^t - 1)) for k >= 2!
Let's see how clean G_m^{dep1} and T_{w, m}^{dep1} look in p_i(X) = X^i / i!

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
from exp27_filtration_secret import precompute_lam_bl_for_needed
from exp27_exact_kernel_algebra import stirling2_table
from exp27_det_factorization_probe import exact_det_qq_fast, fmt_factored_rat


def main():
    U6 = [k for k in gen_indices(6) if nu_ones(k) == 0]
    D8 = [()] + [(k,) for k in range(2, 9)]
    pool = list(set(U6) | set(D8))
    needed = set()
    for u in pool:
        for v in pool:
            for s_idx in stuffle_dict(u, v).keys():
                if s_idx:
                    needed.add(s_idx)
    max_n = 16
    lam_bl = precompute_lam_bl_for_needed(needed, max_n + 1)
    S2 = stirling2_table(max_n)

    # f_coeff[s][n] = [t^n] F_s(t) = Lambda_s(X^n) / n!
    f_coeff = {(): [Fraction(0, 1)] * (max_n + 1)}
    for s in needed:
        arr = []
        for n in range(max_n + 1):
            val = Fraction(0, 1)
            for l in range(n + 1):
                if S2[n][l] != 0:
                    val += Fraction(math.factorial(l) * S2[n][l], 1) * lam_bl[s][l]
            arr.append(val / Fraction(math.factorial(n), 1))
        f_coeff[s] = arr

    def build_divpow_K(U_list, V_list, m):
        # Entry ((i, u), (j, v)) = Lambda_{u*v}((X^i/i!) * (X^j/j!)) = binom(i+j, i) * f_{u*v}[i+j]!
        # Wait: even simpler, WITHOUT binom(i+j, i), just Lambda_{u*v}(X^{i+j}) = (i+j)! f_{u*v}[i+j]!
        # Let's use p_i(X) = X^i / i!, which has determinant 1*1/(1!*2!*...*(m-1)!) relative to X^i,
        # and b_i(X) = X^i / i! + lower degree (UNITRIANGULAR change of basis with det = 1 relative to p_i(X)!!)!!
        # WAIT A SECOND!!
        # READ THAT COMMENT AGAIN:
        #   b_i(X) = binom(X, i) = X^i / i! + (lower degree) !!
        #   SO {b_0(X), ..., b_{m-1}(X)} AND {1, X/1!, X^2/2!, ..., X^{m-1}/(m-1)!} ARE RELATED BY A
        #   UNIT-LOWER-TRIANGULAR MATRIX OF DETERMINANT EXACTLY +1 !!!!
        A, B = len(U_list), len(V_list)
        rows = []
        for i in range(m):
            for u in U_list:
                r = []
                for j in range(m):
                    n = i + j
                    c_bin = math.comb(n, i)
                    for v in V_list:
                        st = stuffle_dict(u, v)
                        val = Fraction(0, 1)
                        for s_idx, mult in st.items():
                            if s_idx:
                                val += mult * f_coeff[s_idx][n]
                        val *= c_bin
                        r.append(QQ(val.numerator, val.denominator))
                rows.append(r)
        return DomainMatrix(rows, (A * m, B * m), QQ)

    print("=== 1. Divided-Power Basis p_i(X) = X^i / i! (Unitriangular det=1 equivalent to b_i(X)!) ===")
    for m in [2, 3, 4, 5]:
        Dm = [()] + [(k,) for k in range(2, m + 1)]
        dm_G = build_divpow_K(Dm, Dm, m)
        print(f"  m = {m}: det(G_{m}^{{divpow}}) = {fmt_factored_rat(exact_det_qq_fast(dm_G))}")
        dm_cross = build_divpow_K(U6, Dm, m)
        T_dp = dm_cross * dm_G.inv()
        d_labels = [(j, Dm[b]) for j in range(m) for b in range(m)]
        t_lol = T_dp.to_list()
        print(f"  --- Coordinates of (2, 2) and (2, 3) in Divided-Power Basis for m = {m} ---")
        for target_u in [(2, 2), (2, 3), (3, 2)]:
            a_idx = U6.index(target_u)
            for i in range(m):
                r = t_lol[i * len(U6) + a_idx]
                nz = [(d_labels[c], str(r[c])) for c in range(m * m) if r[c] != 0]
                print(f"    (X^{i}/{i}!) (x) {str(target_u):6s} = {nz}")


if __name__ == "__main__":
    main()
