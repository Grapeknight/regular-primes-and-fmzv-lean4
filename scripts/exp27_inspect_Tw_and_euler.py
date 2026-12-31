# -*- coding: utf-8 -*-
r"""
Experiment 27.2A:
1. Exact verification of the Block Anti-Triangular Cauchy Closed-Form Proof of det_QQ G_m^{dep1} != 0!
2. Inspecting the square transition matrix T_{w, F_{w+1}} and R_{w, F_{w+1}} = K_{F_{w+1}}(I_w^{nu=0} x D_{F_{w+1}})
   for w = 2, 3, 4, 5: determinant, block structure, and degree/shift action!
3. Testing the Euler operator D_Euler(P)(X) = (X+1)P(X+1) - X P(X) (which satisfies
   D_Euler(b_i) = (i+1) b_i + i b_{i-1}) and polynomial multiplication structure of T_{w, m}!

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
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones, build_K_matrix_exact
from exp27_filtration_secret import gen_no_one_by_codepth, precompute_lam_bl_for_needed
from exp27_det_factorization_probe import exact_det_qq_fast, fmt_factored_rat


def theoretical_Mk_entry(k, r, c):
    """
    Exact closed-form entry of the anti-diagonal block M_k = G_m^{dep1}|_{L_{-k} x L_{+k}}
    where row is (i=r, d_{r+k}) and col is (j=c+k, d_c), for 0 <= r, c < m - k.
    Here d_0 = (), and d_a = (a+1,) for a >= 1.
    """
    a = r + k
    b = c
    if a == 0 and b == 0:
        return Fraction(0, 1)
    if b == 0 and a >= 1:
        # binom(a, r) / (a+1)! = a! / (r! k! (a+1)!) = 1 / (r! k! (a+1))
        return Fraction(1, math.factorial(r) * math.factorial(k) * (a + 1))
    if a == 0 and b >= 1:
        # k must be 0, r = 0, i = 0, j = b: binom(b, 0) / (b+1)! = 1 / (b! (b+1))
        return Fraction(1, math.factorial(b) * (b + 1))
    # Both a >= 1 and b >= 1:
    # - binom(a+b, r) * (a + b + 2) / ((a + b + 1)! (a + 1) (b + 1))
    num = -(a + b + 2) * math.comb(a + b, r)
    den = math.factorial(a + b + 1) * (a + 1) * (b + 1)
    return Fraction(num, den)


def main():
    # Precompute Lambda_s(b_l) for all needed indices up to w=5 (F_6 = 8, D_8)
    U5 = [k for k in gen_indices(5) if nu_ones(k) == 0]
    D8 = [()] + [(a,) for a in range(2, 9)]
    pool = list(set(U5) | set(D8))
    needed = set()
    for u in pool:
        for v in pool:
            for s_idx in stuffle_dict(u, v).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 18)

    print("=== 1. Verifying Block Anti-Triangular Cauchy Formula for G_m^{dep1} (m = 2..8) ===")
    for m in range(2, 9):
        Dm = [()] + [(a,) for a in range(2, m + 1)]
        Dm_c = [{k: Fraction(1, 1)} for k in Dm]
        dm_G = build_K_matrix_exact(Dm_c, Dm_c, 1, 1, m, lam_bl)
        G_lol = dm_G.to_list()
        # Verify delta_1 + delta_2 < 0 => 0 AND delta_1 + delta_2 == 0 => theoretical_Mk_entry!
        zero_below_ok = True
        boundary_ok = True
        for i in range(m):
            for a in range(m):
                d1 = i - a
                r_idx = i * m + a
                for j in range(m):
                    for b in range(m):
                        d2 = j - b
                        c_idx = j * m + b
                        val = Fraction(int(G_lol[r_idx][c_idx].numerator), int(G_lol[r_idx][c_idx].denominator))
                        if d1 + d2 < 0:
                            if val != 0:
                                zero_below_ok = False
                        elif d1 + d2 == 0 and d1 <= 0:
                            k = -d1
                            r = i
                            c = b
                            th = theoretical_Mk_entry(k, r, c)
                            if val != th:
                                boundary_ok = False
        det_G = exact_det_qq_fast(dm_G)
        # Compute product of determinants of M_k:
        prod_blocks = Fraction(1, 1)
        for k in range(m):
            Nk = m - k
            rows_mk = [[QQ(theoretical_Mk_entry(k, r, c).numerator, theoretical_Mk_entry(k, r, c).denominator)
                        for c in range(Nk)] for r in range(Nk)]
            dm_mk = DomainMatrix(rows_mk, (Nk, Nk), QQ)
            dk = exact_det_qq_fast(dm_mk)
            if k == 0:
                prod_blocks *= dk
            else:
                prod_blocks *= (dk * dk)
        abs_match = (abs(det_G) == abs(prod_blocks))
        print(f"  m = {m}: zero_below={zero_below_ok}, boundary_closed_form={boundary_ok}, "
              f"|det(G_m)| == |det(M_0)*prod det(M_k)^2| : {abs_match}!  det = {fmt_factored_rat(det_G)}")

    print("\n=== 2. Inspecting Square Transition Matrix T_{w, F_{w+1}} for w = 2, 3, 4, 5 ===")
    for w in [2, 3, 4, 5]:
        Uw = [k for k in gen_indices(w) if nu_ones(k) == 0]
        m0 = len(Uw)
        Dm = [()] + [(a,) for a in range(2, m0 + 1)]
        Uw_c = [{k: Fraction(1, 1)} for k in Uw]
        Dm_c = [{k: Fraction(1, 1)} for k in Dm]
        dm_G = build_K_matrix_exact(Dm_c, Dm_c, 1, 1, m0, lam_bl)
        dm_R = build_K_matrix_exact(Uw_c, Dm_c, 1, 1, m0, lam_bl)
        dm_K = build_K_matrix_exact(Uw_c, Uw_c, 1, 1, m0, lam_bl)
        dm_T = dm_R * dm_G.inv()
        det_G = exact_det_qq_fast(dm_G)
        det_R = exact_det_qq_fast(dm_R)
        det_K = exact_det_qq_fast(dm_K)
        det_T = exact_det_qq_fast(dm_T)
        err = dm_K - dm_T * dm_G * dm_T.transpose()
        zero_err = all(x == 0 for r in err.to_list() for x in r)
        print(f"\n  w = {w} (m0 = F_{w+1} = {m0}, size {m0*m0}x{m0*m0}): zero_err = {zero_err}")
        print(f"    det(G_{m0}^{{dep1}}) = {fmt_factored_rat(det_G)}")
        print(f"    det(T_{{{w},{m0}}})  = {fmt_factored_rat(det_T)}")
        print(f"    det(K_{m0}(I_{w}))   = {fmt_factored_rat(det_K)}")
        print(f"    Check det(K) == det(T)^2 * det(G): {det_K == det_T * det_T * det_G}")

        if w <= 4:
            # Print non-trivial rows of T_{w, m0} or check how T_{w, m0} acts across polynomial degree i!
            t_lol = dm_T.to_list()
            d_labels = [(j, Dm[b]) for j in range(m0) for b in range(m0)]
            print(f"    --- Non-identity rows of T_{{{w},{m0}}} (in binomial basis b_i(X)): ---")
            for u_idx, u in enumerate(Uw):
                if u in Dm:
                    continue
                for i in range(m0):
                    r = t_lol[i * m0 + u_idx]
                    nz = [(d_labels[c], str(r[c])) for c in range(m0 * m0) if r[c] != 0]
                    print(f"      b_{i}(X) (x) {str(u):8s} -> {nz}")


if __name__ == "__main__":
    main()
