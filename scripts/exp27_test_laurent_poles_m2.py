# -*- coding: utf-8 -*-
r"""
Experiment 27.1_OMEGA: Testing Candidate m^2-Dimensional Characteristic-0 Feature Maps
against the EXACT Row Space of K_m(I_6^{nu=0} x I_6^{nu=0})!

Test criterion: Given T_cand of shape (A*m) x D, K_m factors through T_cand
if and only if rank_QQ([T_cand | K_m]) == rank_QQ(T_cand) == m^2 (or left nullspace of T_cand subset nullspace of K_m)!
More precisely: ColSpace(K_m) subset ColSpace(T_cand) <==> rank_QQ([T_cand | K_m]) == rank_QQ(T_cand)!

Candidates to test for (i, u) in {0..m-1} x I_6^{nu=0}:
  Cand A (Laurent Principal Parts of b_i(z) * zeta_M(u; z + 1) at z = -1, -2, ..., -m, orders -1..-m)!
  Cand B (Laurent Principal Parts of b_i(-1 - z) * zeta_M(u; z + 1) or b_i(z - 1) * zeta_M(u; z) at z = -1..-m)!
  Cand C (Taylor jets [t^k] (b_i(n - 1 + t) * zeta_n(u; t)) for n = 1..m, k = 0..m-1)!
  Cand D (Dual differences: coefficients of b_i(X) expanded at ... with Lambda_u(b_l) / Li_{u^v}(z))!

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

from exp21_task1_ss_remainder import gen_indices
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones, build_K_matrix_exact
from exp27_filtration_secret import precompute_lam_bl_for_needed


def laurent_series_zeta_at_pole(u, n0, M_max, max_pole_ord):
    """
    Compute Laurent series of zeta_{M_max+1}(u; z) := sum_{1 <= n_1 < ... < n_r <= M_max} prod_{a=1}^r (n_a + z)^{-u_a}
    around z = -n0 (let eps = z + n0, so n_a + z = (n_a - n0) + eps)!
    We only need coefficients of eps^{-1}, eps^{-2}, ..., eps^{-max_pole_ord}, AND eps^0..eps^{m-1} if needed!
    Actually, if we multiply by P(z) of degree <= m-1, P(-n0 + eps) has degree <= m-1 in eps,
    so to get eps^{-1}..eps^{-m} of P(z)*zeta(u; z), we need zeta(u; -n0 + eps) up to eps^{-1 + 0} = eps^{-1}
    down to eps^{-2m} (WAIT: if u has pole of order 2m, eps^{m-1} * eps^{-2m} = eps^{-(m+1)} is dropped;
    if u has pole of order k <= 2m-1, eps^{m-1} * eps^{-k} can land in eps^{-1}..eps^{-m}!).
    Let's compute exact truncated Laurent series in eps = z + n0 using SymPy series!
    """
    eps = sp.Symbol('eps')
    if not u:
        return {0: Fraction(1, 1)}
    # DP over r = len(u) and upper bound n_r <= M_max!
    # Wait: for M_max = 12, len(u) <= 3, direct loop or DP in truncated polynomial in eps, eps^{-1}!
    # Represent a Laurent series truncated to O(eps^1) (since P(eps) has only eps^{>=0}, Wait: to get eps^{-1}..eps^{-m}
    # after multiplying by eps^{0..m-1}, we ONLY need coefficients of zeta(u; -n0 + eps) at powers eps^p with p <= -1 !!)
    # WAIT A SECOND!! READ THAT AGAIN!!
    # Since b_i(-n0 + eps) = sum_{d=0}^i c_d * eps^d ONLY HAS NON-NEGATIVE POWERS d >= 0 OF eps,
    # the coefficient of eps^{-k} (for k >= 1) in [ b_i(-n0 + eps) * zeta(u; -n0 + eps) ]
    # ONLY DEPENDS ON NEGATIVE POWERS eps^{-p} (with p >= k >= 1) OF zeta(u; -n0 + eps)!!
    # AND WHICH TERMS IN sum_{1 <= n_1 < ... < n_r <= M_max} HAVE A POLE AT z = -n0 (eps = 0)?!
    # ONLY TERMS WHERE SOME n_a == n0 !!
    # AND FOR ANY SUCH TERM:
    #   n_1 < ... < n_{a-1} < n0 < n_{a+1} < ... < n_r !!
    #   Notice that n_1, ..., n_{a-1} are STRICTLY LESS than n0 (NODEPENDENCE ON M_max AT ALL!! FINITE SUM < n0!!),
    #    while n_{a+1} > n0... WAIT: if a < r, the tail sum_{n0 < n_{a+1} < ...} IS AN INFINITE MZV SUM!
    #   UNLESS IT'S TRUNCATED ZETA zeta_{n}(u; t) (where n_r < n, so NO TAIL AT ALL when n0 = n or n_a < n)!!
    return None


def main():
    U6 = [k for k in gen_indices(6) if nu_ones(k) == 0]
    needed = set()
    for u in U6:
        for v in U6:
            for s_idx in stuffle_dict(u, v).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 16)
    U6_c = [{k: Fraction(1, 1)} for k in U6]

    eps = sp.Symbol('eps')
    X = sp.Symbol('X')

    for m in [2, 3, 4]:
        dm_K = build_K_matrix_exact(U6_c, U6_c, 1, 1, m, lam_bl)
        rk_K = len(dm_K.rref()[1])
        print(f"\n================ m = {m} (size {13*m}x{13*m}, rank(K_m) = {rk_K}) ================")

        # Precompute b_i(X) as SymPy polynomials
        b_polys = [sp.Integer(1)]
        for i in range(1, m):
            p = sp.Integer(1)
            for k in range(i):
                p *= (X - k)
            b_polys.append(p / math.factorial(i))

        # Test Cand C1: Taylor jets [eps^k] ( b_i(n - 1 + eps) * zeta_n(u; eps) ) for n = 1..m, k = 0..m-1!
        # Wait: compute zeta_n(u; eps) modulo eps^m for n = 1..m+2 and u in U6!
        max_N = 2 * m + 2
        # DP for zeta_n(u; eps) mod eps^{2m}
        # zeta_1(u; eps) = 1 if u == () else 0
        z_ser = {(): [sp.Integer(1)] * (max_N + 1)}
        for u in U6:
            if not u:
                continue
            pref = u[:-1]
            last = u[-1]
            arr = [sp.Integer(0)] * (max_N + 1)
            acc = sp.Integer(0)
            for a in range(1, max_N):
                # term at a: z_ser[pref][a] * (a + eps)^{-last} mod eps^{2m}
                inv_a = sp.series((a + eps) ** (-last), eps, 0, 2 * m).removeO()
                term = sp.expand(z_ser[pref][a] * inv_a)
                # truncate to deg < 2m
                p_term = sp.Poly(term, eps, domain='QQ')
                trunc = sum(c * (eps ** d[0]) for d, c in p_term.terms() if d[0] < 2 * m)
                acc = sp.expand(acc + trunc)
                arr[a + 1] = acc
            z_ser[u] = arr

        for shift_n, s_lbl in [(0, "n=1..m, b_i(n-1+eps)*zeta_n(u;eps)"),
                               (1, "n=2..m+1, b_i(n-1+eps)*zeta_n(u;eps)"),
                               (2, "n=1..m, b_i(-n+eps)*zeta_{n+1}(u;-eps)")]:
            T_rows = []
            for i in range(m):
                for u in U6:
                    coords = []
                    for n_idx in range(1, m + 1):
                        if shift_n == 0:
                            n = n_idx
                            expr = sp.expand(b_polys[i].subs(X, n - 1 + eps) * z_ser[u][n])
                        elif shift_n == 1:
                            n = n_idx + 1
                            expr = sp.expand(b_polys[i].subs(X, n - 1 + eps) * z_ser[u][n])
                        else:
                            n = n_idx
                            expr = sp.expand(b_polys[i].subs(X, -n + eps) * z_ser[u][n + 1].subs(eps, -eps))
                        poly_e = sp.Poly(expr, eps, domain='QQ')
                        for k in range(m):
                            c = poly_e.nth(k)
                            coords.append(QQ(int(c.p), int(c.q)))
                    T_rows.append(coords)
            dm_T = DomainMatrix(T_rows, (13 * m, m * m), QQ)
            rk_T = len(dm_T.rref()[1])
            dm_aug = dm_T.hstack(dm_K)
            rk_aug = len(dm_aug.rref()[1])
            print(f"  [{s_lbl}]: rk(T) = {rk_T}/{m*m}, rk([T | K_m]) = {rk_aug} (FACTORIZATION = {rk_aug == rk_T and rk_T == rk_K})")

        # Test Cand A (FINITE TRUNCATED POLE PRINCIPAL PARTS!):
        # Look at R_{u, m}(z) := zeta_{m+1}(u; z + 1) = sum_{1 <= n_1 < ... < n_r <= m} prod (n_a + z)^{-u_a}
        # (Wait: poles at z = -1, -2, ..., -m!!)!
        # At each pole z = -n0 (n0 = 1..m), expand b_i(z) * R_{u, M}(z) in eps = z + n0, and take coefficients of eps^{-1}..eps^{-m}!
        for M_cut in [m, 2 * m]:
            # Build exact rational function R_{u, M_cut}(X) for u in U6? No, expand around X = -n0 for n0 = 1..m!
            # Wait: for u in U6 (len <= 3, M_cut <= 8), exact rational sum over 1 <= n_1 < ... < n_r <= M_cut is tiny (<= C(8,3)=56 terms)!
            R_laurent = {}  # (u, n0) -> Laurent poly in eps = X + n0 (keeping powers eps^{-12}..eps^0)
            for n0 in range(1, m + 1):
                R_laurent[((), n0)] = {0: Fraction(1, 1)}
                # DP over prefix length and last index a in 1..M_cut:
                # dp[a] for current prefix = dict {pow_eps: Fraction} truncated to pow_eps <= m
                # Start with empty prefix: virtual a=0 has {0: 1}
                dp_by_u = {(): {0: {0: Fraction(1, 1)}}}
                for u in U6:
                    if not u:
                        continue
                    pref = u[:-1]
                    last = u[-1]
                    prev_dp = dp_by_u[pref]
                    cur_dp = {}
                    tot_u = {}
                    for a in range(1, M_cut + 1):
                        # sum over a_prev < a of prev_dp[a_prev]
                        sum_prev = {}
                        for ap, d_ap in prev_dp.items():
                            if ap < a:
                                for pw, cf in d_ap.items():
                                    sum_prev[pw] = sum_prev.get(pw, Fraction(0, 1)) + cf
                        if not sum_prev:
                            continue
                        # multiply sum_prev by ((a - n0) + eps)^{-last} up to eps^0!
                        if a == n0:
                            # pure pole eps^{-last}!
                            prod_d = {}
                            for pw, cf in sum_prev.items():
                                if pw - last <= 0 and cf != 0:
                                    prod_d[pw - last] = cf
                        else:
                            diff = Fraction(a - n0, 1)
                            # ((a-n0) + eps)^{-last} = diff^{-last} * sum_{t>=0} (-1)^t binom(last+t-1, t) (eps/diff)^t
                            min_pw = min(sum_prev.keys())
                            max_t = max(0, -min_pw)
                            inv_ser = [((-1) ** t) * Fraction(math.comb(last + t - 1, t), 1) / (diff ** (last + t))
                                       for t in range(max_t + 1)]
                            prod_d = {}
                            for pw, cf in sum_prev.items():
                                if cf == 0:
                                    continue
                                for t in range(min(max_t + 1, -pw + 1)):
                                    npw = pw + t
                                    prod_d[npw] = prod_d.get(npw, Fraction(0, 1)) + cf * inv_ser[t]
                        cur_dp[a] = prod_d
                        for pw, cf in prod_d.items():
                            tot_u[pw] = tot_u.get(pw, Fraction(0, 1)) + cf
                    dp_by_u[u] = cur_dp
                    R_laurent[(u, n0)] = tot_u

            for shift_z, z_lbl in [(0, f"Poles z=-1..-{m} of b_i(z)*zeta_{{{M_cut+1}}}(u; z+1)"),
                                   (-1, f"Poles z=-1..-{m} of b_i(z-1)*zeta_{{{M_cut+1}}}(u; z+1)"),
                                   (+1, f"Poles z=-1..-{m} of b_i(-1-z)*zeta_{{{M_cut+1}}}(u; z+1)")]:
                T_rows = []
                for i in range(m):
                    for u in U6:
                        coords = []
                        if u == ():
                            # Wait: for u = (), R_{(), M} = 1 has NO negative powers! Include [eps^i] or handle () separately:
                            # Wait: b_i(z) * 1 has polynomial part deg < m (m coordinates!), plus (m-1)*m pole coords?!
                            # Let's check BOTH: negative powers eps^{-1}..eps^{-m} at n0=1..m (m^2 coords), PLUS see rank!
                            pass
                        for n0 in range(1, m + 1):
                            if shift_z == 0:
                                bp = sp.Poly(b_polys[i].subs(X, -n0 + eps), eps, domain='QQ')
                            elif shift_z == -1:
                                bp = sp.Poly(b_polys[i].subs(X, -n0 - 1 + eps), eps, domain='QQ')
                            else:
                                bp = sp.Poly(b_polys[i].subs(X, -1 - (-n0 + eps)), eps, domain='QQ')
                            b_coeffs = {d_t: Fraction(int(bp.nth(d_t).p), int(bp.nth(d_t).q)) for d_t in range(i + 1)}
                            rl = R_laurent[(u, n0)]
                            for k_ord in range(1, m + 1):
                                # coeff of eps^{-k_ord} in bp(eps) * rl(eps)
                                val = Fraction(0, 1)
                                for d_t, bc in b_coeffs.items():
                                    # need rl at -k_ord - d_t <= -1!
                                    rc = rl.get(-k_ord - d_t, Fraction(0, 1))
                                    if rc != 0:
                                        val += bc * rc
                                coords.append(QQ(val.numerator, val.denominator))
                        # Wait: for u = (), all negative poles are 0! Let's add m polynomial coords at infinity (i.e. delta_{u=()} * b_i) or test non-empty rows!
                        T_rows.append(coords)
                # Append m columns for u == (): [1 if (u==() and i==c) else 0 for c in range(m)]
                T_rows_with_empty = []
                for r_idx, coords in enumerate(T_rows):
                    i_v = r_idx // 13
                    u_v = U6[r_idx % 13]
                    emp_c = [QQ(1 if (u_v == () and i_v == c) else 0, 1) for c in range(m)]
                    T_rows_with_empty.append(emp_c + coords)
                dm_T = DomainMatrix(T_rows_with_empty, (13 * m, m + m * m), QQ)
                rk_T = len(dm_T.rref()[1])
                dm_aug = dm_T.hstack(dm_K)
                rk_aug = len(dm_aug.rref()[1])
                print(f"  [{z_lbl}]: rk(T) = {rk_T}, rk([T | K_m]) = {rk_aug} (CONTAINS K_m = {rk_aug == rk_T})!!")


if __name__ == "__main__":
    main()
