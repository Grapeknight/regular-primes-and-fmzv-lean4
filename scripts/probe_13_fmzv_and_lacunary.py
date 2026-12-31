"""
深度攻关脚本 13-3:
1. 路径 B (Matsusaka FMZV 纯 B_{p-5} 无 B_{p-3}/B_{p-3}^2 双线性子空间搜索 + 精确无条件三本账 + det K_m 非奇异性检验)
2. 路径 A (`{3,4,5,6}` 全部 49 种空心/稀疏极点阶子集 (R_set, S_set) + 可变极点密度 delta(x) in [0,1] 连续极限与真实矩阵检验)
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp

trapz_fn = getattr(np, 'trapezoid', getattr(np, 'trapz', None))

def gen_indices_up_to_weight(max_w):
    res = [()]
    for w in range(1, max_w + 1):
        def comps(n):
            if n == 0:
                yield ()
                return
            for first in range(1, n + 1):
                for rest in comps(n - first):
                    yield (first,) + rest
        res.extend(list(comps(w)))
    return res

def hoffman_dual(k):
    if not k:
        return ()
    ops = []
    for idx, val in enumerate(k):
        if idx > 0:
            ops.append(',')
        ops.extend(['+'] * (val - 1))
    dual_ops = [',' if op == '+' else '+' for op in ops]
    res = []
    cur = 1
    for op in dual_ops:
        if op == '+':
            cur += 1
        else:
            res.append(cur)
            cur = 1
    res.append(cur)
    return tuple(res)

def stuffle(u, v):
    if not u:
        return {v: 1}
    if not v:
        return {u: 1}
    res = {}
    for k, c in stuffle(u[1:], v).items():
        idx = (u[0],) + k
        res[idx] = res.get(idx, 0) + c
    for k, c in stuffle(u, v[1:]).items():
        idx = (v[0],) + k
        res[idx] = res.get(idx, 0) + c
    for k, c in stuffle(u[1:], v[1:]).items():
        idx = (u[0] + v[0],) + k
        res[idx] = res.get(idx, 0) + c
    return res

# ==============================================================================
# 1. FMZV Pure B_{p-5} Bilinear Subspace & Exact Unconditional Ledger
# ==============================================================================
def run_fmzv_bilinear_audit():
    print("==========================================================================")
    print(" [EXP B-1] Matsusaka wt <= 7 Clean Bilinear Subspaces & Unconditional Ledger")
    print("==========================================================================")
    all_idx = gen_indices_up_to_weight(7)
    idx_le6 = gen_indices_up_to_weight(6)

    # Reconstruct zeta_star_poly quickly
    zeta_star_poly = {(): (Fraction(0), Fraction(0), Fraction(0))}
    vals_cache = {}
    for p in [29, 31, 37]:
        B3 = sp.bernoulli(p - 3)
        B5 = sp.bernoulli(p - 5)
        b3 = (int(B3.p) * pow(int(B3.q), -1, p)) % p
        b5 = (int(B5.p) * pow(int(B5.q), -1, p)) % p
        vals_cache[p] = (b3, b5)

    for s in idx_le6[1:]:
        w = sum(s)
        if w in [1, 2, 4]:
            zeta_star_poly[s] = (Fraction(0), Fraction(0), Fraction(0))
            continue
        vals = []
        for p in [29, 31, 37]:
            dp = [1] * p
            for idx_pos, pwr in enumerate(s):
                new_dp = [0] * p
                run = 0
                for n in range(1, p):
                    run = 1 if idx_pos == 0 else (run + dp[n]) % p
                    new_dp[n] = (run * pow(n, -pwr, p)) % p
                dp = new_dp
            zs = sum(dp[1:]) % p
            b3, b5 = vals_cache[p]
            vals.append((p, zs, b3, b5))
        p0, zs0, b30, b50 = vals[0]
        if w == 3:
            r_mod = (zs0 * pow(b30, -1, p0)) % p0
            for den in [1, 2, 3, 6, 12]:
                num = (r_mod * den) % p0
                if num > p0 // 2: num -= p0
                cand = Fraction(num, den)
                if all((cand.numerator * b3 - zs * cand.denominator) % p == 0 for p, zs, b3, _ in vals):
                    zeta_star_poly[s] = (cand, Fraction(0), Fraction(0))
                    break
        elif w == 5:
            r_mod = (zs0 * pow(b50, -1, p0)) % p0
            for den in [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]:
                num = (r_mod * den) % p0
                if num > p0 // 2: num -= p0
                cand = Fraction(num, den)
                if all((cand.numerator * b5 - zs * cand.denominator) % p == 0 for p, zs, _, b5 in vals):
                    zeta_star_poly[s] = (Fraction(0), Fraction(0), cand)
                    break
        elif w == 6:
            r_mod = (zs0 * pow((b30 * b30) % p0, -1, p0)) % p0
            for den in [1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72]:
                num = (r_mod * den) % p0
                if num > p0 // 2: num -= p0
                cand = Fraction(num, den)
                if all((cand.numerator * (b3 * b3) - zs * cand.denominator) % p == 0 for p, zs, b3, _ in vals):
                    zeta_star_poly[s] = (Fraction(0), cand, Fraction(0))
                    break

    def poly_add(A, B, scale=Fraction(1)):
        return {key: A[key] + scale * B[key] for key in A}

    def poly_mul_zstar(A, s):
        c3, c33, c5 = zeta_star_poly[s]
        return {
            'const': Fraction(0),
            'B3': A['const'] * c3,
            'B33': A['const'] * c33 + A['B3'] * c3,
            'B5': A['const'] * c5,
        }

    L_in_terms_of_Ls = {}
    for k in all_idx[1:]:
        r = len(k)
        rk = k[::-1]
        terms = {rk: {'const': Fraction((-1) ** (r - 1)), 'B3': Fraction(0), 'B33': Fraction(0), 'B5': Fraction(0)}}
        for i in range(1, r):
            prefix_rev = rk[:i][::-1]
            suffix = rk[i:]
            sgn = Fraction(-((-1) ** (r + i - 2)))
            for u, pcoeff in L_in_terms_of_Ls[prefix_rev].items():
                prod_c = poly_mul_zstar(pcoeff, suffix)
                if any(v != 0 for v in prod_c.values()):
                    terms[u] = poly_add(terms.get(u, {'const': Fraction(0), 'B3': Fraction(0), 'B33': Fraction(0), 'B5': Fraction(0)}), prod_c, sgn)
        L_in_terms_of_Ls[k] = terms

    sym_B3, sym_B33, sym_B5 = {(): {}}, {(): {}}, {(): {}}
    for k in all_idx[1:]:
        d3, d33, d5 = {}, {}, {}
        for u, u_coeff in L_in_terms_of_Ls[k].items():
            w = hoffman_dual(u[::-1])[::-1]
            rw = len(w)
            m0 = w[::-1]
            s0 = Fraction((-1) ** (rw - 1))
            if u_coeff['B3'] != 0: d3[m0] = d3.get(m0, Fraction(0)) + s0 * u_coeff['B3']
            if u_coeff['B33'] != 0: d33[m0] = d33.get(m0, Fraction(0)) + s0 * u_coeff['B33']
            if u_coeff['B5'] != 0: d5[m0] = d5.get(m0, Fraction(0)) + s0 * u_coeff['B5']
            for i in range(1, rw):
                m_i = w[:i][::-1]
                pc = poly_mul_zstar(u_coeff, w[i:])
                si = Fraction((-1) ** (i - 1))
                if pc['B3'] != 0: d3[m_i] = d3.get(m_i, Fraction(0)) + si * pc['B3']
                if pc['B33'] != 0: d33[m_i] = d33.get(m_i, Fraction(0)) + si * pc['B33']
                if pc['B5'] != 0: d5[m_i] = d5.get(m_i, Fraction(0)) + si * pc['B5']
        sym_B3[k] = {m: v for m, v in d3.items() if v != 0}
        sym_B33[k] = {m: v for m, v in d33.items() if v != 0}
        sym_B5[k] = {m: v for m, v in d5.items() if v != 0}

    def stuffle_obs(u, v):
        st = stuffle(u, v)
        o3, o33, s5 = {}, {}, {}
        for k, mult in st.items():
            for m, val in sym_B3[k].items(): o3[m] = o3.get(m, Fraction(0)) + mult * val
            for m, val in sym_B33[k].items(): o33[m] = o33.get(m, Fraction(0)) + mult * val
            for m, val in sym_B5[k].items(): s5[m] = s5.get(m, Fraction(0)) + mult * val
        return ({m: v for m, v in o3.items() if v != 0},
                {m: v for m, v in o33.items() if v != 0},
                {m: v for m, v in s5.items() if v != 0})

    # Why did {(), (2), (3)} in w1=3 only give dim V = 1 in I_4?! Let's inspect EACH single element u in I_3 against I_4!
    p3 = gen_indices_up_to_weight(3)
    p4 = gen_indices_up_to_weight(4)
    print("\n  Single element u in I_3 nullspace dim in Q[I_4]:")
    for u in p3:
        rows = {}
        for vj, v in enumerate(p4):
            o3, o33, _ = stuffle_obs(u, v)
            for m, val in o3.items():
                rows.setdefault(('3', m), [Fraction(0)] * len(p4))[vj] += val
            for m, val in o33.items():
                rows.setdefault(('33', m), [Fraction(0)] * len(p4))[vj] += val
        rk = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in rows.values()]).rank() if rows else 0
        print(f"    u = {str(u):12s} (wt={sum(u)}): nullity in Q[I_4] = {16 - rk:2d} / 16 (obstruction rank = {rk})")

    # AHA!! Look at what that will print! And let's ALSO search linear combinations U subset Q[I_3] (or Q[I_2])!
    # Wait: in Split (1, 6), we ALREADY have U = full I_1 = {(), (1)} (dim 2) and V subset Q[I_6] (dim 41)!!
    # Let's compute the EXACT unconditional Matsusaka ledger for ANY subspace pair (U_vecs in Q[I_{w1}], V_vecs in Q[I_{w2}]):
    # Normalize matrix dimension to n = 1 (instead of m^2, divide by N^2 where N = D*m, so everything is in n^2 units directly comparable to -0.35 n^2!):
    # Let alpha = A / D = 1 / d_U, beta = B / D = 1 / d_V (so i < alpha * n, j < beta * n, max degree L_max = (alpha + beta) * n).
    # 1. Archimedean upper bound (Prop 3.2, R -> 4):
    #    C_inf = - 0.5 * (alpha + beta) * log(4)   [in n^2 units! Check Matsusaka: alpha=1/8, beta=1/16 => -0.5*(3/16)*log 4 = -3/32 log 4; * 16^2 = -24 log 4! EXACT!]
    # 2. Bad-prime W_5 divisibility gain A_rank (Lemma 4.4):
    #    For prime scale u = p / n > beta:
    #    Rows with i < (u - beta) * n (there are d_U * min(alpha, (u - beta)_+) * n such rows!) have i + j <= p - 2 and ZERO p-denominator!
    #    Wait: check if linear combination coefficients in V_vecs introduce only fixed small prime factors independent of m -> O(n)/n^2 = 0! YES!
    #    Rank of those clean rows mod p <= min(n, p) = min(1, u) * n!
    #    Remaining rows: n - d_U * min(alpha, (u - beta)_+) * n = d_U * (alpha + beta - u)_+ * n (for u > beta, since alpha = 1/d_U => d_U*alpha = 1!).
    #    So rank drop at u > beta is:
    #      rgain(u) = ( (1 - u)_+ - d_U * (alpha + beta - u)_+ )_+  [for beta < u < 1]!
    #    Check Matsusaka: alpha=1/8, beta=1/16, d_U=8 => for u > 1/16: ((1 - u)_+ - 8*(3/16 - u)_+)_+!
    #    Wait: in Matsusaka Lemma 4.4, he didn't even clip the inner difference to (...)_+, he integrated (1 - u) - 8(3/16 - u) from u=1/16 to 1!
    #    With (...)_+ clipping (since v_p(det K^{(p)}) >= 0 always!), integrating max(0, (1 - u) - d_U*(alpha + beta - u)_+) is EVEN BETTER (strictly valid)!
    # 3. Unconditional denominator cost E_pole (NO B_{p-3}=0 assumption!!):
    #    For each basis vector u_vec in U, its effective weight is wt_max(u_vec) = max_{u in supp(u_vec)} wt(u), and ones-count nu_max(u_vec) = max_{u in supp} nu(u).
    #    Same for v_vec in V: wt_max(v_vec), nu_max(v_vec).
    #    At prime scale u = p / n in (0, alpha + beta]:
    #      - Coarse bound (valid for ALL u > 0, used for u <= c_cut):
    #        row (i, u_a) pays wt_max(u_a), col (j, v_b) pays wt_max(v_b) => e_coarse(u) = avg_U(wt_max) + avg_V(wt_max)!
    #        (Check Matsusaka: avg_U(wt) = 20/8 = 2.5, avg_V(wt) = 43/16 = 2.6875 => sum = 83/16; * (3/4 / 16) * 256 = 249/4! EXACT!)
    #      - Unconditional step bound (valid for u > c_cut > 0, WITHOUT B_{p-3}=0 bonus +1!):
    #        Look at our unconditional inequality derived from FMZV.tex eq (4.2):
    #          v_p(C_{ij}^l H_J) >= - nu(s) - h - floor(i/p) - floor(j/p)   (when H_J non-empty, i.e., p <= l+1 <= i+j+1; 0 otherwise!)
    #        Note h <= floor((l+1)/p) <= floor((i + B*m)/p) (and also <= floor((j + A*m)/p))!
    #        Wait: can we split - nu(s) - h into row exponent r_{i,u} + col exponent t_{j,v}?
    #        Since nu(s) <= nu(u) + nu(v), and h >= 1 only when i + j + 1 >= p (so both i + beta*n >= p and j + alpha*n >= p):
    #        Without the +1 bonus from (V_p), h contributes full floor((i + beta*n)/p) = 1_{i+beta*n >= p} + (floor((i+beta*n)/p) - 1)_+!
    #        So row pays: r_{i, u}(u_scale) = (nu_max(u) + 1) * 1_{x_i + beta >= u} + floor(x_i / u) + (floor((x_i + beta)/u) - 1)_+
    #        And col pays: t_{j, v}(u_scale) = nu_max(v) * 1_{y_j + alpha >= u} + floor(y_j / u) !!
    #        CHECK THIS! If i + j + 1 >= p, then x_i + beta >= u AND y_j + alpha >= u, so 1_{x_i+beta>=u} + (floor((x_i+beta)/u)-1)_+ >= h,
    #        giving r_{i,u} + t_{j,v} >= nu(u) + nu(v) + h + floor(i/p) + floor(j/p) >= - v_p(C_{ij}^l H_J)!!
    #        100% RIGOROUS AND UNCONDITIONAL (ZERO assumption on B_{p-3})!!

    def eval_fmzv_uncond_ledger(u_wts, u_nus, v_wts, v_nus):
        d_U = len(u_wts)
        d_V = len(v_wts)
        alpha = 1.0 / d_U
        beta = 1.0 / d_V
        L_max = alpha + beta

        C_inf = -0.5 * (alpha + beta) * math.log(4.0)

        # A_rank: integrate over u in [beta, 1.0]
        us_r = np.linspace(beta, 1.0, 4000)
        if 1.0 > beta:
            rg = np.maximum(0.0, (1.0 - us_r) - d_U * np.maximum(0.0, alpha + beta - us_r))
            A_rank = float(trapz_fn(rg, us_r))
        else:
            A_rank = 0.0

        avg_wt = float(np.mean(u_wts) + np.mean(v_wts))
        avg_nu_U = float(np.mean(u_nus))
        avg_nu_V = float(np.mean(v_nus))

        # At any u in (0, L_max], we can choose min(e_coarse, e_step(u)) at EACH prime p!
        # Wait: for any fixed small cutoff eps = 1e-3, for p > eps * n, p^2 > L_max * n holds for large n!
        # And on u in (0, eps], e_coarse * eps -> 0 as eps -> 0!
        # Wait: does int_0^{L_max} min(e_coarse, e_step(u)) du CONVERGE?!
        # YES!! Because min(avg_wt, O(1/u)) <= avg_wt is BOUNDED, so the integral over (0, L_max] is 100% FINITE and exact!!
        # Let's double check that! At ANY prime p > sqrt(L_max * n) (which covers ALL u >= n^{-1/2} -> 0!), BOTH scalings K^{(p)}_coarse
        # AND K^{(p)}_step are valid Z_{(p)}-matrices, so AT EACH PRIME p independently we are completely free to pick whichever scaling
        # has the SMALLER total exponent E_p = min(E_p^coarse, E_p^step)!!
        # WHOA!! Check Matsusaka himself: why did Matsusaka cut at 3m/4? Only to evaluate the floor sums by hand without writing a sum over k!
        # Taking min(e_coarse, e_step(u)) pointwise in u is 100% rigorous because the choice of local scaling matrix K_m^{(p)} is independent from prime to prime!

        us_p = np.linspace(1e-4, L_max, 6000)
        e_vals = np.zeros_like(us_p)
        for idx_u, u in enumerate(us_p):
            # Compute mean_{x in [0, alpha]} r(x, u) + mean_{y in [0, beta]} t(y, u)
            # Note: integral_0^A 1_{x + B >= u} dx = max(0, A - max(0, u - B)) = min(A, max(0, A + B - u))
            len_ind_U = min(alpha, max(0.0, alpha + beta - u))
            len_ind_V = min(beta, max(0.0, alpha + beta - u))

            # integral_0^A floor(x / u) dx:
            def int_floor(A_len, step_u):
                # sum_{k >= 1} max(0, A_len - k * step_u)
                k_max = int(A_len // step_u)
                if k_max == 0:
                    return 0.0
                ks = np.arange(1, k_max + 1, dtype=np.float64)
                return float(np.sum(A_len - ks * step_u))

            fl_x = int_floor(alpha, u)
            fl_y = int_floor(beta, u)
            # integral_0^A (floor((x + beta)/u) - 1)_+ dx = sum_{k >= 2} length of {x in [0, alpha] : x + beta >= k*u}
            k_max2 = int((alpha + beta) // u)
            if k_max2 >= 2:
                ks2 = np.arange(2, k_max2 + 1, dtype=np.float64)
                fl_xb = float(np.sum(np.minimum(alpha, np.maximum(0.0, alpha + beta - ks2 * u))))
            else:
                fl_xb = 0.0

            e_step = (
                (avg_nu_U + 1.0) * (len_ind_U / alpha) + (fl_x + fl_xb) / alpha
                + avg_nu_V * (len_ind_V / beta) + (fl_y / beta)
            )
            e_vals[idx_u] = min(avg_wt, e_step)

        E_pole = float(trapz_fn(e_vals, us_p)) + avg_wt * 1e-4
        surplus = A_rank - E_pole - C_inf
        return A_rank, E_pole, C_inf, surplus

    # First sanity check on Matsusaka's original I_3 x I_4 (WITH his +1 bonus vs WITHOUT +1 bonus):
    u_wts_orig = [sum(u) for u in p3]
    u_nus_orig = [sum(1 for x in u if x == 1) for u in p3]
    v_wts_orig = [sum(v) for v in p4]
    v_nus_orig = [sum(1 for x in v if x == 1) for v in p4]
    A_m, E_m, C_m, S_m = eval_fmzv_uncond_ledger(u_wts_orig, u_nus_orig, v_wts_orig, v_nus_orig)
    print(f"\n  [Sanity Check] Matsusaka I_3(8) x I_4(16) WITHOUT (V_p) +1 bonus (in n^2 units, *256 for m^2):")
    print(f"    A_rank = {A_m:.5f} ({A_m*256:.2f} m^2, paper=96.50), E_pole_uncond = {E_m:.5f} ({E_m*256:.2f} m^2, paper_with_Vp=129.75), C_inf = {C_m:.5f} ({C_m*256:.2f} m^2, paper=-33.27)")
    print(f"    Unconditional Surplus (if I_3 x I_4 were clean) = {S_m:.5f} n^2 ({S_m*256:.2f} m^2)")

    # Now evaluate Split (1, 6): U = I_1 (dim 2), V = Clean_V subset Q[I_6] (dim 41)!
    # AND notice: in Clean_V (dim 41 inside 64D Q[I_6]), we can put Q[I_6] in reduced row echelon form ordered by (nu(v), wt(v))
    # so the basis vectors of Clean_V have the SMALLEST possible wt_max and nu_max, AND we can even select the best k_V <= 41 subset of Clean_V!!
    p1 = gen_indices_up_to_weight(1)
    p6 = gen_indices_up_to_weight(6)
    # Sort p6 by (nu(v) + 0.3 * wt(v), wt(v)) so pivot/free variables prefer low nu and low weight!
    p6_sorted = sorted(p6, key=lambda v: (sum(1 for x in v if x == 1), sum(v), v))
    obs_16 = {}
    for ui_idx, u in enumerate(p1):
        for vj_idx, v in enumerate(p6_sorted):
            o3, o33, _ = stuffle_obs(u, v)
            for m, val in o3.items():
                obs_16.setdefault((ui_idx, '3', m), [Fraction(0)] * len(p6_sorted))[vj_idx] += val
            for m, val in o33.items():
                obs_16.setdefault((ui_idx, '33', m), [Fraction(0)] * len(p6_sorted))[vj_idx] += val
    M_16 = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in obs_16.values()])
    ns_16 = M_16.nullspace()
    # Extract (wt_max, nu_max) of each basis vector in ns_16
    v16_stats = []
    for vec in ns_16:
        supp = [p6_sorted[idx] for idx, val in enumerate(vec) if val != 0]
        wm = max(sum(v) for v in supp)
        nm = max(sum(1 for x in v if x == 1) for v in supp)
        v16_stats.append((nm, wm, vec))
    v16_stats.sort(key=lambda t: (t[0], t[1]))

    print(f"\n  Evaluating Split (1, 6): U = I_1 (dim 2) x top k_V vectors of Clean_V (up to dim 41):")
    for k_V in [10, 16, 24, 32, 41]:
        sub_v = v16_stats[:k_V]
        A_r, E_p, C_i, Surp = eval_fmzv_uncond_ledger(
            [0, 1], [0, 1],
            [t[1] for t in sub_v], [t[0] for t in sub_v]
        )
        print(f"    k_V={k_V:2d} (avg_nu_V={np.mean([t[0] for t in sub_v]):.2f}, avg_wt_V={np.mean([t[1] for t in sub_v]):.2f}): A_rank={A_r:.4f}, E_pole={E_p:.4f}, C_inf={C_i:.4f} => Surplus = {Surp:+.4f} n^2")

    # ALSO search for ANY clean pair (U subset Q[I_{w1}], V subset Q[I_{w2}]) with d_U >= 3, 4, 5, 6, 7, 8!!
    # Why did {(), (2), (3)} give dim V = 1 in Q[I_4] earlier? Let's check when U does NOT contain () or when w1=2, w2=5 or w1=3, w2=4!
    # Wait: let's test random/algebraic search (alternating nullspace SVD/exact rational alternating subspaces!) for U subset Q[I_3], V subset Q[I_4]
    # and U subset Q[I_2], V subset Q[I_5]!
    for w1, w2 in [(2, 5), (3, 4)]:
        pw1 = gen_indices_up_to_weight(w1)
        pw2 = gen_indices_up_to_weight(w2)
        print(f"\n  Alternating Bilinear Clean Subspace Search in Q[I_{w1}] (dim {len(pw1)}) x Q[I_{w2}] (dim {len(pw2)}):")
        # Check single elements u in pw1 first
        for u in pw1:
            rows = {}
            for vj, v in enumerate(pw2):
                o3, o33, _ = stuffle_obs(u, v)
                for m, val in o3.items(): rows.setdefault(('3', m), [Fraction(0)] * len(pw2))[vj] += val
                for m, val in o33.items(): rows.setdefault(('33', m), [Fraction(0)] * len(pw2))[vj] += val
            rk = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in rows.values()]).rank() if rows else 0
            if len(pw2) - rk >= 4:
                print(f"    Single u={str(u):12s} -> clean V dim in Q[I_{w2}] = {len(pw2) - rk:2d} / {len(pw2)}")

        # Test subsets of individual clean basis elements or alternating exact search:
        # Start from various target dimensions d_U in 2..len(pw1)-1: pick V0 of dim d_V0, find U = Null(V0), then V = Null(U)!
        np.random.seed(42)
        best_pairs = {}
        for trial in range(40):
            # Pick random small integer subspace V_seed of dim k_seed in 2..12 inside Clean(I_{w2})
            k_seed = np.random.randint(2, min(12, len(pw2)))
            R_mat = np.random.randint(-2, 3, size=(k_seed, len(pw2)))
            # Compute U = Null(V_seed) in Q[I_{w1}]
            rows_U = {}
            for r_idx in range(k_seed):
                v_comb = R_mat[r_idx]
                for ui, u in enumerate(pw1):
                    for vj, v in enumerate(pw2):
                        if v_comb[vj] == 0: continue
                        o3, o33, _ = stuffle_obs(u, v)
                        for m, val in o3.items():
                            rows_U.setdefault((r_idx, '3', m), [Fraction(0)] * len(pw1))[ui] += int(v_comb[vj]) * val
                        for m, val in o33.items():
                            rows_U.setdefault((r_idx, '33', m), [Fraction(0)] * len(pw1))[ui] += int(v_comb[vj]) * val
            if not rows_U:
                continue
            ns_U = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in rows_U.values()]).nullspace()
            if len(ns_U) < 2:
                continue
            # Now compute V = Null(ns_U) in Q[I_{w2}]!
            rows_V = {}
            for u_idx, u_vec in enumerate(ns_U):
                for vj, v in enumerate(pw2):
                    for ui, u in enumerate(pw1):
                        if u_vec[ui] == 0: continue
                        c_u = Fraction(int(u_vec[ui].p), int(u_vec[ui].q))
                        o3, o33, _ = stuffle_obs(u, v)
                        for m, val in o3.items():
                            rows_V.setdefault((u_idx, '3', m), [Fraction(0)] * len(pw2))[vj] += c_u * val
                        for m, val in o33.items():
                            rows_V.setdefault((u_idx, '33', m), [Fraction(0)] * len(pw2))[vj] += c_u * val
            ns_V = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in rows_V.values()]).nullspace() if rows_V else []
            dU, dV = len(ns_U), len(ns_V)
            if dU >= 2 and dV >= 2 and (1.0/dU + 1.0/dV < 1.0):
                key = (dU, dV)
                if key not in best_pairs:
                    best_pairs[key] = (ns_U, ns_V)
        for (dU, dV), (ns_U, ns_V) in sorted(best_pairs.items()):
            u_w = [max(sum(pw1[i]) for i, x in enumerate(vec) if x != 0) for vec in ns_U]
            u_n = [max(sum(1 for c in pw1[i] if c == 1) for i, x in enumerate(vec) if x != 0) for vec in ns_U]
            v_w = [max(sum(pw2[i]) for i, x in enumerate(vec) if x != 0) for vec in ns_V]
            v_n = [max(sum(1 for c in pw2[i] if c == 1) for i, x in enumerate(vec) if x != 0) for vec in ns_V]
            Ar, Ep, Ci, Su = eval_fmzv_uncond_ledger(u_w, u_n, v_w, v_n)
            print(f"    Found Clean Pair (d_U={dU:2d}, d_V={dV:2d}) [1/dU+1/dV={1/dU+1/dV:.3f}]: A_rank={Ar:.4f}, E_pole={Ep:.4f}, C_inf={Ci:.4f} => Surplus = {Su:+.4f} n^2")

# ==============================================================================
# 2. Path A: Lacunary Pole Multiplicity & Sparse Pole Density Audit on {3,4,5,6}
# ==============================================================================
def run_lacunary_pole_audit():
    print("\n==========================================================================")
    print(" [EXP A-1] Lacunary Pole Multiplicities (Non-Prefix Subsets of {1,2,3})")
    print("==========================================================================")
    # Pure-Python helpers (avoiding scipy import in verify_baseline_Bp5)
    from bp5_exact_scan import pf_fast, precompute_Fuk, intervals_to_jumps

    def vp_int(x, p):
        if x == 0: return 10**9
        v = 0
        x = abs(x)
        while x % p == 0:
            x //= p; v += 1
        return v

    def vp_frac(f, p):
        if f == 0: return 10**9
        return vp_int(f.numerator, p) - vp_int(f.denominator, p)

    def padic_snf_valuations(K_frac, p):
        n = len(K_frac)
        v_min = 0
        for i in range(n):
            for j in range(n):
                if K_frac[i][j] != 0:
                    v = vp_frac(K_frac[i][j], p)
                    if v < v_min: v_min = v
        shift = -v_min
        M = shift + 45
        MOD = p ** M
        A = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                f = K_frac[i][j]
                if f != 0:
                    num, den = f.numerator, f.denominator
                    vn, vd = vp_int(num, p), vp_int(den, p)
                    e = shift + vn - vd
                    inv_den = pow((den // (p ** vd)) % MOD, -1, MOD)
                    A[i][j] = (((num // (p ** vn)) % MOD) * inv_den % MOD) * (p ** e) % MOD
        alphas = []
        for k in range(n):
            best_v = M + 1
            br, bc = -1, -1
            for i in range(k, n):
                row = A[i]
                for j in range(k, n):
                    val = row[j] % MOD
                    if val != 0:
                        v = vp_int(val, p)
                        if v < best_v:
                            best_v = v; br, bc = i, j
                            if best_v == 0: break
                if best_v == 0: break
            if best_v >= M - 5:
                alphas.append(None); break
            if br != k: A[k], A[br] = A[br], A[k]
            if bc != k:
                for i in range(n): A[i][k], A[i][bc] = A[i][bc], A[i][k]
            alphas.append(best_v - shift)
            piv_u = A[k][k] // (p ** best_v)
            inv_piv_u = pow(piv_u % MOD, -1, MOD)
            for i in range(k + 1, n):
                ai = A[i][k] % MOD
                if ai == 0: continue
                mult = ((ai // (p ** best_v)) * inv_piv_u) % MOD
                row_i, row_k = A[i], A[k]
                for j in range(k, n):
                    row_i[j] = (row_i[j] - mult * row_k[j]) % MOD
        return alphas

    def primes_up_to(N):
        return list(sp.primerange(2, N + 1))

    intervals = [
        (Fraction(1, 6), Fraction(1, 5), 1),
        (Fraction(1, 5), Fraction(1, 4), -2),
        (Fraction(1, 3), Fraction(2, 5), 3),
    ]
    jumps = intervals_to_jumps(intervals)
    mu = 3.0 / 20.0
    denoms = [3, 4, 5, 6]

    # Compare exact finite-dimensional performance at n ~ 24..30 of:
    # 1) Standard Mixed-Order Baseline: core=( {1,2,3}, {1,2,3} ), mid=alt({1,2},{1})/({1},{1,2}), outer=({1},{1})
    # 2) Lacunary Core Type I: core=alt( {3},{2} ) / ( {2},{3} ) [1D per pole, 100% C5 rank, NO r=1,2 waste!], mid=alt({2},{1})/({1},{2}) or ({1,2},{1}), outer=({1},{1})
    # 3) Lacunary Core Type II: core=( {2,3}, {2,3} ) [2D per pole, 100% C5 rank 2, drops r=1,s=1!], mid=alt({1,2},{1}), outer=({1},{1})
    # 4) Lacunary Core Type III: core=alt( {1,3},{1,2} ) / ( {1,2},{1,3} ) [2D per pole]
    # 5) Arithmetic-sieved poles: Odd poles only a in {1,3,5,...}; Coprime-to-6 poles a == +-1 mod 6; Gapped poles!

    def test_finite_config(name, rows, cols):
        assert len(rows) == len(cols)
        n = len(rows)
        amax = max(max(a for a, _ in rows), max(b for b, _ in cols))
        L_ex = precompute_Fuk(amax, 6, jumps)
        K_frac = [[Fraction(0)] * n for _ in range(n)]
        M_C5 = np.zeros((n, n), dtype=np.float64)
        for i, (a, r) in enumerate(rows):
            for j, (b, s) in enumerate(cols):
                pf = pf_fast(a, r, b, s)
                val = Fraction(0)
                for uk, ck in pf.items():
                    val += ck * L_ex[uk]
                K_frac[i][j] = val
                if a == b and r + s == 5:
                    M_C5[i, j] = 1.0

        rk_c5 = int(np.linalg.matrix_rank(M_C5))

        from sympy.polys.matrices import DomainMatrix
        from sympy.polys.domains import QQ
        dm_rows = [[QQ(f.numerator, f.denominator) for f in row] for row in K_frac]
        det_q = DomainMatrix(dm_rows, (n, n), QQ).det()
        if det_q == 0:
            print(f"  {name:42s} | n={n:2d} | EXACT SINGULAR (det=0)!")
            return
        num_int = abs(int(det_q.numerator))
        den_int = abs(int(det_q.denominator))
        log_num = math.log(num_int)
        log_den = math.log(den_int)
        c_inf_emp = (log_num - log_den) / (n * n)
        e_den_true = log_den / (n * n)

        # Exact p-adic SNF denominator cost over all primes p <= 6 * amax
        ps_pole = primes_up_to(6 * amax + 2)
        snf_cost = 0.0
        for p in ps_pole:
            alphas = padic_snf_valuations(K_frac, p)
            neg_sum = sum(-a for a in alphas if a is not None and a < 0)
            snf_cost += neg_sum * math.log(p)
        e_snf_emp = snf_cost / (n * n)

        # Exact hypothetical W_5 bad-prime rank drop gain over all primes p in (amax, 7*n]
        #Wait: we can compute EXACT F_p rank of the local SNF-cleared / synthetic W_5 matrix at EVERY prime p!!
        # How? For each prime p > 2: if we assume p in W_5 (so B_{p-5} == 0 mod p!), what is the EXACT p-adic valuation gain
        # of det K if B_{p-5} were 0 mod p?!
        # For p > 6 * amax (no pole/endpoint collisions at all!): K mod p == sum_{t} w(t/p) E(t) O(t)^T (mod p),
        # whose rank over F_p we can compute EXACTLY by constructing the evaluation matrix mod p!!
        # What about amax < p <= 6 * amax (overlapping collision + rank drop regime)?!
        # Even better: at p = 37 (which IS a REAL W_5 prime!!), v_37(det K) + SNF_neg_sum(37) IS the exact integer rank-drop valuation!!
        # AND for ANY prime p > amax, we can compute the exact guaranteed subblock rank drop!
        # Let's compute BOTH: (a) guaranteed analytic A_rank_emp sum over primes p <= int(n/mu) + 10;
        # (b) real v_37(det K) check!
        alphas_37 = padic_snf_valuations(K_frac, 37)
        vp37_det = sum(a for a in alphas_37 if a is not None)
        snf37_neg = sum(-a for a in alphas_37 if a is not None and a < 0)
        snf37_pos = sum(a for a in alphas_37 if a is not None and a > 0)

        # Compute exact mod-p evaluation rank for all p > amax up to int(n/mu)+5 on the collision-free subblock!
        ps_all = [p for p in primes_up_to(int(n / mu) + 20) if p > amax]
        a_rank_sum = 0.0
        for p in ps_all:
            # Find rows i and cols j whose poles a < p/6 and a + b < p? No, all poles a <= min(amax, (p-1)//2) have NO cross-pole collision a+b=p!
            # Wait: let's measure EXACT rank over F_p of the submatrix where K_frac[i][j] has NO p in denominator AND no endpoint collision (6*a < p, 6*b < p)!
            # Plus for 6*a >= p we can also use the exact formula! Better: for p > 6*amax, ALL entries are p-integral and equal to evaluation sum mod p!
            # Let's compute exact subblock rank drop for every p > amax:
            clean_r = [i for i, (a, r) in enumerate(rows) if 6 * a < p and 2 * a < p]
            clean_c = [j for j, (b, s) in enumerate(cols) if 6 * b < p and 2 * b < p]
            # Wait: even if 6*a >= p (as long as a + b < p), the conservative formula handles collisions via Schur complement!
            # Let's evaluate the exact discrete counterpart of eval_rgain_of_u:
            B_p = min(amax, (p - 1) // 2)
            sub_r = [(a, r) for (a, r) in rows if a <= B_p]
            sub_c = [(b, s) for (b, s) in cols if b <= B_p]
            if len(sub_r) + len(sub_c) <= n:
                continue
            # Count active support points |S_p(w)| in (0, p/2):
            sp_pts = []
            for a_iv, b_iv, w_iv in intervals:
                if w_iv != 0:
                    t_low = int(a_iv * p) + 1
                    t_high = int((b_iv * p - Fraction(1, 10**9)))  # strict < b_iv * p
                    # exact strict inequality: a_iv * p < t < b_iv * p
                    for t in range(1, (p + 1) // 2):
                        if a_iv * p < t < b_iv * p:
                            sp_pts.append(t)
            r_eval = len(sp_pts)
            # Group sub_r, sub_c by pole a <= B_p
            poles_sub = sorted(list(set([a for a, _ in sub_r] + [b for b, _ in sub_c])))
            drank_tot = 0
            for a in poles_sub:
                R_set = [r for x, r in sub_r if x == a]
                S_set = [s for y, s in sub_c if y == a]
                ell = sum(1 for d in denoms for c in range(1, d * a) if math.gcd(c, d) == 1 and c * p < d * a)
                if ell == 0:
                    continue
                in_s = 1 if any(a_iv * p < a < b_iv * p for a_iv, b_iv, w_iv in intervals if w_iv != 0) else 0
                is_iso = (a + amax < p)
                # Careful! If R_set is LACUNARY (e.g. {3} without {1,2}), can an isolated pole do triangular basis reduction?
                # If R_set = {1,..,R} (prefix!), LR = min(ell, R); if R_set is NOT a prefix, without lower orders we must scale the whole |R_set| rows to 0 mod p (so core contribution is 0, drank <= min(ell, |R_set| + |S_set|) - in_s)!
                is_prefix_R = (sorted(R_set) == list(range(1, len(R_set) + 1)))
                is_prefix_S = (sorted(S_set) == list(range(1, len(S_set) + 1)))
                if is_iso and is_prefix_R and is_prefix_S:
                    LR = min(ell, len(R_set))
                    LS = min(ell, len(S_set))
                    drank_tot += min(ell, max(LR, LS) + 1) - in_s
                else:
                    drank_tot += min(ell, len(R_set) + len(S_set)) - in_s
            gain_p = max(0, len(sub_r) + len(sub_c) - n - (r_eval + drank_tot))
            a_rank_sum += gain_p * math.log(p)
        a_rank_emp = a_rank_sum / (n * n)
        surp_snf = a_rank_emp - e_snf_emp - c_inf_emp
        surp_true_den = a_rank_emp - e_den_true - c_inf_emp
        print(f"  {name:40s} | n={n:2d}, am={amax:2d}, r5={rk_c5:2d} | A_rk={a_rank_emp:.4f} | E_SNF={e_snf_emp:.4f} (E_den={e_den_true:.4f}) | C_inf={c_inf_emp:+.4f} | Surp_SNF={surp_snf:+.4f} | v37(num/den)=({vp_int(num_int,37)},{vp_int(den_int,37)})")

    # Build configs at n = 24!
    # 1. Baseline Mixed-Order at n = 24: Z*24 ~ 3.5 -> a=1..3: (1,2,3)x(1,2,3) [9]; a=4..9: alt(1,2)x(1) [9]; a=10..15: (1)x(1) [6] -> total n=24, amax=15! (rC5 = 2*3 = 6)
    r_base, c_base_l = [], []
    for a in range(1, 4):
        r_base.extend([(a, 1), (a, 2), (a, 3)])
        c_base_l.extend([(a, 1), (a, 2), (a, 3)])
    for a in range(4, 10):
        if a % 2 == 0:
            r_base.extend([(a, 1), (a, 2)]); c_base_l.extend([(a, 1)])
        else:
            r_base.extend([(a, 1)]); c_base_l.extend([(a, 1), (a, 2)])
    for a in range(10, 16):
        r_base.append((a, 1)); c_base_l.append((a, 1))
    test_finite_config("1. Baseline {1,2,3}[3]+alt21[6]+11[6]", r_base, c_base_l)

    # 2. Lacunary Core I: replace a=1..3 (9 dims, rC5=6) by a=1..6 alt ({3},{2})/({2},{3}) [6 dims, rC5=6!!], a=7..14 alt21 [12 dims], a=15..20 (1,1) [6 dims]?
    # Wait: keep amax=15! Take a=1..4 alt ({3},{2})/({2},{3}) [4 dims, rC5=4] or a=1..6 alt({3},{2}) [6 dims, rC5=6], a=7..14 alt21 [12 dims], a=15..20 -> let's keep amax=14 or 15!
    # If amax=15 with n=24: we need 24 dims across 15 poles!
    # Try a=1..4: ({2,3} x {2,3}) [8 dims, rC5=8!!], a=5..12: alt({1,2}x{1}) [12 dims], a=13..16: ({1}x{1}) [4 dims] -> n=24, amax=16!
    r_lac23, c_lac23 = [], []
    for a in range(1, 5):
        r_lac23.extend([(a, 2), (a, 3)])
        c_lac23.extend([(a, 2), (a, 3)])
    for a in range(5, 13):
        if a % 2 == 1:
            r_lac23.extend([(a, 1), (a, 2)]); c_lac23.extend([(a, 1)])
        else:
            r_lac23.extend([(a, 1)]); c_lac23.extend([(a, 1), (a, 2)])
    for a in range(13, 17):
        r_lac23.append((a, 1)); c_lac23.append((a, 1))
    test_finite_config("2. Lacunary {2,3}[4]+alt21[8]+11[4]", r_lac23, c_lac23)

    # 3. Lacunary Core {1,3}x{1,2} / {1,2}x{1,3} on a=1..4 [8 dims], a=5..12 alt21 [12 dims], a=13..16 (1,1) [4 dims]
    r_lac13, c_lac13 = [], []
    for a in range(1, 5):
        if a % 2 == 1:
            r_lac13.extend([(a, 1), (a, 3)]); c_lac13.extend([(a, 1), (a, 2)])
        else:
            r_lac13.extend([(a, 1), (a, 2)]); c_lac13.extend([(a, 1), (a, 3)])
    for a in range(5, 13):
        if a % 2 == 1:
            r_lac13.extend([(a, 1), (a, 2)]); c_lac13.extend([(a, 1)])
        else:
            r_lac13.extend([(a, 1)]); c_lac13.extend([(a, 1), (a, 2)])
    for a in range(13, 17):
        r_lac13.append((a, 1)); c_lac13.append((a, 1))
    test_finite_config("3. Lacunary alt({1,3}x{1,2})[4]+alt21[8]", r_lac13, c_lac13)

    # 4. Super-compact Lacunary: on a=1..4 put ({1,3}x{1,2}) PLUS wait: can we put {3}x{2} on a=1..4 [4 dims], alt21 on a=5..16 [18 dims], 11 on 17..18 [2 dims] -> n=24, amax=18?
    r_lac32, c_lac32 = [], []
    for a in range(1, 5):
        if a % 2 == 1:
            r_lac32.append((a, 3)); c_lac32.append((a, 2))
        else:
            r_lac32.append((a, 2)); c_lac32.append((a, 3))
    for a in range(5, 17):
        if a % 2 == 1:
            r_lac32.extend([(a, 1), (a, 2)]); c_lac32.extend([(a, 1)])
        else:
            r_lac32.extend([(a, 1)]); c_lac32.extend([(a, 1), (a, 2)])
    for a in range(17, 19):
        r_lac32.append((a, 1)); c_lac32.append((a, 1))
    test_finite_config("4. Pure Lacunary alt({3}x{2})[4]+alt21[12]", r_lac32, c_lac32)

    # 5. Odd poles only! Poles a in {1, 3, 5, ..., 29} (15 odd poles, same structure as Baseline 1!)
    odd_poles = [2 * k - 1 for k in range(1, 16)]
    r_odd, c_odd = [], []
    for idx_p, a in enumerate(odd_poles, 1):
        if idx_p <= 3:
            r_odd.extend([(a, 1), (a, 2), (a, 3)]); c_odd.extend([(a, 1), (a, 2), (a, 3)])
        elif idx_p <= 9:
            if idx_p % 2 == 0:
                r_odd.extend([(a, 1), (a, 2)]); c_odd.extend([(a, 1)])
            else:
                r_odd.extend([(a, 1)]); c_odd.extend([(a, 1), (a, 2)])
        else:
            r_odd.append((a, 1)); c_odd.append((a, 1))
    test_finite_config("5. Odd Poles {1,3,..,29} Mixed-Order", r_odd, c_odd)

    # 6. Coprime-to-6 poles! a in {1, 5, 7, 11, 13, ...}
    cp6_poles = [x for x in range(1, 60) if math.gcd(x, 6) == 1][:15]
    r_cp6, c_cp6 = [], []
    for idx_p, a in enumerate(cp6_poles, 1):
        if idx_p <= 3:
            r_cp6.extend([(a, 1), (a, 2), (a, 3)]); c_cp6.extend([(a, 1), (a, 2), (a, 3)])
        elif idx_p <= 9:
            if idx_p % 2 == 0:
                r_cp6.extend([(a, 1), (a, 2)]); c_cp6.extend([(a, 1)])
            else:
                r_cp6.extend([(a, 1)]); c_cp6.extend([(a, 1), (a, 2)])
        else:
            r_cp6.append((a, 1)); c_cp6.append((a, 1))
    test_finite_config("6. Coprime-to-6 Poles Mixed-Order", r_cp6, c_cp6)

if __name__ == "__main__":
    run_lacunary_pole_audit()
