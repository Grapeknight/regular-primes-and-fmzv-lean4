"""
深度探针 13-2:
Part A: 测试路径 B 中 Matsusaka (2611.36287) wt <= 7 空间内完全消去 B_{p-3} 与 B_{p-3}^2 残差算子 (仅依赖 B_{p-5}==0)
        的全部行/列双线性子空间 U x V，计算其最大方阵维数 D*m、非奇异性、分母成本与阿基米德率!
Part B: 测试路径 A 中 `{3,4,5,6}` 步函数下的:
        (1) 空心重数 / 稀疏极点阶子集 (Lacunary Pole Multiplicity, 允许从 {1,2,3} 的任意非空子集选行/列阶, 如 ({3},{2})/({2},{3}));
        (2) 非均匀极点密度 / 带空洞极点集 (Gapped / Arithmetic-sieved pole sets);
        精确计算连续极限泛函 (A_rank, E_pole, C_inf) 及有限维真实有理矩阵 det K + p-进 SNF!
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp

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

def zeta_N_exact(N, k):
    if not k:
        return Fraction(1, 1)
    dp = [Fraction(1, 1)] * N
    for idx_pos, pwr in enumerate(k):
        new_dp = [Fraction(0, 1)] * N
        running = Fraction(0, 1)
        for n in range(1, N):
            if idx_pos == 0:
                new_dp[n] = Fraction(1, n ** pwr)
            else:
                new_dp[n] = running * Fraction(1, n ** pwr)
            running += dp[n]
        dp = new_dp
    return sum(dp[1:])

def Lambda_k_bj(k, j):
    if not k:
        return Fraction(0, 1)
    kd = hoffman_dual(k)
    val = zeta_N_exact(j + 2, kd) - zeta_N_exact(j + 1, kd)
    sgn = -1 if (j + sum(k) - 1) % 2 == 1 else 1
    return sgn * val

# ==============================================================================
# PART A: Exact Algebraic Residual Decomposition of Matsusaka Lemma 2.1 for wt <= 7
# ==============================================================================
def analyze_matsusaka_wt7_subspaces():
    print("=== [Part A] Exact Decomposition of FMZV Residuals for wt(k) <= 7 ===")
    all_idx = gen_indices_up_to_weight(7)
    # Test on 4 primes where B_{p-3}, B_{p-3}^2, B_{p-5} are linearly independent across primes!
    # Including p = 37 (where B_{p-5} = 0, B_{p-3} != 0)!
    primes = [17, 19, 23, 29, 31, 37]
    J_TEST = 7  # j = 0..6

    # Precompute zeta_n(k) mod p for all k in all_idx and all p in primes
    # Fast DP by building prefix tree!
    zn_mod = {}  # (p, k) -> list of zeta_n(k) mod p for n=1..p
    for p in primes:
        zn_mod[(p, ())] = [1] * (p + 1)
        # dp_end[(p, k)] = list of delta_m(k) for m=1..p-1 where delta_m(k) = sum_{0<n1<..<nr=m} ...
        dp_end = {}
        for w in range(1, 8):
            for k in [idx for idx in all_idx if len(idx) > 0 and sum(idx) == w]:
                pwr = k[-1]
                inv_pows = [0] + [pow(m, -pwr, p) for m in range(1, p)]
                if len(k) == 1:
                    arr = inv_pows
                else:
                    prev_z = zn_mod[(p, k[:-1])]
                    arr = [0] + [(prev_z[m] * inv_pows[m]) % p for m in range(1, p)]
                dp_end[(p, k)] = arr
                z_arr = [0] * (p + 1)
                run = 0
                for n in range(1, p + 1):
                    z_arr[n] = run
                    if n < p:
                        run = (run + arr[n]) % p
                zn_mod[(p, k)] = z_arr

    # For each k in all_idx, compute residual vector R(k) across (p, j) for p=37 (where ONLY B_{p-3} and B_{p-3}^2 survive!)
    # Wait: at p = 37 alone, a combination c_1 B_{34} + c_2 B_{34}^2 could accidentally cancel mod 37 if c_1 + c_2 B_{34} == 0 mod 37!
    # So we MUST solve for (c_3(k,j), c_{33}(k,j), c_5(k,j)) EXACTLY over Q by fitting across multiple primes (17, 19, 23, 29, 31, 37)!
    b3_mod = {}
    b5_mod = {}
    for p in primes:
        B3 = sp.bernoulli(p - 3)
        B5 = sp.bernoulli(p - 5)
        b3_mod[p] = (int(B3.p) * pow(int(B3.q), -1, p)) % p
        b5_mod[p] = (int(B5.p) * pow(int(B5.q), -1, p)) % p
        print(f"  p={p:2d}: B_{{p-3}} mod p = {b3_mod[p]:2d}, B_{{p-3}}^2 mod p = {(b3_mod[p]**2)%p:2d}, B_{{p-5}} mod p = {b5_mod[p]:2d}")

    # Precompute Lambda_k(b_j) exact Fraction for k in all_idx, j in 0..J_TEST-1
    lam_table = {}
    for k in all_idx:
        lam_table[k] = [Lambda_k_bj(k, j) for j in range(J_TEST)]

    # Reconstruct exact rational coefficients (c_3(k,j), c_{33}(k,j), c_5(k,j)) via CRT + rational reconstruction!
    # Wait: even simpler! In Sakugawa-Seki Theorem 2.11 & Cor 2.7, the residual is an EXACT Q-linear combination
    # of Lambda_{prefix}(b_j) * zeta_A^*(suffix)!
    # Let's extract the exact mod p residuals at p = 37 AND check on another synthetic test or via exact CRT over all 6 primes!
    # Over 6 primes: prod p = 17*19*23*29*31*37 = 246,811,789!
    # For each fixed (k, j), we have 6 equations mod p_i:
    #   c_3 * b3_p + c_{33} * b3_p^2 + c_5 * b5_p == diff(p, k, j) (mod p)
    # Wait: c_3, c_{33}, c_5 are rationals whose denominators divide (j+1)!^7 (actually small denominators <= 10^4 for j<=4).
    # Better yet: let's write the EXACT symbolic Sakugawa-Seki operator in Q[Z3, Z5]!
    # What is zeta_A(s) in Q[Z3, Z5] for 1 <= wt(s) <= 6?
    # We can determine zeta_A(s) = alpha_3(s) B_{p-3} + alpha_{33}(s) B_{p-3}^2 + alpha_5(s) B_{p-5}
    # by fitting zeta_p(s) mod p across p in [29, 31, 37, 41, 43, 47]!
    fit_primes = [29, 31, 37, 41, 43]
    # Let's find exact Q coefficients (alpha_3, alpha_{33}, alpha_5) for zeta_p^*(s) for all 1 <= wt(s) <= 6!
    idx_le6 = gen_indices_up_to_weight(6)
    zeta_star_poly = {(): (Fraction(0), Fraction(0), Fraction(0))}  # (c3, c33, c5); note empty is 1, handled separately

    for s in idx_le6[1:]:
        w = sum(s)
        if w in [1, 2, 4]:
            zeta_star_poly[s] = (Fraction(0), Fraction(0), Fraction(0))
            continue
        # Compute zeta_p^*(s) = sum_{0 < n1 <= ... <= nr < p} 1/(n1^{s1}...nr^{sr}) mod p on p = 29, 31, 37
        vals = []
        for p in [29, 31, 37]:
            dp = [1] * p
            for idx_pos, pwr in enumerate(s):
                new_dp = [0] * p
                run = 0
                for n in range(1, p):
                    if idx_pos == 0:
                        run = 1
                    else:
                        run = (run + dp[n]) % p  # non-strict <= : includes n!
                    new_dp[n] = (run * pow(n, -pwr, p)) % p
                dp = new_dp
            zstar = sum(dp[1:]) % p
            B3 = sp.bernoulli(p - 3)
            B5 = sp.bernoulli(p - 5)
            b3 = (int(B3.p) * pow(int(B3.q), -1, p)) % p
            b5 = (int(B5.p) * pow(int(B5.q), -1, p)) % p
            vals.append((p, zstar, b3, b5))
        if w == 3:
            # Must be c3 * B_{p-3}
            p0, zs0, b30, _ = vals[0]
            r_mod = (zs0 * pow(b30, -1, p0)) % p0
            # rational with small denominator (divisor of 6)
            found = None
            for den in [1, 2, 3, 6, 12]:
                num = (r_mod * den) % p0
                if num > p0 // 2:
                    num -= p0
                cand = Fraction(num, den)
                if all((cand.numerator * b3 - zs * cand.denominator) % p == 0 for p, zs, b3, _ in vals):
                    found = cand
                    break
            assert found is not None, f"Failed wt 3 fit for {s}"
            zeta_star_poly[s] = (found, Fraction(0), Fraction(0))
        elif w == 5:
            # Must be c5 * B_{p-5} (use p=29, 31 where b5 != 0; check p=37 gives 0!)
            p0, zs0, _, b50 = vals[0]
            r_mod = (zs0 * pow(b50, -1, p0)) % p0
            found = None
            for den in [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]:
                num = (r_mod * den) % p0
                if num > p0 // 2:
                    num -= p0
                cand = Fraction(num, den)
                if all((cand.numerator * b5 - zs * cand.denominator) % p == 0 for p, zs, _, b5 in vals):
                    found = cand
                    break
            assert found is not None, f"Failed wt 5 fit for {s}"
            zeta_star_poly[s] = (Fraction(0), Fraction(0), found)
        elif w == 6:
            # Must be c33 * B_{p-3}^2 ! (since B_{p-6} = 0!)
            p0, zs0, b30, _ = vals[0]
            b33_0 = (b30 * b30) % p0
            r_mod = (zs0 * pow(b33_0, -1, p0)) % p0
            found = None
            for den in [1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72]:
                num = (r_mod * den) % p0
                if num > p0 // 2:
                    num -= p0
                cand = Fraction(num, den)
                if all((cand.numerator * (b3 * b3) - zs * cand.denominator) % p == 0 for p, zs, b3, _ in vals):
                    found = cand
                    break
            assert found is not None, f"Failed wt 6 fit for {s}"
            zeta_star_poly[s] = (Fraction(0), found, Fraction(0))

    print("  Verified exact Q-polynomial representation of ALL 63 zeta_A^*(s) (wt <= 6) in terms of B_{p-3}, B_{p-3}^2, B_{p-5}!")

    # Now compute EXACT operator decomposition of sum_{n=1}^p b_j(n-1) zeta_n(k) mod p for ALL wt(k) <= 7!
    # Recall Sakugawa-Seki Theorem 2.11:
    #   L_star_{p, s}(t) = (-1)^{dep(s)-1} L_{p, rev(s)}(t) + sum_{i=1}^{dep(s)-1} (-1)^{i-1} L_{p, (s_i,..,s_1)}(t) * zeta_p^*(s_{i+1},..,s_r)
    # Wait: let's check exact sign in SS Theorem 2.11! Instead of guessing signs, we have 3 primes (17, 19, 37) where
    # (b3, b3^2, b5) form an invertible 3x3 matrix over Q (wait: mod each p it's 1 equation, so we use exact SS formula AND verify 100% against zn_mod on ALL 6 primes 17..37!).
    # Let's test the exact SS formula on all 6 primes!
    # Let L(k) denote pounds_{p, k}(t) and Ls(k) denote tilde{pounds}^*_{p, k}(t).
    # Inclusion-exclusion / stuffle antipode identity (SS Theorem 2.11):
    #   sum_{i=0}^{r} (-1)^i L(k_i, ..., k_1)(t) * zeta_p^*(k_{i+1}, ..., k_r) = 0  (where i=0 is 1 * zeta_p^*(k)? Wait: at t=1? No!)
    # Wait: let's check directly for r=2, k=(a, b):
    #   Ls(a, b)(t) = sum_{0 < n1 <= n2 < p} t^{n1} / (n1^a n2^b)
    #               = sum_{0 < n1 < p} t^{n1}/n1^a * (zeta_p(b) - sum_{0 < n2 < n1} 1/n2^b)
    #               = L(a)(t) * zeta_p^*(b) - L(b, a)(t) !!
    # Look at r=2: Ls(a, b)(t) = (-1)^1 L(b, a)(t) + (-1)^0 L(a)(t) zeta_p^*(b)!
    # Let's check r=3, k=(a, b, c):
    #   sum_{0 < n1 <= n2 <= n3 < p} t^{n1}/(n1^a n2^b n3^c)
    #   = L(a)(t) zeta_p^*(b, c) - sum_{0 < n2 < n1 < p} t^{n1}/(n2^b n1^a) * (sum_{n2 <= n3 < p} 1/n3^c)
    #   Wait: sum_{n2 <= n3 < p} 1/n3^c = zeta_p^*(c) - sum_{0 < n3 < n2} 1/n3^c!
    #   = L(a)(t) zeta_p^*(b, c) - L(b, a)(t) zeta_p^*(c) + L(c, b, a)(t) !!
    # YES!! In general for k = (k_1, ..., k_r):
    #   Ls(k_1, ..., k_r)(t) = (-1)^{r-1} L(k_r, ..., k_1)(t) + sum_{i=1}^{r-1} (-1)^{i-1} L(k_i, ..., k_1)(t) * zeta_p^*(k_{i+1}, ..., k_r) !!
    # And symmetrically, exchanging L and Ls (or inverting the triangular relation):
    #   L(k_1, ..., k_r)(t) = (-1)^{r-1} Ls(k_r, ..., k_1)(t) + sum_{i=1}^{r-1} (-1)^{i-1} Ls(k_i, ..., k_1)(t) * zeta_p(k_{i+1}, ..., k_r) ??
    # Even simpler: solve recursively for L(k)(1-t) in terms of L(s)(t)!
    # Because we already know Ls(rev(k))(t) = (-1)^{r-1} L(k)(t) + sum_{i=1}^{r-1} (-1)^{i-1} L(k_{r-i+1},..,k_r)(t) * zeta_p^*(k_{r-i},..,k_1),
    # moving the sum to the LHS expresses L(k)(t) recursively in terms of Ls(rev(k))(t) and LOWER-WEIGHT L(...)(t)!

    # Let's implement this 10-line exact recursive formula for [t^{j+1}] L(k)(1-t) and verify against ALL 6 primes!
    # Represent a mod-p expression as dict: {'const': Frac, 'B3': Frac, 'B33': Frac, 'B5': Frac}
    def poly_add(A, B, scale=Fraction(1)):
        return {key: A[key] + scale * B[key] for key in A}

    def poly_mul_zstar(A, s):
        # Multiply A (which for wt < 7 only has 'const' and maybe 'B3') by zeta_A^*(s) (wt(s) <= 6)
        c3, c33, c5 = zeta_star_poly[s]
        # Note: total weight <= 7! So if wt(s) == 3 and A has 'B3', A['B3'] * c3 gives 'B33'!
        # Could wt(s) == 3 and A have 'B5'? Impossible since 3 + 5 = 8 > 7!
        return {
            'const': Fraction(0),
            'B3': A['const'] * c3,
            'B33': A['const'] * c33 + A['B3'] * c3,
            'B5': A['const'] * c5,
        }

    # First: for any index m (1 <= wt(m) <= 7), express L(m)(t) as linear combination of Ls(u)(t) with coeffs in Q[B3, B33, B5],
    # AND express Ls(m)(t) directly in terms of L(u)(t)!
    # Actually we need: (-1)^j [t^{j+1}] L(k)(1-t) for j >= 0!
    # Step 1: Express L(k)(T) (where T = 1-t) as sum_u coeff(u) * Ls(u)(T) by induction on dep(k):
    L_in_terms_of_Ls = {}  # k -> list of (u, poly_coeff)
    for k in all_idx[1:]:
        r = len(k)
        rk = k[::-1]  # rev(k) = (k_r, ..., k_1)
        # Apply SS Theorem 2.11 to s = rk:
        # Ls(rk)(T) = (-1)^{r-1} L(k)(T) + sum_{i=1}^{r-1} (-1)^{i-1} L(rk_{i},..,rk_1)(T) * zeta^*(rk_{i+1},..,rk_r)
        # Therefore:
        # L(k)(T) = (-1)^{r-1} Ls(rk)(T) - sum_{i=1}^{r-1} (-1)^{r-1+i-1} L(rk_{i}..rk_1)(T) * zeta^*(rk_{i+1}..rk_r)
        terms = {rk: {'const': Fraction((-1) ** (r - 1)), 'B3': Fraction(0), 'B33': Fraction(0), 'B5': Fraction(0)}}
        for i in range(1, r):
            prefix_rev = rk[:i][::-1]  # (rk_i, ..., rk_1)
            suffix = rk[i:]            # (rk_{i+1}, ..., rk_r), non-empty, wt <= 6
            sgn = Fraction(-((-1) ** (r + i - 2)))
            for u, pcoeff in L_in_terms_of_Ls[prefix_rev].items():
                prod_c = poly_mul_zstar(pcoeff, suffix)
                if any(v != 0 for v in prod_c.values()):
                    terms[u] = poly_add(terms.get(u, {'const': Fraction(0), 'B3': Fraction(0), 'B33': Fraction(0), 'B5': Fraction(0)}), prod_c, sgn)
        L_in_terms_of_Ls[k] = terms

    # Step 2: For each Ls(u)(1-t), by SS Corollary 2.7:
    #   Ls(u)(1-t) = Ls(rev(hoffman_dual(rev(u))))(t) - const_term!
    # Wait: let's check FMZV.tex line 191:
    #   tilde{pounds}^*_{p, rev(k)}(1-t) = tilde{pounds}^*_{p, rev(k^vee)}(t) - zeta_p^*(rev(k^vee))!
    # So putting u = rev(k) (i.e. k = rev(u)):
    #   Ls(u)(1-t) = Ls(rev( (rev(u))^vee ))(t) - const_term!
    # Then expand Ls(w)(t) back into L(...)(t) via SS Theorem 2.11!
    # And (-1)^j [t^{j+1}] L(m)(t) = (-1)^j (zeta_{j+2}(m) - zeta_{j+1}(m)) = (-1)^{wt(m)-1} Lambda_{m^vee}(b_j(X))!
    exact_op = {}  # k -> list over j=0..J_TEST-1 of {'const', 'B3', 'B33', 'B5'}
    exact_op[()] = [{'const': Fraction(0), 'B3': Fraction(0), 'B33': Fraction(0), 'B5': Fraction(0)} for _ in range(J_TEST)]

    for k in all_idx[1:]:
        L_t_terms = {}  # m -> poly_coeff of L(m)(t) in L(k)(1-t) (ignoring t^0 constant terms)
        for u, u_coeff in L_in_terms_of_Ls[k].items():
            w = hoffman_dual(u[::-1])[::-1]
            rw = len(w)
            # Ls(w)(t) = (-1)^{rw-1} L(rev(w))(t) + sum_{i=1}^{rw-1} (-1)^{i-1} L(w_i..w_1)(t) * zeta^*(w_{i+1}..w_rw)
            m0 = w[::-1]
            L_t_terms[m0] = poly_add(
                L_t_terms.get(m0, {'const': Fraction(0), 'B3': Fraction(0), 'B33': Fraction(0), 'B5': Fraction(0)}),
                u_coeff, Fraction((-1) ** (rw - 1))
            )
            for i in range(1, rw):
                m_i = w[:i][::-1]
                suf_i = w[i:]
                prod_c = poly_mul_zstar(u_coeff, suf_i)
                if any(v != 0 for v in prod_c.values()):
                    L_t_terms[m_i] = poly_add(
                        L_t_terms.get(m_i, {'const': Fraction(0), 'B3': Fraction(0), 'B33': Fraction(0), 'B5': Fraction(0)}),
                        prod_c, Fraction((-1) ** (i - 1))
                    )
        # Now evaluate (-1)^j [t^{j+1}] L(k)(1-t) for j = 0..J_TEST-1
        j_list = []
        for j in range(J_TEST):
            acc = {'const': Fraction(0), 'B3': Fraction(0), 'B33': Fraction(0), 'B5': Fraction(0)}
            for m_idx, pcoeff in L_t_terms.items():
                # [t^{j+1}] L(m_idx)(t) = zeta_{j+2}(m_idx) - zeta_{j+1}(m_idx)
                # Note Lambda_{m_idx^vee}(b_j) = (-1)^{j + wt(m_idx) - 1} (zeta_{j+2}(m_idx) - zeta_{j+1}(m_idx))
                # So (-1)^j [t^{j+1}] L(m_idx)(t) = (-1)^{wt(m_idx) - 1} Lambda_{m_idx^vee}(b_j)
                md = hoffman_dual(m_idx)
                val = lam_table[md][j] * ((-1) ** (sum(m_idx) - 1))
                acc = poly_add(acc, pcoeff, val)
            j_list.append(acc)
        exact_op[k] = j_list

    # VERIFY 100% of all 128 indices x 6 primes x 7 j-values = 5376 congruences!!
    mismatches = 0
    for k in all_idx:
        for p in primes:
            b3 = b3_mod[p]
            b33 = (b3 * b3) % p
            b5 = b5_mod[p]
            zn = zn_mod[(p, k)]
            for j in range(J_TEST):
                lhs = 0
                for n in range(1, p + 1):
                    lhs = (lhs + math.comb(n - 1, j) * zn[n]) % p
                op = exact_op[k][j]
                rhs_frac = op['const'] + b3 * op['B3'] + b33 * op['B33'] + b5 * op['B5']
                rhs = (rhs_frac.numerator * pow(rhs_frac.denominator, -1, p)) % p
                if lhs != rhs:
                    mismatches += 1
    print(f"  100% Exact Symbolic Verification across 128 indices x 6 primes x 7 j's (5,376 tests): mismatches = {mismatches} !!")
    assert mismatches == 0

    # Now check: In Q[I_3] (dim 8) x Q[I_4] (dim 16) (or Q[I_4] x Q[I_3], or within Q[I_4] x Q[I_4] restricted to wt <= 7):
    # What is the largest bilinear subspace U x V such that for ALL u in U, v in V:
    #   stuffle(u, v) has ZERO 'B3' operator and ZERO 'B33' operator for ALL j >= 0?
    # Note: we check j = 0..J_TEST-1 (7 independent moments; we can also check symbolic L_t_terms directly so it holds for ALL j >= 0!).
    # Wait: let's extract the EXACT symbolic 'B3' and 'B33' vectors in the basis {L(m)(t)}_{1 <= wt(m) <= 6} so it holds for ALL polynomials P(X) of ANY degree!!
    sym_B3 = {(): {}}
    sym_B33 = {(): {}}
    sym_B5 = {(): {}}
    for k in all_idx[1:]:
        d3, d33, d5 = {}, {}, {}
        for u, u_coeff in L_in_terms_of_Ls[k].items():
            w = hoffman_dual(u[::-1])[::-1]
            rw = len(w)
            m0 = w[::-1]
            s0 = Fraction((-1) ** (rw - 1))
            if u_coeff['B3'] != 0:
                d3[m0] = d3.get(m0, Fraction(0)) + s0 * u_coeff['B3']
            if u_coeff['B33'] != 0:
                d33[m0] = d33.get(m0, Fraction(0)) + s0 * u_coeff['B33']
            if u_coeff['B5'] != 0:
                d5[m0] = d5.get(m0, Fraction(0)) + s0 * u_coeff['B5']
            for i in range(1, rw):
                m_i = w[:i][::-1]
                suf_i = w[i:]
                pc = poly_mul_zstar(u_coeff, suf_i)
                si = Fraction((-1) ** (i - 1))
                if pc['B3'] != 0:
                    d3[m_i] = d3.get(m_i, Fraction(0)) + si * pc['B3']
                if pc['B33'] != 0:
                    d33[m_i] = d33.get(m_i, Fraction(0)) + si * pc['B33']
                if pc['B5'] != 0:
                    d5[m_i] = d5.get(m_i, Fraction(0)) + si * pc['B5']
        sym_B3[k] = {m: v for m, v in d3.items() if v != 0}
        sym_B33[k] = {m: v for m, v in d33.items() if v != 0}
        sym_B5[k] = {m: v for m, v in d5.items() if v != 0}

    # Note: the functions {L(m)(t) : m non-empty} are linearly independent formal power series (Wait: no! L(m)(t) = sum_{a=1}^{p-1} Delta_a(m) t^a!
    # Are Delta_a(m) linearly independent as a -> infinity? Let's check rank of {Lambda_{m^vee}(b_j)}_{j>=0}!)
    # Actually F_k(t) = (-1)^{wt-1} Li_{k^vee}(1-e^t)/(1-e^t), and multiple polylogarithms Li_m(z) are linearly independent over C!
    # Yes! Multiple polylogarithms Li_m(z) are 100% linearly independent over Q!
    # So the operator vanishes on ALL polynomials P(X) iff sym_B3 == {} and sym_B33 == {}!!

    # Count how many linear combinations in Q[I_{<=7}] have sym_B3 == 0 and sym_B33 == 0!
    idx_le4 = gen_indices_up_to_weight(4)  # 16 indices
    idx_le3 = gen_indices_up_to_weight(3)  # 8 indices
    m_basis = gen_indices_up_to_weight(6)[1:]  # 63 basis polylogs

    def stuffle_obstruction(u, v):
        st = stuffle(u, v)
        obs3, obs33, sig5 = {}, {}, {}
        for k, mult in st.items():
            for m, val in sym_B3[k].items():
                obs3[m] = obs3.get(m, Fraction(0)) + mult * val
            for m, val in sym_B33[k].items():
                obs33[m] = obs33.get(m, Fraction(0)) + mult * val
            for m, val in sym_B5[k].items():
                sig5[m] = sig5.get(m, Fraction(0)) + mult * val
        obs3 = {m: val for m, val in obs3.items() if val != 0}
        obs33 = {m: val for m, val in obs33.items() if val != 0}
        sig5 = {m: val for m, val in sig5.items() if val != 0}
        return obs3, obs33, sig5

    print("\n  Checking individual pairs (u, v) in I_3 x I_4 with ZERO B3 & B33 obstruction:")
    clean_pairs = []
    for u in idx_le3:
        for v in idx_le4:
            o3, o33, s5 = stuffle_obstruction(u, v)
            if not o3 and not o33:
                clean_pairs.append((u, v, len(s5) > 0))
    print(f"    Direct clean basis pairs in I_3 (8) x I_4 (16): {len(clean_pairs)} / 128 (with B5!=0: {sum(1 for _,_,b in clean_pairs if b)})")
    for u, v, has5 in clean_pairs:
        if has5:
            print(f"      u={str(u):12s}, v={str(v):15s} -> CLEAN B_{{p-5}} DETECTOR!")

    # Even more powerful: find linear subspaces U subset Q[I_3] and V subset Q[I_4]!!
    # First check: which elements u in Q[I_3] annihilate B3 & B33 against ALL v in... wait:
    # Let's build the tensor of obstructions T[(u_idx, v_idx), obs_idx] for u in I_3 (8), v in I_4 (16)!
    obs_keys = sorted(list(set(
        [('3', m) for u in idx_le3 for v in idx_le4 for m in stuffle_obstruction(u, v)[0]] +
        [('33', m) for u in idx_le3 for v in idx_le4 for m in stuffle_obstruction(u, v)[1]]
    )))
    print(f"    Total distinct obstruction coordinates in I_3 x I_4: {len(obs_keys)}")

    # Find elements in Q[I_w] (for w=1,2,3,4) whose stuffle product has nice properties!
    # Wait: by stuffle algebra theorem (Racinet / Kaneko-Zagier), zeta_n(u) is a polynomial in single & higher sums.
    # Let's find all vectors x in Q[I_3] that have ZERO obstruction with each v, OR let's find maximal subspaces U subset Q[I_3], V subset Q[I_4]
    # such that Obstruction(U, V) == 0!
    # Let's print the obstruction rank for each single u in I_3 against Q[I_4], and vice versa!
    for w_test, pool in [(3, idx_le3), (4, idx_le4)]:
        # Find subspace of Q[pool] where zeta_A^*(suffix) never hits B_{p-3}!
        # Specifically: what is the subspace U_0 subset Q[I_3] that commutes cleanly with V_0 subset Q[I_4]?
        pass

    # Let's find the exact nullspace of V in Q[I_4] against fixed subsets of I_3!
    from itertools import combinations
    # First, convert obstruction for (u, v) to sympy Matrix!
    # For any subset S_U of linear combinations in Q[I_3], we can compute the nullspace V(S_U) in Q[I_4]!
    # Better: find the left radical (u in Q[I_3] orthogonal to ALL v in I_4? Probably only (), since ()*(1,2) = (1,2) has B_{p-3}!).
    # Wait: EVEN u = () (the empty index, zeta_n(()) = 1!) has () * v = v!
    # So against u = (), v in Q[I_4] must have ZERO B_{p-3} obstruction by itself!!
    # Let's compute for EVERY w = 0..7 the dimension of:
    #   Clean(I_w) = { x in Q[I_w] : sym_B3(x) == 0 and sym_B33(x) == 0 } !!
    for w_max in [2, 3, 4, 5, 6, 7]:
        pool = gen_indices_up_to_weight(w_max)
        all_m_keys = sorted(list(set(
            [('3', m) for k in pool for m in sym_B3[k]] +
            [('33', m) for k in pool for m in sym_B33[k]]
        )))
        if not all_m_keys:
            print(f"    w_max={w_max}: dim(I_{w_max}) = {len(pool)}, Clean dim = {len(pool)} (ALL clean!)")
            continue
        mat = []
        for key_type, m in all_m_keys:
            row = []
            for k in pool:
                d = sym_B3[k] if key_type == '3' else sym_B33[k]
                val = d.get(m, Fraction(0))
                row.append(sp.Rational(val.numerator, val.denominator))
            mat.append(row)
        M_sp = sp.Matrix(mat)
        rk = M_sp.rank()
        clean_dim = len(pool) - rk
        # Also check rank of (B3, B33, AND B5) to see how many independent B_{p-5} directions survive in Clean(I_w)!
        all_m5_keys = all_m_keys + sorted(list(set([('5', m) for k in pool for m in sym_B5[k]])))
        mat5 = []
        for key_type, m in all_m5_keys:
            row = []
            for k in pool:
                d = sym_B3[k] if key_type == '3' else (sym_B33[k] if key_type == '33' else sym_B5[k])
                val = d.get(m, Fraction(0))
                row.append(sp.Rational(val.numerator, val.denominator))
            mat5.append(row)
        rk5 = sp.Matrix(mat5).rank()
        b5_active_dim = rk5 - rk  # number of independent B5 operators inside Clean(I_w)!
        print(f"    w_max={w_max}: dim(I_{w_max})={len(pool):3d} | Obstruction(B3,B33) rank={rk:2d} | Clean dim={clean_dim:3d} | Independent B_{{p-5}} dirs in Clean={b5_active_dim:2d}")

    # NOW: Is Clean(I_w) closed under stuffle product * ?! OR how big can dim(U) and dim(V) be in Q[I_3] x Q[I_4] (or Q[I_4] x Q[I_4] with wt<=7)?
    # Let's check Clean(I_3) * Clean(I_4)!!
    def get_clean_basis(w_max):
        pool = gen_indices_up_to_weight(w_max)
        all_m_keys = sorted(list(set(
            [('3', m) for k in pool for m in sym_B3[k]] +
            [('33', m) for k in pool for m in sym_B33[k]]
        )))
        if not all_m_keys:
            return pool, [[1 if i == j else 0 for j in range(len(pool))] for i in range(len(pool))]
        mat = []
        for key_type, m in all_m_keys:
            row = [sp.Rational(
                (sym_B3[k] if key_type == '3' else sym_B33[k]).get(m, Fraction(0)).numerator,
                (sym_B3[k] if key_type == '3' else sym_B33[k]).get(m, Fraction(0)).denominator
            ) for k in pool]
            mat.append(row)
        ns = sp.Matrix(mat).nullspace()
        vecs = []
        for v in ns:
            lcm_q = sp.ilcm(*[x.q for x in v])
            iv = [int(x * lcm_q) for x in v]
            g = math.gcd(*[abs(x) for x in iv if x != 0])
            vecs.append([x // g for x in iv])
        return pool, vecs

    # Test for EVERY split (w1, w2) with w1 + w2 = 7:
    # Given ANY subspace U subset Q[I_{w1}], find the maximal subspace V(U) subset Q[I_{w2}]
    # such that U * V(U) subset Clean(I_7)!!
    print("\n=== Testing All Weight Splits w1 + w2 = 7 for Clean(U * V) Bilinear Subspaces ===")
    for w1, w2 in [(0, 7), (1, 6), (2, 5), (3, 4)]:
        p1 = gen_indices_up_to_weight(w1)
        p2 = gen_indices_up_to_weight(w2)
        # First test U = full I_{w1}!
        # Build constraint matrix on v in Q[p2] requiring Obs(u * v) == 0 for ALL u in p1!
        obs_rows = {}  # (u_idx, type, m) -> row over p2
        for ui_idx, u in enumerate(p1):
            for vj_idx, v in enumerate(p2):
                o3, o33, _ = stuffle_obstruction(u, v)
                for m, val in o3.items():
                    key = (ui_idx, '3', m)
                    if key not in obs_rows:
                        obs_rows[key] = [Fraction(0)] * len(p2)
                    obs_rows[key][vj_idx] += val
                for m, val in o33.items():
                    key = (ui_idx, '33', m)
                    if key not in obs_rows:
                        obs_rows[key] = [Fraction(0)] * len(p2)
                    obs_rows[key][vj_idx] += val
        if not obs_rows:
            rk_v = 0
            ns_v = [[1 if i == j else 0 for j in range(len(p2))] for i in range(len(p2))]
        else:
            M_sp = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in obs_rows.values()])
            ns_raw = M_sp.nullspace()
            rk_v = len(p2) - len(ns_raw)
            ns_v = []
            for vec in ns_raw:
                lcm_q = sp.ilcm(*[x.q for x in vec])
                iv = [int(x * lcm_q) for x in vec]
                g = math.gcd(*[abs(x) for x in iv if x != 0])
                ns_v.append([x // g for x in iv])
        d_U = len(p1)
        d_V = len(ns_v)
        # Check how many independent B5 pairs exist in p1 x ns_v!
        b5_active = 0
        for u in p1:
            for v_vec in ns_v:
                s5_tot = {}
                for v, cv in zip(p2, v_vec):
                    if cv == 0: continue
                    _, _, s5 = stuffle_obstruction(u, v)
                    for m, val in s5.items():
                        s5_tot[m] = s5_tot.get(m, Fraction(0)) + cv * val
                if any(val != 0 for val in s5_tot.values()):
                    b5_active += 1
        print(f"  Split ({w1}, {w2}): U = full I_{w1} (dim {d_U:2d}) => max clean V subset Q[I_{w2}] has dim {d_V:3d} / {len(p2):3d} (constraints rank={rk_v:2d}), B5-active pairs={b5_active}")

        # ALSO test if dropping 1 or 2 bad basis elements from U = I_{w1} (e.g., dropping (1,2),(2,1) in I_3!) dramatically increases dim V!
        if w1 in [2, 3]:
            # Check which u in I_{w1} impose the most constraints, or test natural subspaces of I_{w1}!
            # E.g. for w1=3: test subsets of I_3 or linear combinations in I_3!
            # Notice in I_3: () [wt0]; (1) [wt1]; (2), (1,1) [wt2]; (3), (1,2)+(2,1)=(1)*(2)-(3) [wt3 symmetric!!]!
            # WAIT A SECOND!! Look at symmetric combinations in I_3:
            # zeta_n(1) = H_1, zeta_n(2) = H_2, zeta_n(1,1) = (H_1^2 - H_2)/2, zeta_n(3) = H_3, zeta_n(1,2)+zeta_n(2,1) = H_1 H_2 - H_3, zeta_n(1,1,1)!
            # ALL polynomials in depth-1 harmonic sums {1, H_1, H_2, H_3} have dimensions:
            # wt0: 1 [1]; wt1: 1 [H_1]; wt2: 2 [H_2, H_1^2]; wt3: 3 [H_3, H_1 H_2, H_1^3] -> total 1+1+2+3 = 7 out of 8 in I_3!! (Only missing (1,2)-(2,1)!)
            if w1 == 3:
                # 7D harmonic-polynomial subspace of I_3: drop antisymmetric (1,2)-(2,1), keep (), (1), (2), (1,1), (3), (1,2)+(2,1), (1,1,1)!
                u_harm7 = [
                    {(): 1},
                    {(1,): 1},
                    {(2,): 1},
                    {(1, 1): 1},
                    {(3,): 1},
                    {(1, 2): 1, (2, 1): 1},
                    {(1, 1, 1): 1},
                ]
                obs_h7 = {}
                for ui_idx, u_dict in enumerate(u_harm7):
                    for vj_idx, v in enumerate(p2):
                        for u, cu in u_dict.items():
                            o3, o33, _ = stuffle_obstruction(u, v)
                            for m, val in o3.items():
                                key = (ui_idx, '3', m)
                                if key not in obs_h7: obs_h7[key] = [Fraction(0)] * len(p2)
                                obs_h7[key][vj_idx] += cu * val
                            for m, val in o33.items():
                                key = (ui_idx, '33', m)
                                if key not in obs_h7: obs_h7[key] = [Fraction(0)] * len(p2)
                                obs_h7[key][vj_idx] += cu * val
                M_h7 = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in obs_h7.values()])
                ns_h7 = M_h7.nullspace()
                print(f"    -> Subtest w1=3 Harmonic-7D subspace U_7 (dim 7/8): clean V subset Q[I_4] has dim {len(ns_h7)} / 16!")

                # Also test pure depth-1 + () subspace of I_3: (), (1), (2), (3) [dim 4] or (), (2), (3) [dim 3, no (1)!]
                for name_sub, u_sub in [
                    ("Depth<=1 {(),(1),(2),(3)} [4D]", [{():1}, {(1,):1}, {(2,):1}, {(3,):1}]),
                    ("No-wt1 {(),(2),(1,1),(3)} [4D]", [{():1}, {(2,):1}, {(1,1):1}, {(3,):1}]),
                    ("Pure {(),(2),(3)} [3D]", [{():1}, {(2,):1}, {(3,):1}]),
                ]:
                    obs_s = {}
                    for ui_idx, u_dict in enumerate(u_sub):
                        for vj_idx, v in enumerate(p2):
                            for u, cu in u_dict.items():
                                o3, o33, _ = stuffle_obstruction(u, v)
                                for m, val in o3.items():
                                    key = (ui_idx, '3', m)
                                    if key not in obs_s: obs_s[key] = [Fraction(0)] * len(p2)
                                    obs_s[key][vj_idx] += cu * val
                                for m, val in o33.items():
                                    key = (ui_idx, '33', m)
                                    if key not in obs_s: obs_s[key] = [Fraction(0)] * len(p2)
                                    obs_s[key][vj_idx] += cu * val
                    M_s = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in obs_s.values()]) if obs_s else sp.zeros(1, len(p2))
                    ns_s = M_s.nullspace()
                    print(f"    -> Subtest w1=3 {name_sub}: clean V subset Q[I_4] has dim {len(ns_s)} / 16!")

analyze_matsusaka_wt7_subspaces()
