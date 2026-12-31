"""
探针脚本 13-1:
1. 精确找出 p <= 2000 内所有满足 p | num(B_{p-5}) 的真实 W_5 素数 (以及满足 p | num(B_{p-3}) 的素数)。
2. 精确验证 Matsusaka (2611.36287) FMZV 框架中 wt(k) <= 6 的所有指标在【不假设 p | B_{p-3}】下的精确模 p 余项公式:
   sum_{n=1}^p b_j(n-1) zeta_n(k) - Lambda_k(b_j(X)) mod p = c_3(k, j) B_{p-3} + c_5(k, j) B_{p-5} + c_{3,3}(k, j) B_{p-3}^2 ?
   搜索 I_3 x I_3 (及 I_2 x I_4, I_1 x I_5, I_0 x I_6) 中完全消去 B_{p-3} 和 B_{p-3}^2、仅保留 B_{p-5} 的最大双线性子空间!
3. 检验路径 A 中的“空心重数 / 稀疏极点阶子集 (Lacunary Pole Multiplicity)”在连续泛函与真实有限维有理矩阵上的突破潜力!
"""
import math
from fractions import Fraction
import sympy as sp
import numpy as np

def find_real_W5_primes(limit=1000):
    primes = list(sp.primerange(7, limit + 1))
    # 用模 p 幂和快速筛选 p | B_{p-5} 与 p | B_{p-3}!
    # 注意: 对 p > 7, sum_{a=1}^{(p-1)/2} a^{p-5} mod p:
    # 由 Bernoulli 多项式: sum_{a=1}^{(p-1)/2} a^n = (B_{n+1}((p+1)/2) - B_{n+1}) / (n+1)
    # 对偶数 n = p - 5 (n+1 = p - 4 为奇数? 不! p 是奇素数, p - 5 是偶数! n = p - 5 是偶数?
    # 小心: sum_{a=1}^{N-1} a^{2k-1} 对应奇指数! B_{p-5} 的下标 2k = p - 5 是偶数, 所以指数 2k - 1 = p - 6 是奇数!
    # Voronoï 同余: (2^{2k} - 1) B_{2k} / (2k) == sum_{a=(p+1)/2}^{p-1} a^{2k-1} (mod p)
    # 对 2k = p - 5: 2^{p-5} - 1 == 2^{-4} - 1 = -15/16 != 0 (mod p) 对所有 p > 5 成立!
    # 对 2k = p - 3: 2^{p-3} - 1 == 2^{-2} - 1 = -3/4 != 0 (mod p) 对所有 p > 5 成立!
    w5 = []
    w3 = []
    for p in primes:
        # 2k = p - 5 => exp = p - 6 == -5 (mod p-1) => a^{-5} mod p!
        # 直接用单区间 S_p = (p/4, p/3): sum_{p/4 < t < p/3} t^{-3} == 5 B_{p-3} (mod p) (对 p > 5)
        # 对 B_{p-5}: J_tilde(5, 4) - J_tilde(5, 3) = 992 - 242 = 750 != 0 (750 = 2 * 3 * 5^3, 对 p > 5 恒非零!)
        s3 = 0
        s5 = 0
        for t in range(p // 4 + 1, (p - 1) // 3 + 1):
            inv_t = pow(t, -1, p)
            inv2 = (inv_t * inv_t) % p
            inv3 = (inv2 * inv_t) % p
            inv5 = (inv3 * inv2) % p
            s3 = (s3 + inv3) % p
            s5 = (s5 + inv5) % p
        if s3 == 0:
            w3.append(p)
        if s5 == 0:
            w5.append(p)
    # 用精确 sp.bernoulli 二次确认筛出的素数!
    w5_verified = []
    for p in w5:
        b = sp.bernoulli(p - 5)
        if int(b.p) % p == 0:
            w5_verified.append(p)
    return w5_verified, w3

print("=== [1] Scanning Real W_5 Primes (p | num(B_{p-5})) up to p <= 3000 ===")
w5_list, w3_list = find_real_W5_primes(3000)
print(f"  Real W_5 primes <= 3000: {w5_list}")
print(f"  Real W_3 (Wolstenholme) primes <= 3000: {w3_list}")

# === [2] Matsusaka FMZV exact mod p residual analysis without assuming B_{p-3} == 0 ===
def gen_indices_up_to_weight(max_w):
    res = [()]
    for w in range(1, max_w + 1):
        # compositions of w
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
    # write k_i as 1+1+...+1, swap '+' and ','
    # represent separators between total w ones: '+' vs ','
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
    """Return dict mapping index -> integer multiplicity in u * v."""
    if not u:
        return {v: 1}
    if not v:
        return {u: 1}
    res = {}
    # u[0] first
    for k, c in stuffle(u[1:], v).items():
        idx = (u[0],) + k
        res[idx] = res.get(idx, 0) + c
    # v[0] first
    for k, c in stuffle(u, v[1:]).items():
        idx = (v[0],) + k
        res[idx] = res.get(idx, 0) + c
    # merge u[0] + v[0]
    for k, c in stuffle(u[1:], v[1:]).items():
        idx = (u[0] + v[0],) + k
        res[idx] = res.get(idx, 0) + c
    return res

def zeta_N_exact(N, k):
    """Exact Fraction value of zeta_N(k) = sum_{0 < n_1 < ... < n_r < N} 1/(n_1^{k_1}...n_r^{k_r})."""
    if not k:
        return Fraction(1, 1)
    dp = [Fraction(1, 1)] * N  # dp[n] = 1
    # cumulative sum
    for idx_pos, pwr in enumerate(k):
        # new_dp[n2] = (sum_{1 <= n1 < n2} prev[n1]) / n2^pwr
        new_dp = [Fraction(0, 1)] * N
        running = Fraction(0, 1)
        for n in range(1, N):
            if idx_pos == 0:
                # first step: n1 = n
                new_dp[n] = Fraction(1, n ** pwr)
            else:
                new_dp[n] = running * Fraction(1, n ** pwr)
            running += dp[n]
        dp = new_dp
    return sum(dp[1:])

def Lambda_k_bj(k, j):
    """Exact Lambda_k(b_j(X)) from FMZV.tex eq (2.1)."""
    if not k:
        return Fraction(0, 1)
    kd = hoffman_dual(k)
    # zeta_{j+2}(kd) - zeta_{j+1}(kd) = sum_{0 < n_1 < ... < n_d = j+1} ...
    val = zeta_N_exact(j + 2, kd) - zeta_N_exact(j + 1, kd)
    sgn = -1 if (j + sum(k) - 1) % 2 == 1 else 1
    return sgn * val

def check_fmzv_residuals():
    print("\n=== [2] Testing Matsusaka FMZV Lemma 2.1 Residuals WITHOUT B_{p-3}=0 ===")
    test_primes = [13, 17, 19, 23, 29, 31, 37, 41]
    all_idx = gen_indices_up_to_weight(6)
    wt6_idx = [k for k in all_idx if sum(k) == 6]
    print(f"  Total indices of weight <= 6: {len(all_idx)} (weight 6 count: {len(wt6_idx)})")

    # Precompute zeta_n(k) mod p for each test prime p
    clean_Bp5_detectors = []
    for k in [idx for idx in all_idx if 1 <= sum(idx) <= 6]:
        # Test for j = 0, 1, 2, 3, 4
        lam_vals = [Lambda_k_bj(k, j) for j in range(6)]
        # Check mod p difference: D(p, j) = sum_{n=1}^p binom(n-1, j) zeta_n(k) - Lambda_k(b_j) mod p
        kills_Bp3_all_j = True
        nonzero_on_nonW5 = False
        zero_on_37 = True
        for p in test_primes:
            # compute zeta_n(k) mod p for n = 1..p
            dp = [0] * (p + 1)
            for idx_pos, pwr in enumerate(k):
                new_dp = [0] * (p + 1)
                running = 0
                for n in range(1, p):
                    inv_pw = pow(n, -pwr, p)
                    if idx_pos == 0:
                        new_dp[n] = inv_pw
                    else:
                        new_dp[n] = (running * inv_pw) % p
                    running = (running + dp[n]) % p
                dp = new_dp
            # zeta_n(k) = sum_{m=1}^{n-1} dp[m]
            zn = [0] * (p + 1)
            run_z = 0
            for n in range(1, p + 1):
                zn[n] = run_z
                if n < p:
                    run_z = (run_z + dp[n]) % p

            Bp3 = sp.bernoulli(p - 3)
            b3_p = (int(Bp3.p) * pow(int(Bp3.q), -1, p)) % p
            Bp5 = sp.bernoulli(p - 5)
            b5_p = (int(Bp5.p) * pow(int(Bp5.q), -1, p)) % p

            for j in range(6):
                lhs = 0
                for n in range(1, p + 1):
                    lhs = (lhs + math.comb(n - 1, j) * zn[n]) % p
                lv = lam_vals[j]
                rhs = (lv.numerator * pow(lv.denominator, -1, p)) % p
                diff = (lhs - rhs) % p
                if p == 37:
                    # Note: 37 in W_5 (b5_37 == 0), while b3_37 != 0!!
                    # So ANY index whose diff == 0 mod 37 for ALL j=0..5 has ZERO B_{p-3} and ZERO B_{p-3}^2 dependence!
                    if diff != 0:
                        kills_Bp3_all_j = False
                        zero_on_37 = False
                else:
                    if diff != 0:
                        nonzero_on_nonW5 = True
        if kills_Bp3_all_j and nonzero_on_nonW5:
            clean_Bp5_detectors.append(k)
    print(f"  Pure single-index B_{{p-5}} detectors (diff==0 mod 37 where B_{{32}}==0 & B_{{34}}!=0, but diff!=0 on non-W5 primes):")
    for k in clean_Bp5_detectors:
        print(f"    k = {k} (wt={sum(k)}, dual={hoffman_dual(k)})")

check_fmzv_residuals()
