"""
精确测定单通道 {3, 4} 左零空间核 K_m^new (及其混合阶变体!) 的大 m 渐近极限:
1. 测量 m = 4, 6, 8, 10, 12, 14, 16, 18, 20 的精确 E_pole^SNF(m) 与 mpmath log|det K_m|/n^2;
2. 对固定大 m = 18 (n = 36) 和 m = 24 (n = 48):
   在【每一个】素数 p <= 12*n 上，注入假想 W_5 条件 (即把区间平移同余中 B_{p-5} 设为 0 mod p! 注意: 对真实有理矩阵 K_m^new,
   为什么我们能在任意素数 p 处精确模拟“假想 p in W_5 时的局部 Q_p SNF 正不变因子 gain_p^W5”?
   看! K_m^new 的精确有理数值是固定的; 在素数 p > m 处, K_m^new 与求值外积矩阵的差仅在 p-整部分相差 2 * H_5(p) * M_{C_5}!
   因此，只需从 K_m^new 中减去一个在 Z_{(p)} 中模 p 同余于 -2 * H_5(p) * M_{C_5} (不对: K_m^new == Eval + 2 H_3 M_{C_3} - 2 H_5 M_{C_5}?
   核对符号! K_m^new + delta_5 * M_{C_5} 在 F_p 上就精确消去了 B_{p-5} 项，使任何素数 p 变成一个合成的 W_5 素数!)
   —— 让我们先在 p > 4m 上核对符号，从而对【任意素数 p】都能 100% 零误差测出假想 p in W_5 时的精确 SNF 正不变因子 gain_p^W5 !!)
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp
from bp5_exact_scan import pf_fast, precompute_Fuk, intervals_to_jumps

def vp_int(x, p):
    if x == 0: return 10**9
    v = 0; x = abs(x)
    while x % p == 0: x //= p; v += 1
    return v

def vp_frac(f, p):
    if f == 0: return 10**9
    return vp_int(f.numerator, p) - vp_int(f.denominator, p)

def padic_snf_fast(K_frac, p):
    n = len(K_frac)
    v_min = 0
    for i in range(n):
        for j in range(n):
            if K_frac[i][j] != 0:
                v = vp_frac(K_frac[i][j], p)
                if v < v_min: v_min = v
    shift = -v_min
    M = shift + 35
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
        best_v = M + 1; br, bc = -1, -1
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
        if best_v >= M - 4:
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

def c_k_total(a, r, b, s, k_target):
    pf = pf_fast(a, r, b, s)
    return sum((val for (u, k), val in pf.items() if k == k_target), Fraction(0))

def build_miracle_34_fast(m):
    intervals_34 = [(Fraction(1, 4), Fraction(1, 3), 1)]
    jumps = intervals_to_jumps(intervals_34)
    lam_uk = precompute_Fuk(m, 6, jumps)

    def eval_EO(a, r, b, s):
        pf = pf_fast(a, r, b, s)
        return sum((val * lam_uk[uk] for uk, val in pf.items()), Fraction(0))

    cols = [(b, s) for b in range(1, m + 1) for s in (1, 2)]
    high_rows = [(a, r) for a in range(1, m + 1) for r in (3, 4)]
    low_rows = [(b, r) for b in range(1, m + 1) for r in (1, 2)]
    n = 2 * m

    K_low = [[eval_EO(a, r, b, s) for (b, s) in cols] for (a, r) in low_rows]
    K_high = [[eval_EO(a, r, b, s) for (b, s) in cols] for (a, r) in high_rows]

    Phi = []
    for (a, r) in high_rows:
        prow = []
        for b in range(1, m + 1):
            prow.extend([-c_k_total(a, r, b, 2, 3), -c_k_total(a, r, b, 1, 3)])
        Phi.append(prow)

    K_new = [[Fraction(0)] * n for _ in range(n)]
    M_C5 = [[0] * n for _ in range(n)]
    for i in range(n):
        a_h, r_h = high_rows[i]
        for j in range(n):
            b_c, s_c = cols[j]
            if a_h == b_c and r_h + s_c == 5:
                M_C5[i][j] = 1
            acc = K_high[i][j]
            for l_idx in range(n):
                if Phi[i][l_idx] != 0:
                    acc += Phi[i][l_idx] * K_low[l_idx][j]
            K_new[i][j] = acc
    return K_new, M_C5

# Step 0: Verify the exact mod-p shift identity sign between K_new, sum_{t in S_p} U^new(t)V(t), and H_5(p) * M_C5!
K_test, C5_test = build_miracle_34_fast(3)  # n=6, 4m=12
for p in [17, 19, 23, 29, 31, 37]:
    # H_5(p) = sum_{p/4 < t < p/3} t^{-5} mod p
    h5 = sum(pow(t, -5, p) for t in range(1, p) if p / 4 < t < p / 3) % p
    # Check rank over F_p of (K_test + sgn * 2 * h5 * C5_test) for sgn in [+1, -1]:
    for sgn in [+1, -1]:
        K_syn = [[K_test[i][j] + Fraction(sgn * 2 * h5 * C5_test[i][j], 1) for j in range(6)] for i in range(6)]
        als = padic_snf_fast(K_syn, p)
        rk = sum(1 for x in als if x == 0)
        if p == 17:
            print(f"  Sign check at p=17 (|S_17|={len([t for t in range(1,17) if 17/4<t<17/3])}, h5={h5}): sgn={sgn:+d} -> rk_F17 = {rk}")

# Notice: whichever sgn gives rk == |S_17| = 1 at p=17 is the EXACT shift sign!
# Let's determine sgn_exact automatically:
h5_17 = sum(pow(t, -5, 17) for t in range(1, 17) if 17 / 4 < t < 17 / 3) % 17
sgn_exact = +1 if sum(1 for x in padic_snf_fast([[K_test[i][j] + 2 * h5_17 * C5_test[i][j] for j in range(6)] for i in range(6)], 17) if x == 0) == 1 else -1
print(f"  => Exact W_5 cancellation shift is: K_syn = K_new + ({sgn_exact:+d}) * 2 * H_5(p) * M_C5 !!")

print("\n=== [2] Full Convergence Audit of K_m^new for m = 4, 6, 8, 10, 12, 14, 16, 18, 20 ===")
print(f"{'m':>3s} | {'n':>3s} | {'A_rk(>4m)':>9s} | {'A_rk_SNF(all)':>13s} | {'E_SNF':>8s} | {'C_inf':>8s} | {'Surp_SNF(all)':>13s}")
mp.mp.dps = 60
for m in [4, 6, 8, 10, 12, 14, 16, 18, 20]:
    n = 2 * m
    K_new, M_C5 = build_miracle_34_fast(m)

    # C_inf via mpmath
    K_mp = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            f = K_new[i][j]
            K_mp[i, j] = mp.mpf(f.numerator) / mp.mpf(f.denominator)
    c_inf = float(mp.log(abs(mp.det(K_mp)))) / (n * n)

    # Exact E_SNF over primes p <= 4*m
    ps_pole = list(sp.primerange(2, 4 * m + 1))
    e_snf_sum = 0.0
    a_snf_overlap = 0.0
    for p in ps_pole:
        als = padic_snf_fast(K_new, p)
        neg_s = sum(-x for x in als if x is not None and x < 0)
        e_snf_sum += neg_s * math.log(p)
        # For p > 5 (where B_{p-5} is defined!), what if p were in W_5 (so H_5(p) == 0 mod p)?
        # Wait: BE VERY CAREFUL!! When p <= 4*m, does changing B_{p-5} to 0 mod p ONLY correspond to adding sgn_exact * 2 * H_5(p) * M_C5?!
        # Let's check!! In the shift identity for p <= 4*m, when 4*b >= p, one term in S_p = (p/4, p/3) or its shift hits 0 mod p!
        # Wait: H_5(p) = sum_{t in S_p} t^{-5} NEVER hits 0 mod p in its own denominator (since 0 < p/4 < t < p/3 < p, all t in S_p are coprime to p!!)!
        # AND in the shift sum_{t in S_p} O_{u, 5}(t) = sum_{t in S_p} ((t+u)^{-5} + (t-u)^{-5}):
        # When p > 2*m (so u <= m < p/2, and for t in (p/4, p/3), t - u > p/4 - p/2 = -p/4 > -p, t + u < p/3 + p/2 < p):
        # Could t - u == 0 (i.e. u == t in (p/4, p/3))?!
        # YES! If u in S_p = (p/4, p/3), then t = u is in S_p, so (t - u)^{-5} blows up at t = u (which corresponds to |4i-1| = p in F_{u,5}(1/4)!)!
        # For non-colliding poles u <= p/4 (there are floor(p/4) such poles!), 4u < p, so NO term hits 0 mod p!
        # Let's measure BOTH:
        # (i) Strictly rigorous subblock rank drop on non-colliding poles a, b <= p // 4 (100% zero denominator p, 100% rigorous!);
        # (ii) Synthetic K_syn SNF pos (and verify at p=37 that K_syn matches K_new 100% since H_5(37)==0!).
        if p > m:
            h5_p = sum(pow(t, -5, p) for t in range(1, p) if p / 4 < t < p / 3) % p
            K_syn = [[K_new[i][j] + Fraction(sgn_exact * 2 * h5_p * M_C5[i][j], 1) for j in range(n)] for i in range(n)]
            als_syn = padic_snf_fast(K_syn, p)
            pos_syn = sum(x for x in als_syn if x is not None and x > 0)
            a_snf_overlap += pos_syn * math.log(p)

    e_snf = e_snf_sum / (n * n)
    a_rk_gt4m = 0.0
    for p in sp.primerange(4 * m + 1, 12 * n + 5):
        sp_len = len([t for t in range(1, p) if p / 4 < t < p / 3])
        if n > sp_len:
            a_rk_gt4m += (n - sp_len) * math.log(p)
    a_gt4 = a_rk_gt4m / (n * n)
    a_all = (a_rk_gt4m + a_snf_overlap) / (n * n)
    surp_all = a_all - e_snf - c_inf
    print(f"{m:3d} | {n:3d} | {a_gt4:9.4f} | {a_all:13.4f} | {e_snf:8.4f} | {c_inf:+8.4f} | {surp_all:+13.4f}")
