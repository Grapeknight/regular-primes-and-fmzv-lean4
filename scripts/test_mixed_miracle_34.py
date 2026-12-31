"""
终极精确检验：
1. 推导并精确验证单通道 {3, 4} 左零空间核 K_m^new 在 m -> infinity 时的精确连续极限公式 (逐个 u = p/(2m) 核对 SNF 正负不变因子密度!):
   为什么在 m = 4..20 上 A_rk_SNF(all) 与 E_SNF 如此接近 (~4.82 vs ~4.83)?!
   让我们检查【平凡秩亏 / 乘积公式守恒】!!
   等一下!! 警钟长鸣:
   对于混合阶 K_{m1, m2}^mix (其中 rank(M_C5) = 2*m1 < n = m1 + m2)，甚至对于满阶 K_m^new (其中 rank(M_C5) = 2*m = n):
   在真实素数 p (即 B_{p-5} != 0 mod p 的一般素数!) 处，K_m^new 的 SNF 正不变因子 pos_real(p) 是多少?!
   在碰撞区 p <= 4m，真实 K_m^new 自己有没有 pos_real(p) > 0 (就像刚才 p=41 在 m=13..20 处有 pos41 = 3)?!
   更关键的是: 用 K_syn = K_new + 2 * H_5(p) * M_C5 测碰撞区 p <= 4m 时，当 b > p/4 (碰撞极点!) 时，
   真实的“假设 p | B_{p-5}”应该改变 K_new 的哪些元素?!
   —— 让我们用【完全不经过任何近似】的模 p^M 真实有理部分分式验证，并测试混合阶 K_{m1, m2}^mix 和 {3,4,5,6} 推广!!
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp
from probe_13_pade_and_pathC import pf_fast_clean as pf_fast, precompute_Fuk_clean as precompute_Fuk, padic_snf_fast

def c_k_total(a, r, b, s, k_target):
    pf = pf_fast(a, r, b, s)
    return sum((val for (u, k), val in pf.items() if k == k_target), Fraction(0))

def build_mixed_miracle_34(m1, m2):
    """
    核心极点 1..m1: 行 U_{a,r}^mix (r in {3,4}), 列 O_{b,s} (s in {1,2}) -> 2*m1 维
    外围极点 m1+1..m2: 行 E_{c,1}, 列 O_{c,1} -> (m2 - m1) 维
    总维数 n = m1 + m2, 单通道 kappa = 1, 严格 C_3 == 0, C_7 == 0, rank(M_C5) = 2*m1!
    """
    assert m2 >= m1 >= 1
    jumps = [(Fraction(1, 4), -1), (Fraction(1, 3), 1)]
    lam_uk = precompute_Fuk(m2, 6, jumps)

    def eval_EO(a, r, b, s):
        pf = pf_fast(a, r, b, s)
        return sum((val * lam_uk[uk] for uk, val in pf.items()), Fraction(0))

    cols = [(b, s) for b in range(1, m1 + 1) for s in (1, 2)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    n = len(cols)
    assert n == m1 + m2

    # Pool rows needed:
    # core high: (a, 3), (a, 4) for a=1..m1
    # core low:  (b, 1), (b, 2) for b=1..m1
    # outer aux: (c, 2) for c=m1+1..m2 (used by core rows to cancel C_3 against outer cols O_{c,1}!)
    # outer main:(c, 1) for c=m1+1..m2
    core_high = [(a, r) for a in range(1, m1 + 1) for r in (3, 4)]
    low_pool = [(b, r) for b in range(1, m1 + 1) for r in (1, 2)] + [(c, 2) for c in range(m1 + 1, m2 + 1)]
    outer_main = [(c, 1) for c in range(m1 + 1, m2 + 1)]

    K_low = [[eval_EO(a, r, b, s) for (b, s) in cols] for (a, r) in low_pool]
    K_high = [[eval_EO(a, r, b, s) for (b, s) in cols] for (a, r) in core_high]
    K_outer = [[eval_EO(c, 1, b, s) for (b, s) in cols] for (c, _) in outer_main]

    # Build Phi for core_high over low_pool:
    Phi = []
    for (a, r) in core_high:
        prow = []
        for b in range(1, m1 + 1):
            prow.extend([-c_k_total(a, r, b, 2, 3), -c_k_total(a, r, b, 1, 3)])
        for c in range(m1 + 1, m2 + 1):
            prow.append(-c_k_total(a, r, c, 1, 3))
        Phi.append(prow)

    # Assemble K_mix (n x n) and M_C5 (n x n)
    K_mix = []
    M_C5 = [[0] * n for _ in range(n)]
    for i in range(2 * m1):
        a_h, r_h = core_high[i]
        row = []
        for j in range(n):
            b_c, s_c = cols[j]
            if a_h == b_c and r_h + s_c == 5:
                M_C5[i][j] = 1
            acc = K_high[i][j]
            for l_idx, p_val in enumerate(Phi[i]):
                if p_val != 0:
                    acc += p_val * K_low[l_idx][j]
            row.append(acc)
        K_mix.append(row)
    for row_out in K_outer:
        K_mix.append(row_out)

    # Verify C_3 == 0 everywhere!
    for i, (a, r) in enumerate(core_high):
        for j, (bc, sc) in enumerate(cols):
            v3 = c_k_total(a, r, bc, sc, 3)
            for l_idx, (al, rl) in enumerate(low_pool):
                if Phi[i][l_idx] != 0:
                    v3 += Phi[i][l_idx] * c_k_total(al, rl, bc, sc, 3)
            assert v3 == 0, f"Non-zero C3 at core {i}, col {j}: {v3}"
    for (c, _) in outer_main:
        for (bc, sc) in cols:
            assert c_k_total(c, 1, bc, sc, 3) == 0

    return K_mix, M_C5

print("=== [1] CRITICAL RIGOR CHECK: True Subblock Rank-Drop vs Synthetic SNF in Collision Zone p <= 4*m2 ===")
# Let's check: why MUST any valid contradiction proof bound v_p(det K) RIGOROUSLY under the assumption p | B_{p-5}?
# Suppose p > 2*m2 (so NO cross-pole denominators a+b = p in Phi or K! Only endpoint denominators 4*b >= p or 3*b >= p!).
# Even simpler: at ANY prime p (even m2 < p <= 4*m2!), consider the clean submatrix of poles <= min(m2, (p-1)//4)??
# WAIT: in K_m^new, every core row U_{a,r}^new contains a sum over ALL b = 1..m1 of Phi_{(a,r),b} E_{b, 1..2}(t)!
# Look at what happens when 2*m1 < p <= 4*m1 (e.g. m=12, p=37, where 2m=24 < 37 < 48=4m!):
# In U_{a,r}^new(t), the terms with b in {10, 11, 12} (where 4*b > 37!) are PRESENT inside EVERY row U_{a,r}^new(t)!!
# WAIT A SECOND!! Why did K_12^new at REAL prime p = 37 (where we did ZERO artificial modification — K_12^new is the 100% REAL rational matrix!)
# STILL have alphas_37 = [-6, -6, -6, +1, +1, ..., +1] (TWENTY-ONE +1's!! pos = 21, neg = 18, v_37(det K_12^new) = +3 > 0!!) ?!
# THINK ABOUT THAT!! At m = 12, p = 37 IS A REAL PRIME IN NATURE with 37 | B_32 and 24 < 37 < 48!!
# Nobody touched K_12^new! Its TRUE rational determinant det(K_12^new) REALLY IS divisible by 37^3 (pos=21, neg=18)!!
# Why did all 21 positive invariant factors survive at p = 37 despite every row containing b = 10, 11, 12?!
# Because for each colliding pole b0 in {10, 11, 12}, the colliding part F_{b0, k}(1/4) ~ 37^{-k} ONLY depends on b0,
# and across all rows/columns it has LOW RANK (specifically rank 1 per colliding pole b0, absorbed by the 3 pivots of valuation -6!!),
# while on the remaining 21 dimensions the mod-37 reduction STILL collapses to sum_{t in S_37} U^new(t) V(t)^T of rank |S_37| = 3!!

# NOW let's check Mixed-Order K_{m1, m2}^mix across ratios m1 / m2 at total dimension n = 24 and n = 30!!
mp.mp.dps = 65
print(f"\n{'Config (m1, m2)':>22s} | {'n':>3s} | {'rC5':>3s} | {'A_gt4m2':>8s} | {'A_SNF_W5':>9s} | {'A_SNF_triv':>10s} | {'E_SNF':>8s} | {'C_inf':>8s} | {'Surp_W5':>9s}")
for m1, m2 in [(12, 12), (10, 14), (8, 16), (6, 18), (4, 20), (15, 15), (12, 18), (9, 21)]:
    n = m1 + m2
    K_mix, M_C5 = build_mixed_miracle_34(m1, m2)
    K_mp = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            f = K_mix[i][j]
            K_mp[i, j] = mp.mpf(f.numerator) / mp.mpf(f.denominator)
    det_val = mp.det(K_mp)
    if abs(det_val) == 0:
        print(f"({m1:2d}, {m2:2d}) SINGULAR!")
        continue
    c_inf = float(mp.log(abs(det_val))) / (n * n)

    e_snf_sum = 0.0
    a_w5_sum = 0.0
    a_triv_sum = 0.0

    # All primes up to 12*n + 5:
    for p in sp.primerange(2, 12 * n + 6):
        if p <= 4 * m2:
            als_real = padic_snf_fast(K_mix, p)
            neg_s = sum(-x for x in als_real if x is not None and x < 0)
            pos_real = sum(x for x in als_real if x is not None and x > 0)
            e_snf_sum += neg_s * math.log(p)
            if p != 37:
                a_triv_sum += pos_real * math.log(p)
            if p > 5:
                h5_p = sum(pow(t, -5, p) for t in range(1, p) if p / 4 < t < p / 3) % p
                K_syn = [[K_mix[i][j] + Fraction(2 * h5_p * M_C5[i][j], 1) for j in range(n)] for i in range(n)]
                als_syn = padic_snf_fast(K_syn, p)
                pos_w5 = sum(x for x in als_syn if x is not None and x > 0)
                a_w5_sum += pos_w5 * math.log(p)
                if p == 37:
                    # At p=37, h5_37 == 0 so K_syn == K_mix! What would trivial (non-W5) pos be at p=37? Inject fake h5=1!
                    K_fake_nonw5 = [[K_mix[i][j] + Fraction(2 * 1 * M_C5[i][j], 1) for j in range(n)] for i in range(n)]
                    als_fn = padic_snf_fast(K_fake_nonw5, 37)
                    a_triv_sum += sum(x for x in als_fn if x is not None and x > 0) * math.log(37)
        else:
            sp_len = len([t for t in range(1, p) if p / 4 < t < p / 3])
            gain_w5 = max(0, n - sp_len)
            gain_triv = max(0, n - (sp_len + 2 * m1))
            a_w5_sum += gain_w5 * math.log(p)
            a_triv_sum += gain_triv * math.log(p)

    a_gt4 = sum(max(0, n - len([t for t in range(1, p) if p / 4 < t < p / 3])) * math.log(p) for p in sp.primerange(4 * m2 + 1, 12 * n + 6)) / (n * n)
    e_snf = e_snf_sum / (n * n)
    a_w5 = a_w5_sum / (n * n)
    a_triv = a_triv_sum / (n * n)
    surp = a_w5 - e_snf - c_inf
    print(f"({m1:2d}, {m2:2d}) [X={m2/n:.2f}]    | {n:3d} | {2*m1:3d} | {a_gt4:8.4f} | {a_w5:9.4f} | {a_triv:10.4f} | {e_snf:8.4f} | {c_inf:+8.4f} | {surp:+9.4f}")
