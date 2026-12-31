"""
生死判决实验 (Decisive Audit):
1. 搜索 p <= 20000 内的所有真实 W_5 素数 (p | num(B_{p-5}))，用真实自然界素数做 100% 零人工干预检验!
2. 固定真实 W_5 素数 p = 37 (满足 37 | B_32, 37 !| B_34, |S_37| = 3):
   在【完全不修改半个矩阵元】的真实有理矩阵 K_{m1, m2}^mix (比例 m1 : m2 = 4 : 5 及 m1 = m2) 上，
   让 n 从 10 扫到 90 (使 u = 37 / n 密密麻麻穿过 Zone I, Zone II, Zone III, Zone IV!)，
   逐点打印真实 Q_37 Smith 标准型的 pos_37/n 与 neg_37/n，并与非 W_5 素数 p = 41 上合成公式 K_syn 的 pos_41_syn/n 对比!
   —— 检验 K_syn 在 Zone III (m2 < p <= 2*m2) 到底是 100% 精确，还是高估了!
3. 用真实 p = 37 测出的分段线性精确密度函数 g_pos(u) 和 e_neg(u) 计算连续极限黎曼积分 int_0^{12} (g_pos(u) - e_neg(u)) du!
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
from probe_13_pade_and_pathC import pf_fast_clean as pf_fast, precompute_Fuk_clean as precompute_Fuk, padic_snf_fast
from probe_hybrid_J2zero_nullC3 import build_hybrid_nullC3

def build_mixed_miracle_34(m1, m2):
    return build_hybrid_nullC3(m1, m2, [(Fraction(1, 4), -1), (Fraction(1, 3), 1)])

trapz_fn = getattr(np, 'trapezoid', getattr(np, 'trapz', None))

# 1. Fast scan for more real W_5 primes up to 15,000 using modular power sums on (p/4, p/3)!
print("=== [1] Fast Scan for Real W_5 Primes (p | B_{p-5}) up to p <= 15,000 ===")
real_w5 = []
for p in sp.primerange(7, 15000):
    # sum_{p/4 < t < p/3} t^{-5} mod p == 0 <=> p | B_{p-5} (for p > 5, since 750 = 2*3*5^3 != 0 mod p)
    s5 = 0
    t_start = p // 4 + 1
    t_end = (p - 1) // 3
    for t in range(t_start, t_end + 1):
        s5 = (s5 + pow(t, -5, p)) % p
    if s5 == 0:
        real_w5.append(p)
print(f"  Real W_5 primes <= 15,000: {real_w5}")

# 2. Sweep n across Zone I, II, III, IV at REAL prime p = 37 (ZERO synthetic modification!)
# AND compare with synthetic K_syn at p = 41 at matching u = p / n!
print("\n=== [2] 100% Natural (Unmodified) Q_37 SNF Profile vs Synthetic K_syn Profile (Ratio m1 = m2, i.e., K_m^new) ===")
print(f"{'m':>3s} | {'n':>3s} | {'u=37/n':>7s} | {'Zone':>7s} | {'pos37':>5s} | {'neg37':>5s} | {'pos37/n':>8s} | {'neg37/n':>8s} | {'(pos-neg)/n':>11s} | {'Syn41_pos/n (at u41)':>22s}")

u_pts = []
pos_ratios = []
neg_ratios = []

for m in [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 28, 30, 33, 36, 40]:
    n = 2 * m
    K_m, M_C5 = build_mixed_miracle_34(m, m)
    a37 = padic_snf_fast(K_m, 37)
    pos37 = sum(x for x in a37 if x is not None and x > 0)
    neg37 = sum(-x for x in a37 if x is not None and x < 0)
    u37 = 37.0 / n
    if 37 > 4 * m: z_str = "Z1(>4m)"
    elif 37 > 2 * m: z_str = "Z2(2..4)"
    elif 37 > m: z_str = "Z3(1..2)"
    else: z_str = "Z4(<=m)"

    # Compare with synthetic K_syn at p = 41:
    h5_41 = sum(pow(t, -5, 41) for t in range(1, 41) if 41 / 4 < t < 41 / 3) % 41
    K_syn41 = [[K_m[i][j] + Fraction(2 * h5_41 * M_C5[i][j], 1) for j in range(n)] for i in range(n)]
    a41 = padic_snf_fast(K_syn41, 41)
    pos41 = sum(x for x in a41 if x is not None and x > 0)
    u41 = 41.0 / n

    print(f"{m:3d} | {n:3d} | {u37:7.4f} | {z_str:>7s} | {pos37:5d} | {neg37:5d} | {pos37/n:8.4f} | {neg37/n:8.4f} | {(pos37-neg37)/n:+11.4f} | {pos41/n:8.4f} (u41={u41:.3f})")

print("\n=== [3] Same Unmodified Q_37 Profile for Mixed Ratio m1 : m2 = 4 : 5 (m1=4k, m2=5k, n=9k) & 2 : 3 (m1=2k, m2=3k, n=5k) ===")
for k in range(1, 13):
    m1, m2 = 2 * k, 3 * k
    n = m1 + m2
    K_mix, M_C5 = build_mixed_miracle_34(m1, m2)
    a37 = padic_snf_fast(K_mix, 37)
    pos37 = sum(x for x in a37 if x is not None and x > 0)
    neg37 = sum(-x for x in a37 if x is not None and x < 0)
    u37 = 37.0 / n
    if 37 > 4 * m2: z_str = "Z1(>4m2)"
    elif 37 > 2 * m2: z_str = "Z2(2..4)"
    elif 37 > m2: z_str = "Z3(1..2)"
    else: z_str = "Z4(<=m2)"

    h5_41 = sum(pow(t, -5, 41) for t in range(1, 41) if 41 / 4 < t < 41 / 3) % 41
    K_syn41 = [[K_mix[i][j] + Fraction(2 * h5_41 * M_C5[i][j], 1) for j in range(n)] for i in range(n)]
    a41 = padic_snf_fast(K_syn41, 41)
    pos41 = sum(x for x in a41 if x is not None and x > 0)
    print(f"({m1:2d},{m2:2d}) n={n:2d} | u37={u37:6.3f} [{z_str:>8s}] | REAL_37: pos/n={pos37/n:.4f}, neg/n={neg37/n:.4f} | SYN_41(u={41/n:.3f}): pos/n={pos41/n:.4f}")
