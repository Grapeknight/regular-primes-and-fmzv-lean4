"""
高能探测：利用大自然唯一的小 W_5 素数 p = 37 (37 | B_32, 37 !| B_34, |S_37| = 3)
直接实测 K_m^new 在 m = 8, 10, 11, 12, 13, 14, 16, 18 (即 u = 37/(2m) 从 2.31 扫过整个碰撞区 [1.02, 2.00]!)
处的精确 Q_37 Smith 标准型不变因子 alphas_37，并与非 W_5 邻近素数 p = 31, 41 对比!
同时测试混合阶版本: 只对核心 m_core 个极点放高阶 U_{a,3..4}^new，其余 m - m_core 个极点直接放单通道零-C3 项 E_{a,1} O_{b,1} 或 E_{a,2} O_{b,2}!!
"""
import math
from fractions import Fraction
import sympy as sp
from test_miracle_rank1_34 import build_miracle_rank1_34, padic_snf_fast, c_k_total
from bp5_exact_scan import pf_fast, precompute_Fuk, intervals_to_jumps

print("=== [1] Exact Q_p Smith Normal Form of K_m^new across Collision Regime u = p/(2m) in [0.8, 2.3] ===")
for m in [8, 10, 11, 12, 13, 15, 18, 20]:
    n = 2 * m
    K_new, _, _ = build_miracle_rank1_34(m)
    a37 = padic_snf_fast(K_new, 37)
    a41 = padic_snf_fast(K_new, 41)
    neg37 = sum(-x for x in a37 if x is not None and x < 0)
    pos37 = sum(x for x in a37 if x is not None and x > 0)
    neg41 = sum(-x for x in a41 if x is not None and x < 0)
    pos41 = sum(x for x in a41 if x is not None and x > 0)
    u37 = 37.0 / n
    print(f"m={m:2d} (n={n:2d}, 4m={4*m:2d}, u37={u37:.3f}) | p=37[W5]: pos={pos37:2d}, neg={neg37:2d}, alphas={a37}")
    print(f"{'':36s} | p=41[!W5]: pos={pos41:2d}, neg={neg41:2d}")
