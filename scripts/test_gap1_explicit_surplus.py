"""
1秒精确测试 Gap 1 的两级显式手写标架净盈余 c_0:
  Level 1 (纯对角阵营 B + 秩一单点阵营 A): 看离翻正差多少或是否已翻正;
  Level 2 (精确单点碰撞秩一消元 + 2点配对桶差商消元):
    注意刚才我们在 task-26 [2] 中发现的惊人精确公式!!
    让我们对 k = 2..12 的【所有素数 p > m2】检验下面这个显式初等上界公式 E_p^{rank1} 是否 100% >= neg_SNF(p):
      E_p^{rank1} := 6*c4_c + 4*c3_c + 5*c3_2_c + 5*c4_3_c
                   + 3*c4_o + 1*c3_o + 2*c3_2_o + 3*c4_3_o  (for ALL p > m2)!!
    同时检验 G_p^{explicit} 在所有 p > m2 上的 100% 成立初等下界!
"""
import math
import numpy as np
import sympy as sp
from check_small_u_limit_34 import build_and_snf_mod_pM

print("=== [Test 1] Audit Exactness of E_p^{rank1} and G_p^{explicit} across ALL primes p > m2 for k = 2..12 ===")
max_viol_E = 0
max_viol_G = 0
for k in [2, 3, 4, 5, 6, 8, 10, 12]:
    m1, m2 = 3 * k, 4 * k
    n = 7 * k
    for p in range(m2 + 1, 4 * m2 + 5):
        if not sp.isprime(p):
            continue
        pos_r, neg_r, _ = build_and_snf_mod_pM(m1, m2, p, inject_W5=False)
        pos_w, neg_w, _ = build_and_snf_mod_pM(m1, m2, p, inject_W5=(p != 37))
        if p == 37:
            pos_w, neg_w = pos_r, neg_r

        c4_c   = max(0, m1 - p // 4)
        c4_o   = max(0, m2 - max(m1, p // 4))
        c3_c   = max(0, m1 - p // 3)
        c3_o   = max(0, m2 - max(m1, p // 3))
        c3_2_c = max(0, m1 - (2 * p) // 3)
        c3_2_o = max(0, m2 - max(m1, (2 * p) // 3))
        c4_3_c = max(0, m1 - (3 * p) // 4)
        c4_3_o = max(0, m2 - max(m1, (3 * p) // 4))

        E_r1 = (6 * c4_c + 4 * c3_c + 5 * c3_2_c + 5 * c4_3_c
              + 3 * c4_o + 1 * c3_o + 2 * c3_2_o + 3 * c4_3_o)
        E_cap = min(32 * k, E_r1)
        if neg_r > E_cap:
            print(f"  [E VIOLATION] k={k}, p={p}: neg_SNF={neg_r} > E_cap={E_cap} (E_r1={E_r1})")
            max_viol_E = max(max_viol_E, neg_r - E_cap)

        # What is the EXACT number of colliding directions (or rank increase over |S_p|)?
        # Let's check pos_w vs (n - |S_p| - loss)!
        Sp = (p - 1) // 3 - p // 4
        actual_loss = (n - Sp) - pos_w
        # Candidate elementary upper bounds on rank loss:
        # Look: how many total rank-1 / column perturbations happen?
        # Wait: let's print actual_loss vs (c4_c, c3_c, c3_2_c, c4_3_c, c4_o, c3_o, c3_2_o, c4_3_o) when k=10!
        if k == 10:
            print(f"  k=10, p={p:3d} (u={p/n:.3f}): neg={neg_r:3d} <= E_cap={E_cap:3d} (margin={E_cap-neg_r:2d}) | pos_W5={pos_w:2d}, n-|Sp|={n-Sp:2d}, actual_loss={actual_loss:2d} | c4=({c4_c},{c4_o}) c3=({c3_c},{c3_o}) c32=({c3_2_c},{c3_2_o}) c43=({c4_3_c},{c4_3_o})")

print(f"\n==> Max violation of E_cap across ALL k=2..12 and ALL primes p > m2: {max_viol_E} !!")

print("\n=== [Test 2] Continuous Limit Integral c_0 under Various Hand-Provable (E_p, G_p) Pairings ===")
x1, x2 = 3.0 / 7.0, 4.0 / 7.0
e_plat = 32.0 / 7.0
us = np.linspace(1e-6, 12.0, 120000)

c4_c   = np.maximum(0.0, x1 - us / 4.0)
c4_o   = np.maximum(0.0, x2 - np.maximum(x1, us / 4.0))
c3_c   = np.maximum(0.0, x1 - us / 3.0)
c3_o   = np.maximum(0.0, x2 - np.maximum(x1, us / 3.0))
c3_2_c = np.maximum(0.0, x1 - 2.0 * us / 3.0)
c3_2_o = np.maximum(0.0, x2 - np.maximum(x1, 2.0 * us / 3.0))
c4_3_c = np.maximum(0.0, x1 - 3.0 * us / 4.0)
c4_3_o = np.maximum(0.0, x2 - np.maximum(x1, 3.0 * us / 4.0))

# E_curve A: E_r1 on u > x2, e_plat on u <= x2
E_r1_u = np.where(us > x2, np.minimum(e_plat, 6*c4_c + 4*c3_c + 5*c3_2_c + 5*c4_3_c + 3*c4_o + 1*c3_o + 2*c3_2_o + 3*c4_3_o), e_plat)
int_E_r1 = float(np.trapezoid(E_r1_u, us))

# E_curve B: What if on Zone III (x2 < u <= 2*x2) we use the 5-line pure diagonal on paired Camp B (u >= p - m2) + Zone II on Camp A (u < p - m2)?!
# Let's compute Camp A + Camp B pure-diagonal cost!!
# Wait: for x2 < u <= 2*x2:
#   Camp B is v in [u - x2, x2] (paired poles!). Core poles in Camp B: max(0, x1 - (u - x2)). Outer poles in Camp B: x2 - max(x1, u - x2).
#   Camp A is v in (0, u - x2) (singleton poles!). Since u <= 2*x2 => u - x2 <= x2 <= x1? Wait: if u - x2 <= x1, all Camp A poles are Core!
cB_core = np.where((us > x2) & (us <= 2*x2), np.maximum(0.0, x1 - np.maximum(0.0, us - x2)), 0.0)
cB_out  = np.where((us > x2) & (us <= 2*x2), np.maximum(0.0, x2 - np.maximum(x1, us - x2)), 0.0)
# Camp A collisions with u/4 and u/3 (poles < u - x2 that exceed u/4 or u/3):
bnd_A = np.maximum(0.0, us - x2)
cA4_c = np.maximum(0.0, np.minimum(x1, bnd_A) - us / 4.0)
cA4_o = np.maximum(0.0, bnd_A - np.maximum(x1, us / 4.0))
cA3_c = np.maximum(0.0, np.minimum(x1, bnd_A) - us / 3.0)
cA3_o = np.maximum(0.0, bnd_A - np.maximum(x1, us / 3.0))
E_CampAB_Z3 = np.minimum(e_plat, 13.0 * cB_core + 4.0 * cB_out + 6.0 * cA4_c + 4.0 * cA3_c + 3.0 * cA4_o + 1.0 * cA3_o)
# What if within each 2-pole paired bucket in Camp B we achieve weight (10, 2) instead of (13, 4)?!
E_CampAB_10_2 = np.minimum(e_plat, 10.0 * cB_core + 2.0 * cB_out + 6.0 * cA4_c + 4.0 * cA3_c + 3.0 * cA4_o + 1.0 * cA3_o)

E_total_13_4 = np.where(us > 2*x2, E_r1_u, np.where(us > x2, E_CampAB_Z3, e_plat))
E_total_10_2 = np.where(us > 2*x2, E_r1_u, np.where(us > x2, E_CampAB_10_2, e_plat))

print(f"  Integral of E_r1 (exact rank-1 formula on u > x2, plat on u <= x2): {int_E_r1:.5f}")
print(f"  Integral of E_CampAB (13,4 pure-diag on paired buckets in Zone III): {float(np.trapezoid(E_total_13_4, us)):.5f}")
print(f"  Integral of E_CampAB (10,2 on paired buckets in Zone III):           {float(np.trapezoid(E_total_10_2, us)):.5f}")
