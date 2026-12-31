"""
精准锁定 Gap 2 与 Gap 1 的最简 100% 手写封闭证明公式:
1. [Gap 2 诊断]:
   - 检查为什么 task-21 中 k=7, p0=19 或 k=6, p0=19 有某个桶 det=0, 找出桶 det != 0 mod p0 的精确充要条件!
   - 同时检查 p_* = 16k - 1 (或 Dirichlet 等差数列素数 / 任意素数 p_* in (12k, 16k)?) 不对, 检查:
     如果存在素数 p0 使得【所有桶都只有 <= 2 个极点且均满足 3u > p0 或 4u > p0】? 不, 直接打印桶行列式的符号公式!
2. [Gap 1 显式初等不等式积分与 k=2..12 全素数零违例审计]:
   测试两套 100% 手写初等可证的 (E_p^{explicit}, G_p^{explicit}):
   - 方案 Alpha (极简安全子矩阵法 + 秩一单点求值清分母):
     * Zone I (p > 4*m2): E_p = 0, G_p = (n - |S_p|)_+
     * Zone II (2*m2 < p <= 4*m2):
         E_p = 6*c4_core + 4*c3_core + 3*c4_out + 1*c3_out  (已由单点求值秩一消元严格证出!)
         G_p = ? 测试最容易手证的下界 (如 n - |S_p| - c_piv 或安全子块下界) vs 真实 pos_W5!
     * Zone III (m2 < p <= 2*m2) & Zone IV (p <= m2):
         我们已经有 10 行纯对角缩放定理: 对一切 p > sqrt(4*m2), E_p <= 10*m1 + 2*(m2 - m1) = 32*k!
         慢着!! 先算一笔惊天动地的账:
         如果在【整个 p <= 2*m2 (即 Zone III + Zone IV, u <= 8/7)】上直接用那个 10 行纯对角上界 E_p = 32*k (且完全放弃 Zone III 的 G_p, 令 G_p = 0 for p <= 2*m2!!), 总净盈余是多少?!?!
"""
import math
import numpy as np
import sympy as sp
from verify_bucket_nonsingularity_and_gap1 import build_M_2n_mod_p0
from check_small_u_limit_34 import build_and_snf_mod_pM

print("=== [1] Miracle Budget Check: What if we use 10-line Pure Diagonal Bound E_p = 10*m1 + 2*(m2-m1) on ALL p <= 2*m2?! ===")
for r_m1, r_m2 in [(3, 4), (2, 3), (4, 5), (5, 7), (7, 9), (5, 6), (1, 1)]:
    n_u = r_m1 + r_m2
    x1 = r_m1 / n_u
    x2 = r_m2 / n_u
    e_plat = (10 * r_m1 + 2 * (r_m2 - r_m1)) / n_u

    # Integrate on u in (0, 12]:
    # Zone I: u in (4*x2, 12]: E(u) = 0, G(u) = 1 - u/12
    A_Z1 = (12.0 - 4.0 * x2) ** 2 / 24.0

    # Zone II: u in (2*x2, 4*x2]:
    # c4_core(u) = max(0, x1 - u/4), c4_out(u) = max(0, x2 - max(x1, u/4))
    # c3_core(u) = max(0, x1 - u/3), c3_out(u) = max(0, x2 - max(x1, u/3))
    us = np.linspace(2.0 * x2, 4.0 * x2, 20001)
    c4_c = np.maximum(0.0, x1 - us / 4.0)
    c4_o = np.maximum(0.0, x2 - np.maximum(x1, us / 4.0))
    c3_c = np.maximum(0.0, x1 - us / 3.0)
    c3_o = np.maximum(0.0, x2 - np.maximum(x1, us / 3.0))
    E_Z2_curve = 6.0 * c4_c + 4.0 * c3_c + 3.0 * c4_o + 1.0 * c3_o
    E_Z2 = float(np.trapezoid(E_Z2_curve, us))

    # What is the EASIEST hand-provable G(u) on Zone II (u in (2*x2, 4*x2])?
    # Case G1 (Exact SNF / rank-1 surgical): G_exact(u) = 1 - u/12 - ? Let's check both:
    # Look! In Zone II, after clearing r_piv rows or c_piv cols:
    # Wait: if we simply delete the colliding columns/rows or bound rank(tilde{K} mod p):
    # Let's test 3 candidate G_Z2 formulas:
    #   (a) G_col_drop(u) = max(0, (1 - u/12) - (c4_c + c3_c + c4_o))  [dropping c_piv pivot cols!]
    #   (b) G_2c_drop(u)  = max(0, (1 - u/12) - (2*c4_c + c4_o))       [dropping ALL colliding V-cols!]
    #   (c) Also check Zone IIIa (u in (1, 2*x2]): in Zone IIIa (p > n = m1+m2), \tilde{\Phi} is STILL Z_{(p)}-integral!
    G_Z2_a = float(np.trapezoid(np.maximum(0.0, (1.0 - us / 12.0) - (c4_c + c3_c + c4_o)), us))
    G_Z2_b = float(np.trapezoid(np.maximum(0.0, (1.0 - us / 12.0) - (2.0 * c4_c + c4_o)), us))

    # If we use E(u) = e_plat on ALL u in (0, 2*x2]!
    E_Z34_naive = e_plat * (2.0 * x2)

    # What if on Zone III (u in (x2, 2*x2], i.e., m2 < p <= 2*m2) we ALSO use the rank-1/folded bucket E(u)?
    us3 = np.linspace(x2, 2.0 * x2, 20001)
    # Wait: what IS the exact elementary E_p on m2 < p <= 2*m2?! We will test below, first print naive E_Z34!
    surp_naive_a = (A_Z1 + G_Z2_a) - (E_Z2 + E_Z34_naive)
    print(f"  Ratio {r_m1}:{r_m2} (x2={x2:.3f}, e_plat={e_plat:.3f}) | A_Z1={A_Z1:.4f}, G_Z2(a)={G_Z2_a:.4f}, G_Z2(b)={G_Z2_b:.4f} | E_Z2={E_Z2:.4f}, E_Z34_plat(0..2x2)={E_Z34_naive:.4f} => Surp_naive={surp_naive_a:+.4f}")

print("\n=== [2] Check Exact E_p and pos_W5 on Zone II & Zone III (m2 < p <= 4*m2) at k = 10 (m1=30, m2=40, n=70) ===")
m1, m2, n = 30, 40, 70
for p in [p for p in range(41, 160) if sp.isprime(p)]:
    pos_r, neg_r, _ = build_and_snf_mod_pM(m1, m2, p, inject_W5=False)
    pos_w, neg_w, _ = build_and_snf_mod_pM(m1, m2, p, inject_W5=True)
    c4_c = max(0, m1 - p // 4)
    c4_o = max(0, m2 - max(m1, p // 4))
    c3_c = max(0, m1 - p // 3)
    c3_o = max(0, m2 - max(m1, p // 3))
    # Also check 2p/3 and 3p/4 thresholds for p < 1.5*m2!
    c3_2_c = max(0, m1 - (2 * p) // 3)
    c3_2_o = max(0, m2 - max(m1, (2 * p) // 3))
    c4_3_c = max(0, m1 - (3 * p) // 4)
    c4_3_o = max(0, m2 - max(m1, (3 * p) // 4))
    form_Z2 = 6 * c4_c + 4 * c3_c + 3 * c4_o + 1 * c3_o
    n_Sp = n - ((p - 1) // 3 - p // 4)
    G_cand_a = max(0, n_Sp - (c4_c + c3_c + c4_o))
    G_cand_b = max(0, n_Sp - (2 * c4_c + c4_o))
    if p in [157, 139, 127, 113, 103, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41]:
        print(f"  p={p:3d} (u={p/n:.3f}) | neg_SNF={neg_r:3d} vs form_Z2={form_Z2:3d} (diff={neg_r - form_Z2:+d}) | pos_W5={pos_w:2d} vs n-|Sp|={n_Sp:2d}, G_a={G_cand_a:2d}, G_b={G_cand_b:2d}")

print("\n=== [3] Diagnose Gap 2 Bucket Determinants at k=6,7,14 for p0 in (1.5k, 3k] ===")
for k, p0 in [(6, 19), (7, 19), (14, 19), (7, 17), (8, 23)]:
    m1, m2 = 3 * k, 4 * k
    ok, mvp, M_mod, a_rows, a_cols = build_M_2n_mod_p0(m1, m2, p0)
    zero_bs = []
    for alpha in range(0, p0 // 2 + 1):
        r_idx = [i for i, (u, _, _) in enumerate(a_rows) if min(u % p0, (-u) % p0) == alpha]
        c_idx = [j for j, (v, _, _) in enumerate(a_cols) if min(v % p0, (-v) % p0) == alpha]
        if not r_idx: continue
        blk = sp.Matrix(M_mod[np.ix_(r_idx, c_idx)].tolist())
        d = int(blk.det()) % p0
        if d == 0:
            poles = sorted(set(a_rows[i][0] for i in r_idx))
            zero_bs.append((alpha, [('C' if u <= m1 else 'O', u) for u in poles]))
    print(f"  k={k:2d} (m1={m1}, m2={m2}), p0={p0}: zero_buckets = {zero_bs}")
