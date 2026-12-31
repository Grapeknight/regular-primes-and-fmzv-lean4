"""
10秒锁定 Gap 2 (det K_{3k, 4k}^mix != 0 对无穷多 k 成立的 100% 纯解析证明机制):
测试四条无需任何 W_5 假设的纯代数/实分析非奇异通道:
  (A) 实矩阵结构剖析: K_{3k, 4k}^mix 在 R 上为什么有 log|det| ~ +4.90 * n?
      分解 K = K^const + K^imag_axis_integral! 检查 K^imag_axis 是否正定/反对称 + 正定, 或行/列缩放后严格对角占优!!
  (B) 2-进 / 3-进 / 5-进 SNF 不变因子剖析 (k = 1, 2, 3, 4, 6, 8, 9): 看 p_0 in {2, 3, 5} 是否有严格负赋值 v_{p_0}(det K) < 0 或自相似递推!
  (C) 最高 2-幂极点 / Bertrand 素数 p_* in (2*m2, 3*m2] 或 (3*m2, 4*m2]:
      注意!! 刚才 p_* = 16k - 1 时为什么担心 p_* in W_5?
      等等!! K_{3k, 4k}^mix 是一个【与 W_5 完全无关的确定性有理矩阵】!!
      慢着! 在不知道 p_* 是否属于 W_5 的情况下，能不能选一个【必定不属于 W_5】或者【连 C_5 都不触发 p_* 碰撞】的素数 p_*?!
      看!! 在 K_{3k, 4k}^mix 中:
      - 核心极点是 a <= 3k (只有 a <= 3k 才有 C_5 和 4阶极点!);
      - 外围极点是 3k < c <= 4k! 外围极点 c 只有:
          * 外围行 E_{c, 1}(t) (1阶!)
          * 外围列 O_{c, 1}(t) (1阶!)
          * 辅助池 E_{c, 2}(t) (2阶! 只与外围列 O_{c, 1}(t) 产生 k=3 的 lam_uk[(c, 3)]!!)
      等一下!! 仔细看 p_* = 16*k - 1 (此时 3*m2 = 12*k < p_* < 16*k = 4*m2, 且 4*m1 = 12*k < p_*)!!
      在 p_* = 16*k - 1 处:
      1) 所有核心极点 a <= 3k 满足 4*a <= 12*k < 16*k - 1 = p_* —— 核心极点【0 碰撞】!!
      2) 唯一碰撞的是最后一个外围极点 c_* = 4k (4*c_* = 16*k = p_* + 1)!!
      3) 最关键的一击: 在 p_*^3 * K_{3k, 4k}^mix (mod p_*) 中，【p_*^{-3} 极点主部】长什么样?!
         它只来自 lam_uk[(4k, 3)] = - (4 / (16k - 1))^3 + ... = - 64 / p_*^3 + O(1)!!
         它【完全不含 H_5(p_*)】(因为 H_5(p_*) 在 p_*^0 阶，而极点主部在 p_*^{-3} 阶)!!
      慢着!! 如果 p_*^{-3} 只是秩 1 极点 (只在第 n 列出现!), 它的系数乘的是【删去第 n 列和某行后的余子式】(里面还是 p_*^0 阶，可能含 H_5(p_*))!
      那如果选 p_0 = 2 或 p_0 = 3 或实正定核呢?! 马上全部打印出来看一眼!!
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
from check_small_u_limit_34 import build_and_snf_mod_pM
from rigorous_limit_mixed_34 import build_mixed_miracle_34

print("=== [Test A] Real Matrix Structure of K_{3, 4}^mix (k=1, n=7) & K_{6, 8}^mix (k=2, n=14) ===", flush=True)
K1, M5_1 = build_mixed_miracle_34(3, 4)
K1_fl = np.array([[float(x) for x in row] for row in K1])
np.set_printoptions(precision=2, suppress=True, linewidth=140)
print("K_{3,4}^mix (float):\n", K1_fl)
eigs = np.linalg.eigvals(K1_fl)
print("Eigenvalues of K_{3,4}^mix:", np.round(eigs, 3))
# Check symmetric part (K + K^T)/2 or sign-flipped J * K!
for k in [1, 2, 3, 4]:
    Km, _ = build_mixed_miracle_34(3 * k, 4 * k)
    Kf = np.array([[float(x) for x in row] for row in Km])
    # Check diagonal dominance after column/row scaling or sign pattern!
    svals = np.linalg.svd(Kf, compute_uv=False)
    print(f"  k={k} (n={7*k:2d}): min_singular_val = {svals[-1]:.6e}, max_singular_val = {svals[0]:.6e}, det = {np.linalg.det(Kf):.6e}")

print("\n=== [Test B] Exact 2-adic, 3-adic, 5-adic Valuations of det(K_{3k, 4k}^mix) for k = 1..12 ===", flush=True)
for k in range(1, 13):
    out = []
    for p0 in [2, 3, 5]:
        pos, neg, als = build_and_snf_mod_pM(3 * k, 4 * k, p0, inject_W5=False)
        has_none = any(a is None for a in als)
        out.append(f"p={p0}: ({'+'+str(pos)}, {-neg}, v={pos-neg:+d}, full={not has_none})")
    print(f"  k={k:2d} (n={7*k:2d}) | " + " | ".join(out), flush=True)
