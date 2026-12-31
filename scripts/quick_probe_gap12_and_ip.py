"""
极速先导探针 (10秒内完成):
1. [Gap 2 for B_{p-5}] 测试临界最高碰撞素数 p_* = 16*k - 1 (以及 p_* = 16*k - 3, 16*k - 5) 在 K_{3k, 4k}^mix 上的精确 p_*-进 SNF 不变因子与 v_{p_*}(det K)!
   一旦 v_{p_*}(det K) = pos - neg < 0 可由唯一碰撞极点 u = 4k 严格锁定, 则对一切使 16*k - 1 为素数的无穷多 k (由 Dirichlet/PNT 满足 k_{r+1}/k_r -> 1), det K_{3k, 4k}^mix != 0 自动 100% 无条件成立!!
2. [Gap 1 for B_{p-5}] 测试 2n x 2n 解耦分块矩阵 \hat{K} = [[-I_n, K_low], [\tilde{\Phi}, K_raw]] 的纯对角/初等分块整化显式上界 E_p^{explicit} 与显式秩亏下界 G_p^{explicit}，看纯手写初等不等式给出的渐近净盈余 c_0 是否已经严格 > 0!
3. [Multi-base Voronoï-Fourier Sparsity for i(p)] 对 p = 11..47 精确测试: 若要求向量 b in F_p^{m_p-1} 的多底数 (\ell = 2, 3, 5) Voronoï 变换满足 Fermat 商对数律 q_p(ab) = q_p(a) + q_p(b) (即完全线性约束!), 解空间维数是多少? 允许的最大零元个数 max |I_p| 是多少?!
"""
import math
import sympy as sp
import numpy as np
from check_small_u_limit_34 import build_and_snf_mod_pM

print("=== [Probe 1] Critical Prime p_* = 16*k - 1 Valuation of det(K_{3k, 4k}^mix) ===", flush=True)
for k in range(1, 22):
    p_star = 16 * k - 1
    if sp.isprime(p_star):
        pos, neg, alphas = build_and_snf_mod_pM(3 * k, 4 * k, p_star, inject_W5=False)
        nz_alphas = [a for a in alphas if a != 0]
        print(f"  k={k:2d} (m1={3*k:2d}, m2={4*k:2d}, n={7*k:3d}), p_*=16k-1={p_star:3d} (PRIME): pos={pos}, neg={neg}, v_p*(det)={pos - neg:+d}, non-zero SNF exponents={nz_alphas}", flush=True)

print("\n=== [Probe 1b] Also check p_* in (12*k, 16*k) with single pole collision 4*(4k) > p_* >= 4*(4k-1) (i.e. p_* in {16k-3, 16k-1}) ===", flush=True)
for k in range(1, 16):
    p_star = 16 * k - 3
    if sp.isprime(p_star) and p_star > 12 * k:
        pos, neg, alphas = build_and_snf_mod_pM(3 * k, 4 * k, p_star, inject_W5=False)
        nz_alphas = [a for a in alphas if a != 0]
        print(f"  k={k:2d} (n={7*k:3d}), p_*=16k-3={p_star:3d} (PRIME): pos={pos}, neg={neg}, v_p*(det)={pos - neg:+d}, non-zero SNF={nz_alphas}", flush=True)

print("\n=== [Probe 2] Explicit Hand-Producible Elementary Bounds on 2n x 2n Block Matrix \\hat{K} (at k = 20, m1=60, m2=80, n=140) ===", flush=True)
# Think! In \hat{K} = [[-I_n, K_low], [\tilde{\Phi}, K_raw]] (size 2n x 2n):
# Wait: what is the EXACT elementary p-adic denominator bound of \hat{K} by scaling ONLY colliding rows/cols?!
# Let's inspect the exact SNF invariants at representative primes in Zone II, Zone III, Zone IV for k = 10 (m1=30, m2=40, n=70)!
k = 10
m1, m2, n = 30, 40, 70
for p in [157, 139, 113, 89, 73, 53, 43, 37, 29, 19, 11]:
    pos_r, neg_r, als_r = build_and_snf_mod_pM(m1, m2, p, inject_W5=False)
    pos_w, neg_w, als_w = build_and_snf_mod_pM(m1, m2, p, inject_W5=(p > m2 and p != 37))
    if p == 37:
        pos_w, neg_w, als_w = pos_r, neg_r, als_r
    c4 = max(0, m2 - p // 4)
    c3 = max(0, m2 - p // 3)
    c4_core = max(0, m1 - p // 4)
    c3_core = max(0, m1 - p // 3)
    neg_als = sorted([a for a in als_r if a is not None and a < 0])
    print(f"  p={p:3d} (u={p/n:.3f}) | c4=({c4_core},{c4}), c3=({c3_core},{c3}) | neg_SNF={neg_r:3d}, pos_W5={pos_w:2d} (n-|Sp|={max(0, n - ((p-1)//3 - p//4)):2d}) | neg_exps={neg_als[:12]}{'...' if len(neg_als)>12 else ''}", flush=True)

print("\n=== [Probe 3] Linear Constraint System on b in F_p^{m_p-1}: Fourier Transform \\hat{b}(a) = q(a) + 1/(2a) + c_0 where q(ab) = q(a)+q(b) & q(p-a) = q(a)+1/a ===", flush=True)
# Wait! Look at ALL linear identities satisfied by (b_1, ..., b_{m_p-1}, w_p, q(1)..q(p-1)) over F_p:
# 1) q(a*b mod p) = q(a) + q(b)  (logarithmic law on {1..p-1}! Dimension of all group homomorphisms? Wait: {1..p-1} with WITHOUT mod-p wrap has q(a*b) = q(a)+q(b) ONLY when a*b < p, whereas when a*b = k*p + r, (k*p + r)^{p-1} = r^{p-1} - k*p*r^{p-2} => q(r) = q(a) + q(b) + k/r !!)
# HOLD ON!! READ THAT EQUATION AGAIN!!
# If q : {1..p-1} -> F_p satisfies:
#   For ALL a, b in {1..p-1} with a*b = k*p + r (1 <= r <= p-1):
#     q(r) - q(a) - q(b) = k * r^{-1}  (in F_p) !!
# WAIT A SECOND!! HOW MANY SOLUTIONS q : {1..p-1} -> F_p EXIST TO THAT LINEAR SYSTEM OVER F_p?!?!
for p in [7, 11, 13, 17, 19, 23, 29, 31, 37]:
    # Unknowns: q(1), ..., q(p-1) in F_p (p-1 unknowns)
    rows = []
    rhs = []
    for a in range(1, p):
        for b in range(a, p):
            ab = a * b
            k_quo, r_rem = divmod(ab, p)
            row = [0] * (p - 1)
            row[r_rem - 1] = (row[r_rem - 1] + 1) % p
            row[a - 1] = (row[a - 1] - 1) % p
            row[b - 1] = (row[b - 1] - 1) % p
            val = (k_quo * pow(r_rem, -1, p)) % p
            rows.append(row)
            rhs.append(val)
    M_mat = sp.Matrix(rows)
    # Compute rank over GF(p)!
    # Fast Gaussian elimination mod p
    A = [r[:] + [v] for r, v in zip(rows, rhs)]
    n_cols = p - 1
    piv_row = 0
    for col in range(n_cols):
        piv = -1
        for r_i in range(piv_row, len(A)):
            if A[r_i][col] % p != 0:
                piv = r_i; break
        if piv == -1:
            continue
        A[piv_row], A[piv] = A[piv], A[piv_row]
        inv_p = pow(A[piv_row][col], -1, p)
        A[piv_row] = [(x * inv_p) % p for x in A[piv_row]]
        for r_i in range(len(A)):
            if r_i != piv_row and A[r_i][col] != 0:
                f = A[r_i][col]
                A[r_i] = [(A[r_i][c] - f * A[piv_row][c]) % p for c in range(n_cols + 1)]
        piv_row += 1
    print(f"  p={p:2d} (p-1={p-1:2d}): rank of carry-logarithm system over F_p = {piv_row:2d} => solution space affine dimension = {(p - 1) - piv_row} !!", flush=True)
