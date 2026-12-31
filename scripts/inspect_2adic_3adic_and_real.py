"""
深度解剖 Gap 2 (det K_{3k, 4k}^mix != 0):
1. 打印 pf_fast_clean 与 build_mixed_miracle_34 的精确符号约定并核对;
2. 打印 k = 1, 2, 3 时 K_{3k, 4k}^mix 及 2n x 2n 矩阵 \hat{K} 在 p = 3 和 p = 2 下的估值结构、SNF 不变因子谱，
   以及按极点模 p^r 分桶 / 局部射流变换后的模 p 可逆机制!
3. 检查实数域 R 上 K_{3k, 4k}^mix = K^const + K^int 的对称/反对称部与块预条件化 (D_1 K D_2 或 B_diag^{-1} K) 的谱半径!
"""
import inspect
import math
from fractions import Fraction
import numpy as np
import probe_13_pade_and_pathC as p13
import rigorous_limit_mixed_34 as rlm
from check_small_u_limit_34 import build_and_snf_mod_pM, vp_int

print("=== [0] Exact Source Definitions of pf_fast_clean & build_mixed_miracle_34 ===")
print(inspect.getsource(p13.pf_fast_clean))
print(inspect.getsource(rlm.build_mixed_miracle_34))

def vp_frac(q: Fraction, p: int) -> int:
    if q == 0:
        return 99
    return vp_int(q.numerator, p) - vp_int(q.denominator, p)

for p0 in [3, 2]:
    print(f"\n================ [1] {p0}-adic Structure for k = 1, 2, 3, 4 ================")
    for k in [1, 2, 3, 4, 5, 6]:
        pos, neg, als = build_and_snf_mod_pM(3 * k, 4 * k, p0, inject_W5=False)
        als_sorted = sorted(als)
        print(f"  k={k} (m1={3*k}, m2={4*k}, n={7*k}): pos={pos}, neg={neg}, SNF={als_sorted}")

print("\n=== [2] Entrywise v_3(K) and v_2(K) at k = 1 (m1=3, m2=4, n=7) ===")
K1, _ = rlm.build_mixed_miracle_34(3, 4)
rows_k1 = [(a, r) for a in range(1, 4) for r in (3, 4)] + [(4, 1)]
cols_k1 = [(b, s) for b in range(1, 4) for s in (1, 2)] + [(4, 1)]
print("Rows:", rows_k1)
print("Cols:", cols_k1)
for p0 in [3, 2]:
    print(f"\nEntrywise v_{p0}(K_{{3,4}}^mix):")
    for i, r_lbl in enumerate(rows_k1):
        vals = [f"{vp_frac(K1[i][j], p0):3d}" for j in range(len(cols_k1))]
        print(f"  row {str(r_lbl):8s}: " + " ".join(vals))

print("\n=== [2b] Also check v_3(lam_uk[(u, k_w)]) and v_2(lam_uk[(u, k_w)]) for u = 1..12, k_w = 1..6 ===")
for p0 in [3, 2]:
    print(f"\nv_{p0}(Lambda_{{3,4}}(O_{{u, k_w}})):")
    for u in range(1, 13):
        vals = []
        for kw in range(1, 7):
            acc = Fraction(0)
            for d_end, sgn_end in [(4, -1), (3, +1)]:
                for i in range(-u - 1, u + 2):
                    num_d = abs(d_end * i - 1)
                    if 0 < num_d < d_end * u:
                        acc += Fraction(sgn_end * (d_end ** kw), num_d ** kw)
            vals.append(f"{vp_frac(acc, p0):3d}")
        print(f"  u={u:2d}: " + " ".join(vals))

print("\n=== [3] Real Block Preconditioning B_diag^{-1} K at k = 1..6 ===")
for k in [1, 2, 3, 4, 5, 6]:
    m1, m2 = 3 * k, 4 * k
    Km, _ = rlm.build_mixed_miracle_34(m1, m2)
    Kf = np.array([[float(x) for x in row] for row in Km])
    n = 7 * k
    # Block diagonal preconditioner: 2x2 blocks for a=1..m1, 1x1 blocks for c=m1+1..m2
    B_diag = np.zeros_like(Kf)
    for a_idx in range(m1):
        sl = slice(2 * a_idx, 2 * a_idx + 2)
        B_diag[sl, sl] = Kf[sl, sl]
    for c_idx in range(2 * m1, n):
        B_diag[c_idx, c_idx] = Kf[c_idx, c_idx]
    M_pre = np.linalg.solve(B_diag, Kf)
    E_off = M_pre - np.eye(n)
    spec_rad = max(abs(np.linalg.eigvals(E_off)))
    norm_inf = np.max(np.sum(np.abs(E_off), axis=1))
    norm_1 = np.max(np.sum(np.abs(E_off), axis=0))
    norm_2 = np.linalg.svd(E_off, compute_uv=False)[0]
    min_sv_pre = np.linalg.svd(M_pre, compute_uv=False)[-1]
    print(f"  k={k} (n={n:2d}): ||B^-1 K - I||_inf={norm_inf:.4f}, ||.||_1={norm_1:.4f}, ||.||_2={norm_2:.4f}, rho(B^-1 K - I)={spec_rad:.4f}, sigma_min(B^-1 K)={min_sv_pre:.4f}")
