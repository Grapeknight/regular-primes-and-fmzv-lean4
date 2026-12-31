"""
精确计算有限维有理矩阵 K_n 在每个素数 p 处的真实 Smith 标准型负不变因子之和 e_p^min = sum_{alpha_i < 0} (-alpha_i)
并与我们积分公式中的保守局部格指数成本 eval_e_of_u(p/n) 逐素数对比!
"""
import math
from fractions import Fraction
import numpy as np
from verify_baseline_Bp5 import (
    build_step_function, partial_fraction_EO, precompute_Lambda_O_exact, build_mixed_matrix_float
)

def vp_int(x, p):
    if x == 0:
        return 10**9
    v = 0
    x = abs(x)
    while x % p == 0:
        x //= p
        v += 1
    return v

def vp_frac(f, p):
    if f == 0:
        return 10**9
    return vp_int(f.numerator, p) - vp_int(f.denominator, p)

def padic_snf_valuations(K_frac, p):
    """
    通过局部 Z_p 主元高斯消元 (全主元选取最小 v_p 元素!) 精确求出 K_frac 在 Q_p 上的全部 Smith 不变因子估值 alpha_1 <= ... <= alpha_n!
    注意: 在精确有理数上做全主元高斯消元极慢(分子爆炸)，改为在模 p^M 截断环 Z / p^M Z 上做带 p-adic 估值的精确全主元消元!
    取精度 M = 60 (p^60 ~ 10^80，Python int 瞬间算完，零误差!)
    """
    n = len(K_frac)
    # 先找全局最小估值 v_min，整体乘 p^{-v_min} 变成 Z_p 整矩阵!
    v_min = 0
    for i in range(n):
        for j in range(n):
            if K_frac[i][j] != 0:
                v = vp_frac(K_frac[i][j], p)
                if v < v_min:
                    v_min = v
    shift = -v_min  # >= 0
    M = shift + 45  # 足够高精度的 p^M 模数
    MOD = p ** M

    # 将 p^shift * K_frac[i][j] 投射到 Z / p^M Z
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            f = K_frac[i][j]
            if f == 0:
                A[i][j] = 0
            else:
                num = f.numerator
                den = f.denominator
                vn = vp_int(num, p)
                vd = vp_int(den, p)
                num_u = num // (p ** vn)
                den_u = den // (p ** vd)
                e = shift + vn - vd
                assert e >= 0
                inv_den = pow(den_u % MOD, -1, MOD)
                A[i][j] = ((num_u % MOD) * inv_den % MOD) * (p ** e) % MOD

    alphas = []
    for k in range(n):
        # 在子矩阵 k..n-1, k..n-1 中找最小 p-adic 估值的主元
        best_v = M + 1
        br, bc = -1, -1
        for i in range(k, n):
            row = A[i]
            for j in range(k, n):
                val = row[j] % MOD
                if val != 0:
                    v = vp_int(val, p)
                    if v < best_v:
                        best_v = v
                        br, bc = i, j
                        if best_v == 0:
                            break
            if best_v == 0:
                break
        if best_v >= M - 5:
            alphas.append(None)  # 更高阶或奇异
            break
        # 交换行 k <-> br, 列 k <-> bc
        if br != k:
            A[k], A[br] = A[br], A[k]
        if bc != k:
            for i in range(n):
                A[i][k], A[i][bc] = A[i][bc], A[i][k]

        alphas.append(best_v - shift)
        piv = A[k][k]
        piv_u = piv // (p ** best_v)
        inv_piv_u = pow(piv_u % MOD, -1, MOD)

        # 消去 k+1..n-1 行
        for i in range(k + 1, n):
            ai = A[i][k] % MOD
            if ai == 0:
                continue
            vi = vp_int(ai, p)
            assert vi >= best_v
            mult = ((ai // (p ** best_v)) * inv_piv_u) % MOD
            row_i = A[i]
            row_k = A[k]
            for j in range(k, n):
                row_i[j] = (row_i[j] - mult * row_k[j]) % MOD

    return alphas

def primes_up_to(N):
    sieve = [True] * (N + 1)
    for i in range(2, int(N**0.5) + 1):
        if sieve[i]:
            for j in range(i*i, N + 1, i):
                sieve[j] = False
    return [i for i in range(2, N + 1) if sieve[i]]

if __name__ == "__main__":
    c_base = {6: 1, 5: -3, 4: 2, 3: 3}
    pts, mu, _ = build_step_function(c_base)
    for n_target in [18, 28]:
        rows, cols, amax = build_mixed_matrix_float(pts, n_target, 0.56, 0.295, 0.145)
        n = len(rows)
        L_ex = precompute_Lambda_O_exact(pts, amax, 6)
        K_frac = [[Fraction(0)] * n for _ in range(n)]
        for i, (a, r) in enumerate(rows):
            for j, (b, s) in enumerate(cols):
                c_pf, d_pf = partial_fraction_EO(a, r, b, s)
                val = Fraction(0)
                for k, ck in c_pf.items():
                    val += ck * L_ex[a][k]
                for k, dk in d_pf.items():
                    val += dk * L_ex[b][k]
                K_frac[i][j] = val

        max_p = 6 * amax + 5
        ps = primes_up_to(max_p)
        total_snf_neg_logp = 0.0
        total_vp_det_neg_logp = 0.0
        print(f"\n=== Exact SNF negative valuation audit for n={n} (amax={amax}, max_p={max_p}) ===")
        for p in ps:
            alphas = padic_snf_valuations(K_frac, p)
            neg_sum = sum(-a for a in alphas if a is not None and a < 0)
            pos_sum = sum(a for a in alphas if a is not None and a > 0)
            vp_det = sum(a for a in alphas if a is not None)
            total_snf_neg_logp += neg_sum * math.log(p)
            if vp_det < 0:
                total_vp_det_neg_logp += (-vp_det) * math.log(p)
            if p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 61, 71, 83, 97]:
                print(f"  p={p:3d} (u={p/n:.3f}): SNF_neg_sum={neg_sum:3d}, SNF_pos_sum={pos_sum:2d}, -vp(det)={-vp_det:3d}")
        print(f"  Total sum_p (SNF_neg_sum * log p) / n^2 = {total_snf_neg_logp / (n*n):.6f}  (vs conservative E_pole = 3.8456)")
        print(f"  Total sum_{'{vp(det)<0}'} (-vp(det) * log p) / n^2 = {total_vp_det_neg_logp / (n*n):.6f}")
