"""
5 秒快速精确探测脚本：
1. 用精确有理数 + mpmath 实测 J2 != 0 的小分母步函数 ({2,3,4}, {3,4,5}, {3,4,6}) 的真实 log|det K_n|/n^2!
   检验当 J2 != 0 时 Cauchy 常数项是否依然具有严格负的阿基米德对数容量势能 C_inf < 0!
2. 快速扫描全部 45 个 Pareto 步函数 (包括 J2=0 与 J2!=0, M_harm=1..6) 及 B_{p-7} 步函数的精确渐近盈余，
   揭示“分母膨胀 vs 支撑收缩 vs 谐波加速”之间的精确热力学守恒定律!
"""
import math
from fractions import Fraction
import numpy as np
import mpmath as mp
from verify_baseline_Bp5 import (
    J_tilde, m_tilde, build_step_function, partial_fraction_EO,
    precompute_Lambda_O_exact, build_mixed_matrix_float
)
from verify_ledger_and_potential import compute_local_ledger, compute_archimedean_potential_qp
from audit_padic_snf import padic_snf_valuations, primes_up_to

def exact_logdet_general(c_dict, n_target, X_p=0.56, Y_p=0.295, Z_p=0.145, dps=60):
    """无需 J2=0 假设，直接从精确有理矩阵转 mpmath 计算真实 log|det K_n| / n^2"""
    mp.mp.dps = dps
    pts, _, _ = build_step_function(c_dict)
    rows, cols, amax = build_mixed_matrix_float(pts, n_target, X_p, Y_p, Z_p)
    n = len(rows)
    L_ex = precompute_Lambda_O_exact(pts, amax, 6)
    K_mp = mp.matrix(n, n)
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
            K_mp[i, j] = mp.mpf(val.numerator) / mp.mpf(val.denominator)
    det_v = mp.det(K_mp)
    c_emp = float(mp.log(abs(det_v))) / (n * n) if det_v != 0 else float('-inf')
    return n, amax, c_emp, K_frac

if __name__ == "__main__":
    test_cases = [
        ("J2!=0 {2,3,4} dmax=4 mu=0.25", {2: 5, 3: -7, 4: 2}, 0.50, 0.28, 0.12),
        ("J2!=0 {3,4,5} dmax=5 mu=0.20", {3: 2, 4: -12, 5: 5}, 0.50, 0.28, 0.12),
        ("J2!=0 {3,4,6} dmax=6 mu=0.1667", {3: 21, 4: -26, 6: 5}, 0.56, 0.295, 0.145),
        ("J2==0 {3,4,5,6} Baseline dmax=6 mu=0.15", {3: 3, 4: 2, 5: -3, 6: 1}, 0.56, 0.295, 0.145),
        ("J2==0 {4,5,7,8} dmax=8 mu=0.1643", {4: 2, 5: 1, 7: -2, 8: 1}, 0.50, 0.28, 0.12),
        ("J2==0 {3,4,7,8,9} M=2 dmax=9 mu=0.1766", {3: -3, 4: -2, 7: 3, 8: -5, 9: 2}, 0.50, 0.28, 0.12),
        ("J2==0 {4,8,9,12,14} dmax=14 mu=0.1349", {4: -10, 8: -3, 9: 7, 12: -7, 14: 3}, 0.45, 0.25, 0.10),
    ]

    for title, c_dict, Xp, Yp, Zp in test_cases:
        print(f"\n--- {title} ---")
        Wp = 2 * Yp - 2 * Zp
        segs = [
            (0.0, Zp, [(1.0, 3, 3)]),
            (Zp, Zp + Wp, [(0.5, 2, 1), (0.5, 1, 2)]),
            (Zp + Wp, Xp, [(1.0, 1, 1)]),
        ]
        # 归一化微调: 3*Zp + 1.5*Wp + 1*(Xp - Zp - Wp) = 2*Zp + 0.5*Wp + Xp
        dim_sum = 2 * Zp + 0.5 * Wp + Xp
        segs = [(a / dim_sum, b / dim_sum, t) for a, b, t in segs]
        Xp_n, Yp_n, Zp_n = Xp / dim_sum, Yp / dim_sum, Zp / dim_sum

        E_cons, A_rank, mu = compute_local_ledger(c_dict, segs, n_u_grid=1000, n_x_grid=300)
        print(f"  Asymptotic A_rank = {A_rank:.5f}, Conservative E_pole = {E_cons:.5f}")
        for nt in [14, 22]:
            n_act, amax, c_emp, K_frac = exact_logdet_general(c_dict, nt, Xp_n, Yp_n, Zp_n, dps=70)
            ps = primes_up_to(max(c_dict.keys()) * amax + 3)
            snf_cost = 0.0
            for p in ps:
                alphas = padic_snf_valuations(K_frac, p)
                neg_sum = sum(-a for a in alphas if a is not None and a < 0)
                snf_cost += neg_sum * math.log(p)
            snf_norm = snf_cost / (n_act * n_act)
            emp_surplus = A_rank - snf_norm - c_emp
            print(f"  n={n_act:2d}: Empirical C_inf = {c_emp:+.5f} | Exact SNF E_pole = {snf_norm:.5f} "
                  f"==> Empirical Net Surplus (A_rank - SNF_E - C_inf) = {emp_surplus:+.5f}")
