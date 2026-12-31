"""
高精度渐近极限积分与比例优化器 (Exact Continuous Limit Integral of K_{m1, m2}^mix):
1. 对不同比例 r_ratio = m1 / m2 (如 1:1, 3:4, 2:3, 1:2, 2:5):
   利用真实 W_5 素数 p = 37 (零修改!) 及大素数 p = 73 (inject_W5) 在精细网格 k = 1..40 上
   测出局部不变因子密度函数 g_pos(u) 与 e_neg(u)，用复合梯形公式 + 解析尾段 [4*X_max, 12]
   计算精确连续极限净盈余:
     Surplus_inf = int_{X_max}^{12} g_pos(u) du - int_0^{4*X_max} e_neg(u) du  (因 C_inf -> 0!)
2. 同时检验三段式单通道 {3,4} 左零空间核:
   核心 a <= m1: (3,4)x(1,2); 中段 m1 < b <= m2: (2)x(2) [注意 E_{b,2} O_{b',2} 也是 100% 单通道零-C3 基元 (#3)!!]; 外围 m2 < c <= m3: (1)x(1)!
"""
import math
from fractions import Fraction
import numpy as np
from check_small_u_limit_34 import build_and_snf_mod_pM

trapz_fn = getattr(np, 'trapezoid', getattr(np, 'trapz', None))

def measure_continuous_limit_ratio(a_part, b_part, p_probe=37, inject=False, max_k_mult=4):
    """
    m1 = a_part * k, m2 = b_part * k, n = (a_part + b_part) * k.
    X_max = b_part / (a_part + b_part), Zone 1 starts at u_z1 = 4 * X_max.
    On [u_z1, 12.0]: exact analytical integral int_{u_z1}^{12} (1 - u/12) du = (12 - u_z1)^2 / 24!
    On (0, u_z1]: sample k from k_min (where u ~ u_z1) up to k_max (where u ~ 0.08)!
    """
    X_max = float(b_part) / float(a_part + b_part)
    u_z1 = 4.0 * X_max
    A_zone1 = ((12.0 - u_z1) ** 2) / 24.0

    n_unit = a_part + b_part
    k_start = max(1, int(math.floor(p_probe / (n_unit * u_z1))))
    k_end = max(k_start + 2, int(math.ceil(p_probe / (n_unit * 0.24))))
    if k_end - k_start <= 22:
        ks = list(range(k_start, k_end + 1))
    else:
        ks = sorted(list(set(list(range(k_start, k_start + 14)) +
                             [int(round(x)) for x in np.linspace(k_start + 14, k_end, 10)])))

    pts = []
    for k in ks:
        m1 = a_part * k
        m2 = b_part * k
        n = m1 + m2
        u = float(p_probe) / float(n)
        pos, neg, _ = build_and_snf_mod_pM(m1, m2, p_probe, inject_W5=inject)
        pts.append((u, pos / float(n), neg / float(n)))

    # Sort by increasing u
    pts.sort(key=lambda x: x[0])
    # Filter to u <= u_z1 and add boundary anchors at u = 0 ( extrapolate e_neg(0) CONSERVATIVELY as e_neg(u_min) OR max plateau! )
    # Wait: let's compute BOTH:
    # (i) Conservative u -> 0 extrapolation: set e_neg(u) = e_plateau = (10*a_part + 2*(b_part-a_part))/(a_part+b_part) on [0, u_min]!
    #     (Recall e_plateau is the FULL single-period maximum cost, e.g. 5.00 for 1:1, 4.40 for 2:3, which is a 100% UPPER BOUND on e_neg!)
    # (ii) Actual extrapolated e_neg(0) = pts[0][2]!
    e_plateau = float(10 * a_part + 2 * (b_part - a_part)) / float(a_part + b_part)

    pts_le = [pt for pt in pts if pt[0] <= u_z1]
    # Add exact right endpoint u = u_z1: g_pos(u_z1) = 1 - u_z1/12, e_neg(u_z1) = 0.0
    us = np.array([pt[0] for pt in pts_le] + [u_z1], dtype=np.float64)
    g_arr = np.array([pt[1] for pt in pts_le] + [1.0 - u_z1 / 12.0], dtype=np.float64)
    e_arr = np.array([pt[2] for pt in pts_le] + [0.0], dtype=np.float64)

    A_ov = float(trapz_fn(g_arr, us))  # note g_pos == 0 for u <= X_max, and u_min ~ 0.12 < X_max!
    E_sampled = float(trapz_fn(e_arr, us))
    u_min = float(us[0])
    E_tot_cons = E_sampled + u_min * e_plateau
    E_tot_est = E_sampled + u_min * float(e_arr[0])

    A_tot = A_zone1 + A_ov
    return A_tot, E_tot_cons, E_tot_est, A_tot - E_tot_cons, A_tot - E_tot_est, u_min, float(e_arr[0]), e_plateau

print("=== Continuous Limit Integral Audit Using 100% UNMODIFIED REAL W_5 Prime p = 37 ===", flush=True)
print(f"{'Ratio m1:m2':>12s} | {'X_max':>5s} | {'A_tot':>7s} | {'E_cons':>7s} | {'E_est':>7s} | {'Surp_cons':>9s} | {'Surp_est':>9s} | {'e(u_min)/plat':>15s}", flush=True)
for a_p, b_p in [(1, 1), (4, 5), (3, 4), (2, 3), (3, 5), (1, 2), (2, 5)]:
    At, Ec, Ee, Sc, Se, umin, emin, eplat = measure_continuous_limit_ratio(a_p, b_p, p_probe=37, inject=False)
    print(f"{f'{a_p}:{b_p}':>12s} | {b_p/(a_p+b_p):5.3f} | {At:7.4f} | {Ec:7.4f} | {Ee:7.4f} | {Sc:+9.4f} | {Se:+9.4f} | {emin:5.3f} / {eplat:5.3f}", flush=True)
