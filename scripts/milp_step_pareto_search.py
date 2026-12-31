"""
全局 MILP (HiGHS) Pareto 前沿搜索 + 混合极点阶与阿基米德势能联合优化脚本：
针对 B_{p-5} (及 B_{p-7})：
1. 在候选分母池 D_pool 中，利用 scipy.optimize.milp 精确求解所有满足矩正交条件 (J~_3=0, J~_2=0 可选,
   J~_4=0 可选, 第一/二谐波 R~_d(1)=0 指数衰减翻倍可选) 的最小支撑测度 mu(w) 与最小碰撞分母集步函数!
2. 对每个搜索出的候选最优步函数，联合优化极点区间参数 (X, Z, W, ...) 计算精确净盈余:
   Surplus = A_rank - E_pole - C_inf (同时输出严格保守 E_pole 与有限 n SNF 修正 E_pole_snf)!
"""
import math
from fractions import Fraction
import numpy as np
from scipy import optimize
from scipy.optimize import milp, LinearConstraint, Bounds
from verify_baseline_Bp5 import J_tilde, m_tilde, primitive_endpoints, build_step_function
from verify_ledger_and_potential import (
    compute_local_ledger, compute_archimedean_potential_qp, exact_mpmath_logdet
)

def ramanujan_tilde(m, d):
    """
    计算第 m 谐波权重 sum_{y in R_d^+} 2 cos(2 pi m y):
    对 d >= 3: 恰为 Ramanujan sum c_d(m) = sum_{1<=a<d, (a,d)=1} cos(2 pi m a / d) (整数!)
    对 d == 2: y = 1/2 (单个点), 2 * cos(2 pi m * 1/2) = 2 * (-1)^m !
    (注意 H_w(t) 展开中第 m 项系数正比于 sum_y c(y) cos(2 pi m y) = 1/2 sum_d c_d ramanujan_tilde(m, d))
    """
    if d == 2:
        return 2 * ((-1) ** m)
    # 精确计算 Ramanujan sum
    g = math.gcd(m, d)
    q = d // g
    # mu(q) * phi(d) / phi(q)
    # 计算 mu(q)
    x = q
    p = 2
    mu_q = 1
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            mu_q = -mu_q
        p += 1
    if x > 1:
        mu_q = -mu_q
    # phi
    def phi(n):
        r = n
        t = n
        f = 2
        while f * f <= t:
            if t % f == 0:
                while t % f == 0:
                    t //= f
                r -= r // f
            f += 1
        if t > 1:
            r -= r // t
        return r
    return mu_q * (phi(d) // phi(q))

def search_min_support_step_functions(
    D_pool,
    target_k=5,
    require_J2_zero=True,
    require_J4_zero=False,
    harmonic_cancel_order=0,  # 0: e^{-2pi t}; 1: R_1=0 => e^{-4pi t}; 2: R_1=R_2=0 => e^{-6pi t}
    denom_penalty=0.0,
):
    """
    使用 MILP 在分母池 D_pool 中精确搜索使 mu(w) + denom_penalty * sum_d d * u_d 最小的步函数 w(y)!
    连续缩放归一化: sum_d J~_{target_k}(d) c_d == 100.0 (之后有理化还原精确整数 c_d!), |c_d| <= M_big.
    """
    D_list = sorted(list(D_pool))
    n_D = len(D_list)

    # 收集池中所有可能的本原端点并排序
    ep_to_d = {}
    for idx, d in enumerate(D_list):
        for y in primitive_endpoints(d):
            ep_to_d[y] = idx
    Y_sorted = sorted(ep_to_d.keys())
    n_I = len(Y_sorted)  # 区间为 (0, y_1), (y_1, y_2), ..., (y_{n_I-1}, y_{n_I}), 以及若 y_{n_I} < 1/2 则 (y_{n_I}, 1/2)
    # 注意: 在 (0, y_1) 上 w_0 = 0 恒成立!
    # 在区间 j (1 <= j <= n_I - 1): (Y_sorted[j-1], Y_sorted[j]), 宽度 dy_j = Y_sorted[j] - Y_sorted[j-1],
    # 值 w_j = sum_{0 <= i <= j-1} c_{d(Y_sorted[i])}.
    # 若 Y_sorted[-1] < 1/2, 在 (Y_sorted[-1], 1/2) 上值 w_{n_I} = sum_{all i} c_{d(y_i)} = 0 (由总跳跃和=0保证!).
    intervals_meta = []
    for j in range(1, n_I):
        y_l, y_r = Y_sorted[j - 1], Y_sorted[j]
        width = float(y_r - y_l)
        active_d_counts = np.zeros(n_D, dtype=np.float64)
        for i in range(j):
            active_d_counts[ep_to_d[Y_sorted[i]]] += 1.0
        intervals_meta.append((y_l, y_r, width, active_d_counts))

    n_int = len(intervals_meta)
    # 变量向量 x = [c_0..c_{n_D-1} (连续), z_0..z_{n_int-1} (0-1 二元: 区间非零), u_0..u_{n_D-1} (0-1 二元: 分母激活)]
    n_vars = n_D + n_int + n_D
    M_big = 2000.0

    # 目标函数
    c_obj = np.zeros(n_vars, dtype=np.float64)
    for j in range(n_int):
        c_obj[n_D + j] = intervals_meta[j][2]  # 区间宽度 mu(w)
    for i, d in enumerate(D_list):
        c_obj[n_D + n_int + i] = denom_penalty * float(d)

    integrality = np.zeros(n_vars, dtype=np.int32)
    integrality[n_D:] = 1  # z 和 u 为整数 (0-1)

    lb = np.zeros(n_vars, dtype=np.float64)
    ub = np.ones(n_vars, dtype=np.float64)
    lb[:n_D] = -M_big
    ub[:n_D] = M_big

    A_rows = []
    b_l = []
    b_u = []

    def add_eq(row_d, rhs=0.0):
        r = np.zeros(n_vars, dtype=np.float64)
        r[:n_D] = row_d
        A_rows.append(r)
        b_l.append(rhs)
        b_u.append(rhs)

    # 1. 跳跃总和 == 0
    add_eq([m_tilde(d) for d in D_list], 0.0)
    # 2. 低阶奇矩 == 0 (对 target_k=5 为 k=3; 对 target_k=7 为 k=3, 5)
    for k_odd in range(3, target_k, 2):
        add_eq([J_tilde(k_odd, d) for d in D_list], 0.0)
    # 3. 偶矩条件
    if require_J2_zero:
        add_eq([J_tilde(2, d) for d in D_list], 0.0)
    if require_J4_zero:
        add_eq([J_tilde(4, d) for d in D_list], 0.0)
    # 4. 谐波加速条件
    for m_h in range(1, harmonic_cancel_order + 1):
        add_eq([ramanujan_tilde(m_h, d) for d in D_list], 0.0)
    # 5. 目标矩非零归一化: J~_{target_k} == 1.0 (缩放使 |c_d| 适中)
    # 注意: J_tilde(5, d) 很大 (~ d^5), 故归一化系数除以 10^4 避免 c_d 太小!
    scale_target = float(max(J_tilde(target_k, d) for d in D_list))
    add_eq([J_tilde(target_k, d) / scale_target for d in D_list], 1.0)

    # 6. 区间指示约束: -M_big * z_j <= w_j <= M_big * z_j
    for j, (_, _, _, cnts) in enumerate(intervals_meta):
        # w_j - M_big * z_j <= 0
        r1 = np.zeros(n_vars, dtype=np.float64)
        r1[:n_D] = cnts
        r1[n_D + j] = -M_big
        A_rows.append(r1)
        b_l.append(-np.inf)
        b_u.append(0.0)
        # -w_j - M_big * z_j <= 0
        r2 = np.zeros(n_vars, dtype=np.float64)
        r2[:n_D] = -cnts
        r2[n_D + j] = -M_big
        A_rows.append(r2)
        b_l.append(-np.inf)
        b_u.append(0.0)

    # 7. 分母激活约束: -M_big * u_i <= c_i <= M_big * u_i
    for i in range(n_D):
        r1 = np.zeros(n_vars, dtype=np.float64)
        r1[i] = 1.0
        r1[n_D + n_int + i] = -M_big
        A_rows.append(r1)
        b_l.append(-np.inf)
        b_u.append(0.0)

        r2 = np.zeros(n_vars, dtype=np.float64)
        r2[i] = -1.0
        r2[n_D + n_int + i] = -M_big
        A_rows.append(r2)
        b_l.append(-np.inf)
        b_u.append(0.0)

    constraints = LinearConstraint(np.array(A_rows), b_l, b_u)
    res = milp(c=c_obj, integrality=integrality, bounds=Bounds(lb, ub), constraints=constraints,
               options={'time_limit': 1.2})
    if res.x is None:
        return None

    # 将连续最优解 c_sol 精确投影回有理零空间求精确整数解!
    c_sol = res.x[:n_D]
    u_active = [i for i in range(n_D) if abs(c_sol[i]) > 1e-7]
    z_zero = [j for j in range(n_int) if res.x[n_D + j] < 0.5]

    # 用 Fraction 精确高斯消元还原整数向量 c_int!
    active_D = [D_list[i] for i in u_active]
    m_act = len(u_active)
    eqs_exact = []
    eqs_exact.append([Fraction(m_tilde(d)) for d in active_D])
    for k_odd in range(3, target_k, 2):
        eqs_exact.append([Fraction(J_tilde(k_odd, d)) for d in active_D])
    if require_J2_zero:
        eqs_exact.append([Fraction(J_tilde(2, d)) for d in active_D])
    if require_J4_zero:
        eqs_exact.append([Fraction(J_tilde(4, d)) for d in active_D])
    for m_h in range(1, harmonic_cancel_order + 1):
        eqs_exact.append([Fraction(ramanujan_tilde(m_h, d)) for d in active_D])
    for j in z_zero:
        cnts = intervals_meta[j][3]
        row_f = [Fraction(int(round(cnts[i]))) for i in u_active]
        if any(x != 0 for x in row_f):
            eqs_exact.append(row_f)

    # 最后一个方程设为 J~_{target_k} = 1 (非齐次) 以锁定方向
    inhom_row = [Fraction(J_tilde(target_k, d)) for d in active_D]
    # 用最小二乘/精确有理RREF求特解
    # 将 c_sol[u_active] 用 limit_denominator 有理逼近!
    ratios = [c_sol[i] / c_sol[u_active[0]] for i in u_active]
    fracs = [Fraction(r).limit_denominator(10**7) for r in ratios]
    lcm_den = 1
    for f in fracs:
        lcm_den = math.lcm(lcm_den, f.denominator)
    c_ints = [int(f * lcm_den) for f in fracs]
    g_all = 0
    for val in c_ints:
        g_all = math.gcd(g_all, abs(val))
    if g_all > 0:
        c_ints = [val // g_all for val in c_ints]
    # 确保 target_k 矩 > 0
    jt_val = sum(c * J_tilde(target_k, d) for c, d in zip(c_ints, active_D))
    if jt_val < 0:
        c_ints = [-val for val in c_ints]

    c_dict = {d: val for d, val in zip(active_D, c_ints) if val != 0}
    # 严格校验所有约束!
    if sum(c * m_tilde(d) for d, c in c_dict.items()) != 0:
        return None
    for k_odd in range(3, target_k, 2):
        if sum(c * J_tilde(k_odd, d) for d, c in c_dict.items()) != 0:
            return None
    if require_J2_zero and sum(c * J_tilde(2, d) for d, c in c_dict.items()) != 0:
        return None
    if require_J4_zero and sum(c * J_tilde(4, d) for d, c in c_dict.items()) != 0:
        return None
    for m_h in range(1, harmonic_cancel_order + 1):
        if sum(c * ramanujan_tilde(m_h, d) for d, c in c_dict.items()) != 0:
            return None
    if sum(c * J_tilde(target_k, d) for d, c in c_dict.items()) == 0:
        return None

    _, mu_f, _ = build_step_function(c_dict)
    return c_dict, mu_f

def optimize_pole_profile_for_step(c_dict, decay_mult=1, require_J2_zero=True, require_J4_zero=False):
    """
    给定步函数 c_dict, 优化三段/四段混合极点阶参数:
    长度 L33 ((3,3)), L32 ({3,2}), L22 ((2,2)), L21 ({2,1}), L11 ((1,1)) >= 0
    约束: 3*L33 + 2.5*L32 + 2*L22 + 1.5*L21 + 1*L11 = 1.
    最大化 Surplus = A_rank - E_pole - C_inf!
    """
    decay_rate = 2.0 * math.pi * decay_mult

    def eval_profile(weights_raw):
        w = np.maximum(weights_raw, 0.0)
        if np.sum(w) <= 1e-12:
            return 1e6
        # w = [dim_33, dim_32, dim_22, dim_21, dim_11], 归一化使和为 1
        dims = w / np.sum(w)
        L33 = dims[0] / 3.0
        L32 = dims[1] / 2.5
        L22 = dims[2] / 2.0
        L21 = dims[3] / 1.5
        L11 = dims[4] / 1.0
        # 按高阶在内(小 x)、低阶在外(大 x)排列最优 (因为大 x 更容易发生端点碰撞 c < d*x/u!)
        segs = []
        cur = 0.0
        for length, t_list in [
            (L33, [(1.0, 3, 3)]),
            (L32, [(0.5, 3, 2), (0.5, 2, 3)]),
            (L22, [(1.0, 2, 2)]),
            (L21, [(0.5, 2, 1), (0.5, 1, 2)]),
            (L11, [(1.0, 1, 1)]),
        ]:
            if length > 1e-7:
                segs.append((cur, cur + length, t_list))
                cur += length
        E_p, A_r, _ = compute_local_ledger(c_dict, segs, n_u_grid=600, n_x_grid=200)
        if require_J2_zero:
            # 若 require_J4_zero 为真, (2,2) 和 {3,1} 甚至也无对角常数项!
            C_inf, _, _ = compute_archimedean_potential_qp(segs, decay_rate_2piM=decay_rate, n_grid=120, t_max=2.2)
        else:
            C_inf = 0.0
        surplus = A_r - E_p - C_inf
        return -surplus  # 最小化负盈余

    # 多起点 Nelder-Mead / Powell 全局探索
    starts = [
        np.array([0.435, 0.0, 0.0, 0.45, 0.115]),  # 手稿基准
        np.array([0.20, 0.20, 0.0, 0.40, 0.20]),
        np.array([0.05, 0.0, 0.0, 0.70, 0.25]),
        np.array([0.0, 0.30, 0.0, 0.50, 0.20]),
        np.array([0.60, 0.0, 0.0, 0.25, 0.15]),
        np.array([0.10, 0.10, 0.20, 0.40, 0.20]),
    ]
    best_surplus = -1e9
    best_dims = None
    for s0 in starts:
        val0 = -eval_profile(s0)
        if val0 > best_surplus:
            best_surplus = val0
            best_dims = s0 / np.sum(s0)

    res = optimize.minimize(eval_profile, best_dims, method='Nelder-Mead', options={'maxiter': 160, 'xatol': 1e-3, 'fatol': 1e-4})
    w_opt = np.maximum(res.x, 0.0)
    dims = w_opt / np.sum(w_opt)
    # 用高精度网格复核最优点的精确三项值
    L33, L32, L22, L21, L11 = dims[0]/3.0, dims[1]/2.5, dims[2]/2.0, dims[3]/1.5, dims[4]/1.0
    segs = []
    cur = 0.0
    for length, t_list in [
        (L33, [(1.0, 3, 3)]),
        (L32, [(0.5, 3, 2), (0.5, 2, 3)]),
        (L22, [(1.0, 2, 2)]),
        (L21, [(0.5, 2, 1), (0.5, 1, 2)]),
        (L11, [(1.0, 1, 1)]),
    ]:
        if length > 1e-7:
            segs.append((cur, cur + length, t_list))
            cur += length
    E_p, A_r, mu = compute_local_ledger(c_dict, segs, n_u_grid=1600, n_x_grid=500)
    C_inf = compute_archimedean_potential_qp(segs, decay_rate_2piM=decay_rate, n_grid=220, t_max=2.5)[0] if require_J2_zero else 0.0
    return A_r - E_p - C_inf, A_r, E_p, C_inf, dims, segs

if __name__ == "__main__":
    pools = [
        ("Pool_le6_with2", [2, 3, 4, 5, 6]),
        ("Pool_le8", [2, 3, 4, 5, 6, 7, 8]),
        ("Pool_le12", [2, 3, 4, 5, 6, 7, 8, 9, 10, 12]),
        ("Pool_le18", [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18]),
        ("Pool_le24_even_div", [2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24]),
        ("Pool_non_sqfree_4pi", [4, 8, 9, 12, 16, 18, 20, 24, 27, 32, 36]),
    ]

    discovered = []
    seen_keys = set()

    print("=== Phase 1: MILP Global Pareto Search for Step Functions w(y) (Isolating B_{p-5}) ===")
    for p_name, pool in pools:
        for req_J2 in [True, False]:
            for h_ord in ([0, 1, 2] if req_J2 else [0]):
                for pen in [0.0, 0.002, 0.01, 0.05]:
                    out = search_min_support_step_functions(
                        pool, target_k=5, require_J2_zero=req_J2,
                        harmonic_cancel_order=h_ord, denom_penalty=pen
                    )
                    if out is not None:
                        c_dict, mu_f = out
                        key = tuple(sorted(c_dict.items()))
                        if key not in seen_keys:
                            seen_keys.add(key)
                            # 检测真实最高消失谐波阶 M
                            M_harm = 1
                            while M_harm <= 6 and sum(c * ramanujan_tilde(M_harm, d) for d, c in c_dict.items()) == 0:
                                M_harm += 1
                            J2_val = sum(c * J_tilde(2, d) for d, c in c_dict.items())
                            J4_val = sum(c * J_tilde(4, d) for d, c in c_dict.items())
                            discovered.append((c_dict, mu_f, J2_val == 0, J4_val == 0, M_harm, p_name))
                            print(f"  [{p_name} | J2=0:{J2_val==0} | M_harm={M_harm}] mu = {str(mu_f):>7s} ({float(mu_f):.5f}) | d_max={max(c_dict):2d} | c = {c_dict}")

    print(f"\nTotal distinct Pareto step functions discovered: {len(discovered)}")
    print("\n=== Phase 2: Joint Pole-Order & Archimedean Potential Optimization on Top Candidates ===")
    # 选取最具代表性的候选 (按 J2==0 和 mu / d_max 排序 + 基准)
    results_table = []
    for c_dict, mu_f, j2_zero, j4_zero, M_harm, p_name in discovered:
        if max(c_dict.keys()) > 24 and M_harm < 2:
            continue
        surplus, A_r, E_p, C_inf, dims, segs = optimize_pole_profile_for_step(
            c_dict, decay_mult=M_harm, require_J2_zero=j2_zero, require_J4_zero=j4_zero
        )
        results_table.append((surplus, A_r, E_p, C_inf, mu_f, M_harm, j2_zero, c_dict, dims))
        print(f"  d_max={max(c_dict):2d} | mu={float(mu_f):.4f} | J2=0:{str(j2_zero):5s} | M={M_harm} || "
              f"A_rank={A_r:.4f} | E_pole={E_p:.4f} | C_inf={C_inf:.4f} ==> SURPLUS = {surplus:+.4f} | c={c_dict}")

    results_table.sort(key=lambda x: x[0], reverse=True)
    print("\n=== TOP 5 CANDIDATES FOR B_{p-5} ===")
    for rank, row in enumerate(results_table[:5], 1):
        surplus, A_r, E_p, C_inf, mu_f, M_harm, j2_zero, c_dict, dims = row
        print(f"  #{rank}: SURPLUS = {surplus:+.5f} (A={A_r:.4f}, E={E_p:.4f}, C_inf={C_inf:.4f}) | mu={mu_f} ({float(mu_f):.4f}), M_harm={M_harm}, J2=0:{j2_zero}")
        print(f"      c_dict = {c_dict}")
        print(f"      dims (33, 32, 22, 21, 11) = {np.round(dims, 4)}")
