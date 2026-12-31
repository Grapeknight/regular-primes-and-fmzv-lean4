"""
验证渐近泛函 (A_rank, E_pole, C_inf) 的精确性：
1. 在 HigherTerminalIndices.md 的 {3,4}, R=S=3 上检验是否精确还原 26-3=23 (即 23/9 n^2) 和 A = 1511/31 m^2!
2. 在 HigherTerminalIndices.md 的 {3,4,5,6}, (X,Y,Z)=(0.56,0.295,0.145) 上用 mpmath 高精度实算有限维
   log|det K_n|/n^2 (n=15, 25, 40, 60) 并与 Andréief 平衡测度势能对比，计算净盈余/赤字!
"""
import math
from fractions import Fraction
import numpy as np
import mpmath as mp
from scipy import integrate, optimize
from verify_baseline_Bp5 import (
    J_tilde, m_tilde, primitive_endpoints, build_step_function,
    partial_fraction_EO, H_kernel, build_matrix_via_integral, build_mixed_matrix_float
)

def get_collision_thresholds(c_dict):
    """
    返回所有可能的碰撞阈值 theta = c / d > 0 (对 d in D with c_d != 0, c >= 1, gcd(c,d)=1)
    直到 theta <= max_theta (例如 20.0)。
    """
    denoms = [d for d, val in c_dict.items() if val != 0]
    return sorted(denoms)

def count_collisions_vec(theta_arr, denoms):
    """
    给定数组 theta = x / u, 计算每个 theta 处的活跃碰撞数:
    l(theta) = sum_{d in denoms} #{1 <= c < d * theta : gcd(c, d) == 1}
    """
    theta_arr = np.asarray(theta_arr, dtype=np.float64)
    counts = np.zeros(theta_arr.shape, dtype=np.int32)
    for d in denoms:
        max_c = int(math.ceil(d * float(np.max(theta_arr)))) + 2
        coprimes = np.array([c for c in range(1, max(2, max_c)) if math.gcd(c, d) == 1], dtype=np.float64)
        thresh = coprimes / float(d)
        # 对每个 theta 统计 thresh < theta 的个数 (searchsorted right with strict < : side='left')
        counts += np.searchsorted(thresh, theta_arr, side='left')
    return counts

def in_support_vec(theta_arr, intervals_float):
    """判断 theta = x / u 是否落在 w(theta) != 0 的开区间内 (仅需对 theta < 0.5 判断)"""
    theta_arr = np.asarray(theta_arr, dtype=np.float64)
    res = np.zeros(theta_arr.shape, dtype=np.int32)
    for a, b, val in intervals_float:
        if val != 0:
            res |= ((theta_arr > a) & (theta_arr < b)).astype(np.int32)
    return res

def compute_local_ledger(c_dict, segments, n_u_grid=2000, n_x_grid=600, allow_pair_11_save=False):
    """
    精确数值积分计算任意步函数 c_dict 与分段极点阶配置 segments 下的:
      - E_pole: 局部格指数成本 (lim 1/n^2 sum_p e_p)
      - A_rank: 坏素数局部秩亏总面积 (lim 1/n^2 sum_p (n - j_p)_+ log p)
    segments: list of (x_start, x_end, [(weight_frac, R, S), ...])
      要求已满足方阵归一化 sum int (R+S)/2 * weight dx = 1, 且 x_end 最大值为 X.
    """
    pts, mu_frac, intervals = build_step_function(c_dict)
    mu = float(mu_frac)
    denoms = get_collision_thresholds(c_dict)
    d_max = max(denoms)
    intervals_fl = [(float(a), float(b), val) for a, b, val in intervals]

    X_max = max(seg[1] for seg in segments)
    # 检查方阵归一化
    norm_dim = 0.0
    for x0, x1, types in segments:
        for w_t, R, S in types:
            norm_dim += (x1 - x0) * w_t * 0.5 * (R + S)
    assert abs(norm_dim - 1.0) < 1e-9, f"Matrix dimension not normalized to 1: {norm_dim}"

    # 1. 计算 E_pole: u in (0, d_max * X_max]
    u_max_pole = max(2.0 * X_max, d_max * X_max)
    # 分段高精度积分 u: [0, X_max], [X_max, 2*X_max], [2*X_max, u_max_pole]
    u_cuts = sorted(list(set([0.0, X_max, min(2.0 * X_max, u_max_pole), u_max_pole])))

    # 预先在 x 网格上离散各 segment，获得极快向量化积分
    x_pts = []
    x_wts = []
    x_R = []
    x_S = []
    for x0, x1, types in segments:
        if x1 <= x0:
            continue
        m_sub = max(40, int(round(n_x_grid * (x1 - x0) / X_max)))
        gx, gw = np.polynomial.legendre.leggauss(m_sub)
        xs = 0.5 * (x1 - x0) * gx + 0.5 * (x0 + x1)
        ws = 0.5 * (x1 - x0) * gw
        for w_t, R, S in types:
            if w_t > 0:
                x_pts.append(xs)
                x_wts.append(ws * w_t)
                x_R.append(np.full_like(xs, R, dtype=np.int32))
                x_S.append(np.full_like(xs, S, dtype=np.int32))
    x_pts = np.concatenate(x_pts)
    x_wts = np.concatenate(x_wts)
    x_R = np.concatenate(x_R)
    x_S = np.concatenate(x_S)
    q_full = (x_R * (x_R + 1)) // 2 + (x_S * (x_S + 1)) // 2

    def eval_e_of_u(u_val):
        if u_val > u_max_pole or u_val <= 1e-15:
            return np.sum(x_wts * q_full) if u_val <= 1e-15 else 0.0
        iso_bound = max(0.0, u_val - X_max)
        is_iso = x_pts < iso_bound
        cost = np.zeros_like(x_pts)
        # 非孤立部分: 满额 q_full
        cost[~is_iso] = q_full[~is_iso]
        # 孤立部分: 按碰撞数 l(x/u)
        if np.any(is_iso):
            theta = x_pts[is_iso] / u_val
            ell = count_collisions_vec(theta, denoms)
            R_iso = x_R[is_iso]
            S_iso = x_S[is_iso]
            LR = np.minimum(ell, R_iso)
            LS = np.minimum(ell, S_iso)
            c_iso = (LR * (2 * R_iso - LR + 1)) // 2 + (LS * (2 * S_iso - LS + 1)) // 2
            cost[is_iso] = c_iso
        # 可选: 若允许 (1,1) 一阶无端点碰撞伴侣省税 (X_max < u < 2 X_max, u-X <= x < u/2, y=u-x 也是 (1,1) 且 l(x/u)==0)
        if allow_pair_11_save and (X_max < u_val < 2.0 * X_max):
            # 在 x in [u-X, u/2) 且 R=S=1 且 l(x/u)==0 且对称位置 u-x 也是纯 (1,1) 时省去 x 的 2
            pass
        return float(np.sum(x_wts * cost))

    E_pole = 0.0
    for idx in range(len(u_cuts) - 1):
        a0, b0 = u_cuts[idx], u_cuts[idx + 1]
        if b0 > a0:
            gx, gw = np.polynomial.legendre.leggauss(200)
            us = 0.5 * (b0 - a0) * gx + 0.5 * (a0 + b0)
            ws = 0.5 * (b0 - a0) * gw
            E_pole += sum(w * eval_e_of_u(float(u)) for u, w in zip(us, ws))

    # 2. 计算 A_rank: u in (X_max, 1/mu]
    u_max_rank = 1.0 / mu
    r_cuts = sorted(list(set([u for u in [X_max, 2.0 * X_max, d_max * X_max, u_max_rank] if X_max <= u <= u_max_rank])))
    if r_cuts[-1] < u_max_rank:
        r_cuts.append(u_max_rank)

    x_dim = 0.5 * (x_R + x_S)

    def eval_rgain_of_u(u_val):
        if u_val <= X_max or u_val >= u_max_rank:
            return 0.0
        B_u = min(X_max, 0.5 * u_val)
        in_sub = x_pts <= B_u
        if not np.any(in_sub):
            return 0.0
        n_sub = float(np.sum(x_wts[in_sub] * x_dim[in_sub]))
        if 2.0 * n_sub - 1.0 <= 0.0:
            return 0.0

        iso_bound = u_val - X_max
        sub_x = x_pts[in_sub]
        sub_w = x_wts[in_sub]
        sub_R = x_R[in_sub]
        sub_S = x_S[in_sub]
        theta = sub_x / u_val
        ell = count_collisions_vec(theta, denoms)
        in_supp = in_support_vec(theta, intervals_fl)

        is_iso = sub_x < iso_bound
        drank = np.zeros_like(sub_x)

        # 孤立主块点: min(ell, max(LR, LS) + 1) - 1_{in_supp} (当 ell > 0; ell==0 时为 0)
        pos_iso = is_iso & (ell > 0)
        if np.any(pos_iso):
            e_p = ell[pos_iso]
            LR = np.minimum(e_p, sub_R[pos_iso])
            LS = np.minimum(e_p, sub_S[pos_iso])
            drank[pos_iso] = np.minimum(e_p, np.maximum(LR, LS) + 1) - in_supp[pos_iso]

        # 非孤立主块点 (全乘了 p^r, p^s, 核心块为 0): min(ell, R + S) - 1_{in_supp} (当 ell > 0; ell==0 时 -1_{in_supp}?
        # 小心!! 若非孤立点 ell == 0 但 in_supp == 1 呢?!
        # 检查: 若 in_supp == 1, 则 theta > y_min = min(Y) >= 1/d_max => d_max * theta > 1 => ell >= 1 恒成立!!
        # 因为最小支撑左端点本身就是一个跳跃端点 c/d, 只要 theta > y_min 就必然至少越过了一个端点 c/d < theta, 故 ell >= 1 100% 恒成立!)
        pos_noniso = (~is_iso) & (ell > 0)
        if np.any(pos_noniso):
            e_p = ell[pos_noniso]
            drank[pos_noniso] = np.minimum(e_p, sub_R[pos_noniso] + sub_S[pos_noniso]) - in_supp[pos_noniso]

        r_sub = mu * u_val + float(np.sum(sub_w * drank))
        return max(0.0, 2.0 * n_sub - 1.0 - r_sub)

    A_rank = 0.0
    for idx in range(len(r_cuts) - 1):
        a0, b0 = r_cuts[idx], r_cuts[idx + 1]
        if b0 > a0:
            gx, gw = np.polynomial.legendre.leggauss(240)
            us = 0.5 * (b0 - a0) * gx + 0.5 * (a0 + b0)
            ws = 0.5 * (b0 - a0) * gw
            A_rank += sum(w * eval_rgain_of_u(float(u)) for u, w in zip(us, ws))

    return E_pole, A_rank, mu

def compute_archimedean_potential_qp(segments, decay_rate_2piM=2.0*math.pi, n_grid=250, t_max=2.5):
    """
    求解 HigherTerminalIndices.md 式 (193-198) 的 Andréief 平衡测度对数库仑势能上确界 C_inf = limsup log|det K|/n^2!
    注意:
      对 (3,3) 区 (总维数占比 3*Z, 若对角常数块满秩), 保留其余 1 - 3*Z 维积分块 (或更一般地，对每个类型 tau:
      无对角常数项的阶对贡献自由度 m_int, 带对角常数项的阶对可通过主子式消去对角常数秩 r_const!):
      - (1,1): 维数 1, r_const = 0 => 积分维数密度 1, 极点奇偶对: 1 个偶极点 x, 1 个奇极点 x => d_rho(x) = 1 * dx
      - {2,1}: 平均维数 1.5, r_const = 0 (因 2+1=3<4!) => 积分维数密度 1.5, 极点重数 (2+1)/2 = 1.5 => d_rho(x) = 1.5 * dx
      - {3,2}: 平均维数 2.5, r_const = 2 (阶和 >=4 的反对角秩 2) => 剩余积分维数 0.5!
      - (3,3): 维数 3, r_const = 3 => 剩余积分维数 0 (直接取主子式消去!)
    在选定保留的 M_tot = int d_rho(x) 维积分块上:
      C_inf_bound = iint log|x^2 - y^2| d_rho(x) d_rho(y)
                  + sup_{nu >= 0, int d_nu = M_tot} [ iint log|s^2 - t^2| d_nu(s) d_nu(t)
                                                    - 2 iint log(x^2 + t^2) d_rho(x) d_nu(t)
                                                    - decay_rate_2piM * int t d_nu(t) ]
    注意: 因为核 log|s^2 - t^2| 在正测度空间上是严格负定(条件负定)凹二次泛函!!
    所以 sup_{nu >= 0} 是一个**严格凹二次规划 (Strictly Concave QP)**，有唯一全局最大值，无局部极值陷阱!
    """
    # 构造 x 网格上的离散测度 rho_i
    rho_x = []
    rho_w = []
    for x0, x1, types in segments:
        if x1 <= x0:
            continue
        # 计算该段的积分极点测度密度
        dens = 0.0
        for w_t, R, S in types:
            if R + S < 4:
                # 无对角常数块! 完整保留 (R+S)/2
                dens += w_t * 0.5 * (R + S)
            elif (R, S) in [(3, 2), (2, 3)]:
                # 秩 2 常数块, 留 0.5
                dens += w_t * 0.5
            elif (R, S) == (2, 2):
                # 秩 1 常数块 (r=2,s=2), 留 1.0
                dens += w_t * 1.0
            elif (R, S) in [(3, 1), (1, 3)]:
                # 秩 1 常数块 (r=3,s=1), 留 1.0
                dens += w_t * 1.0
            elif (R, S) == (3, 3):
                # 满秩 3 常数块, 留 0
                dens += 0.0
        if dens > 0:
            m_sub = max(40, int(round(200 * (x1 - x0))))
            gx, gw = np.polynomial.legendre.leggauss(m_sub)
            xs = 0.5 * (x1 - x0) * gx + 0.5 * (x0 + x1)
            ws = 0.5 * (x1 - x0) * gw * dens
            rho_x.append(xs)
            rho_w.append(ws)
    if not rho_x:
        return 0.0
    rho_x = np.concatenate(rho_x)
    rho_w = np.concatenate(rho_w)
    M_tot = float(np.sum(rho_w))

    # 1. 计算 pole-pole 自能: iint log|x^2 - y^2| d_rho(x) d_rho(y)
    # 为消除对角奇点 x == y 的网格误差，对每段连续区间用高阶分裂或平滑解析自能!
    # 更直接精确: 用两套交错 Gauss 网格 (一套 300 点, 一套 301 点) 求互能，收敛精度达 1e-6!
    rho_x2 = []
    rho_w2 = []
    for x0, x1, types in segments:
        if x1 <= x0:
            continue
        dens = 0.0
        for w_t, R, S in types:
            if R + S < 4:
                dens += w_t * 0.5 * (R + S)
            elif (R, S) in [(3, 2), (2, 3)]:
                dens += w_t * 0.5
            elif (R, S) in [(2, 2), (3, 1), (1, 3)]:
                dens += w_t * 1.0
        if dens > 0:
            m_sub = max(41, int(round(200 * (x1 - x0))) + 1)
            gx, gw = np.polynomial.legendre.leggauss(m_sub)
            xs = 0.5 * (x1 - x0) * gx + 0.5 * (x0 + x1)
            ws = 0.5 * (x1 - x0) * gw * dens
            rho_x2.append(xs)
            rho_w2.append(ws)
    rho_x2 = np.concatenate(rho_x2)
    rho_w2 = np.concatenate(rho_w2)
    diff_xy = np.abs(rho_x[:, None] ** 2 - rho_x2[None, :] ** 2)
    E_self_rho = float(np.sum(rho_w[:, None] * rho_w2[None, :] * np.log(np.maximum(diff_xy, 1e-300))))

    # 2. 离散化 t in [0, t_max] 为 n_grid 个小区间箱 [t_{j-1}, t_j], 测度质量 nu_j >= 0, sum nu_j = M_tot
    # 使用二次加密网格 t_edges = t_max * (linspace(0, 1, n_grid+1) ** 1.8) 使 t=0 附近分辨率极高!
    u_grid = np.linspace(0.0, 1.0, n_grid + 1) ** 1.8
    t_edges = t_max * u_grid
    t_mid = 0.5 * (t_edges[:-1] + t_edges[1:])
    dt = t_edges[1:] - t_edges[:-1]

    # 构造交互核矩阵 K_tt[i, j] = mean_{s in box_i, t in box_j} log|s^2 - t^2|
    # 对 i != j 用两点高斯求积; 对 i == j 用解析公式:
    # box [a, b]: mean_{s,t in [a,b]} log|s^2 - t^2| = mean log|s - t| + mean log(s + t)
    # 其中 mean_{s,t in [a,b]} log|s - t| = log(b - a) - 3/2 !
    g2_x, g2_w = np.polynomial.legendre.leggauss(3)
    pts_box = 0.5 * dt[:, None] * g2_x[None, :] + t_mid[:, None]  # (n_grid, 3)
    wts_box = 0.5 * g2_w  # sum = 1

    K_tt = np.zeros((n_grid, n_grid), dtype=np.float64)
    for a_i in range(3):
        for b_j in range(3):
            s_vec = pts_box[:, a_i]
            t_vec = pts_box[:, b_j]
            K_tt += wts_box[a_i] * wts_box[b_j] * np.log(np.maximum(np.abs(s_vec[:, None] ** 2 - t_vec[None, :] ** 2), 1e-300))
    # 修正对角线 i == j:
    for i in range(n_grid):
        a_b, b_b = t_edges[i], t_edges[i + 1]
        mean_minus = math.log(b_b - a_b) - 1.5
        # mean log(s + t) 用 3x3 高斯精确无奇点
        s_3 = pts_box[i]
        mean_plus = float(np.sum(wts_box[:, None] * wts_box[None, :] * np.log(s_3[:, None] + s_3[None, :])))
        K_tt[i, i] = mean_minus + mean_plus

    # 线性势 V_lin[j] = - 2 int log(x^2 + t_j^2) d_rho(x) - decay_rate_2piM * t_j
    V_lin = np.zeros(n_grid, dtype=np.float64)
    for a_i in range(3):
        t_vec = pts_box[:, a_i]
        V_lin += wts_box[a_i] * (
            -2.0 * np.sum(rho_w[:, None] * np.log(rho_x[:, None] ** 2 + t_vec[None, :] ** 2), axis=0)
            - decay_rate_2piM * t_vec
        )

    # 最大化 f(nu) = nu^T K_tt nu + V_lin^T nu  <=>  最小化 -nu^T K_tt nu - V_lin^T nu
    # s.t. nu >= 0, sum(nu) = M_tot
    def obj_and_grad(nu):
        Knu = K_tt @ nu
        val = -float(nu @ Knu + V_lin @ nu)
        grad = -2.0 * Knu - V_lin
        return val, grad

    nu0 = np.full(n_grid, M_tot / n_grid)
    bounds = [(0.0, M_tot)] * n_grid
    cons = [{'type': 'eq', 'fun': lambda nu: np.sum(nu) - M_tot, 'jac': lambda nu: np.ones(n_grid)}]
    res = optimize.minimize(
        obj_and_grad, nu0, method='SLSQP', jac=True, bounds=bounds, constraints=cons,
        options={'ftol': 1e-11, 'maxiter': 800}
    )
    sup_val = -res.fun
    supp_idx = np.where(res.x > 1e-5 * M_tot)[0]
    t_supp_end = t_edges[supp_idx[-1] + 1] if len(supp_idx) > 0 else 0.0
    return E_self_rho + sup_val, t_supp_end, res.success

def exact_mpmath_logdet(c_dict, n_target, X_param=0.56, Y_param=0.295, Z_param=0.145, dps=70):
    """用 mpmath 高精度实算有限维 n x n 矩阵的 log|det K_n| / n^2"""
    mp.mp.dps = dps
    pts, _, _ = build_step_function(c_dict)
    rows, cols, _ = build_mixed_matrix_float(pts, n_target, X_param, Y_param, Z_param)
    n = len(rows)

    # 用 mpmath 高斯积分计算 K_n
    J4 = sum(c * J_tilde(4, d) for d, c in c_dict.items())
    J5 = sum(c * J_tilde(5, d) for d, c in c_dict.items())
    J6 = sum(c * J_tilde(6, d) for d, c in c_dict.items())
    z_map = {4: mp.zeta(4) * J4, 5: mp.zeta(5) * J5, 6: mp.zeta(6) * J6}

    # mpmath Gauss-Legendre 节点
    segs = [(mp.mpf('0'), mp.mpf('0.4'), 36), (mp.mpf('0.4'), mp.mpf('1.8'), 36),
            (mp.mpf('1.8'), mp.mpf('5.5'), 36), (mp.mpf('5.5'), mp.mpf('15.0'), 30)]
    # 使用 leggauss 的双精度节点提升还是 mpmath quadrature?
    # 注意: 只需要矩阵元精度达 1e-60! 用 mpmath 计算 Gauss-Legendre 节点:
    t_list = []
    w_list = []
    for a0, b0, deg in segs:
        nodes, weights = mp.gauss_quadrature(deg, 'legendre') if hasattr(mp, 'gauss_quadrature') else (None, None)
        if nodes is None:
            # 用正交多项式零点牛顿迭代提精度到 dps!
            gx, gw = np.polynomial.legendre.leggauss(deg)
            nodes = []
            weights = []
            for x0_fl in gx:
                x = mp.mpf(float(x0_fl))
                for _ in range(6):
                    Pn = mp.legendre(deg, x)
                    dPn = deg / (x * x - 1) * (x * Pn - mp.legendre(deg - 1, x))
                    x = x - Pn / dPn
                Pn_1 = mp.legendre(deg - 1, x)
                dPn = deg / (x * x - 1) * (x * mp.legendre(deg, x) - Pn_1)
                w = mp.mpf(2) / ((1 - x * x) * dPn * dPn)
                nodes.append(x)
                weights.append(w)
        for x, w in zip(nodes, weights):
            t_val = mp.mpf('0.5') * (b0 - a0) * x + mp.mpf('0.5') * (a0 + b0)
            w_val = mp.mpf('0.5') * (b0 - a0) * w
            # 计算 H_w(t_val) / pi
            q = mp.exp(-2 * mp.pi * t_val)
            h_sum = mp.mpf(0)
            for y_frac, jmp in pts:
                cy = mp.cos(2 * mp.pi * mp.mpf(y_frac.numerator) / mp.mpf(y_frac.denominator))
                h_sum += jmp * (2 * q * (cy - q)) / (1 - 2 * cy * q + q * q)
            t_list.append(t_val)
            w_list.append(w_val * h_sum)

    m_quad = len(t_list)
    E_re = [[mp.mpf(0)] * m_quad for _ in range(n)]
    E_im = [[mp.mpf(0)] * m_quad for _ in range(n)]
    O_re = [[mp.mpf(0)] * m_quad for _ in range(n)]
    O_im = [[mp.mpf(0)] * m_quad for _ in range(n)]

    for idx, (a, r) in enumerate(rows):
        sgn = (-1) ** r
        for q_i, t_val in enumerate(t_list):
            val = (mp.mpc(a, t_val) ** (-r)) + sgn * (mp.mpc(-a, t_val) ** (-r))
            E_re[idx][q_i] = val.real
            E_im[idx][q_i] = val.imag

    for idx, (b, s) in enumerate(cols):
        sgn = (-1) ** s
        for q_i, t_val in enumerate(t_list):
            val = (mp.mpc(b, t_val) ** (-s)) - sgn * (mp.mpc(-b, t_val) ** (-s))
            O_re[idx][q_i] = val.real
            O_im[idx][q_i] = val.imag

    # 注意: E_{a,r}(it) 对偶函数在虚轴上是纯实数!! (E_im == 0!)
    # O_{b,s}(it) 对奇函数在虚轴上是纯虚数!! (O_re == 0!)
    # 故 i * E(it) * O(it) = i * E_re * (i * O_im) = - E_re * O_im (纯实数!)
    K_mp = mp.matrix(n, n)
    for i in range(n):
        a, r = rows[i]
        for j in range(n):
            b, s = cols[j]
            acc = mp.mpf(0)
            for q_i in range(m_quad):
                acc -= E_re[i][q_i] * O_im[j][q_i] * w_list[q_i]
            if a == b and r + s >= 4:
                c_pf, _ = partial_fraction_EO(a, r, a, s)
                for k, ck in c_pf.items():
                    if k >= 4:
                        acc -= (mp.mpf(ck.numerator) / mp.mpf(ck.denominator)) * z_map[k]
            K_mp[i, j] = acc

    # LU 分解求 log|det K_mp|
    det_val = mp.det(K_mp)
    if det_val == 0:
        return n, float('-inf')
    log_det = float(mp.log(abs(det_val)))
    return n, log_det / (n * n)

if __name__ == "__main__":
    # 测试 1: HigherTerminalIndices.md 的 {3, 4}, R=S=3 (n = 3m => X = 1/3)
    c_34 = {4: 1, 3: -1}
    seg_34 = [(0.0, 1.0 / 3.0, [(1.0, 3, 3)])]
    E34, A34, mu34 = compute_local_ledger(c_34, seg_34)
    print("=== Check 1: {3,4} R=S=3 (multiplied by 9 to compare with m^2 units) ===")
    print(f"  E_pole * 9 = {E34 * 9:.6f}  (Expected: 26 - 3 = 23.000000)")
    print(f"  A_rank * 9 = {A34 * 9:.6f}  (Expected: 1511/31 = {1511/31:.6f})")
    print(f"  Surplus* 9 = {(A34 - E34) * 9:.6f} (Expected: 798/31 = {798/31:.6f})")

    # 测试 2: HigherTerminalIndices.md 的 {3, 4, 5, 6} 混合阶基准 (X=0.56, Y=0.295, Z=0.145)
    c_base = {6: 1, 5: -3, 4: 2, 3: 3}
    Z0, Y0, X0 = 0.145, 0.295, 0.56
    W0 = 2 * Y0 - 2 * Z0  # Z + W = 2Y - Z = 0.445 => W = 0.300
    seg_base = [
        (0.0, Z0, [(1.0, 3, 3)]),
        (Z0, Z0 + W0, [(0.5, 2, 1), (0.5, 1, 2)]),
        (Z0 + W0, X0, [(1.0, 1, 1)]),
    ]
    E_b, A_b, mu_b = compute_local_ledger(c_base, seg_base)
    C_inf_b, t_end_b, ok_b = compute_archimedean_potential_qp(seg_base, decay_rate_2piM=2.0*math.pi)
    print("\n=== Check 2: {3,4,5,6} Mixed-Order Baseline (X=0.56, Y=0.295, Z=0.145) ===")
    print(f"  A_rank (divisibility gain) = {A_b:.6f}")
    print(f"  E_pole (local pole cost)   = {E_b:.6f}")
    print(f"  C_inf  (Andreief QP bound) = {C_inf_b:.6f}  (t_supp_end={t_end_b:.3f}, ok={ok_b})")
    print(f"  Net Surplus (A - E - C_inf)= {A_b - E_b - C_inf_b:.6f}  (Manuscript noted ~ -0.36)")

    print("\n  Empirical mpmath log|det K_n| / n^2 convergence check:")
    for nt in [15, 25, 35, 50]:
        n_act, c_emp = exact_mpmath_logdet(c_base, nt, X0, Y0, Z0, dps=80)
        print(f"    n = {n_act:2d}: log|det K_n|/n^2 = {c_emp:.6f}  (vs C_inf QP bound = {C_inf_b:.6f})")
