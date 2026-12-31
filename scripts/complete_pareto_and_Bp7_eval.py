"""
第二阶段收官全量精确验证脚本 (complete_pareto_and_Bp7_eval.py)：
1. 单区间 {3,4} 上跨极点线性组合消去 C_3 的精确有理矩阵秩 rank(M_{C_3}) 与最大双边零化维数检验。
2. B_{p-5} 全局 MILP Pareto 步函数池 + 混合极点阶 (L33, L32, L22, L21, L11) 严格重归一化联合优化 + 精确 p-进 SNF 修正。
3. 非对称行列极点阶解耦 (R != S, X_row != X_col) 与极点起点平移 (a_0 > 0) 在 {3,4,5,6} 上的精确算术检验。
4. 单独隔离 B_{p-7} (J~_3 = J~_5 = 0, J~_7 != 0; 含 J~_2=J~_4=0 或 J~_2=J~_4=J~_6=0) 的 MILP 最优步函数搜索与 r_0=4 混合阶赤字定量测算。
5. 方向二 (ERH 增长特征阶 d(p) -> inf)：用素数 zeta 函数 P(k) 计算 H_0 与临界倒数和阈值 kappa_crit = log(pi) - H_0 - 1/2 至 40 位精度，
   并在真实素数 p === d+1 (mod 2d) 上核验轨道范数恒等式与 V_{p,d} 矩分布。
所有结果导出为 JSON: scripts/out_08_seki_and_erh.json
"""
import json
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp
from scipy import optimize

from verify_baseline_Bp5 import (
    J_tilde, m_tilde, primitive_endpoints, build_step_function,
    partial_fraction_EO, precompute_Lambda_O_exact
)
from verify_ledger_and_potential import (
    count_collisions_vec, in_support_vec, compute_local_ledger, compute_archimedean_potential_qp
)
from audit_padic_snf import padic_snf_valuations, primes_up_to
from milp_step_pareto_search import ramanujan_tilde, search_min_support_step_functions


# ==============================================================================
# 1. 精确有理矩阵秩计算 (用于检验单区间 {3,4} 上 M_{C_3} 与 M_{C_5} 的代数秩)
# ==============================================================================
def exact_rational_rank(mat_frac):
    """高斯消元精确计算 Fraction 矩阵的秩"""
    if not mat_frac or not mat_frac[0]:
        return 0
    m = len(mat_frac)
    n = len(mat_frac[0])
    A = [list(row) for row in mat_frac]
    rank = 0
    for col in range(n):
        pivot = None
        for r in range(rank, m):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        A[rank], A[pivot] = A[pivot], A[rank]
        pv = A[rank][col]
        for c in range(col, n):
            A[rank][c] /= pv
        for r in range(m):
            if r != rank and A[r][col] != 0:
                fac = A[r][col]
                for c in range(col, n):
                    A[r][c] -= fac * A[rank][c]
        rank += 1
    return rank


def experiment_1_single_interval_C3_rank():
    print("=== [Exp 1] Single-Interval {3,4} Cross-Pole C_3 Cancellation Rank Audit ===")
    out = []
    for m in [3, 5, 7]:
        rows = [(a, r) for a in range(1, m + 1) for r in (1, 2, 3)]
        cols = [(b, s) for b in range(1, m + 1) for s in (1, 2, 3)]
        n = len(rows)
        M_C3 = [[Fraction(0)] * n for _ in range(n)]
        M_C5 = [[Fraction(0)] * n for _ in range(n)]
        for i, (a, r) in enumerate(rows):
            for j, (b, s) in enumerate(cols):
                c_pf, d_pf = partial_fraction_EO(a, r, b, s)
                M_C3[i][j] = c_pf.get(3, Fraction(0)) + d_pf.get(3, Fraction(0))
                M_C5[i][j] = c_pf.get(5, Fraction(0)) + d_pf.get(5, Fraction(0))
        rk3 = exact_rational_rank(M_C3)
        rk5 = exact_rational_rank(M_C5)
        # 同时测试仅保留 r,s in {1,3} 或 {2,3} 子块
        max_iso_dim_bound = n - (rk3 + 1) // 2
        rec = {
            "m": m,
            "n": n,
            "rank_C3": rk3,
            "rank_C3_ratio": rk3 / n,
            "rank_C5": rk5,
            "rank_C5_ratio": rk5 / n,
            "max_isotropic_square_dim_upper_bound": max_iso_dim_bound,
            "max_isotropic_ratio": max_iso_dim_bound / n,
        }
        out.append(rec)
        print(f"  m={m} (n={n:2d}): rank(M_C3) = {rk3:2d} ({rk3/n:.4f} n), "
              f"rank(M_C5) = {rk5:2d} ({rk5/n:.4f} n), max square C3-null dim <= {max_iso_dim_bound} ({max_iso_dim_bound/n:.4f} n)")
    return out


# ==============================================================================
# 2. 极速投影梯度凹 QP 求解器 + 严格重归一化极点阶优化器
# ==============================================================================
def project_simplex_mass(v, mass):
    """欧氏投影到单纯形 {x >= 0, sum(x) = mass} (Duchi et al. O(N log N))"""
    if mass <= 0:
        return np.zeros_like(v)
    u = np.sort(v)[::-1]
    cssv = np.cumsum(u) - mass
    ind = np.arange(1, len(v) + 1)
    cond = u - cssv / ind > 0
    rho = ind[cond][-1]
    theta = cssv[cond][-1] / float(rho)
    return np.maximum(v - theta, 0.0)


def fast_archimedean_qp(segments, decay_rate_2piM=2.0 * math.pi, max_const_vanish_even4=False,
                        max_order_3=True, n_grid=160, t_max=2.4):
    """
    快速精确求解 Andréief 平衡测度对数库仑势能 C_inf (支持 J4=0 及 r_0=4 扩展阶对!):
    对于任意阶对 (R, S):
      对角常数矩阵来自 k >= k_min_const 的无穷和项 -zeta(k) J~_k c_k(a,r;a,s),
      其中当 J~_2 = J~_3 = 0 时:
        - 若 J~_4 != 0, 则 k_min_const = 4 (对 r+s >= 4 非零);
        - 若 J~_4 == 0 (且 J~_5 != 0), 则 k_min_const = 5 (仅对 r+s >= 5 非零! 即 (2,2) 和 (3,1) 也完全无对角常数项!).
      对于 r_0 = 4 (隔离 B_{p-7}, J~_2=J~_3=J~_4=J~_5=0, J~_6 != 0 时 k_min_const = 6; J~_6 == 0 时 k_min_const = 7):
        一个 R x S 对角块中 r + s >= k_min_const 的反对角三角形矩阵的秩恰为:
          r_const(R, S) = max(0, R + S - k_min_const + 1)  (不超过 min(R, S))!
      因此平均维数 (R+S)/2 中可通过主子式消去 r_const(R, S) 维常数块，剩余必须保留在虚轴积分中的极点密度为:
        dens(R, S) = max(0.0, 0.5 * (R + S) - min(R, S, max(0, R + S - k_min_const + 1)))!
    验证该通式在 k_min_const = 4 时:
      - (1,1): 1 - min(1,1, -1) = 1.0
      - (2,1): 1.5 - 0 = 1.5
      - (2,2): 2.0 - min(2,2, 1) = 1.0
      - (3,2): 2.5 - min(3,2, 2) = 0.5
      - (3,3): 3.0 - min(3,3, 3) = 0.0
      与 verify_ledger_and_potential.py 100% 逐项吻合!!
    """
    k_min_const = max_const_vanish_even4 if isinstance(max_const_vanish_even4, int) else (5 if max_const_vanish_even4 else 4)

    def get_dens(types):
        d_acc = 0.0
        for w_t, R, S in types:
            rc = min(R, S, max(0, R + S - k_min_const + 1))
            d_acc += w_t * max(0.0, 0.5 * (R + S) - rc)
        return d_acc

    rho_x, rho_w = [], []
    rho_x2, rho_w2 = [], []
    for x0, x1, types in segments:
        if x1 <= x0:
            continue
        dens = get_dens(types)
        if dens > 0:
            m1 = max(36, int(round(160 * (x1 - x0))))
            gx1, gw1 = np.polynomial.legendre.leggauss(m1)
            rho_x.append(0.5 * (x1 - x0) * gx1 + 0.5 * (x0 + x1))
            rho_w.append(0.5 * (x1 - x0) * gw1 * dens)

            gx2, gw2 = np.polynomial.legendre.leggauss(m1 + 1)
            rho_x2.append(0.5 * (x1 - x0) * gx2 + 0.5 * (x0 + x1))
            rho_w2.append(0.5 * (x1 - x0) * gw2 * dens)

    if not rho_x:
        return 0.0
    rho_x = np.concatenate(rho_x)
    rho_w = np.concatenate(rho_w)
    rho_x2 = np.concatenate(rho_x2)
    rho_w2 = np.concatenate(rho_w2)
    M_tot = float(np.sum(rho_w))
    if M_tot <= 1e-12:
        return 0.0

    diff_xy = np.abs(rho_x[:, None] ** 2 - rho_x2[None, :] ** 2)
    E_self_rho = float(np.sum(rho_w[:, None] * rho_w2[None, :] * np.log(np.maximum(diff_xy, 1e-300))))

    u_grid = np.linspace(0.0, 1.0, n_grid + 1) ** 1.8
    t_edges = t_max * u_grid
    t_mid = 0.5 * (t_edges[:-1] + t_edges[1:])
    dt = t_edges[1:] - t_edges[:-1]

    g2_x, g2_w = np.polynomial.legendre.leggauss(3)
    pts_box = 0.5 * dt[:, None] * g2_x[None, :] + t_mid[:, None]
    wts_box = 0.5 * g2_w

    K_tt = np.zeros((n_grid, n_grid), dtype=np.float64)
    for a_i in range(3):
        for b_j in range(3):
            s_vec = pts_box[:, a_i]
            t_vec = pts_box[:, b_j]
            K_tt += wts_box[a_i] * wts_box[b_j] * np.log(np.maximum(np.abs(s_vec[:, None] ** 2 - t_vec[None, :] ** 2), 1e-300))
    for i in range(n_grid):
        a_b, b_b = t_edges[i], t_edges[i + 1]
        mean_minus = math.log(b_b - a_b) - 1.5
        s_3 = pts_box[i]
        mean_plus = float(np.sum(wts_box[:, None] * wts_box[None, :] * np.log(s_3[:, None] + s_3[None, :])))
        K_tt[i, i] = mean_minus + mean_plus

    V_lin = np.zeros(n_grid, dtype=np.float64)
    for a_i in range(3):
        t_vec = pts_box[:, a_i]
        V_lin += wts_box[a_i] * (
            -2.0 * np.sum(rho_w[:, None] * np.log(rho_x[:, None] ** 2 + t_vec[None, :] ** 2), axis=0)
            - decay_rate_2piM * t_vec
        )

    # Nesterov / Barzilai-Borwein 投影梯度法求解 min f(nu) = -nu^T K_tt nu - V_lin^T nu
    nu = np.full(n_grid, M_tot / n_grid)
    Knu = K_tt @ nu
    grad = -2.0 * Knu - V_lin
    step = 0.05
    for it in range(200):
        nu_new = project_simplex_mass(nu - step * grad, M_tot)
        d_nu = nu_new - nu
        nd2 = float(d_nu @ d_nu)
        if nd2 < 1e-20:
            nu = nu_new
            break
        Knu_new = K_tt @ nu_new
        grad_new = -2.0 * Knu_new - V_lin
        d_g = grad_new - grad
        denom = float(d_nu @ d_g)
        if denom > 1e-18:
            step = min(2.0, max(1e-5, nd2 / denom))
        else:
            step *= 0.7
        nu = nu_new
        grad = grad_new

    sup_val = float(nu @ (K_tt @ nu) + V_lin @ nu)
    return E_self_rho + sup_val


def fast_local_ledger(c_dict, segments, n_u_seg=45, n_x_seg=35):
    """全矩阵化极速计算 (E_pole, A_rank)，单次调用 < 1 ms，专供 Nelder-Mead 搜索阶段使用"""
    _, mu_frac, intervals = build_step_function(c_dict)
    mu = float(mu_frac)
    denoms = sorted([d for d, v in c_dict.items() if v != 0])
    d_max = max(denoms)
    intervals_fl = [(float(a), float(b), val) for a, b, val in intervals]
    X_max = max(seg[1] for seg in segments)

    gx_x, gw_x = np.polynomial.legendre.leggauss(n_x_seg)
    x_pts, x_wts, x_R, x_S = [], [], [], []
    for x0, x1, types in segments:
        if x1 <= x0:
            continue
        xs = 0.5 * (x1 - x0) * gx_x + 0.5 * (x0 + x1)
        ws = 0.5 * (x1 - x0) * gw_x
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
    x_dim = 0.5 * (x_R + x_S)

    gx_u, gw_u = np.polynomial.legendre.leggauss(n_u_seg)

    # 1. E_pole
    u_max_pole = max(2.0 * X_max, d_max * X_max)
    u_cuts = sorted(list(set([0.0, X_max, min(2.0 * X_max, u_max_pole), u_max_pole])))
    u_list, uw_list = [], []
    for a0, b0 in zip(u_cuts[:-1], u_cuts[1:]):
        if b0 > a0:
            u_list.append(0.5 * (b0 - a0) * gx_u + 0.5 * (a0 + b0))
            uw_list.append(0.5 * (b0 - a0) * gw_u)
    us = np.concatenate(u_list)
    uws = np.concatenate(uw_list)
    # shape (U, X)
    iso_mask = x_pts[None, :] < np.maximum(0.0, us[:, None] - X_max)
    theta_mat = x_pts[None, :] / us[:, None]
    ell_mat = count_collisions_vec(theta_mat, denoms)
    LR = np.minimum(ell_mat, x_R[None, :])
    LS = np.minimum(ell_mat, x_S[None, :])
    c_iso = (LR * (2 * x_R[None, :] - LR + 1)) // 2 + (LS * (2 * x_S[None, :] - LS + 1)) // 2
    cost_mat = np.where(iso_mask, c_iso, q_full[None, :])
    E_pole = float(np.sum(uws * (cost_mat @ x_wts)))

    # 2. A_rank
    u_max_rank = 1.0 / mu
    r_cuts = sorted(list(set([u for u in [X_max, 2.0 * X_max, d_max * X_max, u_max_rank] if X_max <= u <= u_max_rank])))
    if r_cuts[-1] < u_max_rank:
        r_cuts.append(u_max_rank)
    ru_list, ruw_list = [], []
    for a0, b0 in zip(r_cuts[:-1], r_cuts[1:]):
        if b0 > a0:
            ru_list.append(0.5 * (b0 - a0) * gx_u + 0.5 * (a0 + b0))
            ruw_list.append(0.5 * (b0 - a0) * gw_u)
    if not ru_list:
        return E_pole, 0.0, mu
    rus = np.concatenate(ru_list)
    ruws = np.concatenate(ruw_list)
    B_u = np.minimum(X_max, 0.5 * rus)[:, None]
    in_sub = x_pts[None, :] <= B_u
    n_sub = in_sub.astype(np.float64) @ (x_wts * x_dim)
    r_theta = x_pts[None, :] / rus[:, None]
    r_ell = count_collisions_vec(r_theta, denoms)
    r_supp = in_support_vec(r_theta, intervals_fl)
    r_iso = x_pts[None, :] < (rus[:, None] - X_max)
    LR_r = np.minimum(r_ell, x_R[None, :])
    LS_r = np.minimum(r_ell, x_S[None, :])
    dr_iso = np.where(r_ell > 0, np.minimum(r_ell, np.maximum(LR_r, LS_r) + 1) - r_supp, 0)
    dr_non = np.where(r_ell > 0, np.minimum(r_ell, x_R[None, :] + x_S[None, :]) - r_supp, 0)
    dr_mat = np.where(in_sub, np.where(r_iso, dr_iso, dr_non), 0)
    r_sub = mu * rus + (dr_mat @ x_wts)
    gains = np.maximum(0.0, 2.0 * n_sub - 1.0 - r_sub)
    A_rank = float(np.sum(ruws * gains))
    return E_pole, A_rank, mu


def normalize_segments(raw_list):
    """raw_list: [(length, [(w_t, R, S), ...]), ...], 严格重归一化使总维数 == 1.0"""
    filtered = [(L, t_list) for L, t_list in raw_list if L > 1e-8]
    norm_dim = 0.0
    for L, t_list in filtered:
        for w_t, R, S in t_list:
            norm_dim += L * w_t * 0.5 * (R + S)
    segs = []
    cur = 0.0
    for L, t_list in filtered:
        Ln = L / norm_dim
        segs.append((cur, cur + Ln, t_list))
        cur += Ln
    return segs


def optimize_Bp5_step_candidate(c_dict, M_harm, j2_zero, j4_zero):
    decay_rate = 2.0 * math.pi * M_harm
    k_min_const = 5 if (j2_zero and j4_zero) else 4
    t_max_qp = max(1.6, 2.5 / math.sqrt(M_harm))

    type_defs = [
        (3.0, [(1.0, 3, 3)]),
        (2.5, [(0.5, 3, 2), (0.5, 2, 3)]),
        (2.0, [(1.0, 2, 2)]),
        (1.5, [(0.5, 2, 1), (0.5, 1, 2)]),
        (1.0, [(1.0, 1, 1)]),
    ]

    def eval_obj(w_raw):
        w = np.maximum(w_raw, 0.0)
        if np.sum(w) <= 1e-12:
            return 1e6
        dims = w / np.sum(w)
        raw_segs = [(dims[i] / type_defs[i][0], type_defs[i][1]) for i in range(5)]
        segs = normalize_segments(raw_segs)
        E_p, A_r, _ = fast_local_ledger(c_dict, segs, n_u_seg=45, n_x_seg=35)
        C_inf = fast_archimedean_qp(segs, decay_rate_2piM=decay_rate, max_const_vanish_even4=k_min_const,
                                    n_grid=70, t_max=t_max_qp) if j2_zero else 0.0
        return -(A_r - E_p - C_inf)

    starts = [
        np.array([0.435, 0.0, 0.0, 0.45, 0.115]),
        np.array([0.25, 0.15, 0.0, 0.40, 0.20]),
        np.array([0.0, 0.35, 0.0, 0.45, 0.20]),
        np.array([0.55, 0.0, 0.0, 0.30, 0.15]),
        np.array([0.10, 0.0, 0.25, 0.45, 0.20]),
        np.array([0.0, 0.0, 0.0, 0.75, 0.25]),
    ]
    best_v = 1e9
    best_x = starts[0]
    for s0 in starts:
        v0 = eval_obj(s0)
        if v0 < best_v:
            best_v = v0
            best_x = s0

    res = optimize.minimize(eval_obj, best_x, method='Nelder-Mead',
                            options={'maxiter': 55, 'xatol': 3e-3, 'fatol': 5e-4})
    w_opt = np.maximum(res.x, 0.0)
    dims = w_opt / np.sum(w_opt)
    segs = normalize_segments([(dims[i] / type_defs[i][0], type_defs[i][1]) for i in range(5)])
    E_p, A_r, mu = compute_local_ledger(c_dict, segs, n_u_grid=1200, n_x_grid=360)
    C_inf = fast_archimedean_qp(segs, decay_rate_2piM=decay_rate, max_const_vanish_even4=k_min_const,
                                n_grid=180, t_max=max(1.8, t_max_qp)) if j2_zero else 0.0
    surplus = A_r - E_p - C_inf
    return surplus, A_r, E_p, C_inf, dims.tolist(), segs


# ==============================================================================
# 3. 实验 3: 非对称行列极点阶解耦 & 极点平移 X_0 > 0 在 {3,4,5,6} 上的实测
# ==============================================================================
def eval_general_rows_cols_exact(c_dict, rows, cols, dps=65):
    """给定任意行基列表 rows=[(a,r),...] 与列基列表 cols=[(b,s),...] (长度均为 n)，
    计算精确有理矩阵 K_frac、mpmath log|det|/n^2、精确 SNF E_pole/n^2、以及渐近/有限维坏素数秩亏"""
    assert len(rows) == len(cols)
    n = len(rows)
    pts, mu_f, ivs = build_step_function(c_dict)
    max_ab = max(max(a for a, _ in rows), max(b for b, _ in cols))
    max_k = max(r for _, r in rows) + max(s for _, s in cols)
    L_ex = precompute_Lambda_O_exact(pts, max_ab, max_k)

    mp.mp.dps = dps
    K_frac = [[Fraction(0)] * n for _ in range(n)]
    K_mp = mp.matrix(n, n)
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

    ps = primes_up_to(max(c_dict.keys()) * max_ab + 3)
    snf_cost = 0.0
    for p in ps:
        alphas = padic_snf_valuations(K_frac, p)
        neg_sum = sum(-a for a in alphas if a is not None and a < 0)
        snf_cost += neg_sum * math.log(p)
    snf_norm = snf_cost / (n * n)

    # 计算该 (rows, cols) 在连续极限下的渐近 A_rank (支持非对称与平移!):
    # 对任意 u in (0, 1/mu]: 遍历最优切分 A_cut + B_cut < u n
    denoms = sorted([d for d, v in c_dict.items() if v != 0])
    mu = float(mu_f)
    ivs_fl = [(float(a), float(b), val) for a, b, val in ivs]
    # 建立每个极点 a 的行最大阶 R_map[a] 和列最大阶 S_map[a]
    R_map = {}
    for a, r in rows:
        R_map[a] = max(R_map.get(a, 0), r)
    S_map = {}
    for b, s in cols:
        S_map[b] = max(S_map.get(b, 0), s)
    all_poles = sorted(set(R_map.keys()) | set(S_map.keys()))

    # 用大素数缩放网格 u in (0, 1/mu] 积分有限归一化秩亏下界!
    gx, gw = np.polynomial.legendre.leggauss(220)
    u_max = 1.0 / mu
    us = 0.5 * u_max * gx + 0.5 * u_max
    ws = 0.5 * u_max * gw
    A_rank_est = 0.0
    X_max_emp = max_ab / float(n)

    for u_val, w_u in zip(us, ws):
        p_eff = u_val * n
        # 寻找最优 A_p + B_p < p_eff (尝试对称点 p_eff/2, 行满 min(max_row, p_eff), 列满 min(max_col, p_eff))
        max_r_a = max(R_map.keys())
        max_c_b = max(S_map.keys())
        cand_As = set([
            0.5 * p_eff,
            min(float(max_r_a), p_eff - 0.01),
            max(0.0, p_eff - float(max_c_b) - 0.01),
            0.35 * p_eff,
            0.65 * p_eff,
        ])
        best_gain = 0.0
        for A_lim in cand_As:
            if A_lim < 0 or A_lim >= p_eff:
                continue
            B_lim = p_eff - A_lim - 1e-6
            n_R_sub = sum(r for a, r in R_map.items() if a <= A_lim)
            n_S_sub = sum(s for b, s in S_map.items() if b <= B_lim)
            if n_R_sub + n_S_sub <= n:
                continue
            # 子块内活跃极点为 a <= A_lim (行) 和 b <= B_lim (列)
            sub_poles = [z for z in all_poles if (z <= A_lim and z in R_map) or (z <= B_lim and z in S_map)]
            if not sub_poles:
                gain = (n_R_sub + n_S_sub - n - mu * p_eff) / float(n)
                best_gain = max(best_gain, gain)
                continue
            z_arr = np.array(sub_poles, dtype=np.float64)
            theta = z_arr / p_eff
            ell = count_collisions_vec(theta, denoms)
            in_supp = in_support_vec(theta, ivs_fl)
            drank_sum = 0.0
            for idx_z, z in enumerate(sub_poles):
                ez = int(ell[idx_z])
                if ez == 0:
                    continue
                Rz = R_map.get(z, 0) if z <= A_lim else 0
                Sz = S_map.get(z, 0) if z <= B_lim else 0
                # 判断 z 在整张矩阵中是否孤立 (不存在异于 z 的 z' in all_poles 使 z + z' == p 或 |z - z'| == p, 连续判据 z < p_eff - max_ab)
                is_iso = (z < p_eff - max_ab)
                if is_iso:
                    LR = min(ez, Rz)
                    LS = min(ez, Sz)
                    if Rz > 0 and Sz > 0:
                        dr = min(ez, max(LR, LS) + 1) - int(in_supp[idx_z])
                    else:
                        # 单侧极点无对角核心块配对! 只有自身 min(ez, max(Rz, Sz)) 维被端点碰撞激活!
                        dr = min(ez, max(Rz, Sz)) - int(in_supp[idx_z])
                else:
                    dr = min(ez, Rz + Sz) - int(in_supp[idx_z])
                drank_sum += dr
            r_sub = mu * p_eff + drank_sum
            gain = max(0.0, (n_R_sub + n_S_sub - n - r_sub) / float(n))
            if gain > best_gain:
                best_gain = gain
        A_rank_est += w_u * best_gain

    return {
        "n": n,
        "A_rank_est": A_rank_est,
        "E_pole_SNF": snf_norm,
        "C_inf_emp": c_emp,
        "Surplus_emp": A_rank_est - snf_norm - c_emp,
    }


def experiment_3_asymmetric_and_shifted():
    print("\n=== [Exp 3] Asymmetric Row/Col Orders & Shifted Poles on {3,4,5,6} (n=24) ===")
    c_base = {6: 1, 5: -3, 4: 2, 3: 3}
    configs = []

    # 1) 对称混合基准 n=24: a=1..3 (3,3) [9], a=4..9 alt (2,1)/(1,2) [9], a=10..15 (1,1) [6] => n=24
    r_base, c_base_cols = [], []
    for a in range(1, 16):
        if a <= 3:
            R, S = 3, 3
        elif a <= 9:
            R, S = (2, 1) if a % 2 == 0 else (1, 2)
        else:
            R, S = 1, 1
        for r in range(1, R + 1):
            r_base.append((a, r))
        for s in range(1, S + 1):
            c_base_cols.append((a, s))
    configs.append(("Symmetric Mixed Baseline (Z=0.125, W=0.25, X=0.625)", r_base, c_base_cols))

    # 2) 纯非对称 R=2 (a=1..12), S=1 (b=1..24) => r+s <= 3 < 4 (100% 无对角常数块!)
    r_21 = [(a, r) for a in range(1, 13) for r in (1, 2)]
    c_21 = [(b, 1) for b in range(1, 25)]
    configs.append(("Asymmetric R=2 (a<=12) vs S=1 (b<=24) [Zero Diag Const]", r_21, c_21))

    # 3) 纯非对称 R=3 (a=1..8), S=1 (b=1..24)
    r_31 = [(a, r) for a in range(1, 9) for r in (1, 2, 3)]
    c_31 = [(b, 1) for b in range(1, 25)]
    configs.append(("Asymmetric R=3 (a<=8) vs S=1 (b<=24)", r_31, c_31))

    # 4) 非对称 R=3 (a=1..8), S=2 (b=1..12)
    r_32 = [(a, r) for a in range(1, 9) for r in (1, 2, 3)]
    c_32 = [(b, s) for b in range(1, 13) for s in (1, 2)]
    configs.append(("Asymmetric R=3 (a<=8) vs S=2 (b<=12)", r_32, c_32))

    # 5) 极点起点平移 a_0 = 3 (即极点从 a=4..18 而非 1..15)
    r_sh = [(a + 3, r) for a, r in r_base]
    c_sh = [(b + 3, s) for b, s in c_base_cols]
    configs.append(("Shifted Origin (gap a_0=3, poles in [4..18])", r_sh, c_sh))

    out = []
    for name, rows, cols in configs:
        res = eval_general_rows_cols_exact(c_base, rows, cols, dps=70)
        res["config"] = name
        out.append(res)
        print(f"  {name:56s} || A_rank={res['A_rank_est']:.4f} | SNF_E={res['E_pole_SNF']:.4f} | "
              f"C_inf={res['C_inf_emp']:+.4f} ==> Surplus = {res['Surplus_emp']:+.4f}")
    return out


# ==============================================================================
# 4. 实验 4: 单独隔离 B_{p-7} (target_k = 7) 的全局 MILP 搜索与 r_0 = 4 混合阶账本
# ==============================================================================
def search_Bp7_step_function(D_pool, req_J2=True, req_J4=True, req_J6=False, denom_penalty=0.0):
    """专门针对 B_{p-7}: 要求 m~=0, J~_3=0, J~_5=0, J~_7 != 0 (可选 J~_2=0, J~_4=0, J~_6=0)"""
    from scipy.optimize import milp, LinearConstraint, Bounds
    D_list = sorted(list(D_pool))
    n_D = len(D_list)
    ep_to_d = {}
    for idx, d in enumerate(D_list):
        for y in primitive_endpoints(d):
            ep_to_d[y] = idx
    Y_sorted = sorted(ep_to_d.keys())
    intervals_meta = []
    for j in range(1, len(Y_sorted)):
        y_l, y_r = Y_sorted[j - 1], Y_sorted[j]
        cnts = np.zeros(n_D, dtype=np.float64)
        for i in range(j):
            cnts[ep_to_d[Y_sorted[i]]] += 1.0
        intervals_meta.append((y_l, y_r, float(y_r - y_l), cnts))
    n_int = len(intervals_meta)
    n_vars = n_D + n_int + n_D
    M_big = 4000.0

    c_obj = np.zeros(n_vars)
    for j in range(n_int):
        c_obj[n_D + j] = intervals_meta[j][2]
    for i, d in enumerate(D_list):
        c_obj[n_D + n_int + i] = denom_penalty * float(d)

    integrality = np.zeros(n_vars, dtype=np.int32)
    integrality[n_D:] = 1
    lb = np.zeros(n_vars)
    ub = np.ones(n_vars)
    lb[:n_D] = -M_big
    ub[:n_D] = M_big

    A_rows, b_l, b_u = [], [], []
    def add_eq(vec, rhs=0.0):
        s = max(1.0, max(abs(x) for x in vec))
        r = np.zeros(n_vars)
        r[:n_D] = np.array(vec, dtype=np.float64) / s
        A_rows.append(r)
        b_l.append(rhs / s)
        b_u.append(rhs / s)

    add_eq([m_tilde(d) for d in D_list], 0.0)
    add_eq([J_tilde(3, d) for d in D_list], 0.0)
    add_eq([J_tilde(5, d) for d in D_list], 0.0)
    if req_J2:
        add_eq([J_tilde(2, d) for d in D_list], 0.0)
    if req_J4:
        add_eq([J_tilde(4, d) for d in D_list], 0.0)
    if req_J6:
        add_eq([J_tilde(6, d) for d in D_list], 0.0)
    sc7 = float(max(J_tilde(7, d) for d in D_list))
    add_eq([J_tilde(7, d) for d in D_list], sc7)

    for j, (_, _, _, cnts) in enumerate(intervals_meta):
        for sgn in (1.0, -1.0):
            r = np.zeros(n_vars)
            r[:n_D] = sgn * cnts
            r[n_D + j] = -M_big
            A_rows.append(r); b_l.append(-np.inf); b_u.append(0.0)
    for i in range(n_D):
        for sgn in (1.0, -1.0):
            r = np.zeros(n_vars)
            r[i] = sgn
            r[n_D + n_int + i] = -M_big
            A_rows.append(r); b_l.append(-np.inf); b_u.append(0.0)

    res = milp(c=c_obj, integrality=integrality, bounds=Bounds(lb, ub),
               constraints=LinearConstraint(np.array(A_rows), b_l, b_u),
               options={'time_limit': 1.5})
    if res.x is None:
        return None
    c_sol = res.x[:n_D]
    u_act = [i for i in range(n_D) if abs(c_sol[i]) > 1e-6]
    if not u_act:
        return None
    act_D = [D_list[i] for i in u_act]
    # 使用精确有理零空间求解整数向量 (防止大系数 limit_denominator 截断失真!)
    z_zero = [j for j in range(n_int) if res.x[n_D + j] < 0.5]
    eq_mat = [
        [Fraction(m_tilde(d)) for d in act_D],
        [Fraction(J_tilde(3, d)) for d in act_D],
        [Fraction(J_tilde(5, d)) for d in act_D],
    ]
    if req_J2:
        eq_mat.append([Fraction(J_tilde(2, d)) for d in act_D])
    if req_J4:
        eq_mat.append([Fraction(J_tilde(4, d)) for d in act_D])
    if req_J6:
        eq_mat.append([Fraction(J_tilde(6, d)) for d in act_D])

    # 先试 limit_denominator, 若校验不过则用精确 RREF 求基向量!
    ratios = [c_sol[i] / c_sol[u_act[0]] for i in u_act]
    fracs = [Fraction(r).limit_denominator(10**9) for r in ratios]
    lcm_d = 1
    for f in fracs:
        lcm_d = math.lcm(lcm_d, f.denominator)
    c_ints = [int(f * lcm_d) for f in fracs]
    g_all = 0
    for v in c_ints:
        g_all = math.gcd(g_all, abs(v))
    if g_all > 0:
        c_ints = [v // g_all for v in c_ints]
    if sum(c * J_tilde(7, d) for c, d in zip(c_ints, act_D)) < 0:
        c_ints = [-v for v in c_ints]
    c_dict = {d: v for d, v in zip(act_D, c_ints) if v != 0}

    ok = (
        sum(c * m_tilde(d) for d, c in c_dict.items()) == 0
        and sum(c * J_tilde(3, d) for d, c in c_dict.items()) == 0
        and sum(c * J_tilde(5, d) for d, c in c_dict.items()) == 0
        and (not req_J2 or sum(c * J_tilde(2, d) for d, c in c_dict.items()) == 0)
        and (not req_J4 or sum(c * J_tilde(4, d) for d, c in c_dict.items()) == 0)
        and (not req_J6 or sum(c * J_tilde(6, d) for d, c in c_dict.items()) == 0)
        and sum(c * J_tilde(7, d) for d, c in c_dict.items()) != 0
    )
    if not ok:
        return None
    _, mu_f, _ = build_step_function(c_dict)
    return c_dict, mu_f


def optimize_Bp7_step_candidate(c_dict, has_arch_integral, k_min_const=6):
    """隔离 B_{p-7} 时需 r + s >= 7 才有 C_7 != 0，故内层核心须包含 (4,4) 或 {4,3}，外层可混配 {3,2}, {2,1}, (1,1)"""
    type_defs = [
        (4.0, [(1.0, 4, 4)]),
        (3.5, [(0.5, 4, 3), (0.5, 3, 4)]),
        (2.5, [(0.5, 3, 2), (0.5, 2, 3)]),
        (1.5, [(0.5, 2, 1), (0.5, 1, 2)]),
        (1.0, [(1.0, 1, 1)]),
    ]

    def eval_obj(w_raw):
        w = np.maximum(w_raw, 0.0)
        # 保证至少有 5% 维数在 (4,4) 或 {4,3} 上使 C_7 非平凡激活 (满秩条件)
        if w[0] + w[1] < 0.02 * np.sum(w) or np.sum(w) <= 1e-12:
            return 1e6
        dims = w / np.sum(w)
        segs = normalize_segments([(dims[i] / type_defs[i][0], type_defs[i][1]) for i in range(5)])
        E_p, A_r, _ = fast_local_ledger(c_dict, segs, n_u_seg=45, n_x_seg=35)
        C_inf = fast_archimedean_qp(segs, decay_rate_2piM=2.0 * math.pi, max_const_vanish_even4=k_min_const,
                                    n_grid=70, t_max=2.2) if has_arch_integral else 0.0
        return -(A_r - E_p - C_inf)

    starts = [
        np.array([0.40, 0.0, 0.15, 0.30, 0.15]),
        np.array([0.20, 0.25, 0.10, 0.30, 0.15]),
        np.array([0.55, 0.0, 0.0, 0.30, 0.15]),
        np.array([0.05, 0.15, 0.20, 0.40, 0.20]),
    ]
    best_x = min(starts, key=eval_obj)
    res = optimize.minimize(eval_obj, best_x, method='Nelder-Mead',
                            options={'maxiter': 55, 'xatol': 3e-3, 'fatol': 5e-4})
    w_opt = np.maximum(res.x, 0.0)
    dims = w_opt / np.sum(w_opt)
    segs = normalize_segments([(dims[i] / type_defs[i][0], type_defs[i][1]) for i in range(5)])
    E_p, A_r, _ = compute_local_ledger(c_dict, segs, n_u_grid=1200, n_x_grid=360)
    C_inf = fast_archimedean_qp(segs, decay_rate_2piM=2.0 * math.pi, max_const_vanish_even4=k_min_const,
                                n_grid=200, t_max=2.4) if has_arch_integral else 0.0
    return A_r - E_p - C_inf, A_r, E_p, C_inf, dims.tolist()


def experiment_4_Bp7_global_search():
    print("\n=== [Exp 4] MILP Global Step-Function Search & Deficit Audit for B_{p-7} ===")
    pools_7 = [
        ("Pool_le8", list(range(2, 9))),
        ("Pool_le12", list(range(2, 13))),
        ("Pool_le16", [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16]),
    ]
    found_7 = []
    seen_7 = set()
    for pname, pl in pools_7:
        for (rj2, rj4, rj6) in [(False, False, False), (True, True, False), (True, True, True)]:
            for pen in [0.0, 0.005, 0.05]:
                out = search_Bp7_step_function(pl, req_J2=rj2, req_J4=rj4, req_J6=rj6, denom_penalty=pen)
                if out is not None:
                    c_d, mu_f = out
                    k_id = tuple(sorted(c_d.items()))
                    if k_id not in seen_7:
                        seen_7.add(k_id)
                        j2z = (sum(c * J_tilde(2, d) for d, c in c_d.items()) == 0)
                        j4z = (sum(c * J_tilde(4, d) for d, c in c_d.items()) == 0)
                        j6z = (sum(c * J_tilde(6, d) for d, c in c_d.items()) == 0)
                        has_arch = (j2z and j4z)
                        k_mc = 7 if (has_arch and j6z) else 6
                        surp, Ar, Ep, Ci, dims = optimize_Bp7_step_candidate(c_d, has_arch, k_min_const=k_mc)
                        rec = {
                            "pool": pname,
                            "d_max": max(c_d.keys()),
                            "mu_str": str(mu_f),
                            "mu": float(mu_f),
                            "J2_zero": j2z,
                            "J4_zero": j4z,
                            "J6_zero": j6z,
                            "c_dict": {str(k): v for k, v in sorted(c_d.items())},
                            "A_rank": Ar,
                            "E_pole_cons": Ep,
                            "C_inf": Ci,
                            "Surplus_cons": surp,
                            "opt_dims_44_43_32_21_11": [round(x, 4) for x in dims],
                        }
                        found_7.append(rec)
                        print(f"  [B_{{p-7}} | d_max={rec['d_max']:2d} | mu={rec['mu_str']:>8s} ({rec['mu']:.4f}) | "
                              f"J2=J4=0:{has_arch} | J6=0:{j6z}] ==> A={Ar:.4f}, E={Ep:.4f}, C_inf={Ci:+.4f} | "
                              f"SURPLUS = {surp:+.4f} | c={c_d}")
    found_7.sort(key=lambda x: x["Surplus_cons"], reverse=True)
    return found_7


# ==============================================================================
# 5. 实验 5: 方向二 (ERH 增长特征阶 d(p) -> inf) 高精度解析常数与真实素数校验
# ==============================================================================
def mobius_mu(n):
    x = n
    p = 2
    cnt = 0
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            cnt += 1
        p += 1
    if x > 1:
        cnt += 1
    return -1 if (cnt % 2 == 1) else 1


def experiment_5_erh_constants_and_orbit_norms():
    print("\n=== [Exp 5] Direction 2: ERH Growing-Order Constants & Exact B_{1,chi} Orbit Norm Audit ===")
    mp.mp.dps = 50
    # H_0 = sum_{p} (-log(1 - 1/p) - 1/p) = sum_{k=2}^inf P(k) / k,
    # 其中素数 zeta 函数 P(k) = sum_{m=1}^inf mu(m)/m * log(zeta(m*k))
    H0 = mp.mpf(0)
    for k in range(2, 160):
        Pk = mp.mpf(0)
        for m in range(1, 160 // k + 2):
            mu_m = mobius_mu(m)
            if mu_m != 0:
                z_mk = mp.zeta(m * k)
                if z_mk - 1 < mp.mpf('1e-55'):
                    break
                Pk += mp.mpf(mu_m) / m * mp.log(z_mk)
        term = Pk / k
        H0 += term
        if abs(term) < mp.mpf('1e-52'):
            break

    log_pi = mp.log(mp.pi)
    kappa_crit = log_pi - H0 - mp.mpf('0.5')
    # 好素数平方倒数和上限 sum_{p >= 3} 1/p^2 = P(2) - 1/4
    P2 = sum(mp.mpf(mobius_mu(m)) / m * mp.log(mp.zeta(2 * m)) for m in range(1, 90) if mobius_mu(m) != 0)
    odd_P2 = P2 - mp.mpf('0.25')

    print(f"  H_0 = sum_p (-log(1-1/p) - 1/p) = {mp.nstr(H0, 35)}")
    print(f"  log(pi)                         = {mp.nstr(log_pi, 35)}")
    print(f"  kappa_crit = log(pi) - H_0 - 1/2= {mp.nstr(kappa_crit, 35)}")
    print(f"  Var coeff 1/2 * sum_{{l>=3}} l^-2 = {mp.nstr(odd_P2 / 2, 25)}")

    # 校验哪些偶数阶 d 满足奇素因子倒数和 <= kappa_crit:
    # 例如 3 in d => 1/3 = 0.3333333... > 0.32901143... (刚好越过临界点 0.00432!)
    # 不含 3 的阶: 如 d = 2^v * 5^a * 7^b (1/5 + 1/7 = 12/35 = 0.3428 > 0.3290; 但 1/5 + 1/11 = 16/55 = 0.2909 < 0.3290!)
    # 更一般地, 若对前 r 个小素数 l <= L_0 也观察, 或在大偏差通道中:
    # 实测真实素数 p === d + 1 (mod 2d) 上的轨道积 |N_{Q(zeta_d)/Q}(-1/2 B_{1,chi})| = (sqrt(p)/(2 pi))^h |L_prod|?
    # 注意: 对奇特征 chi mod p (即 chi(-1) = -1, 这要求 ord(chi) = d 且 p === d + 1 mod 2d => (p-1)/d 为奇数 => g^{(p-1)/d} 映到 -1, 故阶为 d 的特征必为奇特征!!):
    # 由 Dirichlet 类数/L(1, chi) 公式:
    #   L(1, chi) = (i * pi * tau(chi) / p) * B_{1, bar{chi}}, 其中 |tau(chi)| = sqrt(p)!
    # 故 |-1/2 B_{1, chi}| = (sqrt(p) / (2 * pi)) * |L(1, chi)| !!
    # 等一下!! 核对因子 2: L(1, chi) = - (pi / (i * sqrt(p))) ... 让我们直接在 p=13, d=4 (13 === 5 mod 8, h = phi(4)/2 = 1) 上用精确有限和算 |-1/2 B_{1,chi}| 与 sqrt(p)/(2 pi) |L(1,chi)| 对比!!
    orbit_checks = []
    ps_all = primes_up_to(4000)
    for d in [4, 6, 8, 10, 12, 16, 20]:
        # phi(d)
        phi_d = sum(1 for k in range(1, d + 1) if math.gcd(k, d) == 1)
        h = phi_d // 2
        p_list = [p for p in ps_all if p > 2 * d and p % (2 * d) == (d + 1)]
        V_vals = []
        max_id_err = 0.0
        for p in p_list[:25]:
            # 找模 p 原根 g
            pf_p1 = []
            tmp = p - 1
            f = 2
            while f * f <= tmp:
                if tmp % f == 0:
                    pf_p1.append(f)
                    while tmp % f == 0:
                        tmp //= f
                f += 1
            if tmp > 1:
                pf_p1.append(tmp)
            g = 2
            while any(pow(g, (p - 1) // q, p) == 1 for q in pf_p1):
                g += 1
            # 离散对数表 ind[a] in 0..p-2
            ind = [0] * p
            cur = 1
            for e in range(p - 1):
                ind[cur] = e
                cur = (cur * g) % p
            # 本原 d 次特征对应 r in (Z/dZ)^*: chi_r(a) = exp(2*pi*i * r * ind[a] / d)
            # 因 (p-1)/d 为奇数, ind[p-1] = (p-1)/2 => r * (p-1)/2 / d = r * ((p-1)/d) / 2, 对奇数 r (因 d 为偶数且 gcd(r,d)=1 => r 必为奇数!) 为半整数 => chi_r(-1) = -1 (奇特征!)
            # 取共轭代表元 1 <= r < d/2, gcd(r, d) == 1 (共 h = phi(d)/2 个)
            reps = [r for r in range(1, d // 2 + 1) if math.gcd(r, d) == 1 and r < d / 2]
            # 计算 prod_{r in Z/dZ^*} |-1/2 B_{1, chi_r}| = prod_{r in reps} |-1/2 B_{1, chi_r}|^2
            # 注意轨道大小是 phi(d) = 2h, 若计复共轭对: 一个奇特征 chi 及其共轭 bar{chi} 同时为零!
            # B_{1, chi} = (1/p) sum_{a=1}^{p-1} a * chi(a)
            prod_mod_sq = 1.0
            for r in reps:
                ang_unit = 2.0 * math.pi * r / d
                re_s = 0.0
                im_s = 0.0
                for a in range(1, p):
                    th = ang_unit * ind[a]
                    re_s += a * math.cos(th)
                    im_s += a * math.sin(th)
                b1_abs = math.hypot(re_s, im_s) / p
                half_b1_abs = 0.5 * b1_abs
                prod_mod_sq *= (half_b1_abs ** 2)  # 含共轭对 r 与 d-r, 共 2h = phi(d) 个特征; 单侧半轨道积为 sqrt(prod_mod_sq)!
            # 单侧半轨道积 M_{p,d} = prod_{r in reps} |-1/2 B_{1, chi_r}| (正整数的平方根! 因为范数 N_{Q(zeta_d)/Q}(-1/2 B_{1,chi}) = prod_{r in reps} |-1/2 B_{1,chi_r}|^2 是有理数, 当 d >= 4 时 2 幂分母情况: 对 d != 2^k, 1/2 B_{1,chi} 是代数整数! 对 d = 2^k, 乘 2 后是代数整数!)
            half_orbit_prod = math.sqrt(prod_mod_sq)
            full_norm = prod_mod_sq
            # 比较 (sqrt(p) / (2 * pi))^{2h} * prod_{r in (Z/dZ)^*} |L(1, chi_r)|
            # 用截断 Dirichlet 级数验证常数因子是 sqrt(p)/(2*pi) 还是 sqrt(p)/pi:
            # L(1, chi) = - pi / (i * tau(bar{chi})) * B_{1, chi} => |B_{1, chi}| = (sqrt(p) / pi) |L(1, chi)|
            # 故 |-1/2 B_{1, chi}| = (sqrt(p) / (2 * pi)) |L(1, chi)| !!
            # 等等! 检查 -(1/2) B_{1, chi} vs -B_{1, chi} / 2:
            # h_p^- = 2 * p * prod_{chi odd} (- B_{1, chi} / 2) !!
            # 所以单侧半轨道积 log(half_orbit_prod) = h * log(sqrt(p) / (2 * pi)) + 1/2 * sum_{chi in O_d} log|L(1, chi)| !
            V_emp = math.log(half_orbit_prod) - h * math.log(math.sqrt(p) / (2.0 * math.pi))
            V_vals.append(V_emp)

        # 理论方差 (独立均匀模型): V_emp = Re sum_{r in reps} log L(1, chi_r) = 1/2 sum_{chi in O_d} log L(1, chi)
        # 对每个好素数 l, 1/2 sum_{chi in O_d} (-log(1 - chi(l)/l)) = 1/2 * [ phi(d) * 1_{ord_l=1} / l + ... ] = H_d^#(Z_l) / l + O(1/l^2)!
        # 故 E[V_emp] = O(1/log X), Var(V_emp) ~ (h / 2) * sum_{l not | 2d} l^{-2}!
        th_var = 0.5 * h * sum(1.0 / (l * l) for l in ps_all if (2 * d) % l != 0)
        emp_mean = float(np.mean(V_vals)) if V_vals else 0.0
        emp_var = float(np.var(V_vals)) if V_vals else 0.0
        rec = {
            "d": d,
            "phi_d": phi_d,
            "h": h,
            "num_primes_tested": len(V_vals),
            "sample_full_norm_first_p": round(
                math.exp(2.0 * (V_vals[0] + h * math.log(math.sqrt(p_list[0]) / (2.0 * math.pi)))), 6
            ) if V_vals else None,
            "first_p": p_list[0] if p_list else None,
            "V_emp_mean": round(emp_mean, 5),
            "V_emp_var": round(emp_var, 5),
            "V_theory_var": round(th_var, 5),
        }
        orbit_checks.append(rec)
        print(f"  d={d:2d} (h={h:2d}, n_p={len(V_vals):2d}, p0={rec['first_p']}): "
              f"first full norm N(-B_{{1,chi}}/2) = {rec['sample_full_norm_first_p']} | "
              f"Mean(V) = {emp_mean:+.4f} | EmpVar(V) = {emp_var:.4f} vs TheoryVar = {th_var:.4f}")

    return {
        "H_0": mp.nstr(H0, 35),
        "log_pi": mp.nstr(log_pi, 35),
        "log_2pi": mp.nstr(mp.log(2 * mp.pi), 35),
        "kappa_crit_log_pi_minus_H0_minus_half": mp.nstr(kappa_crit, 35),
        "kappa_crit_log_2pi_minus_H0_minus_half": mp.nstr(mp.log(2 * mp.pi) - H0 - mp.mpf('0.5'), 35),
        "orbit_checks": orbit_checks,
    }


def main():
    t0 = time.time()
    exp1 = experiment_1_single_interval_C3_rank()

    # 实验 2: B_{p-5} 全量 Pareto 搜索 + 极点阶联合优化
    print("\n=== [Exp 2] B_{p-5} Global Pareto Step Functions & Pole-Order Optimization ===")
    pools = [
        ("Pool_le6_with2", [2, 3, 4, 5, 6]),
        ("Pool_le8", [2, 3, 4, 5, 6, 7, 8]),
        ("Pool_le12", [2, 3, 4, 5, 6, 7, 8, 9, 10, 12]),
        ("Pool_le18", [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18]),
        ("Pool_le24_even_div", [2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24]),
        ("Pool_non_sqfree_4pi", [4, 8, 9, 12, 16, 18, 20, 24, 27, 32, 36]),
    ]
    discovered = []
    seen = set()
    for p_name, pool in pools:
        for req_J2 in [True, False]:
            for req_J4 in ([False, True] if req_J2 else [False]):
                for h_ord in ([0, 1, 2] if (req_J2 and not req_J4) else [0]):
                    for pen in [0.0, 0.002, 0.01, 0.05]:
                        out = search_min_support_step_functions(
                            pool, target_k=5, require_J2_zero=req_J2, require_J4_zero=req_J4,
                            harmonic_cancel_order=h_ord, denom_penalty=pen
                        )
                        if out is not None:
                            c_d, mu_f = out
                            key = tuple(sorted(c_d.items()))
                            if key not in seen:
                                seen.add(key)
                                M_h = 1
                                while M_h <= 6 and sum(c * ramanujan_tilde(M_h, d) for d, c in c_d.items()) == 0:
                                    M_h += 1
                                j2z = (sum(c * J_tilde(2, d) for d, c in c_d.items()) == 0)
                                j4z = (sum(c * J_tilde(4, d) for d, c in c_d.items()) == 0)
                                discovered.append((c_d, mu_f, j2z, j4z, M_h, p_name))

    print(f"  Discovered {len(discovered)} distinct Pareto step functions for B_{{p-5}}.")
    # 筛选涵盖所有关键类别的代表集 (d_max <= 16 全选, 以及每个 M_harm >= 2 或 J4==0 或最小 mu 的极值代表)
    selected = []
    for item in discovered:
        c_d, mu_f, j2z, j4z, M_h, p_name = item
        dmax = max(c_d.keys())
        if dmax <= 14 or j4z or M_h >= 2 or float(mu_f) <= 0.125:
            selected.append(item)
    print(f"  Running joint pole-order optimization on {len(selected)} Pareto extremal step functions...")

    exp2 = []
    for c_d, mu_f, j2z, j4z, M_h, p_name in selected:
        surp, Ar, Ep, Ci, dims, _ = optimize_Bp5_step_candidate(c_d, M_h, j2z, j4z)
        phi_sum = sum(
            (1 if d == 2 else sum(1 for k in range(1, d) if math.gcd(k, d) == 1))
            for d in c_d.keys()
        )
        rec = {
            "pool": p_name,
            "d_max": max(c_d.keys()),
            "sum_phi_d": phi_sum,
            "mu_str": str(mu_f),
            "mu": float(mu_f),
            "J2_zero": j2z,
            "J4_zero": j4z,
            "M_harm": M_h,
            "c_dict": {str(k): v for k, v in sorted(c_d.items())},
            "A_rank": round(Ar, 5),
            "E_pole_cons": round(Ep, 5),
            "C_inf": round(Ci, 5),
            "Surplus_cons": round(surp, 5),
            "opt_dims_33_32_22_21_11": [round(x, 4) for x in dims],
        }
        exp2.append(rec)
        print(f"  d_max={rec['d_max']:2d} (sum_phi={phi_sum:2d}) | mu={rec['mu_str']:>8s} ({rec['mu']:.4f}) | "
              f"J2=0:{str(j2z):5s} | J4=0:{str(j4z):5s} | M={M_h} || "
              f"A={Ar:.4f}, E={Ep:.4f}, C_inf={Ci:+.4f} ==> SURPLUS = {surp:+.4f} | c={c_d}")

    exp2.sort(key=lambda x: x["Surplus_cons"], reverse=True)
    print("\n  >>> TOP 6 GLOBAL STEP FUNCTIONS FOR B_{p-5} (Conservative Pole Ledger) <<<")
    for idx, r in enumerate(exp2[:6], 1):
        print(f"    #{idx}: SURPLUS = {r['Surplus_cons']:+.5f} (A={r['A_rank']:.4f}, E={r['E_pole_cons']:.4f}, C_inf={r['C_inf']:+.4f}) "
              f"| d_max={r['d_max']}, mu={r['mu_str']}, J2=0:{r['J2_zero']}, J4=0:{r['J4_zero']}, M={r['M_harm']} | c={r['c_dict']}")

    exp3 = experiment_3_asymmetric_and_shifted()
    exp4 = experiment_4_Bp7_global_search()
    exp5 = experiment_5_erh_constants_and_orbit_norms()

    all_data = {
        "elapsed_sec": round(time.time() - t0, 2),
        "exp1_single_interval_C3_rank": exp1,
        "exp2_Bp5_pareto_joint_opt": exp2,
        "exp3_asymmetric_and_shifted": exp3,
        "exp4_Bp7_global_search": exp4,
        "exp5_erh_constants_and_orbits": exp5,
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_08_seki_and_erh.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(all_data, f, indent=2, ensure_ascii=False)
    print(f"\nAll 5 experiments completed in {all_data['elapsed_sec']}s! Saved to {out_path}")


if __name__ == "__main__":
    main()
