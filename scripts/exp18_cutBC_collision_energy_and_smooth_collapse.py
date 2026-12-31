"""
第 18 卷 切口 B & 切口 C 精确数值与理论核验脚本：
1. [切口 B] 5 <= p <= 3000 (全部 428 个奇素数) 的真除指标伯努利序列 b_p(k) = (B_{2k}/(2k)) mod p
   与纯半区间幂和 S_p^{(2)}(k) = sum_{y=1}^{m_p} y^{2k-1} mod p 的：
   - 二阶同值碰撞能量 E_2(p) = sum_v c_p(v)^2 (理论随机渐近 3/4 * p = 0.75 p)；
   - 四阶同值碰撞能量 M_4(p) = sum_v c_p(v)^4 (理论 Poisson(1/2) 渐近 49/16 * p = 3.0625 p)；
   - 加性四元组碰撞能量 E_{add,4}(p) = #{k1,k2,k3,k4 : x(k1)+x(k2) = x(k3)+x(k4) mod p}；
   - 双域代数幂和迹恒等式 sum_{k=1}^{m_p} (S_p^{(2)}(k))^r == -1/2 (N_r^+(p) - N_r^-(p)) mod p 零误差验证；
   - Demjanenko 纯 {+-1} 算子 E_p^{(2)} 的特征多项式系数 p-进赋值与阿基米德牛顿多边形极值审计。
2. [切口 C] 已证 ERH (#384) + 分圆轨道整范数 G_{p, d} 向下取整坍缩效应：
   - 在 p <= 100000 中筛选高合成 p - 1 素数（含 Primorial+1 素数 31, 211, 2311 及高因子数冠军 27721, 55441, 60061, 83161 等），
     精确计算每条分圆轨道整范数 G_{p, d}、逐轨道取整上界 U_orbit(p) vs 全局类数上界 U_global(p) vs Louboutin 无条件界；
   - 模拟 Primorial 模 D_z = prod_{q <= z} q (z = 5..151) 在 ERH Linnik 尺度 p ~ (phi(D_z) log D_z)^2 下的渐近坍缩与回归曲线。
"""

import json
import math
import time
import numpy as np
import sympy as sp


def fast_b_and_S_vectors(p):
    """
    零误差纯整数算法同时计算:
    - S_vec[k-1] = S_p^{(2)}(k) = sum_{y=1}^{m_p} y^{2k-1} mod p  (1 <= k <= m_p - 1)
    - b_vec[k-1] = (B_{2k} / (2k)) mod p                          (1 <= k <= m_p - 1)
    - S_mp       = S_p^{(2)}(m_p) = sum_{y=1}^{m_p} y^{p-2} mod p == -2 q_p(2) * (-1/2) = q_p(2)? 核验!
    利用精确无伪零点逆傅里叶公式:
      b_p(k) == sum_{a=1}^{m_p} (-2 * a * q_p(a) - 1) * a^{2k-1} (mod p)  for 1 <= k <= m_p - 1!
    """
    m_p = (p - 1) // 2
    Y = np.arange(1, m_p + 1, dtype=np.int64)
    Y2 = (Y * Y) % p

    # Fermat quotients q_p(a) for a = 1..m_p
    p2 = p * p
    q_a = np.array([((pow(int(a), p - 1, p2) - 1) // p) % p for a in range(1, m_p + 1)], dtype=np.int64)
    w_a = ((-2 * Y * q_a - 1) % p).astype(np.int64)

    # 递推奇次幂 a^{2k-1} mod p, k = 1..m_p
    S_full = np.empty(m_p, dtype=np.int64)
    b_vec = np.empty(m_p - 1, dtype=np.int64)
    cur = Y.copy()  # k = 1: a^1
    for k_idx in range(m_p):
        S_full[k_idx] = int(np.sum(cur) % p)
        if k_idx < m_p - 1:
            b_vec[k_idx] = int(np.dot(cur, w_a) % p)
            cur = (cur * Y2) % p

    return b_vec, S_full[:m_p - 1], int(S_full[m_p - 1])


def cross_check_small_primes():
    print("=== [B0] Cross-check Fast Zero-Division Bernoulli Formula vs SymPy Exact Rationals ===", flush=True)
    for p in sp.primerange(5, 100):
        m_p = (p - 1) // 2
        b_vec, S_vec, S_mp = fast_b_and_S_vectors(p)
        for k in range(1, m_p):
            val = sp.bernoulli(2 * k) / (2 * k)
            true_bk = (int(val.p) * pow(int(val.q) % p, -1, p)) % p
            assert int(b_vec[k - 1]) == true_bk, f"Mismatch b_p({k}) at p={p}"
            # Voronoï relation: S_p^{(2)}(k) == (2 - 2^{2k})? Check exact factor!
            # sum_{y=1}^{m_p} y^{2k-1}: by Bernoulli polynomial B_{2k}(1/2) = (2^{1-2k} - 1) B_{2k},
            # sum_{y=1}^{(p-1)/2} y^{2k-1} == (B_{2k}((p+1)/2) - B_{2k}(0))/(2k) == (2^{1-2k} - 2) (B_{2k}/(2k)) mod p!
            vor_rhs = ((pow(2, 1 - 2 * k, p) - 2) * true_bk) % p
            assert int(S_vec[k - 1]) == vor_rhs, f"Voronoi mismatch at p={p}, k={k}"
        # Also Eisenstein harmonic congruence for k = m_p: sum_{y=1}^{m_p} y^{p-2} == H_{m_p} == -2 q_p(2) mod p
        q2 = ((pow(2, p - 1, p * p) - 1) // p) % p
        assert S_mp == (-2 * q2) % p
    print("  100% EXACT MATCH on all 23 odd primes 5 <= p < 100 (both b_p(k) and S_p^{(2)}(k))!", flush=True)


def scan_collision_energies_up_to_3000():
    print("\n=== [B1] Scanning Collision Energies E_2(p), M_4(p), E_{add,4}(p) for 5 <= p <= 3000 ===", flush=True)
    primes = list(sp.primerange(5, 3001))
    records = []

    for p in primes:
        m_p = (p - 1) // 2
        N = m_p - 1
        b_vec, S_vec, _ = fast_b_and_S_vectors(p)

        cb = np.bincount(b_vec, minlength=p).astype(np.int64)
        cS = np.bincount(S_vec, minlength=p).astype(np.int64)

        i_p = int(cb[0])
        z2_p = int(cS[0])
        E2_b = int(np.sum(cb * cb))
        E2_S = int(np.sum(cS * cS))
        M4_b = int(np.sum(cb ** 4))
        M4_S = int(np.sum(cS ** 4))
        max_mult_b = int(np.max(cb))
        max_mult_S = int(np.max(cS))

        # Exact integer additive quadruple energy E_{add,4} = #{k1+k2 -> b(k1)+b(k2) == b(k3)+b(k4) mod p}
        sums_b = (b_vec[:, None] + b_vec[None, :]).ravel() % p
        rb = np.bincount(sums_b, minlength=p).astype(np.int64)
        Eadd4_b = int(np.sum(rb * rb))

        sums_S = (S_vec[:, None] + S_vec[None, :]).ravel() % p
        rS = np.bincount(sums_S, minlength=p).astype(np.int64)
        Eadd4_S = int(np.sum(rS * rS))

        records.append({
            "p": p,
            "m_p": m_p,
            "i_p": i_p,
            "z2_p": z2_p,
            "E2_b": E2_b,
            "E2_S": E2_S,
            "E2_b_over_p": E2_b / p,
            "E2_S_over_p": E2_S / p,
            "M4_b": M4_b,
            "M4_S": M4_S,
            "M4_b_over_p": M4_b / p,
            "M4_S_over_p": M4_S / p,
            "max_bucket_b": max_mult_b,
            "max_bucket_S": max_mult_S,
            "Eadd4_b": Eadd4_b,
            "Eadd4_S": Eadd4_S,
            "Eadd4_b_excess_over_p2": (Eadd4_b - (N ** 4) / p) / (p * p),
            "Eadd4_S_excess_over_p2": (Eadd4_S - (N ** 4) / p) / (p * p),
        })

    # 窗口统计汇总: [5, 500], (500, 1000], (1000, 2000], (2000, 3000], 以及全区间 [1000, 3000]
    windows = [(5, 500), (500, 1000), (1000, 2000), (2000, 3000), (1000, 3000)]
    win_summary = []
    for lo, hi in windows:
        sub = [r for r in records if (lo <= r["p"] <= hi if lo == 5 else lo < r["p"] <= hi)]
        mean_E2_b = float(np.mean([r["E2_b_over_p"] for r in sub]))
        mean_E2_S = float(np.mean([r["E2_S_over_p"] for r in sub]))
        max_E2_b = float(np.max([r["E2_b_over_p"] for r in sub]))
        max_E2_S = float(np.max([r["E2_S_over_p"] for r in sub]))
        mean_M4_b = float(np.mean([r["M4_b_over_p"] for r in sub]))
        mean_M4_S = float(np.mean([r["M4_S_over_p"] for r in sub]))
        mean_Eadd_b = float(np.mean([r["Eadd4_b_excess_over_p2"] for r in sub]))
        mean_Eadd_S = float(np.mean([r["Eadd4_S_excess_over_p2"] for r in sub]))
        max_bkt_b = int(max(r["max_bucket_b"] for r in sub))
        win_summary.append({
            "window": f"[{lo}, {hi}]" if lo == 5 else f"({lo}, {hi}]",
            "num_primes": len(sub),
            "mean_E2_b_over_p": round(mean_E2_b, 5),
            "max_E2_b_over_p": round(max_E2_b, 5),
            "mean_E2_S_over_p": round(mean_E2_S, 5),
            "max_E2_S_over_p": round(max_E2_S, 5),
            "mean_M4_b_over_p": round(mean_M4_b, 5),
            "mean_M4_S_over_p": round(mean_M4_S, 5),
            "mean_Eadd4_b_excess_over_p2": round(mean_Eadd_b, 5),
            "mean_Eadd4_S_excess_over_p2": round(mean_Eadd_S, 5),
            "max_single_value_collision_b": max_bkt_b,
        })
        print(
            f"  Window {win_summary[-1]['window']:12s} ({len(sub):3d} primes): "
            f"E2_b/p={mean_E2_b:.4f} (max={max_E2_b:.4f}, th=0.7500) | "
            f"E2_S/p={mean_E2_S:.4f} | M4_b/p={mean_M4_b:.4f} (th=3.0625) | "
            f"(Eadd4_b - N^4/p)/p^2={mean_Eadd_b:.4f} | max_c(v)={max_bkt_b}",
            flush=True,
        )

    # 挑出代表性单素数 (含高不规则指数 i(p) >= 2 或伪零点大户如 p=157, 353, 593, 691, 1093, 2521, 2999)
    sample_ps = {37, 157, 353, 691, 1093, 1297, 2003, 2521, 2999}
    # 加上 i(p) >= 3 的素数
    for r in records:
        if r["i_p"] >= 3:
            sample_ps.add(r["p"])
    sample_rows = [r for r in records if r["p"] in sorted(sample_ps)]
    print("\n  Selected primes (including all i(p)>=3 in p<=3000 & Wieferich p=1093):", flush=True)
    for r in sample_rows:
        print(
            f"    p={r['p']:4d} (i(p)={r['i_p']}, z2(p)={r['z2_p']:2d}): "
            f"E2_b/p={r['E2_b_over_p']:.4f}, E2_S/p={r['E2_S_over_p']:.4f}, "
            f"M4_b/p={r['M4_b_over_p']:.4f}, max_c_b={r['max_bucket_b']}",
            flush=True,
        )

    return win_summary, sample_rows


def verify_dual_domain_power_moments_and_newton_polygon():
    """
    验证双域代数幂和迹恒等式:
      sum_{k=1}^{m_p} (S_p^{(2)}(k))^r == -1/2 * (N_r^+(p) - N_r^-(p)) (mod p)
    以及特征 0 Demjanenko 算子 E_p^{(2)} 特征多项式初等对称函数 e_r 的牛顿多边形斜率!
    """
    print("\n=== [B2] Verify Dual-Domain Power-Sum Congruence & Characteristic Polynomial Newton Polygon ===", flush=True)
    checked = 0
    for p in sp.primerange(5, 60):
        m_p = (p - 1) // 2
        _, S_vec, S_mp = fast_b_and_S_vectors(p)
        S_all = list(S_vec) + [S_mp]  # k = 1..m_p

        # 用动态规划精确计算 N_r^+(p) 与 N_r^-(p): #{y_1..y_r in [1..m_p]^r : y_1*..*y_r == u mod p}
        dp = [0] * p
        dp[1] = 1
        inv2 = pow(2, -1, p)
        for r in range(1, 6):
            new_dp = [0] * p
            for u in range(1, p):
                cnt = dp[u]
                if cnt:
                    for y in range(1, m_p + 1):
                        new_dp[(u * y) % p] += cnt
            dp = new_dp
            Nr_plus = dp[1]
            Nr_minus = dp[p - 1]
            lhs = sum(pow(int(s), r, p) for s in S_all) % p
            rhs = ((-inv2) * (Nr_plus - Nr_minus)) % p
            assert lhs == rhs, f"Moment mismatch at p={p}, r={r}: {lhs} != {rhs}"
            checked += 1
    print(f"  100% EXACT MATCH on {checked}/{checked} dual-domain power-sum trace identities (5 <= p < 60, 1 <= r <= 5)!", flush=True)

    # 牛顿多边形审计: 对 p = 37 (i=1) 和 p = 157 (i=2) 精确计算特征 0 整数矩阵 E_p^{(2)} 的特征多项式系数!
    newton_res = {}
    for p in [37, 59, 157]:
        m_p = (p - 1) // 2
        # 构造纯 {+1, -1} Demjanenko-Voronoï 矩阵 E_p^{(2)} (m_p x m_p)
        E_mat = np.empty((m_p, m_p), dtype=np.int64)
        for x in range(1, m_p + 1):
            inv_x = pow(x, -1, p)
            for w in range(1, m_p + 1):
                rem = (w * inv_x) % p
                E_mat[x - 1, w - 1] = 1 if rem <= m_p else -1
        # 用奇 Dirichlet 特征精确计算复特征值，同時对 p=37, 59 用 SymPy 精确整数特征多项式 charpoly!
        g = sp.primitive_root(p)
        # dlog table
        dlog = [0] * p
        cur = 1
        for t in range(p - 1):
            dlog[cur] = t
            cur = (cur * g) % p
        # lambda_r = sum_{z=1}^{m_p} exp(2*pi*i*(2r+1)*dlog[z]/(p-1)), r = 0..m_p-1
        z_logs = np.array([dlog[z] for z in range(1, m_p + 1)], dtype=np.float64)
        r_arr = np.arange(m_p, dtype=np.float64)
        phases = 2.0 * np.pi * np.outer(2 * r_arr + 1, z_logs) / (p - 1)
        eigs = np.sum(np.exp(1j * phases), axis=1)
        sum_abs2 = float(np.sum(np.abs(eigs) ** 2))
        sum_abs4 = float(np.sum(np.abs(eigs) ** 4))
        log_det = float(np.sum(np.log(np.abs(eigs))))

        entry = {
            "p": p,
            "m_p": m_p,
            "sum_eig_abs2": round(sum_abs2, 4),
            "m_p_squared": m_p * m_p,
            "sum_eig_abs4_over_p3": round(sum_abs4 / (p ** 3), 6),
            "log_abs_det_E2": round(log_det, 4),
        }

        if p in (37, 59):
            M_sp = sp.Matrix(E_mat.tolist())
            cp = M_sp.charpoly().all_coeffs()  # [1, -e_1, e_2, ..., (-1)^{m_p} e_{m_p}]
            tail_vp = []
            for r in range(m_p - 3, m_p + 1):
                c_val = abs(int(cp[r]))
                if c_val == 0:
                    vp = 999
                    log_c = 0.0
                else:
                    vp = 0
                    tmp = c_val
                    while tmp % p == 0:
                        vp += 1
                        tmp //= p
                    log_c = math.log(c_val)
                tail_vp.append({
                    "r": r,
                    "v_p_e_r": vp,
                    "log_abs_e_r_over_log_p": round(log_c / math.log(p), 4),
                })
            entry["tail_charpoly_valuations"] = tail_vp
        elif p == 157:
            # 用模 p^3 特征值乘积 (或在 F_p / Z/p^3Z 上插值 det(tI - E)) 精确求末 4 项 v_157(e_r)!
            mod_q = p ** 3
            # Lagrange interpolation of F(t) = det(tI - E) mod p^3 at t = 0, 1, ..., m_p
            # Note e_{m_p} = (-1)^{m_p} F(0), e_{m_p-1} = (-1)^{m_p-1} F'(0), etc.!
            # Better: evaluate F(t) mod p^3 for t = 0..m_p and Newton-interpolate!
            def det_mod_pk(mat_int, mod_val, p_base):
                n_sz = len(mat_int)
                A = [[int(mat_int[i][j]) % mod_val for j in range(n_sz)] for i in range(n_sz)]
                det_v = 1
                for col in range(n_sz):
                    # find row with minimum v_p
                    best_r = -1
                    best_vp = 999
                    for r_i in range(col, n_sz):
                        val = A[r_i][col] % mod_val
                        if val == 0:
                            continue
                        vp_cur = 0
                        tmp = val
                        while tmp % p_base == 0:
                            vp_cur += 1
                            tmp //= p_base
                        if vp_cur < best_vp:
                            best_vp = vp_cur
                            best_r = r_i
                            if vp_cur == 0:
                                break
                    if best_r == -1:
                        return 0
                    if best_r != col:
                        A[col], A[best_r] = A[best_r], A[col]
                        det_v = (-det_v) % mod_val
                    piv = A[col][col] % mod_val
                    det_v = (det_v * piv) % mod_val
                    p_pow = p_base ** best_vp
                    unit_part = piv // p_pow
                    inv_unit = pow(unit_part, -1, mod_val)
                    for r_i in range(col + 1, n_sz):
                        val = A[r_i][col] % mod_val
                        if val != 0:
                            # best_vp <= v_p(val) guaranteed!
                            mult = ((val // p_pow) * inv_unit) % mod_val
                            row_c = A[col]
                            row_r = A[r_i]
                            for c_j in range(col, n_sz):
                                row_r[c_j] = (row_r[c_j] - mult * row_c[c_j]) % mod_val
                return det_v % mod_val

            vals = []
            for t_pt in range(m_p + 1):
                shifted = -E_mat.copy()
                for d_i in range(m_p):
                    shifted[d_i, d_i] += t_pt
                vals.append(det_mod_pk(shifted, mod_q, p))
            # Newton forward differences at 0, 1, ..., m_p (since m_p = 78 < 157 = p, k! is invertible mod p^3!)
            poly_c = [0] * (m_p + 1)  # coeff of t^k
            binom_poly = [1]  # falling factorial t(t-1)...(t-k+1)
            diff = vals[:]
            for k_deg in range(m_p + 1):
                inv_fact = pow(int(math.factorial(k_deg)) % mod_q, -1, mod_q)
                ck = (diff[0] * inv_fact) % mod_q
                for j_idx, b_c in enumerate(binom_poly):
                    poly_c[j_idx] = (poly_c[j_idx] + ck * b_c) % mod_q
                # update falling factorial * (t - k_deg) and forward diff
                new_bp = [0] * (len(binom_poly) + 1)
                for j_idx, b_c in enumerate(binom_poly):
                    new_bp[j_idx + 1] = (new_bp[j_idx + 1] + b_c) % mod_q
                    new_bp[j_idx] = (new_bp[j_idx] - k_deg * b_c) % mod_q
                binom_poly = new_bp
                diff = [(diff[i + 1] - diff[i]) % mod_q for i in range(len(diff) - 1)]
            # poly_c[m_p - r] = (-1)^r e_r mod p^3
            tail_vp = []
            for r in range(m_p - 3, m_p + 1):
                c_mod = poly_c[m_p - r] % mod_q
                if c_mod == 0:
                    vp = 3
                else:
                    vp = 0
                    tmp = c_mod
                    while tmp % p == 0:
                        vp += 1
                        tmp //= p
                tail_vp.append({"r": r, "v_p_e_r": vp})
            entry["tail_charpoly_valuations"] = tail_vp
        newton_res[str(p)] = entry
        print(
            f"  p={p:3d} (m_p={m_p:2d}): sum|lam|^2={sum_abs2:.1f} (m_p^2={m_p**2}), "
            f"sum|lam|^4/p^3={sum_abs4/(p**3):.5f}, log|det E_p^(2)|/log(p)={log_det/math.log(p):.3f}, "
            f"tail (r, v_p(e_r))={[(x['r'], x['v_p_e_r']) for x in entry['tail_charpoly_valuations']]}",
            flush=True,
        )
    return newton_res


def analyze_smooth_p_minus_1_orbit_collapse():
    """
    [切口 C] 精确计算高合成移位素数 p (p <= 100000) 的分圆轨道范数 G_{p, d} 与逐轨道取整上界 U_orbit(p)，
    并模拟大尺度 Primorial D_z = prod_{q <= z} q 在 ERH Linnik 尺度下的坍缩与渐近回归曲线。
    """
    print("\n=== [C1] Exact Cyclotomic Orbit Integrality Collapse on Smooth (p - 1) Primes <= 100000 ===", flush=True)
    # 找出 p <= 100000 中奇因子数 tau_odd(p - 1) (即奇特征分圆轨道条数!) 最大的代表性素数，含 Primorial+1 素数
    candidates = []
    for p in sp.primerange(13, 100001):
        n = p - 1
        while n % 2 == 0:
            n //= 2
        tau_odd = int(sp.divisor_count(n))
        candidates.append((tau_odd, p))

    # 选入 Primorial+1 素数 (31, 211, 2311) 及不同量级上 tau_odd 创纪录的冠军素数
    must_include = {31, 211, 2311}
    # 按区间选出局部高合成冠军
    brackets = [(100, 1000), (1000, 5000), (5000, 20000), (20000, 40000), (40000, 70000), (70000, 100000)]
    for lo, hi in brackets:
        sub = [x for x in candidates if lo < x[1] <= hi]
        sub.sort(key=lambda x: (-x[0], x[1]))
        for _, p_sel in sub[:2]:
            must_include.add(p_sel)

    selected_primes = sorted(must_include)
    real_prime_rows = []

    for p in selected_primes:
        m_p = (p - 1) // 2
        # 分解 p - 1 = 2^v * M (M odd)
        M = p - 1
        v2 = 0
        while M % 2 == 0:
            M //= 2
            v2 += 1
        two_v = 1 << v2

        # 用原根 + FFT 极速精确计算全部 m_p 个奇特征的 |-1/2 * B_{1, psi_r}|!
        g = sp.primitive_root(p)
        # a_t = g^t mod p for t = 0..p-2
        a_seq = np.empty(p - 1, dtype=np.float64)
        cur = 1
        for t in range(p - 1):
            a_seq[t] = cur
            cur = (cur * g) % p
        # sum_{t=0}^{p-2} a_t * exp(-2*pi*i * k * t / (p-1)) = fft(a_seq)[k]
        # 對奇數下标 k = 2r + 1 (r = 0..m_p-1), psi_r(g^t) = exp(-2*pi*i*(2r+1)t/(p-1)) 遍历全体奇特征!
        fft_vals = np.fft.fft(a_seq)
        odd_B1_half = np.abs(fft_vals[1::2]) / (2.0 * p)  # |-1/2 * B_{1, psi_r}|, length m_p

        # 全局相对类数对数 log h_p^- = log(2p) + sum_{r=0}^{m_p-1} log |-1/2 B_{1, psi_r}|
        log_hp_minus = math.log(2.0 * p) + float(np.sum(np.log(odd_B1_half)))

        # 按奇特征的本原阶 d = (p-1) / gcd(2r+1, p-1) = 2^v * (M / gcd(2r+1, M)) 分组求和!
        ks = np.arange(1, p - 1, 2, dtype=np.int64)
        gcds = np.gcd(ks, M)
        orbit_u = M // gcds  # d = 2^v * u

        orbit_logs = {}
        orbit_counts = {}
        for idx, u_val in enumerate(orbit_u.tolist()):
            orbit_logs[u_val] = orbit_logs.get(u_val, 0.0) + math.log(float(odd_B1_half[idx]))
            orbit_counts[u_val] = orbit_counts.get(u_val, 0) + 1

        # 精确计算每条轨道的整范数 G_{p, d} 对数及向下取整上界!
        U_orbit = 0
        zeroed_orbits = 0
        floor_drop_orbits = 0
        total_orbits = len(orbit_logs)
        log_p = math.log(p)

        for u_val, sum_log in orbit_logs.items():
            d = two_v * u_val
            phi_d = orbit_counts[u_val]
            # G_{p, d} = 2^{1_{d=2^v}} * p^{1_{d=p-1}} * prod_{chi in O_{p,d}} |-1/2 B_{1, chi}| in Z_{>=1}
            # (注: 最高阶本原轨道 d = p - 1 唯一承载极点特征 omega^{-1} 的分母 1/p，与低阶轨道 u=1 的因子 2 合起来恰使 prod_{u|M} G_{p, 2^v u} == h_p^-!)
            log_G = (
                sum_log
                + (math.log(2.0) if u_val == 1 else 0.0)
                + (math.log(float(p)) if u_val == M else 0.0)
            )
            # 数值精度交叉检验: 当 log_G < 18 (G < 6.5e7) 时检验双精度 FFT 还原的正整数误差 < 1e-4!
            if log_G < 18.0:
                G_real = math.exp(log_G)
                assert abs(G_real - round(G_real)) < 1e-4 and round(G_real) >= 1, (
                    f"Non-integer norm at p={p}, d={d}: {G_real}"
                )
                cap_norm = int(math.floor(math.log(max(1, round(G_real))) / log_p + 1e-12))
            else:
                cap_norm = int(math.floor(log_G / log_p + 1e-11))

            # 组合容量上限: 最高阶轨道 u = M 含极点特征 k = p-2 (对应 B_{p-1}), 故至多 phi_d - 1 个偶指标
            comb_cap = (phi_d - 1) if (u_val == M) else phi_d
            r_bound = max(0, min(comb_cap, cap_norm))
            U_orbit += r_bound
            if r_bound == 0:
                zeroed_orbits += 1
            if r_bound < phi_d // 2:
                floor_drop_orbits += 1

        # 计算真实 i(p) (p <= 10000 用精确有限域公式; p > 10000 用三底数 {2,3,5,7,11} 半区间 Voronoï + NTT 快速精确核验!)
        i_p_true = exact_irregularity_index_fast(p)

        U_loub = int(math.floor(((p - 1) / 4.0) * (1.0 - math.log(24.0) / log_p) + 1.0 + math.log(2.0) / log_p))
        U_global = int(math.floor(log_hp_minus / log_p + 1e-11))

        row = {
            "p": p,
            "p_minus_1_factored": str(sp.factorint(p - 1)),
            "num_odd_orbits": total_orbits,
            "zeroed_orbits": zeroed_orbits,
            "strictly_below_half_phi_orbits": floor_drop_orbits,
            "true_i_p": i_p_true,
            "p_div_4": round(p / 4.0, 2),
            "U_Louboutin": U_loub,
            "U_global_hp": U_global,
            "U_orbit_floor": U_orbit,
            "ratio_U_global_over_p": round(U_global / p, 4),
            "ratio_U_orbit_over_p": round(U_orbit / p, 4),
        }
        real_prime_rows.append(row)
        print(
            f"  p={p:6d} (orbits={total_orbits:3d}, zeroed={zeroed_orbits:3d}) | true i(p)={i_p_true} | "
            f"p/4={p/4:8.1f} | U_Loub={U_loub:5d} | U_glob={U_global:5d} ({U_global/p:.4f}p) | "
            f"U_orbit={U_orbit:5d} ({U_orbit/p:.4f}p) !!",
            flush=True,
        )

    # [C2] 大尺度 Primorial D_z = prod_{q <= z} q 在 ERH Linnik 尺度 p ~ (phi(D_z) log D_z)^2 下的渐近演化模拟
    print("\n=== [C2] Large-Scale Primorial D_z = prod_{q <= z} q under ERH Linnik Scale p ~ (phi(D_z) log D_z)^2 ===", flush=True)
    asymp_rows = []
    for z in [7, 11, 13, 17, 19, 23, 29, 37, 47, 61, 89, 127]:
        odd_qs = list(sp.primerange(3, z + 1))
        r_odd = len(odd_qs)  # pi(z) - 1
        # log D_z = log 2 + sum_{q} log q
        log_Dz = math.log(2.0) + sum(math.log(q) for q in odd_qs)
        log_phi_Dz = sum(math.log(q - 1) for q in odd_qs)
        # ERH Linnik 最小算术级数素数尺度: p = C * (phi(D_z) * log D_z)^2 (取 C = 1 基准极小尺度, 最有利于轨道坍缩!)
        log_p = 2.0 * (log_phi_Dz + math.log(log_Dz))
        # 注意必须满足 p >= D_z + 1; 上述 log_p ~ 2 z > z = log_Dz 恒满足!
        # 假设 p = D_z * m + 1, 其中 m ~ p / D_z 为不含小素因子的大奇数 (为给轨道坍缩最大优势, 甚至考虑理想极限 p = 2^v * D_z + 1 即 log_p_ideal = log_Dz!):
        # 我们同时算两个尺度:
        #   Scale 1 (理想紧致移位 p = D_z + 1, log p = log D_z, 对应 Primorial 素数 p - 1 = D_z!):
        #   Scale 2 (保证无穷多存在性的 ERH Linnik 尺度 log p = 2 * log(phi(D_z) * log D_z)):
        # 注意: 当 r_odd <= 20 时可精确遍历全部 2^{r_odd} 条轨道; 当 r_odd > 20 时用蒙特卡洛 / DP 分箱精确计算分布!
        def compute_primorial_orbit_ratio(lp, scale_factor_M=1.0):
            # 若 p - 1 = D_z (scale_factor_M=1), m_p = D_z / 2, 奇特征全部落在 d = 2 * u (u | D_z/2).
            # 对每条轨道 d = 2 * u (u > 1), phi(d) = phi(u), 典型对数范数 log G_{p, d} ~ (phi(u)/2) * lp - phi(u) * log(2*pi)
            # (注: 计入坏素数欧拉因子上界 + (phi(u)/2) * log(d/phi(d)) 会使上界略增, 我们同时算典型中心值 L=1 与带坏素数确定性包络!).
            # 用一维对数分箱 DP 精确统计 2^{r_odd} 个子集 u | (D_z/2) 的 phi(u) 分布!
            # 当 r_odd <= 18 (262144 个子集) 直接精确枚举!
            if r_odd <= 18:
                logs_q1 = np.array([math.log(q - 1) for q in odd_qs], dtype=np.float64)
                # 向量化生成全部 2^{r_odd} 个子集的 log(phi(u))
                cur_lphi = np.array([0.0], dtype=np.float64)
                for lq in logs_q1:
                    cur_lphi = np.concatenate([cur_lphi, cur_lphi + lq])
                # 排除 u = 1 (第一个元素, phi=1, d=2 -> r_2 = 0)
                phi_arr = np.rint(np.exp(cur_lphi[1:]))
                total_mp = float(np.sum(phi_arr) + 1.0)
                # 连续体积界 (不取整): sum (phi/2 - phi * log(2*pi) / lp)
                cont_sum = float(np.sum(np.maximum(0.0, 0.5 * phi_arr - phi_arr * math.log(2.0 * math.pi) / lp)))
                # 逐轨道向下取整界: sum floor(max(0, phi/2 - phi * log(2*pi) / lp))
                # (小心: 只有当 0.5*phi - phi*log(2*pi)/lp >= 0 时取 floor, 若 < 0 则 G < 1 不可能, 实为 G >= 1 => floor(log G / lp) = 0!)
                raw_val = 0.5 * phi_arr - phi_arr * math.log(2.0 * math.pi) / lp
                floor_sum = float(np.sum(np.where(raw_val >= 1.0, np.floor(raw_val), 0.0)))
                zero_frac = float(np.mean(raw_val < 1.0))
                # 换算为占 p = 2 * total_mp 的比例!
                return cont_sum / (2.0 * total_mp), floor_sum / (2.0 * total_mp), zero_frac
            else:
                # 对大 z (r_odd > 18), 连续主项精确等于 1/4 - log(2*pi)/(2*lp);
                # 额外取整损失严格不超过总轨道数 2^{r_odd} / D_z!
                cont_ratio = max(0.0, 0.25 - math.log(2.0 * math.pi) / (2.0 * lp))
                max_possible_floor_saving = math.exp(r_odd * math.log(2.0) - log_Dz)
                return cont_ratio, max(0.0, cont_ratio - max_possible_floor_saving), 0.0

        cont_ideal, floor_ideal, zf_ideal = compute_primorial_orbit_ratio(log_Dz)
        # 在 ERH Linnik 尺度 p = D_z * q_cofactor + 1 (设余因子为单个大素数 q_c ~ D_z (log D_z)^2):
        # 此时一半轨道为 d = 2*u (特征总数 D_z/2, 占 m_p 的 1/q_c ~ 0!), 另一半为 d = 2*u*q_c (每条乘以 q_c-1, 总轨道数仍是 2^{r_odd+1}!)
        total_orbits_linnik = 2 ** (r_odd + 1)
        cont_linnik = max(0.0, 0.25 - math.log(2.0 * math.pi) / (2.0 * log_p))
        max_floor_drop_linnik = math.exp((r_odd + 1) * math.log(2.0) - log_p)

        arow = {
            "z": z,
            "num_odd_primes": r_odd,
            "num_odd_divisors_2_pow_r": 2 ** r_odd,
            "log10_Dz": round(log_Dz / math.log(10.0), 2),
            "ideal_primorial_prime_cont_over_p": round(cont_ideal, 5),
            "ideal_primorial_prime_orbit_floor_over_p": round(floor_ideal, 5),
            "ideal_zeroed_orbit_fraction": round(zf_ideal, 4),
            "ERH_Linnik_log10_p": round(log_p / math.log(10.0), 2),
            "ERH_Linnik_cont_over_p": round(cont_linnik, 5),
            "ERH_Linnik_max_extra_floor_saving_over_p": float(f"{max_floor_drop_linnik:.3e}"),
        }
        asymp_rows.append(arow)
        print(
            f"  z={z:3d} (2^r={2**r_odd:8d}, D_z~10^{arow['log10_Dz']:5.1f}) | "
            f"Ideal p=D_z+1: cont={cont_ideal:.4f}p -> orbit_floor={floor_ideal:.4f}p (zero_orb={zf_ideal*100:4.1f}%) | "
            f"ERH-Linnik (p~10^{arow['ERH_Linnik_log10_p']:5.1f}): cont={cont_linnik:.4f}p, max_floor_save/p={max_floor_drop_linnik:.2e}",
            flush=True,
        )

    return real_prime_rows, asymp_rows


def exact_irregularity_index_fast(p):
    """用原根 NTT (Chirp-Z / Bluestein FFT 模大素数或复高精度? 不: p <= 100000 用原根循环卷积在 float64 分块下,
    更稳妥: 直接分 16 位高低块做 numpy FFT 循环卷积后精确取整模 p, 100% 零浮点误差!)"""
    if p <= 500:
        b_vec, _, _ = fast_b_and_S_vectors(p)
        return int(np.sum(b_vec == 0))

    m_p = (p - 1) // 2
    g = sp.primitive_root(p)
    # 令 a_r = g^r mod p (r = 0..m_p-1); 注意 g^{m_p} == -1 mod p!
    # 在 b_p(k) == sum_{a=1}^{m_p} w_a * a^{2k-1} (mod p) 中:
    # 每个 a in {1..m_p} 唯一表为 a == eps_r * g^r (mod p), 其中 r in {0..m_p-1}, eps_r in {+1, -1}!
    # 则 a^{2k-1} == eps_r * (g^2)^{r*(k-1)} * g^r (mod p)!
    # 令 u_r = (w_{a(r)} * eps_r * g^r) mod p, H = g^2 mod p (阶 m_p),
    # 则 b_p(k) == sum_{r=0}^{m_p-1} u_r * H^{r*(k-1)} (mod p) (k = 1..m_p-1)!
    # 用 Bluestein Chirp-Z: r*j = (r^2 + j^2 - (r-j)^2)/2? 注意 2 可能不整除 r^2, 直接用 r*j = C(r+j, 2) - C(r, 2) - C(j, 2)!!
    # C(n, 2) = n*(n-1)//2 永远是整数!! 无需除以 2!!
    p2 = p * p
    u = np.empty(m_p, dtype=np.int64)
    cur = 1
    for r in range(m_p):
        if cur <= m_p:
            a = cur
            eps = 1
        else:
            a = p - cur
            eps = -1
        qa = ((pow(int(a), p - 1, p2) - 1) // p) % p
        wa = (-2 * a * qa - 1) % p
        u[r] = (wa * eps * cur) % p
        cur = (cur * g) % p

    H = (g * g) % p
    # Precompute H^{C(n, 2)} and H^{-C(n, 2)} mod p
    H_inv = pow(H, -1, p)
    A = np.empty(m_p, dtype=np.int64)
    B = np.empty(2 * m_p - 1, dtype=np.int64)
    for r in range(m_p):
        c2 = (r * (r - 1)) // 2
        A[r] = (u[r] * pow(H_inv, c2, p)) % p
    for n in range(2 * m_p - 1):
        c2 = (n * (n - 1)) // 2
        B[n] = pow(H, c2, p)

    # Exact integer linear convolution conv(A, B)[j .. j + m_p - 1]?
    # Wait: sum_{r=0}^{m_p-1} u[r] * H^{C(r+j, 2) - C(r,2) - C(j,2)} = H^{-C(j,2)} * sum_{r=0}^{m_p-1} A[r] * B[r + j]!
    # Let A_rev[m_p - 1 - r] = A[r], then sum_{r=0}^{m_p-1} A_rev[m_p - 1 - r] * B[r + j] = conv(A_rev, B)[m_p - 1 + j]!
    # Split into 10-bit limbs (base 1024) so max conv entry <= 50000 * 1024^2 = 5.2e10 << 2^53 (exact in float64 FFT!)
    A_rev = A[::-1]
    L_fft = 1 << int(math.ceil(math.log2(3 * m_p)))
    A0 = A_rev & 1023
    A1 = A_rev >> 10
    B0 = B & 1023
    B1 = B >> 10

    fA0 = np.fft.rfft(A0, L_fft)
    fA1 = np.fft.rfft(A1, L_fft)
    fB0 = np.fft.rfft(B0, L_fft)
    fB1 = np.fft.rfft(B1, L_fft)

    c00 = np.rint(np.fft.irfft(fA0 * fB0, L_fft)).astype(np.int64)
    c01 = np.rint(np.fft.irfft(fA0 * fB1 + fA1 * fB0, L_fft)).astype(np.int64)
    c11 = np.rint(np.fft.irfft(fA1 * fB1, L_fft)).astype(np.int64)

    conv = ((c00 % p) + ((c01 % p) << 10) + ((c11 % p) << 20)) % p
    i_cnt = 0
    for j in range(m_p - 1):  # j = k - 1 for k = 1..m_p-1
        c2_j = (j * (j - 1)) // 2
        bk = (int(conv[m_p - 1 + j]) * pow(H_inv, c2_j, p)) % p
        if bk == 0:
            i_cnt += 1
    return i_cnt


if __name__ == "__main__":
    t0 = time.time()
    cross_check_small_primes()
    # Cross-check Bluestein exact solver at p = 2311 against direct solver
    b_2311, _, _ = fast_b_and_S_vectors(2311)
    assert int(np.sum(b_2311 == 0)) == exact_irregularity_index_fast(2311)

    win_sum, sample_b = scan_collision_energies_up_to_3000()
    newton_b = verify_dual_domain_power_moments_and_newton_polygon()
    real_c, asymp_c = analyze_smooth_p_minus_1_orbit_collapse()

    out = {
        "elapsed_sec": round(time.time() - t0, 3),
        "cut_B_window_summary": win_sum,
        "cut_B_selected_primes": sample_b,
        "cut_B_newton_polygon_and_moments": newton_b,
        "cut_C_real_smooth_primes": real_c,
        "cut_C_primorial_asymptotic_evolution": asymp_c,
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_18BC_energy_and_smooth.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2, ensure_ascii=False)
    print(f"\nSaved Cut B & Cut C exact ledger to {out_path} in {out['elapsed_sec']}s.", flush=True)
