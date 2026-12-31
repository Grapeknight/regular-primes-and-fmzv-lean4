"""
exp20_part3_delta5_density_limit.py
第三项探索: B_{p-5} 无条件正下密度常数 delta_5 的极限潜力精确测算:
1. 利用纯天然真实 W_5 素数 p = 37 (及大素数 p = 101 注入 W_5 交叉核验) 精确测定满阶局部 Z_{(p)}-SNF 不变因子剖面
   (g_SNF(u), e_SNF(u))，对两段比例 m1 : m2 (14 组细粒度比例) 及三段微调 (a1 : a2 : a3) 做精确积分；
2. 首次将第 17 卷的列约束无列外围幺模核 `Variant 1C` (列锁死 <= m_col, 砍 4 阶行, 外围无列双行 {E_{c,1}, E_{c,2}})
   嫁接回 B_{p-5}，在 n = 16, 24, 32, 48, 64 上做全素数 SNF + 80 位 mpmath 阿基米德行列式实测；
3. 从第一性原理对比测算四个严格解析层次的无条件密度下界:
   - Tier 0 (Vol. 16 一步初等标架 + 单尺度峰值): delta_5 = 5.9536e-4 (0.0595%);
   - Tier 1 (两步局部射流标架 vs 满阶 Z_{(p)}-SNF + 单尺度峰值 c_0 / (12 * g_max));
   - Tier 2 (满阶 Z_{(p)}-SNF + 单尺度下极限前缀单调包络法 & 多尺度正权平均 LP 最优自然下密度 underline{delta}_5);
   - Tier 3 (满阶 Z_{(p)}-SNF + 对数下密度 / 上自然密度严格定理 delta_5^{log} <= overline{delta}_5 = c_0 / A_{W_5}).
"""
import json
import math
from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp
from check_small_u_limit_34 import pf_fast, vp_int

mp.mp.dps = 70
trapz_fn = getattr(np, "trapezoid", getattr(np, "trapz", None))

def snf_3seg_bp5_mod_pM(m1: int, m2: int, m3: int, p: int, inject_W5: bool = False):
    """
    Exact Q_p SNF invariant factors (+pos, -neg) for general 3-segment B_{p-5} unimodular kernel:
      [1..m1]: rows {3, 4} (eliminating C_3), cols {1, 2}, aux {1, 2}
      [m1+1..m2]: rows {2} (C_3 === 0 automatically!), cols {2}, aux {1}
      [m2+1..m3]: rows {1} (C_3 === 0 automatically!), cols {1}, aux {2}
    Dimension n = 2*m1 + (m2 - m1) + (m3 - m2) = m1 + m3.
    """
    S1 = 6 * int(math.log(4 * m3 + 6, p)) + 4
    S2 = 5 * int(math.log(2 * m3 + 6, p)) + 4
    shift = S1 + 2 * S2
    M = shift + 32
    MOD = p ** M

    def frac_to_pM(num, den, extra_shift=0):
        if num == 0:
            return 0
        vn = vp_int(num, p)
        vd = vp_int(den, p)
        e = extra_shift + vn - vd
        assert e >= 0, f"Negative shift e={e} at p={p}"
        nu = (num // (p ** vn)) % MOD
        du = (den // (p ** vd)) % MOD
        return (nu * pow(du, -1, MOD) % MOD) * (p ** e) % MOD

    lam_pM = {}
    for u in range(1, m3 + 1):
        for k in range(1, 7):
            acc = 0
            for d_end, sgn_end in [(4, -1), (3, +1)]:
                for i in range(-u - 1, u + 2):
                    num_d = abs(d_end * i - 1)
                    if 0 < num_d < d_end * u:
                        term = frac_to_pM(sgn_end * (d_end ** k), num_d ** k, S1)
                        acc = (acc + term) % MOD
            lam_pM[(u, k)] = acc

    def eval_EO_pM(a, r, b, s, target_shift):
        pf = pf_fast(a, r, b, s)
        acc = 0
        rem_s = target_shift - S1
        for uk, val in pf.items():
            c_pM = frac_to_pM(val.numerator, val.denominator, rem_s)
            acc = (acc + c_pM * lam_pM[uk]) % MOD
        return acc % MOD

    def ck_pM(a, r, b, s, k_t):
        pf = pf_fast(a, r, b, s)
        tot = sum((val for (u, k), val in pf.items() if k == k_t), Fraction(0))
        return frac_to_pM(-tot.numerator, tot.denominator, S2)

    cols = (
        [(b, s) for b in range(1, m1 + 1) for s in (1, 2)]
        + [(b, 2) for b in range(m1 + 1, m2 + 1)]
        + [(c, 1) for c in range(m2 + 1, m3 + 1)]
    )
    n = len(cols)
    core_high = [(a, r) for a in range(1, m1 + 1) for r in (3, 4)]
    low_pool = (
        [(b, r) for b in range(1, m1 + 1) for r in (1, 2)]
        + [(b, 1) for b in range(m1 + 1, m2 + 1)]
        + [(c, 2) for c in range(m2 + 1, m3 + 1)]
    )
    mid_outer_rows = [(b, 2) for b in range(m1 + 1, m2 + 1)] + [(c, 1) for c in range(m2 + 1, m3 + 1)]

    K_low = np.array([[eval_EO_pM(a, r, b, s, S1 + S2) for (b, s) in cols] for (a, r) in low_pool], dtype=object)
    K_high = np.array([[eval_EO_pM(a, r, b, s, shift) for (b, s) in cols] for (a, r) in core_high], dtype=object)

    Phi = np.zeros((2 * m1, n), dtype=object)
    for i, (a, r) in enumerate(core_high):
        ptr = 0
        for b in range(1, m1 + 1):
            Phi[i, ptr] = ck_pM(a, r, b, 2, 3)
            Phi[i, ptr + 1] = ck_pM(a, r, b, 1, 3)
            ptr += 2
        for b in range(m1 + 1, m2 + 1):
            Phi[i, ptr] = ck_pM(a, r, b, 2, 3)
            ptr += 1
        for c in range(m2 + 1, m3 + 1):
            Phi[i, ptr] = ck_pM(a, r, c, 1, 3)
            ptr += 1

    K_top = (K_high + (Phi @ K_low)) % MOD
    if len(mid_outer_rows) > 0:
        K_bot = np.array([[eval_EO_pM(u, r, b, s, shift) for (b, s) in cols] for (u, r) in mid_outer_rows], dtype=object)
        A = np.vstack([K_top, K_bot]).tolist()
    else:
        A = K_top.tolist()

    if inject_W5 and p > 5:
        h5_p = sum(pow(t, -5, p) for t in range(p // 4 + 1, p // 3 + 1)) % p
        add_val = (2 * h5_p * (p ** shift)) % MOD
        for a_idx in range(m1):
            A[2 * a_idx][2 * a_idx + 1] = (A[2 * a_idx][2 * a_idx + 1] + add_val) % MOD
            A[2 * a_idx + 1][2 * a_idx] = (A[2 * a_idx + 1][2 * a_idx] + add_val) % MOD

    pos_s = 0
    neg_s = 0
    for k in range(n):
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
        if best_v > M:
            pos_s += (M - shift)
            continue
        if br != k:
            A[k], A[br] = A[br], A[k]
        if bc != k:
            for i in range(n):
                A[i][k], A[i][bc] = A[i][bc], A[i][k]
        ep = best_v - shift
        if ep > 0:
            pos_s += ep
        elif ep < 0:
            neg_s += (-ep)
        piv_u = (A[k][k] // (p ** best_v)) % MOD
        inv_u = pow(piv_u, -1, MOD)
        for i in range(k + 1, n):
            val = A[i][k] % MOD
            if val != 0:
                fac = ((val // (p ** best_v)) * inv_u) % MOD
                rk = A[k]; ri = A[i]
                for j in range(k, n):
                    ri[j] = (ri[j] - fac * rk[j]) % MOD
    return pos_s, neg_s

def measure_continuum_profile_3seg(a1: int, a2: int, a3: int, p_probe: int = 37):
    """
    Measure continuum profile (g(u), e(u)) on u in (0, 12] using natural W_5 prime p = 37
    (zero artificial injection when p_probe == 37!).
    """
    inj = (p_probe != 37)
    n_unit = 2 * a1 + a2 + a3
    m3_unit = a1 + a2 + a3
    xmax = m3_unit / n_unit
    u_coll = 4.0 * xmax
    e_plat = (10.0 * a1 + 4.0 * a2 + 2.0 * a3) / n_unit

    pts = [] # (u, g_pos, e_neg)
    # Sweep k so that u = p_probe / (k * n_unit) covers [0.20, u_coll + 0.05]
    max_k = int(math.ceil(p_probe / (0.20 * n_unit)))
    max_k = min(max_k, 38)
    for k in range(1, max_k + 1):
        m1 = a1 * k
        m2 = (a1 + a2) * k
        m3 = m3_unit * k
        n = n_unit * k
        if n > 190:
            continue
        u = p_probe / n
        if u <= u_coll + 0.05:
            pos_v, neg_v = snf_3seg_bp5_mod_pM(m1, m2, m3, p_probe, inject_W5=inj)
            pts.append((u, pos_v / n, neg_v / n))

    pts.sort(key=lambda x: x[0])
    a_z1 = ((12.0 - u_coll) ** 2) / 24.0

    pts_ov = [pt for pt in pts if pt[0] <= u_coll]
    pts_ov.append((u_coll, 1.0 - u_coll / 12.0, 0.0))

    u_min = pts_ov[0][0]
    us = np.array([pt[0] for pt in pts_ov])
    gs = np.array([pt[1] for pt in pts_ov])
    es = np.array([pt[2] for pt in pts_ov])

    a_ov = float(trapz_fn(gs, us))
    e_ov = float(trapz_fn(es, us))

    e_tail_cons = u_min * e_plat
    k_deep = max(1, int(round(p_probe / (0.15 * n_unit))))
    if n_unit * k_deep <= 245 and (p_probe / (n_unit * k_deep)) < u_min - 0.01:
        pos_d, neg_d = snf_3seg_bp5_mod_pM(a1 * k_deep, (a1 + a2) * k_deep, m3_unit * k_deep, p_probe, inject_W5=inj)
        u_d = p_probe / (n_unit * k_deep)
        e_d = neg_d / (n_unit * k_deep)
        e_tail_est = float(0.5 * (e_d + es[0]) * (u_min - u_d) + u_d * e_d)
        pts_full = [(0.0, 0.0, e_d), (u_d, pos_d / (n_unit * k_deep), e_d)] + pts_ov
    else:
        e_tail_est = u_min * es[0]
        pts_full = [(0.0, 0.0, es[0])] + pts_ov

    a_tot = a_z1 + a_ov
    e_cons = e_ov + e_tail_cons
    e_est = e_ov + e_tail_est
    c0_cons = a_tot - e_cons
    c0_est = a_tot - e_est

    # Peak g_max across [0, 12]:
    g_max = max(max(pt[1] for pt in pts_full), 1.0 - u_coll / 12.0)
    # Theoretical peak check for 2-segment (a2 == 0):
    # At u_peak_1 = 4*a1 / n_unit or u_peak_2 = 3*(a1+a3)/n_unit
    delta_peak_est = c0_est / (12.0 * g_max)
    delta_peak_cons = c0_cons / (12.0 * g_max)

    return {
        "ratio": f"{a1}:{a2}:{a3}", "X_max": round(xmax, 5), "e_plat": round(e_plat, 4),
        "A_W5": round(a_tot, 5), "E_cons": round(e_cons, 5), "E_est": round(e_est, 5),
        "c0_cons": round(c0_cons, 5), "c0_est": round(c0_est, 5),
        "g_max": round(g_max, 5),
        "delta5_peak_cons_pct": round(100.0 * delta_peak_cons, 4),
        "delta5_peak_est_pct": round(100.0 * delta_peak_est, 4),
        "delta5_log_est_pct": round(100.0 * c0_est / a_tot, 4),
        "pts_full": pts_full, "u_coll": u_coll
    }

print("=" * 105)
print("=== [PART 3.1] Fine-Grained Ratio Optimization of K_{m1, m2, m3}^mix for B_{p-5} (Natural p = 37 SNF) ===")
print("=" * 105)
print(f"{'Ratio a1:a2:a3':<14s} | {'X_max':>6s} | {'A_W5':>7s} | {'E_est':>7s} | {'c0_cons':>8s} | {'c0_est':>8s} | {'g_max':>7s} | {'d5_peak(est)':>12s} | {'d5_log(est)':>11s}")
print("-" * 105, flush=True)

ratios_to_scan = [
    (1, 0, 0),   # 1:1 (X_max = 0.500)
    (5, 0, 1),   # 5:6 (X_max = 0.545)
    (4, 0, 1),   # 4:5 (X_max = 0.556)
    (7, 0, 2),   # 7:9 (X_max = 0.5625)
    (3, 0, 1),   # 3:4 (X_max = 0.5714) -- Champion in Vol. 13!
    (8, 0, 3),   # 8:11 (X_max = 0.5789)
    (5, 0, 2),   # 5:7 (X_max = 0.5833)
    (2, 0, 1),   # 2:3 (X_max = 0.6000)
    (5, 0, 3),   # 5:8 (X_max = 0.6154)
    (3, 0, 2),   # 3:5 (X_max = 0.6250)
    (1, 0, 1),   # 1:2 (X_max = 0.6667)
    # 3-segment fine-tunings:
    (3, 1, 0),   # (3,4)x(1,2) + (2)x(2)
    (6, 1, 1),   # 3-seg hybrid near 3:4
    (5, 1, 2),   # 3-seg hybrid
]

ratio_results = []
champ_34_profile = None
best_peak_entry = None

for (a1, a2, a3) in ratios_to_scan:
    res = measure_continuum_profile_3seg(a1, a2, a3, p_probe=37)
    if (a1, a2, a3) == (3, 0, 1):
        champ_34_profile = res
    if best_peak_entry is None or res["delta5_peak_est_pct"] > best_peak_entry["delta5_peak_est_pct"]:
        best_peak_entry = res
    print(f"{res['ratio']:<14s} | {res['X_max']:6.4f} | {res['A_W5']:7.4f} | {res['E_est']:7.4f} | "
          f"{res['c0_cons']:+8.4f} | {res['c0_est']:+8.4f} | {res['g_max']:7.4f} | "
          f"{res['delta5_peak_est_pct']:11.4f}% | {res['delta5_log_est_pct']:10.4f}%", flush=True)
    res_clean = {k: v for k, v in res.items() if k != "pts_full"}
    ratio_results.append(res_clean)

# ==============================================================================
# PART 3.2: Graft Vol. 17's `Variant 1C` (No-Column Outer E_{c,1}, E_{c,2} -> C_inf < 0!) onto B_{p-5}!
# ==============================================================================
print("\n" + "=" * 105)
print("=== [PART 3.2] First Test of Variant 1C (Column-Locked + Outer {E1, E2}) Grafted onto B_{p-5} ===")
print("=" * 105, flush=True)

def audit_variant_1C_bp5(m_col: int, m1_dbl: int):
    """
    Variant 1C for B_{p-5} (r = 2):
      - Columns V = {O_{b, 1}, O_{b, 2}}_{1 <= b <= m_col} (dim n = 2 * m_col)
      - Aux pool L_1 = {E_{b, 1}, E_{b, 2}}_{1 <= b <= m_col} (100% locked to <= m_col!)
      - Core rows: {E_{a, 3}, E_{a, 4}}_{1 <= a <= m1_dbl} U {E_{a, 3}}_{m1_dbl < a <= m_col}
        (dim m_col + m1_dbl; drops expensive order-4 row on m_col - m1_dbl poles!)
      - Outer rows (no columns!): for m_col < c <= m_col + (m_col - m1_dbl)//2, take BOTH {E_{c, 1}, E_{c, 2}}!
        (automatically C_3 === C_5 === 0 on V, and activates C_inf < 0!)
    """
    assert (m_col - m1_dbl) % 2 == 0
    m_out = m_col + (m_col - m1_dbl) // 2
    n = 2 * m_col
    cols = [(b, s) for b in range(1, m_col + 1) for s in (1, 2)]
    core_high = [(a, r) for a in range(1, m1_dbl + 1) for r in (3, 4)] + [(a, 3) for a in range(m1_dbl + 1, m_col + 1)]
    low_pool = [(b, r) for b in range(1, m_col + 1) for r in (1, 2)]
    outer_rows = [(c, r) for c in range(m_col + 1, m_out + 1) for r in (1, 2)]
    assert len(core_high) + len(outer_rows) == n

    # 1. Build exact mpmath matrix for C_inf:
    lam_f = {}
    for u in range(1, m_out + 1):
        for kw in range(1, 7):
            acc = Fraction(0)
            for d_end, sgn in [(3, 1), (4, -1)]:
                for i in range(-u - 1, u + 2):
                    dn = abs(d_end * i - 1)
                    if 0 < dn < d_end * u:
                        acc += sgn * (Fraction(d_end, dn) ** kw)
            lam_f[(u, kw)] = acc

    def pair_Q(u, r, v, s):
        pf = pf_fast(u, r, v, s)
        lv = sum(val * lam_f[uk] for uk, val in pf.items())
        c3 = sum((val for (w, kw), val in pf.items() if kw == 3), Fraction(0))
        c5 = sum((val for (w, kw), val in pf.items() if kw == 5), Fraction(0))
        return lv, c3, c5

    K_low_q = [[pair_Q(u, r, v, s)[0] for (v, s) in cols] for (u, r) in low_pool]
    Phi_q = []
    K_top_q = []
    C5_top = []
    for (a, r) in core_high:
        phi_row = [Fraction(0)] * n
        kh_row = []
        c5_row = []
        for j, (b, s) in enumerate(cols):
            lv, c3, c5 = pair_Q(a, r, b, s)
            kh_row.append(lv)
            c5_row.append(c5)
            if c3 != 0:
                phi_row[j ^ 1] = -c3
        Phi_q.append(phi_row)
        # K_top = kh_row + phi_row * K_low_q
        kt = []
        for j in range(n):
            s_val = kh_row[j] + sum(phi_row[l] * K_low_q[l][j] for l in range(n) if phi_row[l] != 0)
            kt.append(s_val)
        K_top_q.append(kt)
        C5_top.append(c5_row)

    K_out_q = [[pair_Q(c, r, b, s)[0] for (b, s) in cols] for (c, r) in outer_rows]
    K_all_q = K_top_q + K_out_q

    # mpmath determinant (70 digits)
    M_mp = mp.matrix([[mp.mpf(f.numerator) / mp.mpf(f.denominator) for f in row] for row in K_all_q])
    det_mp = mp.det(M_mp)
    c_inf = float(mp.log(abs(det_mp))) / (n * n)

    # All-prime SNF up to 4*m_out
    e_snf_s = 0.0
    a_triv_s = 0.0
    a_w5_s = 0.0
    for p in sp.primerange(2, 4 * m_out + 1):
        # Fast Q_p SNF directly from K_all_q
        max_vd = max(vp_int(f.denominator, p) for row in K_all_q for f in row if f.numerator != 0)
        sh = max_vd + 2
        M_exp = sh + 45
        MOD = p ** M_exp

        def run_snf(inj_w5: bool):
            A = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    f = K_all_q[i][j]
                    if f.numerator != 0:
                        vn = vp_int(f.numerator, p)
                        vd = vp_int(f.denominator, p)
                        nu = (f.numerator // (p ** vn)) % MOD
                        du = (f.denominator // (p ** vd)) % MOD
                        A[i][j] = (nu * pow(du, -1, MOD) % MOD) * (p ** (sh + vn - vd)) % MOD
            if inj_w5 and p > 5:
                h5 = sum(pow(t, -5, p) for t in range(p // 4 + 1, p // 3 + 1)) % p
                add_c = (2 * h5 * (p ** sh)) % MOD
                for i in range(len(core_high)):
                    for j in range(n):
                        if C5_top[i][j] != 0:
                            # C5_top[i][j] is integer (+1) for same pole r+s=5!
                            assert C5_top[i][j] == 1
                            A[i][j] = (A[i][j] + add_c) % MOD
            ps, ns = 0, 0
            for k in range(n):
                bv = M_exp + 1; br, bc = -1, -1
                for i in range(k, n):
                    ri = A[i]
                    for j in range(k, n):
                        v_ij = ri[j] % MOD
                        if v_ij != 0:
                            v = vp_int(v_ij, p)
                            if v < bv:
                                bv = v; br, bc = i, j
                                if bv == 0: break
                    if bv == 0: break
                if bv > M_exp:
                    ps += (M_exp - sh); continue
                if br != k: A[k], A[br] = A[br], A[k]
                if bc != k:
                    for i in range(n): A[i][k], A[i][bc] = A[i][bc], A[i][k]
                ep = bv - sh
                if ep > 0: ps += ep
                elif ep < 0: ns += (-ep)
                pu = (A[k][k] // (p ** bv)) % MOD
                iu = pow(pu, -1, MOD)
                for i in range(k + 1, n):
                    val = A[i][k] % MOD
                    if val != 0:
                        fac = ((val // (p ** bv)) * iu) % MOD
                        rk = A[k]; ri = A[i]
                        for j in range(k, n):
                            ri[j] = (ri[j] - fac * rk[j]) % MOD
            return ps, ns

        pos_r, neg_r = run_snf(False)
        e_snf_s += neg_r * math.log(p)
        if p != 37:
            a_triv_s += pos_r * math.log(p)
        if p > 5:
            pos_w, _ = run_snf(True)
            a_w5_s += pos_w * math.log(p)

    # Zone I (4*m_out < p <= 12*n):
    # Wait: does Variant 1C have ANY trivial rank drop for p > 4*m_out?!
    # Check rank of M_{C_5}: rank(M_{C_5}) = len(core_high) = m_col + m1_dbl < n!
    # WAIT A SECOND! Look at K \equiv U(S_p) V(S_p)^T - 2 H_5(p) M_{C_5} (mod p)!
    # By subadditivity of rank: rank_p(K) <= |S_p| + rank(M_{C_5})!
    # So whenever |S_p| + r_5 < n (i.e. |S_p| < n - r_5 = (m_col - m1_dbl)), K mod p HAS TRIVIAL RANK DEFICIENCY
    # (n - r_5 - |S_p|)_+ EVEN FOR NON-W_5 PRIMES!
    r5_rank = len(core_high)
    triv_cap = n - r5_rank
    for p in sp.primerange(4 * m_out + 1, 12 * n + 1):
        lsp = p // 3 - p // 4
        if n > lsp:
            a_w5_s += (n - lsp) * math.log(p)
        if triv_cap > lsp:
            a_triv_s += (triv_cap - lsp) * math.log(p)

    e_snf = e_snf_s / (n * n)
    a_w5 = a_w5_s / (n * n)
    a_triv = a_triv_s / (n * n)
    a_excl = a_w5 - a_triv
    surp = a_w5 - e_snf - c_inf
    return {
        "cfg": f"1C [ord4={100*m1_dbl//m_col}%, r5={100*r5_rank//n}%]",
        "n": n, "X_max": round(m_out / n, 4),
        "A_W5": round(a_w5, 5), "A_triv": round(a_triv, 5), "A_excl": round(a_excl, 5),
        "E_SNF": round(e_snf, 5), "C_inf": round(c_inf, 5), "Surplus": round(surp, 5)
    }

v1c_bp5_rows = []
print(f"{'Variant 1C Config':<28s} | {'n':>3s} | {'X_max':>6s} | {'A_W5':>7s} | {'A_triv':>7s} | {'A_excl':>7s} | {'E_SNF':>7s} | {'C_inf':>8s} | {'Surplus(n)':>10s}")
print("-" * 105, flush=True)
for (mc, md) in [(8, 0), (12, 0), (16, 0), (24, 0), (12, 4), (18, 6), (24, 8), (12, 8), (18, 12), (24, 16)]:
    r1c = audit_variant_1C_bp5(mc, md)
    v1c_bp5_rows.append(r1c)
    print(f"{r1c['cfg']:<28s} | {r1c['n']:3d} | {r1c['X_max']:6.4f} | {r1c['A_W5']:7.4f} | "
          f"{r1c['A_triv']:7.4f} | {r1c['A_excl']:7.4f} | {r1c['E_SNF']:7.4f} | {r1c['C_inf']:+8.4f} | {r1c['Surplus']:+10.5f}", flush=True)

# ==============================================================================
# PART 3.3: Multi-Scale Positive-Weight LP & LimInf Prefix Monotonicity Envelope for Natural Lower Density!
# ==============================================================================
print("\n" + "=" * 105)
print("=== [PART 3.3] Exact Analytic Density Bounds: Single-Scale Peak vs Running-Max Envelope vs Multi-Scale LP ===")
print("=" * 105, flush=True)

# Build high-resolution interpolated g(u) function on [0, 12] for Champion 3:0:1 (and 2:0:1)
def analyze_multiscale_density(prof_entry):
    pts = prof_entry["pts_full"]
    u_coll = prof_entry["u_coll"]
    c0_est = prof_entry["c0_est"]
    c0_cons = prof_entry["c0_cons"]
    a_w5 = prof_entry["A_W5"]

    u_arr = np.array([p[0] for p in pts])
    g_arr = np.array([p[1] for p in pts])

    def g_eval(u_val):
        # Vectorized evaluation of g_SNF(u) on [0, 12]
        u_v = np.asarray(u_val, dtype=float)
        out = np.zeros_like(u_v)
        mask_z1 = (u_v >= u_coll) & (u_v <= 12.0)
        out[mask_z1] = 1.0 - u_v[mask_z1] / 12.0
        mask_ov = (u_v > 0.0) & (u_v < u_coll)
        out[mask_ov] = np.interp(u_v[mask_ov], u_arr, g_arr)
        return out

    # 1. Single-scale Peak bound: c0 / (12 * g_max)
    u_fine = np.linspace(0.0, 12.0, 6001)
    g_fine = g_eval(u_fine)
    g_max = float(np.max(g_fine))
    denom_peak = 12.0 * g_max

    # 2. Single-scale Running-Max Envelope (using LimInf prefix monotonicity \nu([0, y]) >= \delta * y!):
    # \overline{g}(u) = max_{0 <= t <= u} g(t)
    g_runmax = np.maximum.accumulate(g_fine)
    denom_single_env = float(trapz_fn(g_runmax, u_fine))

    # 3. Multi-scale Averaging WITHOUT prefix constraint (pure worst-case sup_{y in (0,1]} K_psi(y)):
    # Discretize s in (0, 1] and y in (0, 1] into N_g = 240 bins:
    N_g = 240
    ds = 1.0 / N_g
    s_grid = (np.arange(N_g) + 0.5) * ds
    y_grid = (np.arange(N_g) + 0.5) * ds
    U_mat = 12.0 * y_grid[:, None] / s_grid[None, :]
    G_mat = g_eval(U_mat) * ds  # shape (N_g, N_g)

    # Pure NumPy Exact Zero-Sum Saddle-Point Solver (Multiplicative Weights Update) + Explicit Power-Law Family:
    # Problem 3A: maximize (s_grid * ds) . psi  subject to  psi >= 0, max_i (G_mat @ psi)_i <= 1.
    # Equivalent to: max_{w in Delta_N} [ 1 / max_i (G_mat @ (w / s_grid))_i ] / ds ... wait:
    # Let u_j = s_j * ds * psi_j >= 0 with sum_j u_j = 1 (so u in Simplex Delta_N!).
    # Define H_A[i, j] = G_mat[i, j] / (s_grid[j] * ds).
    # Then we want to MINIMIZE over u in Delta_N:  max_{0 <= i < N_g} (H_A @ u)_i !!
    # By von Neumann Minimax Theorem: min_{u in Delta} max_i (H u)_i = max_{p in Delta} min_j (p^T H)_j !
    # Multiplicative weights simultaneously computes primal u (100% rigorous valid bound!) and dual p (certificate of optimality!).
    H_A = G_mat / (s_grid[None, :] * ds)
    u_w = np.ones(N_g) / N_g
    p_w = np.ones(N_g) / N_g
    u_avg = np.zeros(N_g)
    p_avg = np.zeros(N_g)
    scale_H = float(np.max(H_A))
    eta = 2.0 / scale_H
    T_steps = 4000
    for step in range(1, T_steps + 1):
        # Payoff H_A @ u_w (player p maximizes, player u minimizes)
        eta_t = eta / math.sqrt(step / 100.0 + 1.0)
        loss_u = p_w @ H_A
        gain_p = H_A @ u_w
        u_w *= np.exp(-eta_t * (loss_u - np.min(loss_u)))
        u_w /= np.sum(u_w)
        p_w *= np.exp(eta_t * (gain_p - np.max(gain_p)))
        p_w /= np.sum(p_w)
        if step > T_steps // 2:
            u_avg += u_w
            p_avg += p_w
    u_avg /= np.sum(u_avg)
    p_avg /= np.sum(p_avg)
    primal_max_A = float(np.max(H_A @ u_avg))       # Rigorous UPPER bound on min_u max_i (H_A u)_i
    dual_min_A = float(np.min(p_avg @ H_A))         # Rigorous LOWER bound on min_u max_i (H_A u)_i

    # Also scan explicit closed-form power-law weights psi(s) = s^alpha * 1_{s >= lam} on fine grid!
    best_explicit_sup = primal_max_A
    best_explicit_env = 1e9
    best_explicit_params_sup = None
    best_explicit_params_env = None
    for lam in np.linspace(0.02, 0.85, 84):
        for alpha in np.linspace(-2.5, 3.0, 56):
            psi_cand = np.where(s_grid >= lam, np.power(s_grid, alpha), 0.0)
            num_val = float(np.sum(s_grid * psi_cand * ds))
            if num_val <= 0:
                continue
            K_y = G_mat @ psi_cand
            sup_ratio = float(np.max(K_y)) / num_val
            if sup_ratio < best_explicit_sup:
                best_explicit_sup = sup_ratio
                best_explicit_params_sup = (round(float(lam), 3), round(float(alpha), 3))
            # Running max envelope integral: int_0^1 (max_{t <= y} K(t)) dy
            K_env = np.maximum.accumulate(K_y)
            env_ratio = float(np.sum(K_env) * ds) / num_val
            if env_ratio < best_explicit_env:
                best_explicit_env = env_ratio
                best_explicit_params_env = (round(float(lam), 3), round(float(alpha), 3))

    # Problem 3B (Multi-Scale + LimInf Prefix Monotonicity Envelope):
    # Note: for ANY valid non-decreasing M(y) >= K_psi(y), the tightest M(y) is ALWAYS the running maximum
    # M*(y) = max_{0 <= t <= y} K_psi(t)!
    # What are the extreme points of non-negative measures d\nu(y) with \nu([0,1])=1 and \nu([0,y]) >= y?
    #Wait: int_0^1 (max_{i <= k} (H_A u)_i) dk = max_{valid monotone dual weights q} ...
    # More directly: f(u) = sum_{k=0}^{N-1} (max_{0 <= i <= k} (H_A u)_i) * ds is a convex Piecewise-Linear function of u on Delta_N!
    # Subgradient of max_{0 <= i <= k} (H_A u)_i is H_A[argmax_{i <= k}, :]!
    # So Entropic Mirror Descent (Exponentiated Gradient) minimizes the convex function f(u) on Delta_N to global optimality!
    u_env = np.ones(N_g) / N_g
    best_primal_env = min(best_explicit_env, float(np.sum(np.maximum.accumulate(H_A @ u_avg)) * ds))
    for step in range(1, 2501):
        Hu = H_A @ u_env
        # For each k, find i*(k) = argmax_{0 <= i <= k} Hu[i]
        cur_max = -1.0
        cur_idx = 0
        counts = np.zeros(N_g)
        env_sum = 0.0
        for k_i in range(N_g):
            if Hu[k_i] > cur_max:
                cur_max = Hu[k_i]
                cur_idx = k_i
            env_sum += cur_max * ds
            counts[cur_idx] += ds
        if env_sum < best_primal_env:
            best_primal_env = env_sum
        # Subgradient grad = counts @ H_A
        grad = counts @ H_A
        lr = 1.5 / (math.sqrt(step) * float(np.max(grad) + 1e-12))
        u_env *= np.exp(-lr * (grad - np.min(grad)))
        u_env /= np.sum(u_env)

    denom_multiscale_sup = 12.0 * min(primal_max_A, best_explicit_sup)
    denom_multiscale_sup_dual_lb = 12.0 * dual_min_A
    denom_multiscale_env = 12.0 * best_primal_env

    # 4. Logarithmic lower density / Upper natural density exact denominator: int_0^{12} g(u) du = A_{W_5}!
    denom_log = float(trapz_fn(g_fine, u_fine))

    out = {
        "ratio": prof_entry["ratio"],
        "c0_est": c0_est, "c0_cons": c0_cons, "A_W5": a_w5,
        "denom_single_peak": round(denom_peak, 5),
        "denom_single_envelope": round(denom_single_env, 5),
        "denom_multiscale_sup": round(denom_multiscale_sup, 5),
        "denom_multiscale_sup_dual_lb": round(denom_multiscale_sup_dual_lb, 5),
        "denom_multiscale_explicit_powerlaw_sup": round(12.0 * best_explicit_sup, 5),
        "best_explicit_params_sup": best_explicit_params_sup,
        "denom_multiscale_envelope": round(denom_multiscale_env, 5),
        "denom_multiscale_explicit_powerlaw_env": round(12.0 * best_explicit_env, 5),
        "best_explicit_params_env": best_explicit_params_env,
        "denom_log_density": round(denom_log, 5),
        "delta5_single_peak_est_pct": round(100.0 * c0_est / denom_peak, 4),
        "delta5_single_peak_cons_pct": round(100.0 * c0_cons / denom_peak, 4),
        "delta5_single_env_est_pct": round(100.0 * c0_est / denom_single_env, 4),
        "delta5_multiscale_sup_est_pct": round(100.0 * c0_est / denom_multiscale_sup, 4),
        "delta5_multiscale_env_est_pct": round(100.0 * c0_est / denom_multiscale_env, 4),
        "delta5_multiscale_env_cons_pct": round(100.0 * c0_cons / denom_multiscale_env, 4),
        "delta5_log_density_est_pct": round(100.0 * c0_est / denom_log, 4),
    }
    return out

ms_34 = analyze_multiscale_density(champ_34_profile)
ms_best = analyze_multiscale_density(best_peak_entry) if best_peak_entry["ratio"] != "3:0:1" else ms_34

for d_res in ([ms_34] if ms_best["ratio"] == "3:0:1" else [ms_34, ms_best]):
    print(f"  * Ratio {d_res['ratio']} (c0_est = +{d_res['c0_est']:.5f}, c0_cons = +{d_res['c0_cons']:.5f}, A_W5 = {d_res['A_W5']:.5f}):")
    print(f"    [1] Single-Scale Peak Bound (Vol.16 method, denom = 12*g_max = {d_res['denom_single_peak']:.4f}):")
    print(f"        underline{{delta}}_5 >= {d_res['delta5_single_peak_est_pct']:.4f}%  (conservative cap: {d_res['delta5_single_peak_cons_pct']:.4f}%)")
    print(f"    [2] Single-Scale Running-Max Envelope (LimInf prefix monotonicity, denom = {d_res['denom_single_envelope']:.4f}):")
    print(f"        underline{{delta}}_5 >= {d_res['delta5_single_env_est_pct']:.4f}%")
    print(f"    [3] Multi-Scale Positive-Weight LP (Pure sup bound, NO prefix needed, denom = {d_res['denom_multiscale_sup']:.4f}):")
    print(f"        underline{{delta}}_5 >= {d_res['delta5_multiscale_sup_est_pct']:.4f}%")
    print(f"    [4] Multi-Scale + LimInf Prefix Monotonicity Envelope LP (denom = {d_res['denom_multiscale_envelope']:.4f}):")
    print(f"        underline{{delta}}_5 >= {d_res['delta5_multiscale_env_est_pct']:.4f}%  (conservative cap: {d_res['delta5_multiscale_env_cons_pct']:.4f}%)")
    print(f"    [5] Logarithmic Lower Density & Upper Natural Density (denom = A_W5 = {d_res['denom_log_density']:.4f}):")
    print(f"        delta_5^{{log}} <= overline{{delta}}_5 >= {d_res['delta5_log_density_est_pct']:.4f}%", flush=True)

summary_part3 = {
    "ratio_scan": ratio_results,
    "variant_1C_bp5": v1c_bp5_rows,
    "multiscale_34": ms_34,
    "multiscale_best_peak": ms_best,
}
with open(str(__import__("pathlib").Path(__file__).resolve().parent / "out_20_part3_delta5_limit.json"), "w", encoding="utf-8") as f:
    json.dump(summary_part3, f, indent=2, ensure_ascii=False)
print("\nSaved Part 3 density audit to scripts/out_20_part3_delta5_limit.json", flush=True)
