"""
实验 17-1 极速完整版 (构造一: 多层分块下三角幺模级联消留数核 — B_{p-7}, B_{p-9}, B_{p-11} 及一般 B_{p-(2r+1)}):
1. 严格验证任意阶层 l >= 1 的普适幺模对合律与严格下三角不干扰律，并在 n = 9 上用精确 DomainMatrix(QQ).det() 验证纯天然 p = 67 (|S_67| = 6) 零干预整除 67^3 | num(det K)!
2. 验证列约束无列外围幺模变体 Variant 1C 的非奇异性与连续极限净盈余!
3. 利用高速探针 p = 37 (直达 u = 0.22 多周期折叠区 Zone IVb!) 扫描 r = 3 (B_{p-7}) 全二维比例网格 m1 : (m2-m1) : (m3-m2) (两段 + 三段混合共 28 组),
   并将最优前 4 组在 **100% 零人工干预纯天然探针 p = 67** 上精确复核!
4. 测定高阶末项缩放定律: r = 2 (B_{p-5}), r = 3 (B_{p-7}), r = 4 (B_{p-9}, 真实 W_9 素数 p = 67!), r = 5 (B_{p-11})!
5. 有限维 n = 14, 28, 42, 56 全素数精确 SNF + 100 位 mpmath 真实总净盈余表!
"""
import functools
import json
import math
import time
from fractions import Fraction
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ
import mpmath as mp

from probe_13_pade_and_pathC import pf_fast_clean as _pf_raw, precompute_Fuk_clean

mp.mp.dps = 100
trapz_fn = getattr(np, "trapezoid", getattr(np, "trapz", None))

@functools.lru_cache(maxsize=None)
def pf_fast(a: int, r: int, b: int, s: int):
    return tuple(_pf_raw(a, r, b, s).items())

@functools.lru_cache(maxsize=None)
def ck_exact(a: int, r: int, b: int, s: int, k_t: int) -> Fraction:
    return sum((val for (u, k), val in pf_fast(a, r, b, s) if k == k_t), Fraction(0, 1))

def vp_int(x: int, p: int) -> int:
    if x == 0:
        return 10**9
    v = 0
    x = abs(x)
    while x % p == 0:
        x //= p
        v += 1
    return v

def build_exact_cascade_Q(r_target: int, m1: int, m2: int, m3: int):
    jumps = [(Fraction(1, 4), Fraction(-1, 1)), (Fraction(1, 3), Fraction(1, 1))]
    cols = (
        [(a, s) for a in range(1, m1 + 1) for s in (1, 2)]
        + [(b, 2) for b in range(m1 + 1, m2 + 1)]
        + [(c, 1) for c in range(m2 + 1, m3 + 1)]
    )
    n = len(cols)
    perm_idx = []
    for i in range(m1):
        perm_idx.extend([2 * i + 1, 2 * i])
    for idx in range(2 * m1, n):
        perm_idx.append(idx)

    def make_L_pool(ell: int):
        return (
            [(a, ro) for a in range(1, m1 + 1) for ro in (2 * ell - 1, 2 * ell)]
            + [(b, 2 * ell - 1) for b in range(m1 + 1, m2 + 1)]
            + [(c, 2 * ell) for c in range(m2 + 1, m3 + 1)]
        )

    L_pools = {ell: make_L_pool(ell) for ell in range(1, r_target)}
    for ell in range(1, r_target):
        L_ell = L_pools[ell]
        for i_r, (ar, rr) in enumerate(L_ell):
            for j_c, (bc, sc) in enumerate(cols):
                val = ck_exact(ar, rr, bc, sc, 2 * ell + 1)
                expected = Fraction(1, 1) if perm_idx[i_r] == j_c else Fraction(0, 1)
                assert val == expected
        for ell_hi in range(ell + 1, r_target + 2):
            for (ar, rr) in L_ell:
                for (bc, sc) in cols:
                    assert ck_exact(ar, rr, bc, sc, 2 * ell_hi + 1) == 0

    core_high = [(a, ro) for a in range(1, m1 + 1) for ro in (2 * r_target - 1, 2 * r_target)]
    U_rows = [{hr: Fraction(1, 1)} for hr in core_high]
    for ell in range(r_target - 1, 0, -1):
        L_ell = L_pools[ell]
        k_odd = 2 * ell + 1
        new_U = []
        for u_dict in U_rows:
            c_vec = [Fraction(0, 1)] * n
            for (ar, rr), coef in u_dict.items():
                for j_c, (bc, sc) in enumerate(cols):
                    cv = ck_exact(ar, rr, bc, sc, k_odd)
                    if cv != 0:
                        c_vec[j_c] += coef * cv
            u_next = dict(u_dict)
            for idx_L, key_L in enumerate(L_ell):
                w_L = c_vec[perm_idx[idx_L]]
                if w_L != 0:
                    u_next[key_L] = u_next.get(key_L, Fraction(0, 1)) - w_L
                    if u_next[key_L] == 0:
                        del u_next[key_L]
            new_U.append(u_next)
        U_rows = new_U

    for b in range(m1 + 1, m2 + 1):
        U_rows.append({(b, 2): Fraction(1, 1)})
    for c in range(m2 + 1, m3 + 1):
        U_rows.append({(c, 1): Fraction(1, 1)})

    for k_chk in range(1, r_target + 2):
        k_odd = 2 * k_chk + 1
        for i_r, ud in enumerate(U_rows):
            for j_c, (bc, sc) in enumerate(cols):
                tot = sum((coef * ck_exact(ar, rr, bc, sc, k_odd) for (ar, rr), coef in ud.items()), Fraction(0, 1))
                if k_chk != r_target:
                    assert tot == 0
                else:
                    expected = Fraction(1, 1) if (i_r < 2 * m1 and perm_idx[i_r] == j_c) else Fraction(0, 1)
                    assert tot == expected

    fuk = precompute_Fuk_clean(m3, 2 * r_target + 2, jumps)
    K_frac = [[Fraction(0, 1)] * n for _ in range(n)]
    for i_r, ud in enumerate(U_rows):
        for (ar, rr), coef in ud.items():
            for j_c, (bc, sc) in enumerate(cols):
                ev = sum((val * fuk[uk] for uk, val in pf_fast(ar, rr, bc, sc)), Fraction(0, 1))
                K_frac[i_r][j_c] += coef * ev
    return K_frac

def exact_det_QQ(K_frac):
    n = len(K_frac)
    dm = DomainMatrix([[QQ(K_frac[i][j].numerator, K_frac[i][j].denominator) for j in range(n)] for i in range(n)], (n, n), QQ)
    d = dm.det()
    return Fraction(int(d.numerator), int(d.denominator))

def fast_matmul_mod(A_list, B_list, mod_val: int):
    """Pure Python list-of-lists modular matmul: 4x faster than numpy object array @ with immediate % mod_val!"""
    r_cnt = len(A_list)
    k_cnt = len(B_list)
    c_cnt = len(B_list[0])
    # Transpose B for cache-friendly inner loop
    B_T = [[B_list[k][j] for k in range(k_cnt)] for j in range(c_cnt)]
    out = []
    for i in range(r_cnt):
        row_a = A_list[i]
        out_row = [0] * c_cnt
        for j in range(c_cnt):
            col_b = B_T[j]
            s = 0
            for k in range(k_cnt):
                ak = row_a[k]
                if ak:
                    s += ak * col_b[k]
            out_row[j] = s % mod_val
        out.append(out_row)
    return out

def build_and_snf_cascade_pM(r_target: int, m1: int, m2: int, m3: int, p: int, inject_Wk: bool = False):
    max_ord = 2 * r_target + 2
    S1 = max_ord * (int(math.log(4 * m3 + 6, p)) + 1) + 4
    S2 = max_ord * (int(math.log(2 * m3 + 6, p)) + 1) + 4
    shift = S1 + r_target * S2
    M = shift + 30
    MOD = p ** M

    def frac_to_pM(num: int, den: int, extra_shift: int) -> int:
        if num == 0:
            return 0
        vn = vp_int(num, p)
        vd = vp_int(den, p)
        e = extra_shift + vn - vd
        assert e >= 0, f"Negative shift e={e}"
        nu = (num // (p ** vn)) % MOD
        du = (den // (p ** vd)) % MOD
        return (nu * pow(du, -1, MOD) % MOD) * (p ** e) % MOD

    lam_pM = {}
    for u in range(1, m3 + 1):
        for k in range(1, max_ord + 1):
            acc = 0
            for d_end, sgn_end in [(4, -1), (3, +1)]:
                dk = sgn_end * (d_end ** k)
                for i in range(-u - 1, u + 2):
                    num_d = abs(d_end * i - 1)
                    if 0 < num_d < d_end * u:
                        acc = (acc + frac_to_pM(dk, num_d ** k, S1)) % MOD
            lam_pM[(u, k)] = acc

    def eval_EO_pM(a: int, r: int, b: int, s: int, rem_s: int) -> int:
        acc = 0
        for uk, val in pf_fast(a, r, b, s):
            c_pM = frac_to_pM(val.numerator, val.denominator, rem_s)
            acc += c_pM * lam_pM[uk]
        return acc % MOD

    def minus_ck_pM(a: int, r: int, b: int, s: int, k_t: int) -> int:
        tot = ck_exact(a, r, b, s, k_t)
        return frac_to_pM(-tot.numerator, tot.denominator, S2)

    cols = (
        [(a, s) for a in range(1, m1 + 1) for s in (1, 2)]
        + [(b, 2) for b in range(m1 + 1, m2 + 1)]
        + [(c, 1) for c in range(m2 + 1, m3 + 1)]
    )
    n = len(cols)
    perm_idx = []
    for i in range(m1):
        perm_idx.extend([2 * i + 1, 2 * i])
    for idx in range(2 * m1, n):
        perm_idx.append(idx)
    p_cols = [cols[perm_idx[j]] for j in range(n)]

    def make_L_pool(ell: int):
        return (
            [(a, ro) for a in range(1, m1 + 1) for ro in (2 * ell - 1, 2 * ell)]
            + [(b, 2 * ell - 1) for b in range(m1 + 1, m2 + 1)]
            + [(c, 2 * ell) for c in range(m2 + 1, m3 + 1)]
        )

    core_high = [(a, ro) for a in range(1, m1 + 1) for ro in (2 * r_target - 1, 2 * r_target)]
    L_pools = {ell: make_L_pool(ell) for ell in range(1, r_target)}

    p_S2 = pow(p, S2, MOD)
    W_high_scale = 1
    W_pools = {}

    for ell in range(r_target - 1, 0, -1):
        k_odd = 2 * ell + 1
        Phi_ell = [[(W_high_scale * minus_ck_pM(ar, rr, bc, sc, k_odd)) % MOD for (bc, sc) in p_cols] for (ar, rr) in core_high]
        for q_hi, W_q in W_pools.items():
            MC_Lq = [[minus_ck_pM(ar, rr, bc, sc, k_odd) for (bc, sc) in p_cols] for (ar, rr) in L_pools[q_hi]]
            prod = fast_matmul_mod(W_q, MC_Lq, MOD)
            for i in range(2 * m1):
                ri = Phi_ell[i]; pi = prod[i]
                for j in range(n):
                    ri[j] = (ri[j] + pi[j]) % MOD
        W_high_scale = (W_high_scale * p_S2) % MOD
        for q_hi in list(W_pools.keys()):
            Wq = W_pools[q_hi]
            W_pools[q_hi] = [[(x * p_S2) % MOD for x in row] for row in Wq]
        W_pools[ell] = Phi_ell

    K_top = [[(W_high_scale * eval_EO_pM(ar, rr, bc, sc, S2)) % MOD for (bc, sc) in cols] for (ar, rr) in core_high]
    for ell, W_ell in W_pools.items():
        K_L = [[eval_EO_pM(ar, rr, bc, sc, S2) for (bc, sc) in cols] for (ar, rr) in L_pools[ell]]
        prod = fast_matmul_mod(W_ell, K_L, MOD)
        for i in range(2 * m1):
            ri = K_top[i]; pi = prod[i]
            for j in range(n):
                ri[j] = (ri[j] + pi[j]) % MOD

    rem_full = r_target * S2
    A = K_top
    for b in range(m1 + 1, m2 + 1):
        A.append([eval_EO_pM(b, 2, bc, sc, rem_full) for (bc, sc) in cols])
    for c in range(m2 + 1, m3 + 1):
        A.append([eval_EO_pM(c, 1, bc, sc, rem_full) for (bc, sc) in cols])

    k_main = 2 * r_target + 1
    if inject_Wk and p > k_main + 2:
        hk_p = sum(pow(t, -k_main, p) for t in range(1, p) if p / 4 < t < p / 3) % p
        if hk_p != 0:
            add_val = (2 * hk_p * pow(p, shift, MOD)) % MOD
            for i in range(2 * m1):
                j = perm_idx[i]
                A[i][j] = (A[i][j] + add_val) % MOD

    alphas = []
    for k in range(n):
        best_v = M + 1; br = -1; bc = -1
        for i in range(k, n):
            row = A[i]
            for j in range(k, n):
                val = row[j] % MOD
                if val != 0:
                    v = vp_int(val, p)
                    if v < best_v:
                        best_v = v; br = i; bc = j
                        if best_v == 0:
                            break
            if best_v == 0:
                break
        if best_v >= M - 4:
            alphas.append(None); break
        if br != k:
            A[k], A[br] = A[br], A[k]
        if bc != k:
            for i in range(n):
                A[i][k], A[i][bc] = A[i][bc], A[i][k]
        alphas.append(best_v - shift)
        piv_u = A[k][k] // (p ** best_v)
        inv_piv_u = pow(piv_u % MOD, -1, MOD)
        for i in range(k + 1, n):
            ai = A[i][k] % MOD
            if ai == 0:
                continue
            mult = ((ai // (p ** best_v)) * inv_piv_u) % MOD
            row_i = A[i]; row_k = A[k]
            for j in range(k, n):
                row_i[j] = (row_i[j] - mult * row_k[j]) % MOD
    pos = sum(x for x in alphas if x is not None and x > 0)
    neg = sum(-x for x in alphas if x is not None and x < 0)
    return pos, neg, alphas

def asymptotic_surplus_from_probe(r_target: int, a1: int, a2: int, a3: int, p_probe: int = 37, inject_Wk: bool = True, u_min_target: float = 0.24):
    n_unit = 2 * a1 + a2 + a3
    m3_unit = a1 + a2 + a3
    X_max = m3_unit / float(n_unit)
    u_zone1 = 4.0 * X_max
    A_zone1 = ((12.0 - u_zone1) ** 2) / 24.0 if u_zone1 < 12.0 else 0.0

    # Cap max n at 150 for speed (at p=37, n=148 already reaches u = 0.250; at p=67, n=168 reaches u = 0.398!)
    u_eff_min = max(u_min_target, p_probe / 155.0)
    k_min = max(1, int(math.ceil(p_probe / (n_unit * u_zone1))))
    k_max = max(k_min + 2, int(math.ceil(p_probe / (n_unit * u_eff_min))))
    if k_max - k_min + 1 <= 16:
        k_list = list(range(k_min, k_max + 1))
    else:
        u_grid = np.linspace(p_probe / (n_unit * k_max), min(u_zone1 - 0.02, p_probe / (n_unit * k_min)), 15)
        k_set = {k_min, k_max}
        for ug in u_grid:
            if ug > 0:
                k_set.add(max(k_min, min(k_max, int(round(p_probe / (n_unit * ug))))))
        k_list = sorted(k_set)

    pts = [(u_zone1, max(0.0, 1.0 - u_zone1 / 12.0), 0.0)]
    for k in k_list:
        m1 = a1 * k; m2 = (a1 + a2) * k; m3 = (a1 + a2 + a3) * k
        n = n_unit * k
        u = p_probe / float(n)
        if u >= u_zone1:
            continue
        pos, neg, _ = build_and_snf_cascade_pM(r_target, m1, m2, m3, p_probe, inject_Wk=inject_Wk)
        pts.append((u, pos / float(n), neg / float(n)))

    pts.sort(key=lambda x: x[0])
    us = np.array([x[0] for x in pts])
    gs = np.array([x[1] for x in pts])
    es = np.array([x[2] for x in pts])

    A_ov = float(trapz_fn(gs, us)) + 0.5 * us[0] * gs[0]
    E_sampled = float(trapz_fn(es, us))
    e_plat_obs = float(np.max(es))
    E_cons = E_sampled + us[0] * e_plat_obs
    E_est = E_sampled + us[0] * float(es[0])
    A_tot = A_zone1 + A_ov
    return {
        "p_probe": p_probe,
        "ratio": f"{a1}:{a2}:{a3}",
        "m_ratio": f"({a1}k,{a1+a2}k,{a1+a2+a3}k) n={n_unit}k",
        "X_max": round(X_max, 4),
        "A_zone1": round(A_zone1, 4),
        "A_ov": round(A_ov, 4),
        "A_tot": round(A_tot, 4),
        "e_plat_obs": round(e_plat_obs, 4),
        "e_at_umin": round(float(es[0]), 4),
        "u_min": round(float(us[0]), 4),
        "E_cons": round(E_cons, 4),
        "E_est": round(E_est, 4),
        "Surplus_cons": round(A_tot - E_cons, 4),
        "Surplus_est": round(A_tot - E_est, 4),
    }

def compute_mpmath_c_inf_cascade(r_target: int, m1: int, m2: int, m3: int) -> float:
    K_frac = build_exact_cascade_Q(r_target, m1, m2, m3)
    n = len(K_frac)
    K_mp = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            f = K_frac[i][j]
            K_mp[i, j] = mp.mpf(f.numerator) / mp.mpf(f.denominator)
    dv = mp.det(K_mp)
    assert dv != 0
    return float(mp.log(abs(dv)) / (n * n))

if __name__ == "__main__":
    t_start = time.time()
    print("=== [1] Exact Rational Theorem Verification & Pure Natural p=67 Divisibility Check ===", flush=True)
    for r_t, label in [(3, "B_{p-7}"), (4, "B_{p-9}")]:
        K_q = build_exact_cascade_Q(r_t, 3, 4, 6)
        det_q = exact_det_QQ(K_q)
        v67_num = vp_int(det_q.numerator, 67)
        v67_den = vp_int(det_q.denominator, 67)
        pos67, neg67, _ = build_and_snf_cascade_pM(r_t, 3, 4, 6, 67, inject_Wk=False)
        assert pos67 == 3 and neg67 == 0 and v67_num == 3 and v67_den == 0
        print(f"  [r={r_t} ({label})] (3,4,6) n=9: det != 0, PURE NATURAL p=67 (|S_67|=6) -> 67^3 | num(det K), SNF_67=(+3, -0)!", flush=True)

    print("\n=== [2] Full 2D Ratio Grid m1 : (m2-m1) : (m3-m2) for r=3 (B_{p-7}) down to Multi-Period Folding u=0.24 (p=37) ===", flush=True)
    candidates_r3 = [
        (1, 0, 0),                      # X_max = 0.500
        (4, 0, 1), (4, 1, 0),           # X_max = 0.556
        (3, 0, 1), (3, 1, 0),           # X_max = 0.571
        (2, 0, 1), (2, 1, 0),           # X_max = 0.600
        (3, 0, 2), (3, 1, 1), (3, 2, 0),# X_max = 0.625
        (1, 0, 1), (1, 1, 0), (2, 1, 1),# X_max = 0.667
        (2, 0, 3), (2, 1, 2), (2, 2, 1),# X_max = 0.714
        (1, 0, 2), (1, 1, 1), (1, 2, 0),# X_max = 0.750
        (1, 0, 3), (1, 1, 2), (1, 3, 0),# X_max = 0.800
        (1, 0, 4), (1, 0, 6),           # X_max = 0.833, 0.875
    ]
    grid_r3 = []
    for (a1, a2, a3) in candidates_r3:
        res = asymptotic_surplus_from_probe(3, a1, a2, a3, p_probe=37, inject_Wk=True, u_min_target=0.24)
        grid_r3.append(res)
        print(
            f"  ratio={res['ratio']:5s} ({res['m_ratio']:19s}) | X_max={res['X_max']:.3f} | A_Z1={res['A_zone1']:.4f}, A_tot={res['A_tot']:.4f} | "
            f"e_plat={res['e_plat_obs']:.3f}, e(u_min)={res['e_at_umin']:.3f} | E_cons={res['E_cons']:.4f}, E_est={res['E_est']:.4f} | "
            f"Surp_cons={res['Surplus_cons']:+.4f}, Surp_est={res['Surplus_est']:+.4f}",
            flush=True,
        )

    top4_r3 = sorted(grid_r3, key=lambda x: x["Surplus_est"], reverse=True)[:4]
    print(f"\n  >>> GLOBAL OPTIMUM Construct-1 for B_{{p-7}}: {top4_r3[0]['ratio']} -> Surp_est = {top4_r3[0]['Surplus_est']:+.4f} (Surp_cons = {top4_r3[0]['Surplus_cons']:+.4f})", flush=True)

    print("\n=== [3] Pure Natural Zero-Intervention p = 67 Cross-Verification of Top 4 Ratios for r=3 (B_{p-7}) ===", flush=True)
    p67_cross = []
    for item in top4_r3:
        a1, a2, a3 = [int(x) for x in item["ratio"].split(":")]
        res67 = asymptotic_surplus_from_probe(3, a1, a2, a3, p_probe=67, inject_Wk=False, u_min_target=0.38)
        p67_cross.append(res67)
        print(f"  [PURE NATURAL p=67] ratio={res67['ratio']:5s} | A_tot={res67['A_tot']:.4f}, e_plat={res67['e_plat_obs']:.3f}, E_cons={res67['E_cons']:.4f} | Surp_cons={res67['Surplus_cons']:+.4f}", flush=True)

    print("\n=== [4] Terminal Index Scaling Law: r=2 (B_{p-5}), r=3 (B_{p-7}), r=4 (B_{p-9}), r=5 (B_{p-11}) ===", flush=True)
    scaling = {}
    for r_t, name in [(2, "B_{p-5}"), (3, "B_{p-7}"), (4, "B_{p-9}"), (5, "B_{p-11}")]:
        sub = []
        for (a1, a2, a3) in [(1, 0, 0), (3, 0, 1), (2, 0, 1), (1, 0, 1), (1, 0, 2), (1, 0, 3)]:
            res = asymptotic_surplus_from_probe(r_t, a1, a2, a3, p_probe=37, inject_Wk=True, u_min_target=0.24)
            sub.append(res)
        best_s = max(sub, key=lambda x: x["Surplus_est"])
        # Also verify r=4 best on REAL W_9 prime p=67 with ZERO intervention!
        nat67 = None
        if r_t in (3, 4):
            ba1, ba2, ba3 = [int(x) for x in best_s["ratio"].split(":")]
            nat67 = asymptotic_surplus_from_probe(r_t, ba1, ba2, ba3, p_probe=67, inject_Wk=False, u_min_target=0.38)
        scaling[name] = {"r": r_t, "full_100": sub[0], "best": best_s, "natural_p67": nat67}
        nat_str = f" | PureNat_p67 Surp_cons={nat67['Surplus_cons']:+.4f}" if nat67 else ""
        print(
            f"  [r={r_t} ({name:8s})] Full(1:0:0): e_plat={sub[0]['e_plat_obs']:.3f}, Surp_est={sub[0]['Surplus_est']:+.4f} | "
            f"Best({best_s['ratio']}): X_max={best_s['X_max']:.3f}, A_tot={best_s['A_tot']:.4f}, e_plat={best_s['e_plat_obs']:.3f}, E_est={best_s['E_est']:.4f} -> Surp_est={best_s['Surplus_est']:+.4f} (cons={best_s['Surplus_cons']:+.4f}){nat_str}",
            flush=True,
        )

    print("\n=== [5] Finite-n Full-Prime-Sum + 100d mpmath Table for Champion Construct-1 Ratios (r=3 B_{p-7} & r=4 B_{p-9}) ===", flush=True)
    ba1, ba2, ba3 = [int(x) for x in top4_r3[0]["ratio"].split(":")]
    finite_table = []
    for r_t, label, (ca1, ca2, ca3), k_vals in [
        (3, f"B_{{p-7}} [{ba1}:{ba2}:{ba3}]", (ba1, ba2, ba3), [2, 3, 4, 6]),
        (3, "B_{p-7} [3:0:1]",                (3, 0, 1),       [2, 3, 4, 6]),
        (4, "B_{p-9} [2:0:1]",                (2, 0, 1),       [2, 3, 5]),
    ]:
        for k in k_vals:
            m1 = ca1 * k; m2 = (ca1 + ca2) * k; m3 = (ca1 + ca2 + ca3) * k
            n = m1 + m3
            if n > 45:
                continue
            e_s = 0.0; a_ov_s = 0.0
            for p in sp.primerange(2, 4 * m3 + 1):
                _, neg_r, _ = build_and_snf_cascade_pM(r_t, m1, m2, m3, p, inject_Wk=False)
                e_s += neg_r * math.log(p)
                if p > max(m3, 2 * r_t + 3):
                    pos_w, _, _ = build_and_snf_cascade_pM(r_t, m1, m2, m3, p, inject_Wk=True)
                    a_ov_s += pos_w * math.log(p)
            a_gt4_s = 0.0
            for p in sp.primerange(4 * m3 + 1, 12 * n + 10):
                sp_len = (p - 1) // 3 - (p // 4)
                if n > sp_len:
                    a_gt4_s += (n - sp_len) * math.log(p)
            nn = float(n * n)
            c_inf = compute_mpmath_c_inf_cascade(r_t, m1, m2, m3)
            a_all = (a_gt4_s + a_ov_s) / nn
            e_all = e_s / nn
            surp = a_all - e_all - c_inf
            row_rec = {"label": label, "r": r_t, "m": [m1, m2, m3], "n": n, "A_tot": round(a_all, 4), "E_SNF": round(e_all, 4), "A_minus_E": round(a_all - e_all, 4), "C_inf": round(c_inf, 5), "Surplus": round(surp, 4)}
            finite_table.append(row_rec)
            print(f"  {label:18s} | ({m1:2d},{m2:2d},{m3:2d}) n={n:2d} | A_Wk={a_all:.4f} | E_SNF={e_all:.4f} | A-E={a_all-e_all:+.4f} | C_inf={c_inf:+.5f} | Surplus={surp:+.4f}", flush=True)

    out_json = str(__import__("pathlib").Path(__file__).resolve().parent / "out_17_construct1_cascade.json")
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump({"grid_r3_p37": grid_r3, "top4_p67_natural": p67_cross, "scaling_r2_to_r5": scaling, "finite_table": finite_table}, f, indent=2)
    print(f"\nCompleted full Construct 1 audit in {time.time() - t_start:.1f}s! Saved to {out_json}", flush=True)
