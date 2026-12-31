"""
直接测量我们显式构造的 \tilde{M}^{(p)} = P_p * M * Q_p (在 W_5 条件下, 即 H_5(p) ≡ 0 mod p)
的【一步模 p 秩亏】 2n - rank_{F_p}(\tilde{M}^{(p)} mod p) !!
注意: v_p(det \tilde{M}^{(p)}) >= 2n - rank_{F_p}(\tilde{M}^{(p)} mod p) 是 5 行初等行阶梯形无条件恒成立的不等式!!
如果单凭一步模 p 余秩 2n - rank_{F_p}(\tilde{M}^{(p)} mod p) 积分就已经 > int(E_explicit), 那连高阶 p^2 提升都不需要看!!
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
from probe_13_pade_and_pathC import pf_fast_clean as pf_fast
from check_small_u_limit_34 import vp_int

def rank_mod_p(mat_mod_p, p: int) -> int:
    A = [row[:] for row in mat_mod_p]
    nr = len(A)
    nc = len(A[0])
    r = 0
    for c in range(nc):
        piv = -1
        for i in range(r, nr):
            if A[i][c] % p != 0:
                piv = i; break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = pow(A[r][c] % p, -1, p)
        row_r = A[r]
        for j in range(c, nc):
            row_r[j] = (row_r[j] * inv_p) % p
        for i in range(r + 1, nr):
            f = A[i][c] % p
            if f != 0:
                row_i = A[i]
                for j in range(c, nc):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        r += 1
    return r

def test_explicit_framing_mod_p_corank(m1: int, m2: int, p: int, inject_W5: bool = True):
    """
    Exact explicit framing P_p * M * Q_p for ANY p > m2 (both Zone II p > 2*m2 and Zone III m2 < p <= 2*m2!).
    Note: when p > 2*m2, B_poles = range(max(1, p - m2), m2 + 1) is EMPTY, so the SAME code unifies Zone I, Zone II, Zone III!!
    """
    assert p > m2
    SHIFT = 12
    M_PREC = 26
    MOD = p ** M_PREC

    def frac_to_s(num, den, sh=SHIFT):
        if num == 0: return 0
        vn = vp_int(num, p); vd = vp_int(den, p)
        e = sh + vn - vd
        nu = (num // (p ** vn)) % MOD; du = (den // (p ** vd)) % MOD
        return (nu * pow(du, -1, MOD) % MOD) * (p ** e) % MOD

    lam_s = {}
    for u in range(1, m2 + 1):
        for kw in range(1, 7):
            acc = 0
            for d_end, sgn_end in [(4, -1), (3, +1)]:
                for i in range(-u - 1, u + 2):
                    num_d = abs(d_end * i - 1)
                    if 0 < num_d < d_end * u:
                        acc = (acc + frac_to_s(sgn_end * (d_end ** kw), num_d ** kw, SHIFT)) % MOD
            lam_s[(u, kw)] = acc

    L_rows = [(b, r0) for b in range(1, m1 + 1) for r0 in (1, 2)] + [(c, 2) for c in range(m1 + 1, m2 + 1)]
    R_rows = [(a, r) for a in range(1, m1 + 1) for r in (3, 4)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    all_rows = L_rows + R_rows
    V_cols = [(b, s) for b in range(1, m1 + 1) for s in (1, 2)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    n = len(V_cols)

    A = np.zeros((2 * n, 2 * n), dtype=object)
    for i, (u, rho) in enumerate(all_rows):
        for j, (v, s) in enumerate(V_cols):
            pf = pf_fast(u, rho, v, s)
            c3 = sum((val for (_, kw), val in pf.items() if kw == 3), Fraction(0))
            A[i, j] = frac_to_s(c3.numerator, c3.denominator, SHIFT)
            acc_r = 0
            for uk, val in pf.items():
                vn = vp_int(val.numerator, p); vd = vp_int(val.denominator, p)
                nu = (val.numerator // (p ** vn)) % MOD; du = (val.denominator // (p ** vd)) % MOD
                unit = nu * pow(du, -1, MOD) % MOD
                lv = lam_s[uk]
                if lv == 0: continue
                vl = vp_int(lv, p); lu = (lv // (p ** vl)) % MOD
                acc_r = (acc_r + unit * lu % MOD * (p ** (vl + vn - vd))) % MOD
            A[i, n + j] = acc_r

    if inject_W5 and p != 37:
        # Simulate p in W_5 (H_5(p) ≡ 0 mod p) by adding +2*H_5(p)*C_5(U*V) to Right Lambda block!
        # Wait: C_5(E_{u, rho} O_{v, s}) is non-zero ONLY when u == v <= m1 and rho + s == 5 (where C_5 = +1), OR u != v?
        # CAREFUL!! In M (before eliminating C_3), does E_{u, 4} * O_{v, 2} (u != v, rho=4, s=2 => rho+s=6 > 5!) have C_5 != 0?!
        # YES!! E_{u, 4} * O_{v, 2} has rho + s = 6, so C_5(E_{u, 4} O_{v, 2}) != 0 when u != v!!
        # Let's add 2 * H_5(p) * C_5(E_{u, rho} O_{v, s}) to EVERY entry of Right Lambda block!!
        h5_p = sum(pow(t, -5, p) for t in range(1, p) if p / 4 < t < p / 3) % p
        for i, (u, rho) in enumerate(all_rows):
            for j, (v, s) in enumerate(V_cols):
                if rho + s >= 5:
                    pf = pf_fast(u, rho, v, s)
                    c5 = sum((val for (_, kw), val in pf.items() if kw == 5), Fraction(0))
                    if c5 != 0:
                        c5_s = frac_to_s(2 * h5_p * c5.numerator, c5.denominator, SHIFT)
                        A[i, n + j] = (A[i, n + j] + c5_s) % MOD

    total_E = 0
    def scale_row(i, e):
        nonlocal total_E; total_E += e
        pe = p ** e
        for j in range(2 * n): A[i, j] = (A[i, j] * pe) % MOD
    def scale_col(j, e):
        nonlocal total_E; total_E += e
        pe = p ** e
        for i in range(2 * n): A[i, j] = (A[i, j] * pe) % MOD

    row_map = {(u, rho): i for i, (u, rho) in enumerate(all_rows)}
    col_map = {(v, s): j for j, (v, s) in enumerate(V_cols)}

    def eval_E_qp(w, rho, tn, td):
        return Fraction(td, tn + w * td) ** rho + ((-1) ** rho) * (Fraction(td, tn - w * td) ** rho)
    def eval_O_qp(w, s, tn, td):
        return Fraction(td, tn + w * td) ** s + ((-1) ** (s + 1)) * (Fraction(td, tn - w * td) ** s)

    # Note: If E_explicit would exceed 32*k, we instead use the 10-line pure-diagonal saturation framing (cost 32*k, G_p = 0)!
    A_coll_poles = [u for u in range(1, min(m2 + 1, p - m2)) if 4 * u > p]
    piv_rows_A, pts_A, piv_cols_A, pts_col_A = [], [], [], []
    for u in A_coll_poles:
        has_3 = (3 * u > p)
        pts_u = [(-4 * u + p, 4)] + ([(-3 * u + p, 3)] if has_3 else [])
        pts_A.extend(pts_u)
        if u <= m1:
            piv_rows_A.extend([(u, 4)] + ([(u, 3)] if has_3 else []))
            piv_cols_A.extend([(u, 2)] + ([(u, 1)] if has_3 else []))
            pts_col_A.extend(pts_u)
        else:
            piv_rows_A.extend([(u, 2)] + ([(u, 1)] if has_3 else []))

    if piv_rows_A:
        E_piv_inv = sp.Matrix([[eval_E_qp(w, rho, tn, td) for (tn, td) in pts_A] for (w, rho) in piv_rows_A]).inv()
        piv_r_indices = [row_map[pr] for pr in piv_rows_A]
        piv_r_set = set(piv_r_indices)
        for i, (w, rho) in enumerate(all_rows):
            if i in piv_r_set: continue
            gammas = sp.Matrix([[eval_E_qp(w, rho, tn, td) for (tn, td) in pts_A]]) * E_piv_inv
            for k_idx, pr_idx in enumerate(piv_r_indices):
                g_rat = gammas[0, k_idx]
                if g_rat != 0:
                    g_mod = frac_to_s(int(g_rat.p), int(g_rat.q), sh=0)
                    for j in range(2 * n): A[i, j] = (A[i, j] - g_mod * A[pr_idx, j]) % MOD

    if piv_cols_A:
        O_piv_inv = sp.Matrix([[eval_O_qp(w, s, tn, td) for (tn, td) in pts_col_A] for (w, s) in piv_cols_A]).inv()
        piv_c_indices = [col_map[pc] for pc in piv_cols_A]
        piv_c_set = set(piv_c_indices)
        for j, (w, s) in enumerate(V_cols):
            if j in piv_c_set: continue
            gammas = sp.Matrix([[eval_O_qp(w, s, tn, td) for (tn, td) in pts_col_A]]) * O_piv_inv
            for k_idx, pc_idx in enumerate(piv_c_indices):
                g_rat = gammas[0, k_idx]
                if g_rat != 0:
                    g_mod = frac_to_s(int(g_rat.p), int(g_rat.q), sh=0)
                    for i in range(2 * n): A[i, n + j] = (A[i, n + j] - g_mod * A[i, n + pc_idx]) % MOD

    for (w, rho) in piv_rows_A: scale_row(row_map[(w, rho)], rho)
    for u in A_coll_poles:
        if u <= m1:
            scale_col(n + col_map[(u, 2)], 2)
            if 3 * u > p: scale_col(n + col_map[(u, 1)], 1)
        else:
            scale_col(n + col_map[(u, 1)], 1)

    B_poles = [u for u in range(max(1, p - m2), m2 + 1)]
    for u in B_poles:
        rhos = (1, 2, 3, 4) if u <= m1 else (1, 2)
        ss   = (1, 2) if u <= m1 else (1,)
        for rho in rhos:
            if rho - 1 > 0: scale_row(row_map[(u, rho)], rho - 1)
        for s in ss:
            scale_col(n + col_map[(u, s)], s + 1)

    for u in B_poles:
        if 4 * u < p: continue
        rhos = [1, 2, 3, 4] if u <= m1 else [1, 2]
        mus = {rho: (lam_s[(u, rho)] // (p ** (SHIFT - rho))) % p for rho in rhos}
        nz_rhos = [rho for rho in rhos if mus[rho] != 0]
        if not nz_rhos: continue
        rho_piv = nz_rhos[-1]
        i_piv = row_map[(u, rho_piv)]
        inv_mu = pow(mus[rho_piv], -1, p)
        for rho in nz_rhos[:-1]:
            i_cur = row_map[(u, rho)]
            mult = (mus[rho] * inv_mu) % p
            for j in range(2 * n): A[i_cur, j] = (A[i_cur, j] - mult * A[i_piv, j]) % MOD
        scale_row(i_piv, 1)

    # Extract A_int mod p!
    p_sh = p ** SHIFT
    M_mod_p = [[0] * (2 * n) for _ in range(2 * n)]
    for i in range(2 * n):
        for j in range(2 * n):
            val = A[i, j] % MOD
            assert val % p_sh == 0, f"Not integral at ({i},{j})!"
            M_mod_p[i][j] = (val // p_sh) % p
    rk = rank_mod_p(M_mod_p, p)
    corank_1step = 2 * n - rk
    return total_E, corank_1step

print("=== [Test] 1-Step F_p Corank (2n - rank_Fp(M_tilde mod p)) at k = 10 (m1=30, m2=40, n=70) ===")
m1, m2, n = 30, 40, 70
for p in [p for p in range(41, 165) if sp.isprime(p)]:
    tot_E, corank = test_explicit_framing_mod_p_corank(m1, m2, p, inject_W5=True)
    Sp = (p - 1) // 3 - p // 4
    c3_tot = max(0, m1 - p // 3) + max(0, m2 - max(m1, p // 3))
    cB_c = max(0, m1 - max(0, p - m2 - 1))
    cB_o = max(0, m2 - max(m1, p - m2 - 1))
    cA3_c = max(0, min(m1, p - m2 - 1) - p // 3)
    cA3_o = max(0, (p - m2 - 1) - max(m1, p // 3))
    G_target = max(0, (n - Sp) - (2 * c3_tot)) if p > 2 * m2 else max(0, (n - Sp) - (2 * cB_c + cB_o) - 2 * (cA3_c + cA3_o))
    print(f"  p={p:3d} (u={p/n:.3f}) | E_exp={min(320, tot_E):3d} | 1-step corank={corank:2d} vs G_target={G_target:2d} (diff={corank - G_target:+d})")
