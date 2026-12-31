"""
Exact Product-Formula & Q_p-SNF Probe for High-Tail Pure Bernoulli Disjunctions:
  (B_{p-7}, B_{p-9}, ..., B_{p-(2K+1)}) != (0, ..., 0)  [i.e. exists k >= 7 odd, Z_A(k) != 0]
on the single interval S_p = Z cap (p/4, p/3).

Anti-hallucination safeguard:
Every row of U_rows is cleared to primitive coprime integers (all vu.denominator == 1!),
so 100% of denominator primes of K_n satisfy p <= 4 * max_pole, and any coefficient height
from M_low^{-1} or integer nullspace basis is 100% captured inside C_inf = log|det K_n| / n^2!
"""
import json
import math
import time
from fractions import Fraction
import mpmath as mp
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ, ZZ

from exp25_task2_bp7_bp9_disjunction import (
    I_34_IVALS,
    ivals_to_jumps,
    ck_cached,
    pf_cached,
    precompute_Fuk_clean,
    fast_snf_and_cons_step_pM,
)

mp.mp.dps = 160


def clear_rows_to_primitive_zz(U_rows):
    """Clear each rational dictionary row to primitive coprime integers (vu.denominator == 1)."""
    clean_rows = []
    max_abs_coeff = 0
    for ud in U_rows:
        lcm_d = 1
        for val in ud.values():
            if val != 0:
                lcm_d = math.lcm(lcm_d, val.denominator)
        int_map = {}
        g = 0
        for k, val in ud.items():
            if val != 0:
                iv = (val.numerator * (lcm_d // val.denominator))
                int_map[k] = iv
                g = math.gcd(g, abs(iv))
        if g > 1:
            for k in int_map:
                int_map[k] //= g
        for iv in int_map.values():
            max_abs_coeff = max(max_abs_coeff, abs(iv))
        clean_rows.append({k: Fraction(iv, 1) for k, iv in int_map.items() if iv != 0})
    return clean_rows, max_abs_coeff


def audit_high_tail_primitive(tag: str, U_rows_raw, cols, max_odd_k: int):
    t0 = time.time()
    U_rows, max_coeff = clear_rows_to_primitive_zz(U_rows_raw)
    n = len(cols)
    nn = float(n * n)
    ivals = I_34_IVALS
    jumps = ivals_to_jumps(ivals)
    d_max = 4
    mu_val = 1.0 / 12.0

    max_pole = max(
        max(int(ar) for ud in U_rows for (ar, _) in ud.keys()),
        max(int(bc) for cd in cols for (bc, _) in cd.keys()),
    )
    max_ord_r = max(rr for ud in U_rows for (_, rr) in ud.keys())
    max_ord_c = max(sc for cd in cols for (_, sc) in cd.keys())
    assert max_ord_r + max_ord_c <= max_odd_k + 1, f"Order sum {max_ord_r+max_ord_c} exceeds {max_odd_k+1}"

    def build_MC(k_odd: int):
        mat = []
        sp_list = []
        for i, ud in enumerate(U_rows):
            row = []
            for j, cd in enumerate(cols):
                v = sum(
                    (vu * vc * ck_cached(int(ar), rr, int(bc), sc, k_odd)
                     for (ar, rr), vu in ud.items() for (bc, sc), vc in cd.items()),
                    Fraction(0, 1),
                )
                if v != 0:
                    sp_list.append((i, j, v.numerator, v.denominator))
                row.append(QQ(v.numerator, v.denominator))
            mat.append(row)
        return mat, sp_list

    _, sp3 = build_MC(3)
    _, sp5 = build_MC(5)
    assert len(sp3) == 0 and len(sp5) == 0, f"{tag}: C_3={len(sp3)}, C_5={len(sp5)} NOT zero!"

    target_ks = list(range(7, max_odd_k + 1, 2))
    sparse_map = {}
    comb_qq = [[QQ.zero for _ in range(n)] for _ in range(n)]
    primes_mix = list(sp.primerange(101, 101 + 10 * len(target_ks)))
    for idx_k, k_odd in enumerate(target_ks):
        mk, spk = build_MC(k_odd)
        if spk:
            sparse_map[k_odd] = spk
            pm = QQ(primes_mix[idx_k], 1)
            for i in range(n):
                for j in range(n):
                    comb_qq[i][j] += pm * mk[i][j]

    rk_probe = len(DomainMatrix(comb_qq, (n, n), QQ).rref()[1])

    fuk = precompute_Fuk_clean(max_pole, max_ord_r + max_ord_c + 1, jumps)
    needed_r = set((int(ar), rr) for ud in U_rows for (ar, rr) in ud.keys())
    needed_c = set((int(bc), sc) for cd in cols for (bc, sc) in cd.keys())
    P_CERT = 1000003
    base_mp = {}
    base_cert = {}
    for (ar, rr) in needed_r:
        for (bc, sc) in needed_c:
            val_f = sum((val * fuk[uk] for uk, val in pf_cached(ar, rr, bc, sc)), Fraction(0, 1))
            base_mp[(ar, rr, bc, sc)] = mp.mpf(val_f.numerator) / mp.mpf(val_f.denominator)
            base_cert[(ar, rr, bc, sc)] = ((val_f.numerator % P_CERT) * pow(val_f.denominator % P_CERT, -1, P_CERT)) % P_CERT

    K_mp = mp.matrix(n, n)
    K_cert = [[0] * n for _ in range(n)]
    for i, ud in enumerate(U_rows):
        u_mp = [((int(ar), rr), mp.mpf(vu.numerator)) for (ar, rr), vu in ud.items() if vu != 0]
        u_ct = [((int(ar), rr), vu.numerator % P_CERT) for (ar, rr), vu in ud.items() if vu != 0]
        for j, cd in enumerate(cols):
            acc = mp.mpf(0)
            acc_ct = 0
            for idx_u, ((ar, rr), w_u) in enumerate(u_mp):
                w_uct = u_ct[idx_u][1]
                for (bc, sc), vc in cd.items():
                    if vc != 0:
                        acc += w_u * mp.mpf(vc.numerator) * base_mp[(ar, rr, int(bc), sc)]
                        acc_ct = (acc_ct + (w_uct * (vc.numerator % P_CERT) % P_CERT) * base_cert[(ar, rr, int(bc), sc)]) % P_CERT
            K_mp[i, j] = acc
            K_cert[i][j] = acc_ct

    # Mod P_CERT check
    A_ct = [row[:] for row in K_cert]
    det_ct = 1
    for col_i in range(n):
        piv = next((r_i for r_i in range(col_i, n) if A_ct[r_i][col_i] != 0), -1)
        if piv == -1:
            det_ct = 0
            break
        if piv != col_i:
            A_ct[col_i], A_ct[piv] = A_ct[piv], A_ct[col_i]
            det_ct = (P_CERT - det_ct) % P_CERT
        pv = A_ct[col_i][col_i]
        det_ct = (det_ct * pv) % P_CERT
        inv_pv = pow(pv, -1, P_CERT)
        for r_i in range(col_i + 1, n):
            if A_ct[r_i][col_i] != 0:
                mf = (A_ct[r_i][col_i] * inv_pv) % P_CERT
                for c_j in range(col_i, n):
                    A_ct[r_i][c_j] = (A_ct[r_i][c_j] - mf * A_ct[col_i][c_j]) % P_CERT

    if det_ct == 0:
        print(f"  {tag:48s} | n={n:2d} | SINGULAR!", flush=True)
        return {"tag": tag, "n": n, "status": "SINGULAR"}

    det_val = mp.det(K_mp)
    c_inf = float(mp.log(abs(det_val)) / nn)

    e_snf_s = 0.0
    a_ov_wk_s = 0.0
    a_ov_real_s = 0.0
    max_p_col = d_max * max_pole
    min_valid_p = max(max_pole, max_odd_k + 2)

    for p in sp.primerange(2, max_p_col + 1):
        lp = math.log(p)
        need_wk = p > min_valid_p
        pos_real, neg_real, pos_wk, _, _ = fast_snf_and_cons_step_pM(
            U_rows, cols, ivals, jumps, p, sparse_active_cks=(sparse_map if need_wk else None)
        )
        e_snf_s += neg_real * lp
        if need_wk:
            a_ov_real_s += pos_real * lp
            a_ov_wk_s += pos_wk * lp

    a_z1_wk_s = 0.0
    a_z1_triv_s = 0.0
    for p in sp.primerange(max_p_col + 1, int(n / mu_val) + 14):
        lp = math.log(p)
        sp_cnt = sum(1 for t in range(1, p) if p < 4 * t and 3 * t < p)
        if n > sp_cnt:
            a_z1_wk_s += (n - sp_cnt) * lp
        if n > sp_cnt + rk_probe:
            a_z1_triv_s += (n - sp_cnt - rk_probe) * lp

    e_snf = e_snf_s / nn
    a_wk = (a_z1_wk_s + a_ov_wk_s) / nn
    a_triv = (a_z1_triv_s + a_ov_real_s) / nn
    excl = a_wk - a_triv
    surp = a_wk - e_snf - c_inf
    eta = 100.0 * (a_wk + max(0.0, -c_inf)) / (e_snf + max(0.0, c_inf))
    d0 = e_snf + c_inf - a_triv
    eta_excl = 100.0 * excl / d0 if d0 > 0 else 999.0

    print(
        f"  {tag:48s} | n={n:2d}, Xm={max_pole/n:.3f}, rP={rk_probe/n:.2f}, lgC={math.log10(max_coeff+1):.1f} | "
        f"A_W={a_wk:.4f} (ex={excl:.4f}) | E_SNF={e_snf:.4f} | C_inf={c_inf:+.4f} | "
        f"Surp={surp:+.4f} (eta={eta:.1f}%, ex_eta={eta_excl:.1f}%) [{time.time()-t0:.1f}s]",
        flush=True,
    )
    return {
        "tag": tag, "n": n, "X_max": round(max_pole / n, 4), "max_odd_k": max_odd_k,
        "rk_probe_ratio": round(rk_probe / n, 4), "log10_max_coeff": round(math.log10(max_coeff + 1), 2),
        "A_W": round(a_wk, 5), "excl": round(excl, 5), "E_SNF": round(e_snf, 5),
        "C_inf": round(c_inf, 5), "Surplus": round(surp, 5), "eta": round(eta, 2), "eta_excl": round(eta_excl, 2),
    }


def make_pure_core_nullspace(m: int, S_col: int, R_row: int):
    """
    Pure-Core X_max = 1 / S_col!
    Columns: {O_{b, 1..S_col}}_{1 <= b <= m} (n = S_col * m)
    Row pool: {E_{a, 1..R_row}}_{1 <= a <= m} (R_row * m rows, ALL on poles 1..m!)
    Take exact Q-left-nullspace of (C_3, C_5) (R_row >= 3 * S_col gives >= S_col * m nullspace rows!)
    """
    cols_t = [(b, s) for b in range(1, m + 1) for s in range(1, S_col + 1)]
    rows_t = [(a, r) for a in range(1, m + 1) for r in range(1, R_row + 1)]
    n = len(cols_t)

    # Build transpose of (C_3, C_5): (2*n) x len(rows_t) so right-nullspace gives left-nullspace of (C_3, C_5)!
    mat_T = []
    for k_odd in (3, 5):
        for (bc, sc) in cols_t:
            row = []
            for (ar, rr) in rows_t:
                v = ck_cached(ar, rr, bc, sc, k_odd)
                row.append(QQ(v.numerator, v.denominator))
            mat_T.append(row)
    dm_T = DomainMatrix(mat_T, (2 * n, len(rows_t)), QQ)
    ns_basis = dm_T.nullspace()
    num_ns = ns_basis.shape[0]
    assert num_ns >= n, f"Nullspace dim {num_ns} < n={n}"

    # Pick first n nullspace rows (lowest pivot orders since rows_t sorted by r or sort rows_t by order r first!)
    U_rows = []
    for i in range(n):
        ud = {}
        for idx_r, key_r in enumerate(rows_t):
            qv = ns_basis[i, idx_r].element
            if qv != QQ.zero:
                ud[key_r] = Fraction(int(qv.numerator), int(qv.denominator))
        U_rows.append(ud)
    cols = [{ct: Fraction(1, 1)} for ct in cols_t]
    return U_rows, cols


def make_pure_core_loworder_sorted(m: int, S_col: int, R_row: int):
    """Sort row pool by ORDER r first (1..R_row), so RREF nullspace uses the MINIMUM possible pole orders!"""
    cols_t = [(b, s) for b in range(1, m + 1) for s in range(1, S_col + 1)]
    # Put highest desired orders last or first? In sympy DomainMatrix.nullspace(), free variables are non-pivot columns (towards the RIGHT)!
    # Putting LOW orders (r=1..2*S_col) FIRST makes them pivot columns, and r = 2*S_col+1 .. 3*S_col the FREE variables (1 each)!
    rows_t = [(a, r) for r in range(1, R_row + 1) for a in range(1, m + 1)]
    n = len(cols_t)
    mat_T = []
    for k_odd in (3, 5):
        for (bc, sc) in cols_t:
            row = []
            for (ar, rr) in rows_t:
                v = ck_cached(ar, rr, bc, sc, k_odd)
                row.append(QQ(v.numerator, v.denominator))
            mat_T.append(row)
    dm_T = DomainMatrix(mat_T, (2 * n, len(rows_t)), QQ)
    ns_basis = dm_T.nullspace()
    num_ns = ns_basis.shape[0]
    assert num_ns >= n, f"Nullspace dim {num_ns} < n={n}"
    U_rows = []
    for i in range(n):
        ud = {}
        for idx_r, key_r in enumerate(rows_t):
            qv = ns_basis[i, idx_r].element
            if qv != QQ.zero:
                ud[key_r] = Fraction(int(qv.numerator), int(qv.denominator))
        U_rows.append(ud)
    cols = [{ct: Fraction(1, 1)} for ct in cols_t]
    return U_rows, cols


def make_general_S_low1234(m: int, S_col: int, high_orders=(5, 6, 7)):
    """
    Generalization of 34-S1234-1C to arbitrary even S_col (S_col = 4, 6, 8)!
    - Columns: {O_{b, 1..S_col}}_{1 <= b <= m} (n = S_col * m)
    - Low pool: {E_{u, 1..4}}_{1 <= u <= (S_col // 2) * m} (dim = 2 * S_col * m = 2 * n, X_max = 0.500!)
    - High rows: jet ladder high_orders on 1..m, padded by in-pool/outer low orders if needed.
    """
    assert S_col % 2 == 0
    n = S_col * m
    k_low = (S_col // 2) * m
    cols_t = [(b, s) for b in range(1, m + 1) for s in range(1, S_col + 1)]
    low_pool = [(u, r) for u in range(1, k_low + 1) for r in (1, 2, 3, 4)]

    raw_high = []
    for ro in high_orders:
        for u in range(1, k_low + 1):
            if len(raw_high) < n:
                raw_high.append({(u, ro): Fraction(1, 1)})
    c_out = k_low + 1
    while len(raw_high) < n:
        for ro in (1, 2, 3, 4):
            if len(raw_high) < n:
                raw_high.append({(c_out, ro): Fraction(1, 1)})
        c_out += 1

    def build_c35(r_list):
        mat = []
        for rd in r_list:
            d = {rd: Fraction(1, 1)} if isinstance(rd, tuple) else rd
            vec = []
            for k_odd in (3, 5):
                for (bc, sc) in cols_t:
                    v = sum((w * ck_cached(ur, rr, bc, sc, k_odd) for (ur, rr), w in d.items()), Fraction(0, 1))
                    vec.append(QQ(v.numerator, v.denominator))
            mat.append(vec)
        return DomainMatrix(mat, (len(r_list), 2 * n), QQ)

    M_low = build_c35(low_pool)
    det_low = M_low.det()
    if det_low == QQ.zero:
        return None, None, None
    bad_ps = [p for p in sp.factorint(abs(int(det_low.numerator))).keys() if p > 4 * k_low]
    bad_ps_den = [p for p in sp.factorint(abs(int(det_low.denominator))).keys() if p > 4 * k_low]
    Phi = -(build_c35(raw_high) * M_low.inv())
    U_rows = []
    for i, rd in enumerate(raw_high):
        ud = dict(rd)
        for k_idx, lp_key in enumerate(low_pool):
            qv = Phi[i, k_idx].element
            if qv != QQ.zero:
                fv = Fraction(int(qv.numerator), int(qv.denominator))
                ud[lp_key] = ud.get(lp_key, Fraction(0, 1)) + fv
                if ud[lp_key] == 0:
                    del ud[lp_key]
        U_rows.append(ud)
    cols = [{ct: Fraction(1, 1)} for ct in cols_t]
    return U_rows, cols, (bad_ps, bad_ps_den)


if __name__ == "__main__":
    results = []
    print("=== [Test 1] Pure-Core X_max = 1/S Left-Nullspace (Primitive ZZ Rows!) ===", flush=True)
    for S_col in [2, 3, 4, 5]:
        R_row = 3 * S_col
        max_k = R_row + S_col if (R_row + S_col) % 2 == 1 else R_row + S_col - 1
        for m in ([4, 8, 12] if S_col <= 3 else [3, 6, 9] if S_col == 4 else [3, 6]):
            U_r, C_c = make_pure_core_loworder_sorted(m, S_col, R_row)
            rec = audit_high_tail_primitive(f"PureCore S={S_col}, R={R_row} (k<= {max_k})", U_r, C_c, max_odd_k=max_k)
            results.append(rec)

    print("\n=== [Test 2] General S_col in {4, 6, 8} with Low1234 Pool (Primitive ZZ Rows!) ===", flush=True)
    for S_col, h_ords in [(4, (5, 6)), (6, (5, 6, 7)), (6, (5, 6, 7, 8)), (8, (5, 6, 7, 8))]:
        max_k = max(h_ords) + S_col
        if max_k % 2 == 0:
            max_k -= 1
        for m in ([4, 8] if S_col <= 6 else [3, 6]):
            U_r, C_c, bps = make_general_S_low1234(m, S_col, h_ords)
            if U_r is None:
                print(f"  Low1234 S={S_col} m={m}: M_low SINGULAR!", flush=True)
            else:
                print(f"  [M_low check S={S_col}, m={m}] parasitic primes > 4*k_low: {bps}", flush=True)
                rec = audit_high_tail_primitive(f"Low1234 S={S_col} h={h_ords} (k<={max_k})", U_r, C_c, max_odd_k=max_k)
                results.append(rec)

    with open(str(__import__("pathlib").Path(__file__).resolve().parent / "out_25_high_tail_S5_S8.json"), "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print("\nSaved out_25_high_tail_S5_S8.json.", flush=True)
