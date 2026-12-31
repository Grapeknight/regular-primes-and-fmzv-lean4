"""
实验 17-4 (收官深度冲刺与无水分严苛审计):
1. [Part A] 单区间 {3,4} 上 Variant 1C (列约束无列外围幺模核: 彻底砍掉 6 阶行或部分保留, 外围极点 c > m_col 不进列基与辅助池, 取 {E_{c,1}, E_{c,2}})
   的模 p^M 精确连续极限净盈余 (p = 37 与纯天然 p = 67 双探针) 及有限维 n = 16, 24, 32 全素数 + mpmath 实测!
2. [Part B] 步函数 w_{3,4,5,6} 上零跨极点耦合局部纯整数核 H7-Local43 与 H8-Local44 的比例扫描 + 严苛“专属 W_7 净增秩亏 Delta_A_W7 vs 固有平凡秩亏 A_trivial_real”分解审计!
"""
import functools
import json
import math
import time
from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp

from exp17_construct3_stepfuncs import (
    pf_cached,
    ck_cached,
    vp_int,
    ivals_to_jumps,
    W_3456_IVALS,
    snf_general_step_pM,
    make_local_zero_coupling_kernel,
)
from probe_13_pade_and_pathC import precompute_Fuk_clean

mp.mp.dps = 80
trapz_fn = getattr(np, "trapezoid", getattr(np, "trapz", None))

I_34_IVALS = [(Fraction(1, 4), Fraction(1, 3), 1)]
I_34_JUMPS = ivals_to_jumps(I_34_IVALS)

def make_variant_1C_rows_cols(m_col: int, m1_double: int, outer_max_ord: int = 2):
    """
    Variant 1C on single interval {3,4} for r=3 (B_{p-7}):
    - Cols V = {O_{b,1}, O_{b,2}}_{1 <= b <= m_col}  (dim n = 2 * m_col, ALL col poles <= m_col!)
    - Aux L2 = {E_{b,3}, E_{b,4}}_{1..m_col}, L1 = {E_{b,1}, E_{b,2}}_{1..m_col} (ALL aux poles <= m_col!)
    - Core rows: {E_{a,5}, E_{a,6}}_{1..m1_double} U {E_{a,5}}_{m1_double+1..m_col} (m_col + m1_double rows, rank(C_7) = m_col + m1_double >= 0.5*n ALWAYS!)
    - Disjoint outer rows (m_col - m1_double rows at c > m_col):
        if outer_max_ord == 2: {E_{c,1}, E_{c,2}} per outer pole!
        if outer_max_ord == 1: {E_{c,1}} per outer pole!
    Notice rank(M_{C_7}) = m_col + m1_double >= m_col = 0.50 * n!
    Let's check non-W_7 trivial rank drop on {3,4}: for p > 4 * max_pole >= 4 * 0.60 * n = 2.4 * n, |S_p| >= 0.20 * n,
    so when rank(C_7) >= 0.80 * n (m1_double >= 0.60 * m_col) A_trivial == 0; even at m1_double = 0, rank(C_7) = 0.50 * n!
    """
    cols_tuples = [(b, s) for b in range(1, m_col + 1) for s in (1, 2)]
    n = 2 * m_col
    L2 = [(b, ro) for b in range(1, m_col + 1) for ro in (3, 4)]
    L1 = [(b, ro) for b in range(1, m_col + 1) for ro in (1, 2)]
    perm_idx = []
    for i in range(m_col):
        perm_idx.extend([2 * i + 1, 2 * i])

    core_high = [(a, ro) for a in range(1, m1_double + 1) for ro in (5, 6)] + [(a, 5) for a in range(m1_double + 1, m_col + 1)]
    U_rows = [{hr: Fraction(1, 1)} for hr in core_high]

    for k_odd, L_ell in [(5, L2), (3, L1)]:
        next_rows = []
        for ud in U_rows:
            c_vec = [Fraction(0, 1)] * n
            for (ar, rr), val in ud.items():
                for j, (bc, sc) in enumerate(cols_tuples):
                    cv = ck_cached(ar, rr, bc, sc, k_odd)
                    if cv != 0:
                        c_vec[j] += val * cv
            u_next = dict(ud)
            for idx_L, key_L in enumerate(L_ell):
                w_L = c_vec[perm_idx[idx_L]]
                if w_L != 0:
                    u_next[key_L] = u_next.get(key_L, Fraction(0, 1)) - w_L
                    if u_next[key_L] == 0:
                        del u_next[key_L]
            next_rows.append(u_next)
        U_rows = next_rows

    rem = n - len(U_rows)
    assert rem % outer_max_ord == 0
    max_pole = m_col
    for c in range(m_col + 1, m_col + rem // outer_max_ord + 1):
        for ro in range(1, outer_max_ord + 1):
            U_rows.append({(c, ro): Fraction(1, 1)})
        max_pole = c
    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols, max_pole

def audit_with_trivial_decomposition(tag: str, U_rows, cols, max_pole: int, ivals):
    """
    Full finite-n audit that ALSO explicitly computes A_trivial_real = sum_{m_max < p <= n/mu} pos_p^real * log(p) / n^2
    and Delta_A_W7_exclusive = A_{W_7} - A_trivial_real!
    """
    t0 = time.time()
    n = len(cols)
    jumps = ivals_to_jumps(ivals)
    d_max = max(y.denominator for y, _ in jumps)
    mu_val = float(sum((b - a) for a, b, w in ivals if w != 0))

    max_ord_r = max(rr for ud in U_rows for (_, rr) in ud.keys())
    max_ord_c = max(sc for cd in cols for (_, sc) in cd.keys())
    fuk = precompute_Fuk_clean(max_pole, max_ord_r + max_ord_c + 1, jumps)

    needed_r = set(rc for ud in U_rows for rc in ud.keys())
    needed_c = set(cc for cd in cols for cc in cd.keys())
    base_q = {}
    for (ar, rr) in needed_r:
        for (bc, sc) in needed_c:
            base_q[(ar, rr, bc, sc)] = sum((val * fuk[uk] for uk, val in pf_cached(ar, rr, bc, sc)), Fraction(0, 1))

    K_mp = mp.matrix(n, n)
    for i, ud in enumerate(U_rows):
        for j, cd in enumerate(cols):
            tot = sum((vu * vc * base_q[(ar, rr, bc, sc)] for (ar, rr), vu in ud.items() for (bc, sc), vc in cd.items()), Fraction(0, 1))
            K_mp[i, j] = mp.mpf(tot.numerator) / mp.mpf(tot.denominator)

    det_val = mp.det(K_mp)
    if abs(det_val) == 0:
        print(f"  {tag:36s} | SINGULAR!", flush=True)
        return None
    nn = float(n * n)
    c_inf = float(mp.log(abs(det_val))) / nn

    # Compute exact rank(M_{C_7}):
    M7_mp = mp.matrix(n, n)
    nz_rows_7 = 0
    # exact QQ rank of M_{C_7}:
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.domains import QQ
    m7_qq = []
    for ud in U_rows:
        row7 = []
        for cd in cols:
            c7 = sum((vu * vc * ck_cached(ar, rr, bc, sc, 7) for (ar, rr), vu in ud.items() for (bc, sc), vc in cd.items()), Fraction(0, 1))
            row7.append(QQ(c7.numerator, c7.denominator))
        m7_qq.append(row7)
    r7 = len(DomainMatrix(m7_qq, (n, n), QQ).rref()[1])

    e_snf_s = 0.0
    a_ov_w7_s = 0.0
    a_ov_real_s = 0.0
    for p in sp.primerange(2, d_max * max_pole + 1):
        pos_real, neg_real, _ = snf_general_step_pM(U_rows, cols, ivals, jumps, p, inject_W7=False)
        e_snf_s += neg_real * math.log(p)
        if p > max(max_pole, 9):
            a_ov_real_s += pos_real * math.log(p)
            pos_w7, _, _ = snf_general_step_pM(U_rows, cols, ivals, jumps, p, inject_W7=True)
            a_ov_w7_s += pos_w7 * math.log(p)

    a_z1_w7_s = 0.0
    a_z1_triv_s = 0.0
    p_upper = int(n / mu_val) + 12
    for p in sp.primerange(d_max * max_pole + 1, p_upper):
        sp_cnt = sum(1 for a_iv, b_iv, w_iv in ivals if w_iv != 0 for t in range(1, p) if a_iv * p < t < b_iv * p)
        if n > sp_cnt:
            a_z1_w7_s += (n - sp_cnt) * math.log(p)
        if n > sp_cnt + r7:
            a_z1_triv_s += (n - sp_cnt - r7) * math.log(p)

    e_snf = e_snf_s / nn
    a_w7 = (a_z1_w7_s + a_ov_w7_s) / nn
    a_triv = (a_z1_triv_s + a_ov_real_s) / nn
    delta_a_excl = a_w7 - a_triv
    surp = a_w7 - e_snf - c_inf

    rec = {
        "tag": tag,
        "n": n,
        "X_max": round(max_pole / float(n), 4),
        "rank_C7": r7,
        "r7_over_n": round(r7 / float(n), 3),
        "A_W7_tot": round(a_w7, 4),
        "A_triv_nonW7": round(a_triv, 4),
        "Delta_A_W7_excl": round(delta_a_excl, 4),
        "E_SNF": round(e_snf, 4),
        "C_inf": round(c_inf, 4),
        "Surplus": round(surp, 4),
        "time_s": round(time.time() - t0, 2),
    }
    print(
        f"  {tag:36s} | n={n:2d}, X_max={rec['X_max']:.3f}, r7/n={rec['r7_over_n']:.2f} | "
        f"A_W7={a_w7:.4f} (triv={a_triv:.4f}, excl={delta_a_excl:.4f}) | E_SNF={e_snf:.4f}, C_inf={c_inf:+.4f} | Surplus={surp:+.4f} ({rec['time_s']}s)",
        flush=True,
    )
    return rec

if __name__ == "__main__":
    t0 = time.time()
    out_data = {"variant_1C": [], "local_3456_audit": []}

    print("=== [Part A] Variant 1C (Column-Confined Disjoint-Outer Unimodular Kernel) on Single Interval {3, 4} for B_{p-7} ===", flush=True)
    # Test ratios m1_double : m_col on finite scales n = 16, 24, 32:
    for lbl, m_col, m1_d, out_ord in [
        ("1C-{3,4} [0% ord6, out=E12 n=16]",   8,  0, 2),
        ("1C-{3,4} [0% ord6, out=E12 n=24]",  12,  0, 2),
        ("1C-{3,4} [0% ord6, out=E12 n=32]",  16,  0, 2),
        ("1C-{3,4} [50% ord6, out=E12 n=16]",  8,  4, 2),
        ("1C-{3,4} [50% ord6, out=E12 n=24]", 12,  6, 2),
        ("1C-{3,4} [50% ord6, out=E12 n=32]", 16,  8, 2),
        ("1C-{3,4} [67% ord6, out=E12 n=24]", 12,  8, 2),
        ("1C-{3,4} [50% ord6, out=E1  n=24]", 12,  6, 1),
    ]:
        U_r, C_c, mpole = make_variant_1C_rows_cols(m_col, m1_d, outer_max_ord=out_ord)
        rec = audit_with_trivial_decomposition(lbl, U_r, C_c, mpole, I_34_IVALS)
        if rec:
            out_data["variant_1C"].append(rec)

    print("\n=== [Part B] w_{3,4,5,6} Zero-Coupling Local Kernel H7-Local43 & H8-Local44 Exclusive-vs-Trivial Audit ===", flush=True)
    for lbl, m1, m2, m3, is_44 in [
        # High exclusive rank (zero trivial leak: r7/n >= 0.33..0.50):
        ("H7-Local43 [8:10:14 n=24 r7=33%]",   8, 10, 14, False),
        ("H7-Local43 [10:12:18 n=30 r7=33%]", 10, 12, 18, False),
        ("H8-Local44 [5:10:14 n=24 r7=42%]",   5, 10, 14, True),
        ("H8-Local44 [6:12:18 n=30 r7=40%]",   6, 12, 18, True),
        ("H8-Local44 [8:16:24 n=40 r7=40%]",   8, 16, 24, True),
        # Medium exclusive rank (r7/n ~ 0.20..0.25):
        ("H7-Local43 [6:12:18 n=30 r7=20%]",   6, 12, 18, False),
        ("H8-Local44 [3:12:15 n=27 r7=22%]",   3, 12, 15, True),
        ("H8-Local44 [4:16:20 n=36 r7=22%]",   4, 16, 20, True),
        # Low rank check (showing trivial inflation as m1 -> small!):
        ("H7-Local43 [3:9:18 n=27 r7=11%]",    3,  9, 18, False),
        ("H7-Local43 [1:11:15 n=26 r7=4%]",    1, 11, 15, False),
    ]:
        U_r, C_c, mpole = make_local_zero_coupling_kernel(m1, m2, m3, full_rank_44=is_44)
        rec = audit_with_trivial_decomposition(lbl, U_r, C_c, mpole, W_3456_IVALS)
        if rec:
            out_data["local_3456_audit"].append(rec)

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_17_construct3_opt_and_1C.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2)
    print(f"\nCompleted Part A & B audit in {time.time() - t0:.1f}s! Saved to {out_path}", flush=True)
