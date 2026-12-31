"""
实验 25-4 (收官补完与前沿极限审计):
1. 用修复后的零误差半整数反射泛函与高精度 p=2 SNF 完成 Task 25.1 Part 1D (纯半整数 Variant 1C + p=127 天然零干预探针 + 整数/半整数消-q_p(2) 双轨混合核),
   并汇总保存完整的 out_25_task1_bp7.json!
2. 测定全新单通道 B_{p-7} 黑马 34-S123-1C [m*E5 + InPool E24] 在大尺度 n = 60 (m = 20) 的极限，
   以及其与 (B_{p-7}, B_{p-9}) 连续射流阶梯 Triple(5,6,7) 的共形融合核 34-S123-Disj79 [Triple(5,6,7) + InPool E24] 在 n = 36, 48, 60 上的极限!
3. 执行 100% 诚实的“零伯努利信号无假设退化底线审计 (r_probe = 0%)”：
   精确对比 r_probe = 0% (完全不依赖 W_7 / W_9 假设的有理矩阵固有平凡秩亏底线) vs r_probe = 33% / 50% / 67% / 75% 的真实算术增益，
   从根源上阐明低探测秩平凡项与高专属秩算术项的精确消长机制!
"""
import json
import os
import re
import sys
import time
from pathlib import Path
from fractions import Fraction
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

from exp25_task1_snf_packets_fracpoles import (
    full_bp7_audit,
    make_1C_half_int_pure,
    make_1C_dual_track_half_outer,
    build_exact_K_matrix,
    snf_from_K_frac_pM,
    make_variant_1C_general,
)
from exp25_task2_bp7_bp9_disjunction import (
    I_34_IVALS,
    ck_cached,
    audit_general_disjunction,
)
from exp25_sprint_s123_s1234_large_n import make_S123_1C_pure_bp7


def make_S123_disj79_inpool(m: int, m_triple: int):
    """
    Conformal fusion of 34-S123-1C (InPool E24 complete prefix {1..4} at m+1..2m) + Triple(5,6,7) jet ladder on 1..m_triple!
    - Cols: V_3 = {O_{b, 1..3}}_{1 <= b <= m} (n = 3*m)
    - Low pool (6*m, zero parasitic primes): {E_{a,1..4}}_{1..m} U {E_{u,1}, E_{u,3}}_{m+1..2m}
    - Main rows (3*m):
      * {E_{a, 5}, E_{a, 6}, E_{a, 7}}_{1 <= a <= m_triple} (3*m_triple rows; 7+3=10 < 11 -> ZERO C_11 leak!)
      * Remaining 3*m - 3*m_triple rows taken from InPool free {E_{u, 2}, E_{u, 4}}_{m+1..2m} (up to 2*m rows -> valid whenever m_triple >= m/3!)
        Notice: when m_triple >= m/3, ZERO new outer poles > 2*m are opened -> X_max = 2m / 3m = 0.667 ALWAYS!
        - At m_triple = m // 3 (e.g. m=12->4, m=18->6, m=21->7): uses ALL 2*m InPool E24 rows + m core rows (rk_probe = 33.3%)!
        - At m_triple = m // 2 (e.g. m=12->6, m=16->8, m=20->10): uses 1.5*m InPool E24 rows + 1.5*m core rows (rk_probe = 50.0%!)!
        - At m_triple = (2*m)//3: uses m InPool E2 rows + 2*m core rows (rk_probe = 66.7%!)!
    """
    n = 3 * m
    cols_tuples = [(b, s) for b in range(1, m + 1) for s in (1, 2, 3)]
    low_pool = (
        [(a, r) for a in range(1, m + 1) for r in (1, 2, 3, 4)]
        + [(u, r) for u in range(m + 1, 2 * m + 1) for r in (1, 3)]
    )
    raw_high = []
    for a in range(1, m_triple + 1):
        for ro in (5, 6, 7):
            raw_high.append({(a, ro): Fraction(1, 1)})
    rem = n - len(raw_high)
    inpool_free = [(u, 2) for u in range(m + 1, 2 * m + 1)] + [(u, 4) for u in range(m + 1, 2 * m + 1)]
    assert 0 <= rem <= len(inpool_free)
    for kf in inpool_free[:rem]:
        raw_high.append({kf: Fraction(1, 1)})

    def build_c35_dm(r_list):
        mat = []
        for rd in r_list:
            d = {rd: Fraction(1, 1)} if isinstance(rd, tuple) else rd
            vec = []
            for k_odd in (3, 5):
                for (bc, sc) in cols_tuples:
                    v = sum((w * ck_cached(ur, rr, bc, sc, k_odd) for (ur, rr), w in d.items()), Fraction(0, 1))
                    vec.append(QQ(v.numerator, v.denominator))
            mat.append(vec)
        return DomainMatrix(mat, (len(r_list), 2 * n), QQ)

    M_low = build_c35_dm(low_pool)
    assert M_low.det() != QQ.zero
    M_high = build_c35_dm(raw_high)
    Phi = -(M_high * M_low.inv())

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
    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols


def parse_step75_completed_logs(log_path: str):
    """Parse already-computed exact rows from task-75 output.txt so we don't waste 35 minutes recomputing Part 1A-1C."""
    line_re = re.compile(
        r"^\s*(?P<tag>.+?)\s*\|\s*n=\s*(?P<n>\d+),\s*Xm=(?P<Xm>[\d.]+),\s*r7=(?P<r7>[\d.]+),\s*lk=(?P<lk>\d+)\s*\|\s*"
        r"A_W7=(?P<AW>[\d.]+)\s*\(excl=(?P<excl>[\d.]+)\)\s*\|\s*E_cons=(?P<Econs>[\d.]+)\s*->\s*E_SNF=(?P<Esnf>[\d.]+)\s*"
        r"\(save\s*(?P<save>[+-]?[\d.]+)\)\s*\|\s*C_inf=(?P<Cinf>[+-]?[\d.]+)\s*\(<=(?P<Had>[+-]?[\d.]+)\)\s*\|\s*"
        r"Surp=(?P<Surp>[+-]?[\d.]+)\s*\(eta=(?P<eta>[\d.]+)%\)"
    )
    asymp_re = re.compile(
        r"\[Asymp 1C ord6=(?P<ord6>[\d/]+), out=E1\.\.(?P<oo>\d+)\]\s*p=37\s*\(u_min=(?P<umin>[\d.]+)\):\s*"
        r"A_inf=(?P<A37>[\d.]+),\s*E_SNF_inf=(?P<E37>[\d.]+),\s*A-E=(?P<AE37>[+-]?[\d.]+)\s*\|\s*"
        r"PureNat p=67:\s*A_inf=(?P<A67>[\d.]+),\s*E_plat_inf=(?P<E67>[\d.]+)"
    )
    sec = "1A"
    p1A, p1A_asym, p1B, p1C = [], [], [], []
    with open(log_path, "r", encoding="utf-8", errors="ignore") as f:
        for line in f:
            if "[Part 1B]" in line:
                sec = "1B"
            elif "[Part 1C]" in line:
                sec = "1C"
            elif "[Part 1D]" in line:
                break
            m_a = asymp_re.search(line)
            if m_a:
                p1A_asym.append({
                    "ord6_ratio": m_a.group("ord6"),
                    "outer_ord": int(m_a.group("oo")),
                    "u_min_p37": float(m_a.group("umin")),
                    "A_inf_p37": float(m_a.group("A37")),
                    "E_SNF_inf_p37": float(m_a.group("E37")),
                    "A_minus_E_inf_p37": float(m_a.group("AE37")),
                    "A_inf_nat67": float(m_a.group("A67")),
                    "E_plat_inf_nat67": float(m_a.group("E67")),
                })
                continue
            if "SINGULAR" in line and "Pkt-DropOrd" in line:
                p1C.append({"tag": "Pkt-DropOrd [Delta^1 E4 x V12 -> r7=0]", "n": 16, "status": "SINGULAR_RANK_9_OF_16_ZERO_C7"})
                continue
            m = line_re.match(line)
            if m:
                rec = {
                    "status": "OK",
                    "tag": m.group("tag").strip(),
                    "n": int(m.group("n")),
                    "X_max": float(m.group("Xm")),
                    "r7_over_n": float(m.group("r7")),
                    "rk_leak": int(m.group("lk")),
                    "A_W7_SNF": float(m.group("AW")),
                    "Delta_A_W7_excl": float(m.group("excl")),
                    "A_triv": round(float(m.group("AW")) - float(m.group("excl")), 4),
                    "E_cons_min": float(m.group("Econs")),
                    "E_SNF": float(m.group("Esnf")),
                    "SNF_tax_saved_vs_cons": float(m.group("save")),
                    "C_inf": float(m.group("Cinf")),
                    "C_inf_Hadamard_ub": float(m.group("Had")),
                    "Surplus_SNF": float(m.group("Surp")),
                    "eta_SNF_pct": float(m.group("eta")),
                }
                if sec == "1A":
                    p1A.append(rec)
                elif sec == "1B":
                    p1B.append(rec)
                elif sec == "1C":
                    p1C.append(rec)
    return p1A, p1A_asym, p1B, p1C


if __name__ == "__main__":
    t0 = time.time()
    scripts_dir = Path(__file__).resolve().parent
    out1_path = scripts_dir / "out_25_task1_bp7.json"
    if len(sys.argv) > 1 and os.path.exists(sys.argv[1]):
        p1A, p1A_asym, p1B, p1C = parse_step75_completed_logs(sys.argv[1])
        print(f"Recovered from log {sys.argv[1]}: 1A={len(p1A)}, asym={len(p1A_asym)}, 1B={len(p1B)}, 1C={len(p1C)}", flush=True)
    elif out1_path.exists():
        with open(out1_path, "r", encoding="utf-8") as f_prev:
            prev_data = json.load(f_prev)
        p1A = prev_data.get("part1A_variant1C_large_n", [])
        p1A_asym = prev_data.get("part1A_asymptotic_profiles", [])
        p1B = prev_data.get("part1B_3D_mixed_and_outer34", [])
        p1C = prev_data.get("part1C_difference_packets", [])
        print(f"Loaded precomputed 1A..1C from {out1_path.name}: 1A={len(p1A)}, asym={len(p1A_asym)}, 1B={len(p1B)}, 1C={len(p1C)}", flush=True)
    else:
        p1A, p1A_asym, p1B, p1C = [], [], [], []

    print("\n====================================================================================", flush=True)
    print(" [1] Re-running Corrected Part 1D: Half-Integer & Dual-Track Kill-q_p(2) B_{p-7} Audit", flush=True)
    print("====================================================================================", flush=True)
    p1D = []
    for mc in [6, 12, 18]:
        U_hi, C_hi = make_1C_half_int_pure(mc, m1_dbl=0)
        rec_hi = full_bp7_audit(f"1C-HalfIntPure [0% ord6] n={2*mc}", U_hi, C_hi, verify_qq_det=(mc == 6))
        if 2 * mc > 11 and 6 * (mc + mc // 2) < 127:
            K_hi = build_exact_K_matrix(U_hi, C_hi)
            pos127, neg127, _ = snf_from_K_frac_pM(K_hi, 127)
            rec_hi["natural_p127_SNF"] = [pos127, neg127]
            print(f"    -> Pure Natural p=127 check on n={2*mc}: SNF_127 = (+{pos127}, -{neg127}) (|S_127^(4,6)|=10, |S_127^(3,4)|=11)!", flush=True)
        p1D.append(rec_hi)

    for mc in [6, 8, 10, 12]:
        U_dt_raw, C_dt_raw = make_1C_dual_track_half_outer(mc, kill_q2=False)
        p1D.append(full_bp7_audit(f"1C-DualTrack [HalfOuter, raw q2] n={2*mc}", U_dt_raw, C_dt_raw, verify_qq_det=(mc == 6)))
        U_dt_clean, C_dt_clean = make_1C_dual_track_half_outer(mc, kill_q2=True)
        p1D.append(full_bp7_audit(f"1C-DualTrack [HalfOuter, Kill-q2] n={2*mc}", U_dt_clean, C_dt_clean, verify_qq_det=(mc <= 8)))

    out_task1 = {
        "part1A_variant1C_large_n": p1A,
        "part1A_asymptotic_profiles": p1A_asym,
        "part1B_3D_mixed_and_outer34": p1B,
        "part1C_difference_packets": p1C,
        "part1D_fractional_poles": p1D,
    }
    with open(out1_path, "w", encoding="utf-8") as f:
        json.dump(out_task1, f, indent=2)
    print(f"Saved complete Task 25.1 dataset to {out1_path}!", flush=True)

    print("\n====================================================================================", flush=True)
    print(" [2] Frontier Push: 34-S123-1C at n=60, Conformal Fusion S123-Disj79, & Zero-Signal Floor Audit", flush=True)
    print("====================================================================================", flush=True)
    frontier = []
    # 2.1 Pure B_{p-7} 34-S123-1C at n = 60 (m = 20):
    U_60, C_60 = make_S123_1C_pure_bp7(20, n_ord5=20, use_inpool_E24=True)
    frontier.append(audit_general_disjunction("34-S123-1C [Pure Bp7: m*E5+InPool E24] n=60", U_60, C_60, I_34_IVALS, target_ks=(7,), step_kills_J3=False))

    # 2.2 Conformal fusion S123-Disj79 [Triple(5,6,7) + InPool E24] for (B_{p-7}, B_{p-9}) != (0, 0)!
    for m, mt, lbl in [
        (12,  4, "34-S123-Disj79 [Triple(5..7) 33%m + InPool E24, r=33%]"),  # n=36
        (16,  8, "34-S123-Disj79 [Triple(5..7) 50%m + InPool E24, r=50%]"),  # n=48
        (18,  6, "34-S123-Disj79 [Triple(5..7) 33%m + InPool E24, r=33%]"),  # n=54
        (18, 12, "34-S123-Disj79 [Triple(5..7) 67%m + InPool E2,  r=67%]"),  # n=54
        (20, 10, "34-S123-Disj79 [Triple(5..7) 50%m + InPool E24, r=50%]"),  # n=60!
    ]:
        U_f, C_f = make_S123_disj79_inpool(m, mt)
        frontier.append(audit_general_disjunction(f"{lbl} n={3*m}", U_f, C_f, I_34_IVALS, target_ks=(7, 9), step_kills_J3=False))

    # 2.3 Honest Zero-Signal Floor Audit (r_probe = 0%, ZERO Bernoulli divisibility assumption!):
    # (a) Variant 1C with 0 core E5 rows (all 2*m_col rows placed at disjoint outer {E_{c,1}, E_{c,2}}, X_max = 1.00):
    U_z1c, C_z1c = make_variant_1C_general(0, 0, 16, outer_ord=2)  # wait: m2_sng5=0, m3_col1=16 has 1 col per pole; let's build V_{1,2} pure outer!
    cols_z = [{(b, s): Fraction(1, 1)} for b in range(1, 17) for s in (1, 2)]
    rows_z = [{(c, ro): Fraction(1, 1)} for c in range(17, 33) for ro in (1, 2)]
    frontier.append(audit_general_disjunction("ZERO-SIGNAL-FLOOR [Pure Outer E12 x O12, r=0%] n=32", rows_z, cols_z, I_34_IVALS, target_ks=(7,), step_kills_J3=False))

    # (b) 34-S123-1C with n_ord5 = 0 (2m InPool E24 rows + m outer E12 rows, r_probe = 0%):
    m_z = 12  # n = 36
    cols_z3 = [(b, s) for b in range(1, m_z + 1) for s in (1, 2, 3)]
    low_z3 = [(a, r) for a in range(1, m_z + 1) for r in (1, 2, 3, 4)] + [(u, r) for u in range(m_z + 1, 2 * m_z + 1) for r in (1, 3)]
    raw_z3 = [{(u, r): Fraction(1, 1)} for u in range(m_z + 1, 2 * m_z + 1) for r in (2, 4)] + [{(c, r): Fraction(1, 1)} for c in range(2 * m_z + 1, 2 * m_z + m_z // 2 + 1) for r in (1, 2)]
    def b_dm(rl):
        return DomainMatrix([[QQ(*(sum((w * ck_cached(ur, rr, bc, sc, ko) for (ur, rr), w in d.items()), Fraction(0, 1))).as_integer_ratio())
                              for ko in (3, 5) for (bc, sc) in cols_z3] for d in rl], (len(rl), 6 * m_z), QQ)
    low_z3_d = [{k: Fraction(1, 1)} for k in low_z3]
    Phi_z3 = -(b_dm(raw_z3) * b_dm(low_z3_d).inv())
    U_z3 = []
    for i, rd in enumerate(raw_z3):
        ud = dict(rd)
        for ki, lpk in enumerate(low_z3):
            qv = Phi_z3[i, ki].element
            if qv != QQ.zero:
                ud[lpk] = ud.get(lpk, Fraction(0, 1)) + Fraction(int(qv.numerator), int(qv.denominator))
        U_z3.append(ud)
    frontier.append(audit_general_disjunction("ZERO-SIGNAL-FLOOR [34-S123-1C 0*E5, r=0%] n=36", U_z3, [{ct: Fraction(1, 1)} for ct in cols_z3], I_34_IVALS, target_ks=(7,), step_kills_J3=False))

    out_f_path = scripts_dir / "out_25_frontier_and_floor.json"
    with open(out_f_path, "w", encoding="utf-8") as f:
        json.dump(frontier, f, indent=2)
    print(f"\nCompleted Experiment 25-4 in {time.time() - t0:.1f}s! Saved to {out_f_path}", flush=True)
