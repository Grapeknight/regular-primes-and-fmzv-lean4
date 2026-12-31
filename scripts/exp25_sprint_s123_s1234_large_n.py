"""
实验 25-3 (战役三 · 破局深挖冲刺):
针对实验 25-2 新发现的单区间 {3, 4} 合流 Cauchy-幺模高阶列无列外围核黑马:
1. [Part A - 任务 25.2 冠军深挖]: 34-S1234-1C (列 V_4 = {O_{b,1..4}}_{1..m}, 零寄生素数辅助池 {E_{u,1..4}}_{1..2m},
   主行砍掉 6 阶取 {E_{u,5}} + 无列外围簇 {E_{c,1..4}} / {E_{c,1..3}} / 部分 {E_{a,6}} / 连续差分包)
   在 n = 16, 24, 32, 40, 48, 56, 64 上的精确全素数 Q_p-SNF + 130d mpmath 收敛极限测定!
2. [Part B - 任务 25.1 单通道 B_{p-7} 嫁接测试]: 34-S123-1C (列 V_3 = {O_{b,1..3}}_{1..m}, 5+3=8 < 9 -> 100% 零 C_9 泄漏!
   零寄生素数辅助池 {E_{a,1..4}}_{1..m} U {E_{u,1}, E_{u,3}}_{m+1..2m}, 主行取 {E_{a,5}} + 空闲同池 {E_{u,2}} / 外围簇 {E_{c,1..4}})
   在 n = 18, 24, 36, 48, 60 上冲击单通道 B_{p-7} 收支完成率新纪录!
3. [Part C - 任务 25.2 幺模 Triple(5,6,7) / Quad(5..8) + 外围 E123/E1234 融合]:
   检验在纯幺模 V_{1,2} 框架下将 Triple(5,6,7) 与高压缩外围 {E_{c,1..3}} / {E_{c,1..4}} 结合在 n = 36, 48, 60 上的表现!
"""
import json
import time
from fractions import Fraction
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

from exp25_task2_bp7_bp9_disjunction import (
    I_34_IVALS,
    ck_cached,
    audit_general_disjunction,
    elim_unimodular_on_V12_int,
)


def make_S1234_1C_family(m: int, n_ord5: int, n_ord6: int, outer_ord: int = 4, outer_diff_d: int = 0):
    """
    Generalized 34-S1234-1C kernel on single interval {3, 4} for (B_{p-7}, B_{p-9}) != (0, 0):
    - Cols: V_4 = {O_{b, 1}, O_{b, 2}, O_{b, 3}, O_{b, 4}}_{1 <= b <= m} (dim n = 4*m)
    - Low pool (8*m rows, pure block-triangular unimodular + confluent Cauchy, ZERO parasitic primes > 4*max_pole!):
      L = {E_{u, 1}, E_{u, 2}, E_{u, 3}, E_{u, 4}}_{1 <= u <= 2*m}
    - Main rows (4*m rows):
      * E_{u, 5} for 1 <= u <= n_ord5 (n_ord5 <= 2*m)
      * E_{a, 6} for 1 <= a <= n_ord6 (n_ord6 <= 2*m)
      * Remaining rem = 4*m - n_ord5 - n_ord6 rows placed at outer poles c > 2*m using {E_{c, 1..outer_ord}}
        (or Newton difference packets Delta_c^{outer_diff_d} E_{c, ro})!
    """
    n = 4 * m
    cols_tuples = [(b, s) for b in range(1, m + 1) for s in (1, 2, 3, 4)]
    low_pool = [(u, r) for u in range(1, 2 * m + 1) for r in (1, 2, 3, 4)]

    raw_high = []
    for u in range(1, n_ord5 + 1):
        raw_high.append({(u, 5): Fraction(1, 1)})
    for a in range(1, n_ord6 + 1):
        raw_high.append({(a, 6): Fraction(1, 1)})

    rem = n - len(raw_high)
    assert rem >= 0 and rem % outer_ord == 0
    n_out_poles = rem // outer_ord
    for idx in range(n_out_poles):
        c_base = 2 * m + 1 + idx
        for ro in range(1, outer_ord + 1):
            if outer_diff_d == 0:
                raw_high.append({(c_base, ro): Fraction(1, 1)})
            else:
                import math
                pkt = {}
                for l in range(outer_diff_d + 1):
                    w = ((-1) ** (outer_diff_d - l)) * math.comb(outer_diff_d, l)
                    pkt[(c_base + l, ro)] = Fraction(w, 1)
                raw_high.append(pkt)

    def build_c35_dm_dicts(r_list):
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

    M_low = build_c35_dm_dicts(low_pool)
    assert M_low.det() != QQ.zero
    M_high = build_c35_dm_dicts(raw_high)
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


def make_S123_1C_pure_bp7(m: int, n_ord5: int, use_inpool_E24: bool = True, outer_ord: int = 4):
    """
    Pure Single-Channel B_{p-7} (ZERO C_9 leak!) 3rd-order column kernel 34-S123-1C on single interval {3, 4}:
    - Cols: V_3 = {O_{b, 1}, O_{b, 2}, O_{b, 3}}_{1 <= b <= m} (dim n = 3*m)
    - Low pool (6*m rows, ZERO parasitic primes > 4*max_pole!):
      L = {E_{a, 1..4}}_{1 <= a <= m} U {E_{u, 1}, E_{u, 3}}_{m+1 <= u <= 2*m}
      (Notice: E_{u, 2} and E_{u, 4} at m+1 <= u <= 2*m are UNUSED in L, and have max(4, 3) = 4 < 9 at u != b -> ZERO C_9!)
    - Main rows (3*m rows, ALL orders <= 5 so 5 + 3 = 8 < 9 -> C_9 == 0 identically!):
      * {E_{u, 5}}_{1 <= u <= n_ord5} (note: for 1..m, E_{a,5}*O_{a,2..3} gives rank(C_7) >= min(m, n_ord5) + ...)
      * If use_inpool_E24: use free {E_{u, 2}}_{m+1..2m} (and {E_{u, 4}}_{m+1..2m}) inside poles <= 2*m (keeping X_max = 2m / 3m = 0.667!)
      * Otherwise place remaining rows at c > 2*m using {E_{c, 1..outer_ord}}!
    """
    n = 3 * m
    cols_tuples = [(b, s) for b in range(1, m + 1) for s in (1, 2, 3)]
    low_pool = (
        [(a, r) for a in range(1, m + 1) for r in (1, 2, 3, 4)]
        + [(u, r) for u in range(m + 1, 2 * m + 1) for r in (1, 3)]
    )
    assert len(low_pool) == 6 * m

    raw_high = [{(u, 5): Fraction(1, 1)} for u in range(1, n_ord5 + 1)]
    rem = n - len(raw_high)
    if use_inpool_E24:
        inpool_free = [(u, 2) for u in range(m + 1, 2 * m + 1)] + [(u, 4) for u in range(m + 1, 2 * m + 1)]
        assert rem <= len(inpool_free)
        for k_f in inpool_free[:rem]:
            raw_high.append({k_f: Fraction(1, 1)})
    else:
        assert rem % outer_ord == 0
        for c in range(2 * m + 1, 2 * m + rem // outer_ord + 1):
            for ro in range(1, outer_ord + 1):
                raw_high.append({(c, ro): Fraction(1, 1)})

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


if __name__ == "__main__":
    t0 = time.time()
    out = {
        "partA_S1234_1C_disj79_scaling": [],
        "partB_S123_1C_pure_bp7": [],
        "partC_unimod_triple_outer34": [],
    }

    print("====================================================================================", flush=True)
    print(" [Part A] Scaling 34-S1234-1C Champion Family for (B_{p-7}, B_{p-9}) up to n = 64!", flush=True)
    print("====================================================================================", flush=True)
    # 1. Exact scaling curve of [ord5(2m) + outE1..4] (Xm = 0.625) for m = 4, 6, 8, 10, 12, 14, 16 (n = 16..64!):
    for m in [4, 6, 8, 10, 12, 14, 16]:
        U_r, C_c = make_S1234_1C_family(m, n_ord5=2 * m, n_ord6=0, outer_ord=4, outer_diff_d=0)
        rec = audit_general_disjunction(f"34-S1234-1C [2m*E5 + OutE1..4, Xm=0.625] n={4*m}", U_r, C_c, I_34_IVALS, target_ks=(7, 9), step_kills_J3=False)
        out["partA_S1234_1C_disj79_scaling"].append(rec)

    # 2. Higher-exclusive-rank variants of S1234-1C (adding m*E6 to eliminate trivial rank-drop water: rk_probe = 75% n, Xm = 0.5625!):
    for m in [4, 8, 12, 16]:
        U_r, C_c = make_S1234_1C_family(m, n_ord5=2 * m, n_ord6=m, outer_ord=4, outer_diff_d=0)
        rec = audit_general_disjunction(f"34-S1234-1C [2m*E5+m*E6+Out4, Xm=0.5625, r=75%] n={4*m}", U_r, C_c, I_34_IVALS, target_ks=(7, 9), step_kills_J3=False)
        out["partA_S1234_1C_disj79_scaling"].append(rec)

    # 3. Lower-order outer {E_{c, 1..3}} (m divisible by 3: m = 6, 9, 12 -> n = 24, 36, 48) & Newton diff packet d=1,2 on OutE1..4:
    for m in [6, 9, 12]:
        U_r, C_c = make_S1234_1C_family(m, n_ord5=2 * m, n_ord6=0, outer_ord=3, outer_diff_d=0)
        rec = audit_general_disjunction(f"34-S1234-1C [2m*E5 + OutE1..3, Xm=0.667] n={4*m}", U_r, C_c, I_34_IVALS, target_ks=(7, 9), step_kills_J3=False)
        out["partA_S1234_1C_disj79_scaling"].append(rec)

    for m in [6, 8, 12]:
        for df_d in [1, 2]:
            U_r, C_c = make_S1234_1C_family(m, n_ord5=2 * m, n_ord6=0, outer_ord=4, outer_diff_d=df_d)
            rec = audit_general_disjunction(f"34-S1234-1C+Pkt [OutE1..4 Delta^{df_d}] n={4*m}", U_r, C_c, I_34_IVALS, target_ks=(7, 9), step_kills_J3=False)
            out["partA_S1234_1C_disj79_scaling"].append(rec)

    print("\n====================================================================================", flush=True)
    print(" [Part B] Pure Single-Channel B_{p-7} (ZERO C_9!): 34-S123-1C up to n = 54!", flush=True)
    print("====================================================================================", flush=True)
    for m in [6, 8, 12, 16]:
        # B1: In-pool free {E_{u,2}, E_{u,4}} on m+1..2m -> X_max = 2m / 3m = 0.667!
        U_b1, C_b1 = make_S123_1C_pure_bp7(m, n_ord5=m, use_inpool_E24=True)
        out["partB_S123_1C_pure_bp7"].append(
            audit_general_disjunction(f"34-S123-1C [Pure Bp7: m*E5 + InPool E24, Xm=0.667] n={3*m}", U_b1, C_b1, I_34_IVALS, target_ks=(7,), step_kills_J3=False)
        )
        U_b2, C_b2 = make_S123_1C_pure_bp7(m, n_ord5=2 * m, use_inpool_E24=True)
        out["partB_S123_1C_pure_bp7"].append(
            audit_general_disjunction(f"34-S123-1C [Pure Bp7: 2m*E5 + InPool E2, Xm=0.667] n={3*m}", U_b2, C_b2, I_34_IVALS, target_ks=(7,), step_kills_J3=False)
        )
        if m % 2 == 0:
            # B3: 2m*E5 + disjoint outer {E_{c,1..2}} -> X_max = 2.5m / 3m = 0.833 or m*E5 + outE1..4 -> X_max = 2.5m/3m = 0.833:
            U_b3, C_b3 = make_S123_1C_pure_bp7(m, n_ord5=2 * m, use_inpool_E24=False, outer_ord=2)
            out["partB_S123_1C_pure_bp7"].append(
                audit_general_disjunction(f"34-S123-1C [Pure Bp7: 2m*E5 + OutE12] n={3*m}", U_b3, C_b3, I_34_IVALS, target_ks=(7,), step_kills_J3=False)
            )

    print("\n====================================================================================", flush=True)
    print(" [Part C] Pure Unimodular V_{1,2} Triple(5,6,7) + High-Compression Outer E123 / E1234", flush=True)
    print("====================================================================================", flush=True)
    from exp25_task2_bp7_bp9_disjunction import make_disj79_1C_multicore
    for mc, ma, oo, tag in [
        (18,  6, 3, "34-Unim-Triple(5..7) [33% m + OutE123, Xm=0.667]"),
        (24,  8, 3, "34-Unim-Triple(5..7) [33% m + OutE123, Xm=0.667]"),
        (30, 10, 3, "34-Unim-Triple(5..7) [33% m + OutE123, Xm=0.667]"),
        (24,  8, 4, "34-Unim-Triple(5..7) [33% m + OutE1234, Xm=0.625]"),
        (30, 10, 4, "34-Unim-Triple(5..7) [33% m + OutE1234, Xm=0.625]"),
    ]:
        # Check divisibility of rem = 2*mc - 3*ma by oo:
        if (2 * mc - 3 * ma) % oo == 0:
            U_c, C_c = make_disj79_1C_multicore(mc, ma, core_ords=(5, 6, 7), outer_ord=oo, kill_C3=True)
            out["partC_unimod_triple_outer34"].append(
                audit_general_disjunction(f"{tag} n={2*mc}", U_c, C_c, I_34_IVALS, target_ks=(7, 9), step_kills_J3=False)
            )

    out_p = str(__import__("pathlib").Path(__file__).resolve().parent / "out_25_sprint_s123_s1234.json")
    with open(out_p, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"\nCompleted full Sprint 25-3 in {time.time() - t0:.1f}s! Saved to {out_p}", flush=True)
