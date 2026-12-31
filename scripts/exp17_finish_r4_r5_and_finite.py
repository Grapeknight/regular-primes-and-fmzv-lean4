"""
15 秒极速完成构造一 Step 4 (r = 2, 3, 4, 5 高阶末项缩放律 + 真实 W_9 素数 p = 67 零干预测定)
与 Step 5 (有限维 n = 14..42 全素数精确 SNF + 100 位 mpmath 表)，并汇总落盘 out_17_construct1_cascade.json!
"""
import json
import math
import time
import numpy as np
import sympy as sp
from exp17_construct1_cascade import (
    build_and_snf_cascade_pM,
    compute_mpmath_c_inf_cascade,
    trapz_fn,
)

def fast_asymptotic_probe(r_target: int, a1: int, a2: int, a3: int, p_probe: int = 37, inject_Wk: bool = True, n_cap: int = 92):
    n_unit = 2 * a1 + a2 + a3
    m3_unit = a1 + a2 + a3
    X_max = m3_unit / float(n_unit)
    u_zone1 = 4.0 * X_max
    A_zone1 = ((12.0 - u_zone1) ** 2) / 24.0 if u_zone1 < 12.0 else 0.0

    u_eff_min = max(0.36, p_probe / float(n_cap))
    k_min = max(1, int(math.ceil(p_probe / (n_unit * u_zone1))))
    k_max = max(k_min + 2, int(math.ceil(p_probe / (n_unit * u_eff_min))))
    if k_max - k_min + 1 <= 11:
        k_list = list(range(k_min, k_max + 1))
    else:
        u_grid = np.linspace(p_probe / (n_unit * k_max), min(u_zone1 - 0.02, p_probe / (n_unit * k_min)), 11)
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
    # Exact theoretical single-period plateau: (2*(2r+1)*a1 + 4*a2 + 2*a3) / (2*a1 + a2 + a3)
    e_plat_th = (2.0 * (2 * r_target + 1) * a1 + 4.0 * a2 + 2.0 * a3) / float(n_unit)
    E_cons = E_sampled + us[0] * max(e_plat_obs, e_plat_th)
    E_est = E_sampled + us[0] * float(es[0])
    A_tot = A_zone1 + A_ov
    return {
        "p_probe": p_probe,
        "ratio": f"{a1}:{a2}:{a3}",
        "X_max": round(X_max, 4),
        "A_zone1": round(A_zone1, 4),
        "A_tot": round(A_tot, 4),
        "e_plat_th": round(e_plat_th, 4),
        "e_plat_obs": round(e_plat_obs, 4),
        "E_cons": round(E_cons, 4),
        "E_est": round(E_est, 4),
        "Surplus_cons": round(A_tot - E_cons, 4),
        "Surplus_est": round(A_tot - E_est, 4),
    }

if __name__ == "__main__":
    t0 = time.time()
    print("=== [Step 4] Terminal Index Scaling Law: r=2 (B_{p-5}), r=3 (B_{p-7}), r=4 (B_{p-9}), r=5 (B_{p-11}) ===", flush=True)
    scaling = {}
    for r_t, name in [(2, "B_{p-5}"), (3, "B_{p-7}"), (4, "B_{p-9}"), (5, "B_{p-11}")]:
        sub = []
        for (a1, a2, a3) in [(1, 0, 0), (3, 0, 1), (2, 0, 1), (1, 0, 1), (1, 0, 2)]:
            res = fast_asymptotic_probe(r_t, a1, a2, a3, p_probe=37, inject_Wk=True, n_cap=90)
            sub.append(res)
        best_s = max(sub, key=lambda x: x["Surplus_est"])
        nat67 = None
        if r_t in (3, 4):
            ba1, ba2, ba3 = [int(x) for x in best_s["ratio"].split(":")]
            nat67 = fast_asymptotic_probe(r_t, ba1, ba2, ba3, p_probe=67, inject_Wk=False, n_cap=120)
        scaling[name] = {"r": r_t, "all_ratios": sub, "best": best_s, "natural_p67": nat67}
        nat_str = f" | PureNat_p67({best_s['ratio']}): A={nat67['A_tot']:.4f}, E_cons={nat67['E_cons']:.4f}, Surp_cons={nat67['Surplus_cons']:+.4f}" if nat67 else ""
        print(
            f"  [r={r_t} ({name:8s})] Full(1:0:0): e_plat={sub[0]['e_plat_th']:.3f}, Surp_est={sub[0]['Surplus_est']:+.4f} | "
            f"Best({best_s['ratio']}): X_max={best_s['X_max']:.3f}, A_tot={best_s['A_tot']:.4f}, e_plat={best_s['e_plat_th']:.3f}, E_est={best_s['E_est']:.4f} -> Surp_est={best_s['Surplus_est']:+.4f}{nat_str}",
            flush=True,
        )

    # Also test Variant 1C [0% ord(2r)] on r = 4 (B_{p-9}, cutting off order 8, keeping order 7 + disjoint {E1, E2})!
    print("\n=== [Step 5] Finite-n Full-Prime-Sum + 100d mpmath Table for Construct-1 Champions (r=3 B_{p-7} & r=4 B_{p-9}) ===", flush=True)
    finite_table = []
    for r_t, label, (ca1, ca2, ca3), k_vals in [
        (3, "B_{p-7} [3:0:1]", (3, 0, 1), [2, 3, 4, 5, 6]),
        (4, "B_{p-9} [3:0:1]", (3, 0, 1), [2, 3, 4]),
        (4, "B_{p-9} [2:0:1]", (2, 0, 1), [2, 4, 6]),
    ]:
        for k in k_vals:
            m1 = ca1 * k; m2 = (ca1 + ca2) * k; m3 = (ca1 + ca2 + ca3) * k
            n = m1 + m3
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
            print(f"  {label:16s} | ({m1:2d},{m2:2d},{m3:2d}) n={n:2d} | A_Wk={a_all:.4f} | E_SNF={e_all:.4f} | A-E={a_all-e_all:+.4f} | C_inf={c_inf:+.5f} | Surplus={surp:+.4f}", flush=True)

    out_json = str(__import__("pathlib").Path(__file__).resolve().parent / "out_17_construct1_cascade.json")
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump({"scaling_r2_to_r5": scaling, "finite_table": finite_table}, f, indent=2)
    print(f"\nDone in {time.time() - t0:.1f}s! Saved to {out_json}", flush=True)
