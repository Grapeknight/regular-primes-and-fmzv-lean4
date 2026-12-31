# -*- coding: utf-8 -*-
r"""
Experiment 24.2c:
  1. Top-Down & Balanced Quota Weight-Homogeneous Isotropic Search in I_6 x I_6 (W_max = 12)
     to genuinely activate Weight-6 channels (probing Z_p(11)!) and push Pure 5-Term Bernoulli
     Disjunction eth_p <= 11 past 40%+!
  2. Full Four-Density Suite for the W_max = 9 Asymmetric Champion I_4[14] x V(I_5)[21] (R=3, C=2, m0=3, p=17)
     that pushed eth_p <= 7 to 29.832%!

Sandbox rule: strictly inside ./
"""

import json
import math
import sys
import time
from fractions import Fraction
import sympy as sp

sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones
from exp24_task2_pure_bernoulli_eth9 import fast_combo_det_numpy
from exp24_eth11_w12_and_optimal_eth9 import (
    verify_fmzv_basis_up_to_wt11,
    non_bernoulli_pollution_wt12,
    compute_full_four_densities,
    clear_int_vec,
)


def build_ordered_homogeneous_isotropic(weight_order, quotas, nu_caps, poll_map):
    """
    Build a weight-homogeneous symmetric isotropic subspace processing weights in arbitrary `weight_order`
    (e.g. Top-Down [0, 1, 2, 6, 5, 4, 3] or Middle-Out [0, 1, 2, 5, 6, 4, 3]!) so high-capacity W_6 & W_5
    are NOT locked out by greedy low-weight choices!
    """
    W_pools = {}
    for w in range(7):
        if w == 0:
            W_pools[0] = [()]
        else:
            W_pools[w] = sorted(
                [k for k in gen_indices(w) if sum(k) == w and nu_ones(k) <= nu_caps.get(w, w)],
                key=lambda k: (nu_ones(k), k)
            )

    all_pool = [k for w in range(7) for k in W_pools[w]]
    pair_poll = {}
    for u in all_pool:
        for v in all_pool:
            if sum(u) + sum(v) <= 8:
                pair_poll[(u, v)] = {}
            else:
                d = {}
                for s_idx, mult in stuffle_dict(u, v).items():
                    for key, c in poll_map[s_idx].items():
                        d[key] = d.get(key, Fraction(0, 1)) + mult * c
                pair_poll[(u, v)] = {k: val for k, val in d.items() if val != 0}

    chosen_U = []
    for w in weight_order:
        pool_w = W_pools[w]
        target_k = quotas.get(w, len(pool_w))
        if target_k == 0 or not pool_w:
            continue

        vecs_w = []
        combos_w = []
        max_nu_w = max(nu_ones(k) for k in pool_w)
        keys_cross = sorted({
            key for prev_d in chosen_U for u_prev in prev_d.keys() for v_cur in pool_w
            for key in (list(pair_poll[(u_prev, v_cur)].keys()) + list(pair_poll[(v_cur, u_prev)].keys()))
        })
        keys_self = sorted({
            key for u1 in pool_w for u2 in pool_w for key in pair_poll[(u1, u2)].keys()
        })

        for nu_l in range(max_nu_w + 1):
            if len(combos_w) >= target_k:
                break
            act_len = sum(1 for k in pool_w if nu_ones(k) <= nu_l)
            if act_len == 0:
                continue
            while len(combos_w) < target_k:
                eq_rows = []
                for prev_d in chosen_U:
                    for kc in keys_cross:
                        r1 = [sum(sp.Rational(cu) * sp.Rational(pair_poll[(uk, pool_w[cp])].get(kc, 0)) for uk, cu in prev_d.items()) for cp in range(act_len)]
                        r2 = [sum(sp.Rational(cu) * sp.Rational(pair_poll[(pool_w[cp], uk)].get(kc, 0)) for uk, cu in prev_d.items()) for cp in range(act_len)]
                        if any(x != 0 for x in r1):
                            eq_rows.append(r1)
                        if any(x != 0 for x in r2):
                            eq_rows.append(r2)
                for pv_d, pv_sp in zip(combos_w, vecs_w):
                    for ks in keys_self:
                        r1 = [sum(sp.Rational(cu) * sp.Rational(pair_poll[(uk, pool_w[cp])].get(ks, 0)) for uk, cu in pv_d.items()) for cp in range(act_len)]
                        r2 = [sum(sp.Rational(cu) * sp.Rational(pair_poll[(pool_w[cp], uk)].get(ks, 0)) for uk, cu in pv_d.items()) for cp in range(act_len)]
                        if any(x != 0 for x in r1):
                            eq_rows.append(r1)
                        if any(x != 0 for x in r2):
                            eq_rows.append(r2)
                    eq_rows.append([pv_sp[cp] for cp in range(act_len)])

                ns = sp.Matrix(eq_rows).nullspace() if eq_rows else [
                    sp.Matrix([1 if r == c else 0 for r in range(act_len)]) for c in range(act_len)
                ]
                if not ns:
                    break

                def check_self_iso(v_sh):
                    if not keys_self:
                        return True
                    nz_pos = [pos for pos in range(act_len) if v_sh[pos] != 0]
                    for ks in keys_self:
                        q_val = sp.Integer(0)
                        for a_p in nz_pos:
                            for b_p in nz_pos:
                                c_ab = pair_poll[(pool_w[a_p], pool_w[b_p])].get(ks, 0)
                                if c_ab:
                                    q_val += v_sh[a_p] * v_sh[b_p] * sp.Rational(c_ab)
                        if q_val != 0:
                            return False
                    return True

                found_v = None
                for cand_v in ns:
                    if check_self_iso(cand_v):
                        found_v = cand_v
                        break
                if found_v is None and len(ns) >= 2:
                    from itertools import product
                    d_sub = min(len(ns), 4)
                    for coeffs in product([0, 1, -1, 2, -2], repeat=d_sub):
                        if all(c == 0 for c in coeffs):
                            continue
                        if next(c for c in coeffs if c != 0) < 0:
                            continue
                        cv = sp.zeros(act_len, 1)
                        for ic_i, c_val in enumerate(coeffs):
                            if c_val:
                                cv += c_val * ns[ic_i]
                        if check_self_iso(cv):
                            found_v = cv
                            break
                if found_v is None:
                    break
                full_sp = sp.zeros(len(pool_w), 1)
                for cp in range(act_len):
                    full_sp[cp] = found_v[cp]
                vecs_w.append(full_sp)
                combos_w.append(clear_int_vec(full_sp, pool_w))

        chosen_U.extend(combos_w)

    # Sort final basis by weight for clean presentation
    chosen_U.sort(key=lambda d: (max(sum(k) for k in d.keys()), max(nu_ones(k) for k in d.keys())))
    return chosen_U


def run_topdown():
    t0 = time.time()
    zeta_rat, zeta_star_rat, u11_idx = verify_fmzv_basis_up_to_wt11()
    poll_12 = {k: non_bernoulli_pollution_wt12(k, zeta_rat, zeta_star_rat, {'U8', 'U10', 'U11'}) for k in gen_indices(12)}
    poll_9 = {k: non_bernoulli_pollution_wt12(k, zeta_rat, zeta_star_rat, {'U8'}) for k in gen_indices(9)}

    # 1. Compute full Four-Density Suite for the eth_p <= 7 Asymmetric W_max = 9 Champion I_4[14] x V(I_5)[21] (R=3, C=2, m0=3, p=17)!
    print("\n=== 1. Full Four-Density Audit of eth_p <= 7 Champion (W_max=9 U8-free I_4[14] x V(I_5)[21], R=3, C=2) ===")
    I4 = gen_indices(4)
    I5 = gen_indices(5)
    I4_low = sorted(I4, key=lambda k: (3 * nu_ones(k) + sum(k), sum(k), k))
    U4_14 = I4_low[:14]
    u4_only = [k for k in U4_14 if sum(k) == 4]
    w5_pool = sorted([k for k in I5 if sum(k) == 5], key=lambda k: (nu_ones(k), k))
    # Build V5 orthogonal to u4_only under U8
    p_45 = {}
    k_45 = set()
    for u in u4_only:
        for v in w5_pool:
            d = {}
            for s_idx, mult in stuffle_dict(u, v).items():
                for key, c in poll_9[s_idx].items():
                    d[key] = d.get(key, Fraction(0, 1)) + mult * c
            d = {k: val for k, val in d.items() if val != 0}
            p_45[(u, v)] = d
            k_45.update(d.keys())
    k_45 = sorted(k_45)
    V5_vecs = []
    for nu_l in range(6):
        act_l = sum(1 for v in w5_pool if nu_ones(v) <= nu_l)
        if act_l == 0:
            continue
        eqs = [[sp.Rational(p_45[(u, w5_pool[cp])].get(kv, 0)) for cp in range(act_l)] for u in u4_only for kv in k_45]
        eqs += [[pv[cp] for cp in range(act_l)] for pv in V5_vecs]
        for nv in sp.Matrix(eqs).nullspace():
            fv = sp.zeros(len(w5_pool), 1)
            for cp in range(act_l):
                fv[cp] = nv[cp]
            V5_vecs.append(fv)
    V_all = [{k: Fraction(1, 1)} for k in I4] + [clear_int_vec(v, w5_pool) for v in V5_vecs]
    V_all.sort(key=lambda d: (3 * max(nu_ones(k) for k in d) + max(sum(k) for k in d), max(nu_ones(k) for k in d), max(sum(k) for k in d), len(d)))
    U_eth7_champ = [{k: Fraction(1, 1)} for k in U4_14]
    V_eth7_champ = V_all[:21]
    _, _, _, det17 = fast_combo_det_numpy(U_eth7_champ, V_eth7_champ, 3, 2, 3, 17)
    _, _, _, det19 = fast_combo_det_numpy(U_eth7_champ, V_eth7_champ, 3, 2, 3, 19)
    _, _, _, det23 = fast_combo_det_numpy(U_eth7_champ, V_eth7_champ, 3, 2, 3, 23)
    d_eth7_champ = compute_full_four_densities(U_eth7_champ, V_eth7_champ, 3, 2, 17)
    print(f"  [eth_p <= 7 Champion] m0=3, certs=[(17, {det17}), (19, {det19}), (23, {det23})]:")
    print(f"    LogLow(SingleSup/SingleRearr/Dense) = {d_eth7_champ['delta_log_single_sup']*100:.3f}% / "
          f"{d_eth7_champ['delta_log_single_rearr']*100:.3f}% / {d_eth7_champ['delta_log_lower_dense']*100:.3f}% | "
          f"NatLow = {d_eth7_champ['delta_nat_lower_dense']*100:.3f}% | NatUp = {d_eth7_champ['delta_nat_upper_rigorous']*100:.3f}%!")

    # 2. Top-Down & Balanced Quota Search in I_6 x I_6 for genuine W_6-active eth_p <= 11突破!
    print("\n=== 2. Top-Down & Balanced Quota Search in I_6 x I_6 for W_6-Active eth_p <= 11 Breakthrough! ===")
    strategies = [
        ("TopDown_6543", [0, 1, 2, 6, 5, 4, 3], {0: 1, 1: 1, 2: 2, 6: 32, 5: 16, 4: 8, 3: 4}, {3: 3, 4: 3, 5: 3, 6: 3}),
        ("TopDown_6543_AllNu", [0, 1, 2, 6, 5, 4, 3], {0: 1, 1: 1, 2: 2, 6: 32, 5: 16, 4: 8, 3: 4}, {3: 3, 4: 4, 5: 5, 6: 6}),
        ("MidOut_5643_LowNu", [0, 1, 2, 5, 6, 4, 3], {0: 1, 1: 1, 2: 2, 5: 16, 6: 32, 4: 8, 3: 4}, {3: 2, 4: 3, 5: 3, 6: 3}),
        ("Quota_3_2_4_4_5_7_6_max", [0, 1, 2, 3, 4, 5, 6], {0: 1, 1: 1, 2: 2, 3: 2, 4: 4, 5: 7, 6: 32}, {3: 2, 4: 2, 5: 3, 6: 3}),
        ("Quota_3_1_4_3_5_6_6_max", [0, 1, 2, 3, 4, 5, 6], {0: 1, 1: 1, 2: 2, 3: 1, 4: 3, 5: 6, 6: 32}, {3: 1, 4: 2, 5: 2, 6: 3}),
        ("Quota_3_3_4_5_5_6_6_max", [0, 1, 2, 3, 4, 5, 6], {0: 1, 1: 1, 2: 2, 3: 3, 4: 5, 5: 6, 6: 32}, {3: 2, 4: 2, 5: 3, 6: 3}),
        ("PureEven_01246", [0, 1, 2, 4, 6, 5, 3], {0: 1, 1: 1, 2: 2, 4: 7, 6: 32, 5: 16, 3: 4}, {3: 2, 4: 3, 5: 3, 6: 3}),
        ("Order_012_3(2)_6_5_4", [0, 1, 2, 3, 6, 5, 4], {0: 1, 1: 1, 2: 2, 3: 2, 6: 32, 5: 16, 4: 8}, {3: 1, 4: 3, 5: 3, 6: 3}),
    ]

    best_eth11_list = []
    for name, w_ord, q_map, nu_map in strategies:
        U_cand = build_ordered_homogeneous_isotropic(w_ord, q_map, nu_map, poll_12)
        A_c = len(U_cand)
        w_cnt = {w: sum(1 for d in U_cand if max(sum(k) for k in d.keys()) == w) for w in range(7)}
        d_est = compute_full_four_densities(U_cand, U_cand, 1, 1, 31)
        print(f"  [{name:22s}] A={A_c:2d} {w_cnt} -> Surp={d_est['surplus_cross_m2']:+7.2f} | "
              f"LogLow={d_est['delta_log_lower_dense']*100:.2f}%, NatLow={d_est['delta_nat_lower_dense']*100:.2f}%")
        best_eth11_list.append((d_est["delta_log_lower_dense"], name, A_c, w_cnt, U_cand, d_est))

    best_eth11_list.sort(key=lambda x: x[0], reverse=True)
    certified_top_eth11 = []
    for _, name, A_c, w_cnt, U_cand, _ in best_eth11_list[:3]:
        if w_cnt[6] == 0 and len(certified_top_eth11) >= 1:
            continue
        # Verify zero {U8, U10, U11} leak
        for uc in U_cand:
            for vc in U_cand:
                tp = {}
                for uk, cu in uc.items():
                    for vk, cv in vc.items():
                        if sum(uk) + sum(vk) <= 8:
                            continue
                        for s_idx, mult in stuffle_dict(uk, vk).items():
                            for key, c in poll_12[s_idx].items():
                                tp[key] = tp.get(key, Fraction(0, 1)) + cu * cv * mult * c
                assert all(val == 0 for val in tp.values())

        print(f"\n  Certifying [{name}] (A={A_c}, W6_dim={w_cnt[6]})...")
        for mt in range(7, 22):
            if A_c * mt > 1300:
                break
            _, _, rk_c, db = fast_combo_det_numpy(U_cand, U_cand, 1, 1, mt, 10007)
            print(f"    m={mt:2d} ({A_c*mt}x{A_c*mt}): rank={rk_c}/{A_c*mt} (corank={A_c*mt - rk_c})")
            if db != 0:
                pc = int(sp.nextprime(2 * mt))
                certs = []
                for _ in range(4):
                    _, _, _, dp = fast_combo_det_numpy(U_cand, U_cand, 1, 1, mt, pc)
                    if dp:
                        certs.append((pc, dp))
                    pc = int(sp.nextprime(pc))
                if certs:
                    d_real = compute_full_four_densities(U_cand, U_cand, 1, 1, certs[0][0])
                    print(f"    ==> [CERTIFIED!] m0={mt}, certs={certs}: LogLow={d_real['delta_log_lower_dense']*100:.3f}%, "
                          f"NatLow={d_real['delta_nat_lower_dense']*100:.3f}%, SingleRearr={d_real['delta_log_single_rearr']*100:.3f}%!")
                    certified_top_eth11.append({
                        "name": name, "A": A_c, "w_counts": w_cnt, "m0": mt, "certs": certs,
                        "densities": d_real,
                        "U_combos": [{str(k): int(v) for k, v in d.items()} for d in U_cand],
                    })
                    break

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_24_topdown_eth11.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump({
            "eth7_asym_W9_champion": {
                "A": 14, "B": 21, "R": 3, "C": 2, "N_blk": 42, "m0": 3,
                "certs": [(17, det17), (19, det19), (23, det23)],
                "densities": d_eth7_champ,
                "V_combos": [{str(k): int(v) for k, v in d.items()} for d in V_eth7_champ],
            },
            "eth11_topdown_certified": certified_top_eth11,
        }, fp, indent=2)
    print(f"\nSaved topdown eth11 & eth7 champion audit to {out_path} in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    run_topdown()
