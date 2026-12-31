# -*- coding: utf-8 -*-
r"""
Experiment 24.2d: Pure Linear Asymmetric Bilateral Kernels (ZERO Quadratic Self-Isotropy Bottleneck!)
  1. W_max = 10 (eth_p <= 9): U subset I_4 x V subset Q<I_6> (eliminating U_8 only; instant 0.3s wt<=9 load!).
  2. W_max = 12 (eth_p <= 11): U = I_4 (+) U_5[k] x V subset Q<I_7> (128-dim right pool! eliminating U_8, U_10, U_11!).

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
from exp24_task2_pure_bernoulli_eth9 import (
    verify_fmzv_basis_up_to_wt9,
    remainder_expansion_wt10,
    proper_prefix_U8_check,
    fast_combo_det_numpy,
)
from exp24_eth11_w12_and_optimal_eth9 import (
    verify_fmzv_basis_up_to_wt11,
    non_bernoulli_pollution_wt12,
    compute_full_four_densities,
    clear_int_vec,
)


def build_right_orth_homogeneous(U_pure_list, max_w_right, poll_fn):
    """
    Given left pure index list U_pure_list, build full weight-homogeneous, nu-layered integer basis
    of V subset Q<I_{max_w_right}> orthogonal to U_pure_list under poll_fn(s_idx)!
    """
    V_combos = []
    w_counts = {}
    for w_v in range(max_w_right + 1):
        if w_v == 0:
            V_combos.append({(): Fraction(1, 1)})
            w_counts[0] = 1
            continue
        pool_v = sorted([k for k in gen_indices(w_v) if sum(k) == w_v], key=lambda k: (nu_ones(k), k))
        p_uv = {}
        keys_uv = set()
        for u in U_pure_list:
            if sum(u) + w_v <= 8:
                continue
            for v in pool_v:
                d = {}
                for s_idx, mult in stuffle_dict(u, v).items():
                    for key, c in poll_fn(s_idx).items():
                        d[key] = d.get(key, Fraction(0, 1)) + mult * c
                d = {k: val for k, val in d.items() if val != 0}
                if d:
                    p_uv[(u, v)] = d
                    keys_uv.update(d.keys())
        keys_uv = sorted(keys_uv)
        if not keys_uv:
            V_combos.extend([{v: Fraction(1, 1)} for v in pool_v])
            w_counts[w_v] = len(pool_v)
        else:
            vecs_v = []
            max_nu_v = max(nu_ones(v) for v in pool_v)
            for nu_l in range(max_nu_v + 1):
                act_l = sum(1 for v in pool_v if nu_ones(v) <= nu_l)
                if act_l == 0:
                    continue
                eqs = []
                for u in U_pure_list:
                    if sum(u) + w_v <= 8:
                        continue
                    for kuv in keys_uv:
                        row = [sp.Rational(p_uv.get((u, pool_v[cp]), {}).get(kuv, 0)) for cp in range(act_l)]
                        if any(x != 0 for x in row):
                            eqs.append(row)
                for pv in vecs_v:
                    eqs.append([pv[cp] for cp in range(act_l)])
                ns = sp.Matrix(eqs).nullspace() if eqs else [
                    sp.Matrix([1 if r == c else 0 for r in range(act_l)]) for c in range(act_l)
                ]
                for nv in ns:
                    fv = sp.zeros(len(pool_v), 1)
                    for cp in range(act_l):
                        fv[cp] = nv[cp]
                    vecs_v.append(fv)
            V_combos.extend([clear_int_vec(fv, pool_v) for fv in vecs_v])
            w_counts[w_v] = len(vecs_v)
    return V_combos, w_counts


def run_asym_breakthrough():
    t0 = time.time()
    print("=== 1. Testing W_max = 10 Asymmetric U(I_4) x V(I_6) for eth_p <= 9 ===")
    z9, zs9 = verify_fmzv_basis_up_to_wt9()
    idx_10 = gen_indices(10)
    poll_10_map = {}
    for k in idx_10:
        if not k or sum(k) <= 8:
            poll_10_map[k] = {}
        else:
            d = {}
            for (mon, mu), c in remainder_expansion_wt10(k, z9, zs9).items():
                if mon == 'U8':
                    d[('REM', mu)] = c
            for eta, c in proper_prefix_U8_check({k: Fraction(1, 1)}, z9).items():
                d[('PP', eta)] = c
            poll_10_map[k] = d

    I4 = gen_indices(4)
    I4_low = sorted(I4, key=lambda k: (3 * nu_ones(k) + sum(k), sum(k), k))
    asym_eth9_certs = []
    for a4 in [16, 15, 14, 12]:
        U4_use = I4_low[:a4]
        V6_all, w_cnt6 = build_right_orth_homogeneous(U4_use, 6, lambda s: poll_10_map[s])
        V6_all.sort(key=lambda d: (3 * max(nu_ones(k) for k in d) + max(sum(k) for k in d), max(nu_ones(k) for k in d), max(sum(k) for k in d), len(d)))
        print(f"  U(I_4)[{a4}] -> V(I_6) total orthogonal dim = {len(V6_all)} (by wt: {w_cnt6})")
        for Rm, Cm in [(2, 1), (5, 2), (3, 1), (3, 2)]:
            if (Rm * a4) % Cm != 0:
                continue
            B_need = (Rm * a4) // Cm
            if B_need > len(V6_all):
                continue
            U_c = [{u: Fraction(1, 1)} for u in U4_use]
            V_c = V6_all[:B_need]
            d_est = compute_full_four_densities(U_c, V_c, Rm, Cm, 23)
            print(f"    (R={Rm},C={Cm}, B={B_need}, N_blk={Rm*a4}): Surp={d_est['surplus_cross_m2']:+.2f} | "
                  f"LogLow={d_est['delta_log_lower_dense']*100:.2f}%, NatLow={d_est['delta_nat_lower_dense']*100:.2f}%")
            if d_est["delta_log_lower_dense"] > 0.3714:
                for mt in range(3, 10):
                    if Rm * a4 * mt > 650:
                        break
                    _, _, rk_a, db = fast_combo_det_numpy(U_c, V_c, Rm, Cm, mt, 10007)
                    print(f"      testing m={mt} ({Rm*a4*mt}x{Rm*a4*mt}): rank={rk_a}/{Rm*a4*mt}")
                    if db != 0:
                        pc = int(sp.nextprime((Rm + Cm) * mt))
                        certs = []
                        for _ in range(3):
                            _, _, _, dp = fast_combo_det_numpy(U_c, V_c, Rm, Cm, mt, pc)
                            if dp:
                                certs.append((pc, dp))
                            pc = int(sp.nextprime(pc))
                        if certs:
                            d_real = compute_full_four_densities(U_c, V_c, Rm, Cm, certs[0][0])
                            print(f"      ==> [NEW eth_p <= 9 RECORD!!] m0={mt}, certs={certs}: "
                                  f"LogLow={d_real['delta_log_lower_dense']*100:.3f}%, NatLow={d_real['delta_nat_lower_dense']*100:.3f}%!")
                            asym_eth9_certs.append({
                                "A": a4, "B": B_need, "R": Rm, "C": Cm, "m0": mt, "certs": certs, "densities": d_real
                            })
                            break

    print("\n=== 2. Testing W_max = 12 Asymmetric U(I_4 + low W_5) x V(I_7) (128-dim pool!) for eth_p <= 11 ===")
    z11, zs11, _ = verify_fmzv_basis_up_to_wt11()
    poll_12_map = {k: non_bernoulli_pollution_wt12(k, z11, zs11, {'U8', 'U10', 'U11'}) for k in gen_indices(12)}

    W5_low = sorted([k for k in gen_indices(5) if sum(k) == 5], key=lambda k: (nu_ones(k), k))
    asym_eth11_certs = []
    for a4, a5 in [(16, 2), (15, 3), (14, 2), (14, 4), (16, 0), (14, 0)]:
        # Note: if a5 == 0, U subset I_4 and V subset I_7 has total weight 4 + 7 = 11 -> STILL PROVES eth_p <= 9!!
        # Wait: 4 + 7 = 11 has NO Z_11!! So (16, 0) and (14, 0) in I_4 x V(I_7) ACTUALLY PROVE eth_p <= 9!!
        # And when a5 >= 1 (5 + 7 = 12) OR U subset I_4 x V subset I_8 (4 + 8 = 12!), Z_11 ENTERS -> PROVES eth_p <= 11!!
        U_use = I4_low[:a4] + W5_low[:a5]
        V7_all, w_cnt7 = build_right_orth_homogeneous(U_use, 7, lambda s: poll_12_map[s])
        V7_all.sort(key=lambda d: (3 * max(nu_ones(k) for k in d) + max(sum(k) for k in d), max(nu_ones(k) for k in d), max(sum(k) for k in d), len(d)))
        A_tot = len(U_use)
        target_prop = "eth_p <= 9 (W_max=11!)" if a5 == 0 else "eth_p <= 11 (W_max=12!)"
        print(f"  [{target_prop}] U(I4:{a4}+W5:{a5}, A={A_tot}) -> V(I_7) dim = {len(V7_all)} (by wt: {w_cnt7})")
        for Rm, Cm in [(2, 1), (3, 1), (5, 2), (4, 1), (3, 2)]:
            if (Rm * A_tot) % Cm != 0:
                continue
            B_need = (Rm * A_tot) // Cm
            if B_need > len(V7_all):
                continue
            U_c = [{u: Fraction(1, 1)} for u in U_use]
            V_c = V7_all[:B_need]
            d_est = compute_full_four_densities(U_c, V_c, Rm, Cm, 29)
            print(f"    (R={Rm},C={Cm}, B={B_need}, N_blk={Rm*A_tot}): Surp={d_est['surplus_cross_m2']:+.2f} | "
                  f"LogLow={d_est['delta_log_lower_dense']*100:.2f}%, NatLow={d_est['delta_nat_lower_dense']*100:.2f}%")
            if d_est["delta_log_lower_dense"] > 0.375:
                for mt in range(3, 11):
                    if Rm * A_tot * mt > 950:
                        break
                    _, _, rk_a, db = fast_combo_det_numpy(U_c, V_c, Rm, Cm, mt, 10007)
                    print(f"      testing m={mt} ({Rm*A_tot*mt}x{Rm*A_tot*mt}): rank={rk_a}/{Rm*A_tot*mt}")
                    if db != 0:
                        pc = int(sp.nextprime((Rm + Cm) * mt))
                        certs = []
                        for _ in range(3):
                            _, _, _, dp = fast_combo_det_numpy(U_c, V_c, Rm, Cm, mt, pc)
                            if dp:
                                certs.append((pc, dp))
                            pc = int(sp.nextprime(pc))
                        if certs:
                            d_real = compute_full_four_densities(U_c, V_c, Rm, Cm, certs[0][0])
                            print(f"      ==> [CERTIFIED {target_prop}!!] m0={mt}, certs={certs}: "
                                  f"LogLow={d_real['delta_log_lower_dense']*100:.3f}%, NatLow={d_real['delta_nat_lower_dense']*100:.3f}%!")
                            asym_eth11_certs.append({
                                "prop": target_prop, "a4": a4, "a5": a5, "A": A_tot, "B": B_need, "R": Rm, "C": Cm,
                                "m0": mt, "certs": certs, "densities": d_real,
                            })
                            break

    # ALSO test Symmetric I_5 + U_6 where we keep fewer W_3 (e.g. only wt 0,1,2 + W_4[low] + W_5[low] + W_6)!
    # Wait: why did PureEven_01246 get A=21 with W3=3, W4=7, W5=6, W6=1? What if we skip W_3 and W_5 completely: ONLY EVEN WEIGHTS {0, 2, 4, 6}?!
    # WAIT A SECOND!! STOP AND CALCULATE ONLY EVEN WEIGHTS {0, 2, 4, 6}!!
    # IF WE ONLY USE EVEN-WEIGHT INDICES {wt 0 (1), wt 2 (2), wt 4 (8), wt 6 (32)} (total 43 indices!):
    # EVERY PAIR u * v HAS EVEN TOTAL WEIGHT (0, 2, 4, 6, 8, 10, 12)!!
    # SO NO ODD TOTAL WEIGHT (9 or 11) EVER OCCURS!!
    # AND AT EVEN TOTAL WEIGHTS 10 AND 12:
    #   - Does U_11 (weight 11) appear at total weight 12?! YES, in weight-1 remainder Lambda_(1) & suffix (1)! (Only 2 forms!)
    #   - What about W_4 (8) x W_6 (32) = weight 10? Only U_8 (4 forms)! NO W_3 x W_6, NO W_5 x W_6!!
    print("\n=== 3. Testing Pure Even-Weight Subspace {0, 2, 4, 6} (43-dim pool, ZERO odd-weight cross constraints!) ===")
    from exp24_topdown_eth11_and_eth7_champ import build_ordered_homogeneous_isotropic
    for k4_ev in [4, 5, 6, 7, 8]:
        U_ev = build_ordered_homogeneous_isotropic(
            [0, 2, 4, 6], {0: 1, 1: 0, 2: 2, 3: 0, 4: k4_ev, 5: 0, 6: 32},
            {2: 2, 4: 3, 6: 3}, poll_12_map
        )
        wc_ev = {w: sum(1 for d in U_ev if max(sum(k) for k in d.keys()) == w) for w in [0, 2, 4, 6]}
        d_ev = compute_full_four_densities(U_ev, U_ev, 1, 1, 31)
        print(f"  [PureEven k4={k4_ev}] A={len(U_ev)} {wc_ev} -> Surp={d_ev['surplus_cross_m2']:+.2f} | LogLow={d_ev['delta_log_lower_dense']*100:.2f}%")

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_24_asym_w10_w12.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump({
            "asym_eth9_W10": asym_eth9_certs,
            "asym_W11_W12": asym_eth11_certs,
        }, fp, indent=2)
    print(f"\nSaved asymmetric W10/W12 audit to {out_path} in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    run_asym_breakthrough()
