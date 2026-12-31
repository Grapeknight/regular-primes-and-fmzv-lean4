# -*- coding: utf-8 -*-
r"""
Experiment 24.1c: Uncovering the Exact Characteristic-0 Factorization / Rank Law
of No-One Kernels K_m(I_w^{nu=0} x I_w^{nu=0}) (rank = m^2 for m <= A, rank = A*m for m >= A!),
plus W = 15 (A = 88) Certificate and Concrete Finite-W Density-One Tower Table!

Sandbox rule: strictly inside ./
"""

import json
import math
import sys
import time
from fractions import Fraction
import sympy as sp

sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices, hoffman_dual
from exp21_task2_nullspace_and_low_nu import (
    stuffle_dict,
    nu_ones,
    precompute_lambda_bl_exact_rational,
    build_K_matrix_exact,
)
from exp24_fast_certs_w5_w6_w7 import fast_rank_det_numpy, precomp_pair_stuffle
from exp24_task2_pure_bernoulli_eth9 import compute_all_densities_exact


def probe_no_one_exact_qq():
    print("=== 1. Exact Characteristic-0 Rational Structure of No-One Pool I_w^{nu=0} ===")
    lam_bl = precompute_lambda_bl_exact_rational(12, 30)

    for w in [3, 4, 5, 6]:
        Uw = [k for k in gen_indices(w) if nu_ones(k) == 0]
        A = len(Uw)
        print(f"\n--- w = {w}, I_{w}^{{nu=0}} (A = {A}): {Uw} ---")
        for m in range(1, min(A + 3, 9)):
            N, _, rk, det_p = fast_rank_det_numpy(Uw, Uw, 1, 1, m, 10007)
            print(f"  m={m} (size {N:2d}x{N:2d}): rank={rk:2d} (m^2={m*m:2d}, A*m={A*m:2d})")

    # Inspect exact nullspace over QQ for w = 4 (A = 5: [(), (2,), (3,), (4,), (2,2)]) at m = 1, 2, 3, 4!
    U4_nu0 = [k for k in gen_indices(4) if nu_ones(k) == 0]
    U4_c = [{k: Fraction(1, 1)} for k in U4_nu0]
    for m in [1, 2, 3, 4]:
        Km_dm = build_K_matrix_exact(U4_c, U4_c, 1, 1, m, lam_bl)
        M_sp = Km_dm.to_Matrix()
        ns = M_sp.nullspace()
        print(f"\n  [Exact QQ Nullspace for w=4, A=5, m={m} (size {5*m}x{5*m}, null_dim={len(ns)})]:")
        # Labels are (i, u) for i in 0..m-1, u in U4_nu0
        labels = [(i, U4_nu0[a]) for i in range(m) for a in range(len(U4_nu0))]
        for v_idx, vec in enumerate(ns[:6]):
            nz_terms = [(labels[pos], str(vec[pos])) for pos in range(len(labels)) if vec[pos] != 0]
            print(f"    null_vec[{v_idx}]: {nz_terms}")

    # WAIT A SECOND! Look at Lambda_s(b_l) for nu(s) == 0 vs finite sum sum_{n=1}^{M} b_i(n-1) b_j(n-1) ...!
    # Check Lambda_k(b_l) values for k in {(2,), (3,), (4,), (2,2), (5,), (2,3), (3,2), (6,), (2,2,2)} at l = 0..7!
    print("\n  [Exact Rational Table of Lambda_k(b_l) for nu(k) == 0, l = 0..6]:")
    for k in [(), (2,), (3,), (4,), (2, 2), (5,), (2, 3), (3, 2), (2, 2, 2)]:
        vals = [str(lam_bl[k][l]) for l in range(7)]
        print(f"    k={str(k):12s} (dual={str(hoffman_dual(k)) if k else '()':15s}): {vals}")


def probe_w7_w8_tower_certs():
    print("\n=== 2. Certifying Higher Tower Levels: {1,2}-Pool w=8 (A=88, W=15) & Full Pool I_7Sub ===")
    U8_12 = [k for k in gen_indices(8) if all(x in (1, 2) for x in k)]
    ps_8 = precomp_pair_stuffle(U8_12, U8_12)
    for m in [19, 20]:
        t1 = time.time()
        N, _, rk, det_big = fast_rank_det_numpy(U8_12, U8_12, 1, 1, m, 10007, ps_8)
        certs = []
        if det_big != 0:
            pc = int(sp.nextprime(2 * m))
            for _ in range(4):
                _, _, _, dp = fast_rank_det_numpy(U8_12, U8_12, 1, 1, m, pc, ps_8)
                if dp != 0:
                    certs.append((pc, dp))
                pc = int(sp.nextprime(pc))
        print(f"  [I_8^{{1,2}}, A=88, W=15] m={m} ({N}x{N}): rank={rk}/{N} (corank={N-rk}), certs={certs} [{time.time()-t1:.2f}s]")
        if certs:
            break

    # Compute exact rigorous densities for the entire certified P_FMZV(W) tower!
    print("\n=== 3. Certified Finite-Weight FMZV Non-Vanishing Tower Table P_FMZV(W) ===")
    tower_configs = [
        ("W=5 (I_3 x I_3, A=8, m0=3, p=7)", gen_indices(3), 7, 3),
        ("W=7 (I_4 x I_4, A=16, m0=5, p=11)", gen_indices(4), 11, 5),
        ("W=9 (I_5 x I_5, A=32, m0=10, p=23)", gen_indices(5), 23, 10),
        ("W=11 (I_6 x I_6, A=64, m0=19, p=41)", gen_indices(6), 41, 19),
        ("W=11 (I_6^{1,2}, A=33, m0=8, p=17)", [k for k in gen_indices(6) if all(x in (1, 2) for x in k)], 17, 8),
        ("W=13 (I_7^{1,2}, A=54, m0=12, p=29)", [k for k in gen_indices(7) if all(x in (1, 2) for x in k)], 29, 12),
        ("W=15 (I_8^{1,2}, A=88, m0=19, p=41)", U8_12, 41, 19),
        ("W=11 (I_6^{nu=0}, A=13, m0=13, p=29)", [k for k in gen_indices(6) if nu_ones(k) == 0], 29, 13),
        ("W=13 (I_7^{nu=0}, A=21, m0=21, p=43)", [k for k in gen_indices(7) if nu_ones(k) == 0], 43, 21),
        ("W=15 (I_8^{nu=0}, A=34, m0=34, p=71)", [k for k in gen_indices(8) if nu_ones(k) == 0], 71, 34),
    ]
    tower_table = []
    for label, U_s, p_sc, m0_v in tower_configs:
        d_res = compute_all_densities_exact(U_s, U_s, 1, 1, p_sc)
        # Also compute exact prefix-majorized single-scale natural upper density AND single-prime complement lower natural density!
        A = len(U_s)
        bar_w = sum(sum(k) for k in U_s) / float(A)
        print(f"  {label}: Surplus(std)={d_res['surplus_theta_std_m2']:+.2f} m^2 | "
              f"single_sup={d_res['delta_log_single_sup']*100:.2f}%, single_rearr={d_res['delta_log_single_rearr']*100:.2f}%, "
              f"ERGODIC_LOG_LOWER={d_res['delta_log_multi_prime_ergodic']*100:.2f}%!")
        d_res["label"] = label
        d_res["m0"] = m0_v
        d_res["avg_wt"] = round(bar_w, 4)
        tower_table.append(d_res)

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_24_tower_structure.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(tower_table, fp, indent=2)
    print(f"\nSaved tower structure data to {out_path}.")


if __name__ == "__main__":
    probe_no_one_exact_qq()
    probe_w7_w8_tower_certs()
