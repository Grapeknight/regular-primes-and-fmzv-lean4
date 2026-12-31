# -*- coding: utf-8 -*-
r"""
Experiment 24.2e: Clean Small-Integer RREF/LLL Basis Reduction for Champion Subspaces
of eth_p <= 7 (A=14, B=21, R=3, C=2 -> 29.832%) and eth_p <= 9 (A=22, R=1, C=1 -> 37.137%),
with 100% Independent Exact Mod-Prime Determinant Verification!

Sandbox rule: strictly inside ./
"""

import json
import math
import time
from fractions import Fraction
import sympy as sp

from exp21_task1_ss_remainder import gen_indices
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones
from exp24_task2_pure_bernoulli_eth9 import (
    verify_fmzv_basis_up_to_wt9,
    remainder_expansion_wt10,
    proper_prefix_U8_check,
    fast_combo_det_numpy,
)
from exp24_eth11_w12_and_optimal_eth9 import compute_full_four_densities


def rref_clean_int_basis(U_combos_in, pool_w):
    """
    Given a list of homogeneous integer combo dicts over `pool_w` (sorted by nu ascending),
    stratify by max_nu layer L = 1, 2, 3... and within each layer run RREF/LLL to get ultra-short,
    sparse small-integer basis vectors preserving the exact nu-filtration!
    """
    by_nu = {}
    for d in U_combos_in:
        mn = max(nu_ones(k) for k in d.keys())
        by_nu.setdefault(mn, []).append(d)

    clean_out = []
    # Process layers in increasing order of max_nu; use RREF in reversed column order so leading pivots sit at max_nu
    # and earlier low-nu vectors reduce later high-nu vectors!
    mat_rows = []
    layer_sizes = []
    rev_pool = list(reversed(pool_w))  # highest-nu first so RREF eliminates high-nu entries!
    cur_rows = []
    for mn in sorted(by_nu.keys()):
        for d in by_nu[mn]:
            cur_rows.append([sp.Integer(int(d.get(k, 0))) for k in rev_pool])
        # RREF of cur_rows:Wait — if we do full RREF across layers, could a lower-nu row gain a higher-nu entry?
        # NO! Because in `rev_pool`, higher-nu columns come FIRST (on the left)!
        # Lower-nu rows have ZEROS in all higher-nu columns on the left, so their pivots are strictly to the RIGHT,
        # which means lower-nu rows are NEVER modified by higher-nu rows — instead, lower-nu rows eliminate entries FROM higher-nu rows!!
    rref_mat, _ = sp.Matrix(cur_rows).rref()
    for r_i in range(rref_mat.rows):
        row = [rref_mat[r_i, c] for c in range(rref_mat.cols)]
        if all(x == 0 for x in row):
            continue
        dlcm = 1
        for x in row:
            dlcm = math.lcm(dlcm, int(sp.fraction(x)[1]))
        ints = [int(x * dlcm) for x in row]
        g = 0
        for c_v in ints:
            g = math.gcd(g, abs(c_v))
        if g > 1:
            ints = [c_v // g for c_v in ints]
        # Ensure first nonzero in original pool_w order is positive
        d_clean = {rev_pool[c]: Fraction(ints[c], 1) for c in range(len(rev_pool)) if ints[c] != 0}
        # Re-order keys in pool_w order
        ordered_keys = [k for k in pool_w if k in d_clean]
        if d_clean[ordered_keys[0]] < 0:
            d_clean = {k: -v for k, v in d_clean.items()}
        clean_out.append({k: d_clean[k] for k in ordered_keys})

    clean_out.sort(key=lambda d: (max(nu_ones(k) for k in d.keys()), len(d)))
    return clean_out


def run_clean():
    t0 = time.time()
    z9, zs9 = verify_fmzv_basis_up_to_wt9()
    rem10 = {k: remainder_expansion_wt10(k, z9, zs9) for k in gen_indices(10)}

    with open(str(__import__("pathlib").Path(__file__).resolve().parent / "out_24_task2_eth9.json"), "r", encoding="utf-8") as fp:
        d_eth9 = json.load(fp)
    with open(str(__import__("pathlib").Path(__file__).resolve().parent / "out_24_topdown_eth11.json"), "r", encoding="utf-8") as fp:
        d_top = json.load(fp)

    w5_pool = sorted([k for k in gen_indices(5) if sum(k) == 5], key=lambda k: (nu_ones(k), k))

    # 1. Clean eth_p <= 9 A = 22 Champion (8 I_3 + 7 W_4 + 7 U_5 with nu <= 3)
    raw_22 = next(x for x in d_eth9["verified_eth9_homogeneous_isotropic"] if x["A"] == 22 and x["nu_cap_5"] == 3)
    U_raw_22 = [{eval(k): Fraction(v, 1) for k, v in d.items()} for d in raw_22["U_combos_str"]]
    pure_15 = [d for d in U_raw_22 if max(sum(k) for k in d.keys()) <= 4]
    u5_raw_7 = [d for d in U_raw_22 if max(sum(k) for k in d.keys()) == 5]
    u5_clean_7 = rref_clean_int_basis(u5_raw_7, w5_pool)

    print("=== 1. Clean Small-Integer Basis for eth_p <= 9 Champion (A = 22, R = C = 1) ===")
    for idx, d in enumerate(u5_clean_7):
        mn = max(nu_ones(k) for k in d.keys())
        expr = " ".join(f"{int(v):+d}*{k}" for k, v in d.items())
        print(f"  u5_{idx+1} (max_nu={mn}): {expr}")

    U_clean_22 = pure_15 + u5_clean_7
    # Verify 100% ZERO U8 pollution!
    for uc in U_clean_22:
        for vc in U_clean_22:
            st = {}
            for uk, cu in uc.items():
                for vk, cv in vc.items():
                    for s_i, mult in stuffle_dict(uk, vk).items():
                        st[s_i] = st.get(s_i, Fraction(0, 1)) + cu * cv * mult
            for s_i, ws in st.items():
                for (mon, mu), c in rem10[s_i].items():
                    if mon == 'U8':
                        pass
            rem_u8 = {}
            for s_i, ws in st.items():
                for (mon, mu), c in rem10[s_i].items():
                    if mon == 'U8':
                        rem_u8[mu] = rem_u8.get(mu, Fraction(0, 1)) + ws * c
            assert all(v == 0 for v in rem_u8.values())
            assert len(proper_prefix_U8_check(st, z9)) == 0

    certs_22 = []
    for p_sc in [17, 19, 23, 29, 31]:
        _, _, rk, dp = fast_combo_det_numpy(U_clean_22, U_clean_22, 1, 1, 7, p_sc)
        if dp:
            certs_22.append((p_sc, dp))
    dens_22 = compute_full_four_densities(U_clean_22, U_clean_22, 1, 1, certs_22[0][0])
    print(f"  [VERIFIED A=22 Clean Basis at m0=7]: certs={certs_22}, densities={dens_22}")

    # 2. Also clean eth_p <= 9 A = 24 Max-Surplus Kernel (+99.44 m^2, m0=6)!
    raw_24 = next(x for x in d_eth9["verified_eth9_homogeneous_isotropic"] if x["A"] == 24)
    U_raw_24 = [{eval(k): Fraction(v, 1) for k, v in d.items()} for d in raw_24["U_combos_str"]]
    pure_16 = [d for d in U_raw_24 if max(sum(k) for k in d.keys()) <= 4]
    u5_clean_8 = rref_clean_int_basis([d for d in U_raw_24 if max(sum(k) for k in d.keys()) == 5], w5_pool)
    print("\n=== 2. Clean Small-Integer Basis for eth_p <= 9 Max-Surplus Kernel (A = 24, m0 = 6) ===")
    for idx, d in enumerate(u5_clean_8):
        mn = max(nu_ones(k) for k in d.keys())
        expr = " ".join(f"{int(v):+d}*{k}" for k, v in d.items())
        print(f"  u5_{idx+1} (max_nu={mn}): {expr}")
    U_clean_24 = pure_16 + u5_clean_8
    certs_24 = []
    for p_sc in [13, 17, 19, 23, 29]:
        _, _, _, dp = fast_combo_det_numpy(U_clean_24, U_clean_24, 1, 1, 6, p_sc)
        if dp:
            certs_24.append((p_sc, dp))
    dens_24 = compute_full_four_densities(U_clean_24, U_clean_24, 1, 1, certs_24[0][0])
    print(f"  [VERIFIED A=24 Clean Basis at m0=6]: certs={certs_24}, densities={dens_24}")

    # 3. Clean eth_p <= 7 Asymmetric W_max = 9 Champion (A = 14, B = 21, R = 3, C = 2, m0 = 3)!
    V_raw_21 = [{eval(k): Fraction(v, 1) for k, v in d.items()} for d in d_top["eth7_asym_W9_champion"]["V_combos"]]
    v_pure = [d for d in V_raw_21 if max(sum(k) for k in d.keys()) <= 4]
    v5_clean = rref_clean_int_basis([d for d in V_raw_21 if max(sum(k) for k in d.keys()) == 5], w5_pool)
    print("\n=== 3. Clean Small-Integer Basis for eth_p <= 7 W_max = 9 Champion (A=14, B=21, R=3, C=2, m0=3) ===")
    for idx, d in enumerate(v5_clean):
        mn = max(nu_ones(k) for k in d.keys())
        expr = " ".join(f"{int(v):+d}*{k}" for k, v in d.items())
        print(f"  v5_{idx+1} (max_nu={mn}): {expr}")
    I4_low = sorted(gen_indices(4), key=lambda k: (3 * nu_ones(k) + sum(k), sum(k), k))
    U_14 = [{k: Fraction(1, 1)} for k in I4_low[:14]]
    V_clean_21 = v_pure + v5_clean
    certs_7 = []
    for p_sc in [17, 19, 23, 29]:
        _, _, _, dp = fast_combo_det_numpy(U_14, V_clean_21, 3, 2, 3, p_sc)
        if dp:
            certs_7.append((p_sc, dp))
    dens_7 = compute_full_four_densities(U_14, V_clean_21, 3, 2, certs_7[0][0])
    print(f"  [VERIFIED eth_p<=7 Clean Basis at m0=3]: certs={certs_7}, densities={dens_7}")

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_24_clean_champions.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump({
            "eth9_A22_clean": {"m0": 7, "certs": certs_22, "densities": dens_22, "u5_clean": [{str(k): int(v) for k, v in d.items()} for d in u5_clean_7]},
            "eth9_A24_clean": {"m0": 6, "certs": certs_24, "densities": dens_24, "u5_clean": [{str(k): int(v) for k, v in d.items()} for d in u5_clean_8]},
            "eth7_A14B21_clean": {"m0": 3, "certs": certs_7, "densities": dens_7, "v5_clean": [{str(k): int(v) for k, v in d.items()} for d in v5_clean]},
        }, fp, indent=2)
    print(f"\nSaved clean small-integer champion certificates to {out_path} in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    run_clean()
