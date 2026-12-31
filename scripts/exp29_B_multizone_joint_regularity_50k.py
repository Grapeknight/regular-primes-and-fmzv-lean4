# -*- coding: utf-8 -*-
r"""
Experiment 29.2:
  1. Analytical & Exact Rational/High-Precision Density Synthesis for Three-Zone Joint Partial Regularity:
     - Theorem 29.3A (Zero-loss natural & logarithmic lower density synthesis for Zone I sub-critical
       2k <= sqrt(p)/(log p)^{1/2+eps}, Zone II cyclotomic points d in {2, 4, 6}, and Zone III terminal windows:
       B_{p-5} != 0, eth_p <= 5, eth_p <= 7, eth_p <= 9, and FMZV(11)), PLUS exact kappa -> +infty
       single-scale dense-prime rearrangement closed-form upgrade!
     - Theorem 29.3B (Critical scale 2k <= c*sqrt(p/log p) + extended cyclotomic orders d <= 8, 10, 12 +
       Zone III terminal windows: including Dirichlet arithmetic-progression uniform-subtraction rearrangement
       theorem for d <= 10, FMZV(11) for d <= 12, and honest gap diagnosis 0.371358 vs 0.375000 for pure
       Bernoulli eth_p <= 9 on full d <= 12).
  2. 100% Exact Arithmetic Scan across ALL 5,131 odd primes 5 <= p <= 50,000 measuring empirical single-zone
     and three-zone joint satisfaction rates across cumulative prefixes and dyadic windows!

Sandbox rule: strictly inside ./
"""

import json
import math
import os
import sys
import time
from fractions import Fraction
import numpy as np
import sympy as sp

sys.stdout.reconfigure(line_buffering=True)


def batch_mod_inv(n: int, p: int) -> np.ndarray:
    """
    O(n) Montgomery batch modular inversion for [1, 2, ..., n] mod p (1 <= n < p).
    Zero modular exponentiation inside the loop (only ONE pow at the end)!
    """
    arr = np.arange(1, n + 1, dtype=np.int64)
    pref = np.empty(n, dtype=np.int64)
    cur = 1
    # Fast C-speed loop or chunked prefix product
    # Note: for n <= 25000, a simple Python loop over ints takes ~1.2 ms!
    pref_list = [0] * n
    for i in range(1, n + 1):
        cur = (cur * i) % p
        pref_list[i - 1] = cur
    inv_all = pow(cur, p - 2, p)
    invs = [0] * n
    for i in range(n - 1, 0, -1):
        invs[i] = (inv_all * pref_list[i - 1]) % p
        inv_all = (inv_all * (i + 1)) % p
    invs[0] = inv_all
    return np.array(invs, dtype=np.int64)


def is_bernoulli_divisible_mod_p(p: int, two_k: int) -> bool:
    """
    100% exact check whether p | num(B_{2k}) for a given even index 2 <= 2k <= p - 3.
    Uses half-interval sum S_p^{(2)}(k) = sum_{b=1}^{m_p} b^{2k-1} == 2*(2^{-2k} - 1)*B_{2k}/(2k) (mod p)
    whenever 2^{2k} != 1 (mod p); if 2^{2k} == 1 (mod p), automatically switches to smallest base a >= 3
    with a^{2k} != 1 (mod p) using exact full-interval Voronoi congruence:
      sum_{x=1}^{p-1} floor(a*x/p) * x^{2k-1} == (a - a^{-(2k-1)}) * B_{2k}/(2k) (mod p)!
    """
    assert 2 <= two_k <= p - 3 and (two_k % 2 == 0)
    m_p = (p - 1) // 2
    if pow(2, two_k, p) != 1:
        # Fast vectorized modular power sum over 1..m_p
        # Compute b^{2k - 1} mod p using binary exponentiation on numpy array
        bs = np.arange(1, m_p + 1, dtype=np.int64)
        res = np.ones(m_p, dtype=np.int64)
        base = bs.copy()
        exp = two_k - 1
        while exp > 0:
            if exp & 1:
                res = (res * base) % p
            base = (base * base) % p
            exp >>= 1
        s_val = int(np.sum(res) % p)
        return (s_val == 0)
    else:
        # Fallback to smallest integer a >= 3 with a^{2k} != 1 mod p (guaranteed to exist since 2k < p - 1!)
        a_base = 3
        while pow(a_base, two_k, p) == 1:
            a_base += 1
        xs = np.arange(1, p, dtype=np.int64)
        quots = (a_base * xs) // p
        res = np.ones(p - 1, dtype=np.int64)
        base = xs.copy()
        exp = two_k - 1
        while exp > 0:
            if exp & 1:
                res = (res * base) % p
            base = (base * base) % p
            exp >>= 1
        v_sum = int(np.sum((quots * res) % p) % p)
        return (v_sum == 0)


def compute_exact_analytical_densities():
    """
    Reconstructs exact analytical constants from Volumes 16/19, 23, 24 and computes:
      1. Exact kappa -> +infty single-scale dense-prime rearrangement upgrade for eth_p <= 9 (A=22) & eth_p <= 7 (14x21);
      2. Exact Dirichlet arithmetic-progression uniform-subtraction rearrangement bounds for Theorem 29.3B (d <= 8, 10, 12).
    """
    # Load Volume 24 clean champions to verify exact channel weights & nu counts
    script_dir = os.path.dirname(__file__)
    with open(os.path.join(script_dir, "out_24_clean_champions.json"), "r", encoding="utf-8") as f:
        v24_champ = json.load(f)

    # Reconstruct A=22 symmetric kernel parameters for eth_p <= 9:
    # I_3[8] + (W_4 \ {(1,1,1,1)})[7] + U_5^{nu<=3}[7]
    # Let's count exact weights and nu_ones of all 22 channels:
    def nu_ones(t):
        return sum(1 for x in t if x == 1)

    I3 = [(), (1,), (2,), (1, 1), (3,), (1, 2), (2, 1), (1, 1, 1)]
    W4_7 = [(4,), (2, 2), (1, 3), (3, 1), (1, 1, 2), (1, 2, 1), (2, 1, 1)]
    u5_dicts = v24_champ["eth9_A22_clean"]["u5_clean"]
    U22_wt_nu = [(sum(t), nu_ones(t)) for t in (I3 + W4_7)]
    for d in u5_dicts:
        # Parse tuple keys
        max_wt = 0
        max_nu = 0
        for k_str in d.keys():
            tup = eval(k_str)
            max_wt = max(max_wt, sum(tup))
            max_nu = max(max_nu, nu_ones(tup))
        U22_wt_nu.append((max_wt, max_nu))
    assert len(U22_wt_nu) == 22

    A = 22
    R_mult = 1
    C_mult = 1
    N_blk = 22
    M_deg = 2
    C_inf = -0.5 * N_blk * M_deg * math.log(4.0)
    x0 = (A * C_mult) / (A - 1.0)  # 22 / 21
    y_M = float(N_blk - M_deg)     # 20
    A_rank = 0.5 * (M_deg - x0) * y_M + 0.5 * (N_blk - M_deg) ** 2

    sum_wt_U = sum(w for w, _ in U22_wt_nu)
    sum_nu_U = sum(nu for _, nu in U22_wt_nu)
    wt_slope = 2 * sum_wt_U

    def E_lem41(x):
        row_ind = (max(0.0, 2.0 - x) - max(0.0, 1.0 - x)) * sum_nu_U
        col_ind = row_ind
        fl_i = sum(1.0 - k * x for k in range(1, int(1.0 / x) + 2) if k * x < 1.0)
        fl_ic = sum(max(0.0, 2.0 - k * x) - max(0.0, 1.0 - k * x) for k in range(2, int(2.0 / x) + 2) if k * x < 2.0)
        return row_ind + col_ind + A * (fl_i + fl_ic) + A * fl_i

    def L_func(x, th):
        if x <= th or x >= N_blk:
            return 0.0
        z = A * max(0.0, M_deg - x)
        return max(0.0, N_blk - x - z) + min(float(N_blk), z)

    def surplus_at_theta(th):
        bpts = {float(th), 2.0}
        for num_val in (2, 1):
            for k in range(1, int(num_val / th) + 2):
                pt = num_val / float(k)
                if th < pt < 2.0:
                    bpts.add(pt)
        bpts = sorted(bpts)
        E_above = sum(E_lem41(0.5 * (bpts[i] + bpts[i + 1])) * (bpts[i + 1] - bpts[i]) for i in range(len(bpts) - 1))
        return (A_rank - (wt_slope * th + E_above)) - C_inf

    def int_L_full(th):
        pts = sorted({float(th), float(N_blk)} | {p for p in [2.0, x0, 1.0] if th < p < N_blk})
        return sum(L_func(0.5 * (pts[i] + pts[i + 1]), th) * (pts[i + 1] - pts[i]) for i in range(len(pts) - 1))

    # Find exact theta_cross
    lo, hi = 0.01, 2.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if E_lem41(mid) > wt_slope:
            lo = mid
        else:
            hi = mid
    theta_cross = 0.5 * (lo + hi)

    # 1. Compute exact kappa -> +infty single-scale dense-prime natural lower density!
    # Notice: for Phi_{theta, infty}(u) = N_blk * L_theta(N_blk * u) on u in (theta/N_blk, 1),
    # because L_theta(x) is NON-INCREASING on (theta, N_blk), its non-increasing rearrangement on [0, 1] is SIMPLY
    # shifting the graph left by theta / N_blk:
    #   Phi_{theta, infty}^*(s) = N_blk * L_theta(theta + N_blk * s) for s in (0, 1 - theta/N_blk)!
    # Therefore, int_0^delta Phi_{theta, infty}^*(s) ds == int_{theta}^{theta + N_blk * delta} L_theta(x) dx!!
    # ZERO discretization error!! Pure exact piecewise-linear integral!!
    def int_L_prefix(th, delta):
        x_end = min(float(N_blk), th + N_blk * delta)
        if x_end <= th:
            return 0.0
        pts = sorted({float(th), x_end} | {p for p in [2.0, x0, 1.0] if th < p < x_end})
        return sum(L_func(0.5 * (pts[i] + pts[i + 1]), th) * (pts[i + 1] - pts[i]) for i in range(len(pts) - 1))

    best_nat_inf = 0.0
    best_th_inf = theta_cross
    best_log_exact = 0.0
    for i in range(501):
        th = theta_cross + (2.0 - theta_cross) * i / 500.0
        sp_th = surplus_at_theta(th)
        il_th = int_L_full(th)
        if sp_th / il_th > best_log_exact:
            best_log_exact = sp_th / il_th
        # Solve int_L_prefix(th, delta) == sp_th via 60-step bisection
        lo_d, hi_d = 0.0, 1.0
        for _ in range(60):
            md = 0.5 * (lo_d + hi_d)
            if int_L_prefix(th, md) >= sp_th:
                hi_d = md
            else:
                lo_d = md
        if hi_d > best_nat_inf:
            best_nat_inf = hi_d
            best_th_inf = th

    # 2. Dirichlet Arithmetic-Progression Uniform-Subtraction Rearrangement Lower Bound for d <= 8 and d <= 10!
    # Suppose P_{3,5,7,9} = (P_{3,5,7,9} \cap E_prog) \sqcup (P_{3,5,7,9} \setminus E_prog),
    # where E_prog is a finite union of arithmetic progressions mod M_0 of exact Dirichlet density alpha_prog
    # (alpha_prog = 1/8 = 0.125 for d <= 8; alpha_prog = 2/8 = 0.250 for d <= 10!).
    # On E_prog, prime density in every interval is at most alpha_prog * du; on the complement (density 1 - alpha_prog),
    # local density of P_{3,5,7,9} \setminus E_prog is 0 <= w(u) <= (1 - alpha_prog) with int_0^1 w(u) du = underline_delta_rest!
    # Even simpler and completely conservative:
    #   int_0^1 Phi_{th, infty}(u) d mu_P(u) <= alpha_prog * int_0^1 Phi_{th, infty}(u) du + int_0^{delta_joint} Phi_{th, infty}^*(s) ds
    # (In fact, even tighter! Because on E_prog^c the local density of primes not in E_prog is bounded by (1 - alpha_prog) <= 1,
    #  so int_{E_prog^c} Phi d mu <= (1 - alpha_prog) * int_0^{delta_joint / (1 - alpha_prog)} Phi^*(s) ds!!
    #  Wait: let's check both! Since 0 <= d mu_{P \setminus E_prog}(u) <= (1 - alpha_prog) du and total mass is delta_joint,
    #  by Hardy-Littlewood-Polya rearrangement with cap (1 - alpha_prog), the maximum possible integral of Phi against a measure
    #  of mass delta_joint bounded by (1 - alpha_prog)*du is STRICTLY SMALLER than bounded by 1*du:
    #    (1 - alpha_prog) * int_0^{delta_joint / (1 - alpha_prog)} Phi_{th, infty}^*(s) ds >= Surplus(th) - alpha_prog * I_L(th)!!)
    ap_rearrangement_bounds = {}
    for label, alpha_prog in [("d_le_8_AP_1_8", 0.125), ("d_le_10_AP_2_8", 0.250)]:
        best_dj_uncapped = 0.0
        best_dj_capped = 0.0
        for i in range(501):
            th = theta_cross + (2.0 - theta_cross) * i / 500.0
            sp_th = surplus_at_theta(th)
            il_th = int_L_full(th)
            rem_sp = sp_th - alpha_prog * il_th
            if rem_sp <= 0:
                continue
            # Uncapped 0 <= d mu <= du: int_L_prefix(th, dj) >= rem_sp
            lo_d, hi_d = 0.0, 1.0 - alpha_prog
            for _ in range(60):
                md = 0.5 * (lo_d + hi_d)
                if int_L_prefix(th, md) >= rem_sp:
                    hi_d = md
                else:
                    lo_d = md
            if hi_d > best_dj_uncapped:
                best_dj_uncapped = hi_d

            # Tighter AP-complement capped 0 <= d mu <= (1 - alpha_prog) du:
            # (1 - alpha_prog) * int_L_prefix(th, dj / (1 - alpha_prog)) >= rem_sp
            lo_d, hi_d = 0.0, 1.0 - alpha_prog
            for _ in range(60):
                md = 0.5 * (lo_d + hi_d)
                if (1.0 - alpha_prog) * int_L_prefix(th, md / (1.0 - alpha_prog)) >= rem_sp:
                    hi_d = md
                else:
                    lo_d = md
            if hi_d > best_dj_capped:
                best_dj_capped = hi_d
        ap_rearrangement_bounds[label] = {
            "alpha_prog": alpha_prog,
            "nat_lower_uncapped_AP_subtract": round(best_dj_uncapped, 6),
            "nat_lower_tight_AP_complement_cap": round(best_dj_capped, 6),
            "max_c_critical_tight": round(math.sqrt(8.0 * best_dj_capped), 6),
        }

    delta_5_frac = Fraction(810893, 1362012624)
    print("[Part 1] Analytical Three-Zone Density Synthesis Summary:")
    print(f"  -> Vol.16/19 B_{{p-5}} != 0 exact rational lower density: {delta_5_frac} = {float(delta_5_frac):.10f}")
    print(f"  -> Vol.24 eth_p <= 9 (A=22): log_lower = {best_log_exact:.6f}, Vol.24 nat_lower (kappa=30) = 0.196257, "
          f"NEW kappa->infty single-scale exact nat_lower = {best_nat_inf:.6f} (at theta={best_th_inf:.5f})")
    print(f"  -> AP-Uniform-Subtraction Rearrangement bounds for eth_p <= 9 + Zone II:")
    for k_lbl, val in ap_rearrangement_bounds.items():
        print(f"     {k_lbl}: uncapped={val['nat_lower_uncapped_AP_subtract']:.6f}, "
              f"tight_AP_cap={val['nat_lower_tight_AP_complement_cap']:.6f} (allows c < {val['max_c_critical_tight']:.4f}!)")

    return {
        "delta_5_rational": f"{delta_5_frac.numerator}/{delta_5_frac.denominator}",
        "delta_5_float": float(delta_5_frac),
        "eth7_vol24_nat_lower": 0.153132,
        "eth7_vol24_log_lower": 0.298322,
        "eth9_vol24_nat_lower_kappa30": 0.196257,
        "eth9_vol24_log_lower": round(best_log_exact, 6),
        "eth9_new_kappa_inf_single_scale_nat_lower": round(best_nat_inf, 6),
        "eth9_new_kappa_inf_optimal_theta": round(best_th_inf, 6),
        "fmzv11_vol24_nat_lower": 0.46908,
        "fmzv11_vol24_log_lower": 0.73650,
        "ap_rearrangement_bounds_eth9": ap_rearrangement_bounds,
        "d_le_12_pure_bernoulli_honest_gap": {
            "d_le_12_exception_upper_density": 0.375,
            "eth9_log_lower_density": round(best_log_exact, 6),
            "gap_to_positive_density": round(0.375 - best_log_exact, 6),
            "fmzv11_minus_d_le_12_nat_lower": round(0.46908 - 0.375, 5),
            "fmzv11_max_c_critical": round(math.sqrt(8.0 * (0.46908 - 0.375)), 4),
        },
    }


def run_part2_empirical_scan_50000():
    t0 = time.time()
    P_MAX = 50000
    odd_primes = list(sp.primerange(5, P_MAX + 1))
    print(f"\n[Part 2] Scanning ALL {len(odd_primes)} odd primes 5 <= p <= {P_MAX} across Zones I, II, III...")

    # Precompute exact Bernoulli numerators num(B_{2k}) for 1 <= k <= 105 (2k <= 210 covers c <= 2*sqrt(2) at p=50000!)
    K_PRE = 105
    bern_nums = {}
    for k in range(1, K_PRE + 1):
        b2k = sp.bernoulli(2 * k)
        bern_nums[2 * k] = abs(int(b2k.p))

    # Cross-check is_bernoulli_divisible_mod_p against exact bern_nums on primes 13 <= p <= 200!
    check_errs = 0
    for p in sp.primerange(13, 200):
        for two_k in range(2, min(p - 2, 2 * K_PRE + 1), 2):
            v1 = (bern_nums[two_k] % p == 0)
            v2 = is_bernoulli_divisible_mod_p(p, two_k)
            if v1 != v2:
                check_errs += 1
    print(f"  -> Fast modular Voronoi vs exact Bernoulli numerator check (13 <= p < 200): {check_errs} errors.")
    assert check_errs == 0

    # Counters & window buckets
    # Let's track cumulative milestones X in {1000, 5000, 10000, 20000, 50000} AND dyadic intervals!
    milestones = [1000, 5000, 10000, 20000, 50000]
    dyadic_windows = [(500, 1000), (1000, 2000), (2000, 4000), (4000, 8000), (8000, 16000), (16000, 32000), (32000, 50000)]

    # Store per-prime flags
    prime_records = []
    zone1_exceptions_c1 = []
    zone2_exceptions_246 = []
    zone2_exceptions_le12 = []
    zone3_exceptions_eth9 = []

    for idx, p in enumerate(odd_primes):
        m_p = (p - 1) // 2
        log_p = math.log(p)
        sqrt_p_over_log_p = math.sqrt(p / log_p)

        # --- Zone I: Small indices ---
        # (a) Sub-critical eps = 0.1: 2k <= sqrt(p) / (log p)^0.6
        lim_sub = min(p - 3, int(math.sqrt(p) / (log_p ** 0.6)))
        # (b) Critical c = 1.0: 2k <= 1.0 * sqrt(p / log p)
        lim_c1 = min(p - 3, int(1.0 * sqrt_p_over_log_p))
        # (c) Critical c = 2.0: 2k <= 2.0 * sqrt(p / log p)
        lim_c2 = min(p - 3, int(2.0 * sqrt_p_over_log_p))
        assert lim_c2 <= 2 * K_PRE

        z1_sub_ok = True
        z1_c1_ok = True
        z1_c2_ok = True
        for two_k in range(2, lim_c2 + 1, 2):
            if bern_nums[two_k] % p == 0:
                z1_c2_ok = False
                if two_k <= lim_c1:
                    z1_c1_ok = False
                    zone1_exceptions_c1.append((p, two_k))
                if two_k <= lim_sub:
                    z1_sub_ok = False

        # --- Zone II: Interior cyclotomic orders d in {2, 4, 6} and d in {8, 10, 12} ---
        z2_246_ok = True
        z2_le12_ok = True
        for d in (2, 4, 6, 8, 10, 12):
            # Exists odd character of order d iff p == d + 1 (mod 2d)
            if (p - 1) % d == 0 and ((p - 1) // d) % 2 == 1:
                step = (p - 1) // d
                for r_cop in range(1, d, 2):
                    if math.gcd(r_cop, d) == 1:
                        two_k = r_cop * step + 1
                        if 2 <= two_k <= p - 3:
                            if two_k <= 2 * K_PRE:
                                is_irr = (bern_nums[two_k] % p == 0)
                            else:
                                is_irr = is_bernoulli_divisible_mod_p(p, two_k)
                            if is_irr:
                                z2_le12_ok = False
                                zone2_exceptions_le12.append((p, d, two_k))
                                if d in (2, 4, 6):
                                    z2_246_ok = False
                                    zone2_exceptions_246.append((p, d, two_k))

        # --- Zone III: Terminal indices B_{p-3}, B_{p-5}, B_{p-7}, B_{p-9} ---
        # Recall: for p >= 2*r + 1? No, valid index requires 2 <= p - r <= p - 3, i.e., p >= r + 2!
        # Let's check B_{p-r} != 0 mod p using batch modular inverse on 1..m_p!
        bp_nz = {}
        if p <= 2 * K_PRE + 11:
            for r_odd in (3, 5, 7, 9):
                two_k = p - r_odd
                bp_nz[r_odd] = (2 <= two_k <= p - 3) and (bern_nums[two_k] % p != 0)
        else:
            invs = batch_mod_inv(m_p, p)
            inv2 = (invs * invs) % p
            cur_pow = (invs * inv2) % p  # x^{-3} mod p
            for r_odd in (3, 5, 7, 9):
                two_k = p - r_odd
                # Check if 2^{2k} == 1 mod p (i.e. 2^{r_odd - 1} == 1 mod p)
                if pow(2, two_k, p) != 1:
                    s_mod = int(np.sum(cur_pow) % p)
                    bp_nz[r_odd] = (s_mod != 0)
                else:
                    bp_nz[r_odd] = not is_bernoulli_divisible_mod_p(p, two_k)
                if r_odd < 9:
                    cur_pow = (cur_pow * inv2) % p

        eth7_ok = bp_nz[3] or bp_nz[5] or bp_nz[7]
        eth9_ok = eth7_ok or bp_nz[9]
        bp5_ok = bp_nz[5]
        if p >= 11 and not eth9_ok:
            zone3_exceptions_eth9.append(p)

        prime_records.append((
            p,
            z1_sub_ok, z1_c1_ok, z1_c2_ok,
            z2_246_ok, z2_le12_ok,
            bp5_ok, eth7_ok, eth9_ok
        ))

    elapsed = time.time() - t0
    print(f"  -> Full scan of {len(odd_primes)} primes (p <= {P_MAX}) finished in {elapsed:.2f}s!")
    print(f"  -> Total exceptions in 5 <= p <= {P_MAX}:")
    print(f"     * Zone I (c=1.0, 2k <= sqrt(p/log p)): {len(zone1_exceptions_c1)} primes -> {zone1_exceptions_c1[:15]}")
    print(f"     * Zone II (d in {{2,4,6}}):            {len(zone2_exceptions_246)} primes -> {zone2_exceptions_246}")
    print(f"     * Zone II (d <= 12):                   {len(zone2_exceptions_le12)} primes -> {zone2_exceptions_le12}")
    print(f"     * Zone III (eth_p > 9, p >= 11):       {len(zone3_exceptions_eth9)} primes -> {zone3_exceptions_eth9}")

    def summarize_slice(recs, label):
        n_tot = len(recs)
        c_z1_sub = sum(1 for r in recs if r[1])
        c_z1_c1 = sum(1 for r in recs if r[2])
        c_z2_246 = sum(1 for r in recs if r[4])
        c_z2_12 = sum(1 for r in recs if r[5])
        c_bp5 = sum(1 for r in recs if r[6])
        c_eth7 = sum(1 for r in recs if r[7])
        c_eth9 = sum(1 for r in recs if r[8])

        # Theorem 29.3A joint: z1_sub & z2_246 & eth9 (and variants eth7, bp5)
        c_29_3A_eth9 = sum(1 for r in recs if r[1] and r[4] and r[8])
        c_29_3A_eth7 = sum(1 for r in recs if r[1] and r[4] and r[7])
        c_29_3A_bp5 = sum(1 for r in recs if r[1] and r[4] and r[6])

        # Theorem 29.3B joint: z1_c1 & z2_le12 & eth9 (and z1_c2 & z2_le12 & eth9)
        c_29_3B_c1 = sum(1 for r in recs if r[2] and r[5] and r[8])
        c_29_3B_c2 = sum(1 for r in recs if r[3] and r[5] and r[8])

        return {
            "range": label,
            "odd_primes_count": n_tot,
            "zone1_sub_ratio": round(c_z1_sub / n_tot, 6),
            "zone1_c1_ratio": round(c_z1_c1 / n_tot, 6),
            "zone2_d246_ratio": round(c_z2_246 / n_tot, 6),
            "zone2_d_le_12_ratio": round(c_z2_12 / n_tot, 6),
            "zone3_bp5_ratio": round(c_bp5 / n_tot, 6),
            "zone3_eth7_ratio": round(c_eth7 / n_tot, 6),
            "zone3_eth9_ratio": round(c_eth9 / n_tot, 6),
            "joint_29_3A_eth9_count": c_29_3A_eth9,
            "joint_29_3A_eth9_ratio": round(c_29_3A_eth9 / n_tot, 6),
            "joint_29_3A_eth7_ratio": round(c_29_3A_eth7 / n_tot, 6),
            "joint_29_3A_bp5_ratio": round(c_29_3A_bp5 / n_tot, 6),
            "joint_29_3B_c1_d12_eth9_count": c_29_3B_c1,
            "joint_29_3B_c1_d12_eth9_ratio": round(c_29_3B_c1 / n_tot, 6),
            "joint_29_3B_c2_d12_eth9_ratio": round(c_29_3B_c2 / n_tot, 6),
        }

    cumulative_summary = []
    for X_m in milestones:
        sub = [r for r in prime_records if r[0] <= X_m]
        s_dict = summarize_slice(sub, f"5 <= p <= {X_m}")
        cumulative_summary.append(s_dict)
        print(f"     [Cumulative {s_dict['range']:15s}, #p={s_dict['odd_primes_count']:4d}] "
              f"29.3A(eth<=9)={s_dict['joint_29_3A_eth9_ratio']*100:6.2f}%, "
              f"29.3A(Bp-5)={s_dict['joint_29_3A_bp5_ratio']*100:6.2f}%, "
              f"29.3B(c=1,d<=12,eth<=9)={s_dict['joint_29_3B_c1_d12_eth9_ratio']*100:6.2f}%")

    dyadic_summary = []
    for lo_w, hi_w in dyadic_windows:
        sub = [r for r in prime_records if lo_w < r[0] <= hi_w]
        s_dict = summarize_slice(sub, f"({lo_w}, {hi_w}]")
        dyadic_summary.append(s_dict)

    return {
        "p_max": P_MAX,
        "total_odd_primes": len(odd_primes),
        "voronoi_crosscheck_errors": check_errs,
        "zone1_c1_exceptions": [{"p": p, "2k": tk} for p, tk in zone1_exceptions_c1],
        "zone2_d246_exceptions": [{"p": p, "d": d, "2k": tk} for p, d, tk in zone2_exceptions_246],
        "zone2_d_le_12_exceptions": [{"p": p, "d": d, "2k": tk} for p, d, tk in zone2_exceptions_le12],
        "zone3_eth9_exceptions_p_ge_11": zone3_exceptions_eth9,
        "cumulative_summary": cumulative_summary,
        "dyadic_summary": dyadic_summary,
    }


def main():
    part1 = compute_exact_analytical_densities()
    part2 = run_part2_empirical_scan_50000()
    out_data = {
        "task_29_2_part1_analytical_synthesis": part1,
        "task_29_2_part2_empirical_50000": part2,
    }
    out_path = os.path.join(os.path.dirname(__file__), "out_29_B_multizone_regularity_50k.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2, ensure_ascii=False)
    print(f"\n[Saved] {out_path}")


if __name__ == "__main__":
    main()
