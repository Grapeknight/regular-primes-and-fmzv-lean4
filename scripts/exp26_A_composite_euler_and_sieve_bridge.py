#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
Experiment 26-A: Universal Euler Product Congruence for Coprime Sub-Interval Odd Power Sums
Modulo Arbitrary Odd Squarefree Composites m = p_1 ... p_r, Pole Evaluation at (p-1) | 2k,
Two-Prime CRT Exponential Sum Bridge, and Selberg Sieve Broadening Audit.

Strict verification for Task 26.1:
1. For any odd squarefree m = p_1 ... p_r (p_i >= 3), any p | m, any denominator D >= 2 with gcd(m, D) = 1,
   and ALL integers k >= 1 (including 2k > p - 3 and pole indices (p - 1) | 2k):
     \Sigma_m^{(D)}(k) \equiv \prod_{q | m, q != p} (1 - q^{2k - 1}) * \Sigma_p^{(D)}(k)  (mod p),
   where for D = 2, \Sigma_m^{(2)}(k) := S_m^{(2)}(k) = \sum_{1 <= a <= (m-1)/2, gcd(a,m)=1} a^{2k-1},
   and for D >= 3, \Sigma_m^{(D)}(k) := \sum_{r in R_D} \sum_{1 <= a <= floor(rm/D), gcd(a,m)=1} a^{2k-1}.
2. Exact pole values at k = t * m_p (i.e. (p - 1) | 2k) modulo p:
     S_p^{(2)}(t m_p)        \equiv H_{m_p} \equiv -2 q_p(2)                       (mod p),
     \Sigma_p^{(4)}(t m_p)   \equiv -3 q_p(2)                                      (mod p),
     \Sigma_p^{(\ell)}(t m_p)   \equiv -(\ell / 2) q_p(\ell)                       (mod p)  (for odd prime \ell, gcd(p,\ell)=1),
     \Sigma_p^{(\ell^2)}(t m_p) \equiv -(\ell (2\ell - 1) / 2) q_p(\ell)           (mod p)  (for odd prime \ell, gcd(p,\ell)=1).
3. Two-prime CRT bridge M = p_1 p_2 exponential sum identity and Selberg sieve weight broadening audit.
"""

import json
import math
import time
import numpy as np
import sympy as sp


def get_R_reps(D: int):
    if D == 2:
        return [1]
    return [r for r in range(1, (D + 1) // 2) if math.gcd(r, D) == 1]


def coprime_subinterval_power_sum_mod(m: int, D: int, k: int, mod_p: int) -> int:
    r"""
    Compute \Sigma_m^{(D)}(k) mod mod_p directly from the integer definition:
      For D == 2: sum_{1 <= a <= (m-1)//2, gcd(a, m) == 1} a^{2k-1} mod mod_p.
      For D >= 3: sum_{r in R_D} sum_{1 <= a <= (r*m)//D, gcd(a, m) == 1} a^{2k-1} mod mod_p.
    Uses prefix sums of coprime powers up to m // 2 for exact O(m) evaluation.
    """
    exp = 2 * k - 1
    if D == 2:
        bounds = [(m - 1) // 2]
    else:
        R_D = get_R_reps(D)
        bounds = [(r * m) // D for r in R_D]
    max_b = max(bounds) if bounds else 0
    if max_b <= 0:
        return 0

    pref = [0] * (max_b + 1)
    acc = 0
    for a in range(1, max_b + 1):
        if math.gcd(a, m) == 1:
            acc = (acc + pow(a, exp, mod_p)) % mod_p
        pref[a] = acc

    total = 0
    for b in bounds:
        total = (total + pref[b]) % mod_p
    return total


def coprime_half_array_full_mod_m(m: int, max_k: int) -> np.ndarray:
    """
    Directly compute S_m^{(2)}(k) mod m for 1 <= k <= max_k.
    """
    half_m = (m - 1) // 2
    coprimes = np.array([a for a in range(1, half_m + 1) if math.gcd(a, m) == 1], dtype=np.int64)
    a2 = (coprimes * coprimes) % m
    cur = coprimes.copy()
    out = np.zeros(max_k + 1, dtype=np.int64)
    for k in range(1, max_k + 1):
        out[k] = int(np.sum(cur) % m)
        cur = (cur * a2) % m
    return out


def fermat_quotient_mod_p(base: int, p: int) -> int:
    return ((pow(base, p - 1, p * p) - 1) // p) % p


def run_part1_euler_congruence_audit():
    print("[Part 1] Verifying Universal Composite Euler Product Congruence & Pole Identities...")
    # Build rich set of odd squarefree composite moduli: 2-prime, 3-prime, and 4-prime products
    two_primes = [
        3 * 5, 3 * 7, 3 * 11, 3 * 13, 5 * 7, 5 * 11, 5 * 13, 5 * 17,
        7 * 11, 7 * 13, 7 * 19, 11 * 13, 11 * 17, 13 * 17, 17 * 19,
        19 * 23, 23 * 29, 29 * 31, 31 * 37, 37 * 41, 41 * 43
    ]
    three_primes = [
        3 * 5 * 7, 3 * 5 * 11, 3 * 5 * 13, 3 * 7 * 11, 3 * 7 * 13,
        5 * 7 * 11, 5 * 7 * 13, 5 * 11 * 13, 7 * 11 * 13, 7 * 11 * 17,
        11 * 13 * 17, 3 * 17 * 29, 5 * 19 * 23
    ]
    four_primes = [
        3 * 5 * 7 * 11,   # 1155
        3 * 5 * 7 * 13,   # 1365
        3 * 5 * 11 * 13,  # 2145
    ]
    all_moduli = two_primes + three_primes + four_primes

    # Candidate denominators D to test whenever gcd(m, D) == 1:
    # D=2 (half-interval), D=4 (quarter), D in {3,9,5,25,7,49} (odd double-layer), D in {6,8,10,12} (general composites)
    candidate_Ds = [2, 4, 3, 9, 5, 25, 7, 49, 6, 8, 10, 12]

    mk_pairs_tested = 0
    total_congruence_checks = 0
    euler_errors = 0
    pole_checks = 0
    pole_errors = 0

    by_D_checks = {D: 0 for D in candidate_Ds}
    by_D_errors = {D: 0 for D in candidate_Ds}
    by_omega_checks = {2: 0, 3: 0, 4: 0}

    sample_records = []

    for m in all_moduli:
        p_factors = sorted(list(sp.factorint(m).keys()))
        omega_m = len(p_factors)

        # Construct test k list covering:
        # (a) small 1..12, (b) around and above p-3, (c) exact pole multiples t * m_p for every p | m (t = 1, 2, 3)
        k_set = set(range(1, 16))
        for p in p_factors:
            mp = (p - 1) // 2
            for t in (1, 2, 3):
                if t * mp >= 1:
                    k_set.add(t * mp)
                k_set.add(t * mp + 1)
                if t * mp - 1 >= 1:
                    k_set.add(t * mp - 1)
        k_list = sorted(k_set)

        active_Ds = [D for D in candidate_Ds if math.gcd(m, D) == 1]

        for k in k_list:
            mk_pairs_tested += 1
            exp = 2 * k - 1
            for D in active_Ds:
                for p in p_factors:
                    lhs = coprime_subinterval_power_sum_mod(m, D, k, p)
                    sp_val = coprime_subinterval_power_sum_mod(p, D, k, p)
                    euler_prod = 1
                    for q in p_factors:
                        if q != p:
                            euler_prod = (euler_prod * (1 - pow(q, exp, p))) % p
                    rhs = (euler_prod * sp_val) % p

                    total_congruence_checks += 1
                    by_D_checks[D] += 1
                    by_omega_checks[omega_m] += 1
                    if lhs != rhs:
                        euler_errors += 1
                        by_D_errors[D] += 1

                    # Check exact closed-form Fermat quotient formula at pole indices (p - 1) | 2k (i.e. mp | k)
                    mp = (p - 1) // 2
                    if k % mp == 0:
                        inv2 = (p + 1) // 2
                        if D == 2:
                            # Also check H_{m_p} mod p
                            h_mp = sum(pow(a, p - 2, p) for a in range(1, mp + 1)) % p
                            qp2 = fermat_quotient_mod_p(2, p)
                            exp_pole = (-2 * qp2) % p
                            pole_checks += 1
                            if not (sp_val == h_mp == exp_pole):
                                pole_errors += 1
                        elif D == 4:
                            qp2 = fermat_quotient_mod_p(2, p)
                            exp_pole = (-3 * qp2) % p
                            pole_checks += 1
                            if sp_val != exp_pole:
                                pole_errors += 1
                        elif D in (3, 5, 7):
                            qp_ell = fermat_quotient_mod_p(D, p)
                            exp_pole = (-D * inv2 * qp_ell) % p
                            pole_checks += 1
                            if sp_val != exp_pole:
                                pole_errors += 1
                        elif D in (9, 25, 49):
                            ell = int(math.isqrt(D))
                            qp_ell = fermat_quotient_mod_p(ell, p)
                            exp_pole = (-ell * (2 * ell - 1) * inv2 * qp_ell) % p
                            pole_checks += 1
                            if sp_val != exp_pole:
                                pole_errors += 1

                    if len(sample_records) < 12 and (k % mp == 0) and omega_m >= 3 and D in (2, 4, 3, 9):
                        sample_records.append({
                            "m": m,
                            "factors": p_factors,
                            "D": D,
                            "p": p,
                            "k_pole": k,
                            "lhs_mod_p": lhs,
                            "sp_pole_mod_p": sp_val,
                            "euler_factor_mod_p": euler_prod,
                            "rhs_mod_p": rhs,
                        })

    print(f"  -> Tested {mk_pairs_tested} (m, k) pairs across {len(all_moduli)} squarefree composites (2, 3, 4 primes).")
    print(f"  -> Total modular Euler congruence checks: {total_congruence_checks}, ERRORS = {euler_errors}!")
    print(f"  -> Total pole (p-1)|2k Fermat-quotient closed-form checks: {pole_checks}, ERRORS = {pole_errors}!")

    return {
        "moduli_count": len(all_moduli),
        "mk_pairs_tested": mk_pairs_tested,
        "total_congruence_checks": total_congruence_checks,
        "euler_congruence_errors": euler_errors,
        "pole_closed_form_checks": pole_checks,
        "pole_closed_form_errors": pole_errors,
        "checks_by_denominator_D": {str(k): v for k, v in by_D_checks.items()},
        "errors_by_denominator_D": {str(k): v for k, v in by_D_errors.items()},
        "checks_by_omega": {str(k): v for k, v in by_omega_checks.items()},
        "pole_3prime_samples": sample_records,
    }


def run_part2_crt_bridge_and_selberg_sieve():
    print("[Part 2] Two-Prime CRT Exponential Sum Bridge & Selberg Sieve Broadening Audit...")
    # 2A. Exact CRT Exponential Sum Identity verification & Rayleigh distribution comparison
    test_prime_pairs = [
        (101, 103), (107, 109), (127, 131), (149, 151), (191, 193), (211, 223),
        (29, 59),   # Note: 59 = 2*29 + 1 -> p2 ≡ 1 (mod p1), special cross-Euler annihilation!
        (31, 67),
    ]
    bridge_max_err = 0.0
    bridge_checks = 0
    generic_C_ratios = []
    generic_K_ratios = []
    degenerate_pair_report = None

    rng = np.random.default_rng(20261229)

    for (p1, p2) in test_prime_pairs:
        M = p1 * p2
        L = min((p1 - 1) // 2, (p2 - 1) // 2) + 25  # Includes pole and beyond!
        S_M = coprime_half_array_full_mod_m(M, L)
        S_p1 = coprime_half_array_full_mod_m(p1, L)
        S_p2 = coprime_half_array_full_mod_m(p2, L)

        inv_p2_mod_p1 = pow(p2, p1 - 2, p1)
        inv_p1_mod_p2 = pow(p1, p2 - 2, p2)

        ks = np.arange(1, L + 1, dtype=np.int64)
        eul_1 = np.array([(1 - pow(p2, int(2 * k - 1), p1)) % p1 for k in ks], dtype=np.int64)
        eul_2 = np.array([(1 - pow(p1, int(2 * k - 1), p2)) % p2 for k in ks], dtype=np.int64)

        # Sample 40 coprime frequencies T in (Z/MZ)^x
        T_samples = []
        while len(T_samples) < 40:
            T_cand = int(rng.integers(1, M))
            if math.gcd(T_cand, M) == 1:
                T_samples.append(T_cand)

        pair_C_ratios = []
        pair_K_ratios = []
        for T in T_samples:
            tau1 = (T * inv_p2_mod_p1) % p1
            tau2 = (-T * inv_p1_mod_p2) % p2  # so T/(p1 p2) ≡ tau1/p1 - tau2/p2 (mod 1)

            phase_M = 2.0 * np.pi * ((T * S_M[1:]) % M) / M
            C_val = np.sum(np.exp(1j * phase_M))

            mod1 = (tau1 * eul_1 * S_p1[1:]) % p1
            mod2 = (tau2 * eul_2 * S_p2[1:]) % p2
            phase_bridge = 2.0 * np.pi * (mod1 / p1 - mod2 / p2)
            C_bridge = np.sum(np.exp(1j * phase_bridge))

            err = float(abs(C_val - C_bridge))
            if err > bridge_max_err:
                bridge_max_err = err
            bridge_checks += 1

            # Compare with unmodulated two-prime kernel K(p1, tau1; p2, tau2; L)
            phase_K = 2.0 * np.pi * (((tau1 * S_p1[1:]) % p1) / p1 - ((tau2 * S_p2[1:]) % p2) / p2)
            K_val = np.sum(np.exp(1j * phase_K))

            pair_C_ratios.append(float(abs(C_val) / math.sqrt(L)))
            pair_K_ratios.append(float(abs(K_val) / math.sqrt(L)))

        if p2 % p1 == 1:
            # p2 ≡ 1 (mod p1) => 1 - p2^{2k-1} ≡ 0 (mod p1) identically! Mod-p1 phase collapses!
            degenerate_pair_report = {
                "pair": [p1, p2],
                "L": L,
                "note": "p2 ≡ 1 (mod p1) annihilates (1 - p2^{2k-1}) mod p1 for all k, collapsing C_{p1 p2} to pure mod-p2 single-prime periodic sum",
                "mean_C_over_sqrtL": round(float(np.mean(pair_C_ratios)), 5),
                "rms_C_over_sqrtL": round(float(np.sqrt(np.mean(np.square(pair_C_ratios)))), 5),
                "mean_K_over_sqrtL": round(float(np.mean(pair_K_ratios)), 5),
                "rms_K_over_sqrtL": round(float(np.sqrt(np.mean(np.square(pair_K_ratios)))), 5),
            }
        else:
            generic_C_ratios.extend(pair_C_ratios)
            generic_K_ratios.extend(pair_K_ratios)

    print(f"  -> CRT Exponential Sum Bridge checks: {bridge_checks}, max numerical error = {bridge_max_err:.3e}")
    print(f"  -> Generic |C_{{p1 p2}}|/sqrt(L) mean/RMS = {np.mean(generic_C_ratios):.4f} / {np.sqrt(np.mean(np.square(generic_C_ratios))):.4f} "
          f"(vs unmodulated |K|/sqrt(L) = {np.mean(generic_K_ratios):.4f} / {np.sqrt(np.mean(np.square(generic_K_ratios))):.4f}; Rayleigh = 0.8862 / 1.0000)")

    # 2B. Selberg Sieve Broadening Audit on Dyadic Window (X, 2X] = (500, 1000]
    # Compute exact optimal Selberg upper-bound sieve weights w_m = (sum_{d | m, d <= z} lambda_d)^2 for odd m in (X, 2X]
    X = 500
    H = int(math.ceil(0.51 * X))
    odd_ms = [m for m in range(X + 1, 2 * X + 1) if m % 2 == 1]
    primes_window = [m for m in odd_ms if sp.isprime(m)]
    pi2_X = len(primes_window)

    # Compute exact composite zero counts I_comp^{(2)}(m) = #{1 <= k <= (m-3)//2 : S_m^{(2)}(k) == 0 mod m}
    # and double-layer I_comp^{(2,4)}(m) = #{1 <= k <= (m-3)//2 : S_m^{(2)}(k) == 0 and S_m^{(4)}(k) == 0 mod m}
    # on squarefree odd m in (500, 1000] using our exact CRT theorem!
    # Wait: let's compute I_comp^{(2)}(m) for ALL squarefree odd m in (500, 1000] directly via CRT mod each prime factor p | m!
    # And cross-check on 30 composites with direct O(m^2) calculation!
    sqfree_odd_ms = [m for m in odd_ms if sp.mobius(m) != 0]

    # Precompute S_p^{(2)}(k) mod p for all odd primes p <= 1000 for 1 <= k <= mp
    all_ps = list(sp.primerange(3, 2 * X + 1))
    Sp2_period = {}
    for p in all_ps:
        mp = (p - 1) // 2
        Sp2_period[p] = coprime_half_array_full_mod_m(p, mp)[1:]  # length mp, index 0 corresponds to k=1, index mp-1 to k=mp

    I_comp_map = {}
    direct_crosscheck_err = 0
    for idx_m, m in enumerate(sqfree_odd_ms):
        pfacs = sorted(list(sp.factorint(m).keys()))
        max_k = (m - 3) // 2
        ks = np.arange(1, max_k + 1, dtype=np.int64)
        zero_mask = np.ones(max_k, dtype=bool)
        for p in pfacs:
            mp = (p - 1) // 2
            sp_vals = Sp2_period[p][(ks - 1) % mp]
            # Euler factor mod p
            eul = np.ones(max_k, dtype=np.int64)
            for q in pfacs:
                if q != p:
                    # q^{2k-1} mod p has period p-1 in 2k-1, i.e. mp in k
                    q_pows = np.array([pow(q, int(2 * r + 1), p) for r in range(mp)], dtype=np.int64)
                    eul = (eul * ((1 - q_pows[(ks - 1) % mp]) % p)) % p
            zero_mask &= (((sp_vals * eul) % p) == 0)
        cnt = int(np.count_nonzero(zero_mask))
        I_comp_map[m] = cnt

        if idx_m < 25 and not sp.isprime(m):
            # Direct brute-force cross-check
            S_direct = coprime_half_array_full_mod_m(m, max_k)[1:]
            cnt_direct = int(np.count_nonzero(S_direct == 0))
            if cnt != cnt_direct:
                direct_crosscheck_err += 1

    # Compare 4 weight schemes w_m supported on squarefree odd m in (500, 1000] with w_p = 1 on primes:
    # Scheme 0: Exact primes indicator w_m = 1_{m prime}
    # Scheme 1: Selberg sieve z = 15 (odd squarefree d <= z)
    # Scheme 2: Selberg sieve z = 7
    # Scheme 3: All odd squarefree m (w_m = 1)
    sieve_schemes = []

    def build_selberg_weights(z_cut: int):
        # Selberg optimal lambda_d for odd d <= z_cut, mu(d) != 0:
        # g(d) = prod_{p|d} 1/(p-1) = 1/phi(d) for sifting odd integers by odd primes p <= z_cut
        ds = [d for d in range(1, z_cut + 1, 2) if sp.mobius(d) != 0]
        # Note: to ensure w_p == 1 for all primes p in (500, 1000], we require z_cut < 500 (satisfied!).
        J_z = sum(1.0 / float(sp.totient(d)) for d in ds)
        lam = {}
        for d in ds:
            mu_d = int(sp.mobius(d))
            # Standard Selberg formula: lambda_d = (mu(d) * d / phi(d) / J_z) * sum_{r <= z/d, (r, 2d)=1, mu^2(r)=1} 1/phi(r)
            s_inner = 0.0
            for r in range(1, z_cut // d + 1, 2):
                if math.gcd(r, d) == 1 and sp.mobius(r) != 0:
                    s_inner += 1.0 / float(sp.totient(r))
            lam[d] = mu_d * (float(d) / float(sp.totient(d))) * s_inner / J_z
        # Verify lambda_1 == 1.0
        assert abs(lam[1] - 1.0) < 1e-12
        w_dict = {}
        for m in sqfree_odd_ms:
            s_val = sum(lam[d] for d in ds if m % d == 0)
            w_dict[m] = s_val * s_val
        return w_dict

    scheme_defs = [
        ("Exact Primes (w_p=1, w_comp=0)", {m: (1.0 if sp.isprime(m) else 0.0) for m in sqfree_odd_ms}),
        ("Selberg Sieve (z = 21)", build_selberg_weights(21)),
        ("Selberg Sieve (z = 9)", build_selberg_weights(9)),
        ("All Squarefree Odd (w_m = 1)", {m: 1.0 for m in sqfree_odd_ms}),
    ]

    for name, w_dict in scheme_defs:
        sum_w = sum(w_dict.values())
        sum_w2 = sum(v * v for v in w_dict.values())
        inflation = sum_w / pi2_X
        # Normalized diagonal ratio R_diag(w)^{1/2} = sqrt( (2/3) * X^2 * sum_w2 / (H * sum_w^2) )
        norm_diag = math.sqrt((2.0 / 3.0) * (X * X) * sum_w2 / (H * sum_w * sum_w))
        # Unnormalized prime-average diagonal bound = inflation * norm_diag = sqrt(2/3) * X * sqrt(sum_w2) / (pi2_X * sqrt(H))
        prime_avg_diag = inflation * norm_diag
        weighted_zero_upper = sum(w_dict[m] * I_comp_map[m] for m in sqfree_odd_ms) / pi2_X
        fejer_zero_freq_main = (X / H) * inflation  # or using (m-3)/(2H) ~ X/(2H) * inflation -> let's record exact sum w_m ((m-3)/(2H)) / pi2_X
        exact_fejer_main = sum(w_dict[m] * ((m - 3) / (2.0 * math.ceil(0.51 * m))) for m in sqfree_odd_ms) / pi2_X

        sieve_schemes.append({
            "scheme": name,
            "sum_w": round(sum_w, 4),
            "sum_w2": round(sum_w2, 4),
            "sieve_inflation_factor_sum_w_over_pi2": round(inflation, 5),
            "normalized_CS_diag_sqrt": round(norm_diag, 5),
            "prime_bound_CS_diag_sqrt": round(prime_avg_diag, 5),
            "fejer_051m_main_term_for_primes": round(exact_fejer_main, 5),
            "weighted_S2_zero_count_over_pi2": round(weighted_zero_upper, 5),
        })

    print(f"  -> Composite zero-count CRT cross-check errors = {direct_crosscheck_err}")
    for sc in sieve_schemes:
        print(f"     [{sc['scheme']}] inflation={sc['sieve_inflation_factor_sum_w_over_pi2']:.3f}, "
              f"norm_diag={sc['normalized_CS_diag_sqrt']:.3f}, prime_CS_diag={sc['prime_bound_CS_diag_sqrt']:.3f} (>= prime minimum!), "
              f"Fejer_main={sc['fejer_051m_main_term_for_primes']:.3f}")

    return {
        "crt_exp_bridge_checks": bridge_checks,
        "crt_exp_bridge_max_error": bridge_max_err,
        "generic_modulated_C_mean_over_sqrtL": round(float(np.mean(generic_C_ratios)), 5),
        "generic_modulated_C_rms_over_sqrtL": round(float(np.sqrt(np.mean(np.square(generic_C_ratios)))), 5),
        "generic_unmodulated_K_mean_over_sqrtL": round(float(np.mean(generic_K_ratios)), 5),
        "generic_unmodulated_K_rms_over_sqrtL": round(float(np.sqrt(np.mean(np.square(generic_K_ratios)))), 5),
        "rayleigh_theoretical_mean_rms": [0.88623, 1.00000],
        "degenerate_p2_equiv_1_mod_p1_case": degenerate_pair_report,
        "selberg_sieve_window": [X, 2 * X],
        "pi2_X": pi2_X,
        "composite_zero_crt_crosscheck_errors": direct_crosscheck_err,
        "selberg_sieve_audit_table": sieve_schemes,
    }


def main():
    t0 = time.time()
    part1 = run_part1_euler_congruence_audit()
    part2 = run_part2_crt_bridge_and_selberg_sieve()

    out_data = {
        "experiment": "exp26_A_composite_euler_and_sieve_bridge",
        "elapsed_seconds": round(time.time() - t0, 3),
        "part1_universal_euler_congruence": part1,
        "part2_crt_bridge_and_selberg_sieve": part2,
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_26_A_composite_euler_sieve.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2, ensure_ascii=False)
    print(f"[Done] Saved exact results to {out_path} in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
