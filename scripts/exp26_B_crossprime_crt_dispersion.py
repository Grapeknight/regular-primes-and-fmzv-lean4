#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
Experiment 26-B: Cross-Prime Fejer Correlation Kernel \mathcal{K}(p_1, t_1; p_2, t_2) Dispersion Audit:
1. Full-Period CRT Fiber Factorization Theorem & Exact RMS Identity on Large-Common-Divisor Families S_D(X) = {p in (X, 2X] : 2D | (p-1)},
   plus Exact Verification of the Signed Fejer Fiber Reconstruction & Global Period Variance Tautology.
2. Safe-Prime Coprime Pairs (gcd(m_1, m_2) = 1) vs Large-GCD Pairs Short-Interval Truncated Kernel & GCD Tail Decay.
3. van der Corput / Weyl Shift Difference Support-Rank Invariance (weight = m_p - gcd(h, m_p)) & Higher Holder Moments (2s = 2, 4, 6) Gaussian Pairing Diagonal Barrier.
"""

import json
import math
import time
import numpy as np
import sympy as sp


def exact_mod_p_bernoulli_bluestein(p: int) -> np.ndarray:
    """Zero-error b_p(k) = (B_{2k}/(2k)) mod p for 1 <= k <= m_p - 1, and b_out[0] = 1 (pole sentinel)."""
    mp = (p - 1) // 2
    if p <= 31:
        b_out = np.zeros(mp, dtype=np.int64)
        b_out[0] = 1
        for k in range(1, mp):
            bk = sp.bernoulli(2 * k)
            num = int(bk.p) % p
            den = (int(bk.q) * (2 * k)) % p
            b_out[k] = (num * pow(den, p - 2, p)) % p
        return b_out
    g = int(sp.primitive_root(p))
    p2 = p * p

    a_arr = np.empty(mp, dtype=np.int64)
    cur = 1
    for r in range(mp):
        a_arr[r] = cur
        cur = (cur * g) % p

    inv_a = np.empty(p, dtype=np.int64)
    inv_a[1] = 1
    for x in range(2, p):
        inv_a[x] = p - (p // x) * inv_a[p % x] % p

    qp = np.empty(p, dtype=np.int64)
    for x in range(1, mp + 1):
        qp[x] = (pow(int(x), p - 1, p2) - 1) // p
        qp[p - x] = (qp[x] + inv_a[x]) % p

    inv2 = (p + 1) // 2
    val = (qp[a_arr] + inv2 * inv_a[a_arr]) % p
    F = (-2 * val) % p

    h = (g * g) % p
    inv_h = int(inv_a[h])
    max_idx = 2 * mp
    h_tri = np.empty(max_idx, dtype=np.int64)
    invh_tri = np.empty(max_idx, dtype=np.int64)
    cur_h = 1
    cur_invh = 1
    step_h = 1
    step_invh = 1
    for n in range(max_idx):
        h_tri[n] = cur_h
        invh_tri[n] = cur_invh
        if n > 0:
            step_h = (step_h * h) % p
            step_invh = (step_invh * inv_h) % p
        cur_h = (cur_h * step_h) % p
        cur_invh = (cur_invh * step_invh) % p

    A_seq = (F * invh_tri[:mp]) % p
    A_rev = A_seq[::-1]
    H_seq = h_tri[:2 * mp - 1]

    L_fft = 1 << (3 * mp - 2).bit_length()
    MASK = 511
    A0 = (A_rev & MASK).astype(np.float64)
    A1 = (A_rev >> 9).astype(np.float64)
    H0 = (H_seq & MASK).astype(np.float64)
    H1 = (H_seq >> 9).astype(np.float64)

    fA0 = np.fft.rfft(A0, L_fft)
    fA1 = np.fft.rfft(A1, L_fft)
    fH0 = np.fft.rfft(H0, L_fft)
    fH1 = np.fft.rfft(H1, L_fft)

    c00 = np.rint(np.fft.irfft(fA0 * fH0, L_fft)[:3 * mp - 2]).astype(np.int64) % p
    c01 = np.rint(np.fft.irfft(fA0 * fH1 + fA1 * fH0, L_fft)[:3 * mp - 2]).astype(np.int64) % p
    c11 = np.rint(np.fft.irfft(fA1 * fH1, L_fft)[:3 * mp - 2]).astype(np.int64) % p

    conv_mod = (c00 + (c01 << 9) + (c11 << 18)) % p
    b_out = np.zeros(mp, dtype=np.int64)
    b_out[0] = 1  # Sentinel at k ≡ 0 (mod mp) so pole adds 0 extra zeros
    b_out[1:] = (invh_tri[1:mp] * conv_mod[mp:2 * mp - 1]) % p
    return b_out


def build_Sp2_from_bp(p: int, bp_vec: np.ndarray) -> np.ndarray:
    """
    Build periodic S_p^{(2)}(k) mod p for k mod m_p in 0..m_p-1:
      for 1 <= k <= m_p-1: 2*(4^{-k} - 1)*b_p(k) mod p;
      for k == 0 (i.e. k = m_p): -2*q_p(2) mod p.
    """
    mp = (p - 1) // 2
    out = np.empty(mp, dtype=np.int64)
    qp2 = ((pow(2, p - 1, p * p) - 1) // p) % p
    out[0] = (-2 * qp2) % p
    inv4 = pow(4, p - 2, p)
    u = inv4
    for k in range(1, mp):
        out[k] = (2 * (u - 1) * int(bp_vec[k])) % p
        u = (u * inv4) % p
    return out


def run_part1_SD_crt_factorization_and_tautology(bp_cache: dict):
    print("[Part 1] Auditing S_D(X) = {p in (X, 2X] : 2D | (p-1)} Full-Period CRT Factorization, Exact RMS & Variance Tautology...")
    # Test families (X, 2D)
    family_configs = [
        (500, 30),     # D = 15
        (1000, 60),    # D = 30
        (1500, 120),   # D = 60
        (2500, 180),   # D = 90
        (2500, 210),   # D = 105
        (2500, 420),   # D = 210
    ]
    family_summaries = []
    crt_factor_checks = 0
    crt_factor_max_err = 0.0
    rms_identity_checks = 0
    rms_identity_max_rel_err = 0.0
    rms_normalized_list = []
    fejer_recon_max_err = 0.0
    tautology_checks = 0
    tautology_max_err = 0.0

    rng = np.random.default_rng(202601)

    for (X, twoD) in family_configs:
        D = twoD // 2
        S_D = [p for p in bp_cache.keys() if (X < p <= 2 * X) and ((p - 1) % twoD == 0)]
        N_D = len(S_D)
        i_vals = [int(np.count_nonzero(bp_cache[p][1:] == 0)) for p in S_D]
        mean_i = float(np.mean(i_vals)) if N_D > 0 else 0.0
        reg_ratio = float(sum(1 for v in i_vals if v == 0) / N_D) if N_D > 0 else 0.0

        # Pick pairs (p1, p2) in S_D with p1 < p2 and reasonable L_lcm <= 250,000 for brute-force full-period verification
        pairs_tested_here = 0
        local_rms_ratios = []
        for idx1 in range(len(S_D)):
            for idx2 in range(idx1 + 1, len(S_D)):
                p1, p2 = S_D[idx1], S_D[idx2]
                m1, m2 = (p1 - 1) // 2, (p2 - 1) // 2
                d_gcd = math.gcd(m1, m2)
                L_lcm = (m1 * m2) // d_gcd
                if L_lcm > 200000 or pairs_tested_here >= 6:
                    continue
                pairs_tested_here += 1

                b1 = bp_cache[p1]
                b2 = bp_cache[p2]
                ks = np.arange(1, L_lcm + 1, dtype=np.int64)
                seq1 = b1[ks % m1]
                seq2 = b2[ks % m2]

                # 1A. Verify exact CRT fiber factorization (26.CRT) on 15 random (t1, t2)
                for _ in range(15):
                    t1 = int(rng.integers(1, p1))
                    t2 = int(rng.integers(1, p2))
                    K_direct = np.sum(np.exp(2j * np.pi * (((t1 * seq1) % p1) / p1 - ((t2 * seq2) % p2) / p2)))

                    # Fiber sums W_{p_i, d}(t_i; r) for r = 1..d_gcd
                    K_fiber = 0.0 + 0.0j
                    for r in range(1, d_gcd + 1):
                        idx_f1 = np.arange(r, m1 + 1, d_gcd, dtype=np.int64) % m1
                        idx_f2 = np.arange(r, m2 + 1, d_gcd, dtype=np.int64) % m2
                        W1 = np.sum(np.exp(2j * np.pi * ((t1 * b1[idx_f1]) % p1) / p1))
                        W2 = np.sum(np.exp(2j * np.pi * ((t2 * b2[idx_f2]) % p2) / p2))
                        K_fiber += W1 * np.conj(W2)

                    err = float(abs(K_direct - K_fiber))
                    if err > crt_factor_max_err:
                        crt_factor_max_err = err
                    crt_factor_checks += 1

                # 1B. Verify exact All-Frequency RMS Identity (26.RMS-Exact) for all tested pairs <= 5000
                if p1 <= 5000 and p2 <= 5000 and pairs_tested_here <= 3:
                    u1 = m1 // d_gcd
                    u2 = m2 // d_gcd
                    # Compute fiber matrices W1_mat[t1, r], W2_mat[t2, r] of shape (p_i - 1, d_gcd)
                    t1_vec = np.arange(1, p1, dtype=np.float64)[:, None]
                    t2_vec = np.arange(1, p2, dtype=np.float64)[:, None]
                    W1_mat = np.empty((p1 - 1, d_gcd), dtype=np.complex128)
                    W2_mat = np.empty((p2 - 1, d_gcd), dtype=np.complex128)
                    vals1_by_r = []
                    vals2_by_r = []
                    for r_idx in range(d_gcd):
                        r = r_idx + 1
                        f1 = b1[np.arange(r, m1 + 1, d_gcd, dtype=np.int64) % m1]
                        f2 = b2[np.arange(r, m2 + 1, d_gcd, dtype=np.int64) % m2]
                        vals1_by_r.append(f1)
                        vals2_by_r.append(f2)
                        W1_mat[:, r_idx] = np.sum(np.exp(2j * np.pi * (t1_vec * f1[None, :]) / p1), axis=1)
                        W2_mat[:, r_idx] = np.sum(np.exp(2j * np.pi * (t2_vec * f2[None, :]) / p2), axis=1)

                    # Full (p1-1) x (p2-1) matrix of K_full(p1, t1; p2, t2) = W1_mat @ W2_mat.conj().T
                    # Mean |K_full|^2 = trace((W1^H W1)/(p1-1) @ ((W2^H W2)/(p2-1)).T)
                    G1 = (W1_mat.conj().T @ W1_mat).real / (p1 - 1)
                    G2 = (W2_mat.conj().T @ W2_mat).real / (p2 - 1)
                    mean_sq_spectral = float(np.sum(G1 * G2))

                    # Combinatorial collision covariance matrix C_{p, d}(r1, r2) = (p * E_2(r1, r2) - u^2) / (p - 1)
                    C1 = np.empty((d_gcd, d_gcd), dtype=np.float64)
                    C2 = np.empty((d_gcd, d_gcd), dtype=np.float64)
                    for r1 in range(d_gcd):
                        for r2 in range(d_gcd):
                            e1 = int(np.sum(vals1_by_r[r1][:, None] == vals1_by_r[r2][None, :]))
                            e2 = int(np.sum(vals2_by_r[r1][:, None] == vals2_by_r[r2][None, :]))
                            C1[r1, r2] = (p1 * e1 - u1 * u1) / (p1 - 1.0)
                            C2[r1, r2] = (p2 * e2 - u2 * u2) / (p2 - 1.0)
                    mean_sq_comb = float(np.sum(C1 * C2))

                    rel_err = abs(mean_sq_spectral - mean_sq_comb) / max(1.0, mean_sq_comb)
                    if rel_err > rms_identity_max_rel_err:
                        rms_identity_max_rel_err = rel_err
                    rms_identity_checks += 1
                    norm_rms = math.sqrt(mean_sq_comb / L_lcm)
                    rms_normalized_list.append(norm_rms)
                    local_rms_ratios.append(norm_rms)

        # 1C. Extract pairwise-coprime-quotient subset S_D^{cop}(X) where gcd(u_i, u_j) == 1 (so gcd(m_i, m_j) == D identically!)
        S_cop = []
        u_cop = []
        for p in S_D:
            up = ((p - 1) // 2) // D
            if all(math.gcd(up, u_prev) == 1 for u_prev in u_cop):
                S_cop.append(p)
                u_cop.append(up)

        if len(S_cop) >= 3:
            # Verify Exact Fejer Fiber Reconstruction B(p1, p2) == D * sum_{r=1}^D Delta_{p1,D}(r) * Delta_{p2,D}(r)
            # and Global Variance Tautology (26.Master-Tautology)
            N_c = len(S_cop)
            Delta_mat = np.zeros((N_c, D), dtype=np.float64)
            Ftilde_sq_mean = np.zeros(N_c, dtype=np.float64)
            E_p_vec = np.zeros(N_c, dtype=np.float64)

            # Also compute spectral weights beta_{p,t} for direct B(p1, p2) check on first pair
            Ftilde_seqs = []
            for idx_p, p in enumerate(S_cop):
                mp = (p - 1) // 2
                Hp = int(math.ceil(0.51 * p))
                b_vec = bp_cache[p]
                # Exact Fejer kernel F_H(x) = (1/H^2) * (sin(pi H x)/sin(pi x))^2 for x != 0, and 1 for x == 0
                ks_p = np.arange(1, mp + 1, dtype=np.int64)
                vals = b_vec[ks_p % mp]
                FH_vals = np.empty(mp, dtype=np.float64)
                for j_k, v in enumerate(vals):
                    if v == 0:
                        FH_vals[j_k] = 1.0
                    else:
                        x = float(v) / float(p)
                        FH_vals[j_k] = (math.sin(math.pi * Hp * x) / (Hp * math.sin(math.pi * x))) ** 2
                Ftilde = mp * (FH_vals - 1.0 / Hp)
                Ftilde_seqs.append(Ftilde)
                E_p_vec[idx_p] = float(np.sum(FH_vals - 1.0 / Hp))  # = (1/mp) sum_k Ftilde(k)
                Ftilde_sq_mean[idx_p] = float(np.mean(Ftilde * Ftilde))

                for r in range(1, D + 1):
                    # indices in 0..mp-1 corresponding to k in 1..mp with k ≡ r (mod D) -> k-1 ≡ r-1 (mod D)
                    Delta_mat[idx_p, r - 1] = float(np.sum(FH_vals[(r - 1)::D] - 1.0 / Hp))

            # Direct check of B(p1, p2) on (S_cop[0], S_cop[1])
            p1, p2 = S_cop[0], S_cop[1]
            m1, m2 = (p1 - 1) // 2, (p2 - 1) // 2
            L12 = (m1 * m2) // D
            if L12 <= 500000:
                idx_full = np.arange(L12, dtype=np.int64)
                B_direct = float(np.mean(Ftilde_seqs[0][idx_full % m1] * Ftilde_seqs[1][idx_full % m2]))
                B_formula = float(D * np.sum(Delta_mat[0] * Delta_mat[1]))
                fejer_recon_max_err = max(fejer_recon_max_err, abs(B_direct - B_formula))

            # Verify Master Variance Tautology (26.Master-Tautology):
            # E_{k <= K_global}[Z_k^2] = (1/N_c^2) * ( sum_p Ftilde_sq_mean[p] + sum_{p1 != p2} D * sum_r Delta_{p1}(r)*Delta_{p2}(r) )
            lhs_E_S_sq = float(np.mean(E_p_vec) ** 2)
            rhs_global_2nd_moment = (
                float(np.sum(Ftilde_sq_mean))
                + float(D * (np.sum(np.sum(Delta_mat, axis=0) ** 2) - np.sum(Delta_mat * Delta_mat)))
            ) / (N_c * N_c)

            Delta_bar = np.mean(Delta_mat, axis=0)  # shape (D,)
            inter_fiber_var = float(D * np.sum(Delta_bar ** 2) - (np.sum(Delta_bar) ** 2))
            intra_fiber_var = float(np.sum(Ftilde_sq_mean - D * np.sum(Delta_mat ** 2, axis=1))) / (N_c * N_c)
            tautology_rhs_decomp = lhs_E_S_sq + inter_fiber_var + intra_fiber_var

            t_err = abs(rhs_global_2nd_moment - tautology_rhs_decomp)
            tautology_max_err = max(tautology_max_err, t_err)
            tautology_checks += 1

        family_summaries.append({
            "window": [X, 2 * X],
            "two_D": twoD,
            "D": D,
            "subset_size_N_D": N_D,
            "coprime_quotient_subset_size": len(S_cop),
            "subset_mean_i_p": round(mean_i, 5),
            "subset_regular_ratio": round(reg_ratio, 5),
            "mean_full_period_norm_RMS": round(float(np.mean(local_rms_ratios)), 5) if local_rms_ratios else None,
        })

    print(f"  -> CRT Fiber Factorization checks: {crt_factor_checks}, max error = {crt_factor_max_err:.3e}")
    print(f"  -> All-Frequency Exact RMS Identity checks: {rms_identity_checks}, max rel error = {rms_identity_max_rel_err:.3e}, "
          f"mean(|K_full|_RMS / sqrt(L_lcm)) = {np.mean(rms_normalized_list):.5f}")
    print(f"  -> Signed Fejer Reconstruction max err = {fejer_recon_max_err:.3e}, "
          f"Master Variance Tautology ({tautology_checks} families) max err = {tautology_max_err:.3e}")

    return {
        "crt_fiber_factorization_checks": crt_factor_checks,
        "crt_fiber_factorization_max_error": crt_factor_max_err,
        "all_freq_rms_identity_checks": rms_identity_checks,
        "all_freq_rms_identity_max_rel_error": rms_identity_max_rel_err,
        "mean_normalized_full_period_rms": round(float(np.mean(rms_normalized_list)), 6),
        "signed_fejer_fiber_reconstruction_max_error": fejer_recon_max_err,
        "master_variance_tautology_checks": tautology_checks,
        "master_variance_tautology_max_error": tautology_max_err,
        "SD_family_table": family_summaries,
    }


def run_part2_gcd_tail_and_short_interval_comparison(bp_cache: dict):
    print("[Part 2] GCD(m_{p1}, m_{p2}) Tail Decay & Safe-Prime (d=1) vs Large-GCD Short-Interval Kernel Comparison...")
    # Window (2500, 5000]
    primes_w = sorted([p for p in bp_cache.keys() if 2500 < p <= 5000])
    mps = np.array([(p - 1) // 2 for p in primes_w], dtype=np.int64)
    n_p = len(primes_w)
    total_unordered_pairs = n_p * (n_p - 1) // 2

    gcds = []
    for i in range(n_p):
        m1 = int(mps[i])
        for j in range(i + 1, n_p):
            gcds.append(math.gcd(m1, int(mps[j])))
    gcds_arr = np.array(gcds, dtype=np.int64)

    thresholds = [1, 3, 10, 30, 100, 300]
    tail_fractions = {}
    for D0 in thresholds:
        cnt = int(np.count_nonzero(gcds_arr > D0))
        tail_fractions[f"gcd > {D0}"] = {
            "pair_count": cnt,
            "fraction": round(cnt / total_unordered_pairs, 6),
        }
    exact_d1_count = int(np.count_nonzero(gcds_arr == 1))

    # Safe primes p = 2q + 1 in (1000, 5000] (so m_p = q is prime => gcd(m1, m2) == 1 identically!)
    safe_primes = [p for p in bp_cache.keys() if 1000 < p <= 5000 and sp.isprime((p - 1) // 2)]
    large_gcd_primes = [p for p in bp_cache.keys() if 1000 < p <= 5000 and (p - 1) % 210 == 0]

    rng = np.random.default_rng(202602)

    def sample_trunc_kernel_stats(p_list, max_pairs=15, freqs_per_pair=20):
        ratios = []
        for i in range(len(p_list)):
            for j in range(i + 1, len(p_list)):
                if len(ratios) >= max_pairs * freqs_per_pair:
                    break
                p1, p2 = p_list[i], p_list[j]
                L0 = min((p1 - 1) // 2, (p2 - 1) // 2) - 1
                s1 = build_Sp2_from_bp(p1, bp_cache[p1])[1:L0 + 1]
                s2 = build_Sp2_from_bp(p2, bp_cache[p2])[1:L0 + 1]
                for _ in range(freqs_per_pair):
                    t1 = int(rng.integers(1, p1))
                    t2 = int(rng.integers(1, p2))
                    K_val = np.sum(np.exp(2j * np.pi * (((t1 * s1) % p1) / p1 - ((t2 * s2) % p2) / p2)))
                    ratios.append(float(abs(K_val) / math.sqrt(L0)))
        return {
            "samples": len(ratios),
            "mean_over_sqrtL0": round(float(np.mean(ratios)), 5),
            "rms_over_sqrtL0": round(float(np.sqrt(np.mean(np.square(ratios)))), 5),
        }

    safe_stats = sample_trunc_kernel_stats(safe_primes)
    large_d_stats = sample_trunc_kernel_stats(large_gcd_primes)

    print(f"  -> Window (2500, 5000] ({total_unordered_pairs} prime pairs): gcd=1 pairs = {exact_d1_count} ({exact_d1_count/total_unordered_pairs:.2%}), "
          f"gcd>30 = {tail_fractions['gcd > 30']['fraction']:.4f}, gcd>100 = {tail_fractions['gcd > 100']['fraction']:.4f}")
    print(f"  -> Truncated |K_trunc|/sqrt(L0): Safe-primes (d=1) mean/RMS = {safe_stats['mean_over_sqrtL0']} / {safe_stats['rms_over_sqrtL0']}; "
          f"Large-GCD (210|m_p) mean/RMS = {large_d_stats['mean_over_sqrtL0']} / {large_d_stats['rms_over_sqrtL0']}")

    return {
        "window_2500_5000_primes": n_p,
        "total_unordered_pairs": total_unordered_pairs,
        "coprime_half_order_gcd_eq_1_pairs": exact_d1_count,
        "coprime_half_order_fraction": round(exact_d1_count / total_unordered_pairs, 6),
        "gcd_tail_decay": tail_fractions,
        "safe_primes_1000_5000_count": len(safe_primes),
        "safe_primes_d1_trunc_kernel": safe_stats,
        "large_gcd_210_primes_count": len(large_gcd_primes),
        "large_gcd_210_trunc_kernel": large_d_stats,
    }


def run_part3_weyl_shift_and_higher_holder_moments(bp_cache: dict):
    print("[Part 3] Weyl Shift Support-Rank Invariance & Higher Holder Moments (2s = 2, 4, 6) Gaussian Diagonal Audit...")
    # 3A. Verify Fourier support weight of \Delta_h S_p^{(2)}(k) = S_p^{(2)}(k+h) - S_p^{(2)}(k) mod p
    # equals m_p - gcd(h, m_p) with 0 errors via discrete Fourier inversion over (F_p^x)^2!
    test_ps = [37, 61, 101, 127, 181, 211]
    rank_checks = 0
    rank_errors = 0
    for p in test_ps:
        mp = (p - 1) // 2
        sp2_seq = build_Sp2_from_bp(p, bp_cache[p])  # index k mod mp in 0..mp-1
        a_list = np.arange(1, mp + 1, dtype=np.int64)
        a_sq = (a_list * a_list) % p
        # Build Vandermonde matrix V[k, j] = a_j^{2k-1} mod p for k = 1..mp, j = 0..mp-1
        V = np.empty((mp, mp), dtype=np.int64)
        cur = a_list.copy()
        for k_idx in range(mp):
            V[k_idx, :] = cur
            cur = (cur * a_sq) % p
        # Note: sum_{j} 1 * a_j^{2k-1} == S_p^{(2)}(k) mod p!
        # Let's check V @ ones % p == sp2_seq[[1, 2, ..., mp-1, 0]]
        expected_sp2 = np.roll(sp2_seq, -1)
        assert np.array_equal(np.sum(V, axis=1) % p, expected_sp2)

        for h in range(1, min(mp, 25)):
            # Shifted difference vector D_h(k) = S_p^{(2)}(k+h) - S_p^{(2)}(k) mod p for k = 1..mp
            diff_seq = (np.roll(expected_sp2, -h) - expected_sp2) % p
            # In the unique basis {a_j^{2k-1}}_{j=1..mp} (since a_j^2 are mp distinct quadratic residues, V is invertible mod p!),
            # the unique expansion coefficients of diff_seq are c_j = (a_j^{2h} - 1) mod p!
            coeffs_h = np.array([(pow(int(a), 2 * h, p) - 1) % p for a in a_list], dtype=np.int64)
            recon = (V @ coeffs_h) % p
            nonzero_weight = int(np.count_nonzero(coeffs_h != 0))
            expected_weight = mp - math.gcd(h, mp)
            rank_checks += 1
            if (not np.array_equal(recon, diff_seq)) or (nonzero_weight != expected_weight):
                rank_errors += 1

    # Measure Weyl difference kernel |D_h(p1, t1; p2, t2)| / sqrt(L - h) across shifts h = 1..15
    rng = np.random.default_rng(202603)
    weyl_ratios = []
    w_pairs = [(503, 509), (601, 607), (701, 709), (809, 811), (907, 911)]
    for (p1, p2) in w_pairs:
        L = min((p1 - 1) // 2, (p2 - 1) // 2) - 1
        s1 = build_Sp2_from_bp(p1, bp_cache[p1])[1:L + 1]
        s2 = build_Sp2_from_bp(p2, bp_cache[p2])[1:L + 1]
        for h in (1, 2, 3, 5, 10, 15):
            ds1 = (s1[h:] - s1[:-h]) % p1
            ds2 = (s2[h:] - s2[:-h]) % p2
            Lh = L - h
            for _ in range(15):
                t1 = int(rng.integers(1, p1))
                t2 = int(rng.integers(1, p2))
                Dh = np.sum(np.exp(2j * np.pi * (((t1 * ds1) % p1) / p1 - ((t2 * ds2) % p2) / p2)))
                weyl_ratios.append(float(abs(Dh) / math.sqrt(Lh)))

    # 3B. Higher Holder Moments (2s = 2, 4, 6) on dyadic windows (500, 1000] and (1000, 2000]
    holder_records = []
    for X in (500, 1000):
        ps_win = sorted([p for p in bp_cache.keys() if X < p <= 2 * X])
        N_win = len(ps_win)
        # Evaluate Z_k = (1 / N_win) * sum_{p in ps_win} 1_{1 <= k <= mp-1} * sum_{1 <= |t| < Hp} (1/Hp)*(1 - |t|/Hp) e_p(t b_p(k))
        # Note: sum_{1 <= |t| < Hp} (1/Hp)(1 - |t|/Hp) e_p(t b) == F_{Hp}(b/p) - 1/Hp (exact real-valued function!)
        # Wait: in Vol 23 Eq (3.9)-(3.10), E_Fejer = (1/N) sum_p sum_{k=1}^{mp-1} (F_{Hp}(b_p(k)/p) - 1/Hp) = sum_{k=1}^{X} Z_k!
        # Let's compute exact vector Z_k for k = 1 .. X - 1!
        L_k = X - 1
        Z_vec = np.zeros(L_k, dtype=np.float64)
        sum_alpha_sq = 0.0  # sum_{p} sum_{1 <= |t| < Hp} alpha_{p,t}^2
        for p in ps_win:
            mp = (p - 1) // 2
            Hp = int(math.ceil(0.51 * p))
            ts = np.arange(1, Hp, dtype=np.float64)
            alphas = (1.0 - ts / Hp) / Hp
            sum_alpha_sq += 2.0 * float(np.sum(alphas * alphas))

            b_vec = bp_cache[p]
            for k in range(1, min(mp, L_k + 1)):
                v = int(b_vec[k])
                if v == 0:
                    fh = 1.0
                else:
                    x = float(v) / float(p)
                    fh = (math.sin(math.pi * Hp * x) / (Hp * math.sin(math.pi * x))) ** 2
                Z_vec[k - 1] += (fh - 1.0 / Hp) / N_win

        exact_E_fejer = float(np.sum(Z_vec))
        # Holder bound for |sum_{k=1}^{L_k} Z_k| <= L_k^{1 - 1/(2s)} * (sum_{k=1}^{L_k} |Z_k|^{2s})^{1/(2s)}
        # = L_k * ( (1/L_k) sum_{k=1}^{L_k} |Z_k|^{2s} )^{1/(2s)}.
        # And Gaussian pairwise diagonal prediction for (1/L_k) sum |Z_k|^{2s} (weighted by active fraction m_p / L_k):
        # Wait: let's compute exact active diagonal variance V_k = (1/N^2) sum_{p: k < mp} sum_{1<=|t|<Hp} alpha_{p,t}^2 for each k!
        V_k_vec = np.zeros(L_k, dtype=np.float64)
        for p in ps_win:
            mp = (p - 1) // 2
            Hp = int(math.ceil(0.51 * p))
            ts = np.arange(1, Hp, dtype=np.float64)
            p_alpha_sq = 2.0 * float(np.sum(((1.0 - ts / Hp) / Hp) ** 2)) / (N_win * N_win)
            V_k_vec[:min(mp - 1, L_k)] += p_alpha_sq

        s_dict = {}
        for s in (1, 2, 3):
            emp_moment = float(np.sum(np.abs(Z_vec) ** (2 * s)))
            holder_upper = (L_k ** (1.0 - 1.0 / (2 * s))) * (emp_moment ** (1.0 / (2 * s)))
            # Exact Gaussian pairwise-pairing diagonal integral: sum_{k=1}^{L_k} (2s - 1)!! * V_k^s  ?
            # Careful! For REAL sum Z_k = sum_{p} sum_{t=1}^{Hp-1} 2 alpha_{p,t} cos(2pi t b_p(k)/p)
            # = sum_{p} sum_{1 <= |t| < Hp} alpha_{p,t} e_p(t b_p(k)) (Hermitian symmetric alpha_{p,-t} = alpha_{p,t}!),
            # a real zero-mean Gaussian with variance V_k = sum_{p, 1<=|t|<Hp} alpha_{p,t}^2 (since E[cos^2] = 1/2, (2 alpha)^2 * 1/2 = 2 alpha^2 = sum_{|t|} alpha^2!)
            # has 2s-th moment E[G^{2s}] = (2s - 1)!! * V_k^s! (Whereas complex circular Gaussian has s! * V_k^s; here Z_k is Hermitian/real so both (t,-t) and conjugate pairings contribute (2s-1)!! = (2s)! / (2^s s!) pairings!)
            double_fact = math.factorial(2 * s) // ((2 ** s) * math.factorial(s))
            gauss_diag_moment = float(double_fact * np.sum(V_k_vec ** s))
            gauss_diag_bound = (L_k ** (1.0 - 1.0 / (2 * s))) * (gauss_diag_moment ** (1.0 / (2 * s)))

            s_dict[f"2s={2*s}"] = {
                "holder_empirical_bound": round(holder_upper, 5),
                "gaussian_pairing_diagonal_bound": round(gauss_diag_bound, 5),
                "ratio_emp_to_gauss_diag": round(holder_upper / gauss_diag_bound, 5),
            }

        holder_records.append({
            "window": [X, 2 * X],
            "N_primes": N_win,
            "signed_E_Fejer": round(exact_E_fejer, 5),
            "holder_bounds_by_2s": s_dict,
        })

    print(f"  -> Weyl Shift Support-Rank checks: {rank_checks}, ERRORS = {rank_errors}!")
    print(f"  -> Weyl Shifted Kernel |D_h|/sqrt(L-h) mean / RMS = {np.mean(weyl_ratios):.4f} / {np.sqrt(np.mean(np.square(weyl_ratios))):.4f}")
    for rec in holder_records:
        b2 = rec["holder_bounds_by_2s"]["2s=2"]["holder_empirical_bound"]
        b4 = rec["holder_bounds_by_2s"]["2s=4"]["holder_empirical_bound"]
        b6 = rec["holder_bounds_by_2s"]["2s=6"]["holder_empirical_bound"]
        g2 = rec["holder_bounds_by_2s"]["2s=2"]["gaussian_pairing_diagonal_bound"]
        g4 = rec["holder_bounds_by_2s"]["2s=4"]["gaussian_pairing_diagonal_bound"]
        g6 = rec["holder_bounds_by_2s"]["2s=6"]["gaussian_pairing_diagonal_bound"]
        print(f"  -> Window {rec['window']}: Holder 2s=2,4,6 empirical = [{b2:.3f}, {b4:.3f}, {b6:.3f}] "
              f"vs Gaussian-pairing diagonal = [{g2:.3f}, {g4:.3f}, {g6:.3f}] (GROWS with s!)")

    return {
        "weyl_shift_support_rank_checks": rank_checks,
        "weyl_shift_support_rank_errors": rank_errors,
        "weyl_diff_kernel_samples": len(weyl_ratios),
        "weyl_diff_kernel_mean_over_sqrtLh": round(float(np.mean(weyl_ratios)), 5),
        "weyl_diff_kernel_rms_over_sqrtLh": round(float(np.sqrt(np.mean(np.square(weyl_ratios)))), 5),
        "higher_holder_moment_audit": holder_records,
    }


def main():
    t0 = time.time()
    MAX_P = 5000
    primes = list(sp.primerange(5, MAX_P + 1))
    print(f"[Exp 26-B] Precomputing exact mod-p Bernoulli spectra for all {len(primes)} odd primes <= {MAX_P}...")
    bp_cache = {p: exact_mod_p_bernoulli_bluestein(p) for p in primes}
    print(f"  -> Precomputed in {time.time() - t0:.2f}s.")

    part1 = run_part1_SD_crt_factorization_and_tautology(bp_cache)
    part2 = run_part2_gcd_tail_and_short_interval_comparison(bp_cache)
    part3 = run_part3_weyl_shift_and_higher_holder_moments(bp_cache)

    out_data = {
        "experiment": "exp26_B_crossprime_crt_dispersion",
        "elapsed_seconds": round(time.time() - t0, 3),
        "part1_SD_full_period_crt_and_tautology": part1,
        "part2_gcd_tail_and_short_interval": part2,
        "part3_weyl_shift_and_higher_holder": part3,
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_26_B_crossprime_crt_dispersion.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2, ensure_ascii=False)
    print(f"[Done] Saved exact results to {out_path} in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
