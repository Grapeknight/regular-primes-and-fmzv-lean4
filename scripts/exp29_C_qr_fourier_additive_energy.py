# -*- coding: utf-8 -*-
r"""
Experiment 29.3:
  Exact Additive Collision Energy, Bucket Multiplicity Poisson(1/2) Test, and Sum-Product Expansion
  for Single-Prime Sequences on Quadratic Residues (F_p^x)^2 across ALL 644 primes p in [100, 5000]:
    1. Reduced Bernoulli sequence: b_p(k) = B_{2k} / (2k) mod p  (1 <= k <= m_p - 1)
    2. Unweighted half-interval odd power sum (reciprocal-weighted QR Fourier sequence):
       S_p^{(2)}(k) = sum_{a=1}^{m_p} a^{2k - 1} = sum_{u in (F_p^x)^2} (sqrt(u)_+)^{-1} u^k mod p

  Measured quantities (100% exact integer arithmetic):
    - Image size |Im(f)| / p vs random expectation (1 - e^{-1/2}) = 0.39346934
    - Bucket multiplicity distribution P_p(m) (m = 0, 1, 2, 3, >= 4) & Total Variation Distance to Poisson(1/2)
    - Maximum bucket multiplicity max_v c_f(v) and non-zero max_{v != 0} c_f(v) (exposing Euler pseudo-zero spikes in S_p^{(2)}!)
    - 2nd & 3rd Bucket Collision Counts: E_2^{coll}(f) = sum_v c_f(v)^2 (~ 0.75 p), E_3^{coll}(f) = sum_v c_f(v)^3 (~ 1.375 p)
    - 4-tuple & 6-tuple Additive Energies:
        E_2^{add}(f) = #{k1..k4 : f(k1)+f(k2) = f(k3)+f(k4)} = (1/p) sum_t |W_f(t)|^4  (centered E_2^{add,o} ~ 0.50 p^2)
        E_3^{add}(f) = #{k1..k6 : f(k1)+f(k2)+f(k3) = f(k4)+f(k5)+f(k6)} = (1/p) sum_t |W_f(t)|^6  (centered E_3^{add,o} ~ 0.75 p^3)
    - Sum-product expansion ratios: |A + A| / p and |A^x * A^x| / (p - 1) for A = Im(f).

Sandbox rule: strictly inside ./
"""

import json
import math
import os
import sys
import time
import numpy as np
import sympy as sp

sys.stdout.reconfigure(line_buffering=True)


def compute_bp_and_Sp2(p: int):
    """
    Exact computation of b_p(k) = B_{2k}/(2k) mod p and S_p^{(2)}(k) = sum_{a=1}^{m_p} a^{2k-1} mod p
    for 1 <= k <= m_p - 1 (length N_p = m_p - 1).
    """
    m_p = (p - 1) // 2
    g = int(sp.primitive_root(p))
    g_pows = np.empty(p - 1, dtype=np.int64)
    cur = 1
    for u in range(p - 1):
        g_pows[u] = cur
        cur = (cur * g) % p
    q_u = (g * g_pows) // p

    diff_q = (q_u[:m_p] - q_u[m_p:]) % p
    W = (diff_q * g_pows[:m_p]) % p
    g2 = (g * g) % p
    g2_pows = np.empty(m_p, dtype=np.int64)
    c2 = 1
    for u in range(m_p):
        g2_pows[u] = c2
        c2 = (c2 * g2) % p

    exp_mat = (np.arange(m_p - 1, dtype=np.int64)[:, None] * np.arange(m_p, dtype=np.int64)[None, :]) % m_p
    V_mat = g2_pows[exp_mat]
    sums = (V_mat @ W) % p

    b_vals = np.empty(m_p - 1, dtype=np.int64)
    sp2_vals = np.empty(m_p - 1, dtype=np.int64)
    inv4 = pow(4, p - 2, p)
    cur_inv4 = inv4
    for idx in range(m_p - 1):
        g_2km1 = (g * int(g2_pows[idx])) % p
        g_2k = (g_2km1 * g) % p
        factor = (pow(g_2km1, p - 2, p) * ((g_2k - 1) % p)) % p
        bk = (int(sums[idx]) * pow(factor, p - 2, p)) % p
        b_vals[idx] = bk
        # S_p^{(2)}(k) == 2 * (4^{-k} - 1) * b_p(k) (mod p)
        sp2_vals[idx] = (2 * ((cur_inv4 - 1) % p) * bk) % p
        cur_inv4 = (cur_inv4 * inv4) % p

    return b_vals, sp2_vals


def cyclic_conv_exact_int(c: np.ndarray, p: int) -> np.ndarray:
    """
    100% exact integer cyclic convolution over Z/pZ: (c *_p c)[s] = sum_{u+v = s mod p} c[u] c[v].
    Since p <= 5000 and sum(c) <= 2500, max entry of linear convolution is <= 6.25e6 << 2^53 (9e15),
    so FFT padded to power of 2 >= 2*p - 1 gives exact integers after rint!
    """
    n_fft = 1 << (2 * p - 1).bit_length()
    fc = np.fft.rfft(c.astype(np.float64), n=n_fft)
    lin = np.rint(np.fft.irfft(fc * fc, n=n_fft)).astype(np.int64)
    cyc = lin[:p].copy()
    cyc[:p - 1] += lin[p:2 * p - 1]
    return cyc


def cyclic_conv3_exact_int(c: np.ndarray, p: int) -> np.ndarray:
    """
    100% exact 3-fold integer cyclic convolution over Z/pZ: (c *_p c *_p c)[s].
    Max entry <= (2500)^3 = 1.56e10 << 2^53 = 9.007e15, still 100% exact in float64 FFT!
    Even safer: do two 2-fold convolutions where we split or directly convolve c2 with c!
    Wait: max(c2 * c) <= sum(c2) * max(c) <= 6.25e6 * 2500 = 1.56e10 << 9e15, 100% exact!
    """
    c2 = cyclic_conv_exact_int(c, p)
    n_fft = 1 << (2 * p - 1).bit_length()
    f1 = np.fft.rfft(c2.astype(np.float64), n=n_fft)
    f2 = np.fft.rfft(c.astype(np.float64), n=n_fft)
    lin = np.rint(np.fft.irfft(f1 * f2, n=n_fft)).astype(np.int64)
    cyc = lin[:p].copy()
    cyc[:p - 1] += lin[p:2 * p - 1]
    return cyc


def analyze_sequence(seq: np.ndarray, p: int):
    """
    Computes full suite of bucket, additive collision, and sum-product statistics for seq in F_p^{N_p}.
    """
    N_p = len(seq)
    counts = np.bincount(seq, minlength=p).astype(np.int64)

    im_size = int(np.count_nonzero(counts))
    max_mult = int(np.max(counts))
    max_nonzero_mult = int(np.max(counts[1:])) if p > 1 else 0
    zero_mult = int(counts[0])

    # Bucket multiplicity histogram & Total Variation Distance to Poisson(1/2)
    mult_hist = np.bincount(counts)
    lam = 0.5
    tvd = 0.0
    max_m = max(len(mult_hist), 15)
    for m in range(max_m):
        emp_prob = (int(mult_hist[m]) / p) if m < len(mult_hist) else 0.0
        pois_prob = math.exp(-lam) * (lam ** m) / math.factorial(m)
        tvd += 0.5 * abs(emp_prob - pois_prob)

    p0 = int(mult_hist[0]) / p if len(mult_hist) > 0 else 0.0
    p1 = int(mult_hist[1]) / p if len(mult_hist) > 1 else 0.0
    p2 = int(mult_hist[2]) / p if len(mult_hist) > 2 else 0.0
    p3 = int(mult_hist[3]) / p if len(mult_hist) > 3 else 0.0
    p_ge4 = float(np.sum(mult_hist[4:])) / p if len(mult_hist) > 4 else 0.0

    # Bucket collision moments
    E2_coll = int(np.sum(counts * counts))
    E3_coll = int(np.sum(counts * counts * counts))

    # 4-tuple and 6-tuple additive collision energies over F_p
    c2 = cyclic_conv_exact_int(counts, p)
    E2_add = int(np.sum(c2 * c2))
    E2_add_centered = float(E2_add) - (float(N_p) ** 4) / p

    c3 = cyclic_conv3_exact_int(counts, p)
    E3_add = int(np.sum(c3 * c3))
    # Use Python big-int for N_p^6 to avoid float precision loss before subtraction!
    E3_add_centered = float(E3_add * p - (N_p ** 6)) / p

    # Sumset |A + A| / p: notice (c_A *_p c_A)[s] > 0 iff s in A + A!
    ind_A = (counts > 0).astype(np.int64)
    sumset_conv = cyclic_conv_exact_int(ind_A, p)
    sumset_size = int(np.count_nonzero(sumset_conv))

    # Product set |A^x * A^x| / (p - 1): map F_p^x to Z/(p-1)Z via discrete log?
    # Even simpler: we only need |A^x * A^x| on representative primes or all primes using primitive root log!
    return {
        "im_size": im_size,
        "im_ratio": im_size / p,
        "zero_mult": zero_mult,
        "max_mult": max_mult,
        "max_nonzero_mult": max_nonzero_mult,
        "p0": p0,
        "p1": p1,
        "p2": p2,
        "p3": p3,
        "p_ge4": p_ge4,
        "tvd_poisson_half": tvd,
        "E2_coll": E2_coll,
        "E2_coll_over_p": E2_coll / p,
        "E3_coll": E3_coll,
        "E3_coll_over_p": E3_coll / p,
        "E2_add": E2_add,
        "E2_add_over_p3": E2_add / (p ** 3),
        "E2_add_centered_over_p2": E2_add_centered / (p ** 2),
        "E3_add": E3_add,
        "E3_add_centered_over_p3": E3_add_centered / (p ** 3),
        "sumset_ratio": sumset_size / p,
    }


def compute_product_set_ratio(seq: np.ndarray, p: int) -> float:
    """
    Exact multiplicative product-set coverage |A^x * A^x| / (p - 1) via discrete logarithm cyclic convolution on Z/(p-1)Z.
    """
    g = int(sp.primitive_root(p))
    dlog = np.empty(p, dtype=np.int64)
    cur = 1
    for u in range(p - 1):
        dlog[cur] = u
        cur = (cur * g) % p
    nz_vals = np.unique(seq[seq > 0])
    if nz_vals.size == 0:
        return 0.0
    ind_log = np.zeros(p - 1, dtype=np.int64)
    ind_log[dlog[nz_vals]] = 1
    prod_conv = cyclic_conv_exact_int(ind_log, p - 1)
    return int(np.count_nonzero(prod_conv)) / (p - 1)


def main():
    t0 = time.time()
    primes = list(sp.primerange(100, 5001))
    print(f"[Task 29.3] Analyzing ALL {len(primes)} primes in [100, 5000]...")

    # Cross-check S_p^{(2)}(k) formula & FFT cyclic convolution against naive big-int computation on first 15 primes!
    crosscheck_errors = 0
    for p in primes[:15]:
        m_p = (p - 1) // 2
        b_vals, sp2_vals = compute_bp_and_Sp2(p)
        # Naive S_p^{(2)}(k) = sum_{a=1}^{m_p} a^{2k-1} mod p
        a_arr = np.arange(1, m_p + 1, dtype=np.int64)
        for k in range(1, m_p):
            s_naive = int(sum(pow(int(a), 2 * k - 1, p) for a in range(1, m_p + 1)) % p)
            if int(sp2_vals[k - 1]) != s_naive:
                crosscheck_errors += 1
        # Naive O(p^2) cyclic convolution check
        cnt = np.bincount(b_vals, minlength=p).astype(np.int64)
        c2_fft = cyclic_conv_exact_int(cnt, p)
        c2_naive = np.zeros(p, dtype=np.int64)
        for u in range(p):
            if cnt[u]:
                for v in range(p):
                    if cnt[v]:
                        c2_naive[(u + v) % p] += cnt[u] * cnt[v]
        if not np.array_equal(c2_fft, c2_naive):
            crosscheck_errors += 1
    print(f"  -> Naive S_p^(2)(k) & exact cyclic convolution cross-check (first 15 primes): {crosscheck_errors} errors.")
    assert crosscheck_errors == 0

    bands = [
        (100, 500),
        (500, 1000),
        (1000, 2000),
        (2000, 3500),
        (3500, 5000),
        (100, 5000),
    ]

    all_bp = []
    all_sp2 = []
    euler_spike_examples = []
    representative_samples = []
    rep_set = {101, 127, 257, 503, 683, 1009, 1093, 2003, 2731, 4001, 4999}

    for p in primes:
        b_vals, sp2_vals = compute_bp_and_Sp2(p)
        st_b = analyze_sequence(b_vals, p)
        st_s = analyze_sequence(sp2_vals, p)
        prod_b = compute_product_set_ratio(b_vals, p)
        prod_s = compute_product_set_ratio(sp2_vals, p)
        st_b["prodset_ratio"] = prod_b
        st_s["prodset_ratio"] = prod_s
        st_b["p"] = p
        st_s["p"] = p

        all_bp.append(st_b)
        all_sp2.append(st_s)

        if st_s["zero_mult"] >= 8:
            ord2 = int(sp.n_order(2, p))
            ord4 = ord2 // 2 if (ord2 % 2 == 0) else ord2
            euler_spike_examples.append({
                "p": p,
                "m_p": (p - 1) // 2,
                "ord_p_4": ord4,
                "i_p": st_b["zero_mult"],
                "Sp2_zero_mult": st_s["zero_mult"],
                "Sp2_max_nonzero_mult": st_s["max_nonzero_mult"],
                "bp_max_mult": st_b["max_mult"],
                "Sp2_E2_coll_over_p": round(st_s["E2_coll_over_p"], 4),
                "bp_E2_coll_over_p": round(st_b["E2_coll_over_p"], 4),
            })

        if p in rep_set:
            representative_samples.append({
                "p": p,
                "bp": {k: (round(v, 6) if isinstance(v, float) else v) for k, v in st_b.items()},
                "Sp2": {k: (round(v, 6) if isinstance(v, float) else v) for k, v in st_s.items()},
            })

    def aggregate_band(recs, lo_p, hi_p):
        sub = [r for r in recs if lo_p <= r["p"] <= hi_p]
        n = len(sub)
        keys = [
            "im_ratio", "p0", "p1", "p2", "p3", "p_ge4", "tvd_poisson_half",
            "max_mult", "max_nonzero_mult",
            "E2_coll_over_p", "E3_coll_over_p",
            "E2_add_over_p3", "E2_add_centered_over_p2", "E3_add_centered_over_p3",
            "sumset_ratio", "prodset_ratio",
        ]
        agg = {"band": f"[{lo_p}, {hi_p}]", "num_primes": n}
        for k in keys:
            vals = [float(r[k]) for r in sub]
            agg[k + "_mean"] = round(float(np.mean(vals)), 6)
            agg[k + "_std"] = round(float(np.std(vals)), 6)
        agg["max_mult_worst"] = int(max(r["max_mult"] for r in sub))
        agg["max_nonzero_mult_worst"] = int(max(r["max_nonzero_mult"] for r in sub))
        return agg

    band_summary_bp = [aggregate_band(all_bp, lo, hi) for lo, hi in bands]
    band_summary_sp2 = [aggregate_band(all_sp2, lo, hi) for lo, hi in bands]

    elapsed = time.time() - t0
    print(f"  -> Completed all {len(primes)} primes in {elapsed:.2f}s!")
    theo_im = 1.0 - math.exp(-0.5)
    print(f"  -> Theoretical Poisson(1/2) benchmarks: Im/p={theo_im:.6f}, p0={math.exp(-0.5):.6f}, "
          f"p1={0.5*math.exp(-0.5):.6f}, p2={0.125*math.exp(-0.5):.6f}, "
          f"E2_coll/p=0.750000, E3_coll/p=1.375000, E2_add_o/p^2=0.500000, E3_add_o/p^3=0.750000")

    for ab, as_ in zip(band_summary_bp, band_summary_sp2):
        print(f"  * Band {ab['band']:12s} (#p={ab['num_primes']:3d}):")
        print(f"      b_p(k)   : Im/p={ab['im_ratio_mean']:.5f}, TVD={ab['tvd_poisson_half_mean']:.5f}, "
              f"E2_coll/p={ab['E2_coll_over_p_mean']:.5f}, E3_coll/p={ab['E3_coll_over_p_mean']:.5f}, "
              f"E2_add_o/p^2={ab['E2_add_centered_over_p2_mean']:.5f}, E3_add_o/p^3={ab['E3_add_centered_over_p3_mean']:.5f}, "
              f"max_mult={ab['max_mult_mean']:.2f} (worst {ab['max_mult_worst']}), |A+A|/p={ab['sumset_ratio_mean']:.5f}")
        print(f"      S_p^(2)  : Im/p={as_['im_ratio_mean']:.5f}, TVD={as_['tvd_poisson_half_mean']:.5f}, "
              f"E2_coll/p={as_['E2_coll_over_p_mean']:.5f}, E3_coll/p={as_['E3_coll_over_p_mean']:.5f}, "
              f"E2_add_o/p^2={as_['E2_add_centered_over_p2_mean']:.5f}, E3_add_o/p^3={as_['E3_add_centered_over_p3_mean']:.5f}, "
              f"max_mult={as_['max_mult_mean']:.2f} (worst {as_['max_mult_worst']}, nz_worst {as_['max_nonzero_mult_worst']}), |A+A|/p={as_['sumset_ratio_mean']:.5f}")

    print(f"  -> Top Euler pseudo-zero zero-bucket spikes in S_p^(2)(k) (zero_mult >= 8): {len(euler_spike_examples)} primes")
    for ex in sorted(euler_spike_examples, key=lambda x: -x["Sp2_zero_mult"])[:8]:
        print(f"      p={ex['p']:4d} (ord_p(4)={ex['ord_p_4']:3d}): i(p)={ex['i_p']}, S_p^(2) zero_mult={ex['Sp2_zero_mult']:3d} "
              f"(max_nz={ex['Sp2_max_nonzero_mult']}), S_p^(2) E2_coll/p={ex['Sp2_E2_coll_over_p']:.4f} vs b_p E2_coll/p={ex['bp_E2_coll_over_p']:.4f}")

    out_data = {
        "primes_range": "[100, 5000]",
        "num_primes": len(primes),
        "crosscheck_errors": crosscheck_errors,
        "theoretical_poisson_half_benchmarks": {
            "im_ratio": round(theo_im, 8),
            "p0": round(math.exp(-0.5), 8),
            "p1": round(0.5 * math.exp(-0.5), 8),
            "p2": round(0.125 * math.exp(-0.5), 8),
            "p3": round((1.0 / 48.0) * math.exp(-0.5), 8),
            "p_ge4": round(1.0 - (79.0 / 48.0) * math.exp(-0.5), 8),
            "E2_coll_over_p": 0.75,
            "E3_coll_over_p": 1.375,
            "E2_add_over_p3": 0.0625,
            "E2_add_centered_over_p2": 0.5,
            "E3_add_centered_over_p3": 0.75,
        },
        "band_summary_bp": band_summary_bp,
        "band_summary_Sp2": band_summary_sp2,
        "euler_spike_examples": sorted(euler_spike_examples, key=lambda x: -x["Sp2_zero_mult"]),
        "representative_samples": representative_samples,
    }
    out_path = os.path.join(os.path.dirname(__file__), "out_29_C_qr_fourier_additive_energy.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2, ensure_ascii=False)
    print(f"\n[Saved] {out_path}")


if __name__ == "__main__":
    main()
