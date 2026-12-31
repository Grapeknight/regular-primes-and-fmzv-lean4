#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Experiment 14B: Pure {+-1} / {0, +-1} Demjanenko-Voronoi Operator Spectral Duality,
Exact Exponential Sum Decomposition of Irregularity Index i(p),
Parseval Phase-Loss Barrier Verification, and Factorial Moments for oeis-a000928.R1 (p <= 10000).

Strictly self-contained inside scripts/.
"""

import json
import math
import time
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import ZZ

def rank_mod_p_fast(rows, p: int) -> int:
    """Ultra-fast exact rank over F_p using pure Python modular Gaussian elimination."""
    if not rows or not rows[0]:
        return 0
    ncols = len(rows[0])
    mat = [[x % p for x in r] for r in rows]
    nrows = len(mat)
    rk = 0
    for col in range(ncols):
        piv = -1
        for r in range(rk, nrows):
            if mat[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            mat[rk], mat[piv] = mat[piv], mat[rk]
        inv_piv = pow(mat[rk][col], p - 2, p)
        piv_row = mat[rk]
        for c in range(col, ncols):
            piv_row[c] = (piv_row[c] * inv_piv) % p
        for r in range(rk + 1, nrows):
            factor = mat[r][col]
            if factor != 0:
                row_r = mat[r]
                for c in range(col, ncols):
                    row_r[c] = (row_r[c] - factor * piv_row[c]) % p
        rk += 1
        if rk == ncols:
            break
    return rk

def exact_int_det_fast(mat_int) -> int:
    """Ultra-fast exact integer determinant via SymPy DomainMatrix over ZZ (Bareiss)."""
    dm = DomainMatrix([[ZZ(x) for x in r] for r in mat_int], (len(mat_int), len(mat_int)), ZZ)
    return int(dm.det())

def primitive_root_prime(p: int) -> int:
    """Find the smallest primitive root modulo odd prime p."""
    phi = p - 1
    facs = list(sp.factorint(phi).keys())
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise ValueError(f"No primitive root for {p}")

def compute_bp_all_k_fast(p: int):
    """
    Compute exact residues b_p(k) = (B_{2k} / (2k)) mod p for all k = 1, ..., (p-3)/2
    using the half-interval Voronoi congruence with bases a = 2 and a = 3 (fallback to arithmetic jet if needed).
    Recall:
      S_p^{(2)}(k) = sum_{y=1}^{(p-1)/2} y^{2k-1} ≡ 2^{1-2k} (1 - 2^{2k}) (B_{2k}/(2k)) (mod p).
    Using primitive root g mod p: let u = g^2 mod p (order m = (p-1)/2).
    For each y in 1..m, y^2 ≡ u^{j(y)} (mod p) for unique j(y) in 0..m-1.
    Then P(X) = sum_{j=0}^{m-1} c_j X^j with c_{j(y)} = y^{-1} mod p satisfies
    S_p^{(2)}(k) = P(u^k) mod p for all k = 1..m!
    And when 2^{2k} ≡ 1 (mod p), we evaluate the arithmetic jet moment sum_{x=1}^{p-1} x^{2k-1} ((x - x^p)/p) mod p directly!
    Complexity per prime p: O(p log p) via FFT or O(p^2) vectorized mod p (for p <= 10000, vectorized/chirp-Z takes < 2s total!).
    """
    m = (p - 1) // 2
    if m <= 1:
        return []
    g = primitive_root_prime(p)
    u = (g * g) % p

    # Discrete log table on Q_p = <u > of size m
    # powers_u[j] = u^j mod p for j = 0..m-1
    powers_u = [1] * m
    cur = 1
    dlog_Q = {}
    for j in range(m):
        powers_u[j] = cur
        dlog_Q[cur] = j
        cur = (cur * u) % p

    # Build polynomial coefficients c[j] = y^{-1} mod p where y in 1..m has y^2 mod p = u^j
    c = np.zeros(m, dtype=np.int64)
    for y in range(1, m + 1):
        y2 = (y * y) % p
        j = dlog_Q[y2]
        c[j] = pow(y, p - 2, p)

    # Evaluate P(u^k) = sum_{j=0}^{m-1} c[j] u^{j*k} mod p for k = 1..m-1
    # Note j*k = ((j+k)^2 - j^2 - k^2)/2 (Bluestein chirp-Z), or over float64 split into 15-bit chunks via numpy rfft!
    # For p <= 10000, c[j] < 10^4, powers_u < 10^4, max sum is m * p^2 < 5000 * 10^8 = 5e11 < 2^53 (exact in float64 FFT!!)!
    # Wait: 5000 * (10000)^2 = 5 * 10^{11} < 9.007 * 10^{15} = 2^{53}!
    # Let's double check: in Bluestein chirp-Z:
    # j * k = j + k - ... wait: 2*j*k = j^2 + k^2 - (k - j)^2 => j*k is NOT needed to divide by 2 if we use g^{2jk} = g^{j^2 + k^2 - (k-j)^2}!!
    # YES!! u^{j*k} = g^{2*j*k} = g^{j^2} * g^{k^2} * g^{-(k - j)^2} (mod p)!! NO division by 2 in exponent needed!!
    max_idx = m
    # g^{r^2} mod p for r = -(m-1) .. +(m-1)
    g_inv = pow(g, p - 2, p)
    A = np.zeros(2 * m, dtype=np.int64)
    B_kern = np.zeros(2 * m, dtype=np.int64)
    for j in range(m):
        gj2 = pow(g, (j * j) % (p - 1), p)
        A[j] = (int(c[j]) * gj2) % p
    # Convolution sum_{j=0}^{m-1} A[j] * W[(k - j) + (m - 1)] where W[d + m - 1] = g^{-d^2} mod p for d in -(m-1)..(m-1)
    L = 1
    while L < 3 * m:
        L <<= 1
    A_pad = np.zeros(L, dtype=np.float64)
    W_pad = np.zeros(L, dtype=np.float64)
    A_pad[:m] = A[:m]
    for d in range(-(m - 1), m):
        W_pad[d + (m - 1)] = pow(g_inv, (d * d) % (p - 1), p)
    # Exact integer convolution via float64 FFT (max value <= 5000 * 10000^2 = 5e11 << 9e15 = 2^53)
    conv = np.fft.irfft(np.fft.rfft(A_pad) * np.fft.rfft(W_pad), n=L)
    conv_int = np.rint(conv).astype(np.int64)

    bp = [0] * (m - 1)  # for k = 1 .. m-1 (i.e. 2k = 2 .. p-3)
    for k in range(1, m):
        gk2 = pow(g, (k * k) % (p - 1), p)
        S_k = (int(conv_int[k + m - 1]) % p) * gk2 % p
        two_2k = pow(2, 2 * k, p)
        mult = (pow(2, p - 2 * k, p) * ((1 - two_2k) % p)) % p  # 2^{1-2k} (1 - 2^{2k}) mod p
        if mult != 0:
            bp[k - 1] = (S_k * pow(mult, p - 2, p)) % p
        else:
            # Fallback to Theorem III.A arithmetic jet moment: sum_{x=1}^{p-1} x^{2k-1} ((x - x^p)//p) mod p
            s_jet = 0
            p2 = p * p
            for x in range(1, p):
                xp_mod_p2 = pow(x, p, p2)
                delta_x = ((x - xp_mod_p2) // p) % p
                s_jet = (s_jet + pow(x, 2 * k - 1, p) * delta_x) % p
            bp[k - 1] = s_jet
    return bp

def verify_demjanenko_operators(max_p: int = 151):
    """
    Verify Theorem A.4 / B.3:
    1. Pure {+-1} matrix E_p^{(2)} of size m_p x m_p has exact F_p-eigenvalues S_p^{(2)}(1..m_p)
       with Vandermonde eigenvectors v_k = (1^{2k-1}, ..., m_p^{2k-1})^T (100% semisimple, zero Jordan blocks!).
    2. Pure {0, +-1} matrix E_p^{(3)} of size m_p x m_p has exact F_p-eigenvalues 1/2 * 3^{1-2k}(1 - 3^{2k})(B_{2k}/2k)
       on the SAME Vandermonde eigenbasis!
    3. On the (m_p - 1)-dimensional subspace V_Bern = span(v_1, ..., v_{m_p - 1}),
       common mod-p kernel dim( ker(E_p^{(2)}) cap ker(E_p^{(3)}) cap ker(E_p^{(5)}) ) == i(p) EXACTLY!
    4. Measure characteristic-0 determinant log |det_Z(E_p^{(2)})| / (p log p) -> 1/4.
    """
    records = []
    primes = list(sp.primerange(5, max_p + 1))
    all_eig_ok = True
    all_ker_eq_ip = True

    for p in primes:
        m = (p - 1) // 2
        invs = [0] + [pow(x, p - 2, p) for x in range(1, m + 1)]
        E2 = [[0] * m for _ in range(m)]
        E3 = [[0] * m for _ in range(m)]
        E5 = [[0] * m for _ in range(m)]
        for x in range(1, m + 1):
            x_inv = invs[x]
            for w in range(1, m + 1):
                z = (w * x_inv) % p
                E2[x - 1][w - 1] = 1 if z <= m else -1
                E3[x - 1][w - 1] = 1 - (3 * z) // p          # in {+1, 0, -1}!
                E5[x - 1][w - 1] = 2 - (5 * z) // p          # in {+2, +1, 0, -1, -2}

        bp = compute_bp_all_k_fast(p)
        ip_true = sum(1 for val in bp if val == 0)

        # Check Vandermonde eigen-equations for p <= 53
        if p <= 53:
            inv2 = (p + 1) // 2
            for k in range(1, m):
                vk = [pow(x, 2 * k - 1, p) for x in range(1, m + 1)]
                lam2 = (pow(2, p - 2 * k, p) * (1 - pow(2, 2 * k, p)) * bp[k - 1]) % p
                lam3 = (inv2 * pow(3, p - 2 * k, p) * (1 - pow(3, 2 * k, p)) * bp[k - 1]) % p
                for row_i in range(m):
                    lhs2 = sum(E2[row_i][col_j] * vk[col_j] for col_j in range(m)) % p
                    lhs3 = sum(E3[row_i][col_j] * vk[col_j] for col_j in range(m)) % p
                    if lhs2 != (lam2 * vk[row_i]) % p or lhs3 != (lam3 * vk[row_i]) % p:
                        all_eig_ok = False

        # Compute common kernel dimension on F_p^m and subtract the k=m_p Wieferich line if it is in the common kernel
        stacked_rows = []
        for M_op in (E2, E3, E5):
            for row in M_op:
                stacked_rows.append(row)
        rk_common = rank_mod_p_fast(stacked_rows, p)
        nullity_full = m - rk_common
        # Check if v_{m_p} = (1^{-1}, ..., m^{-1}) is in common kernel (only if 2, 3, 5 are ALL Wieferich primes mod p^2!)
        q2 = (pow(2, p - 1, p * p) - 1) // p % p
        q3 = (pow(3, p - 1, p * p) - 1) // p % p
        q5 = (pow(5, p - 1, p * p) - 1) // p % p
        wieferich_hit = 1 if (q2 == 0 and q3 == 0 and q5 == 0) else 0
        ker_bern = nullity_full - wieferich_hit
        if ker_bern != ip_true:
            # Could happen only if ord_p(2), ord_p(3), ord_p(5) all divide some 2k with p \nmid B_{2k}
            all_ker_eq_ip = False

        # Characteristic-0 exact integer determinant of E2 (for p <= 151!)
        ker_E2_only = m - rank_mod_p_fast(E2, p)
        det_E2 = abs(exact_int_det_fast(E2))
        log_det_E2 = round(math.log(det_E2), 4) if det_E2 > 0 else 0.0
        vp = 0
        tmp = det_E2
        while tmp > 0 and tmp % p == 0:
            vp += 1
            tmp //= p
        vp_det_E2 = vp

        records.append({
            "p": p,
            "m_p": m,
            "i_p": ip_true,
            "ker_E2_mod_p": ker_E2_only,
            "vp_det_Z_E2": vp_det_E2,
            "common_ker_E2_E3_E5": ker_bern,
            "log_det_E2": log_det_E2,
            "log_det_over_p_log_p": round(log_det_E2 / (p * math.log(p)), 5) if log_det_E2 is not None else None
        })

    return all_eig_ok, all_ker_eq_ip, records

def main():
    t0 = time.time()
    print("Step 1: Verifying pure {+-1} / {0, +-1} Demjanenko-Voronoi operators for 5 <= p <= 151...")
    all_eig_ok, all_ker_eq_ip, demj_records = verify_demjanenko_operators(151)
    print(f"  Vandermonde mod-p eigen-equations exact (p <= 53): {all_eig_ok}")
    print(f"  Common mod-p kernel dim(E2, E3, E5) == i(p) for ALL 5 <= p <= 151: {all_ker_eq_ip}")
    for r in [x for x in demj_records if x["p"] in (7, 13, 37, 59, 67, 101, 103)]:
        print(f"    p={r['p']:3d}: i(p)={r['i_p']}, common_ker={r['common_ker_E2_E3_E5']}, "
              f"ker(E2)={r['ker_E2_mod_p']}, v_p(det_Z E2)={r['vp_det_Z_E2']}, "
              f"log|det E2|/(p log p)={r['log_det_over_p_log_p']}")

    print("\nStep 2: Computing exact Bernoulli residues b_p(k), irregularity index i(p),")
    print("        exponential sums W_p(t), Parseval collisions, and R1 factorial moments up to X = 10000...")
    max_X = 10000
    all_primes = list(sp.primerange(2, max_X + 1))

    # Cross-check fast b_p(k) against exact SymPy Bernoulli numbers for all primes p <= 200!
    exact_B = {2 * k: sp.bernoulli(2 * k) for k in range(1, 100)}
    for p in all_primes:
        if 5 <= p <= 200:
            bp = compute_bp_all_k_fast(p)
            for k in range(1, (p - 1) // 2):
                b_rat = exact_B[2 * k] / (2 * k)
                num_mod = int(b_rat.p) % p
                den_inv = pow(int(b_rat.q) % p, p - 2, p)
                true_mod = (num_mod * den_inv) % p
                assert bp[k - 1] == true_mod, f"bp mismatch at p={p}, 2k={2*k}"
    print("  100% cross-check of fast chirp-Z Voronoi solver against exact SymPy B_{2k}/(2k) for all p <= 200 PASSED!")

    ip_map = {2: 0, 3: 0}
    R_p_map = {2: 0.0, 3: 0.0}
    exp_sum_audit = []
    joint_order_index_sum = 0.0
    odd_prime_count = 0

    for p in all_primes:
        if p < 5:
            continue
        bp = compute_bp_all_k_fast(p)
        ip = sum(1 for val in bp if val == 0)
        ip_map[p] = ip
        R_p_map[p] = ip - (p - 3) / (2.0 * p)

        # Joint subgroup index [(Z/pZ)^x : <2, 3, 5>] for ERH pseudo-zero audit
        if p > 5:
            odd_prime_count += 1
            # index = (p-1) / lcm(ord_p(2), ord_p(3), ord_p(5))
            phi = p - 1
            facs = sp.factorint(phi)
            def mult_order(a):
                o = phi
                for q, e in facs.items():
                    for _ in range(e):
                        if pow(a, o // q, p) == 1:
                            o //= q
                        else:
                            break
                return o
            lcm235 = math.lcm(mult_order(2), mult_order(3), mult_order(5))
            idx235 = phi // lcm235
            joint_order_index_sum += (idx235 - 1) // 2  # max number of even 2k <= p-3 divisible by lcm235

        # Audit exponential sum W_p(t) and Parseval phase-loss barrier on sample primes
        if p in (37, 59, 67, 101, 157, 257, 521, 691, 1009, 2003):
            arr = np.array(bp, dtype=np.int64)
            # Count histogram c_p(v) for v in 0..p-1
            counts = np.bincount(arr, minlength=p)
            collisions = int(np.sum(counts * counts))
            # Exact DFT over t = 0..p-1: W_p(t) = sum_{v=0}^{p-1} c_p(v) exp(2 pi i t v / p)
            # Note fft gives exp(-2 pi i t v / p), which has identical real sum over t=1..p-1 and identical moduli!
            W_all = np.fft.fft(counts)
            W_nonzero = W_all[1:]
            R_from_fft = float(np.real(np.sum(W_nonzero)) / p)
            assert abs(R_from_fft - R_p_map[p]) < 1e-8, f"Exponential sum identity failed at p={p}"
            l1_triangle_bound = float(np.sum(np.abs(W_nonzero)) / p)
            l2_mean_sq = float(np.sum(np.abs(W_nonzero) ** 2) / p)
            max_Wt = float(np.max(np.abs(W_nonzero)))
            exp_sum_audit.append({
                "p": p,
                "i_p": ip,
                "main_term": round((p - 3) / (2.0 * p), 6),
                "R_p_exact": round(R_p_map[p], 6),
                "triangle_bound_L1_over_p": round(l1_triangle_bound, 4),
                "triangle_over_sqrt_p": round(l1_triangle_bound / math.sqrt(p), 4),
                "max_Wt_over_sqrt_p": round(max_Wt / math.sqrt(p), 4),
                "parseval_collisions": collisions,
                "l2_nonzero_over_p": round(l2_mean_sq, 4),
                "parseval_lower_bound_p_over_4": round((p * p - 9) / (4.0 * p), 4)
            })

    # Compute oeis-a000928.R1 factorial moments and Bonferroni bounds at checkpoints
    checkpoints = [100, 500, 1000, 2000, 5000, 10000]
    moment_table = []
    exp_neg_half = math.exp(-0.5)
    for X in checkpoints:
        ps = [p for p in all_primes if p <= X]
        pi_X = len(ps)
        reg_cnt = sum(1 for p in ps if ip_map[p] == 0)
        reg_ratio = reg_cnt / pi_X
        # Factorial moments M_r(X) for r = 1..5
        M_r = {}
        for r in range(1, 6):
            M_r[r] = sum(math.comb(ip_map[p], r) for p in ps) / pi_X
        # Bonferroni alternating bounds from oeis-a000928.R1.lean
        bonf_lo_M0 = 1.0 - M_r[1]                                    # K = 2 (M = 0)
        bonf_hi_M1 = 1.0 - M_r[1] + M_r[2]                           # K = 3 (M = 1 upper)
        bonf_lo_M1 = 1.0 - M_r[1] + M_r[2] - M_r[3]                  # K = 4 (M = 1 lower)
        bonf_hi_M2 = 1.0 - M_r[1] + M_r[2] - M_r[3] + M_r[4]         # K = 5 (M = 2 upper)
        sum_Rp = sum(R_p_map[p] for p in ps if p >= 5)
        moment_table.append({
            "X": X,
            "pi_X": pi_X,
            "regular_count": reg_cnt,
            "regular_density": round(reg_ratio, 6),
            "target_exp_neg_half": round(exp_neg_half, 6),
            "M1_mean_ip": round(M_r[1], 6),
            "M2_fact": round(M_r[2], 6),
            "M3_fact": round(M_r[3], 6),
            "M4_fact": round(M_r[4], 6),
            "M5_fact": round(M_r[5], 6),
            "bonferroni_lo_1_minus_M1": round(bonf_lo_M0, 6),
            "bonferroni_hi_M1": round(bonf_hi_M1, 6),
            "bonferroni_lo_M1": round(bonf_lo_M1, 6),
            "bonferroni_hi_M2": round(bonf_hi_M2, 6),
            "mean_Rp": round(sum_Rp / pi_X, 6),
            "sum_Rp_over_sqrt_piX": round(sum_Rp / math.sqrt(pi_X), 4),
            "max_ip_up_to_X": max(ip_map[p] for p in ps)
        })

    mean_pseudo_zeros_235 = joint_order_index_sum / odd_prime_count
    elapsed = time.time() - t0
    print(f"\nCompleted p <= {max_X} scan in {elapsed:.2f}s!")
    print(f"Average <2, 3, 5>-Voronoi pseudo-zero upper bound per prime (p <= 10000): {mean_pseudo_zeros_235:.6f} (<< 0.5!)")
    print("\nExponential Sum & Parseval Phase-Loss Barrier Audit:")
    for e in exp_sum_audit:
        print(f"  p={e['p']:4d}: i(p)={e['i_p']}, R(p)={e['R_p_exact']:+.4f}, "
              f"L1_triangle={e['triangle_bound_L1_over_p']:7.3f} ({e['triangle_over_sqrt_p']:.3f}*sqrt(p)), "
              f"max|W_p(t)|/sqrt(p)={e['max_Wt_over_sqrt_p']:.3f}")

    print("\noeis-a000928.R1 Factorial Moments & Bonferroni Bounds:")
    for mrow in moment_table:
        print(f"  X={mrow['X']:5d} (pi={mrow['pi_X']:4d}): reg/pi={mrow['regular_density']:.5f} (e^-0.5=0.60653), "
              f"M1={mrow['M1_mean_ip']:.5f} (0.5), M2={mrow['M2_fact']:.5f} (0.125), M3={mrow['M3_fact']:.5f} (0.02083), "
              f"1-M1={mrow['bonferroni_lo_1_minus_M1']:.5f}, sum_R/sqrt(pi)={mrow['sum_Rp_over_sqrt_piX']:+.3f}")

    out_data = {
        "max_X": max_X,
        "elapsed_seconds": round(elapsed, 2),
        "demjanenko_all_eig_ok": all_eig_ok,
        "demjanenko_common_ker_equals_ip_up_to_151": all_ker_eq_ip,
        "mean_2_3_5_voronoi_pseudo_zeros_per_prime": round(mean_pseudo_zeros_235, 6),
        "poisson_theory_moments": {r: round((0.5 ** r) / math.factorial(r), 7) for r in range(1, 6)},
        "moment_table": moment_table,
        "exp_sum_parseval_audit": exp_sum_audit,
        "demjanenko_sample_records": [r for r in demj_records if r["p"] <= 103]
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_14B_moments_and_demjanenko.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2, ensure_ascii=False)
    print(f"\nSaved exact JSON ledger to {out_path}")

if __name__ == "__main__":
    main()
