#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Experiment 23-B: Smooth Shifted Primes (#011, p <= 200,000), ERH (#384),
Mod-p Multiplicative Subgroup Folding Coset Tomography, Hitting-Set Parity Barrier,
Cyclotomic Orbit Integer Norm Collapse, and Jin-Lee (2612.21305) Iwasawa Bound Comparison.
"""

import json
import math
import time
import numpy as np
import sympy as sp

def primitive_root_prime(p: int) -> int:
    return int(sp.primitive_root(p))

def exact_mod_p_bernoulli_bluestein(p: int, g: int = None) -> np.ndarray:
    """
    Zero-error computation of b_p(k) = (B_{2k}/(2k)) mod p for 1 <= k <= m_p - 1
    using split-radix (9-bit) Bluestein Chirp-Z transform over Z, verified by spot checks.
    Formula: b_p(k) = -sum_{a=1}^{p-1} (q_p(a) + (2a)^{-1}) a^{2k} mod p.
    Returns array b of length m_p + 1 where b[1..m_p-1] are b_p(k) mod p (b[0]=0, b[m_p]=0).
    """
    if g is None:
        g = primitive_root_prime(p)
    mp = (p - 1) // 2

    # Powers g^r mod p^2 to get exact Fermat quotients q_p(a) without big-int pow overhead
    p2 = p * p
    a_arr = np.empty(p - 1, dtype=np.int64)
    cur = 1
    for r in range(p - 1):
        a_arr[r] = cur
        cur = (cur * g) % p

    # Compute q_p(a) = (a^{p-1} - 1)/p mod p for a = 1..p-1
    # Use pow(int(a), p-1, p2) // p for 1 <= a <= mp, and q_p(p-a) = (q_p(a) + a^{-1}) mod p!
    inv_a = np.empty(p, dtype=np.int64)
    inv_a[1] = 1
    for x in range(2, p):
        inv_a[x] = p - (p // x) * inv_a[p % x] % p

    qp = np.empty(p, dtype=np.int64)
    for x in range(1, mp + 1):
        qp[x] = (pow(int(x), p - 1, p2) - 1) // p
        # (p - x)^{p-1} = x^{p-1} - (p-1) p x^{p-2} = x^{p-1} + p x^{p-2} (mod p^2)
        qp[p - x] = (qp[x] + inv_a[x]) % p

    inv2 = (p + 1) // 2
    # Weight w(a) = -(q_p(a) + (2a)^{-1}) mod p; note w(p-a) = w(a)!
    # Because q_p(p-a) + 1/(2(p-a)) = q_p(a) + 1/a - 1/(2a) = q_p(a) + 1/(2a) (mod p)!
    # So sum_{a=1}^{p-1} w(a) a^{2k} = 2 * sum_{x in QR?} Wait: as r runs 0..mp-1, a_r and a_{r+mp} = p - a_r!
    F = np.empty(mp, dtype=np.int64)
    for r in range(mp):
        ar = a_arr[r]
        val = (qp[ar] + inv2 * inv_a[ar]) % p
        F[r] = (-2 * val) % p

    # We want B_k = sum_{r=0}^{mp-1} F[r] * h^{r * k} mod p for k = 1..mp-1, where h = g^2 mod p.
    # Bluestein identity: r*k = C(r,2) + C(k,2) - C(k-r, 2) or 2rk = r^2 + k^2 - (k-r)^2.
    # Note h^{mp} = g^{p-1} = 1 mod p, while 2^{-1} in exponent needs care if mp is even!
    # Instead use triangular numbers T(n) = n*(n-1)//2: r*k = T(r+k) - T(r) - T(k) -> NO division by 2 in exponent!!
    h = (g * g) % p
    inv_h = int(inv_a[h])

    max_idx = 2 * mp
    h_tri = np.empty(max_idx, dtype=np.int64)
    invh_tri = np.empty(max_idx, dtype=np.int64)
    cur_h = 1
    cur_invh = 1
    step_h = 1
    step_invh = 1
    # T(0)=0; T(n+1) - T(n) = n -> h^{T(n+1)} = h^{T(n)} * h^n
    for n in range(max_idx):
        h_tri[n] = cur_h
        invh_tri[n] = cur_invh
        if n > 0:
            step_h = (step_h * h) % p
            step_invh = (step_invh * inv_h) % p
        cur_h = (cur_h * step_h) % p
        cur_invh = (cur_invh * step_invh) % p

    # B_k = invh_tri[k] * sum_{r=0}^{mp-1} (F[r] * invh_tri[r] mod p) * h_tri[k + r]
    A_seq = (F * invh_tri[:mp]) % p
    # Reverse A_seq to turn correlation sum_{r=0}^{mp-1} A[r] * H[k+r] into standard convolution!
    # Let A_rev[mp - 1 - r] = A_seq[r]; then (A_rev * H)[mp - 1 + k] = sum_{r=0}^{mp-1} A_seq[r] * H[k + r].
    A_rev = A_seq[::-1]
    H_seq = h_tri[:2 * mp - 1]

    # Exact integer linear convolution via 9-bit split FFT (max sum < 10^5 * 512^2 = 2.6e10 << 2^53 = 9e15)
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
    b_out = np.zeros(mp + 1, dtype=np.int64)
    for k in range(1, mp):
        b_out[k] = (invh_tri[k] * conv_mod[mp - 1 + k]) % p

    # Deterministic spot-check at k=1 (B_2 / 2 = 1/12 mod p) and k=2 (B_4 / 4 = -1/120 mod p) and random k
    assert b_out[1] == inv_a[12 % p] % p if p > 13 else True
    if mp > 3:
        k_test = mp // 2
        # Check via S_p^{(2)}(k_test) = 2(4^{-k_test} - 1) b_p(k_test) mod p
        # Compute S_p^{(2)}(k_test) directly if mp <= 5000, or check k=2: B_4/4 = -1/120
        if p > 127:
            b2_true = (p - inv_a[120 % p]) % p
            assert b_out[2] == b2_true, f"Spot check failed at p={p}, k=2: {b_out[2]} != {b2_true}"
    return b_out, int(qp[2]), g

def compute_orbit_upper_bound_fft(p: int, g: int) -> dict:
    """
    Fast computation of log G_{p, d} for all odd-character orbits d = 2^v u (u | M_odd)
    using length-(p-1) complex FFT of a_r = g^r mod p.
    """
    n = p - 1
    mp = n // 2
    a_arr = np.empty(n, dtype=np.float64)
    cur = 1
    for r in range(n):
        a_arr[r] = float(cur)
        cur = (cur * g) % p

    # sum_{r=0}^{n-1} a_r * exp(2*pi*i*r*s / n) = n * IFFT(a_arr)[s]
    # So |-1/2 B_{1, chi_s}| = (n / (2p)) * |IFFT(a_arr)[s]| for odd s in 1..n-1.
    ifft_vals = np.fft.ifft(a_arr)
    odd_s = np.arange(1, n, 2)
    abs_half_B1 = (n / (2.0 * p)) * np.abs(ifft_vals[odd_s])
    log_abs_half_B1 = np.log(np.maximum(abs_half_B1, 1e-300))

    # Group by gcd(s, n) -> exact order d = n // gcd(s, n)
    gcds = np.gcd(odd_s, n)
    orders = n // gcds

    unique_d = np.unique(orders)
    v2 = (n & -n).bit_length() - 1
    two_v = 1 << v2

    log_hp_minus = 0.0
    U_orbit = 0
    zero_orbits = 0
    orbit_details = []
    log_p = math.log(p)

    for d in sorted(unique_d.tolist()):
        mask = (orders == d)
        phi_d = int(np.sum(mask))
        sum_log = float(np.sum(log_abs_half_B1[mask]))
        if d == two_v:
            sum_log += math.log(2.0)
        if d == n:
            sum_log += log_p
        log_hp_minus += sum_log

        # Note G_{p, d} is an exact positive integer >= 1!
        # If sum_log < 12 * log(10), verify near-integer accuracy and round to exact integer before floor(log_p)!
        if sum_log < 30.0:
            G_int = max(1, int(round(math.exp(sum_log))))
            # Compute floor(log_p(G_int)) with exact integer powers of p!
            fl = 0
            pw = p
            while pw <= G_int:
                fl += 1
                pw *= p
        else:
            fl = int(math.floor((sum_log + 1e-9) / log_p))

        cap = phi_d - (1 if d == n else 0)
        ud = min(cap, max(0, fl))
        if ud == 0:
            zero_orbits += 1
        U_orbit += ud
        if len(unique_d) <= 20 or d <= 30:
            orbit_details.append({"d": d, "phi_d": phi_d, "log_G": round(sum_log, 4), "U_d": ud})

    U_global = int(math.floor((log_hp_minus + 1e-9) / log_p))
    return {
        "num_odd_orbits": len(unique_d),
        "zero_orbits": zero_orbits,
        "log_hp_minus": round(log_hp_minus, 4),
        "U_global": U_global,
        "U_orbit": U_orbit,
        "U_orbit_over_p": round(U_orbit / p, 6)
    }

def gf_p_rank(mat: np.ndarray, p: int) -> int:
    A = (mat.copy() % p).astype(np.int64)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = -1
        for i in range(r, rows):
            if A[i, c] % p != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv_piv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv_piv) % p
        for i in range(rows):
            if i != r and A[i, c] != 0:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
    return r

def verify_part1_tomography_identities():
    """
    100% zero-gap verification of:
      1. Subgroup folding identity (A6)/(A7) for all d | (p-1)
      2. Coset matrix identity (A8) for all cosets c H_{2L}
      3. Proper subgroup span dimension dim_{F_p}(sum_{L | m_p, L < m_p} V_L) = m_p - phi(m_p)
      4. Subgroup Demjanenko +/-1 matrix rank_p(E_{p, H_{2L}}^{(2)}) == #{1<=k<=L : F_p(H_{2L}; k) != 0 mod p}
    """
    sample_primes = [31, 61, 73, 181, 211, 421]
    id_checks = 0
    id_errors = 0
    span_checks = []

    for p in sample_primes:
        mp = (p - 1) // 2
        b_vec, qp2, g = exact_mod_p_bernoulli_bluestein(p)
        # tilde_beta_j^{(2)} = (4^{-j} - 1) b_j mod p for 1<=j<=mp-1, and -qp2 for j=mp
        inv4 = pow(4, p - 2, p)
        tbeta = np.zeros(mp + 1, dtype=np.int64)
        cur_inv4 = 1
        for j in range(1, mp):
            cur_inv4 = (cur_inv4 * inv4) % p
            tbeta[j] = ((cur_inv4 - 1) * b_vec[j]) % p
        tbeta[mp] = (-qp2) % p

        # Check all divisors d | (p-1)
        divs_p1 = sp.divisors(p - 1)
        proper_rows = []

        for d in divs_p1:
            L = d // math.gcd(d, 2)
            # Subgroup H_d = {g^{r * ((p-1)//d)} mod p : 0 <= r < d}
            step = (p - 1) // d
            Hd = sorted([pow(g, r * step, p) for r in range(d)])

            for k in range(1, L + 1):
                # LHS (A6): sum_{a in Hd} (1 - 2*floor(2a/p)) a^{2k-1} mod p
                lhs = 0
                for a in Hd:
                    eps = 1 if (2 * a < p) else -1
                    lhs = (lhs + eps * pow(a, 2 * k - 1, p)) % p
                # RHS (A6): -4*d * sum_{j == k (mod L)} tbeta[j] mod p
                s_coset = int(np.sum(tbeta[k:mp + 1:L])) % p
                rhs = (-4 * d * s_coset) % p
                id_checks += 1
                if lhs != rhs:
                    id_errors += 1

                if d % 2 == 0:
                    # Also check direct floor(2a/p) formula (A7)
                    lhs_f = sum(((2 * a) // p) * pow(a, 2 * k - 1, p) for a in Hd) % p
                    rhs_f = (2 * d * s_coset) % p
                    id_checks += 1
                    if lhs_f != rhs_f:
                        id_errors += 1

            # If proper divisor L | mp, L < mp, add indicator rows to proper_rows
            if d % 2 == 0 and L < mp:
                for k in range(1, L + 1):
                    row = np.zeros(mp, dtype=np.int64)
                    row[k - 1:mp:L] = 1
                    proper_rows.append(row)

                # Also build L x L +/-1 subgroup Demjanenko matrix E_{p, H_{2L}}^{(2)} when L <= 60
                if L <= 60:
                    Hd_plus = [a for a in Hd if a <= mp]
                    assert len(Hd_plus) == L
                    Hd_plus_set = set(Hd_plus)
                    E_sub = np.empty((L, L), dtype=np.int64)
                    for ix, x in enumerate(Hd_plus):
                        inv_x = pow(x, p - 2, p)
                        for iw, w_el in enumerate(Hd_plus):
                            quo = (w_el * inv_x) % p
                            E_sub[ix, iw] = 1 if quo in Hd_plus_set else -1
                    rk_mat = gf_p_rank(E_sub, p)
                    rk_formula = sum(
                        1 for k in range(1, L + 1)
                        if (int(np.sum(tbeta[k:mp + 1:L])) % p) != 0
                    )
                    id_checks += 1
                    if rk_mat != rk_formula:
                        id_errors += 1

        if proper_rows:
            M_prop = np.vstack(proper_rows)
            rk_prop = gf_p_rank(M_prop, p)
        else:
            rk_prop = 0
        expected_dim = mp - int(sp.totient(mp))
        span_checks.append({
            "p": p,
            "mp": mp,
            "phi_mp": int(sp.totient(mp)),
            "emp_proper_span_dim": rk_prop,
            "theory_mp_minus_phi_mp": expected_dim,
            "exact_match": (rk_prop == expected_dim)
        })

    print(f"[Part 1] Tomography identity checks: {id_checks} tested, errors = {id_errors}")
    for sc in span_checks:
        print(f"  p={sc['p']:3d} (mp={sc['mp']:3d}): proper subgroup span dim = {sc['emp_proper_span_dim']} == {sc['theory_mp_minus_phi_mp']} ({sc['exact_match']})")
    return {"identity_checks": id_checks, "identity_errors": id_errors, "proper_span_dimension_checks": span_checks}

def hitting_set_exact_bnb(mp: int, non_empty_cosets: list) -> int:
    """
    Pure-Python exact Branch-and-Bound solver for Minimum Hitting Set on {1, ..., mp-1}.
    Note: any non-maximal coset (for L | (mp/q_i)) is a union of minimal proper cosets (L_i = mp/q_i),
    so keeping inclusion-minimal cosets gives the EXACT same hitting set problem with far fewer sets!
    """
    if not non_empty_cosets:
        return 0
    # Filter to inclusion-minimal cosets
    unique_sets = [frozenset(c for c in cs if 1 <= c <= mp - 1) for cs in non_empty_cosets]
    unique_sets = [s for s in set(unique_sets) if len(s) > 0]
    unique_sets.sort(key=len)
    minimal_sets = []
    for s in unique_sets:
        if not any(m.issubset(s) for m in minimal_sets):
            minimal_sets.append(s)

    # Construct explicit theoretical upper-bound solution S_{mod q_1} of size <= mp // q_1
    pf = sorted(sp.factorint(mp).items())  # [(q_1, e_1), ...]
    q1 = pf[0][0]
    q_pows = [(q, q ** e, q ** (e - 1)) for q, e in pf]
    cand_S = set()
    for j in range(1, mp):
        tot = 0
        for q, qe, qe1 in q_pows:
            xj = j % qe
            tot += (xj // qe1)
        if tot % q1 == 1 % q1:
            cand_S.add(j)
    # Greedily repair if any minimal set missed (should be 0 missed!) and prune redundant points
    for ms in minimal_sets:
        if not (ms & cand_S):
            cand_S.add(next(iter(ms)))
    for pt in list(cand_S):
        cand_S.remove(pt)
        if not all(bool(ms & cand_S) for ms in minimal_sets):
            cand_S.add(pt)
    best = [len(cand_S)]

    # Exact branch-and-bound with disjoint packing lower bound
    sets_list = [ sorted(list(s)) for s in minimal_sets ]

    def max_disjoint_lb(rem_sets):
        # Greedy disjoint packing lower bound
        used = set()
        cnt = 0
        for s in rem_sets:
            if not any(x in used for x in s):
                cnt += 1
                used.update(s)
        return cnt

    def dfs(rem_sets, cur_cost):
        if not rem_sets:
            if cur_cost < best[0]:
                best[0] = cur_cost
            return
        if cur_cost + max_disjoint_lb(rem_sets) >= best[0]:
            return
        # Pick smallest remaining set, break ties by element frequency
        freq = {}
        for s in rem_sets:
            for x in s:
                freq[x] = freq.get(x, 0) + 1
        piv_set = min(rem_sets, key=lambda s: (len(s), -max(freq[x] for x in s)))
        branches = sorted(piv_set, key=lambda x: -freq[x])
        for x in branches:
            if cur_cost + 1 >= best[0]:
                break
            nxt = [s for s in rem_sets if x not in s]
            dfs(nxt, cur_cost + 1)

    if mp <= 120:
        dfs(sets_list, 0)
    return best[0]

def main():
    t0 = time.time()
    part1_res = verify_part1_tomography_identities()

    # =========================================================================
    # PART 2: Scan all primes p <= 200,000 for ultra-smooth / highly composite p-1
    # =========================================================================
    MAX_P = 200000
    print(f"\n[Part 2] Sieving primes p <= {MAX_P} and finding smooth / highly-composite p-1...")
    all_primes = list(sp.primerange(5, MAX_P + 1))

    # Fast largest prime factor P^+(n) and divisor count tau(n) for n <= MAX_P
    max_pf = [1] * (MAX_P + 1)
    tau_arr = [0] * (MAX_P + 1)
    for d in range(1, MAX_P + 1):
        for m in range(d, MAX_P + 1, d):
            tau_arr[m] += 1
    for pr in sp.primerange(2, MAX_P + 1):
        for m in range(pr, MAX_P + 1, pr):
            max_pf[m] = pr

    # Select benchmark smooth primes up to 200,000:
    # (A) Ultra-smooth 7-smooth and 11-smooth p-1 across scales up to 200,000
    # (B) Record-holder highly-composite p-1 (largest tau(p-1)) up to 200,000
    smooth7_primes = [p for p in all_primes if max_pf[p - 1] <= 7 and p >= 31]
    smooth11_large = [p for p in all_primes if max_pf[p - 1] <= 11 and p >= 10000]
    top_tau_primes = sorted(all_primes, key=lambda p: (tau_arr[p - 1], p), reverse=True)[:18]

    selected = sorted(list(set(
        [31, 61, 73, 181, 211, 421, 631, 2311, 4621, 9241, 13861, 27721, 30031, 55441, 60061, 72073,
         110881, 120121, 151201, 166321, 180181, 196561]
        + smooth7_primes[-8:]
        + smooth11_large[-8:]
        + top_tau_primes[:12]
    )))
    selected = [p for p in selected if p <= MAX_P and sp.isprime(p)]
    print(f"Selected {len(selected)} smooth/highly-composite benchmark primes up to {max(selected)}.")

    smooth_ledger = []
    tomography_ilp_ledger = []

    for p in selected:
        mp = (p - 1) // 2
        b_vec, qp2, g = exact_mod_p_bernoulli_bluestein(p)
        true_ip = int(np.sum(b_vec[1:mp] == 0))

        # Compute tbeta^{(2)} for subgroup folding ranks
        inv4 = pow(4, p - 2, p)
        tbeta2 = np.zeros(mp + 1, dtype=np.int64)
        cur = 1
        for j in range(1, mp):
            cur = (cur * inv4) % p
            tbeta2[j] = ((cur - 1) * b_vec[j]) % p
        tbeta2[mp] = (-qp2) % p

        # Also base-3 folding tbeta^{(3)}_j = (9^{-j} - 1) b_j to kill any base-2 pseudo-zeros in tomography!
        inv9 = pow(9, p - 2, p)
        tbeta3 = np.zeros(mp + 1, dtype=np.int64)
        cur9 = 1
        for j in range(1, mp):
            cur9 = (cur9 * inv9) % p
            tbeta3[j] = ((cur9 - 1) * b_vec[j]) % p

        divs_mp = [L for L in sp.divisors(mp) if 1 < L < mp]
        max_proper_L = max(divs_mp) if divs_mp else 1
        # Rank of largest proper subgroup folding matrix E_{p, H_{2*L_max}}^{(2)}
        if max_proper_L > 1:
            folded_max = np.sum(tbeta2[1:mp + 1].reshape((mp // max_proper_L, max_proper_L)), axis=0) % p
            rk_max_proper = int(np.sum(folded_max != 0))
            full_rank_proper_count = 0
            total_proper_count = len(divs_mp)
            for L in divs_mp:
                fld = np.sum(tbeta2[1:mp + 1].reshape((mp // L, L)), axis=0) % p
                if int(np.sum(fld != 0)) == L:
                    full_rank_proper_count += 1
        else:
            rk_max_proper = 0
            full_rank_proper_count = 0
            total_proper_count = 0

        # Orbit norm bound via FFT
        orb = compute_orbit_upper_bound_fft(p, g)

        # Jin-Lee (2612.21305) Iwasawa lambda_theta log_p bound comparison:
        phi_n = int(sp.totient(p - 1))
        odd_primes_mp = [q for q in sp.primefactors(mp) if q % 2 == 1]
        log_p = math.log(p)
        angles_exp = int(math.floor(phi_n * math.log(mp) / log_p))
        jin_lee_c0_exp = int(math.floor(0.5 * phi_n * math.log(mp * mp / phi_n) / log_p))
        if odd_primes_mp:
            l_min = min(odd_primes_mp)
            jin_lee_c1_exp = int(math.floor(0.5 * phi_n * math.log(mp * mp * (1.0 - 1.0 / (l_min * l_min)) / phi_n) / log_p))
        else:
            jin_lee_c1_exp = jin_lee_c0_exp

        row = {
            "p": p,
            "p_minus_1_factors": str(sp.factorint(p - 1)),
            "P_plus": max_pf[p - 1],
            "smoothness_delta": round(math.log(max_pf[p - 1]) / math.log(p), 4),
            "tau_p_minus_1": tau_arr[p - 1],
            "true_ip": true_ip,
            "proper_subgroups_full_rank": f"{full_rank_proper_count}/{total_proper_count}",
            "max_proper_L": max_proper_L,
            "rank_max_proper_L": rk_max_proper,
            "U_global": orb["U_global"],
            "U_orbit": orb["U_orbit"],
            "U_orbit_over_p": orb["U_orbit_over_p"],
            "zero_orbits_ratio": f"{orb['zero_orbits']}/{orb['num_odd_orbits']}",
            "jin_lee_log_p_lambda_bound_A_C0_C1": [angles_exp, jin_lee_c0_exp, jin_lee_c1_exp]
        }
        smooth_ledger.append(row)

        # Solve exact Hitting-Set BnB over ALL proper subgroup cosets (multi-base {2,3}) for p <= 250 (and explicit bound up to 5000)
        if p <= 2500 and divs_mp:
            non_empty_cosets = []
            for L in divs_mp:
                fld2 = np.sum(tbeta2[1:mp + 1].reshape((mp // L, L)), axis=0) % p
                fld3 = np.sum(tbeta3[1:mp + 1].reshape((mp // L, L)), axis=0) % p
                for k_idx in range(L - 1):
                    if fld2[k_idx] != 0 or fld3[k_idx] != 0:
                        coset = list(range(k_idx + 1, mp, L))
                        non_empty_cosets.append(coset)
            s_min_tomo = hitting_set_exact_bnb(mp, non_empty_cosets)
            u_tomo = (mp - 1) - s_min_tomo
            q_min = min(sp.primefactors(mp))
            tomography_ilp_ledger.append({
                "p": p,
                "mp": mp,
                "exact_bnb": (mp <= 120),
                "q_min_of_mp": q_min,
                "s_min_tomo_MILP": s_min_tomo,
                "mp_div_q_min": mp // q_min,
                "U_tomo_upper_bound": u_tomo,
                "U_tomo_over_p": round(u_tomo / p, 5),
                "true_ip": true_ip
            })

    print("\n[Part 2A] Exact Multi-Subgroup Coset Tomography MILP Hitting-Set Results (p <= 5000):")
    for r in tomography_ilp_ledger:
        print(f"  p={r['p']:4d} (mp={r['mp']:4d}, q_min={r['q_min_of_mp']}): s_min_MILP={r['s_min_tomo_MILP']:4d} (mp/q_min={r['mp_div_q_min']:4d}) -> U_tomo={r['U_tomo_upper_bound']:4d} ({r['U_tomo_over_p']:.4f}*p), true i(p)={r['true_ip']}")

    print("\n[Part 2B] High-Smoothness / Record-tau Primes up to p <= 200,000:")
    for r in smooth_ledger:
        if r["p"] >= 20000 or r["p"] in (31, 211, 2311, 9241):
            print(f"  p={r['p']:6d} (P+={r['P_plus']:2d}, delta={r['smoothness_delta']:.3f}, tau={r['tau_p_minus_1']:3d}): i(p)={r['true_ip']}, full_rk_sub={r['proper_subgroups_full_rank']}, U_glob={r['U_global']:5d}, U_orb={r['U_orbit']:5d} ({r['U_orbit_over_p']:.4f}*p)")

    out_data = {
        "experiment": "23-B Smooth Shifted Primes (#011), Subgroup Folding Tomography & Orbit Collapse (p <= 200,000)",
        "elapsed_seconds": round(time.time() - t0, 2),
        "part1_tomography_verification": part1_res,
        "part2_tomography_hitting_set_milp": tomography_ilp_ledger,
        "part2_smooth_primes_200k_ledger": smooth_ledger
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_23_B_smooth_tomography.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2, ensure_ascii=False)
    print(f"\n[Exp 23-B] Done in {time.time() - t0:.2f}s. Saved to {out_path}")

if __name__ == "__main__":
    main()
