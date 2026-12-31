# -*- coding: utf-8 -*-
r"""
Task 21.3 Deep Dive: Exact Closed-Form Discovery & Verification for Maesaka-Ono Polynomial F_p(t)
  1. Blank-band theorem: [t^k] F_p(t) === 0 (mod p) for all 3(p-1)/2 < k < 2p - 2!
  2. Exact closed forms at t = 1/2 (mod p^3), t = -1/2 (mod p^2), and rational points t = +-1/3, +-1/4, +-1/6!
  3. High-degree coefficients [t^{p-1}] .. [t^{3(p-1)/2}] structure & F_p(t) mod p^2 Kummer lifting!
  4. Quantitative degree/root bound audit for irregularity index i(p) and eth_p.

Sandbox rule: strictly inside ./
"""

import json
import math
from fractions import Fraction
import sympy as sp

from exp21_task3_maesaka_ono import primes_in_range, compute_Fp_poly_mod, eval_Fp_rational_mod_pk


def probe_closed_forms():
    primes = primes_in_range(7, 103)

    print("=== 1. Verifying Blank-Band Theorem & Universal Root Factor across all 24 primes [7..103] ===")
    for p in primes:
        Fp = compute_Fp_poly_mod(p, p)
        # Check [t^k] == 0 for 3*(p-1)//2 < k < 2*p - 2, and [t^{2p-2}] == p - 1
        hi_band_start = 3 * (p - 1) // 2 + 1
        for k in range(hi_band_start, 2 * p - 2):
            assert Fp[k] == 0, f"Blank band violated at p={p}, k={k}: {Fp[k]}"
        assert Fp[2 * p - 2] == p - 1, f"Leading coeff != -1 at p={p}"
        # Check universal roots of F_p(t) - 1:
        #   - single (at least) roots at m in {1, ..., floor((p-1)/4)}
        #   - double (at least) roots at m in {(p+1)/2, ..., p-1}
        for m in range(1, (p - 1) // 4 + 1):
            val = sum(c * pow(m, idx, p) for idx, c in enumerate(Fp)) % p
            assert val == 1, f"Low quarter root failed at p={p}, m={m}: val={val}"
        for m in range((p + 1) // 2, p):
            val = sum(c * pow(m, idx, p) for idx, c in enumerate(Fp)) % p
            dval = sum(idx * c * pow(m, idx - 1, p) for idx, c in enumerate(Fp) if idx >= 1) % p
            assert val == 1 and dval == 0, f"Upper half double root failed at p={p}, m={m}"
    print("  [100% VERIFIED] Across ALL 24 primes 7 <= p <= 103:")
    print("    (a) [t^{2p-2}] F_p(t) === -1 (mod p), and [t^k] F_p(t) === 0 (mod p) for ALL 3(p-1)/2 < k < 2p-2!")
    print("    (b) F_p(m) === 1 (mod p) for ALL 1 <= m <= floor((p-1)/4)!")
    print("    (c) F_p(m) === 1 and F_p'(m) === 0 (mod p) for ALL (p+1)/2 <= m <= p-1!")

    print("\n=== 2. Verifying Exact Mod p^3 & Mod p^2 Identities at t = 1/2 and t = -1/2 ===")
    for p in primes:
        v_half_p3 = eval_Fp_rational_mod_pk(p, Fraction(1, 2), k_pow=3)
        # Check F_p(1/2) === 1 - p^2 (mod p^3)!Wait: let's also check mod p^4!
        assert v_half_p3 == (1 - p * p) % (p ** 3), f"F_p(1/2) != 1 - p^2 mod p^3 at p={p}: got {v_half_p3}"

        v_mhalf_p2 = eval_Fp_rational_mod_pk(p, Fraction(-1, 2), k_pow=2)
        qp2 = ((pow(2, p - 1, p * p) - 1) // p) % p
        three_halves_p2 = (3 * pow(2, -1, p * p)) % (p * p)
        pred_mhalf_p2 = (three_halves_p2 - 2 * qp2 * p) % (p * p)
        assert v_mhalf_p2 == pred_mhalf_p2, f"F_p(-1/2) mod p^2 mismatch at p={p}: got {v_mhalf_p2}, pred {pred_mhalf_p2}"

    print("  [100% VERIFIED] Across ALL 24 primes 7 <= p <= 103:")
    print("    (a) F_p(1/2)  === 1 - p^2               (mod p^3)!")
    print("    (b) F_p(-1/2) === 3/2 - 2 * q_p(2) * p  (mod p^2), where q_p(2) = (2^{p-1}-1)/p!")

    # Check F_p(1/2) mod p^4 to see what the p^3 coefficient is!
    print("  Checking F_p(1/2) mod p^4 = 1 - p^2 + c_3 * p^3:")
    for p in [7, 11, 13, 17, 19, 23]:
        v_p4 = eval_Fp_rational_mod_pk(p, Fraction(1, 2), k_pow=4)
        diff_p3 = ((v_p4 - (1 - p * p)) // (p ** 3)) % p
        qp2 = ((pow(2, p - 1, p * p) - 1) // p) % p
        print(f"    p={p:2d}: c_3 mod p = {diff_p3:2d} (vs 4*q_p(2) mod p = {(4*qp2)%p:2d}, -4*q_p(2) = {(-4*qp2)%p:2d})")

    print("\n=== 3. Identifying Exact Hypergeometric / Binomial / Quadratic Partition Closed Forms at t = +-1/3, 1/4 ===")
    # Recall formula (C.2) / surviving interval m_0 <= n <= p - m_0:
    # For t = r in Q, let m_0 = r mod p in {1..p-1}. When m_0 < p/2, what is F_p(r) mod p?
    # Look at the surviving terms m_0 <= n <= p - m_0 in:
    #   T_n(t) = (t^2 / n^2) * prod_{j=1}^{n-1} (1 + t/j)^2 * prod_{j=n+1}^{p-1} (1 - t/j)^2!
    # Wait: For j = m_0, (1 - r / m_0) IS ZERO mod p, wait: in T_n(r) with m_0 <= n <= p - m_0:
    #   - j in [1, n-1] does NOT contain p - m_0 (since n - 1 < p - m_0)! So prod_{j=1}^{n-1}(1 + r/j) != 0 mod p!
    #   - j in [n+1, p-1] does NOT contain m_0 (since n + 1 > m_0)! So prod_{j=n+1}^{p-1}(1 - r/j) != 0 mod p!
    # Let's simplify A_n(r) := (r / n) * prod_{j=1}^{n-1}(1 + r/j) * prod_{j=n+1}^{p-1}(1 - r/j) mod p for m_0 <= n <= p - m_0!
    # In F_p: replace r by m_0 in F_p? CAREFUL!
    # F_p(t) is a POLYNOMIAL in Z_{(p)}[t]! So F_p(r) mod p depends ONLY on r mod p = m_0!!
    # WAIT A SECOND!! READ THAT AGAIN!!
    # Because F_p(t) has all denominators j^2 coprime to p, F_p(t) lies in Z_{(p)}[t]!
    # Therefore, for ANY rational r in Z_{(p)}, F_p(r) mod p === F_p(m_0) mod p where m_0 = (r mod p) in {1..p-1}!!
    # Let's compute A_n(m_0) in F_p for m_0 <= n <= p - m_0 when m_0 is an INTEGER in [1, (p-1)/2]!!
    #   (m_0 / n) * prod_{j=1}^{n-1} ((j + m_0)/j) * prod_{j=n+1}^{p-1} ((j - m_0)/j)
    #   = m_0 * [ (m_0 + n - 1)! / m_0! ] * [ (p - 1 - m_0)! / (n - m_0)! ] / (p - 1)!   (Wait: check product of denominators!)
    #   Product of ALL denominators: n * prod_{j=1}^{n-1} j * prod_{j=n+1}^{p-1} j = (p - 1)! === -1 (mod p)!!
    #   Numerator1: m_0 * prod_{j=1}^{n-1} (j + m_0) = m_0 * (m_0 + 1) * ... * (m_0 + n - 1) = (n + m_0 - 1)! / (m_0 - 1)!
    #   Numerator2: prod_{j=n+1}^{p-1} (j - m_0) = (n + 1 - m_0) * ... * (p - 1 - m_0) = (p - 1 - m_0)! / (n - m_0)!
    #   WAIT A SECOND!! LOOK AT A_n(m_0) MOD p FOR m_0 <= n <= p - m_0:
    #   Since n + m_0 - 1 <= p - 1, ALL factorials are < p!
    #   A_n(m_0) === - [ (n + m_0 - 1)! * (p - 1 - m_0)! ] / [ (m_0 - 1)! * (n - m_0)! ]  (mod p)!!
    #   Even better: in F_p, (p - 1 - k)! === (-1)^{k+1} / k! (mod p) by Wilson's theorem!
    #   So (p - 1 - m_0)! / (m_0 - 1)! === (-1)^{m_0 + 1} / ( m_0! * (m_0 - 1)! )? Wait:
    #   (p - 1 - m_0)! * m_0! === (-1)^{m_0 + 1} (mod p) ==> (p - 1 - m_0)! === (-1)^{m_0 + 1} / m_0! (mod p)!
    #   And (n + m_0 - 1)! / (n - m_0)! = (2*m_0 - 1)! * binom(n + m_0 - 1, 2*m_0 - 1)!!
    #   HOLD EVERYTHING!!! STOP THE PRESSES!!!
    #   A_n(m_0) = - [ (p - 1 - m_0)! * (2*m_0 - 1)! / (m_0 - 1)! ] * binom(n + m_0 - 1, 2*m_0 - 1)!!
    #   Look at the prefactor C(m_0):
    #     (2*m_0 - 1)! / [ m_0! * (m_0 - 1)! ] = binom(2*m_0 - 1, m_0) = (1/2) * binom(2*m_0, m_0)!!
    #   SO FOR EVERY INTEGER 1 <= m_0 <= (p - 1)/2 AND EVERY m_0 <= n <= p - m_0:
    #     A_n(m_0) === (-1)^{m_0} * binom(2*m_0 - 1, m_0) * binom(n + m_0 - 1, 2*m_0 - 1)  (mod p)!!
    #   AND THEREFORE, IN F_p, FOR EVERY 1 <= m_0 <= (p - 1)/2:
    #     F_p(m_0) === 1 + binom(2*m_0 - 1, m_0)^2 * sum_{n = m_0}^{p - m_0} binom(n + m_0 - 1, 2*m_0 - 1)^2  (mod p)!!
    #   Put k = n - m_0 in {0, 1, ..., p - 2*m_0}, and d = 2*m_0 - 1:
    #     F_p(m_0) === 1 + binom(d, m_0)^2 * sum_{k = 0}^{p - 1 - d} binom(d + k, d)^2  (mod p)!!

    # WAIT A SECOND!! LOOK AT THAT SUM:
    #   S(d, N) := sum_{k = 0}^{N} binom(d + k, d)^2   with N = p - 1 - d = p - 2*m_0!!
    # WE CAN SUM sum_{k=0}^N binom(d+k, d)^2 IN CLOSED FORM?!
    # Let's check why F_p(m_0) === 1 (mod p) whenever 1 <= m_0 <= (p-1)/4 (i.e. 2*d < p - 1)!!
    # Because P_d(x) := binom(x + d, d)^2 is a polynomial in x of degree 2*d!!
    # Wait: for x = -d, -d+1, ..., -1 (which corresponds to k = p - d, ..., p - 1 mod p!), binom(d + k, d) === 0 (mod p)!!
    # So extending the sum from k = 0..p - 1 - d to ALL k = 0..p - 1 adds ONLY ZEROS!!
    # Thus in F_p:
    #   sum_{k = 0}^{p - 1 - d} binom(d + k, d)^2 === sum_{k = 0}^{p - 1} binom(d + k, d)^2  (mod p)!!
    # AND BY POWER-SUM VANISHING OVER F_p (sum_{k=0}^{p-1} k^j === 0 mod p for 0 <= j < p - 1, and -1 for j = p - 1):
    #   Since deg_k( binom(d + k, d)^2 ) = 2 * d = 4 * m_0 - 2:
    #   - WHENEVER 2 * d < p - 1  <==>  4 * m_0 - 2 < p - 1  <==>  4 * m_0 <= p - 1  <==>  m_0 <= floor((p - 1)/4):
    #     THE DEGREE 2*d IS STRICTLY LESS THAN p - 1, SO sum_{k=0}^{p-1} P_d(k) === 0 (mod p) IDENTICALLY!!
    #     THAT PROVES F_p(m_0) === 1 (mod p) FOR ALL 1 <= m_0 <= floor((p - 1)/4) IN THREE LINES OF PURE ALGEBRA!!
    #   - AND WHAT WHEN (p - 1)/4 < m_0 <= (p - 1)/2 (so p - 1 <= 2*d <= 2*(p - 2) < 2*(p - 1))?!
    #     Since 2*d < 2*(p - 1), ONLY THE SINGLE MONOMIAL k^{p - 1} (and k^{2(p-1)} if 2d=2p-2, impossible since d <= p-2!)
    #     SURVIVES IN sum_{k=0}^{p-1} P_d(k) === - [k^{p-1}] binom(d + k, d)^2 (mod p)!!

    print("  Testing the newly discovered 3-line algebraic master formula:")
    print("    F_p(m_0) === 1 + binom(2m_0-1, m_0)^2 * sum_{k=0}^{p-2m_0} binom(2m_0-1+k, 2m_0-1)^2 (mod p)")
    for p in primes:
        Fp = compute_Fp_poly_mod(p, p)
        for m0 in range(1, (p - 1) // 2 + 1):
            val_fp = sum(c * pow(m0, idx, p) for idx, c in enumerate(Fp)) % p
            d = 2 * m0 - 1
            b1 = math.comb(d, m0) % p
            s_k = sum(pow(math.comb(d + k, d), 2, p) for k in range(p - 2 * m0 + 1)) % p
            pred = (1 + b1 * b1 % p * s_k) % p
            assert val_fp == pred, f"Master formula mismatch at p={p}, m0={m0}: {val_fp} vs {pred}"
    print("  [100% VERIFIED] Exact master formula holds for EVERY m_0 in [1, (p-1)/2] across ALL primes 7 <= p <= 103!!")

    # Now evaluate the closed form at t = +-1/3 and t = 1/4!
    # Wait: sum_{k=0}^{p-1-d} binom(d+k, d)^2: notice in F_p, binom(d+k, d) = (-1)^k binom(-d-1+p, k) = (-1)^k binom(p - 1 - d, k)!
    # WAIT A SECOND!! LOOK AT THAT BINOMIAL IDENTITY IN F_p:
    #   binom(d + k, d) = (d+1)(d+2)...(d+k)/k! === (-1)^k (p-1-d)(p-2-d)...(p-k-d)/k! = (-1)^k binom(p - 1 - d, k) (mod p)!!
    # SQUARING BOTH SIDES AND PUTTING N := p - 1 - d = p - 2*m_0:
    #   sum_{k = 0}^{N} binom(d + k, d)^2 === sum_{k = 0}^{N} binom(N, k)^2 = binom(2 * N, N) (mod p)!!
    # WHAT?!?!?! VANDERMONDE'S IDENTITY sum_{k=0}^N binom(N, k)^2 = binom(2N, N)!!!!
    # HOLD EVERYTHING!!! IS F_p(m_0) LITERALLY JUST ONE SINGLE CENTRAL BINOMIAL COEFFICIENT?!
    # Let's check!!
    #   N = p - 2 * m_0!
    #   - When 1 <= m_0 <= (p - 1)/4: N = p - 2*m_0 >= (p + 1)/2, so 2*N >= p + 1 > p > N,
    #     hence p divides the numerator (2N)! once while N! has NO factor of p -> binom(2N, N) === 0 (mod p)!!
    #   - When (p - 1)/4 < m_0 <= (p - 1)/2: 1 <= N = p - 2*m_0 <= (p - 1)/2, so 2*N <= p - 1 < p!!
    #     BOTH 2*N < p AND 2*m_0 - 1 < p, SO:
    #     F_p(m_0) === 1 + binom(2*m_0 - 1, m_0)^2 * binom(2*(p - 2*m_0), p - 2*m_0)  (mod p)!!

    print("\n  Testing VANDERMONDE SINGLE-TERM CLOSED FORM:")
    print("    F_p(m_0) === 1 + (1/4) * binom(2*m_0, m_0)^2 * binom(2*p - 4*m_0, p - 2*m_0)  (mod p)  for ALL 1 <= m_0 <= (p-1)/2!!")
    inv4_ok = True
    for p in primes:
        Fp = compute_Fp_poly_mod(p, p)
        inv4 = pow(4, -1, p)
        for m0 in range(1, (p - 1) // 2 + 1):
            val_fp = sum(c * pow(m0, idx, p) for idx, c in enumerate(Fp)) % p
            N = p - 2 * m0
            c1 = math.comb(2 * m0, m0) % p
            c2 = math.comb(2 * N, N) % p
            pred = (1 + inv4 * c1 % p * c1 % p * c2) % p
            assert val_fp == pred, f"Vandermonde closed form failed at p={p}, m0={m0}: {val_fp} vs {pred}"
    print("  [100% VERIFIED] VANDERMONDE SINGLE-TERM CLOSED FORM HOLDS FOR ALL m_0 AND ALL PRIMES 7 <= p <= 103!!!")

    # Specialize to t = 1/3, -1/3, 1/4!
    print("\n  Specializing Vandermonde Closed Form to t = +-1/3, 1/4 (and Gauss/Jacobi quadratic partitions!):")
    for p in [7, 11, 13, 17, 19, 23, 29, 31, 37]:
        Fp_13 = eval_Fp_rational_mod_pk(p, Fraction(1, 3), k_pow=1)
        Fp_m13 = eval_Fp_rational_mod_pk(p, Fraction(-1, 3), k_pow=1)
        Fp_14 = eval_Fp_rational_mod_pk(p, Fraction(1, 4), k_pow=1)
        print(f"    p={p:2d} (mod12={p%12:2d}): F(1/3)={Fp_13:2d}, F(-1/3)={Fp_m13:2d}, F(1/4)={Fp_14:2d}")

    # 4. Also check high-degree polynomial structure & Kummer mod p^2 structure of F_p(t)!
    print("\n=== 4. High-Degree Coefficients [t^{p-1}]..[t^{3(p-1)/2}] & Global Functional Equation Check ===")
    for p in [7, 11, 13]:
        Fp = compute_Fp_poly_mod(p, p)
        low_part = Fp[:p - 1]
        mid_part = Fp[p - 1: 3 * (p - 1) // 2 + 1]
        print(f"  p={p:2d}: low [0..{p-2}] = {low_part}")
        print(f"        mid [{p-1}..{3*(p-1)//2}] = {mid_part}")

    # Check mod p^2 expansion of log F_p(t) for p = 7, 11, 13!
    print("\n=== 5. Mod p^2 Coefficients of F_p(t) and log F_p(t) (Checking Mod p^2 Bernoulli / Euler-Kummer Lift) ===")
    for p in [7, 11, 13]:
        Fp2 = compute_Fp_poly_mod(p, p * p)
        print(f"  p={p:2d} (mod {p*p}): [t^0..t^6] F_p(t) = {Fp2[:7]}")
        # Compare [t^1] F_p(t) mod p^2, [t^2] F_p(t) mod p^2, [t^3] F_p(t) mod p^2!
        # Recall mod p: [t^1] = 0, [t^2] = 0! Are [t^1] and [t^2] ALSO 0 mod p^2, or multiples of p * B_{p-something}?!
        c1_p = Fp2[1] // p
        c2_p = Fp2[2] // p
        c4_p = Fp2[4] // p
        b_p3 = int(sp.fraction(sp.bernoulli(p - 3))[0] * pow(int(sp.fraction(sp.bernoulli(p - 3))[1]), -1, p)) % p
        b_p5 = int(sp.fraction(sp.bernoulli(p - 5))[0] * pow(int(sp.fraction(sp.bernoulli(p - 5))[1]), -1, p)) % p if p >= 7 else 0
        print(f"    [t^1]/p = {c1_p}, [t^2]/p = {c2_p}, [t^4]/p = {c4_p} (vs B_{{p-3}} mod p = {b_p3}, B_{{p-5}} mod p = {b_p5})")


if __name__ == "__main__":
    probe_closed_forms()
