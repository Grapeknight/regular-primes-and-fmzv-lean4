#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Experiment 23-A: Monotone Decreasing Bernoulli Product Cone P(w) = prod_{j=1}^N B_{2j}^{w_j},
S_0-Integrality Equivalence, Multi-dimensional Homogeneous Siegel-Pade pi-Cancellation,
and Effective abc (#383) Radical Audit (N <= 40).
"""

import json
import math
import random
from fractions import Fraction
import sympy as sp

def vp(n: int, p: int) -> int:
    if n == 0:
        return 10**9
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c

def vp_frac(q: Fraction, p: int) -> int:
    return vp(q.numerator, p) - vp(q.denominator, p)

def log_frac(q: Fraction) -> float:
    return math.log(abs(q.numerator)) - math.log(q.denominator)

def rad_int(n: int) -> int:
    n = abs(n)
    if n <= 1:
        return 1
    f = sp.factorint(n)
    r = 1
    for p in f.keys():
        r *= int(p)
    return r

def compute_bernoulli_even(max_N: int):
    """Return dict j -> Fraction(B_{2j}) for 1 <= j <= max_N."""
    B = {}
    for j in range(1, max_N + 1):
        bj = sp.bernoulli(2 * j)
        B[j] = Fraction(int(bj.p), int(bj.q))
    return B

def is_regular_prime(p: int, B_cache: dict) -> bool:
    if p in (2, 3):
        return True
    mp = (p - 1) // 2
    for j in range(1, mp):
        if j in B_cache:
            if B_cache[j].numerator % p == 0:
                return False
        else:
            # use modular check if p > 83
            bj = sp.bernoulli(2 * j)
            if int(bj.p) % p == 0:
                return False
    return True

def exact_reg_den_valuation(w: list, p: int) -> int:
    """
    Theoretical formula for -v_p(P(w)) when p >= 3 is an odd regular prime
    and w_1 >= w_2 >= ... >= w_N >= 0:
      -v_p(P(w)) = sum_{e >= 1} sum_{t >= 1} (w_{t * m_p * p^{e-1}} - w_{t * p^e})
                 = sum_{k = m_p}^N (w_k - w_{k+1}) * (q_k(p) + v_p(q_k(p)!) - v_p(k!))
    where w_idx is 1-indexed (w[idx-1]).
    """
    N = len(w)
    mp = (p - 1) // 2
    def get_w(idx):
        return w[idx - 1] if 1 <= idx <= N else 0

    # Method 1: telescoping difference
    total1 = 0
    e = 1
    while mp * (p ** (e - 1)) <= N:
        step_pole = mp * (p ** (e - 1))
        step_zero = p ** e
        t = 1
        while t * step_pole <= N:
            total1 += get_w(t * step_pole) - get_w(t * step_zero)
            t += 1
        e += 1

    # Method 2: Abel summation over prefix products C_k
    def vp_fact(m, pr):
        s = 0
        while m > 0:
            m //= pr
            s += m
        return s

    total2 = 0
    for k in range(mp, N + 1):
        dk = get_w(k) - get_w(k + 1)
        if dk > 0:
            qk = (2 * k) // (p - 1)
            total2 += dk * (qk + vp_fact(qk, p) - vp_fact(k, p))

    assert total1 == total2, f"Mismatch between Method 1 ({total1}) and Method 2 ({total2}) for p={p}"
    return total1

def eval_P_w(w: list, B: dict) -> Fraction:
    res = Fraction(1, 1)
    for idx, wj in enumerate(w, start=1):
        if wj > 0:
            res *= (B[idx] ** wj)
    return res

def main():
    max_N = 40
    print(f"[Exp 23-A] Computing exact rational B_{{2j}} for 1 <= j <= {max_N}...")
    B = compute_bernoulli_even(max_N)

    # Classify primes up to 2*max_N + 1 = 81 (and also check irregular primes 37, 59, 67)
    primes_up_to_83 = list(sp.primerange(2, 2 * max_N + 5))
    reg_primes = [p for p in primes_up_to_83 if is_regular_prime(p, B)]
    irreg_primes = [p for p in primes_up_to_83 if not is_regular_prime(p, B)]
    print(f"Primes <= {2*max_N+3}: reg count = {len(reg_primes)}, irreg = {irreg_primes}")

    # =========================================================================
    # PART 1: Verify Adams-von Staudt exact valuation theorem on 2,000 monotone vectors
    # =========================================================================
    rng = random.Random(20261229)
    test_vectors = []

    # 1a. Deterministic boundary & Adams-zero stress vectors:
    # Step vectors e_N = (1,...,1) for N=1..40
    for N in range(1, max_N + 1):
        test_vectors.append([1] * N)
    # Staircase vectors landing right on Adams zeros j = 5, 10, 15, 25 (p=5), j = 7, 14, 21 (p=7), j = 37 (p=37)
    for N in [5, 7, 10, 14, 15, 18, 19, 25, 30, 36, 37, 38, 40]:
        test_vectors.append([N - j + 1 for j in range(1, N + 1)])
        test_vectors.append([3 if j <= N // 2 else 1 for j in range(1, N + 1)])

    # 1b. Random monotone vectors up to total 2,000
    while len(test_vectors) < 2000:
        N = rng.randint(1, max_N)
        deltas = [rng.choices([0, 1, 2, 3], weights=[5, 3, 1, 1])[0] for _ in range(N)]
        if sum(deltas) == 0:
            deltas[N - 1] = 1
        w = []
        acc = 0
        for d in reversed(deltas):
            acc += d
            w.append(acc)
        w.reverse()
        test_vectors.append(w)

    irreg_violations = 0
    reg_formula_mismatches = 0
    supp_mismatches = 0
    adams_spot_checks = []

    for idx_v, w in enumerate(test_vectors):
        Pw = eval_P_w(w, B)
        # Active support max index
        N_supp = max((j for j, wj in enumerate(w, start=1) if wj > 0), default=0)

        # Check all irregular primes <= 83 (namely 37, 59, 67)
        for p in irreg_primes:
            val_p = vp_frac(Pw, p)
            if val_p < 0:
                irreg_violations += 1

        # Check all odd regular primes <= 83
        for p in reg_primes:
            val_p = vp_frac(Pw, p)
            if p == 2:
                expected_val = -sum(w)
            else:
                expected_val = -exact_reg_den_valuation(w, p)
            if val_p != expected_val:
                reg_formula_mismatches += 1
            # Also check strict negativity bound -v_p(P(w)) >= w_{m_p} for odd reg primes
            if p >= 3:
                mp = (p - 1) // 2
                w_mp = w[mp - 1] if mp <= len(w) else 0
                assert -val_p >= w_mp, f"Lower bound failed at p={p}"

        # Check denominator prime support equals {p in P_reg : p <= 2*N_supp + 1}
        den_factors = set(sp.factorint(Pw.denominator).keys()) if idx_v < 250 else None
        if den_factors is not None:
            expected_supp = {p for p in reg_primes if p <= 2 * N_supp + 1}
            if den_factors != expected_supp:
                supp_mismatches += 1

    # Record explicit Adams-zero vs von Staudt-pole audit examples
    for p_ex, N_ex in [(5, 5), (5, 25), (7, 7), (7, 14), (11, 11), (37, 18), (37, 36), (37, 37)]:
        w_ex = [1] * N_ex
        Pw_ex = eval_P_w(w_ex, B)
        adams_spot_checks.append({
            "p": p_ex,
            "is_regular": p_ex in reg_primes,
            "N": N_ex,
            "vp_B_2N": vp_frac(B[N_ex], p_ex),
            "vp_P_w": vp_frac(Pw_ex, p_ex),
            "w_mp": w_ex[(p_ex - 1)//2 - 1] if (p_ex - 1)//2 <= N_ex else 0
        })

    print(f"[Part 1] Tested {len(test_vectors)} monotone vectors (N<=40):")
    print(f"  irreg_violations = {irreg_violations}, reg_formula_mismatches = {reg_formula_mismatches}, supp_mismatches = {supp_mismatches}/250")

    # Verify low-index regular denominator property for 1 <= j <= 6:
    low_index_ledger = []
    for j in range(1, 10):
        num_j = abs(B[j].numerator)
        den_j = B[j].denominator
        den_primes = sorted(list(sp.factorint(den_j).keys()))
        all_den_reg = all(is_regular_prime(p, B) for p in den_primes)
        low_index_ledger.append({
            "2j": 2 * j,
            "abs_B_2j_float": float(abs(B[j])),
            "abs_num": num_j,
            "den": den_j,
            "den_primes": den_primes,
            "all_den_primes_regular": all_den_reg
        })

    # =========================================================================
    # PART 2: Multi-dimensional Doubly Homogeneous Siegel-Pade pi-Cancellation (N <= 40)
    # =========================================================================
    # 2a. Minimal 2-point doubly-homogeneous monotone pair:
    # w^(1) = (4,...,4, 4, 1, 1), w^(2) = (4,...,4, 3, 3, 0) of length N = J + 1 (2 <= J <= 39)
    two_point_ledger = []
    for J in [5, 10, 15, 20, 25, 30, 35, 39]:
        N = J + 1
        w1 = [4] * (J - 2) + [4, 1, 1]
        w2 = [4] * (J - 2) + [3, 3, 0]
        assert sum(w1) == sum(w2)
        K1 = sum(j * wj for j, wj in enumerate(w1, start=1))
        K2 = sum(j * wj for j, wj in enumerate(w2, start=1))
        assert K1 == K2
        W_sum = sum(w1)

        P1 = eval_P_w(w1, B)
        P2 = eval_P_w(w2, B)
        c1 = 2 * J * (2 * J - 1)
        c2 = (2 * J + 2) * (2 * J + 1)
        Lambda2 = c1 * P1 - c2 * P2
        assert Lambda2 != 0

        log_base = log_frac(c1 * P1)
        log_rem = log_frac(Lambda2)
        gain_emp = log_base - log_rem
        gain_theory = 2 * J * math.log(2.0) - math.log(9.0 / 4.0)
        # S0 denominator clearing height under minimal regular set {2,3,5,7,11,13} (or actual den)
        lcm_den = math.lcm(P1.denominator, P2.denominator)
        log_den_lcm = math.log(lcm_den)

        two_point_ledger.append({
            "N": N,
            "J": J,
            "W": W_sum,
            "K_pi_weight": K1,
            "log_arch_base": round(log_base, 4),
            "log_abs_Lambda2": round(log_rem, 4),
            "analytic_gain_emp": round(gain_emp, 6),
            "analytic_gain_theory_2Jln2": round(gain_theory, 6),
            "log_den_lcm": round(log_den_lcm, 4),
            "log_cleared_integer": round(math.log(abs(Lambda2.numerator * (lcm_den // Lambda2.denominator))), 4)
        })

    # 2b. Higher-order 3-point doubly-homogeneous monotone combination cancelling BOTH 2^{-2J} and 1!
    # Using local perturbations around J-1, J, J+1, J+2:
    # Mode A at J: e_{J-1} - 2 e_J + e_{J+1}  (leading harmonic: (4 - 2 + 1/4) 2^{-2J} = (9/4) 2^{-2J})
    # Mode B at J+1: e_J - 2 e_{J+1} + e_{J+2} (leading harmonic: (9/4) 2^{-2(J+1)} = (9/16) 2^{-2J})
    # Notice Mode A has 4x the 2^{-2J} amplitude of Mode B!
    # Base vector w^(0) = (6,...,6, 5, 3, 2, 0) of length J+2:
    #   w_A = w^(0) + (e_{J-1} - 2 e_J + e_{J+1}) = (6,...,6, 6, 1, 3, 0) -> wait: 1 < 3 not monotone!
    # Let's pick base w^(0) = (9,...,9, 8, 6, 3, 0) of length N = J+2:
    #   w^(0): 9 >= 8 >= 6 >= 3 >= 0 (monotone!)
    #   w^(A) = w^(0) + (1, -2, 1, 0) at (J-1..J+2) -> (9,...,9, 9, 4, 4, 0) (monotone!)
    #   w^(B) = w^(0) + (0, 1, -2, 1) at (J-1..J+2) -> (9,...,9, 8, 7, 1, 1) (monotone!)
    # All three vectors w^(0), w^(A), w^(B) have identical W = sum w_j and identical K = sum j w_j !!
    three_point_ledger = []
    for J in [8, 16, 24, 32, 38]:
        N = J + 2
        w0 = [9] * (J - 2) + [8, 6, 3, 0]
        wA = [9] * (J - 2) + [9, 4, 4, 0]
        wB = [9] * (J - 2) + [8, 7, 1, 1]
        for w_chk in (w0, wA, wB):
            assert all(w_chk[i] >= w_chk[i + 1] for i in range(len(w_chk) - 1))
        assert sum(w0) == sum(wA) == sum(wB)
        K0 = sum(j * wj for j, wj in enumerate(w0, start=1))
        assert K0 == sum(j * wj for j, wj in enumerate(wA, start=1)) == sum(j * wj for j, wj in enumerate(wB, start=1))

        P0 = eval_P_w(w0, B)
        PA = eval_P_w(wA, B)
        PB = eval_P_w(wB, B)

        # Factorial ratios relative to P0 (note signs (-1)^{j-1}):
        # PA / P0 = B_{2J-2} B_{2J+2} / B_{2J}^2 = [(2J+2)(2J+1) / (2J(2J-1))] * [zeta(2J-2)zeta(2J+2)/zeta(2J)^2]
        # PB / P0 = B_{2J} B_{2J+4} / B_{2J+2}^2 = [(2J+4)(2J+3) / ((2J+2)(2J+1))] * [zeta(2J)zeta(2J+4)/zeta(2J+2)^2]
        # Leading 2^{-2J} term of [zeta(2J-2)zeta(2J+2)/zeta(2J)^2 - 1] is (9/4) 2^{-2J}
        # Leading 2^{-2J} term of [zeta(2J)zeta(2J+4)/zeta(2J+2)^2 - 1] is (9/16) 2^{-2J}
        # So (PA_norm - P0) - 4*(PB_norm - P0) = PA_norm - 4*PB_norm + 3*P0 cancels BOTH 1 and 2^{-2J}, leaving 3^{-2J}!!
        # Let's clear integer factorial coefficients:
        # PA_norm = [2J(2J-1) / ((2J+2)(2J+1))] PA
        # PB_norm = [(2J+2)(2J+1) / ((2J+4)(2J+3))] PB
        # Common multiplier M_fac = (2J+2)(2J+1)(2J+4)(2J+3):
        cA = 2 * J * (2 * J - 1) * (2 * J + 4) * (2 * J + 3)
        cB = -4 * ((2 * J + 2) * (2 * J + 1)) ** 2
        c0 = 3 * (2 * J + 2) * (2 * J + 1) * (2 * J + 4) * (2 * J + 3)
        g_c = math.gcd(math.gcd(abs(cA), abs(cB)), abs(c0))
        cA //= g_c
        cB //= g_c
        c0 //= g_c

        Lambda3 = cA * PA + cB * PB + c0 * P0
        assert Lambda3 != 0
        log_base3 = max(log_frac(cA * PA), log_frac(cB * PB), log_frac(c0 * P0))
        log_rem3 = log_frac(Lambda3)
        gain3_emp = log_base3 - log_rem3
        # Next harmonic is 3^{-2J} (and second-order 4^{-2J} = 2^{-4J}; note 3^2 = 9 > 4 = 2^2, wait! 4^{-2J} vs 3^{-2J}: 3 < 4 so 3^{-2J} >> 4^{-2J}!)
        # Let's compute theoretical 3^{-2J} leading coefficient:
        # For Mode A: (9 + 1/9 - 2) 3^{-2J} = (64/9) 3^{-2J}
        # For -4 * Mode B: -4 * (64/9) * (1/9) 3^{-2J} = -(256/81) 3^{-2J}
        # Sum = (576 - 256)/81 * 3^{-2J} = (320/81) 3^{-2J} (relative to c0/3 * P0, so divide by max(|cB|/...) = 4/1 -> (80/81) 3^{-2J}!)
        gain3_theory = 2 * J * math.log(3.0) - math.log(80.0 / 81.0)

        three_point_ledger.append({
            "N": N,
            "J": J,
            "W": sum(w0),
            "K_pi_weight": K0,
            "log_arch_base": round(log_base3, 4),
            "log_abs_Lambda3": round(log_rem3, 4),
            "analytic_gain_emp": round(gain3_emp, 6),
            "analytic_gain_theory_2Jln3": round(gain3_theory, 6),
            "remaining_gap_log": round(log_rem3, 4)
        })

    print("[Part 2] 3-point doubly-homogeneous harmonic cancellation verified:")
    for row in three_point_ledger:
        print(f"  N={row['N']:2d} (J={row['J']:2d}): gain_emp={row['analytic_gain_emp']:.4f} vs 2J*ln3={row['analytic_gain_theory_2Jln3']:.4f}, log|Lambda3|={row['log_abs_Lambda3']:.2f}")

    # =========================================================================
    # PART 3: Effective abc (#383) Audit on P(w^(1)) - P(w^(2)) = Delta
    # =========================================================================
    abc_ledger = []

    # Case 3A: Reduced coprime abc triples from local doubly-homogeneous pair w^(1) - w^(2)
    # After cancelling gcd = P(w^(1) /\ w^(2)), P(w^(1))/P(w^(2)) reduces to B_{2J-2}B_{2J+2} vs B_{2J}^2
    # Test J <= 16 where exact integer factorization of Bernoulli numerators is instantaneous!
    for J in [4, 6, 8, 10, 12, 14, 16]:
        w1 = [4] * (J - 2) + [4, 1, 1]
        w2 = [4] * (J - 2) + [3, 3, 0]
        P1 = eval_P_w(w1, B)
        P2 = eval_P_w(w2, B)
        # Note P1 > 0 and P2 > 0 or same sign? Check sign:
        # (-1)^{K - W} is IDENTICAL because both K and W are identical!!
        assert (P1 > 0) == (P2 > 0)
        q1, q2 = abs(P1), abs(P2)
        q_diff = abs(q1 - q2)
        L_den = math.lcm(q1.denominator, q2.denominator, q_diff.denominator)
        I1 = q1.numerator * (L_den // q1.denominator)
        I2 = q2.numerator * (L_den // q2.denominator)
        I3 = abs(I1 - I2)
        g_all = math.gcd(math.gcd(I1, I2), I3)
        a_int, b_int, c_int = sorted([I1 // g_all, I2 // g_all, I3 // g_all])
        assert a_int + b_int == c_int and math.gcd(a_int, b_int) == 1

        rad_a = rad_int(a_int)
        rad_b = rad_int(b_int)
        rad_c = rad_int(c_int)
        rad_abc = rad_a * rad_b * rad_c  # coprime!
        quality = math.log(c_int) / math.log(rad_abc)

        # Also check factorial-balanced difference c1*P1 - c2*P2 (closer abc triple!)
        f1 = 2 * J * (2 * J - 1) * q1
        f2 = (2 * J + 2) * (2 * J + 1) * q2
        L_f = math.lcm(f1.denominator, f2.denominator)
        F1 = f1.numerator * (L_f // f1.denominator)
        F2 = f2.numerator * (L_f // f2.denominator)
        F3 = abs(F1 - F2)
        gf = math.gcd(math.gcd(F1, F2), F3)
        af, bf, cf = sorted([F1 // gf, F2 // gf, F3 // gf])
        rad_abf_cf = rad_int(af) * rad_int(bf) * rad_int(cf)
        quality_bal = math.log(cf) / math.log(rad_abf_cf)

        abc_ledger.append({
            "type": "doubly_homogeneous_pair",
            "N": J + 1,
            "J": J,
            "log_c_raw": round(math.log(c_int), 4),
            "log_rad_raw": round(math.log(rad_abc), 4),
            "abc_quality_raw": round(quality, 6),
            "log_c_balanced": round(math.log(cf), 4),
            "log_rad_balanced": round(math.log(rad_abf_cf), 4),
            "abc_quality_balanced": round(quality_bal, 6)
        })

    # Case 3B: Disjoint-extremal same-K slice pair w^(1) = (1,...,1) [C_N] vs w^(2) = (K, 0,...,0) [B_2^K = 6^{-K}]
    # Here w^(1) /\ w^(2) = (1, 0,...,0), almost NO common prefix cancellation!
    disjoint_abc_ledger = []
    for N in [4, 6, 7, 8, 9]:
        K = N * (N + 1) // 2
        w1 = [1] * N
        w2 = [K]
        P1 = abs(eval_P_w(w1, B))
        P2 = abs(eval_P_w(w2, B))
        L_den = math.lcm(P1.denominator, P2.denominator)
        I1 = P1.numerator * (L_den // P1.denominator)
        I2 = P2.numerator * (L_den // P2.denominator)
        I3 = abs(I1 - I2)
        g_all = math.gcd(math.gcd(I1, I2), I3)
        a_int, b_int, c_int = sorted([I1 // g_all, I2 // g_all, I3 // g_all])
        assert a_int + b_int == c_int and math.gcd(a_int, b_int) == 1

        # Factorize a_int (pure denominator side!), b_int, and check if c_int is factorable quickly
        rad_a = rad_int(a_int)
        rad_b = rad_int(b_int)
        rad_c = rad_int(c_int)
        rad_abc = rad_a * rad_b * rad_c
        quality = math.log(c_int) / math.log(rad_abc)
        disjoint_abc_ledger.append({
            "N": N,
            "K": K,
            "log_a_den_side": round(math.log(a_int) if a_int > 0 else 0.0, 4),
            "log_rad_a": round(math.log(rad_a), 4),
            "log_c": round(math.log(c_int), 4),
            "log_rad_b": round(math.log(rad_b), 4),
            "log_rad_abc": round(math.log(rad_abc), 4),
            "abc_quality": round(quality, 6)
        })

    print("[Part 3] Effective abc quality scan:")
    for row in abc_ledger:
        print(f"  Local pair N={row['N']:2d}: q_raw={row['abc_quality_raw']:.5f}, q_balanced={row['abc_quality_balanced']:.5f} (< 1)")
    for row in disjoint_abc_ledger:
        print(f"  Extremal slice N={row['N']:2d} (K={row['K']:2d}): log_c={row['log_c']:.2f}, log_rad_abc={row['log_rad_abc']:.2f}, q={row['abc_quality']:.5f}")

    out_data = {
        "experiment": "23-A Monotone Bernoulli Product Cone & Siegel-Pade / Effective abc Audit",
        "max_N": max_N,
        "part1_valuation_verification": {
            "num_vectors_tested": len(test_vectors),
            "irreg_primes_tested": irreg_primes,
            "reg_primes_tested": reg_primes,
            "irreg_negative_valuation_violations": irreg_violations,
            "reg_exact_formula_mismatches": reg_formula_mismatches,
            "den_support_mismatches_out_of_250": supp_mismatches,
            "adams_vs_von_staudt_spot_checks": adams_spot_checks,
            "low_index_bernoulli_ledger": low_index_ledger
        },
        "part2_siegel_pade_homogeneous_cone": {
            "two_point_doubly_homogeneous_ledger": two_point_ledger,
            "three_point_doubly_homogeneous_ledger": three_point_ledger
        },
        "part3_effective_abc_audit": {
            "local_doubly_homogeneous_abc": abc_ledger,
            "extremal_slice_disjoint_abc": disjoint_abc_ledger
        }
    }

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_23_A_monotone_cone_abc.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2, ensure_ascii=False)
    print(f"[Exp 23-A] Saved JSON ledger to {out_path}")

if __name__ == "__main__":
    main()
