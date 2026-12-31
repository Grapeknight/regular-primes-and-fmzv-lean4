#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Experiment 14A-1: Level 1 Modular Forms M_{2k}(SL_2(Z); Z), Victor Miller Integral Basis,
Hecke Characteristic Polynomials at Eisenstein Eigenvalues, and Eichler-Selberg Trace Formula.

Strictly self-contained inside scripts/.
"""

import json
import math
from fractions import Fraction
import sympy as sp

def bernoulli_even(two_k: int) -> Fraction:
    """Exact rational Bernoulli number B_{2k}."""
    b = sp.bernoulli(two_k)
    return Fraction(int(b.p), int(b.q))

def sigma_power(power: int, n: int) -> int:
    """Divisor power sum sigma_{power}(n) = sum_{d | n} d^{power}."""
    s = 0
    for d in range(1, int(math.isqrt(n)) + 1):
        if n % d == 0:
            s += d ** power
            if d * d != n:
                s += (n // d) ** power
    return s

def poly_mul_trunc(a, b, max_deg):
    """Multiply two integer power series truncated at q^{max_deg}."""
    res = [0] * (max_deg + 1)
    la = min(len(a) - 1, max_deg)
    lb = min(len(b) - 1, max_deg)
    for i in range(la + 1):
        ai = a[i]
        if ai == 0:
            continue
        limit = min(lb, max_deg - i)
        for j in range(limit + 1):
            res[i + j] += ai * b[j]
    return res

def poly_pow_trunc(a, exp, max_deg):
    """Raise power series a to integer power exp, truncated at q^{max_deg}."""
    res = [0] * (max_deg + 1)
    res[0] = 1
    base = a[:max_deg + 1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_trunc(res, base, max_deg)
        e >>= 1
        if e > 0:
            base = poly_mul_trunc(base, base, max_deg)
    return res

def build_E4_E6_Delta(max_deg: int):
    """Construct integer q-expansions of E_4(q), E_6(q), and Delta(q) up to q^{max_deg}."""
    E4 = [1] + [240 * sigma_power(3, n) for n in range(1, max_deg + 1)]
    E6 = [1] + [-504 * sigma_power(5, n) for n in range(1, max_deg + 1)]
    # Delta = (E4^3 - E6^2) / 1728
    E4_3 = poly_pow_trunc(E4, 3, max_deg)
    E6_2 = poly_pow_trunc(E6, 2, max_deg)
    Delta = []
    for n in range(max_deg + 1):
        diff = E4_3[n] - E6_2[n]
        assert diff % 1728 == 0, f"Delta integrality failed at n={n}"
        Delta.append(diff // 1728)
    assert Delta[0] == 0 and Delta[1] == 1 and Delta[2] == -24
    return E4, E6, Delta

def dim_M2k_S2k(two_k: int):
    """Dimensions (D, d) of M_{2k}(SL_2(Z)) and S_{2k}(SL_2(Z)) for even 2k >= 4."""
    assert two_k >= 4 and two_k % 2 == 0
    if two_k % 12 == 2:
        D = two_k // 12
    else:
        D = two_k // 12 + 1
    return D, D - 1

def build_victor_miller_basis(two_k: int, E4, E6, Delta, max_deg: int):
    """
    Construct the unique integral Victor Miller basis f_{2k, 0}, f_{2k, 1}, ..., f_{2k, d}
    of M_{2k}(SL_2(Z); Z) up to q^{max_deg}.
    By Victor Miller's theorem, for j = 0, ..., d:
    take g_j = Delta^j * E_6^{b_j} * E_4^{a_j} where 4 a_j + 6 b_j = 2k - 12 j with b_j in {0, 1}.
    Since g_j = q^j + O(q^{j+1}) with leading coefficient 1, upper-triangular integer back-substitution
    immediately yields the exact Victor Miller Z-basis!
    """
    D, d = dim_M2k_S2k(two_k)
    assert max_deg >= d + 1
    raw_basis = []
    for j in range(d + 1):
        rem = two_k - 12 * j
        assert rem >= 0 and rem != 2
        if rem % 4 == 0:
            b_j = 0
            a_j = rem // 4
        elif (rem - 6) >= 0 and (rem - 6) % 4 == 0:
            b_j = 1
            a_j = (rem - 6) // 4
        else:
            raise ValueError(f"Cannot solve 4a+6b={rem}")
        term = poly_pow_trunc(Delta, j, max_deg)
        if b_j == 1:
            term = poly_mul_trunc(term, E6, max_deg)
        if a_j > 0:
            term = poly_mul_trunc(term, poly_pow_trunc(E4, a_j, max_deg), max_deg)
        assert term[j] == 1 and all(term[r] == 0 for r in range(j))
        raw_basis.append(term)

    # Back-substitute from j = d down to 0 so that f_j[r] = delta_{j, r} for 0 <= r <= d
    vm = [row[:] for row in raw_basis]
    for j in range(d, -1, -1):
        for r in range(j + 1, d + 1):
            c = vm[j][r]
            if c != 0:
                for m in range(r, max_deg + 1):
                    vm[j][m] -= c * vm[r][m]
        for r in range(d + 1):
            assert vm[j][r] == (1 if r == j else 0)
    return vm  # vm[0] is f_{2k,0}, vm[1..d] are cusp basis f_{2k,1..d}

def hecke_matrix_cusp_vm(two_k: int, ell: int, vm_basis):
    """
    Compute the exact d x d integer matrix of T_{ell, 2k} on S_{2k}(SL_2(Z); Z)
    with respect to the Victor Miller cusp basis f_{2k, 1}, ..., f_{2k, d}.
    Recall for f(q) = sum_{n>=1} a(n) q^n in S_{2k}:
      (T_ell f)(q) = sum_{n>=1} ( a(ell * n) + ell^{2k - 1} a(n / ell) ) q^n.
    Since f_{2k, 1..d} satisfies f_{2k, i}[n] = delta_{i, n} for 1 <= n <= d,
    the (i, j)-entry of T_ell (column j = image of f_{2k, j}, row i = coeff of q^i) is simply:
      (T_ell f_{2k, j})[i] = f_{2k, j}[ell * i] + (ell^{2k - 1} * f_{2k, j}[i // ell] if i % ell == 0 else 0)!
    """
    d = len(vm_basis) - 1
    assert d >= 1
    max_needed = ell * d
    assert len(vm_basis[0]) > max_needed, f"Need q-expansion up to {max_needed}"
    ell_pow = ell ** (two_k - 1)
    mat = [[0] * d for _ in range(d)]
    for j in range(1, d + 1):
        fj = vm_basis[j]
        for i in range(1, d + 1):
            val = fj[ell * i]
            if i % ell == 0:
                val += ell_pow * fj[i // ell]
            mat[i - 1][j - 1] = val
    return mat

# Hurwitz class numbers H(N) for N >= 0, N ≡ 0, 3 (mod 4)
def hurwitz_class_number(N: int) -> Fraction:
    """Exact Hurwitz class number H(N) for N >= 0."""
    if N == 0:
        return Fraction(-1, 12)
    if N < 0 or (N % 4 not in (0, 3)):
        return Fraction(0, 1)
    # H(N) = sum_{f^2 | N, -N/f^2 ≡ 0,1 (mod 4)} h'( -N / f^2 )
    # where h'(D) = h(D) / (w(D)/2) counts primitive binary quadratic forms of discriminant D < 0
    total = Fraction(0, 1)
    f = 1
    while f * f <= N:
        if N % (f * f) == 0:
            D = -(N // (f * f))
            if D % 4 in (0, 1):
                # Count reduced primitive forms (a, b, c) with b^2 - 4ac = D, gcd(a,b,c)=1
                # |b| <= a <= c, and if |b|=a or a=c then b >= 0
                absD = -D
                max_a = int(math.isqrt(absD // 3))
                for a in range(1, max_a + 1):
                    for b in range(-a, a + 1):
                        num = b * b - D
                        if num % (4 * a) != 0:
                            continue
                        c = num // (4 * a)
                        if c < a:
                            continue
                        if (abs(b) == a or a == c) and b < 0:
                            continue
                        if math.gcd(a, math.gcd(abs(b), c)) != 1:
                            continue
                        # Weight 1/3 if a=b=c (D=-3), 1/2 if a=c and b=0 (D=-4), else 1
                        if D == -3:
                            total += Fraction(1, 3)
                        elif D == -4:
                            total += Fraction(1, 2)
                        else:
                            total += Fraction(1, 1)
        f += 1
    return total

def gegenbauer_poly_trace(two_k: int, t: int, ell: int) -> int:
    """
    Polynomial p_{2k}(t, ell) = (rho^{2k-1} - bar_rho^{2k-1}) / (rho - bar_rho)
    where rho + bar_rho = t, rho * bar_rho = ell.
    Satisfies P_1 = 1, P_2 = t, P_{m} = t P_{m-1} - ell P_{m-2}; we want P_{2k-1}.
    """
    m = two_k - 1
    if m == 1:
        return 1
    p_prev2 = 1  # P_1
    p_prev1 = t  # P_2
    for _ in range(3, m + 1):
        p_curr = t * p_prev1 - ell * p_prev2
        p_prev2, p_prev1 = p_prev1, p_curr
    return p_prev1

def eichler_selberg_trace_level1(two_k: int, ell: int) -> int:
    """
    Exact Eichler-Selberg trace formula for Tr(T_ell | S_{2k}(SL_2(Z))) for prime ell and even 2k >= 4.
    Tr(T_ell | S_{2k}) = -1/2 * sum_{|t| < 2*sqrt(ell)} p_{2k}(t, ell) H(4*ell - t^2) - 1/2 * (1 + ell)?
    Wait: at t = +/- (ell + 1), boundary/hyperbolic term contributes:
    Standard Zagier formula for prime ell, 2k >= 4:
      Tr(T_ell | S_{2k}) = -1/2 * sum_{t^2 <= 4*ell} p_{2k}(t, ell) H(4*ell - t^2) - 1/2 * sum_{d | ell} min(d, ell/d)^{2k-1}
    Let's check t^2 = 4*ell: since ell is prime, 4*ell is never a square!
    And sum_{d | ell} min(d, ell/d)^{2k-1} = 1^{2k-1} + 1^{2k-1} = 2, so -1/2 * 2 = -1!
    """
    limit_t = int(math.isqrt(4 * ell))
    s = Fraction(0, 1)
    for t in range(-limit_t, limit_t + 1):
        if t * t < 4 * ell:
            H_val = hurwitz_class_number(4 * ell - t * t)
            if H_val != 0:
                s += gegenbauer_poly_trace(two_k, t, ell) * H_val
    tr_frac = -Fraction(1, 2) * s - Fraction(1, 1)
    assert tr_frac.denominator == 1, f"Non-integral trace {tr_frac} for 2k={two_k}, ell={ell}"
    return int(tr_frac.numerator)

def factor_small_str(n: int) -> str:
    n = abs(n)
    if n <= 1:
        return str(n)
    fac = sp.factorint(n)
    return " * ".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in sorted(fac.items()))

def main():
    max_2k = 100
    # Max degree needed: for 2k=100, d=8, max ell=13 => ell * d = 104; also test m up to d + 40 => 150
    max_deg = 160
    print("Building E4, E6, Delta up to q^160...")
    E4, E6, Delta = build_E4_E6_Delta(max_deg)

    aux_primes = [2, 3, 5, 7, 11, 13]
    vm_gcd_records = []
    hecke_records = []
    trace_mismatches = 0
    vm_identity_checks = 0

    for two_k in range(4, max_2k + 1, 2):
        D, d = dim_M2k_S2k(two_k)
        vm = build_victor_miller_basis(two_k, E4, E6, Delta, max_deg)
        B2k = bernoulli_even(two_k)
        # -B_{2k} / (4k) = N_{2k} / D_{2k} in lowest terms (with positive denominator)
        c0_const = -B2k / (2 * two_k)
        num_B_4k = abs(c0_const.numerator)
        den_B_4k = c0_const.denominator

        # 1. Verify exact integer identity: (-B_{2k}/(4k)) * c_{2k}(0, m) = sigma_{2k-1}(m) - sum_{j=1}^d sigma_{2k-1}(j) c_{2k}(j, m)
        sig_j = [0] + [sigma_power(two_k - 1, j) for j in range(1, d + 1)]
        gcd_c0 = 0
        gcd_rhs = 0
        steps_to_converge = None
        for m in range(d + 1, d + 41):
            c0m = vm[0][m]
            lhs = c0_const * c0m
            assert lhs.denominator == 1
            rhs = sigma_power(two_k - 1, m) - sum(sig_j[j] * vm[j][m] for j in range(1, d + 1))
            assert int(lhs.numerator) == rhs, f"VM identity mismatch at 2k={two_k}, m={m}"
            vm_identity_checks += 1
            gcd_c0 = math.gcd(gcd_c0, abs(c0m))
            gcd_rhs = math.gcd(gcd_rhs, abs(rhs))
            if steps_to_converge is None and gcd_rhs == num_B_4k:
                steps_to_converge = m - d

        vm_gcd_records.append({
            "two_k": two_k,
            "dim_S2k": d,
            "num_B2k_over_4k": str(num_B_4k),
            "den_B2k_over_4k": den_B_4k,
            "gcd_c0m": gcd_c0,
            "gcd_c0m_equals_den": (gcd_c0 == den_B_4k),
            "gcd_rhs_equals_num": (gcd_rhs == num_B_4k),
            "terms_needed_for_exact_num": steps_to_converge
        })

        # 2. Hecke matrices, Eichler-Selberg trace verification, and Eisenstein resultants for d >= 1
        if d >= 1:
            R_vals = {}
            cum_gcd = 0
            cum_gcds = {}
            traces_check = {}
            for ell in aux_primes:
                T_mat = hecke_matrix_cusp_vm(two_k, ell, vm)
                tr_mat = sum(T_mat[i][i] for i in range(d))
                tr_es = eichler_selberg_trace_level1(two_k, ell)
                if tr_mat != tr_es:
                    trace_mismatches += 1
                traces_check[ell] = tr_mat

                # Compute det((1 + ell^{2k-1}) I - T_ell) exactly over Z using SymPy Matrix
                eis_eig = 1 + ell ** (two_k - 1)
                M_shift = sp.Matrix([[ (eis_eig if i == j else 0) - T_mat[i][j] for j in range(d)] for i in range(d)])
                det_val = int(M_shift.det())
                R_vals[ell] = det_val
                cum_gcd = math.gcd(cum_gcd, abs(det_val))
                cum_gcds[ell] = cum_gcd

            assert cum_gcd % num_B_4k == 0, f"num(B_{two_k}/4k) did not divide gcd R_ell!"
            extra_factor = cum_gcd // num_B_4k
            k = two_k // 2
            log_R2 = math.log(abs(R_vals[2]))
            hecke_records.append({
                "two_k": two_k,
                "k": k,
                "dim_S2k": d,
                "num_B2k_over_4k": str(num_B_4k),
                "log_num": round(math.log(num_B_4k) if num_B_4k > 0 else 0.0, 4),
                "log_R2": round(log_R2, 4),
                "log_R2_over_k2": round(log_R2 / (k * k), 6),
                "R2_over_num_log_gap": round(log_R2 - math.log(num_B_4k), 4),
                "gcd_up_to_13_over_num": str(extra_factor),
                "extra_factor_factored": factor_small_str(extra_factor) if extra_factor < 10**25 else "large",
                "tr_T2": traces_check[2]
            })
        else:
            # Verify Eichler-Selberg gives 0 when d = 0
            for ell in aux_primes:
                if eichler_selberg_trace_level1(two_k, ell) != 0:
                    trace_mismatches += 1

    all_c0_eq_den = all(r["gcd_c0m_equals_den"] for r in vm_gcd_records)
    all_rhs_eq_num = all(r["gcd_rhs_equals_num"] for r in vm_gcd_records)
    max_terms_needed = max(r["terms_needed_for_exact_num"] for r in vm_gcd_records)

    print(f"VM identity checks passed: {vm_identity_checks} / {vm_identity_checks}")
    print(f"Eichler-Selberg trace mismatches (4 <= 2k <= 100, ell in {aux_primes}): {trace_mismatches}")
    print(f"ALL 4 <= 2k <= 100 satisfy gcd_{{m>=d+1}} c_{{2k}}(0, m) == den(B_{{2k}}/(4k)) EXACTLY (even at primes 2, 3!): {all_c0_eq_den}")
    print(f"ALL 4 <= 2k <= 100 satisfy gcd_{{m>=d+1}} (sigma_{{2k-1}}(m) - sum sigma(j) c(j,m)) == |num(B_{{2k}}/(4k))| EXACTLY: {all_rhs_eq_num}")
    print(f"Maximum number of Fourier coefficients past d needed for exact GCD convergence: {max_terms_needed}")
    print("\nSample Hecke Eisenstein Resultant vs Bernoulli numerator records:")
    for r in hecke_records[:12] + hecke_records[-5:]:
        print(f"  2k={r['two_k']:3d} (d={r['dim_S2k']}): log|num|={r['log_num']:8.3f}, log|R^(2)|={r['log_R2']:9.3f}, "
              f"log|R^(2)|/k^2={r['log_R2_over_k2']:.6f} (theory {math.log(2)/6:.6f}), extra_gcd_factor={r['extra_factor_factored']}")

    summary = {
        "max_2k": max_2k,
        "vm_identity_checks": vm_identity_checks,
        "eichler_selberg_trace_mismatches": trace_mismatches,
        "all_gcd_c0m_equals_den_B2k_4k": all_c0_eq_den,
        "all_gcd_rhs_equals_num_B2k_4k": all_rhs_eq_num,
        "max_terms_past_d_for_exact_gcd": max_terms_needed,
        "theory_log_R2_over_k2": round(math.log(2) / 6.0, 8),
        "vm_gcd_records": vm_gcd_records,
        "hecke_records": hecke_records
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_14A_level1_vm_hecke.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2, ensure_ascii=False)
    print(f"\nSaved exact JSON ledger to {out_path}")

if __name__ == "__main__":
    main()
