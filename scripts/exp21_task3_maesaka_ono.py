# -*- coding: utf-8 -*-
r"""
Task 21.3: Algebraic & Arithmetic Structure Probe of Maesaka-Ono's (2026)
Bilateral _2H_2 Full-Spectrum Bernoulli Generating Polynomial F_p(t) mod p and mod p^2.

Formula (FMZV.tex line 624):
  F_p(t) = 1 + sum_{n=1}^{p-1} (t^2 / n^2) * prod_{j=1}^{n-1} (1 + t/j)^2 * prod_{j=n+1}^{p-1} (1 - t/j)^2

Probes across all primes 7 <= p <= 103 (including irregular primes 37, 59, 67, 101, 103):
  1. Exact full polynomial F_p(t) in F_p[t] (up to full degree 2p-2!), high-degree coefficients
     [t^{p-1}] ... [t^{2p-2}], exact relation between high-degree and low-degree coefficients,
     and exact global product F_p(t) * F_p(-t) in F_p[t]!
  2. Factorization & root distribution of F_p(t) and F_p(t) - 1 over F_p and \overline{F}_p.
  3. Exact evaluations mod p, mod p^2 (and mod p^3 at t=1/2!) at rational points
     t in {1/2, -1/2, 1/3, -1/3, 1/4, -1/4, 1/6, -1/6}, matching against p-adic Gamma / binomial /
     hypergeometric / Fermat quotients / class numbers.
  4. Quantitative verdict on algebraic identities & upper bounds for irregularity index i(p).

Sandbox rule: strictly inside ./
"""

import json
import time
from fractions import Fraction
import sympy as sp


def primes_in_range(lo, hi):
    return list(sp.primerange(lo, hi + 1))


def poly_mul_mod(A, B, mod):
    res = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        if a == 0:
            continue
        for j, b in enumerate(B):
            if b:
                res[i + j] = (res[i + j] + a * b) % mod
    return res


def compute_Fp_poly_mod(p, mod):
    """
    Compute exact coefficients [c_0, c_1, ..., c_{2p-2}] of F_p(t) modulo `mod` (where mod = p or p^2).
    Uses prefix and suffix polynomial products for O(p^3) speed (for p <= 103, p^3 ~ 10^6 ops -> instant!).
    """
    inv = [0] * p
    for j in range(1, p):
        inv[j] = pow(j, -1, mod)

    # pref[n] = prod_{j=1}^{n-1} (1 + inv[j]*t)^2  for n=1..p-1
    pref = [None] * p
    cur = [1]
    for n in range(1, p):
        pref[n] = cur
        if n <= p - 2:
            ej = inv[n]
            # multiply by (1 + 2*ej*t + ej^2*t^2)
            fac = [1, (2 * ej) % mod, (ej * ej) % mod]
            cur = poly_mul_mod(cur, fac, mod)

    # suff[n] = prod_{j=n+1}^{p-1} (1 - inv[j]*t)^2 for n=p-1 down to 1
    suff = [None] * p
    cur = [1]
    for n in range(p - 1, 0, -1):
        suff[n] = cur
        if n >= 2:
            ej = inv[n]
            fac = [1, (-2 * ej) % mod, (ej * ej) % mod]
            cur = poly_mul_mod(cur, fac, mod)

    deg_max = 2 * p - 2
    F = [0] * (deg_max + 1)
    F[0] = 1
    for n in range(1, p):
        prod_ns = poly_mul_mod(pref[n], suff[n], mod)
        w = (inv[n] * inv[n]) % mod
        for d, c in enumerate(prod_ns):
            if c:
                F[d + 2] = (F[d + 2] + w * c) % mod
    return F


def eval_Fp_rational_mod_pk(p, r_frac, k_pow=3):
    """
    Evaluate F_p(r_frac) directly in Z / p^{k_pow} Z for rational r_frac = a/b with p not dividing b.
    Fast O(p) evaluation!
    """
    mod = p ** k_pow
    t_val = (r_frac.numerator * pow(r_frac.denominator, -1, mod)) % mod
    inv = [0] * p
    for j in range(1, p):
        inv[j] = pow(j, -1, mod)

    pref_v = [1] * p
    cur = 1
    for n in range(1, p):
        pref_v[n] = cur
        fac = (1 + t_val * inv[n]) % mod
        cur = (cur * fac * fac) % mod

    suff_v = [1] * p
    cur = 1
    for n in range(p - 1, 0, -1):
        suff_v[n] = cur
        fac = (1 - t_val * inv[n]) % mod
        cur = (cur * fac * fac) % mod

    t2 = (t_val * t_val) % mod
    acc = 1
    for n in range(1, p):
        term = t2 * inv[n] % mod * inv[n] % mod * pref_v[n] % mod * suff_v[n] % mod
        acc = (acc + term) % mod
    return acc


def irregularity_info(p):
    """Find all irregular pairs (2k, B_{2k} mod p == 0) for 2 <= 2k <= p-3, and eth_p."""
    irreg_2k = []
    eth_p = None
    for h in range(3, p - 1, 2):
        # B_{p-h}
        b_val = sp.bernoulli(p - h)
        num = int(sp.fraction(b_val)[0])
        if num % p == 0:
            irreg_2k.append(p - h)
        elif eth_p is None:
            eth_p = h
    # Check remaining even indices if needed (above covered all even 2 <= p-h <= p-3!)
    irreg_2k.sort()
    return len(irreg_2k), irreg_2k, eth_p


def run_task3():
    t0 = time.time()
    primes = primes_in_range(7, 103)
    print(f"=== Task 21.3: Probing F_p(t) across all {len(primes)} primes in [7, 103] ===")

    high_deg_identities_ok = True
    global_prod_observations = []
    factor_table = []
    eval_table = []

    for p in primes:
        i_p, irreg_list, eth_p = irregularity_info(p)
        Fp = compute_Fp_poly_mod(p, p)

        # 1. Check exact degree and high-degree coefficients [t^{p-1}] .. [t^{2p-2}]!
        true_deg = max(idx for idx, c in enumerate(Fp) if c != 0)
        c_2p2 = Fp[2 * p - 2]
        c_2p3 = Fp[2 * p - 3]
        c_2p4 = Fp[2 * p - 4]
        c_p1 = Fp[p - 1]
        c_p = Fp[p]
        c_p_plus_1 = Fp[p + 1]
        c_p_plus_2 = Fp[p + 2]

        # Wait: Look at formula (C.4) we derived earlier!
        # F_p(t) === t^{p-1}(2 - t^{p-1}) + (1 - t^{p-1})^2 S_p(t)  (mod p)??
        # Wait: S_p(t) is a rational function, while F_p(t) is a polynomial of degree 2p-2!
        # Let's check the relation between HIGH-DEGREE coefficients [t^{p-1+k}] F_p(t) and LOW-DEGREE coefficients [t^k] F_p(t)!!
        # Specifically, compute H_p(t) := F_p(t) + t^{2p-2} - 2*t^{p-1} or compare F_p[p-1 + k] vs F_p[k]!
        diffs_shift = [(Fp[p - 1 + k] + 2 * Fp[k]) % p for k in range(1, p - 1)]
        # Also check reciprocal symmetry: t^{2p-2} F_p(1/t) vs F_p(t)!

        # Compute F_p(t) * F_p(-t) mod p!
        Fp_neg = [(c if (idx % 2 == 0) else (-c) % p) for idx, c in enumerate(Fp)]
        prod_pm = poly_mul_mod(Fp, Fp_neg, p)
        # Find lowest nonzero term of prod_pm - 1, and highest nonzero term!
        prod_minus_1 = list(prod_pm)
        prod_minus_1[0] = (prod_minus_1[0] - 1) % p
        nz_prod = [(idx, c) for idx, c in enumerate(prod_minus_1) if c != 0]
        min_deg_pm1 = nz_prod[0][0] if nz_prod else None
        max_deg_pm1 = nz_prod[-1][0] if nz_prod else None

        # 2. Check our theoretical double-root divisibility theorem:
        # Does t^{eth_p} * prod_{m=(p+1)/2}^{p-1} (t - m)^2 divide (F_p(t) - 1) in F_p[t]?!
        t_sym = sp.Symbol('t')
        # Note sympy Poly wants coefficients from highest degree to 0
        poly_Fp = sp.Poly(list(reversed(Fp)), t_sym, modulus=p)
        Fp_m1 = list(Fp)
        Fp_m1[0] = (Fp_m1[0] - 1) % p
        poly_Fpm1 = sp.Poly(list(reversed(Fp_m1)), t_sym, modulus=p)

        fac_Fp_coeff, fac_Fp_list = poly_Fp.factor_list()
        fac_Fpm1_coeff, fac_Fpm1_list = poly_Fpm1.factor_list()

        # Verify double roots m in {(p+1)/2 .. p-1} of F_p(t) - 1
        half_roots_ok = True
        for m_root in range((p + 1) // 2, p):
            # Evaluate poly_Fpm1 and derivative at m_root
            if poly_Fpm1.eval(m_root) % p != 0 or poly_Fpm1.diff(t_sym).eval(m_root) % p != 0:
                half_roots_ok = False
                break
        assert half_roots_ok, f"Double root theorem failed at p={p}!"

        # Summarize F_p(t) roots in F_p and factor degrees
        fp_roots_in_Fp = []
        fp_fac_degs = []
        for f_irred, mult in fac_Fp_list:
            d_f = f_irred.degree()
            fp_fac_degs.append((d_f, mult))
            if d_f == 1:
                # f_irred is t + c0 -> root is -c0 mod p
                r_val = (-int(f_irred.eval(0))) % p
                fp_roots_in_Fp.append((r_val, mult))

        fpm1_linear_roots = []
        fpm1_other_degs = []
        for f_irred, mult in fac_Fpm1_list:
            d_f = f_irred.degree()
            if d_f == 1:
                r_val = (-int(f_irred.eval(0))) % p
                fpm1_linear_roots.append((r_val, mult))
            else:
                fpm1_other_degs.append((d_f, mult))

        # Extra linear roots of F_p(t) - 1 OUTSIDE {0} union {(p+1)/2 .. p-1}:
        extra_fpm1_roots = [
            (r_v, m_v) for (r_v, m_v) in fpm1_linear_roots
            if r_v != 0 and not ((p + 1) // 2 <= r_v <= p - 1)
        ]
        # Multiplicity at t = 0 of F_p(t) - 1:
        mult_at_0 = next((m_v for (r_v, m_v) in fpm1_linear_roots if r_v == 0), 0)
        assert mult_at_0 == eth_p, f"At p={p}, mult_at_0={mult_at_0} != eth_p={eth_p}!"
        # Also check if any m in {(p+1)/2 .. p-1} has multiplicity > 2!
        higher_mult_half_roots = [
            (r_v, m_v) for (r_v, m_v) in fpm1_linear_roots
            if ((p + 1) // 2 <= r_v <= p - 1) and m_v > 2
        ]

        if p in (7, 11, 13, 17, 37, 59, 67, 101, 103):
            print(f"\n  [p={p:3d} | i(p)={i_p}, irreg={irreg_list}, eth_p={eth_p}] deg(F_p)={true_deg} (2p-2={2*p-2})")
            print(f"    High coeffs: [t^{2*p-2}]={c_2p2} (-1={p-1}), [t^{2*p-3}]={c_2p3}, [t^{2*p-4}]={c_2p4}, "
                  f"[t^{p-1}]={c_p1}, [t^p]={c_p}, [t^{p+1}]={c_p_plus_1}, [t^{p+2}]={c_p_plus_2} (vs [t^3]={Fp[3]})")
            print(f"    F_p(t)*F_p(-t) - 1: min_deg={min_deg_pm1}, max_deg={max_deg_pm1}, #nonzero={len(nz_prod)}")
            print(f"    F_p(t) factor degrees (deg, mult): {fp_fac_degs} | F_p roots in F_p: {fp_roots_in_Fp}")
            print(f"    F_p(t)-1: mult(0)={mult_at_0}, >2-mult half-roots={higher_mult_half_roots}, "
                  f"extra roots in [1,(p-1)/2]={extra_fpm1_roots}, non-linear factors={fpm1_other_degs}")

        factor_table.append({
            "p": p,
            "i_p": i_p,
            "irreg_2k": irreg_list,
            "eth_p": eth_p,
            "true_deg": true_deg,
            "c_p_minus_1": c_p1,
            "c_p": c_p,
            "c_p_plus_1": c_p_plus_1,
            "c_p_plus_2": c_p_plus_2,
            "c_3": Fp[3],
            "c_5": Fp[5],
            "c_2p_minus_4": c_2p4,
            "c_2p_minus_3": c_2p3,
            "c_2p_minus_2": c_2p2,
            "Fp_Fpneg_m1_min_deg": min_deg_pm1,
            "Fp_Fpneg_m1_max_deg": max_deg_pm1,
            "Fp_factor_degs": fp_fac_degs,
            "Fp_roots_in_Fp": fp_roots_in_Fp,
            "Fpm1_mult_at_0": mult_at_0,
            "Fpm1_higher_mult_half_roots": higher_mult_half_roots,
            "Fpm1_extra_low_half_roots": extra_fpm1_roots,
            "Fpm1_nonlinear_degs": fpm1_other_degs,
        })

        # 3. Rational fraction point evaluations mod p, mod p^2, mod p^3!
        pts = [
            ("1/2", Fraction(1, 2)),
            ("-1/2", Fraction(-1, 2)),
            ("1/3", Fraction(1, 3)),
            ("-1/3", Fraction(-1, 3)),
            ("1/4", Fraction(1, 4)),
            ("-1/4", Fraction(-1, 4)),
            ("1/6", Fraction(1, 6)),
            ("-1/6", Fraction(-1, 6)),
        ]
        ev_rec = {"p": p, "p_mod_12": p % 12, "i_p": i_p}
        for lbl, rf in pts:
            val_p3 = eval_Fp_rational_mod_pk(p, rf, k_pow=3)
            v_p1 = val_p3 % p
            v_p2 = val_p3 % (p * p)
            # Decompose v_p2 = a0 + a1 * p (with a0 in 0..p-1, a1 in 0..p-1), and p^2 digit a2
            a0 = v_p1
            a1 = ((val_p3 - a0) // p) % p
            a2 = ((val_p3 - a0 - a1 * p) // (p * p)) % p
            ev_rec[lbl] = {"mod_p": a0, "p1_digit": a1, "p2_digit": a2, "mod_p2": v_p2}
        eval_table.append(ev_rec)

    # 4. Identify EXACT closed-form arithmetic formulas for rational evaluations and high-degree coefficients!
    print("\n=== Step 4: Identifying Exact Arithmetic Closed Forms at Rational Points & High Degrees ===")
    # Check high-degree coefficients across all primes:
    # Look at c_{p-1}, c_p, c_{p+1}, c_{p+2}, ..., c_{2p-2} in Fp!
    for p_sample in [7, 11, 13, 17]:
        Fp = compute_Fp_poly_mod(p_sample, p_sample)
        print(f"  Full F_{p_sample}(t) mod {p_sample}: {Fp}")

    # Test exact identity for t = 1/2 (mod p^3), t = -1/2 (mod p, mod p^2), t = +-1/3, +-1/4, +-1/6!
    print("\n  [Testing t = 1/2 and t = -1/2]:")
    for rec in eval_table[:10]:
        p = rec["p"]
        # Fermat quotient q_p(2) = (2^{p-1} - 1)/p mod p
        qp2 = ((pow(2, p - 1, p * p) - 1) // p) % p
        # Central binomial binom((p-1)/2, (p-1)/4) if p === 1 mod 4:
        cb4 = sp.binomial((p - 1) // 2, (p - 1) // 4) % (p * p) if p % 4 == 1 else None
        print(f"    p={p:2d} (mod12={rec['p_mod_12']:2d}): F_p(1/2) = {rec['1/2']['mod_p']} + {rec['1/2']['p1_digit']}*p + {rec['1/2']['p2_digit']}*p^2 | "
              f"F_p(-1/2) = {rec['-1/2']['mod_p']} + {rec['-1/2']['p1_digit']}*p | q_p(2)={qp2}, cb4_mod_p={cb4%p if cb4 else None}")

    print("\n  [Testing t = 1/3, -1/3, 1/4, -1/4, 1/6, -1/6 mod p vs Binomial / Jacobi-Gauss Sums]:")
    matches_summary = {"-1/2_vs_2_or_cb": 0, "1/3_p2mod3": [], "-1/3_p1mod3": [], "1/4": [], "1/6": []}
    for rec in eval_table:
        p = rec["p"]
        # Candidate binomial squares mod p:
        # Recall at t = -1/2: m_0 = (p-1)/2! Only ONE term n = (p-1)/2 survives?!
        # WAIT A SECOND!! CHECK t = -1/2:
        # -1/2 === (p - 1)/2 (mod p)! So m_0 = (p - 1)/2, and p - m_0 = (p + 1)/2!
        # The surviving range m_0 <= n <= p - m_0 is JUST TWO TERMS: n = (p-1)/2 and n = (p+1)/2!!
        # Let's check!! And at t = 1/4 (when p === 3 mod 4, m_0 = (p+1)/4, range [(p+1)/4, (3p-1)/4])
        # or t = -1/4 (when p === 1 mod 4, m_0 = (p-1)/4)!
        if p <= 31:
            print(f"    p={p:2d} (mod12={rec['p_mod_12']:2d}): "
                  f"F(1/3)={rec['1/3']['mod_p']:2d}, F(-1/3)={rec['-1/3']['mod_p']:2d} | "
                  f"F(1/4)={rec['1/4']['mod_p']:2d}, F(-1/4)={rec['-1/4']['mod_p']:2d} | "
                  f"F(1/6)={rec['1/6']['mod_p']:2d}, F(-1/6)={rec['-1/6']['mod_p']:2d}")

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_21_task3_maesaka_ono.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump({
            "primes_count": len(primes),
            "factor_table": factor_table,
            "eval_table": eval_table,
        }, fp, indent=2, ensure_ascii=False)
    print(f"\nSaved Task 21.3 full dataset to {out_path} in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    run_task3()
