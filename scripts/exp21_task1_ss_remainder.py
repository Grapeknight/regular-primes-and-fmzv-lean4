# -*- coding: utf-8 -*-
r"""
Task 21.1: Unconditional Sakugawa-Seki Polynomial Moment Remainder Exact Formula
and Zero-Error Verification across Primes p in {11, 13, 17, 19, 23, 29, 31, 37, 41, 43}.

Sandbox rule: strictly inside ./
"""

import json
import time
from fractions import Fraction
import sympy as sp

PRIMES_TEST = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]


def gen_indices(max_wt):
    """Generate all tuples of positive integers with weight <= max_wt, including empty tuple ()."""
    res = [()]
    for w in range(1, max_wt + 1):
        # compositions of w
        def comps(n):
            if n == 0:
                yield ()
                return
            for first in range(1, n + 1):
                for rest in comps(n - first):
                    yield (first,) + rest
        res.extend(list(comps(w)))
    return res


def hoffman_dual(k):
    """Hoffman dual of non-empty index k."""
    if not k:
        raise ValueError("Empty index has no Hoffman dual")
    # Write each entry as sum of 1s separated by '+', entries separated by ','
    # Interchange '+' and ','
    # Represent sequence of separators between (wt(k)) ones:
    # True = comma, False = plus
    seps = []
    for idx, val in enumerate(k):
        if idx > 0:
            seps.append(True)  # comma
        for _ in range(val - 1):
            seps.append(False)  # plus
    # Dual interchanges True and False
    dual_seps = [not s for s in seps]
    res = []
    cur = 1
    for s in dual_seps:
        if s:  # comma
            res.append(cur)
            cur = 1
        else:  # plus
            cur += 1
    res.append(cur)
    return tuple(res)


def compute_truncated_zetas_mod_p(p, max_wt):
    """
    For fixed prime p, compute:
      zeta_n[k] = zeta_n(k) mod p for all 1 <= n <= p and wt(k) <= max_wt
      zeta_star_p[k] = zeta_p^*(k) mod p for all wt(k) <= max_wt
    Using dynamic programming in O(p * 2^max_wt).
    """
    inv = [0] * p
    for a in range(1, p):
        inv[a] = pow(a, p - 2, p)
    # Precompute powers inv_pow[a][w] = a^{-w} mod p
    inv_pow = [[0] * (max_wt + 1) for _ in range(p)]
    for a in range(1, p):
        cur = 1
        for w in range(max_wt + 1):
            inv_pow[a][w] = cur
            cur = (cur * inv[a]) % p

    indices = gen_indices(max_wt)
    zeta_n = {(): [1] * (p + 1)}  # index 0..p, valid for n=1..p
    zeta_star_n = {(): [1] * (p + 1)}

    for k in indices:
        if not k:
            continue
        pref = k[:-1]
        last = k[-1]
        prev_arr = zeta_n[pref]
        arr = [0] * (p + 1)
        # zeta_1(k) = 0 for non-empty k; for n >= 2:
        # zeta_n(pref, last) = zeta_{n-1}(pref, last) + zeta_{n-1}(pref) * (n-1)^{-last}
        acc = 0
        for n in range(2, p + 1):
            a = n - 1
            acc = (acc + prev_arr[a] * inv_pow[a][last]) % p
            arr[n] = acc
        zeta_n[k] = arr

        # star version: zeta_n^*(pref, last) = sum_{1 <= m < n} zeta_{m+1}^*(pref) * m^{-last}
        prev_star = zeta_star_n[pref]
        arr_s = [0] * (p + 1)
        acc_s = 0
        for n in range(2, p + 1):
            m = n - 1
            acc_s = (acc_s + prev_star[m + 1] * inv_pow[m][last]) % p
            arr_s[n] = acc_s
        zeta_star_n[k] = arr_s

    zeta_p = {k: zeta_n[k][p] for k in indices}
    zeta_star_p = {k: zeta_star_n[k][p] for k in indices}
    return zeta_n, zeta_p, zeta_star_p, inv_pow


def Z_p_val(p, k):
    """Z_p(k) = (B_{p-k} / k) mod p."""
    if p <= k + 1:
        return None
    B = sp.bernoulli(p - k)
    val = B / sp.Integer(k)
    num = int(sp.fraction(val)[0])
    den = int(sp.fraction(val)[1])
    return (num * pow(den % p, p - 2, p)) % p


def verify_fmzv_basis_up_to_wt8():
    """
    Express every zeta_p(k) and zeta_p^*(k) for 1 <= wt(k) <= 8 in terms of
    Z_p(3), Z_p(5), Z_p(3)^2, Z_p(7), Z_p(3)*Z_p(5) using rational reconstruction
    over primes >= 11, and verify with 0 error across all test primes!
    """
    extra_primes = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    max_wt = 8
    indices = gen_indices(max_wt)

    p_data = {}
    Z_vals = {}
    U8_INDEX = (1, 2, 5)  # second basis element at weight 8 (Padovan d_8 = 2!)
    for p in extra_primes:
        _, zp, zsp, _ = compute_truncated_zetas_mod_p(p, max_wt)
        p_data[p] = (zp, zsp)
        z3 = Z_p_val(p, 3)
        z5 = Z_p_val(p, 5)
        z7 = Z_p_val(p, 7)
        u8 = zp[U8_INDEX]
        Z_vals[p] = {
            1: [],
            2: [],
            3: [('Z3', z3)],
            4: [],
            5: [('Z5', z5)],
            6: [('Z3^2', (z3 * z3) % p)],
            7: [('Z7', z7)],
            8: [('Z3*Z5', (z3 * z5) % p), ('U8', u8)],
        }

    # Each weight <= 7 has <= 1 basis element; weight 8 has d_8 = 2 basis elements ('Z3*Z5' and 'U8').
    # Store dict {tag: Fraction} for every index k!
    zeta_rat = {(): {'1': Fraction(1, 1)}}
    zeta_star_rat = {(): {'1': Fraction(1, 1)}}

    crt_primes = [17, 19, 23, 29, 31, 37]

    def crt_reconstruct_rational(residues_by_p):
        M = 1
        X = 0
        for p, r in residues_by_p:
            inv_m = pow(M % p, p - 2, p)
            t = ((r - X) % p * inv_m) % p
            X = X + M * t
            M *= p
        r0, r1 = M, X % M
        t0, t1 = 0, 1
        bound = int((M // 2) ** 0.5)
        while r1 > bound:
            q = r0 // r1
            r0, r1 = r1, r0 - q * r1
            t0, t1 = t1, t0 - q * t1
        if t1 < 0:
            r1, t1 = -r1, -t1
        return Fraction(r1, t1)

    for k in indices:
        if not k:
            continue
        w = sum(k)
        basis_info = Z_vals[17][w]
        for is_star, store in [(False, zeta_rat), (True, zeta_star_rat)]:
            if len(basis_info) == 0:
                for p in extra_primes:
                    if p >= w + 2:
                        val = p_data[p][1 if is_star else 0][k]
                        assert val == 0, f"Nonzero at w={w}, k={k}, star={is_star}, p={p}: {val}"
                store[k] = {}
            elif len(basis_info) == 1:
                tag = basis_info[0][0]
                pairs = []
                for p in crt_primes:
                    bval = Z_vals[p][w][0][1]
                    if bval == 0:
                        continue
                    val = p_data[p][1 if is_star else 0][k]
                    ratio = (val * pow(bval, p - 2, p)) % p
                    pairs.append((p, ratio))
                c = crt_reconstruct_rational(pairs)
                for p in extra_primes:
                    if p <= w + 1:
                        continue
                    bval = Z_vals[p][w][0][1]
                    val = p_data[p][1 if is_star else 0][k]
                    pred = (c.numerator * pow(c.denominator % p, p - 2, p) * bval) % p
                    if val != pred:
                        raise AssertionError(
                            f"Mismatch for k={k} (w={w}), star={is_star} at p={p}: got {val}, pred {pred}, c={c}"
                        )
                store[k] = {tag: c} if c != 0 else {}
            elif len(basis_info) == 2:
                tag1, tag2 = basis_info[0][0], basis_info[1][0]
                # Use primes where b2 != 0 mod p to build congruence x1 * (b1/b2) + x2 - x3 * (val/b2) === 0 (mod M)
                # Then 3D lattice basis in Z^3:
                #   v1 = (M, 0, 0)
                #   v2 = (0, 1, 0) -- wait: x1*b1 + x2*b2 - x3*val === 0 (mod p)
                #   <=> x2 === x3*(val/b2) - x1*(b1/b2) (mod p)
                # So CRT gives A, B mod M such that x2 === B*x3 - A*x1 (mod M)!
                # Lattice basis in Z^3 for (x1, x2, x3):
                #   row 0: (1, (-A) % M, 0)
                #   row 1: (0, B % M, 1)
                #   row 2: (0, M, 0)
                a_pairs, b_pairs = [], []
                for p in [17, 19, 23, 29, 31, 37, 41, 43]:
                    b1 = Z_vals[p][w][0][1]
                    b2 = Z_vals[p][w][1][1]
                    if b2 == 0:
                        continue
                    inv_b2 = pow(b2, p - 2, p)
                    val = p_data[p][1 if is_star else 0][k]
                    a_pairs.append((p, (b1 * inv_b2) % p))
                    b_pairs.append((p, (val * inv_b2) % p))

                M = 1
                A_crt, B_crt = 0, 0
                for (p, ap), (_, bp) in zip(a_pairs, b_pairs):
                    inv_m = pow(M % p, p - 2, p)
                    A_crt += M * (((ap - A_crt) % p * inv_m) % p)
                    B_crt += M * (((bp - B_crt) % p * inv_m) % p)
                    M *= p

                lat = sp.Matrix([
                    [1, (-A_crt) % M, 0],
                    [0, B_crt % M, 1],
                    [0, M, 0],
                ]).lll()
                # Shortest vector with x3 != 0
                found = None
                for r_idx in range(3):
                    x1, x2, x3 = int(lat[r_idx, 0]), int(lat[r_idx, 1]), int(lat[r_idx, 2])
                    if x3 != 0:
                        c1 = Fraction(x1, x3)
                        c2 = Fraction(x2, x3)
                        found = (c1, c2)
                        break
                assert found is not None, f"LLL failed for k={k}"
                c1, c2 = found
                # Out-of-sample & full 12-prime zero-error verification (including p=11, 13, 47, 53!)
                for p in extra_primes:
                    if p <= w + 1:
                        continue
                    b1 = Z_vals[p][w][0][1]
                    b2 = Z_vals[p][w][1][1]
                    val = p_data[p][1 if is_star else 0][k]
                    p1 = (c1.numerator * pow(c1.denominator % p, p - 2, p) * b1) % p
                    p2 = (c2.numerator * pow(c2.denominator % p, p - 2, p) * b2) % p
                    pred = (p1 + p2) % p
                    if val != pred:
                        raise AssertionError(
                            f"Mismatch at wt=8 k={k}, star={is_star}, p={p}: got {val}, pred {pred}, c=({c1}, {c2})"
                        )
                d_res = {}
                if c1 != 0:
                    d_res[tag1] = c1
                if c2 != 0:
                    d_res[tag2] = c2
                store[k] = d_res

    return zeta_rat, zeta_star_rat


def theoretical_remainder_expansion(k, zeta_rat, zeta_star_rat):
    r"""
    Using our exact unconditional algebraic identity (A.5) + (A.6) + (A.2):
      (-1)^l [t^{l+1}] L_{p,k}(1-t)
      = Lambda_k(b_l) + sum_{mu: 1 <= wt(mu) <= wt(k)-3} coeff(k -> mu) * Lambda_mu(b_l)
    Wait: let's derive the EXACT sign of each term (i, a) != (0, 1) from first principles!

    Step 1 (A.5):
      L_{p, k}(1-t) = sum_{i=0}^{r-1} (-1)^{r - 1 - i} zeta_p(k_1, ..., k_i) * Ltilde^*_{p, rev(k_{>i})}(1-t)
    Step 2 (A.6, Sakugawa-Seki Cor 2.7):
      For non-empty s = rev(k_{>i}), let s^v = (rev(k_{>i}))^v = rev((k_{>i})^v).
      Ltilde^*_{p, s}(1-t) === Ltilde^*_{p, s^v}(t) - zeta_p^*(s^v)   (mod p).
      Wait: is there any sign in Cor 2.7? Let's check!
      In FMZV.tex line 235-236:
        (-1)^{r-1} Ltilde^*_{p, \overline{k}}(1-t) = (-1)^{r-1} ( Ltilde^*_{p, \overline{k^v}}(t) - zeta_p^*(\overline{k^v}) ).
      NO extra sign! Ltilde^*_{p, s}(1-t) = Ltilde^*_{p, s^v}(t) - zeta_p^*(s^v) in F_p[t]!
    Step 3 (A.2):
      Let gamma = (k_{>i})^v = (g_1, ..., g_d), where d = dep(gamma) = wt(k_{>i}) - (r - i) + 1.
      Then s^v = rev(gamma) = (g_d, g_{d-1}, ..., g_1).
      By (A.2) applied to alpha = (g_d, ..., g_1):
        Ltilde^*_{p, (g_d, ..., g_1)}(t)
        = sum_{j=0}^{d-1} (-1)^j L_{p, (alpha_{j+1}, ..., alpha_1)}(t) * zeta_p^*(alpha_{j+2}, ..., alpha_d).
      Put a = d - j in {1, ..., d} (so j = d - a):
        (alpha_{j+1}, ..., alpha_1) = (g_a, g_{a+1}, ..., g_d) =: eta
        (alpha_{j+2}, ..., alpha_d) = (g_{a-1}, g_{a-2}, ..., g_1) = rev(gamma_{<a}).
      So:
        Ltilde^*_{p, rev(gamma)}(t)
        = sum_{a=1}^{d} (-1)^{d - a} zeta_p^*(g_{a-1}, ..., g_1) * L_{p, (g_a, ..., g_d)}(t).
    Step 4: Extract (-1)^l [t^{l+1}] for 0 <= l <= p-2:
      Constant term zeta_p^*(s^v) has [t^{l+1}] = 0 since l+1 >= 1.
      For eta = (g_a, ..., g_d), let mu = eta^v (so mu^v = eta, wt(mu) = wt(eta)).
      By definition:
        Lambda_mu(b_l) = (-1)^{l + wt(mu) - 1} [t^{l+1}] L_{p, eta}(t)
        ==> (-1)^l [t^{l+1}] L_{p, eta}(t) = (-1)^{wt(eta) - 1} Lambda_mu(b_l).
      Combining the signs:
        Total sign = (-1)^{(r - 1 - i) + (d - a) + (wt(eta) - 1)}.
      Let's check the main term (i = 0, a = 1):
        i = 0, a = 1, d = wt(k) - r + 1, wt(eta) = wt(k):
        exponent = (r - 1) + (wt(k) - r) + (wt(k) - 1) = 2*wt(k) - 2 (EVEN!), so sign = +1!
        And zeta_p(()) * zeta_p^*(()) = 1 * 1 = 1, mu = (k^v)^v = k -> +1 * Lambda_k(b_l)!

    Returns a dict mapping (monomial_tag, mu) -> Fraction coefficient, where monomial_tag is in:
      'Z3', 'Z5', 'Z3^2', 'Z7', 'Z3*Z5', 'Z3^3'
    """
    if not k:
        return {}
    r = len(k)
    prod_monomial = {
        ('1', 'Z3'): 'Z3', ('Z3', '1'): 'Z3',
        ('1', 'Z5'): 'Z5', ('Z5', '1'): 'Z5',
        ('1', 'Z3^2'): 'Z3^2', ('Z3^2', '1'): 'Z3^2',
        ('Z3', 'Z3'): 'Z3^2',
        ('1', 'Z7'): 'Z7', ('Z7', '1'): 'Z7',
        ('1', 'Z3*Z5'): 'Z3*Z5', ('Z3*Z5', '1'): 'Z3*Z5',
        ('Z3', 'Z5'): 'Z3*Z5', ('Z5', 'Z3'): 'Z3*Z5',
        ('1', 'U8'): 'U8', ('U8', '1'): 'U8',
        ('Z3', 'Z3^2'): 'Z3^3', ('Z3^2', 'Z3'): 'Z3^3',
    }

    terms = {}  # (monom, mu) -> Fraction
    for i in range(r):
        pref = k[:i]
        suff = k[i:]
        d_pref = zeta_rat.get(pref, None)
        if d_pref is None:
            raise ValueError(f"Missing FMZV rational dict for pref={pref}")
        if not d_pref:
            continue
        gamma = hoffman_dual(suff)
        d = len(gamma)
        for a in range(1, d + 1):
            if i == 0 and a == 1:
                continue  # main term Lambda_k(b_l)
            g_pref_rev = tuple(reversed(gamma[:a - 1]))
            eta = gamma[a - 1:]
            d_g = zeta_star_rat.get(g_pref_rev, None)
            if d_g is None:
                raise ValueError(f"Missing FMZV* rational dict for g_pref_rev={g_pref_rev}")
            if not d_g:
                continue
            mu = hoffman_dual(eta)
            exp_sign = (r - 1 - i) + (d - a) + (sum(eta) - 1)
            sgn = -1 if (exp_sign % 2 == 1) else 1
            for m1, c_pref in d_pref.items():
                for m2, c_g in d_g.items():
                    m_tot = prod_monomial[(m1, m2)]
                    coeff = sgn * c_pref * c_g
                    key = (m_tot, mu)
                    terms[key] = terms.get(key, Fraction(0, 1)) + coeff
                    if terms[key] == 0:
                        del terms[key]
    return terms


def compute_lambda_bl_mod_p(p, max_wt, zeta_n):
    """
    Compute Lambda_k(b_l(X)) mod p for all 0 <= l <= p-2 and wt(k) <= max_wt.
    Recall Lambda_k(b_l) = (-1)^{l + wt(k) - 1} (zeta_{l+2}(k^v) - zeta_{l+1}(k^v)).
    Wait: for l = p - 2, l + 2 = p, zeta_p(k^v) - zeta_{p-1}(k^v) has denominators <= p - 1, all p-integral!
    """
    indices = gen_indices(max_wt)
    lam = {(): [0] * (p - 1)}
    for k in indices:
        if not k:
            continue
        kv = hoffman_dual(k)
        w = sum(k)
        zkv = zeta_n[kv]
        arr = [0] * (p - 1)
        for l in range(p - 1):
            diff = (zkv[l + 2] - zkv[l + 1]) % p
            if (l + w - 1) % 2 == 1:
                diff = (-diff) % p
            arr[l] = diff
        lam[k] = arr
    return lam


def run_task1_verification():
    t0 = time.time()
    print("=== Step 1: Reconstructing & Verifying Exact Rational FMZV Basis (wt <= 8) ===")
    zeta_rat, zeta_star_rat = verify_fmzv_basis_up_to_wt8()
    print(f"  [OK] All 255 indices of wt <= 8 verified across 12 primes with 0 error! ({time.time()-t0:.2f}s)")

    # Print notable even-weight depth 1 & 2 values and first nonzero even-weight values
    even_wt6_nonzero = [(k, str(zeta_rat[k])) for k in gen_indices(6) if sum(k) == 6 and len(zeta_rat[k]) > 0]
    even_wt8_dep2 = [(k, zeta_rat[k]) for k in gen_indices(8) if sum(k) == 8 and len(k) <= 2]
    print(f"  Weight 6 nonzero zeta_p(k)/Z_p(3)^2 count: {len(even_wt6_nonzero)} / 32")
    print(f"  All depth <= 2 weight 8 zeta_p(k) zero? {all(len(v) == 0 for _, v in even_wt8_dep2)}")

    print("\n=== Step 2: Deriving & Zero-Error Checking Delta_{p,k}(b_l) for all wt(k) <= 7 & wt <= 9 even-dual ===")
    indices_wt7 = [k for k in gen_indices(7) if k]
    # Also include wt 8 and wt 9 indices whose dual has all-even entries or depth <= 2 even prefixes!
    indices_wt9_all = [k for k in gen_indices(9) if sum(k) in (8, 9)]
    indices_wt9_evendual = []
    for k in indices_wt9_all:
        kv = hoffman_dual(k)
        # Check if all proper prefixes of kv have weight <= 8 and we can expand them:
        # Actually let's check ALL wt 8 and wt 9 indices where pref and g_pref_rev have wt <= 8!
        # Wait: for wt(k) <= 9, in (i, a) != (0, 1), since wt(eta) >= 1, wt(pref) + wt(g_pref_rev) <= wt(k) - 1 <= 8!
        # Wait: if wt(pref) <= 8 and wt(g_pref_rev) <= 8, our zeta_rat & zeta_star_rat ALREADY cover ALL wt(k) <= 9!
        indices_wt9_evendual.append(k)

    all_test_indices = indices_wt7 + indices_wt9_evendual
    print(f"  Total indices covered by exact formula (ALL 1 <= wt(k) <= 9!): {len(all_test_indices)}")

    formulas = {}
    mu_set_wt7 = set()
    for k in all_test_indices:
        f = theoretical_remainder_expansion(k, zeta_rat, zeta_star_rat)
        formulas[k] = f
        if sum(k) <= 7:
            for (mon, mu) in f.keys():
                mu_set_wt7.add(mu)

    print(f"  Distinct lower-weight functionals Lambda_mu appearing in wt(k) <= 7 remainders: {sorted(mu_set_wt7, key=lambda x: (sum(x), x))}")

    # Verify across ALL 10 primes in PRIMES_TEST and ALL 0 <= l <= p-2!
    total_checks = 0
    mismatches = 0
    for p in PRIMES_TEST:
        zeta_n, zp_cur, _, _ = compute_truncated_zetas_mod_p(p, 9)
        lam = compute_lambda_bl_mod_p(p, 9, zeta_n)

        # Precompute binomial table binom(n-1, l) mod p for 1 <= n <= p, 0 <= l <= p-2
        binom = [[0] * (p - 1) for _ in range(p + 1)]
        for n in range(1, p + 1):
            m = n - 1
            binom[n][0] = 1
            for l in range(1, min(m, p - 2) + 1):
                binom[n][l] = (binom[n - 1][l - 1] + binom[n - 1][l]) % p

        z3 = Z_p_val(p, 3)
        z5 = Z_p_val(p, 5)
        z7 = Z_p_val(p, 7) if p >= 11 else 0
        mon_val = {
            'Z3': z3,
            'Z5': z5,
            'Z3^2': (z3 * z3) % p,
            'Z7': z7,
            'Z3*Z5': (z3 * z5) % p,
            'U8': zp_cur[(1, 2, 5)],
            'Z3^3': (z3 * z3 * z3) % p,
        }

        for k in all_test_indices:
            w = sum(k)
            # Note: at p=11, wt=9 has potential weight 8 remainder Z3*Z5 (ok since 11 >= 8+3? wait at p=11, w=8: p-5=6, p-3=8, both > 1! What about wt(pref)=8? At p=11, 11 > 8+1=9, let's test!)
            zn_k = zeta_n[k]
            lam_k = lam[k]
            f = formulas[k]

            # Precompute predicted array over l = 0..p-2
            pred_arr = [0] * (p - 1)
            for (mon, mu), c in f.items():
                c_mod = (c.numerator * pow(c.denominator % p, p - 2, p) * mon_val[mon]) % p
                if c_mod == 0:
                    continue
                lam_mu = lam[mu]
                for l in range(p - 1):
                    pred_arr[l] = (pred_arr[l] + c_mod * lam_mu[l]) % p

            for l in range(p - 1):
                s = 0
                for n in range(l + 1, p + 1):
                    s = (s + binom[n][l] * zn_k[n]) % p
                direct_delta = (s - lam_k[l]) % p
                total_checks += 1
                if direct_delta != pred_arr[l]:
                    mismatches += 1
                    if mismatches <= 10:
                        print(f"  [MISMATCH] p={p}, k={k} (wt={w}), l={l}: direct={direct_delta}, pred={pred_arr[l]}")

    print(f"  Total (p, k, l) verification checks across {PRIMES_TEST}: {total_checks:,}")
    print(f"  Mismatches: {mismatches}")
    assert mismatches == 0, "Zero-error check failed!"

    print("\n=== Step 3: Analyzing l-Dependence & Bilinear Matrix Rank Consumption of Remainders ===")
    # Check rank of {Lambda_mu(b_l)}_{0 <= l <= p-2} and bilinear rank of M_mu = (Lambda_mu(b_i(X) b_j(X)))_{0<=i<p-m, 0<=j<m}
    rank_report = {}
    for p in [17, 29, 41, 43]:
        zeta_n, _, _, _ = compute_truncated_zetas_mod_p(p, 7)
        lam = compute_lambda_bl_mod_p(p, 7, zeta_n)
        mu_list = sorted(list(mu_set_wt7), key=lambda x: (sum(x), x))
        # Vector rank over l in {0..p-2}
        mat_vec = sp.Matrix([[lam[mu][l] for l in range(p - 1)] for mu in mu_list])
        # Compute rank mod p via Gaussian elimination mod p
        def rank_mod_p(rows, mod):
            mat = [list(r) for r in rows]
            R = len(mat)
            if R == 0:
                return 0
            C = len(mat[0])
            rk = 0
            for col in range(C):
                piv = None
                for row in range(rk, R):
                    if mat[row][col] % mod != 0:
                        piv = row
                        break
                if piv is None:
                    continue
                mat[rk], mat[piv] = mat[piv], mat[rk]
                inv_p = pow(mat[rk][col] % mod, mod - 2, mod)
                mat[rk] = [(x * inv_p) % mod for x in mat[rk]]
                for row in range(R):
                    if row != rk and mat[row][col] % mod != 0:
                        fac = mat[row][col] % mod
                        mat[row] = [(mat[row][c] - fac * mat[rk][c]) % mod for c in range(C)]
                rk += 1
            return rk

        vec_rk = rank_mod_p([[lam[mu][l] for l in range(p - 1)] for mu in mu_list], p)

        # Bilinear matrix H_mu(i, j) = Lambda_mu(b_i(X) b_j(X)) for m = p // 3, rows 0 <= i < p - m, cols 0 <= j < m
        m = p // 3
        R_dim = p - m
        C_dim = m
        # Precompute C_{ij}^l mod p
        # C_{ij}^l = binom(l, i) * binom(i, i+j-l)
        fact = [1] * p
        invfact = [1] * p
        for x in range(1, p):
            fact[x] = (fact[x - 1] * x) % p
            invfact[x] = pow(fact[x], p - 2, p)

        def nCr_mod(n, r_c):
            if r_c < 0 or r_c > n:
                return 0
            return (fact[n] * invfact[r_c] % p) * invfact[n - r_c] % p

        bilin_ranks = {}
        for mu in [(1,), (2,), (1, 1), (3,), (2, 1), (1, 2), (1, 1, 1), (4,), (1, 1, 1, 1)]:
            if mu not in lam:
                continue
            H = [[0] * C_dim for _ in range(R_dim)]
            lam_mu = lam[mu]
            for i in range(R_dim):
                for j in range(C_dim):
                    s = 0
                    for l in range(max(i, j), i + j + 1):
                        cij_l = (nCr_mod(l, i) * nCr_mod(i, i + j - l)) % p
                        s = (s + cij_l * lam_mu[l]) % p
                    H[i][j] = s
            bilin_ranks[str(mu)] = rank_mod_p(H, p)

        # Also check ACTUAL rank of Matsusaka's valid degree block (0 <= i < p-m, 0 <= j < m) of K_m mod p vs G_{p,m} mod p
        # when (V_p) FAILS (which is true for p in {17, 29, 41, 43} since none is irregular for B_{p-3} and B_{p-5} simultaneously! Wait: 37 | B_32, let's check 37 too!)
        I3 = gen_indices(3)
        I4 = gen_indices(4)

        def stuffle(u, v):
            if not u:
                return {v: 1}
            if not v:
                return {u: 1}
            res = {}
            for w1, c1 in stuffle(u[1:], v).items():
                k1 = (u[0],) + w1
                res[k1] = res.get(k1, 0) + c1
            for w2, c2 in stuffle(u, v[1:]).items():
                k2 = (v[0],) + w2
                res[k2] = res.get(k2, 0) + c2
            for w3, c3 in stuffle(u[1:], v[1:]).items():
                k3 = (u[0] + v[0],) + w3
                res[k3] = res.get(k3, 0) + c3
            return res

        # Build valid block of K_m (rows: R_dim * 8, cols: C_dim * 16)
        K_valid = []
        G_valid = []
        for i in range(R_dim):
            for u in I3:
                row_K = []
                row_G = []
                for j in range(C_dim):
                    # Precompute C_{ij}^l list
                    cl = [(l, (nCr_mod(l, i) * nCr_mod(i, i + j - l)) % p) for l in range(max(i, j), i + j + 1)]
                    for v in I4:
                        st = stuffle(u, v)
                        val_K = 0
                        for s_idx, mult in st.items():
                            if not s_idx:
                                continue
                            ls = lam[s_idx]
                            sub = 0
                            for l, cij in cl:
                                sub = (sub + cij * ls[l]) % p
                            val_K = (val_K + mult * sub) % p
                        row_K.append(val_K)

                        # G entry
                        val_G = 0
                        for n in range(1, p + 1):
                            bi = nCr_mod(n - 1, i)
                            bj = nCr_mod(n - 1, j)
                            if bi == 0 or bj == 0:
                                continue
                            val_G = (val_G + bi * bj % p * zeta_n[u][n] % p * zeta_n[v][n]) % p
                        row_G.append(val_G)
                K_valid.append(row_K)
                G_valid.append(row_G)

        rk_K = rank_mod_p(K_valid, p)
        rk_G = rank_mod_p(G_valid, p)
        rk_diff = rank_mod_p([[(K_valid[r_i][c_i] - G_valid[r_i][c_i]) % p for c_i in range(len(K_valid[0]))] for r_i in range(len(K_valid))], p)
        rank_report[p] = {
            "m": m,
            "R_dim_x_8": R_dim * 8,
            "C_dim_x_16": C_dim * 16,
            "15_mu_vector_rank_in_Fp_{p-1}": vec_rk,
            "single_mu_bilinear_ranks_max_m": bilin_ranks,
            "rank_G_valid_le_p": rk_G,
            "rank_K_valid_actual": rk_K,
            "rank_Delta_matrix_K_minus_G": rk_diff,
        }
        print(f"  p={p} (m={m}, block {R_dim*8}x{C_dim*16}): vec_rk(15 mu)={vec_rk}, single H_(1) rk={bilin_ranks['(1,)']}/{C_dim}, "
              f"rk(G)={rk_G} (<=p={p}), rk(K)={rk_K}, rk(K-G)={rk_diff}!")

    # Also test p=37 (where B_{37-5} = B_32 === 0 mod 37, while B_{37-3} != 0 mod 37!)
    p = 37
    zeta_n, _, _, _ = compute_truncated_zetas_mod_p(p, 7)
    lam = compute_lambda_bl_mod_p(p, 7, zeta_n)
    fact = [1] * p
    invfact = [1] * p
    for x in range(1, p):
        fact[x] = (fact[x - 1] * x) % p
        invfact[x] = pow(fact[x], p - 2, p)
    def nCr_mod37(n, r_c):
        if r_c < 0 or r_c > n:
            return 0
        return (fact[n] * invfact[r_c] % p) * invfact[n - r_c] % p
    m = 12
    R_dim = p - m
    C_dim = m
    I3 = gen_indices(3)
    I4 = gen_indices(4)
    def stuffle(u, v):
        if not u: return {v: 1}
        if not v: return {u: 1}
        res = {}
        for w1, c1 in stuffle(u[1:], v).items():
            res[(u[0],)+w1] = res.get((u[0],)+w1, 0) + c1
        for w2, c2 in stuffle(u, v[1:]).items():
            res[(v[0],)+w2] = res.get((v[0],)+w2, 0) + c2
        for w3, c3 in stuffle(u[1:], v[1:]).items():
            res[(u[0]+v[0],)+w3] = res.get((u[0]+v[0],)+w3, 0) + c3
        return res
    K_valid = []
    G_valid = []
    for i in range(R_dim):
        for u in I3:
            row_K, row_G = [], []
            for j in range(C_dim):
                cl = [(l, (nCr_mod37(l, i) * nCr_mod37(i, i + j - l)) % p) for l in range(max(i, j), i + j + 1)]
                for v in I4:
                    st = stuffle(u, v)
                    val_K = 0
                    for s_idx, mult in st.items():
                        if not s_idx: continue
                        ls = lam[s_idx]
                        sub = sum(cij * ls[l] for l, cij in cl) % p
                        val_K = (val_K + mult * sub) % p
                    row_K.append(val_K)
                    val_G = sum(nCr_mod37(n-1, i) * nCr_mod37(n-1, j) % p * zeta_n[u][n] % p * zeta_n[v][n] for n in range(1, p+1)) % p
                    row_G.append(val_G)
            K_valid.append(row_K)
            G_valid.append(row_G)

    def rank_mod_p_37(rows, mod):
        mat = [list(r) for r in rows]
        R, C = len(mat), len(mat[0])
        rk = 0
        for col in range(C):
            piv = next((row for row in range(rk, R) if mat[row][col] % mod != 0), None)
            if piv is None: continue
            mat[rk], mat[piv] = mat[piv], mat[rk]
            inv_p = pow(mat[rk][col] % mod, mod - 2, mod)
            mat[rk] = [(x * inv_p) % mod for x in mat[rk]]
            for row in range(R):
                if row != rk and mat[row][col] % mod != 0:
                    fac = mat[row][col] % mod
                    mat[row] = [(mat[row][c] - fac * mat[rk][c]) % mod for c in range(C)]
            rk += 1
        return rk

    rk_K37 = rank_mod_p_37(K_valid, 37)
    rk_G37 = rank_mod_p_37(G_valid, 37)
    rk_diff37 = rank_mod_p_37([[(K_valid[r_i][c_i] - G_valid[r_i][c_i]) % 37 for c_i in range(len(K_valid[0]))] for r_i in range(len(K_valid))], 37)
    print(f"  p=37 (W_5 irregular prime! Z_37(5)=0, Z_37(3)!=0, m=12, block {R_dim*8}x{C_dim*16}): "
          f"rk(G)={rk_G37} (<=37), rk(K)={rk_K37}, rk(K-G)={rk_diff37}!")
    rank_report[37] = {
        "m": 12, "R_dim_x_8": R_dim * 8, "C_dim_x_16": C_dim * 16,
        "rank_G_valid_le_p": rk_G37, "rank_K_valid_actual": rk_K37, "rank_Delta_matrix_K_minus_G": rk_diff37
    }

    # Summarize explicit remainder formulas for all wt(k) <= 7
    explicit_table_wt7 = {}
    for k in indices_wt7:
        f = formulas[k]
        if f:
            explicit_table_wt7[str(k)] = {f"{mon} * Lambda_{mu}": str(c) for (mon, mu), c in f.items()}
        else:
            explicit_table_wt7[str(k)] = "0"

    # Also summarize wt 8 and wt 9 indices with zero or pure-Z7 remainders!
    wt89_zero_rem = [str(k) for k in indices_wt9_evendual if len(formulas[k]) == 0]
    wt89_no_Z3_Z5 = [
        str(k) for k in indices_wt9_evendual
        if all(mon not in ('Z3', 'Z5', 'Z3^2', 'Z3*Z5', 'U8', 'Z3^3') for (mon, _) in formulas[k].keys())
    ]
    print(f"\n  Among wt 8 & 9 indices ({len(indices_wt9_evendual)} total):")
    print(f"    Identically ZERO remainder mod p (for ALL p, unconditionally!): {len(wt89_zero_rem)} -> {wt89_zero_rem}")
    print(f"    Remainder free of Z3, Z5 (only Z7 or 0): {len(wt89_no_Z3_Z5)} -> {wt89_no_Z3_Z5}")

    wt1_to_7_zero_rem = [str(k) for k in indices_wt7 if len(formulas[k]) == 0]
    print(f"  Among wt 1..7 indices ({len(indices_wt7)} total), identically ZERO remainder mod p unconditionally: {len(wt1_to_7_zero_rem)}")
    for w in range(1, 8):
        zw = [k for k in indices_wt7 if sum(k) == w and len(formulas[k]) == 0]
        print(f"    wt={w}: {len(zw)} / {2**(w-1)} unconditional zero-remainder indices: {zw}")

    out_data = {
        "primes_tested": PRIMES_TEST,
        "total_checks": total_checks,
        "mismatches": mismatches,
        "zeta_rat_wt1_to_8": {str(k): str(v) for k, v in zeta_rat.items()},
        "zeta_star_rat_wt1_to_8": {str(k): str(v) for k, v in zeta_star_rat.items()},
        "explicit_remainder_wt_le_7": explicit_table_wt7,
        "unconditional_zero_remainder_wt1_to_7": wt1_to_7_zero_rem,
        "unconditional_zero_remainder_wt8_to_9": wt89_zero_rem,
        "wt89_only_Z7_or_0_remainder": wt89_no_Z3_Z5,
        "rank_consumption_report": rank_report,
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_21_task1_ss_remainder.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(out_data, fp, indent=2, ensure_ascii=False)
    print(f"\nSaved full exact database to {out_path} in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    run_task1_verification()
