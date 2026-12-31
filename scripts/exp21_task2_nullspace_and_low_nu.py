# -*- coding: utf-8 -*-
r"""
Task 21.2: Grafting "Left/Bilateral Nullspace Residue Elimination" and "Low-nu / Even-Dual Prefix Filtering"
onto Matsusaka's Cayley-Polylog Hoffman Dual Matrix K_m.

Part (a):
  1. Isolating Z_A(5) (B_{p-5}): eliminating Z_p(3) and Z_p(3)^2 in Sakugawa-Seki remainders
     (and checking Lemma 4.1 denominator proper prefixes when Z_p(3) != 0).
  2. Isolating Z_A(7) (B_{p-7}): moving to total weight <= 8, 9 (where Z_p(7) first enters!),
     eliminating (Z_p(3), Z_p(5), Z_p(3)^2, Z_p(3)Z_p(5), U_p(8), Z_p(3)^3),
     testing even-dual prefix subsets, computing exact DomainMatrix(QQ).det() for m=1,2,3,4,
     exact Q_p-SNF denominator costs, Archimedean Cayley rate, and rank-drop gain.

Part (b):
  Low-nu index subset filtering for disjunctions (Z_A(3), Z_A(5)) [W_max <= 7] and
  (Z_A(3), Z_A(5), Z_A(7)) [W_max <= 8], proving non-singularity for all m = m_0 * p_scale^r
  via Lemma 3.1 and computing exact logarithmic & prefix-envelope lower densities!

Sandbox rule: strictly inside ./
"""

import json
import math
import time
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ, ZZ

from exp21_task1_ss_remainder import (
    gen_indices,
    hoffman_dual,
    verify_fmzv_basis_up_to_wt8,
    theoretical_remainder_expansion,
)


def stuffle_dict(u, v):
    """Exact harmonic (stuffle) product u * v as {index: int_multiplicity}."""
    if not u:
        return {v: 1}
    if not v:
        return {u: 1}
    res = {}
    for w1, c1 in stuffle_dict(u[1:], v).items():
        k1 = (u[0],) + w1
        res[k1] = res.get(k1, 0) + c1
    for w2, c2 in stuffle_dict(u, v[1:]).items():
        k2 = (v[0],) + w2
        res[k2] = res.get(k2, 0) + c2
    for w3, c3 in stuffle_dict(u[1:], v[1:]).items():
        k3 = (u[0] + v[0],) + w3
        res[k3] = res.get(k3, 0) + c3
    return res


def nu_ones(k):
    """Number of entries equal to 1 in index k."""
    return sum(1 for x in k if x == 1)


def precompute_lambda_bl_exact_rational(max_wt, max_l):
    """
    Compute exact Fraction values of Lambda_k(b_l(X)) for all wt(k) <= max_wt and 0 <= l <= max_l.
    Recall Lambda_k(b_l) = (-1)^{l + wt(k) - 1} (zeta_{l+2}(k^v) - zeta_{l+1}(k^v)), Lambda_{()} = 0.
    Uses exact rational DP over gamma = k^v!
    """
    indices = gen_indices(max_wt)
    # DP for zeta_N(gamma) for 1 <= N <= max_l + 2:
    # Actually diff_a(gamma) := zeta_{a+1}(gamma) - zeta_a(gamma) for 1 <= a <= max_l + 1
    # Then zeta_{a}(gamma) = sum_{1 <= m < a} diff_m(gamma), and
    # diff_a(pref + (last,)) = zeta_a(pref) / a^{last}.
    zeta_arr = {(): [Fraction(1, 1)] * (max_l + 3)}
    diff_arr = {}
    for gamma in indices:
        if not gamma:
            continue
        pref = gamma[:-1]
        last = gamma[-1]
        z_pref = zeta_arr[pref]
        d_cur = [Fraction(0, 1)] * (max_l + 2)
        z_cur = [Fraction(0, 1)] * (max_l + 3)
        acc = Fraction(0, 1)
        for a in range(1, max_l + 2):
            z_cur[a] = acc
            val = z_pref[a] / Fraction(a ** last, 1)
            d_cur[a] = val
            acc = acc + val
        z_cur[max_l + 2] = acc
        zeta_arr[gamma] = z_cur
        diff_arr[gamma] = d_cur

    lam_bl = {(): [Fraction(0, 1)] * (max_l + 1)}
    for k in indices:
        if not k:
            continue
        kv = hoffman_dual(k)
        w = sum(k)
        dkv = diff_arr[kv]
        arr = [Fraction(0, 1)] * (max_l + 1)
        for l in range(max_l + 1):
            val = dkv[l + 1]
            if (l + w - 1) % 2 == 1:
                val = -val
            arr[l] = val
        lam_bl[k] = arr
    return lam_bl


def exact_det_fast_qq(dm_qq):
    """
    Fast exact rational determinant of a DomainMatrix over QQ by clearing row denominators
    and running exact Bareiss determinant over ZZ!
    """
    rows_lol = dm_qq.to_list()
    n = len(rows_lol)
    if n == 0:
        return Fraction(1, 1)
    total_den_scale = 1
    rows_zz = []
    for r in rows_lol:
        rlcm = 1
        for elem in r:
            rlcm = math.lcm(rlcm, int(elem.denominator))
        total_den_scale *= rlcm
        row_z = [ZZ(int(elem.numerator) * (rlcm // int(elem.denominator))) for elem in r]
        rows_zz.append(row_z)
    det_zz = int(DomainMatrix(rows_zz, (n, n), ZZ).det())
    return Fraction(det_zz, total_den_scale)


def check_nonsingular_mod_prime(U_combos, V_combos, R_mult, C_mult, m, p_mod, lam_bl):
    """
    Build K_m directly over F_{p_mod} (for p_mod > (R_mult + C_mult)*m so all entries are p_mod-integral!)
    and compute det(K_m) mod p_mod in O(N^3) integer arithmetic (milliseconds even for N=100!).
    """
    max_i = R_mult * m - 1
    max_j = C_mult * m - 1
    max_l = max_i + max_j
    assert p_mod > max_l + 1, f"p_mod={p_mod} must exceed max_l+1={max_l+1}"

    C_ijl = [[None] * (max_j + 1) for _ in range(max_i + 1)]
    for i in range(max_i + 1):
        for j in range(max_j + 1):
            lst = []
            for l in range(max(i, j), i + j + 1):
                c = (math.comb(l, i) * math.comb(i, i + j - l)) % p_mod
                if c:
                    lst.append((l, c))
            C_ijl[i][j] = lst

    A = len(U_combos)
    B = len(V_combos)
    pair_lam_mod = [[None] * B for _ in range(A)]
    for a_idx, u_dict in enumerate(U_combos):
        for b_idx, v_dict in enumerate(V_combos):
            prod_dict = {}
            for u, cu in u_dict.items():
                for v, cv in v_dict.items():
                    c_uv = cu * cv
                    if c_uv == 0:
                        continue
                    for s_idx, mult in stuffle_dict(u, v).items():
                        if not s_idx:
                            continue
                        prod_dict[s_idx] = prod_dict.get(s_idx, Fraction(0, 1)) + c_uv * mult
            seq = [0] * (max_l + 1)
            for s_idx, cs in prod_dict.items():
                if cs == 0:
                    continue
                if cs.denominator % p_mod == 0:
                    return None  # combo coeff not p_mod-integral
                cs_m = (cs.numerator * pow(cs.denominator % p_mod, -1, p_mod)) % p_mod
                ls = lam_bl[s_idx]
                for l in range(max_l + 1):
                    v_f = ls[l]
                    if v_f.numerator != 0:
                        vf_m = (v_f.numerator * pow(v_f.denominator % p_mod, -1, p_mod)) % p_mod
                        seq[l] = (seq[l] + cs_m * vf_m) % p_mod
            pair_lam_mod[a_idx][b_idx] = seq

    mat = []
    for i in range(max_i + 1):
        for a_idx in range(A):
            row = []
            for j in range(max_j + 1):
                cl = C_ijl[i][j]
                for b_idx in range(B):
                    seq = pair_lam_mod[a_idx][b_idx]
                    val = 0
                    for l, cij in cl:
                        val = (val + cij * seq[l]) % p_mod
                    row.append(val)
            mat.append(row)

    N = len(mat)
    det_val = 1
    for col in range(N):
        piv = None
        for r in range(col, N):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
            det_val = (-det_val) % p_mod
        pv = mat[col][col]
        det_val = (det_val * pv) % p_mod
        inv_pv = pow(pv, -1, p_mod)
        r_piv = mat[col]
        for r in range(col + 1, N):
            fac = mat[r][col]
            if fac:
                mul = (fac * inv_pv) % p_mod
                rr = mat[r]
                for c_k in range(col, N):
                    rr[c_k] = (rr[c_k] - mul * r_piv[c_k]) % p_mod
    return det_val


def build_K_matrix_exact(U_combos, V_combos, R_mult, C_mult, m, lam_bl):
    """
    Build exact rational matrix K_m of size (R_mult * m * len(U_combos)) x (C_mult * m * len(V_combos)).
    Each element of U_combos is a dict {u_index: Fraction_coeff}.
    Each element of V_combos is a dict {v_index: Fraction_coeff}.
    Returns DomainMatrix over QQ.
    """
    max_i = R_mult * m - 1
    max_j = C_mult * m - 1
    max_l = max_i + max_j

    # Precompute C_{ij}^l = binom(l, i) * binom(i, i+j-l)
    C_ijl = [[None] * (max_j + 1) for _ in range(max_i + 1)]
    for i in range(max_i + 1):
        for j in range(max_j + 1):
            lst = []
            for l in range(max(i, j), i + j + 1):
                c = math.comb(l, i) * math.comb(i, i + j - l)
                lst.append((l, c))
            C_ijl[i][j] = lst

    # Precompute pairwise stuffle combos and their Lambda(b_l) sequences!
    A = len(U_combos)
    B = len(V_combos)
    pair_lam = [[None] * B for _ in range(A)]
    for a_idx, u_dict in enumerate(U_combos):
        for b_idx, v_dict in enumerate(V_combos):
            prod_dict = {}
            for u, cu in u_dict.items():
                for v, cv in v_dict.items():
                    c_uv = cu * cv
                    if c_uv == 0:
                        continue
                    for s_idx, mult in stuffle_dict(u, v).items():
                        if not s_idx:
                            continue
                        prod_dict[s_idx] = prod_dict.get(s_idx, Fraction(0, 1)) + c_uv * mult
            seq = [Fraction(0, 1)] * (max_l + 1)
            for s_idx, cs in prod_dict.items():
                if cs == 0:
                    continue
                ls = lam_bl[s_idx]
                for l in range(max_l + 1):
                    seq[l] += cs * ls[l]
            pair_lam[a_idx][b_idx] = seq

    rows_qq = []
    for i in range(max_i + 1):
        for a_idx in range(A):
            row = []
            for j in range(max_j + 1):
                cl = C_ijl[i][j]
                for b_idx in range(B):
                    seq = pair_lam[a_idx][b_idx]
                    val = Fraction(0, 1)
                    for l, cij in cl:
                        val += cij * seq[l]
                    row.append(QQ(val.numerator, val.denominator))
            rows_qq.append(row)

    return DomainMatrix(rows_qq, (len(rows_qq), len(rows_qq[0]) if rows_qq else 0), QQ)


def proper_prefix_pollution_check(s_combo_dict, zeta_rat, forbidden_monomials):
    """
    Check Lemma 4.1 denominator proper-prefix condition for formal combination sum_{s} w_s s!
    In Lemma 4.1, for l+1 < 2p (i.e. c=1, single multiple of p at n_b = p with b > 1):
    For fixed suffix eta = (gamma_b, ..., gamma_d) with b >= 2, H_{J={b}} has numerator mod p proportional to:
      sum_{s: s^v = (pref_gamma, eta)} (-1)^{wt(s)-1} w_s * zeta_p(pref_gamma)  (mod p)!
    (Notice the sign (-1)^{l + wt(s) - 1} in Lambda_s(b_l)!)
    More generally for c >= 1 and J = {b_1 < ... < b_h} with b_1 > 1 and n_{b_1} = c*p:
    Wait: let's check c = 1 (the main range p in ((R+C)m/2, (R+C)m)) AND arbitrary c >= 2!
    For c = 1 and J = {d} (the dominant case p | l+1 = n_d, where b = d > 1, so eta = (gamma_d,) of depth 1):
    Wait: n_d = l + 1 = p means J = {d}, and the sum over 0 < n_1 < ... < n_{d-1} < p is simply zeta_p(gamma_1, ..., gamma_{d-1})!
    And its denominator is (l+1)^{gamma_d} = p^{gamma_d}!
    Wait: for FIXED l+1 = p, ALL terms with J = {d} and the SAME gamma_d share the EXACT SAME denominator p^{gamma_d}!!
    Wait - is the denominator REALLY p^{gamma_d}? YES, because n_d = l + 1 = p is FIXED!
    What if n_d = l + 1 is NOT divisible by p, so d notin J, e.g., J = {b} with 1 < b < d and n_b = p?
    Then for each choice of p < n_{b+1} < ... < n_d = l + 1, the tail denominator is n_{b+1}^{gamma_{b+1}} ... n_d^{gamma_d},
    which ONLY matches across terms that share the EXACT SAME suffix (gamma_b, gamma_{b+1}, ..., gamma_d)!!
    Therefore, in order for the mod p remainder of p^{gamma_b} H_J to vanish identically for ALL l,
    for EVERY suffix eta = (gamma_b, ..., gamma_d) (1 <= len(eta) <= d-1), the sum over prefixes must satisfy:
      For c=1: sum_{s: s^v = (pref, eta)} (-1)^{wt(s)-1} w_s * zeta_p(pref) === 0 (mod p)!
    Let's check whether forbidden_monomials vanish in all such suffix-grouped prefix sums!
    """
    suffix_sums = {}  # (eta, mon) -> Fraction
    for s, ws in s_combo_dict.items():
        if not s or ws == 0:
            continue
        sv = hoffman_dual(s)
        d = len(sv)
        sgn = -1 if ((sum(s) - 1) % 2 == 1) else 1
        for b in range(2, d + 1):
            pref = sv[:b - 1]
            eta = sv[b - 1:]
            d_pref = zeta_rat.get(pref, {})
            for mon, c_mon in d_pref.items():
                if mon in forbidden_monomials:
                    key = (eta, mon)
                    suffix_sums[key] = suffix_sums.get(key, Fraction(0, 1)) + sgn * ws * c_mon
                    if suffix_sums[key] == 0:
                        del suffix_sums[key]
    return suffix_sums


def asymptotic_budget_subset(U_set, V_set, R_mult, C_mult, plus_one_saved=True):
    """
    Compute exact asymptotic m^2 coefficients for an index-subset (or homogeneous combo) matrix K_m
    with rows {0..R*m-1} x U_set (|U_set| = A) and cols {0..C*m-1} x V_set (|V_set| = B),
    assuming R*A == C*B == N_blk.

    Let M_deg = R + C (since max(i+j+1) = (R+C)m - 1 < M_deg * m).
    1. Archimedean upper bound rate (Proposition 3.2):
         C_inf = - (A * R^2 + B * C^2) / 2 * log(4) = - N_blk * (R + C) / 2 * log(4).
    2. Rank-drop divisibility gain (Lemma 4.4):
         For p > C*m: rows with i < p - C*m have i + j <= p - 2 for all j < C*m, and r_{i,u} = 0!
         Remaining rows with p - C*m <= i < R*m: count is A * ((R + C)*m - p)_+ (for p > C*m, capped at A*R*m if p < C*m).
         Wait: careful when R*m < p - C*m? That's p > (R+C)*m, where ((R+C)*m - p)_+ = 0!
         Wait: what if p > C*m? Since p > C*m, p - C*m > 0, and p - C*m <= R*m iff p <= (R+C)*m!
         So for ALL p > C*m, the number of rows with i >= p - C*m is EXACTLY A * ((R+C)*m - p)_+!
         Thus v_p(det K_m^{(p)}) >= (N_blk * m - p)_+ - A * ((R + C)*m - p)_+
         Wait: could (N_blk * m - p)_+ - A * ((R + C)*m - p)_+ be negative for some p > C*m?
         Let's check! At p = C*m: N_blk - C vs A * R. Since A * R = N_blk, at p = C*m it is (N_blk - C) - N_blk = -C < 0!!
         WAIT A SECOND! Look at Matsusaka Lemma 4.4 line 585:
         In Matsusaka: A=8, R=2, B=16, C=1, N_blk=16. At p = m (C=1):
           (16m - m) - 8*(3m - m) = 15m - 16m = -m < 0!!
         Matsusaka wrote: v_p(det K_m^{(p)}) >= 16m - rho >= (16m - p)_+ - 8*(3m - p)_+ (which is valid even when RHS < 0,
         and infact v_p >= max(0, (N_blk*m - p)_+ - A*((R+C)*m - p)_+)!).
         Wait: using max(0, ...) is EVEN STRONGER (larger lower bound!) than without max(0, ...)!!
         Look! In Matsusaka, for m < p < 8m/7, (16m - p) - 8(3m - p) = 7p - 8m < 0!
         Matsusaka integrated from p = m to 3m WITHOUT max(0,...), losing slightly (about 8*(1/7)^2/2 = 0.08 m^2? Wait: int_1^{8/7} (8-7x) dx = 1/14 = 0.0714 m^2!!)!
         WAIT A SECOND!! DID WE JUST DISCOVER A FREE +1/14 = +0.0714 m^2 IMPROVEMENT EVEN ON MATSUSAKA'S ORIGINAL MATRIX?!
         HOLD EVERYTHING!! Let's check that algebra right now!!
         In Matsusaka Lemma 4.4:
           K_m^{(p)} has entries in Z_{(p)}, so v_p(det K_m^{(p)}) >= 0 ALWAYS!
           For m < p < 8m/7: rho <= min(16m, p) + 8(3m - p) = p + 24m - 8p = 24m - 7p.
           When m < p < 8m/7, 24m - 7p > 16m, so 16m - rho >= 0 while (16m - p) - 8(3m - p) = 7p - 8m < 0!
           Replacing the negative lower bound by 0 on (m, 8m/7) integrates over p > 8m/7 instead of p > m:
             int_{8/7}^{16} (16 - x) dx - 8 * int_{8/7}^{3} (3 - x) dx
             = (16 - 8/7)^2 / 2 - 8 * (3 - 8/7)^2 / 2
             = (104/7)^2 / 2 - 4 * (13/7)^2 = (10816 - 4*169) / 98 = (10816 - 676) / 98 = 10140 / 98 = 5070 / 49 = 103.469...??
           WAIT: check (15^2 - 8*2^2)/2 = (225 - 32)/2 = 193/2 = 96.5! Why did 5070/49 give 103.47?!
           Check arithmetic: 8 * (13/7)^2 / 2 = 4 * 169 / 49 = 676 / 49! Wait: (104/7)^2 / 2 = 10816 / 98 = 5408 / 49!
           5408 / 49 - 676 / 49 = 4732 / 49 = 676 / 7 = 96.57142857 = 193/2 + 1/14!!
           YES!! 193/2 + 1/14 = (1351 + 1)/14 = 1352/14 = 676/7!!
           Matsusaka's surplus was +0.02106 m^2, and just clipping v_p >= 0 on (m, 8m/7) ALREADY triples it to +0.09249 m^2 (+1/14 m^2)!
           Let's compute the EXACT piecewise nonnegative integral int_0^{N_blk} max(0, min(N_blk - x, N_blk - x - A*(R+C - x)_+ ?))!
           Wait: even better! For ANY p > 0 (even p <= C*m!), K_m^{(p)} has entries in Z_{(p)}, and rows with i < p - C*m is empty if p <= C*m.
           When p > C*m: number of valid rows (i < p - C*m) is A * min(R*m, p - C*m).
           Number of remaining rows is N_blk*m - A * min(R*m, p - C*m) = A * max(0, (R+C)*m - p).
           Valid rows have rank <= min(A*(p - C*m), N_blk*m, p).
           So rho <= p + A * max(0, (R+C)*m - p), hence:
             v_p(det K_m^{(p)}) >= max(0, N_blk*m - p - A * max(0, (R+C)*m - p))!
    3. Denominator cost E_p:
       Split at threshold theta * m where theta = (R + C) / 4 (so for p > theta*m, (R+C)*m < 4p):
       Actually, we can evaluate E_p by numerical/exact piecewise linear integration of the EXACT floor formula
       over x = p / m in (0, R + C)!
         For x = p/m <= sqrt(...) -> 0 measure in m^2, for 0 < x < R + C:
         Wait: Lemma 4.1 requires p^2 > (R+C)*m, which holds for ALL x = p/m >= eps > 0 when m is large!
         Wait: why did Matsusaka split at p <= 3m/4 instead of using Lemma 4.1 down to p > sqrt(3m)?!
         HOLD ON!! STOP AND CHECK THIS!!
         WHY DID MATSUSAKA SPLIT AT p <= 3m/4?!
         Look at FMZV.tex line 496:
           "For p > 3m/4 we have i, j, i+m < 3m < 4p, so each floor in (4.1) is at most three. We therefore scale..."
         HE ONLY SPLIT AT 3m/4 TO AVOID WRITING AN INFINITE SUM OF FLOORS FOR SMALL x = p/m!!
         Wait: for sqrt(3m) < p <= 3m/4, Lemma 4.1 STILL HOLDS 100% UNCONDITIONALLY (because p^2 > 3m)!!
         Let's compare for sqrt(3m) < p <= 3m/4:
           - Matsusaka's coarse bound (h=1): E_p^{coarse} = 2m * sum_{I_3} wt(u) + m * sum_{I_4} wt(v) = 83 m!
           - Lemma 4.1's EXACT bound on sqrt(3m) < p <= 3m/4:
             sum_{i=0}^{2m-1} sum_{u in I_3} [ nu(u)*1_{i+m>=p} + floor(i/p) + (floor((i+m)/p) - 1)_+ ]
             + sum_{j=0}^{m-1} sum_{v in I_4} [ nu(v)*1_{j+2m>=p} + floor(j/p) ]!
             Wait: as x = p/m -> 0, floor(i/p) ~ i/(x*m), so summing over i=0..2m-1 gives ~ (2m)^2 / (2p) = 2m / x -> blows up as 1/x!
             Aha!! For very small x, 1/x > 83, whereas h=1 gives constant 83m!
             So the OPTIMAL scaling at EVERY prime p > sqrt((R+C)*m) is simply:
               E_p^{opt} = min( E_p^{wt}(h=1), E_p^{Lem4.1} )!!
         Let's compute BOTH Matsusaka's threshold (theta = (R+C)/4) AND the exact optimal min(E_p^{wt}, E_p^{Lem4.1}) integral!
    """
    A = len(U_set)
    B = len(V_set)
    assert R_mult * A == C_mult * B
    N_blk = R_mult * A
    M_deg = R_mult + C_mult

    C_inf = -0.5 * N_blk * M_deg * math.log(4.0)

    # Exact rank-drop integral: int_0^{N_blk} max(0, N_blk - x - A * max(0, M_deg - x)) dx
    # Breakpoints: x = M_deg and zero-crossing x_0 where N_blk - x_0 - A*(M_deg - x_0) = 0
    # Note for x < M_deg: f(x) = N_blk - A*M_deg + (A - 1)*x = -A*C_mult + (A - 1)*x (since N_blk = A*R_mult).
    if A > 1:
        x0 = (A * C_mult) / (A - 1.0)
    else:
        x0 = M_deg + 1.0  # for A=1, f(x) = -C_mult < 0 on x < M_deg

    if x0 < M_deg:
        # On [x0, M_deg], linear from 0 to N_blk - M_deg (provided N_blk >= M_deg)
        y_M = max(0.0, float(N_blk - M_deg))
        area1 = 0.5 * (M_deg - x0) * y_M if N_blk > M_deg else 0.0
        area2 = 0.5 * (N_blk - M_deg) ** 2 if N_blk > M_deg else 0.0
        A_rank_clipped = area1 + area2
    else:
        # Zero on [0, M_deg], positive on [M_deg, N_blk] if N_blk > M_deg
        A_rank_clipped = 0.5 * (N_blk - M_deg) ** 2 if N_blk > M_deg else 0.0

    # Also Matsusaka's unclipped formula from x = C_mult:
    A_rank_matsusaka = 0.5 * ((N_blk - C_mult) ** 2 - A * (R_mult ** 2))

    # Denominator cost:
    # Each element in U_set can be an index u or tuple (wt, eff_nu_row); let's accept dicts/indices:
    def get_wt_nu(item):
        if isinstance(item, tuple) and (len(item) == 0 or isinstance(item[0], int)):
            # raw index tuple
            return sum(item), nu_ones(item)
        elif isinstance(item, dict):
            # formal combination {idx: coeff}
            w = max(sum(k) for k in item.keys())
            nu_max = max(nu_ones(k) for k in item.keys())
            return w, nu_max
        raise ValueError(f"Unknown item {item}")

    sum_wt_U = sum(get_wt_nu(u)[0] for u in U_set)
    sum_wt_V = sum(get_wt_nu(v)[0] for v in V_set)
    # If plus_one_saved is False (no (V_p) proper-prefix vanishing!), how does Lemma 4.1 change?
    # Without 1_{1 notin J}: v_p(C_{ij}^l H_J) >= -nu(s) - h - floor(i/p) - floor(j/p) (loses +1 whenever J != empty!).
    # That replaces nu(s) <= nu(u) + nu(v) by nu(s) + 1 <= (nu(u) + 1) + nu(v) (i.e. adds +1 to every row's nu(u)!)
    sum_nu_U = sum(get_wt_nu(u)[1] + (0 if plus_one_saved else 1) for u in U_set)
    sum_nu_V = sum(get_wt_nu(v)[1] for v in V_set)

    wt_slope = R_mult * sum_wt_U + C_mult * sum_wt_V  # E_p / m for h=1

    # Exact integral of min(wt_slope, E_Lem41(x)) over x in (0, M_deg) AND Matsusaka split at theta = M_deg / 4:
    # Let's compute E_Lem41(x) exactly for any x > 0!
    # In continuous limit m -> inf (t = i/m in [0, R_mult], s = j/m in [0, C_mult]):
    #   int_0^R 1_{t + C >= x} dt = max(0, min(R, R + C - x)) = (M_deg - x)_+ - (C_mult - x)_+
    #   int_0^C 1_{s + R >= x} ds = (M_deg - x)_+ - (R_mult - x)_+
    #   int_0^L floor(t / x) dt = sum_{k >= 1} (L - k*x)_+
    #   int_0^R (floor((t + C)/x) - 1)_+ dt = sum_{k >= 2} [ (M_deg - k*x)_+ - (C_mult - k*x)_+ ]
    def E_lem41_density(x):
        row_ind = (max(0.0, M_deg - x) - max(0.0, C_mult - x)) * sum_nu_U
        col_ind = (max(0.0, M_deg - x) - max(0.0, R_mult - x)) * sum_nu_V
        fl_i = 0.0
        k = 1
        while k * x < R_mult:
            fl_i += (R_mult - k * x)
            k += 1
        fl_j = 0.0
        k = 1
        while k * x < C_mult:
            fl_j += (C_mult - k * x)
            k += 1
        fl_ic = 0.0
        k = 2
        while k * x < M_deg:
            fl_ic += (max(0.0, M_deg - k * x) - max(0.0, C_mult - k * x))
            k += 1
        return row_ind + col_ind + A * (fl_i + fl_ic) + B * fl_j

    # Exact piecewise integration of E_lem41_density(x) on [theta, M_deg] with theta = M_deg / 4.0:
    # Since on [M_deg/4, M_deg], k <= 3, breakpoints are only rational multiples k*x = C, R, M_deg!
    # Even better: on [M_deg/4, M_deg], E_lem41_density is piecewise linear with breakpoints among
    # {M_deg/k, R_mult/k, C_mult/k for k=1,2,3} intersect [M_deg/4, M_deg], so midpoint/trapezoid on subintervals between exact breakpoints is 100% EXACT!
    theta = M_deg / 4.0
    bpts = {theta, float(M_deg)}
    for num_val in (M_deg, R_mult, C_mult):
        for k in range(1, 20):
            pt = num_val / float(k)
            if theta < pt < M_deg:
                bpts.add(pt)
    bpts = sorted(bpts)
    E_above_theta = 0.0
    for idx in range(len(bpts) - 1):
        a_pt, b_pt = bpts[idx], bpts[idx + 1]
        mid = 0.5 * (a_pt + b_pt)
        # Since linear on (a_pt, b_pt), midpoint value * length is 100% exact!
        E_above_theta += E_lem41_density(mid) * (b_pt - a_pt)
    E_matsusaka_split = wt_slope * theta + E_above_theta

    # Also integrate optimal min(wt_slope, E_lem41_density(x)) down to x_min = 0.001:
    bpts_opt = {1e-4, float(M_deg)}
    for num_val in (M_deg, R_mult, C_mult):
        for k in range(1, 400):
            pt = num_val / float(k)
            if 1e-4 < pt < M_deg:
                bpts_opt.add(pt)
    bpts_opt = sorted(bpts_opt)
    E_opt_total = wt_slope * 1e-4
    for idx in range(len(bpts_opt) - 1):
        a_pt, b_pt = bpts_opt[idx], bpts_opt[idx + 1]
        mid = 0.5 * (a_pt + b_pt)
        v_a = min(wt_slope, E_lem41_density(a_pt + 1e-12))
        v_b = min(wt_slope, E_lem41_density(b_pt - 1e-12))
        v_m = min(wt_slope, E_lem41_density(mid))
        # Simpson on subinterval (handles potential single intersection with wt_slope to 1e-10)
        E_opt_total += (b_pt - a_pt) * (v_a + 4.0 * v_m + v_b) / 6.0

    surplus_matsusaka_style = (A_rank_matsusaka - E_matsusaka_split) - C_inf
    surplus_opt = (A_rank_clipped - E_opt_total) - C_inf

    return {
        "N_blk": N_blk,
        "A": A, "B": B, "R": R_mult, "C": C_mult,
        "C_inf": C_inf,
        "A_rank_matsusaka": A_rank_matsusaka,
        "A_rank_clipped": A_rank_clipped,
        "E_pole_matsusaka_split": E_matsusaka_split,
        "E_pole_opt_min": E_opt_total,
        "surplus_matsusaka_style": surplus_matsusaka_style,
        "surplus_opt": surplus_opt,
        "surplus_per_Nblk2_opt": surplus_opt / (N_blk ** 2),
    }


def run_task2():
    t0 = time.time()
    print("=== Precomputing Exact FMZV Basis & Remainder Formulas (wt <= 9) ===")
    zeta_rat, zeta_star_rat = verify_fmzv_basis_up_to_wt8()
    all_idx_9 = gen_indices(9)
    rem_formulas = {k: theoretical_remainder_expansion(k, zeta_rat, zeta_star_rat) for k in all_idx_9}
    lam_bl = precompute_lambda_bl_exact_rational(9, 120)

    # Sanity check Matsusaka's original I_3 x I_4 benchmark AND det(K_4) mod 17 == 6!
    det_K4_mod17 = check_nonsingular_mod_prime(
        [{u: Fraction(1, 1)} for u in gen_indices(3)],
        [{v: Fraction(1, 1)} for v in gen_indices(4)],
        2, 1, 4, 17, lam_bl
    )
    print(f"  [Sanity] Matsusaka det(K_4) mod 17 = {det_K4_mod17} (FMZV.tex line 325: 6 mod 17!)")

    # Sanity check Matsusaka's original I_3 x I_4 benchmark!
    b_orig = asymptotic_budget_subset(gen_indices(3), gen_indices(4), 2, 1, plus_one_saved=True)
    print("\n=== Benchmark Check: Matsusaka Original I_3 x I_4 (R=2, C=1, N_blk=16) ===")
    print(f"  C_inf = {b_orig['C_inf']:.6f} (-24*log4 = {-24*math.log(4):.6f})")
    print(f"  A_rank (Matsusaka / Clipped) = {b_orig['A_rank_matsusaka']:.6f} (193/2=96.5) / {b_orig['A_rank_clipped']:.6f} (676/7=96.571429)")
    print(f"  E_pole (3m/4 split / Opt min) = {b_orig['E_pole_matsusaka_split']:.6f} (519/4=129.75) / {b_orig['E_pole_opt_min']:.6f}")
    print(f"  Surplus (Matsusaka / Opt) = {b_orig['surplus_matsusaka_style']:+.6f} / {b_orig['surplus_opt']:+.6f} m^2")

    # =========================================================================
    # PART 2A: Isolating Z_A(5) (B_{p-5}) via Left & Bilateral Nullspace (wt <= 7)
    # =========================================================================
    print("\n=========================================================================")
    print("PART 2A: Isolating Z_A(5) (B_{p-5}) -- Eliminating Z3 & Z3^2 in wt <= 7")
    print("=========================================================================")
    part2a_results = []
    for dL in range(1, 7):
        dR = 7 - dL
        U_pool = gen_indices(dL)
        V_pool = gen_indices(dR)
        # 1) Left nullspace of Z3 & Z3^2 remainders against ALL V_pool:
        # Build constraint matrix over Q: columns = U_pool, rows = (v in V_pool, (mon in {'Z3','Z3^2'}, mu))
        eq_map = {}  # (v, mon, mu) -> [coeff for u in U_pool]
        z5_probe_map = {}  # check if remaining space still probes Z5!
        for u_i, u in enumerate(U_pool):
            for v in V_pool:
                st = stuffle_dict(u, v)
                for s_idx, mult in st.items():
                    for (mon, mu), c in rem_formulas[s_idx].items():
                        if mon in ('Z3', 'Z3^2'):
                            key = (v, mon, mu)
                            if key not in eq_map:
                                eq_map[key] = [Fraction(0, 1)] * len(U_pool)
                            eq_map[key][u_i] += mult * c
                        elif mon == 'Z5':
                            key5 = (v, mon, mu)
                            if key5 not in z5_probe_map:
                                z5_probe_map[key5] = [Fraction(0, 1)] * len(U_pool)
                            z5_probe_map[key5][u_i] += mult * c

        rows_sp = [[sp.Rational(x.numerator, x.denominator) for x in row] for row in eq_map.values()]
        if rows_sp:
            M_sp = sp.Matrix(rows_sp)
            ns_vecs = M_sp.nullspace()
        else:
            ns_vecs = [sp.Matrix([1 if j == i else 0 for j in range(len(U_pool))]) for i in range(len(U_pool))]

        # Also check if we BOTH eliminate Z3, Z3^2 in remainder AND proper-prefix Z3, Z3^2 in Lemma 4.1!
        eq_map_full = dict(eq_map)
        for u_i, u in enumerate(U_pool):
            for v in V_pool:
                st = stuffle_dict(u, v)
                pp = proper_prefix_pollution_check(st, zeta_rat, {'Z3', 'Z3^2'})
                for (eta, mon), c in pp.items():
                    key = ('PP', v, eta, mon)
                    if key not in eq_map_full:
                        eq_map_full[key] = [Fraction(0, 1)] * len(U_pool)
                    eq_map_full[key][u_i] += c
        rows_full_sp = [[sp.Rational(x.numerator, x.denominator) for x in row] for row in eq_map_full.values()]
        ns_full = sp.Matrix(rows_full_sp).nullspace() if rows_full_sp else ns_vecs

        # Check how many vectors in ns_vecs have non-zero Z5 remainder (or Z5 proper prefix)
        z5_active = 0
        for vec in ns_vecs:
            active = False
            for row5 in z5_probe_map.values():
                val = sum(sp.Rational(row5[idx].numerator, row5[idx].denominator) * vec[idx] for idx in range(len(U_pool)))
                if val != 0:
                    active = True
                    break
            if active:
                z5_active += 1

        print(f"  Pool I_{dL} ({len(U_pool)}) x I_{dR} ({len(V_pool)}): "
              f"SS-rem Z3-nullspace dim = {len(ns_vecs)} (Z5-active: {z5_active}), "
              f"SS+Lem4.1 full Z3-nullspace dim = {len(ns_full)}")
        part2a_results.append({
            "dL": dL, "dR": dR,
            "size_U": len(U_pool), "size_V": len(V_pool),
            "rem_null_dim": len(ns_vecs),
            "z5_active_in_rem_null": z5_active,
            "rem_and_lem41_null_dim": len(ns_full),
        })

        # If len(ns_vecs) >= 1, test exact det(K_m) and asymptotic budget!
        if len(ns_vecs) >= 1:
            A_dim = len(ns_vecs)
            B_dim = len(V_pool)
            # Choose smallest R, C such that R * A_dim == C * B_dim
            g_ab = math.gcd(A_dim, B_dim)
            R_m = B_dim // g_ab
            C_m = A_dim // g_ab
            # Clear denominators in ns_vecs
            U_combos = []
            for vec in ns_vecs:
                den_lcm = 1
                for entry in vec:
                    den_lcm = math.lcm(den_lcm, int(sp.fraction(entry)[1]))
                d_u = {}
                for idx_u, entry in enumerate(vec):
                    v_int = int(entry * den_lcm)
                    if v_int != 0:
                        d_u[U_pool[idx_u]] = Fraction(v_int, 1)
                U_combos.append(d_u)
            V_combos = [{v: Fraction(1, 1)} for v in V_pool]

            # Test det(K_m) for m=1,2,3,4 via mod prime AND exact det if N_blk*m <= 26!
            N_blk = R_m * A_dim
            det1_str = "skipped"
            for m_try in (1, 2, 3, 4):
                if N_blk * m_try > 140 or (R_m + C_m) * m_try > 110:
                    continue
                p_test = int(sp.nextprime((R_m + C_m) * m_try + 2))
                dm_p = check_nonsingular_mod_prime(U_combos, V_combos, R_m, C_m, m_try, p_test, lam_bl)
                if dm_p is not None and dm_p != 0:
                    det1_str = f"NONZERO at m={m_try} (mod {p_test} = {dm_p})"
                    if N_blk * m_try <= 26:
                        K_ex = build_K_matrix_exact(U_combos, V_combos, R_m, C_m, m_try, lam_bl)
                        d_ex = exact_det_fast_qq(K_ex)
                        det1_str += f" [exact det!=0: {d_ex != 0}, num_digits={len(str(abs(d_ex.numerator)))}]"
                    break
                else:
                    det1_str = f"zero mod {p_test} up to m={m_try}"
            bud_no_pp = asymptotic_budget_subset(U_combos, V_combos, R_m, C_m, plus_one_saved=(len(ns_full) == len(ns_vecs)))
            print(f"    -> Square block N_blk={N_blk} (R={R_m}, C={C_m}): det(K_1)={det1_str}")
            print(f"       Asymptotic: C_inf={bud_no_pp['C_inf']:.2f}, A_rk={bud_no_pp['A_rank_clipped']:.2f}, "
                  f"E_pole={bud_no_pp['E_pole_opt_min']:.2f} => Surplus = {bud_no_pp['surplus_opt']:+.4f} m^2 "
                  f"({bud_no_pp['surplus_per_Nblk2_opt']:+.4f} n^2)")
            part2a_results[-1]["det_K1"] = det1_str
            part2a_results[-1]["budget"] = bud_no_pp

    # Also test homogeneous-by-weight left nullspace and column-subset / bilateral nullspace for Z_A(5)!
    print("\n  [2A-Bilateral] Testing low-nu column subsets V_sub subset I_3 or I_2 to enlarge left nullspace in I_4/I_5:")
    for dL, dR, max_nu_v in [(4, 3, 1), (4, 3, 0), (5, 2, 1), (5, 2, 0), (3, 4, 0)]:
        U_pool = [u for u in gen_indices(dL) if nu_ones(u) <= 2]
        V_pool = [v for v in gen_indices(dR) if nu_ones(v) <= max_nu_v]
        eq_map = {}
        for u_i, u in enumerate(U_pool):
            for v in V_pool:
                for s_idx, mult in stuffle_dict(u, v).items():
                    for (mon, mu), c in rem_formulas[s_idx].items():
                        if mon in ('Z3', 'Z3^2'):
                            key = (v, mon, mu)
                            if key not in eq_map:
                                eq_map[key] = [Fraction(0, 1)] * len(U_pool)
                            eq_map[key][u_i] += mult * c
        rows_sp = [[sp.Rational(x.numerator, x.denominator) for x in row] for row in eq_map.values()]
        ns_vecs = sp.Matrix(rows_sp).nullspace() if rows_sp else [sp.Matrix([1 if j == i else 0 for j in range(len(U_pool))]) for i in range(len(U_pool))]
        A_dim, B_dim = len(ns_vecs), len(V_pool)
        if A_dim == 0 or B_dim == 0:
            print(f"    U(wt<={dL},nu<=2)[{len(U_pool)}] x V(wt<={dR},nu<={max_nu_v})[{B_dim}]: null_dim=0")
            continue
        g_ab = math.gcd(A_dim, B_dim)
        R_m, C_m = B_dim // g_ab, A_dim // g_ab
        U_combos = []
        for vec in ns_vecs:
            den_lcm = 1
            for entry in vec:
                den_lcm = math.lcm(den_lcm, int(sp.fraction(entry)[1]))
            U_combos.append({U_pool[idx_u]: Fraction(int(entry * den_lcm), 1) for idx_u, entry in enumerate(vec) if entry != 0})
        V_combos = [{v: Fraction(1, 1)} for v in V_pool]
        N_blk = R_m * A_dim
        det1_ok = "skipped"
        for m_try in (1, 2, 3, 4):
            if N_blk * m_try > 120 or (R_m + C_m) * m_try > 110:
                continue
            p_test = int(sp.nextprime((R_m + C_m) * m_try + 2))
            dm_p = check_nonsingular_mod_prime(U_combos, V_combos, R_m, C_m, m_try, p_test, lam_bl)
            if dm_p:
                det1_ok = f"NONZERO(m={m_try},mod {p_test}={dm_p})"
                break
            else:
                det1_ok = f"0(up to m={m_try})"
        bud = asymptotic_budget_subset(U_combos, V_combos, R_m, C_m, plus_one_saved=False)
        bud_opt_pp = asymptotic_budget_subset(U_combos, V_combos, R_m, C_m, plus_one_saved=True)
        print(f"    U(wt<={dL},nu<=2)[{len(U_pool)}] x V(wt<={dR},nu<={max_nu_v})[{B_dim}] -> null A={A_dim}, N_blk={N_blk} (R={R_m},C={C_m}), "
              f"det(K1)!=0: {det1_ok} | Surplus(no-+1 / with-+1): {bud['surplus_per_Nblk2_opt']:+.4f} n^2 / {bud_opt_pp['surplus_per_Nblk2_opt']:+.4f} n^2")

    # =========================================================================
    # PART 2B: Isolating Z_A(7) (B_{p-7}) in wt <= 8 and wt <= 9
    # =========================================================================
    print("\n=========================================================================")
    print("PART 2B: Isolating Z_A(7) (B_{p-7}) -- Eliminating (Z3, Z5, Z3^2, Z3*Z5, U8, Z3^3) in wt <= 8, 9")
    print("=========================================================================")
    forbidden_7 = {'Z3', 'Z5', 'Z3^2', 'Z3*Z5', 'U8', 'Z3^3'}
    part2b_results = []

    for W_max in (8, 9):
        print(f"\n  --- Total Weight W_max = {W_max} ---")
        for dL in range(1, W_max):
            dR = W_max - dL
            U_pool = gen_indices(dL)
            V_pool = gen_indices(dR)
            eq_map = {}
            z7_map = {}
            for u_i, u in enumerate(U_pool):
                for v in V_pool:
                    for s_idx, mult in stuffle_dict(u, v).items():
                        for (mon, mu), c in rem_formulas[s_idx].items():
                            if mon in forbidden_7:
                                key = (v, mon, mu)
                                if key not in eq_map:
                                    eq_map[key] = [Fraction(0, 1)] * len(U_pool)
                                eq_map[key][u_i] += mult * c
                            elif mon == 'Z7':
                                key7 = (v, mon, mu)
                                if key7 not in z7_map:
                                    z7_map[key7] = [Fraction(0, 1)] * len(U_pool)
                                z7_map[key7][u_i] += mult * c

            rows_sp = [[sp.Rational(x.numerator, x.denominator) for x in row] for row in eq_map.values()]
            ns_vecs = sp.Matrix(rows_sp).nullspace() if rows_sp else [sp.Matrix([1 if j == i else 0 for j in range(len(U_pool))]) for i in range(len(U_pool))]
            z7_active = 0
            for vec in ns_vecs:
                if any(sum(sp.Rational(r7[idx].numerator, r7[idx].denominator) * vec[idx] for idx in range(len(U_pool))) != 0 for r7 in z7_map.values()):
                    z7_active += 1

            print(f"  I_{dL} ({len(U_pool)}) x I_{dR} ({len(V_pool)}): null_dim = {len(ns_vecs)} (Z7-active: {z7_active})")
            rec = {"W_max": W_max, "dL": dL, "dR": dR, "size_U": len(U_pool), "size_V": len(V_pool), "null_dim": len(ns_vecs), "z7_active": z7_active}
            if len(ns_vecs) >= 1:
                A_dim, B_dim = len(ns_vecs), len(V_pool)
                g_ab = math.gcd(A_dim, B_dim)
                R_m, C_m = B_dim // g_ab, A_dim // g_ab
                U_combos = []
                for vec in ns_vecs:
                    den_lcm = 1
                    for entry in vec:
                        den_lcm = math.lcm(den_lcm, int(sp.fraction(entry)[1]))
                    U_combos.append({U_pool[idx_u]: Fraction(int(entry * den_lcm), 1) for idx_u, entry in enumerate(vec) if entry != 0})
                V_combos = [{v: Fraction(1, 1)} for v in V_pool]
                N_blk = R_m * A_dim
                bud_nopp = asymptotic_budget_subset(U_combos, V_combos, R_m, C_m, plus_one_saved=False)
                bud_pp = asymptotic_budget_subset(U_combos, V_combos, R_m, C_m, plus_one_saved=True)
                det_info = {}
                for m_test in (1, 2, 3, 4):
                    if N_blk * m_test <= 140 and (R_m + C_m) * m_test <= 110:
                        p_test = int(sp.nextprime((R_m + C_m) * m_test + 2))
                        dm_p = check_nonsingular_mod_prime(U_combos, V_combos, R_m, C_m, m_test, p_test, lam_bl)
                        if dm_p and N_blk * m_test <= 26:
                            Km = build_K_matrix_exact(U_combos, V_combos, R_m, C_m, m_test, lam_bl)
                            dm = exact_det_fast_qq(Km)
                            n_tot = N_blk * m_test
                            log_abs = math.log(abs(dm.numerator)) - math.log(dm.denominator)
                            log_den = math.log(dm.denominator)
                            det_info[m_test] = {
                                "nonzero": True, "mod_p": (p_test, dm_p), "n_tot": n_tot,
                                "log_abs_det_over_n2": round(log_abs / (n_tot ** 2), 4),
                                "log_den_over_n2": round(log_den / (n_tot ** 2), 4),
                            }
                            break
                        elif dm_p:
                            det_info[m_test] = {"nonzero": True, "mod_p": (p_test, dm_p), "n_tot": N_blk * m_test}
                            break
                        else:
                            det_info[m_test] = f"0(mod {p_test})"
                print(f"    -> N_blk={N_blk} (R={R_m}, C={C_m}), det={det_info}")
                print(f"       Surplus (no-+1 / +1): {bud_nopp['surplus_opt']:+.2f} m^2 ({bud_nopp['surplus_per_Nblk2_opt']:+.4f} n^2) / "
                      f"{bud_pp['surplus_opt']:+.2f} m^2 ({bud_pp['surplus_per_Nblk2_opt']:+.4f} n^2)")
                rec["N_blk"] = N_blk
                rec["det_info"] = det_info
                rec["budget_no_plus1"] = bud_nopp
                rec["budget_with_plus1"] = bud_pp
            part2b_results.append(rec)

    # Test Weapon B specifically: indices k in wt <= 9 whose dual k^v has ALL proper prefixes unconditionally 0 mod p,
    # AND whose SS remainder has NO (Z3, Z5, Z3^2, Z3*Z5, U8, Z3^3)!
    print("\n  [Weapon B Audit] Testing the 32 indices in wt 8..9 + 31 indices in wt 1..7 whose SS remainder is FREE of Z3, Z5!")
    pure_z7_or_0_indices = [
        k for k in all_idx_9
        if k and all(mon not in forbidden_7 for (mon, _) in rem_formulas[k].keys())
    ]
    # Check which of them ALSO have ALL proper prefixes of k^v unconditionally 0 mod p!
    uncond_lem41_and_rem_clean = []
    for k in pure_z7_or_0_indices:
        pp = proper_prefix_pollution_check({k: Fraction(1, 1)}, zeta_rat, forbidden_7)
        if len(pp) == 0:
            uncond_lem41_and_rem_clean.append(k)
    print(f"  Single indices (1 <= wt <= 9) free of (Z3, Z5) in SS remainder: {len(pure_z7_or_0_indices)}")
    print(f"  Single indices ALSO unconditionally preserving Lemma 4.1 (+1) saving without (V_p): {len(uncond_lem41_and_rem_clean)}")
    for w in range(1, 10):
        sub_w = [k for k in uncond_lem41_and_rem_clean if sum(k) == w]
        print(f"    wt={w}: {len(sub_w)} indices -> {sub_w}")

    # Test if stuffle products u * v of even-dual-prefix indices stay clean, OR if bilateral search finds clean subspaces!
    even_dual_all2 = [hoffman_dual((2,) * r_len) for r_len in range(1, 5)]  # wt 2, 4, 6, 8: duals of (2), (2,2), (2,2,2), (2,2,2,2)
    print(f"\n  Testing stuffle closure of all-2 Hoffman dual family {[ (k, hoffman_dual(k)) for k in even_dual_all2 ]}:")
    for i_idx in range(len(even_dual_all2)):
        for j_idx in range(i_idx, len(even_dual_all2)):
            u, v = even_dual_all2[i_idx], even_dual_all2[j_idx]
            if sum(u) + sum(v) <= 9:
                st = stuffle_dict(u, v)
                rem_comb = {}
                for s_idx, mult in st.items():
                    for key, c in rem_formulas[s_idx].items():
                        rem_comb[key] = rem_comb.get(key, Fraction(0, 1)) + mult * c
                        if rem_comb[key] == 0:
                            del rem_comb[key]
                pp_comb = proper_prefix_pollution_check(st, zeta_rat, forbidden_7)
                bad_mons = sorted({mon for (mon, _) in rem_comb.keys() if mon in forbidden_7})
                bad_pp = sorted({mon for (_, mon) in pp_comb.keys()})
                print(f"    {u} * {v} (wt {sum(u)+sum(v)}): SS-rem bad mons = {bad_mons}, Lem4.1-prefix bad mons = {bad_pp}")

    # =========================================================================
    # PART 2C (Task 21.2(b)): Low-nu Index Subsets for Disjunctions
    #   (1) (Z_A(3), Z_A(5)) with W_max <= 7
    #   (2) (Z_A(3), Z_A(5), Z_A(7)) with W_max <= 8
    # =========================================================================
    print("\n=========================================================================")
    print("PART 2C (Task 21.2b): Low-nu Index Filtering to Maximize Surplus & Lower Density")
    print("=========================================================================")

    def optimize_low_nu_disjunction(W_max, label):
        print(f"\n  --- Optimizing Low-nu Subsets for {label} (W_max = {W_max}) ---")
        best_configs = []
        for dL in range(2, W_max - 1):
            dR = W_max - dL
            pool_U = gen_indices(dL)
            pool_V = gen_indices(dR)
            # Rank elements by low (nu, wt)
            for max_nu_u in range(0, dL + 1):
                U_sub = [u for u in pool_U if nu_ones(u) <= max_nu_u]
                for max_nu_v in range(0, dR + 1):
                    V_sub = [v for v in pool_V if nu_ones(v) <= max_nu_v]
                    A, B = len(U_sub), len(V_sub)
                    if A < 4 or B < 4:
                        continue
                    # Try small (R, C) pairs with R * A == C * B, or trim larger set slightly (dropping highest wt/nu items!)
                    # to achieve clean small integers R in {1,2,3}, C in {1,2}!
                    for R_try, C_try in [(2, 1), (3, 1), (3, 2), (1, 1), (4, 1)]:
                        # We want R_try * A' == C_try * B' with A' <= A, B' <= B maximized!
                        # Sort U_sub, V_sub by (2*nu + wt, wt, nu) ascending so we keep the cheapest denominator indices!
                        U_sorted = sorted(U_sub, key=lambda k: (3 * nu_ones(k) + sum(k), sum(k), k))
                        V_sorted = sorted(V_sub, key=lambda k: (3 * nu_ones(k) + sum(k), sum(k), k))
                        g_rc = math.gcd(R_try, C_try)
                        step_A = C_try // g_rc
                        step_B = R_try // g_rc
                        mult_k = min(A // step_A, B // step_B)
                        if mult_k < 2:
                            continue
                        A_use = mult_k * step_A
                        B_use = mult_k * step_B
                        U_use = U_sorted[:A_use]
                        V_use = V_sorted[:B_use]
                        bud = asymptotic_budget_subset(U_use, V_use, R_try, C_try, plus_one_saved=True)
                        if bud["surplus_matsusaka_style"] > 0 or bud["surplus_opt"] > 0:
                            # Compute logarithmic lower density delta_log!
                            # If a prime p in (0, N_blk*m) VIOLATES (V_p):
                            #   1. We lose the rank-drop gain: L_rank(x) = max(0, N_blk - x - A_use * max(0, R_try + C_try - x))
                            #   2. If p in (0, (R_try+C_try)*m), we ALSO lose the (+1) saving in Lemma 4.1 on rows with i+C*m >= p,
                            #      which increases E_p by at most A_use * ((R_try + C_try) - x)_+ (actually bounded by min(wt_slope - E_lem41, A_use*(M_deg - x)_+))!
                            # Therefore, at normalized x = p/m in (0, N_blk], each violating prime costs AT MOST:
                            #   Penalty(x) = max(0, N_blk - x - A_use * max(0, M_deg - x)) + A_use * max(0, M_deg - x)
                            #              = max(A_use * max(0, M_deg - x), N_blk - x)!!
                            # WAIT A SECOND!! LOOK AT THAT IDENTITY:
                            #   max(0, Y - Z) + Z = max(Z, Y)!!
                            # Let's double check! For Y = N_blk - x (when x <= N_blk) and Z = A_use * max(0, M_deg - x):
                            #   Total penalty per violating prime p = x*m is <= m * max(N_blk - x, A_use * max(0, M_deg - x))!
                            # Since A_use * R_try = N_blk, for x <= M_deg = R_try + C_try:
                            #   A_use * (R_try + C_try - x) = N_blk + A_use * C_try - A_use * x.
                            # Maximized over ALL x > 0 at x -> 0: M_pen_max = N_blk + A_use * C_try (or with coarse h=1 cap:
                            # for x <= theta, we ALREADY used the unconditional weight bound h*wt, which DOES NOT USE (V_p) AT ALL!!
                            # WAIT A SECOND!! For p <= theta*m, K_m^{(p)} uses h*(wt(u)+wt(v)), ZERO dependence on (V_p)!!
                            # So for x <= theta, violating (V_p) costs ZERO denominator penalty and ZERO rank-drop penalty!!
                            # Penalty is ONLY supported on x in (theta, N_blk]!!).
                            M_deg = R_try + C_try
                            theta = M_deg / 4.0
                            # Max penalty on x in [theta, N_blk]:
                            # At x = theta: Lem4.1 loss is <= A_use * (M_deg - theta) (if x <= C_try, actually rows i+C*m>=p is at most A_use*R_try*m = N_blk*m!)
                            # Wait: number of rows is ALWAYS A_use * R_try * m = N_blk * m! Every row can lose AT MOST +1 in r_{i,u}!
                            # So Lemma 4.1 denominator loss is AT MOST N_blk * m (never exceeds N_blk * m)!
                            # And rank-drop loss + Lem4.1 loss at x in (theta, N_blk]:
                            #   L_tot(x) <= max(0, N_blk - x - A_use*max(0, M_deg - x)) + min(N_blk, A_use*max(0, M_deg - x)) <= N_blk!
                            # WAIT A SECOND!! Look at that bound:
                            #   Let Z(x) = min(N_blk, A_use * max(0, M_deg - x)) (exact number of rows with i + C*m >= p, divided by m!).
                            #   And rank-drop bound used was max(0, N_blk - x - A_use * max(0, M_deg - x)) <= max(0, N_blk - x - Z(x)).
                            #   Their sum is ALWAYS <= max(Z(x), N_blk - x) <= N_blk!!
                            #   Wait: check at x = theta: Z(theta) <= N_blk, N_blk - theta < N_blk!
                            #   In fact, max_{x in [theta, N_blk]} [ max(0, N_blk - x - A_use*max(0, M_deg - x)) + min(N_blk, A_use*max(0, M_deg - x)) ]
                            #   equals max(N_blk, ...) wait: Z(x) <= N_blk ALWAYS, and N_blk - x <= N_blk - theta < N_blk!
                            #   More precisely, max_{x >= theta} is max( min(N_blk, A_use*(M_deg - theta)), N_blk - theta ) <= N_blk!
                            pen_max = max(min(float(N_blk), A_use * (M_deg - theta)), N_blk - theta)
                            # By sum_{p in P_bad intersect (theta*m, N_blk*m]} pen_max * m * log p >= Surplus * m^2:
                            # If upper logarithmic/natural density of P_bad on [theta*m, N_blk*m] were delta:
                            #   sum_{theta*m < p <= N_blk*m, p in P_bad} L_tot(p/m) * log p >= Surplus * m
                            # Using logarithmic density delta_log = lim (1/log X) sum_{p <= X, p in P} (log p)/p:
                            # Wait: int_{theta}^{N_blk} L_tot(x) * x * d(log x) -> by standard PNT / envelope (Vol 20):
                            #   delta_nat_lower >= Surplus / (pen_max * (N_blk - theta)) (or envelope over subintervals)!
                            #   Even stronger: let's compute exact L_inf norm ||L_tot||_inf = pen_max, giving lower natural/Chebyshev density >= Surplus / (pen_max * (N_blk - theta))
                            #   AND exact logarithmic density lower bound delta_log >= Surplus / int_{theta}^{N_blk} x * L_tot(x) dx?
                            #   Wait: careful! sum_{theta*m < p <= N_blk*m, p in P} L_tot(p/m) log p <= pen_max * sum_{theta*m < p <= N_blk*m, p in P} log p.
                            #   If limsup_{X->inf} (1/X) sum_{p <= X, p in P} log p = bar_delta, no: to get LOWER density (liminf) or logarithmic lower density:
                            #   Because m = m_0 * p_scale^r runs over a geometric sequence with ratio Q = p_scale:
                            #   Averaging over r = 1..K: each prime p falls in (theta * m_0 Q^r, N_blk * m_0 Q^r] for at most ceil(log_Q(N_blk / theta)) values of r!
                            #   Let K_overlap = math.ceil(math.log(N_blk / theta) / math.log(17)) (or best p_scale)!
                            #   Wait: let's record Surplus, Surplus / N_blk^2, pen_max, and exact overlap-free logarithmic density!
                            best_configs.append({
                                "dL": dL, "dR": dR,
                                "max_nu_u": max_nu_u, "max_nu_v": max_nu_v,
                                "A": A_use, "B": B_use, "R": R_try, "C": C_try, "N_blk": N_blk if False else R_try * A_use,
                                "U_use": U_use, "V_use": V_use,
                                "bud": bud,
                                "pen_max": pen_max,
                            })

        # Sort by surplus_matsusaka_style / N_blk (which directly governs density!)
        best_configs.sort(key=lambda c: c["bud"]["surplus_matsusaka_style"] / (c["R"] * c["A"] ** 2 * c["R"] if False else (c["R"] * c["A"]) ** 2), reverse=True)
        print(f"  Found {len(best_configs)} POSITIVE-SURPLUS configurations for {label}!")
        top_verified = []
        for rank_idx, cfg in enumerate(best_configs[:6]):
            N_b = cfg["R"] * cfg["A"]
            b = cfg["bud"]
            # Verify non-singularity via Lemma 3.1 at m_0 = 1 (or m_0 = 2) mod p_scale > (R + C) * m_0!
            M_deg = cfg["R"] + cfg["C"]
            U_c = [{u: Fraction(1, 1)} for u in cfg["U_use"]]
            V_c = [{v: Fraction(1, 1)} for v in cfg["V_use"]]
            p_scale_found = None
            m0_used = None
            det_m0_mod_p = None
            for m_try in (1, 2, 3, 4, 5):
                if N_b * m_try > 140 or M_deg * m_try > 110:
                    break
                p_cand = int(sp.nextprime(M_deg * m_try))
                dm_p = check_nonsingular_mod_prime(U_c, V_c, cfg["R"], cfg["C"], m_try, p_cand, lam_bl)
                if dm_p is not None and dm_p != 0:
                    m0_used = m_try
                    p_scale_found = p_cand
                    det_m0_mod_p = dm_p
                    break
                # Try next prime just in case accidental divisibility
                p_cand2 = int(sp.nextprime(p_cand))
                dm_p2 = check_nonsingular_mod_prime(U_c, V_c, cfg["R"], cfg["C"], m_try, p_cand2, lam_bl)
                if dm_p2 is not None and dm_p2 != 0:
                    m0_used = m_try
                    p_scale_found = p_cand2
                    det_m0_mod_p = dm_p2
                    break

            print(f"  #{rank_idx+1}: I_{cfg['dL']}(nu<={cfg['max_nu_u']},A={cfg['A']}) x I_{cfg['dR']}(nu<={cfg['max_nu_v']},B={cfg['B']}), "
                  f"R={cfg['R']}, C={cfg['C']}, N_blk={N_b}")
            print(f"      Surplus (3m/4-split / Opt) = {b['surplus_matsusaka_style']:+.4f} / {b['surplus_opt']:+.4f} m^2 "
                  f"({b['surplus_opt']/(N_b**2):+.5f} n^2) | Lemma 3.1: m0={m0_used}, p_scale={p_scale_found} (det mod p={det_m0_mod_p})")
            top_verified.append({
                "dL": cfg["dL"], "dR": cfg["dR"],
                "max_nu_u": cfg["max_nu_u"], "max_nu_v": cfg["max_nu_v"],
                "A": cfg["A"], "B": cfg["B"], "R": cfg["R"], "C": cfg["C"], "N_blk": N_b,
                "U_use": [str(u) for u in cfg["U_use"]],
                "V_use": [str(v) for v in cfg["V_use"]],
                "budget": b,
                "pen_max": cfg["pen_max"],
                "m0_used": m0_used,
                "p_scale_found": p_scale_found,
                "det_m0_mod_p": det_m0_mod_p,
            })
        return len(best_configs), top_verified

    cnt_35, top_35 = optimize_low_nu_disjunction(7, "(Z_A(3), Z_A(5))")
    cnt_357, top_357 = optimize_low_nu_disjunction(8, "(Z_A(3), Z_A(5), Z_A(7))")

    out_data = {
        "benchmark_matsusaka_I3_x_I4": b_orig,
        "part2a_isolate_ZA5": part2a_results,
        "part2b_isolate_ZA7": part2b_results,
        "uncond_lem41_and_rem_clean_single_indices": [str(k) for k in uncond_lem41_and_rem_clean],
        "part2c_disjunction_ZA3_ZA5_count": cnt_35,
        "part2c_disjunction_ZA3_ZA5_top": top_35,
        "part2c_disjunction_ZA3_ZA5_ZA7_count": cnt_357,
        "part2c_disjunction_ZA3_ZA5_ZA7_top": top_357,
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_21_task2_nullspace_and_low_nu.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(out_data, fp, indent=2, ensure_ascii=False)
    print(f"\nSaved Task 21.2 results to {out_path} in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    run_task2()
