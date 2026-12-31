import math
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

def pf_fast(a: int, r: int, b: int, s: int):
    """Exact fast partial fraction expansion of E_{a,r}(t) * O_{b,s}(t) in terms of O_{u,k}(t)."""
    res = {}
    if a == b:
        res[(a, r + s)] = Fraction(1, 1)
        two_a = 2 * a
        for k in range(1, max(r, s) + 1):
            val = Fraction(0, 1)
            if k <= r:
                val -= Fraction(math.comb(r + s - k - 1, r - k), two_a ** (r + s - k))
            if k <= s:
                val += Fraction(math.comb(r + s - k - 1, s - k), two_a ** (r + s - k))
            if val != 0:
                res[(a, k)] = res.get((a, k), Fraction(0, 1)) + val
    else:
        ba = b - a
        ab_sum = a + b
        for k in range(1, r + 1):
            j = r - k
            t1 = Fraction(math.comb(s + j - 1, j) * ((-1) ** j), ba ** (s + j))
            t2 = -Fraction(math.comb(s + j - 1, j), ab_sum ** (s + j))
            if t1 + t2 != 0:
                res[(a, k)] = t1 + t2
        ab = a - b
        for k in range(1, s + 1):
            j = s - k
            t1 = Fraction(math.comb(r + j - 1, j) * ((-1) ** j), ab ** (r + j))
            t2 = Fraction(math.comb(r + j - 1, j), ab_sum ** (r + j))
            if t1 + t2 != 0:
                res[(b, k)] = t1 + t2
    return res

# Quick sanity check against sp.series from bp5_adelic_closure
from bp5_adelic_closure import partial_fraction_EO
for args in [(1,3,1,2), (2,2,2,2), (1,3,2,2), (3,2,1,3)]:
    d1 = pf_fast(*args)
    d2 = {k: Fraction(int(v.p), int(v.q)) for k, v in partial_fraction_EO(*args).items()}
    assert d1 == d2, f"Mismatch on {args}: {d1} vs {d2}"
print("pf_fast verified 100% against symbolic Laurent series!")

def precompute_Fuk(max_u: int, max_k: int, jumps):
    """Precompute Lambda_w(O_{u,k}) for 1 <= u <= max_u, 1 <= k <= max_k."""
    table = {}
    for u in range(1, max_u + 1):
        for k in range(1, max_k + 1):
            total = Fraction(0, 1)
            for y, c_end in jumps:
                # sum_{i in Z, 0 < |i - y| < u} |i - y|^(-k)
                s_y = Fraction(0, 1)
                for i in range(-u - 1, u + 2):
                    diff = abs(Fraction(i, 1) - y)
                    if 0 < diff < u:
                        s_y += Fraction(diff.denominator ** k, diff.numerator ** k)
                total += c_end * s_y
            table[(u, k)] = total
    return table

def build_K_matrix(row_list, col_list, jumps):
    max_u = max(max(a for a, _ in row_list), max(b for b, _ in col_list))
    max_k = max(r for _, r in row_list) + max(s for _, s in col_list)
    lam_uk = precompute_Fuk(max_u, max_k, jumps)
    rows_qq = []
    for a, r in row_list:
        row = []
        for b, s in col_list:
            pf = pf_fast(a, r, b, s)
            val = Fraction(0, 1)
            for uk, c in pf.items():
                val += c * lam_uk[uk]
            row.append(QQ(val.numerator, val.denominator))
        rows_qq.append(row)
    return DomainMatrix(rows_qq, (len(row_list), len(col_list)), QQ)

def intervals_to_jumps(intervals):
    jmap = {}
    for alpha, beta, w in intervals:
        jmap[beta] = jmap.get(beta, 0) + w
        jmap[alpha] = jmap.get(alpha, 0) - w
    return [(y, c) for y, c in sorted(jmap.items()) if c != 0]

# Let's test several step functions and basis configurations!
# Also let's systematically construct step functions with d in {2,3,4,5,6,8,10,12}!
# Recall: for each d >= 3, taking ALL primitive fractions c/d in (0, 1/2) with the SAME jump -c_d
# (i.e. sum_y (-c(y)) F_{u,k}(y), where c(y) = w(y+) - w(y-) is the upward jump of w at y!)
# Wait: in HigherTerminalIndices.md:
# w on (1/6,1/5)=1, (1/5,1/4)=-2, (1/3,2/5)=3:
# upward jumps w(y+) - w(y-): at 1/6: +1; at 1/5: -3; at 1/4: +2; at 1/3: +3; at 2/5: -3!
# Notice at 1/5 and 2/5, upward jump is -3 for BOTH! And sum of upward jumps: 1 - 3 + 2 + 3 - 3 = 0!
# What about d = 2 (y = 1/2)? If w on (..., 1/2) is w_last, at y = 1/2 it jumps from w_last to 0, so upward jump is -w_last!
# And its contribution to internal sum is c_2 * (2 * J_k(2)) / (2k) B_{p-k}!
# Let's search for step functions on denominators from {2, 3, 4, 5, 6, 8, 10, 12} with SMALL support measure mu!

def J_eff(d: int, k: int) -> int:
    # Effective J_k weight per unit upward jump at ALL primitive fractions c/d in (0, 1/2]
    # For d = 2: y = 1/2 (1 point, self-reflective), gives 2 * (2^k - 1)
    # For d >= 3: all primitive c/d in (0, 1/2) (phi(d)/2 points, reflective pairs), total gives d^k * prod_{l|d}(1 - l^-k)
    primes = sp.primefactors(d)
    val = d ** k
    for l in primes:
        val = val // (l ** k) * (l ** k - 1)
    if d == 2:
        return 2 * val
    return val

print("\n=== Step 2: Exploring Step Functions Isolating B_{p-5} ===")
denoms = [2, 3, 4, 5, 6, 8, 10, 12]
for d in denoms:
    pts = [Fraction(1, 2)] if d == 2 else [Fraction(c, d) for c in range(1, (d + 1) // 2) if math.gcd(c, d) == 1]
    print(f"  d={d:2d}: pts={[str(x) for x in pts]}, J2_eff={J_eff(d,2):5d}, J3_eff={J_eff(d,3):6d}, J4_eff={J_eff(d,4):7d}, J5_eff={J_eff(d,5):9d}")

# Search 3-denominator and 4-denominator step functions with smallest support measure mu!
best_steps = []
from itertools import combinations
for r_cnt in [3, 4]:
    for sub in combinations(denoms, r_cnt):
        # Solve sum c_d = 0 (wait: sum of upward jumps over ALL endpoints must be 0!
        # Since d has m_d = len(pts_d) endpoints in (0, 1/2], sum_{d} m_d * c_d = 0, AND sum_{d} c_d * J3_eff(d) = 0!)
        m_d = [1 if d == 2 else sp.totient(d) // 2 for d in sub]
        j3 = [J_eff(d, 3) for d in sub]
        j2 = [J_eff(d, 2) for d in sub]
        j5 = [J_eff(d, 5) for d in sub]
        if r_cnt == 3:
            M_eq = sp.Matrix([m_d, j3])
        else:
            # For 4 denominators, ALSO kill J_2 (so diagonal constant block for r+s=2,3 vanishes!)
            M_eq = sp.Matrix([m_d, j2, j3])
        ns = M_eq.nullspace()
        if len(ns) == 1:
            vec = ns[0]
            # Scale to primitive integers
            lcm_q = sp.ilcm(*[x.q for x in vec]) if len(vec) > 1 else vec[0].q
            ivec = [int(x * lcm_q) for x in vec]
            g = math.gcd(*[abs(x) for x in ivec])
            ivec = [x // g for x in ivec]
            val5 = sum(c * jf for c, jf in zip(ivec, j5))
            if val5 == 0:
                continue
            if val5 < 0:
                ivec = [-x for x in ivec]
                val5 = -val5
            # Reconstruct step function w on (0, 1/2) from upward jumps!
            ev = {}
            for d, c in zip(sub, ivec):
                if c == 0:
                    continue
                pts = [Fraction(1, 2)] if d == 2 else [Fraction(a, d) for a in range(1, (d + 1) // 2) if math.gcd(a, d) == 1]
                for pt in pts:
                    ev[pt] = ev.get(pt, 0) + c
            sorted_pts = sorted(ev.keys())
            cur = 0
            prev = Fraction(0, 1)
            mu = Fraction(0, 1)
            ivals = []
            for pt in sorted_pts:
                if cur != 0 and pt > prev:
                    mu += (pt - prev)
                    ivals.append((prev, pt, cur))
                cur += ev[pt]
                prev = pt
            assert cur == 0, f"End value not zero: {cur}"
            d_max = max(d for d, c in zip(sub, ivec) if c != 0)
            best_steps.append((float(mu), mu, d_max, sub, ivec, val5, ivals))

best_steps.sort(key=lambda x: (x[0], x[2]))
print("\nTop step functions sorted by narrowest support mu (hence largest rank-drop area 1/(2*mu)):")
for mu_f, mu, d_max, sub, ivec, val5, ivals in best_steps[:15]:
    area = 1.0 / (2.0 * mu_f)
    j2_val = sum(c * J_eff(d, 2) for d, c in zip(sub, ivec))
    j4_val = sum(c * J_eff(d, 4) for d, c in zip(sub, ivec))
    print(f"  sub={str(sub):16s} c={str(ivec):18s} | mu={str(mu):6s} ({mu_f:.4f}) | 1/(2mu)={area:6.3f} | d_max={d_max:2d} | J2={j2_val}, J4={j4_val}")
