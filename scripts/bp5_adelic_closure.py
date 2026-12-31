import math
from fractions import Fraction
import sympy as sp

# 1. Verify step-function shift identities modulo primes p > 6*max(a)
# General rational function basis:
# E_{a,r}(t) = (t+a)^(-r) + (-1)^r (t-a)^(-r)
# O_{b,s}(t) = (t+b)^(-s) - (-1)^s (t-b)^(-s)

def partial_fraction_EO(a: int, r: int, b: int, s: int):
    """
    Expand E_{a,r}(t) * O_{b,s}(t) = sum_{k=1}^{r+s} c_k O_{a,k}(t) + sum_{k=1}^{r+s} d_k O_{b,k}(t).
    Returns dict mapping (u, k) -> Rational coefficient of O_{u,k}(t).
    Uses exact Laurent expansion at t = -a and t = -b!
    Note: near t = -u, O_{u,k}(t) = (t+u)^(-k) - (-1)^k (t-u)^(-k), so the principal part at t = -u
    is simply sum_{k>=1} coeff(u, k) * (t+u)^(-k)!
    """
    t = sp.Symbol('t')
    h = sp.Symbol('h')
    coeffs = {}
    if a == b:
        # Principal part at t = -a (substitute t = -a + h)
        E_sub = h**(-r) + ((-1)**r) * (h - 2*a)**(-r)
        O_sub = h**(-s) - ((-1)**s) * (h - 2*a)**(-s)
        ser = sp.series(E_sub * O_sub, h, 0, 1)
        for k in range(1, r + s + 1):
            c = ser.coeff(h, -k)
            if c != 0:
                coeffs[(a, k)] = sp.Rational(c)
    else:
        # Principal part at t = -a (substitute t = -a + h)
        E_a = h**(-r) + ((-1)**r) * (h - 2*a)**(-r)
        O_a = (h + b - a)**(-s) - ((-1)**s) * (h - b - a)**(-s)
        ser_a = sp.series(E_a * O_a, h, 0, 1)
        for k in range(1, r + 1):
            c = ser_a.coeff(h, -k)
            if c != 0:
                coeffs[(a, k)] = sp.Rational(c)
        # Principal part at t = -b (substitute t = -b + h)
        E_b = (h + a - b)**(-r) + ((-1)**r) * (h - a - b)**(-r)
        O_b = h**(-s) - ((-1)**s) * (h - 2*b)**(-s)
        ser_b = sp.series(E_b * O_b, h, 0, 1)
        for k in range(1, s + 1):
            d = ser_b.coeff(h, -k)
            if d != 0:
                coeffs[(b, k)] = sp.Rational(d)
    return coeffs

def F_uk(u: int, k: int, y: Fraction) -> sp.Rational:
    """
    F_{u,k}(y) = sum_{i in Z, |i - y| < u} 1 / |i - y|^k
    For 0 < y <= 1/2 and integer u >= 1:
    i - y < u => i < u + y => i <= u (since 0 < y <= 1/2, u + y <= u + 1/2, so max integer < u+y is u!)
    Wait: if y = 1/2, i - 1/2 < u => i < u + 1/2 => i <= u;
          i - 1/2 > -u => i > 1/2 - u => i >= 1 - u!
    Let's check strictly: |i - y| < u!
    """
    total = sp.Rational(0)
    for i in range(-u - 1, u + 2):
        diff = abs(Fraction(i, 1) - y)
        if 0 < diff < u:
            total += sp.Rational(diff.denominator, diff.numerator) ** k
    return total

def eval_Lambda(pf_coeffs, jumps):
    """
    jumps: list of (y_fraction, jump_c) where jump_c = w(y-) - w(y+) is the upper-minus-lower contribution!
    Wait: for a single interval (alpha, beta) with weight +1:
    Lambda(O_{u,k}) = F_{u,k}(beta) - F_{u,k}(alpha).
    In terms of step function w(x) = 1_{(alpha, beta)}(x):
    At x = alpha, w jumps by +1 (w(alpha+)-w(alpha-) = +1), coefficient of F(alpha) is -1.
    At x = beta, w jumps by -1 (w(beta+)-w(beta-) = -1), coefficient of F(beta) is +1.
    So Lambda_w(O_{u,k}) = sum_y (w(y-) - w(y+)) * F_{u,k}(y)!
    Let's represent step function by intervals: [(alpha, beta, weight), ...]
    """
    total = sp.Rational(0)
    for (u, k), coeff in pf_coeffs.items():
        val_uk = sp.Rational(0)
        for y, c_end in jumps:
            val_uk += sp.Rational(c_end) * F_uk(u, k, y)
        total += coeff * val_uk
    return total

def intervals_to_jumps(intervals):
    """
    intervals: list of (alpha: Fraction, beta: Fraction, weight: int) inside (0, 1/2).
    For single interval (alpha, beta, w): contributes +w * F(beta) - w * F(alpha).
    """
    jmap = {}
    for alpha, beta, w in intervals:
        jmap[beta] = jmap.get(beta, 0) + w
        jmap[alpha] = jmap.get(alpha, 0) - w
    return [(y, c) for y, c in sorted(jmap.items()) if c != 0]

# Define candidate step functions isolating B_{p-5} (killing B_{p-3})!
candidates = {
    "W_234 (d in {2,3,4}, supp=1/4)": [
        (Fraction(1, 4), Fraction(1, 3), 2),
        (Fraction(1, 3), Fraction(1, 2), -5),
    ],
    "W_346 (d in {3,4,6}, supp=1/6)": [
        (Fraction(1, 6), Fraction(1, 4), 5),
        (Fraction(1, 4), Fraction(1, 3), -21),
    ],
    "W_3456 (HTI note, d in {3,4,5,6}, supp=3/20)": [
        (Fraction(1, 6), Fraction(1, 5), 1),
        (Fraction(1, 5), Fraction(1, 4), -2),
        (Fraction(1, 3), Fraction(2, 5), 3),
    ],
}

# Also let's check if there are even narrower-support step functions using d in {2,3,4,5,6,8,10,12}!
# Note: J_k(d) = d^k * prod_{l|d} (1 - l^(-k)).
# For interval sum: sum_{0 < t < p/2} w(t/p) t^(-k) mod p:
# Each endpoint y = c/d (if paired over all primitive c < d/2):
# Let's test exact mod p congruence for the 3 candidates first!

print("=== Step 1: Mod p Verification of Shift & B_{p-5} Isolation Identity ===")
for name, ivals in candidates.items():
    jumps = intervals_to_jumps(ivals)
    print(f"\nCandidate: {name} | jumps: {jumps}")
    # Test on p = 29, 31, 37 for (a,r)=(1,3), (b,s)=(1,2) and (a,r)=(1,2), (b,s)=(2,2)
    for (a, r, b, s) in [(1, 3, 1, 2), (1, 2, 2, 3), (1, 2, 1, 1)]:
        pf = partial_fraction_EO(a, r, b, s)
        lam_val = eval_Lambda(pf, jumps)
        c3 = sum(c for (u, k), c in pf.items() if k == 3)
        c5 = sum(c for (u, k), c in pf.items() if k == 5)
        ok_all = True
        ratios_B5 = []
        for p in [19, 23, 29, 31, 37]:
            # Compute weighted sum mod p
            S_mod = 0
            for alpha, beta, w in ivals:
                for t in range(1, (p + 1) // 2):
                    if alpha * p < t < beta * p:
                        E_t = (pow(t + a, -r, p) + ((-1)**r) * pow(t - a, -r, p)) % p
                        O_t = (pow(t + b, -s, p) - ((-1)**s) * pow(t - b, -s, p)) % p
                        S_mod = (S_mod + w * E_t * O_t) % p
            lam_mod = (int(lam_val.p) * pow(int(lam_val.q), -1, p)) % p
            diff = (S_mod - lam_mod) % p
            Bp5 = sp.bernoulli(p - 5)
            Bp5_mod = (int(Bp5.p) * pow(int(Bp5.q), -1, p)) % p
            if c5 != 0 and Bp5_mod != 0:
                c5_mod = (int(c5.p) * pow(int(c5.q), -1, p)) % p
                ratio = (diff * pow(Bp5_mod * c5_mod, -1, p)) % p
                if ratio > p // 2:
                    ratio -= p
                ratios_B5.append(ratio)
            else:
                if diff != 0:
                    ok_all = False
                    print(f"  MISMATCH at p={p}, {(a,r,b,s)}: diff={diff}")
        print(f"  (a,r,b,s)={(a,r,b,s)}: c3={c3}, c5={c5}, (Sum - Lambda)/(c5*B_{{p-5}}) mod p = {ratios_B5}, ok={ok_all}")
