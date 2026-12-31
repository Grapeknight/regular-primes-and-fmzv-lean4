import math
from fractions import Fraction
import sympy as sp

def b_tilde(k: int) -> sp.Rational:
    # (2^(2k) - 1) * B_{2k} / (2k)
    return (sp.Integer(2)**(2*k) - 1) * sp.bernoulli(2*k) / sp.Integer(2*k)

def padic_val(q: sp.Rational, p: int) -> int:
    if q == 0:
        return 999999
    num = abs(int(q.p))
    den = abs(int(q.q))
    v = 0
    while num % p == 0:
        v += 1
        num //= p
    while den % p == 0:
        v -= 1
        den //= p
    return v

print("=== 1. Regularized Divided-Bernoulli Hankel Determinant Check ===")
max_N = 25
vals = {k: b_tilde(k) for k in range(2, 2 * max_N + 2)}

for N in [1, 2, 3, 4, 5, 8, 12, 16, 20, 25]:
    M = sp.Matrix(N, N, lambda i, j: vals[(i + 1) + (j + 1)])
    det_val = M.det()
    log_abs = math.log(abs(int(det_val.p))) - math.log(abs(int(det_val.q)))
    main_term = 2 * (N**2) * math.log(max(N, 2))
    v2 = padic_val(det_val, 2)
    # Sum of v_p * log(p) for odd primes
    num_odd = abs(int(det_val.p))
    while num_odd % 2 == 0:
        num_odd //= 2
    den_odd = abs(int(det_val.q))
    while den_odd % 2 == 0:
        den_odd //= 2
    print(f"N={N:2d} | log|det|={log_abs:10.3f} | 2N^2 log N={main_term:10.3f} | diff/N^2={(log_abs - main_term)/(N**2):7.3f} | v_2={v2:4d} | odd_den={den_odd}")
    if N <= 8:
        fac = sp.factorint(num_odd)
        print(f"       odd prime factorization of num: {fac}")

print("\n=== 2. Comparing v_p(det) across primes p for N = 25 and N = 40 ===")
N_big = 40
vals_big = {k: b_tilde(k) for k in range(2, 2 * N_big + 2)}
M_big = sp.Matrix(N_big, N_big, lambda i, j: vals_big[(i + 1) + (j + 1)])
det_big = M_big.det()
log_big = math.log(abs(int(det_big.p))) - math.log(abs(int(det_big.q)))
print(f"N={N_big}: log|det| = {log_big:.4f}, 2 N^2 log N = {2 * N_big**2 * math.log(N_big):.4f}, (log|det| - 2N^2 log N)/N^2 = {(log_big - 2*N_big**2*math.log(N_big))/N_big**2:.4f}")

for p in sp.primerange(3, 85):
    vp = padic_val(det_big, p)
    mp = (p - 1) // 2
    K_floor = N_big // mp
    r = N_big % mp
    # Predicted baseline from row+col Taylor bucket powers:
    # Out of mp buckets, r buckets have size K_floor+1, (mp - r) have size K_floor.
    # Each bucket of size s contributes s*(s-1)/2 on rows AND s*(s-1)/2 on cols -> s*(s-1) total? Let's check!
    pred_bucket = r * (K_floor + 1) * K_floor + (mp - r) * K_floor * (K_floor - 1)
    # Check if p is irregular
    irreg_idx = [2*k for k in range(1, mp) if int(sp.bernoulli(2*k).p) % p == 0]
    ord2 = sp.n_order(2, p)
    print(f"p={p:2d} (m_p={mp:2d}, ord_p(2)={ord2:2d}, irreg={irreg_idx}): v_p(det) = {vp:4d} | bucket_baseline = {pred_bucket:4d} | excess = {vp - pred_bucket:+4d}")
