from fractions import Fraction
import math

def bernoulli_list(N):
    B = [Fraction(0)] * (N + 1)
    B[0] = Fraction(1)
    for m in range(1, N + 1):
        s = Fraction(0)
        for k in range(m):
            s += math.comb(m + 1, k) * B[k]
        B[m] = -s / (m + 1)
    return B

B_CACHE = bernoulli_list(220)

def gen_bernoulli(n, d, chi):
    def Bn_poly(x):
        return sum(math.comb(n, k) * B_CACHE[k] * (x ** (n - k)) for k in range(n + 1))
    return (Fraction(d) ** (n - 1)) * sum(chi(a) * Bn_poly(Fraction(a, d)) for a in range(1, d + 1))

def vp_and_unit_mod_p(q, p):
    if q == 0:
        return 999, 0
    v = 0
    num = q.numerator
    den = q.denominator
    while num % p == 0:
        v += 1
        num //= p
    while den % p == 0:
        v -= 1
        den //= p
    u = (num * pow(den, -1, p)) % p
    return v, u

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

primes = [p for p in range(3, 5000) if is_prime(p)]

print("=== A. Kummer 1-Motive M_a (a=2, 3) 二进层 n=1,2,3 的 Frobenius 迹与跨素数和平方根抵消检验 ===")
for a in [2, 3]:
    for n in [1, 2, 3]:
        mod = 1 << n
        h = 0.5
        d_center = math.log(3000.0)
        weighted_sum = 0.0
        abs_sum = 0.0
        raw_count = 0
        trace_sum = 0
        for p in primes:
            if p % a == 0:
                continue
            if (p - 1) % mod != 0:
                eps = 0
            else:
                r = pow(a, (p - 1) // mod, p)
                if r == 1:
                    eps = 1
                elif r == p - 1:
                    eps = -1
                else:
                    eps = 0
            trace_sum += eps
            raw_count += 1
            w = max(0.0, h - abs(d_center - math.log(p))) * (math.log(p) / math.sqrt(p))
            weighted_sum += w * eps
            abs_sum += w * abs(eps)
        print(f"a={a}, level 2^{n}={mod}: sum_{{p<5000}} eps_n = {trace_sum:+4d} (over {raw_count} primes) | "
              f"386 window |S_h| = {abs(weighted_sum):.4f} vs trivial sum = {abs_sum:.4f}")

print("\n=== B. 实二次域 Pell 平方吸收定理: Delta=5 (Fibonacci) 与 Delta=8 (Pell) 的二阶伯努利非整除验证 ===")
chi8 = lambda a: {1: 1, 3: -1, 5: -1, 7: 1}.get(a % 8, 0)
def pell(m):
    x, y = 0, 1
    for _ in range(m):
        x, y = y, 2 * y + x
    return x

for p in [3, 5, 7, 11, 13]:
    b8 = gen_bernoulli(p - 1, 8, chi8)
    leg8 = chi8(p)
    vp8, u8 = vp_and_unit_mod_p(b8, p)
    pq = (pell(p - leg8) // p) % p
    b8_2 = gen_bernoulli(p * (p - 1), 8, chi8)
    vp8_2, u8_2 = vp_and_unit_mod_p(b8_2, p)
    print(f"Delta=8, p={p:2d} (chi8={leg8:+d}): B_{{p-1,chi8}} vp={vp8}, mod p={u8:2d}, Pell_q={pq:2d} | "
          f"B_{{p(p-1),chi8}} vp={vp8_2}, (B/p^vp) mod p={u8_2:2d}")

print("\n=== C. Fontaine A_inf/xi^2 算术导数 partial(a) = -a*q_p(a) 的奇特征 Fourier 变换与逆变换精确验证 ===")
for p in [7, 11, 13, 17, 19, 37]:
    qp = {a: ((pow(a, p - 1, p * p) - 1) // p) % p for a in range(1, p)}
    da = {a: (-a * qp[a]) % p for a in range(1, p)}  # partial(a) mod p = -a * q_p(a) mod p
    # 1) Verify sum_{a=1}^{p-1} partial(a) * a^{2k-1} == +B_{2k}/(2k) (mod p) for all 2 <= 2k <= p-3
    ok_ft = True
    for k in range(1, (p - 1) // 2):
        lhs = sum(da[a] * pow(a, 2 * k - 1, p) for a in range(1, p)) % p
        vp_b, u_b = vp_and_unit_mod_p(B_CACHE[2 * k] / (2 * k), p)
        rhs = 0 if vp_b > 0 else u_b
        if lhs != rhs:
            ok_ft = False
    # 2) At 2k = p - 1: sum_{a=1}^{p-1} partial(a) * a^{p-2} = -sum_{a=1}^{p-1} q_p(a) = -w_p (mod p)
    lhs_pm1 = sum(da[a] * pow(a, p - 2, p) for a in range(1, p)) % p
    wilson_q = ((math.factorial(p - 1) + 1) // p) % p
    ok_wilson = (lhs_pm1 == (-wilson_q) % p)
    # 3) Inverse DFT: since da[a] + da[p-a] = +1 (mod p), the even part of da is 1/2,
    #    and the odd part (da[a] - da[p-a])/2 = da[a] - 1/2 is recovered from {B_{2k}/(2k)} and -w_p!
    inv2 = pow(2, -1, p)
    ok_inv = True
    for a in range(1, p):
        s_modes = 0
        for k in range(1, (p - 1) // 2):
            vp_b, u_b = vp_and_unit_mod_p(B_CACHE[2 * k] / (2 * k), p)
            b_term = 0 if vp_b > 0 else u_b
            s_modes = (s_modes + b_term * pow(a, -(2 * k - 1), p)) % p
        # Add 2k = p-1 mode (-wilson_q * a^{-(p-2)} = -wilson_q * a)
        s_modes = (s_modes + (-wilson_q) * a) % p
        # Note sum_{2k in {2..p-1}} a^{-(2k-1)} x^{2k-1} = ((p-1)/2) * (delta_{x,a} - delta_{x,p-a})!
        # Since (p-1) = -1 (mod p), 1/(p-1) = -1 (mod p), so odd_part = (-1) * s_modes!
        rec_da = (inv2 - s_modes) % p
        if rec_da != da[a]:
            ok_inv = False
    print(f"p={p:2d}: FT(partial_a -> B_{{2k}}/2k) ok={ok_ft}, Wilson_mode ok={ok_wilson}, Inverse_DFT(B -> partial_a) ok={ok_inv}")
