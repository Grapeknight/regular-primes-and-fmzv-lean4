import math
import sympy as sp
from sympy.polys.matrices import DomainMatrix

def b_tilde(k: int, c: int = 2) -> sp.Rational:
    return (sp.Integer(c)**(2*k) - 1) * sp.bernoulli(2*k) / sp.Integer(2*k)

def padic_val_int(n: int, p: int) -> int:
    if n == 0:
        return 999999
    n = abs(n)
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v

def padic_val(q: sp.Rational, p: int) -> int:
    if q == 0:
        return 999999
    return padic_val_int(int(q.p), p) - padic_val_int(int(q.q), p)

def gf_rank(rows, p: int) -> int:
    K = sp.GF(p)
    dm = DomainMatrix([[K(x % p) for x in r] for r in rows], (len(rows), len(rows[0])), K)
    return dm.rank()

bt = {k: b_tilde(k, 2) for k in range(1, 80)}

# 1. Corrected integer-binomial Riccati convolution identity:
#    b~_k == - sum_{i=1}^{k-1} binom(2k-2, 2i-1) * b~_i * b~_{k-i}  for all k >= 2
riccati_exact = all(
    bt[k] == -sum(sp.binomial(2*k - 2, 2*i - 1) * bt[i] * bt[k - i] for i in range(1, k))
    for k in range(2, 45)
)
print(f"[S1] Exact integer-binomial Riccati identity b~_k = -sum binom(2k-2, 2i-1) b~_i b~_{{k-i}} (2<=k<=44): {riccati_exact}")

# 2. Exact rank formula of C_mat (and C_tilde) across ALL primes 29 <= q <= 67 (regular vs irregular):
primes_R = list(sp.primerange(3, 68))  # 18 primes
M = 35
C_orig = [
    [sum(((-1)**a) * (a**(2*n)) for a in range(1, 2*p + 1)) // p for n in range(1, M + 1)]
    for p in primes_R
]
print("\n[S2] Exact mod-q rank of C_mat (18x35) across primes 29 <= q <= 67 (comparing against |{p_i^2 mod q}| and |{p_i mod q}|):")
for q in sp.primerange(29, 68):
    # True irregular indices of q (via B_{2k}/(2k), NOT polluted by 2^{2k}-1!):
    mp = (q - 1) // 2
    true_irreg = [2*k for k in range(1, mp) if int(sp.bernoulli(2*k).p) % q == 0]
    rk_C = gf_rank(C_orig, q)
    # Notice: for p_i != q, row p_i mod q depends ONLY on (2*p_i mod q)!
    # Wait: if p_1 + p_2 == q (or 2q), how is sum_{a=1}^{2p_1} (-1)^a a^{2n} related to sum_{a=1}^{2p_2} (-1)^a a^{2n} mod q?
    # Let S(2p) = sum_{a=1}^{2p} (-1)^a a^{2n}. Since S(2q) == 0 (mod q), and (-1)^{2q+1-a} (2q+1-a)^{2n} -> let's check!
    # For a -> 2q - a: (-1)^{2q-a} (2q-a)^{2n} === (-1)^a a^{2n} (mod q)!
    # So sum_{a=1}^{2q-1} (-1)^a a^{2n} === 0 (mod q), and splitting at 2p_1 vs 2q - 2p_1 = 2(q - p_1):
    # S(2p_1) + S(2(q - p_1)) === (2p_1)^{2n} (mod q)? Let's check distinct {min(p_i % q, (-p_i) % q)}!
    folded_set = set(min(pi % q, (-pi) % q) for pi in primes_R)
    p2_set = set((pi * pi) % q for pi in primes_R)
    print(f"  q={q:2d} (true_irreg={str(true_irreg):6s}): rank_GF(q)(C_mat) = {rk_C:2d} | |{{p_i^2 mod q}}| = {len(p2_set):2d}")

# 3. Verify 3-leg Kubota-Leopoldt bucket Taylor divisibility v_7(T^_abc) >= a + b + c when shifted i,j,k >= 2
# (so 2*(i+j+k) - 1 >= 11 > max(a+b+c) = 6, avoiding the single p-Euler factor p^{2*3-1} = 7^5 at i=j=k=1!):
p_b, mp_b, N_b = 7, 3, 9
D_rows, orders_leg = [], []
for u in range(mp_b):
    for a in range(N_b // mp_b):
        row = [sp.Integer(0)] * N_b
        for r in range(a + 1):
            row[u + r * mp_b] = ((-1) ** (a - r)) * sp.binomial(a, r)
        D_rows.append(row)
        orders_leg.append(a)

# Shifted by +1 on each leg (so 1-indexed i,j,k in 2..10 -> i+j+k >= 6 -> 2k-1 >= 11):
T1_shift = [[[bt[i + j + k + 6] for k in range(N_b)] for j in range(N_b)] for i in range(N_b)]
tmp1 = [[[sum(D_rows[a][i] * T1_shift[i][j][k] for i in range(N_b)) for k in range(N_b)] for j in range(N_b)] for a in range(N_b)]
tmp2 = [[[sum(D_rows[b][j] * tmp1[a][j][k] for j in range(N_b)) for k in range(N_b)] for b in range(N_b)] for a in range(N_b)]
T1_hat_s = [[[sum(D_rows[c][k] * tmp2[a][b][k] for k in range(N_b)) for c in range(N_b)] for b in range(N_b)] for a in range(N_b)]

ok_shift = True
min_margin_s = 999
for a in range(N_b):
    for b in range(N_b):
        for c in range(N_b):
            vp = padic_val(T1_hat_s[a][b][c], p_b)
            exp_v = orders_leg[a] + orders_leg[b] + orders_leg[c]
            if vp < exp_v:
                ok_shift = False
            min_margin_s = min(min_margin_s, vp - exp_v)
print(f"\n[S3] Shifted 3-Leg T^(1) (i,j,k >= 2) at p=7, N=9: v_7(T^_abc) >= a+b+c EVERYWHERE = {ok_shift} (min margin = {min_margin_s})")

# 4. Exact Numerator Budget of Hankel Determinant (including 2-adic denominator cost v_2(den)*log 2):
print("\n[S4] Complete Product-Formula Budget of Smooth Bernoulli Hankel det(H_N) = num_H / 2^{e_2}:")
print("   N | log|num_H| (=H_FilA) | v_2(den)log 2 | I_small(3<=p<=2N+1) | I_large(p>2N+1) | (I_large / N^2) | Ratio H_FilA / I_small")
for N in [6, 10, 14, 18, 22]:
    H_mat = sp.Matrix(N, N, lambda i, j: bt[i + j + 2])
    det_H = H_mat.det()
    num_H = abs(int(det_H.p))
    den_H = abs(int(det_H.q))
    log_num = math.log(num_H)
    log_den2 = math.log(den_H)
    i_small = sum(padic_val_int(num_H, p) * math.log(p) for p in sp.primerange(3, 2 * N + 2))
    i_large = log_num - i_small
    print(f"  {N:2d} | {log_num:20.2f} | {log_den2:13.2f} | {i_small:19.2f} | {i_large:15.2f} | {i_large/(N**2):15.4f} | {log_num/i_small:22.4f}")
