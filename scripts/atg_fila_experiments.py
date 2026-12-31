import math
import sympy as sp
import numpy as np
from collections import Counter

def b_tilde(k: int, c: int = 2) -> sp.Rational:
    """Euler-Mazur smoothed divided Bernoulli number (c^(2k) - 1) * B_{2k} / (2k)."""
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

print("="*80)
print("EXPERIMENT 1: Characteristic-0 Alternating Power-Sum Second-Layer Jet Identity")
print("  & Faulhaber-Euler Upper-Triangular Decomposition")
print("="*80)

# 1a. Verify sum_{a=2mp+1}^{2(m+1)p} (-1)^a a^(2n) == 4*n*p * b_tilde(n) (mod p^2)
mismatch = 0
total_tests = 0
for p in [5, 7, 11, 13, 17, 37]:
    p2 = p * p
    for m in [0, 1, 2]:
        for n in range(1, p):
            lhs = sum(((-1)**a) * pow(a, 2*n, p2) for a in range(2*m*p + 1, 2*(m+1)*p + 1)) % p2
            bt = b_tilde(n, 2)
            # reduce bt mod p (note den of bt is a power of 2, invertible mod odd p)
            bt_mod_p = (int(bt.p) * pow(int(bt.q), -1, p)) % p
            rhs = (4 * n * p * bt_mod_p) % p2
            total_tests += 1
            if lhs != rhs:
                mismatch += 1
                print(f"MISMATCH at p={p}, m={m}, n={n}: lhs={lhs}, rhs={rhs}")
print(f"Verified {total_tests} cases of block-sum mod p^2 identity: mismatches = {mismatch}")

# Check p=37 irregular index 2n=32 (n=16):
p = 37
for n in [14, 15, 16, 17]:
    s = sum(((-1)**a) * (a**(2*n)) for a in range(1, 2*p + 1))
    print(f"  p=37, 2n={2*n:2d} (n={n:2d}): v_37(block_sum) = {padic_val_int(s, 37)}, v_37(b_tilde(n)) = {padic_val(b_tilde(n), 37)}")

# 1b. Verify exact matrix factorization: (S_n(L) - 1/2 (2L)^(2n))_{L,n} = V_odd * U_Euler
N_test = 8
S_mat = sp.Matrix(N_test, N_test, lambda i, j:
    sum(((-1)**a) * (a**(2*(j+1))) for a in range(1, 2*(i+1)+1)) - sp.Rational(1, 2) * (2*(i+1))**(2*(j+1))
)
V_odd = sp.Matrix(N_test, N_test, lambda i, k: (2*(i+1))**(2*(k+1)-1))
U_euler = sp.Matrix(N_test, N_test, lambda k, j:
    sp.binomial(2*(j+1), 2*(k+1)-1) * b_tilde((j+1)-(k+1)+1, 2) if k <= j else 0
)
print("Exact upper-triangular factorization S - 1/2(2L)^(2n) == V_odd * U_Euler holds:", S_mat == V_odd * U_euler)
print("Diagonal entries of U_Euler:", [U_euler[i, i] for i in range(N_test)])

print("\n" + "="*80)
print("EXPERIMENT 2: Fil(A) Subobject Pair (U, V) Instantiations & Asymptotic Ratios")
print("="*80)

# In Fil(A) (Theorem 2.34 of 386_elliptic_rh_intersection):
#   h(U) + h(V) - h(U \cap V) - h(U + V) >= sum_p (log p) * Delta_p(U, V; I_p).
# Let's test concrete characteristic-0 lattice pairs (U, V) that GENUINELY detect p | b_tilde(n)!

# Model 1A: Multi-base smoothed Bernoulli comparison in A = Z^(2M) (or block-diagonal 2x2 planes)
# For each n=1..M, clear 2-power denominator of b_tilde(n, 2): write b_tilde(n, 2) = num_n / 2^(e_n).
# Take U_n = Q*(1, 0), V_n = Q*(2^(e_n), num_n) in Q^2 with optimal metric diag(1, alpha_n).
# Wait: in Fil(A) on a fixed ambient bundle A_n = (Z^2, diag(1, alpha_n)):
#   Lambda_{U_n} = Z*(1,0) -> h(U_n) = 0
#   Lambda_{V_n} = Z*(2^(e_n), num_n) (since gcd(2^(e_n), num_n)=1) -> h(V_n) = 1/2 log(4^(e_n) + alpha_n^2 * num_n^2)
#   Lambda_{U_n + V_n} = Z^2 -> h(U_n + V_n) = 1/2 log(alpha_n^2) = log(alpha_n)
#   So h(U_n) + h(V_n) - h(U_n + V_n) = 1/2 log(4^(e_n)/alpha_n^2 + num_n^2) -> inf_{alpha_n -> inf} = log |num_n|!
# Let's also test NON-DIAGONAL coupled Fil(A) subspaces:
# Model 1B: Block-sum projection of alternating power matrix W_{a,n} = (-1)^a a^(2n) for a fixed prime p vs combined primes!
# Wait: what if V is a GLOBAL cyclic/difference subspace independent of p?
# Can a single p-independent subspace V_global <= Q^(2A) contain the length-2p block-sum vectors e_{2p} for ALL primes p <= y?!
# LET'S CALCULATE THIS!!
# Suppose in Q^(2A), for each odd prime p <= y and each block m = 0 .. floor(A/p)-1,
# w_{p, m} in Z^(2A) is the indicator vector of {2*m*p + 1, ..., 2*(m+1)*p}!
# Let V_blocks = span_Q { w_{p, m} : 3 <= p <= y, 0 <= m < A // p } <= Q^(2A) !!
# WAIT A SECOND!! Look at V_blocks!!
# V_blocks is a COMPLETELY CHARACTERISTIC-0 SUBSPACE of Q^(2A) (defined over Q for a given cutoff y)!
# Its dimension is dim(V_blocks) <= sum_{3 <= p <= y} floor(A / p) <= A * sum_{p <= y} 1/p ~ A * log log y !!
# When A >= y, A * log log y CANexceed 2A if log log y > 2, OR if we only take m = 0 (the FIRST block [1, 2p] for each prime 3 <= p <= y!!):
# WAIT A SECOND!!HOLD EVERYTHING!!
# Look at taking ONLY m = 0 (the first block w_p = indicator of {1, 2, ..., 2p}) for each prime 3 <= p <= y !!
# How many primes p <= y are there?! ONLY pi(y) ~ y / log y << 2y = 2A !!
# Let's check what happens in Fil(A) if we take A = y (so ambient dimension is 2y + M),
#   U = Graph of W^T : Q^(2y) -> Q^M  (where W_{a, n} = (-1)^a a^(2n), 1 <= a <= 2y, 1 <= n <= M),
#   and restrict the domain Q^(2y) to the pi(y)-dimensional subspace E_y = span_Q { w_p : 3 <= p <= y } !!
# Equivalent formulation: Let B_mat be the pi(y) x M integer matrix whose p-th row (for 3 <= p <= y) is:
#   (B_mat)_{p, n} := (w_p^T W)_n = sum_{a=1}^{2p} (-1)^a a^(2n) !!
# HOLD EVERYTHING!! Look at B_mat:
#   - Row p of B_mat is ALWAYS divisible by p (for ALL primes p <= y, regular or irregular!) because sum_{a=1}^{2p} (-1)^a a^(2n) == 4*n*p * b_tilde(n) (mod p^2)!
#   - So divide row p by p IN CHARACTERISTIC ZERO!! Define the INTEGER matrix C_mat of size pi(y) x M:
#       (C_mat)_{p, n} := (1 / p) * sum_{a=1}^{2p} (-1)^a a^(2n)   in Z !!
#   - THEN modulo EACH prime p <= y, THE p-th ROW OF C_mat IS LITERALLY:
#       (C_mat)_{p, n}  ===  4 * n * b_tilde(n)   (mod p)  !!
#   - Wait: what are the OTHER rows q != p of C_mat modulo p?! They are (1/q) sum_{a=1}^{2q} (-1)^a a^(2n) mod p!
# Let's test C_mat in Python RIGHT NOW!! Does C_mat mod p lose rank when p is irregular, or do the other rows q != p span full rank?!

primes_test = list(sp.primerange(3, 68))
M_cols = 35
C_rows = []
for p in primes_test:
    row = []
    for n in range(1, M_cols + 1):
        s = sum(((-1)**a) * (a**(2*n)) for a in range(1, 2*p + 1))
        assert s % p == 0
        row.append(s // p)
    C_rows.append(row)

print(f"\nBuilt integer matrix C_mat of size {len(primes_test)} x {M_cols} (primes up to 67):")
for idx, p in enumerate(primes_test):
    if p in [29, 31, 37, 41, 53, 59, 61, 67]:
        # Check rank of C_mat mod p
        C_mod_p = sp.Matrix([[x % p for x in r] for r in C_rows])
        rk = C_mod_p.rank() # Note: sympy .rank() is over Q! Use GF(p)!
        rk_fp = sp.Matrix(C_rows).applyfunc(lambda x: x % p)
        # proper GF(p) rank via DomainMatrix
        from sympy.polys.matrices import DomainMatrix
        dm = DomainMatrix([[sp.GF(p)(x) for x in r] for r in C_rows], (len(primes_test), M_cols), sp.GF(p))
        rk_gf = dm.rank()
        # Also check how many zeros row p itself has mod p!
        row_p_zeros = [2*n for n in range(1, M_cols + 1) if C_rows[idx][n-1] % p == 0]
        print(f"  p={p:2d}: rank_GF(p)(C_mat) = {rk_gf:2d} (max={min(len(primes_test), M_cols)}), row_p zeros at 2n={row_p_zeros}")

print("\n" + "="*80)
print("EXPERIMENT 3: Deformed / Weighted / Non-Circulant Bernoulli-Hankel Kernels (2-leg & 3-leg)")
print("="*80)

# Test 3a: Standard Hankel b_tilde(i+j) when N varies across non-multiples of m_37 = 18!
bt_cache = {k: b_tilde(k, 2) for k in range(1, 100)}

print("3a. Checking excess = v_p(det M_N) - v_p^base(N) for p=31 (reg) and p=37 (irreg, 2k=32, m_p=18) across N=14..38:")
for N in range(14, 39):
    M_N = sp.Matrix(N, N, lambda i, j: bt_cache[i + j + 2])
    d_N = M_N.det()
    out_s = []
    for p in [31, 37]:
        mp = (p - 1) // 2
        K = N // mp
        r = N % mp
        base = r * (K + 1) * K + (mp - r) * K * (K - 1)
        vp = padic_val(d_N, p)
        out_s.append(f"p={p}: v={vp:2d}, base={base:2d}, exc={vp-base:+2d}")
    if any("exc=+1" in s or "exc=+2" in s or "exc=-" in s for s in out_s) or N in [16, 17, 18, 19, 34, 35, 36]:
        print(f"  N={N:2d} (N mod 18 = {N%18:2d}, N mod 15 = {N%15:2d}): " + " | ".join(out_s))

# Test 3b: Skew-Hankel (i - j) * b_tilde(i + j) (even N), Derivative-Hankel (i + j) * b_tilde(i + j),
#   and Euler-commutator / two-base determinant det(b_tilde^{(3)}_{i+j} - c * b_tilde^{(2)}_{i+j})
print("\n3b. Testing deformed Hankel matrices at N = 18 (m_37 = 18) and N = 29 (m_59 = 29):")
bt3_cache = {k: b_tilde(k, 3) for k in range(1, 100)}

for name, fn in [
    ("Standard b~(i+j)", lambda i, j: bt_cache[i+j+2]),
    ("Weighted (i+j)*b~(i+j)", lambda i, j: (i+j+2) * bt_cache[i+j+2]),
    ("Skew (i-j)*b~(i+j)", lambda i, j: (i - j) * bt_cache[i+j+2]),
    ("Product (i+1)(j+1)*b~(i+j)", lambda i, j: (i+1)*(j+1) * bt_cache[i+j+2]),
    ("Two-base b~_3(i+j) - b~_2(i+j)", lambda i, j: bt3_cache[i+j+2] - bt_cache[i+j+2]),
    ("Hadamard sq (b~(i+j))^2", lambda i, j: bt_cache[i+j+2]**2),
    ("Cauchy-Hankel b~(i+j)/(i+j+1)", lambda i, j: bt_cache[i+j+2] / sp.Integer(i+j+3)),
]:
    N = 18
    M_test = sp.Matrix(N, N, fn)
    d_test = M_test.det()
    if d_test == 0:
        print(f"  {name:32s} (N=18): det == 0 identically!")
    else:
        log_d = math.log(abs(int(d_test.p))) - math.log(abs(int(d_test.q)))
        v37 = padic_val(d_test, 37)
        v31 = padic_val(d_test, 31)
        v29 = padic_val(d_test, 29)
        print(f"  {name:32s} (N=18): log|det|={log_d:8.2f} | v_37={v37:+3d} (irreg) | v_31={v31:+3d} (reg) | v_29={v29:+3d} (reg)")
