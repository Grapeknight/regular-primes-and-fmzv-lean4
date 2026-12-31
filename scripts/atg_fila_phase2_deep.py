import math
import sympy as sp
import numpy as np
from sympy.polys.matrices import DomainMatrix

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

def mod_p_rational(q: sp.Rational, p: int) -> int:
    num = int(q.p) % p
    den = int(q.q) % p
    if den == 0:
        raise ZeroDivisionError(f"Denominator divisible by {p}")
    return (num * pow(den, -1, p)) % p

def gf_rank(rows, p: int) -> int:
    if not rows or not rows[0]:
        return 0
    R = len(rows)
    C = len(rows[0])
    K = sp.GF(p)
    dm = DomainMatrix([[K(x % p) for x in r] for r in rows], (R, C), K)
    return dm.rank()

bt_cache = {k: b_tilde(k, 2) for k in range(1, 140)}
bern_div_cache = {k: sp.bernoulli(2*k) / sp.Integer(2*k) for k in range(1, 100)}

print("=" * 88)
print("CHECK A: Buium p-Derivative Jet Moment Identity & Faulhaber-Euler Shielding Ablation")
print("=" * 88)

# A1. Verify Buium p-derivative identity:
# For delta_p(a) = (a - a^p) / p, verify sum_{a=mp+1}^{(m+1)p} a^(2n-1) * delta_p(a) === B_{2n}/(2n) (mod p)
# for all 1 <= n < (p-1)/2 and blocks m = 0, 1, 2.
buium_mismatch = 0
buium_count = 0
for p in [5, 7, 11, 13, 17, 23, 31, 37, 41]:
    mp = (p - 1) // 2
    for m in [0, 1, 2]:
        for n in range(1, mp):
            lhs = 0
            for a in range(m * p + 1, (m + 1) * p + 1):
                delta_p_a = (a - pow(a, p, p * p)) // p  # exact mod p
                lhs = (lhs + pow(a, 2 * n - 1, p) * delta_p_a) % p
            rhs = mod_p_rational(bern_div_cache[n], p)
            buium_count += 1
            if lhs != rhs:
                buium_mismatch += 1
                print(f"  MISMATCH at p={p}, m={m}, n={n}: lhs={lhs}, rhs={rhs}")
print(f"[A1] Verified Buium jet moment sum_{{a=mp+1}}^{{(m+1)p}} a^(2n-1)*((a-a^p)/p) == B_{{2n}}/(2n) (mod p):")
print(f"     tested {buium_count} cases across 9 primes & 3 blocks -> mismatches = {buium_mismatch}")

# A2. Verify exact Riccati quadratic convolution identity for smoothed b_tilde(k):
# b_tilde(k) == -1/(2k-1) * sum_{i=1}^{k-1} binom(2k-1, 2i-1) * b_tilde(i) * b_tilde(k-i) for all k >= 2
riccati_ok = True
for k in range(2, 35):
    rhs = -sp.Rational(1, 2 * k - 1) * sum(
        sp.binomial(2 * k - 1, 2 * i - 1) * bt_cache[i] * bt_cache[k - i]
        for i in range(1, k)
    )
    if rhs != bt_cache[k]:
        riccati_ok = False
        print(f"  Riccati mismatch at k={k}")
print(f"[A2] Exact Riccati convolution identity for b_tilde(k) (2 <= k <= 34): {riccati_ok}")

# A3. Exact factorization of symmetric block-sum matrix C_tilde_mat and Ablation Test at p=37
primes_R = list(sp.primerange(3, 68))  # 18 odd primes: 3, 5, ..., 67
R = len(primes_R)
M = 35
C_tilde = sp.Matrix(R, M, lambda i, j:
    (sum(((-1)**a) * (a**(2*(j+1))) for a in range(1, 2*primes_R[i] + 1))
     - (2**(2*(j+1)-1)) * (primes_R[i]**(2*(j+1)))) // primes_R[i]
)
V_p2 = sp.Matrix(R, M, lambda i, k: (primes_R[i]**2)**k)
U_tilde_euler = sp.Matrix(M, M, lambda k, j:
    (2**(2*k+1)) * sp.binomial(2*(j+1), 2*k+1) * bt_cache[(j+1)-k] if k <= j else 0
)
print(f"[A3] Exact factorization C_tilde ({R}x{M}) == V(p_i^2) * U_tilde_Euler: {C_tilde == V_p2 * U_tilde_euler}")
print(f"     First 6 diagonal entries of U_tilde_Euler (purely from b~_1 = 1/2): {[U_tilde_euler[k,k] for k in range(6)]}")

# Ablation test at p = 37: replace b_tilde(16) (where 37 | b_tilde(16), 2n=32) by a fake non-zero value mod 37!
bt_fake = dict(bt_cache)
bt_fake[16] = bt_cache[16] + sp.Integer(1)  # now not divisible by 37!
U_fake = sp.Matrix(M, M, lambda k, j:
    (2**(2*k+1)) * sp.binomial(2*(j+1), 2*k+1) * bt_fake[(j+1)-k] if k <= j else 0
)
C_tilde_fake = V_p2 * U_fake

rk_real_37 = gf_rank(C_tilde.tolist(), 37)
rk_fake_37 = gf_rank(C_tilde_fake.tolist(), 37)
distinct_p2_mod37 = len(set((q * q) % 37 for q in primes_R))
print(f"[A4] Ablation at p=37 (irreg 2n=32, n=16): rank_GF(37)(C_tilde_real) = {rk_real_37}, "
      f"rank_GF(37)(C_tilde_fake_regular) = {rk_fake_37}, |{{p_i^2 mod 37}}| = {distinct_p2_mod37}")

# Also check original C_mat (with endpoint term 2^(2n-1)*p^(2n-1)) ablation:
Endpoint_mat = sp.Matrix(R, M, lambda i, j: (2**(2*(j+1)-1)) * (primes_R[i]**(2*(j+1)-1)))
C_orig_real = C_tilde + Endpoint_mat
C_orig_fake = C_tilde_fake + Endpoint_mat
print(f"     Original C_mat with endpoint: rank_GF(37)(real) = {gf_rank(C_orig_real.tolist(), 37)}, "
      f"rank_GF(37)(fake_regular) = {gf_rank(C_orig_fake.tolist(), 37)}")

print("\n" + "=" * 88)
print("CHECK B: Hadamard Square det((b~_{i+j})^2) Anomaly Resolution via Voronoi Self-Convolution")
print("=" * 88)

# Let's analyze (b~_{u+v})^2 mod p at N = m_p = (p-1)/2 for all odd primes 5 <= p <= 109!
# Recall b~_k mod p is a function on Z / m_p Z.
# Specifically, if g0 is a generator of G_p = (F_p^*)^2 (of order m_p), write g_r = g0^r (0 <= r < m_p).
# Since b~_k === sum_{r=0}^{m_p-1} w(g_r) * (g_r)^k (mod p), let's extract w(g_r) explicitly and check
# the multiplicative self-convolution (w *_G w)(g_s) = sum_{r1+r2 = s mod m_p} w(g_{r1}) w(g_{r2}) mod p!
print("Scanning odd primes 5 <= p <= 109 at N = m_p = (p-1)/2:")
hadamard_hits = []
for p in sp.primerange(5, 110):
    mp = (p - 1) // 2
    # irregular indices of p:
    irreg_2k = [2 * k for k in range(1, mp) if mod_p_rational(bt_cache[k], p) == 0]
    # Build N=mp mod p matrix H2_{u,v} = (b~_{u+v})^2 mod p for 1 <= u,v <= mp
    # Need bt_cache up to 2*mp = p - 1 <= 108 (in cache!)
    bt_mod = [mod_p_rational(bt_cache[k], p) for k in range(1, 2 * mp + 1)]
    H1_rows = [[bt_mod[u + v + 1] for v in range(mp)] for u in range(mp)]
    H2_rows = [[(bt_mod[u + v + 1] ** 2) % p for v in range(mp)] for u in range(mp)]
    corank_H1 = mp - gf_rank(H1_rows, p)
    corank_H2 = mp - gf_rank(H2_rows, p)

    # Also compute exact Fourier spectrum w(g) on G_p = (F_p^*)^2!
    # From sum_{a=1}^{2p} (-1)^a a^(2k) == 4*k*p*b~_k (mod p^2), or directly invert Vandermonde on G_p:
    # Actually let's check the closed form of w(x^2) for x in {2, 4, ..., p-1}:
    # Wait: let's invert or test formula w((2t)^2) mod p!
    prim = sp.primitive_root(p)
    g0 = (prim * prim) % p  # generator of G_p of order mp
    # Discrete Fourier transform on G_p: b~_k = sum_{r=0}^{mp-1} w_r * g0^{r*k}
    # Multiply by g0^{-r0 * k} and sum k = 1 .. mp: sum_{k=1}^{mp} b~_k * g0^{-r0*k} = mp * w_{r0} (mod p)
    inv_mp = pow(mp, -1, p)
    w_spec = []
    for r0 in range(mp):
        g_inv = pow(g0, (-r0) % mp, p)
        s = 0
        g_pow = g_inv
        for k in range(1, mp + 1):
            s = (s + bt_mod[k - 1] * g_pow) % p
            g_pow = (g_pow * g_inv) % p
        w_spec.append((s * inv_mp) % p)
    # Self-convolution (w * w)_s = sum_{r=0}^{mp-1} w_r * w_{(s-r) % mp} mod p
    conv_zeros = []
    for s in range(mp):
        c_s = sum(w_spec[r] * w_spec[(s - r) % mp] for r in range(mp)) % p
        if c_s == 0:
            conv_zeros.append(pow(g0, s, p))
    assert corank_H2 == len(conv_zeros), f"Mismatch at p={p}: corank={corank_H2} vs conv_zeros={len(conv_zeros)}"
    if corank_H2 > 0 or len(irreg_2k) > 0:
        hadamard_hits.append((p, mp, irreg_2k, corank_H1, corank_H2, conv_zeros))
        print(f"  p={p:3d} (m_p={mp:2d}) | irreg 2k={str(irreg_2k):10s} | corank(H1)={corank_H1} | "
              f"corank(H2_sq)={corank_H2} | conv_zero g in G_p: {conv_zeros}")

# Also check Archimedean vs p-adic bucket scaling of Hadamard square H2_N = ((b~_{i+j})^2) for N = 6, 10, 14, 18:
print("\nArchimedean log|det H2_N| vs Kubota-Leopoldt bucket baseline sum_{p<=2N} v_p^base(N) log p:")
for N in [6, 10, 14, 18]:
    M1 = sp.Matrix(N, N, lambda i, j: bt_cache[i + j + 2])
    M2 = sp.Matrix(N, N, lambda i, j: bt_cache[i + j + 2] ** 2)
    d1 = M1.det()
    d2 = M2.det()
    log_d1 = math.log(abs(int(d1.p))) - math.log(abs(int(d1.q)))
    log_d2 = math.log(abs(int(d2.p))) - math.log(abs(int(d2.q)))
    # True odd p-adic sum up to 2N+1:
    base_sum = 0.0
    true_h1_le2N = 0.0
    true_h2_le2N = 0.0
    for p in sp.primerange(3, 2 * N + 2):
        mp = (p - 1) // 2
        K = N // mp
        r = N % mp
        v_base = r * (K + 1) * K + (mp - r) * K * (K - 1)
        base_sum += v_base * math.log(p)
        true_h1_le2N += padic_val(d1, p) * math.log(p)
        true_h2_le2N += padic_val(d2, p) * math.log(p)
    print(f"  N={N:2d} | log|det H1|={log_d1:7.2f}, sum_{{p<=2N+1}} v_p(H1)log p={true_h1_le2N:7.2f} (base={base_sum:7.2f}) | "
          f"log|det H2_sq|={log_d2:7.2f}, sum_{{p<=2N+1}} v_p(H2_sq)log p={true_h2_le2N:7.2f} "
          f"(ratio H2/base = {log_d2/max(base_sum,1e-9):.2f})")

print("\n" + "=" * 88)
print("CHECK C: Construction 1 — Explicit Fil(A) Subobject Pairs (U, V) & Leading-Term Ratios")
print("=" * 88)

# Model 1-Col: Coleman Logarithmic Derivative / Smoothed Bernoulli Jet Graph in Fil(A)
# Write b~_n = num_n / 2^{e_n} with gcd(num_n, 2) = 1.
# In A = (Z^{2M}, G_alpha = diag(I_M, alpha^2 I_M)):
#   Lambda_U = span_Z { (2^{e_n} e_n, num_n e_n)?? Wait: let's make sure Lambda_U is SATURATED in Z^{2M}! }
# Since gcd(2^{e_n}, num_n) = 1, the vector u_n = (2^{e_n} * e_n^{(1)}, num_n * e_n^{(2)}) IS primitive!
# Thus Lambda_U =bigoplus_{n=1}^M Z * u_n is saturated in Z^{2M},
# Lambda_V = Z^M \oplus 0 is saturated in Z^{2M},
# Lambda_{U \cap V} = {0} (so h(U \cap V) = 0),
# Lambda_{U + V} = Z^{2M},
# Quotient Lambda_{U+V} / (Lambda_U + Lambda_V) \cong \bigoplus_{n=1}^M Z / |num_n| Z !
# Wait: at p = 2, gcd(num_n, 2) = 1 so Delta_2 = 0! All torsion is at odd primes p | num_n!
# Let's compute exact Fil(A) quantities for alpha = 1 (unit Euclidean metric) and alpha -> infinity,
# and compare H_glob(U, V) against:
#   (i) Full torsion sum_{p>=3} (log p) Delta_p(U, V; [0, inf))
#   (ii) Windowed mod-p intersection sum_{3 <= p <= 2M+1} (log p) Delta_p(U, V; [0, 1]) (true vs hypothetical all-irregular i(p)>=1)
print("[C1] Model 1-Col (Coleman Jet Coefficient Direct-Sum / Graph Lattice in Fil(A)):")
print("  M | H_glob(alpha=1) | H_glob(alpha->inf) | M^2 log M | I_full(all p) | I_win_true(p<=2M+1) | I_win_hyp(all irreg) | Ratio H/I_hyp")
for M_val in [8, 12, 16, 20, 24, 30, 36]:
    h_alpha1 = 0.0
    h_inf = 0.0
    for n in range(1, M_val + 1):
        bt = bt_cache[n]
        num_n = abs(int(bt.p))
        den_n = abs(int(bt.q))  # power of 2
        # alpha = 1: h(u_n) = 1/2 log(den_n^2 + num_n^2), h(V)=0, h(U+V)=0
        h_alpha1 += 0.5 * math.log(float(den_n)**2 + float(num_n)**2)
        # alpha -> inf: 1/2 log(den_n^2 / alpha^2 + num_n^2) -> log(num_n)
        if num_n > 0:
            h_inf += math.log(num_n)
    # I_full = sum_{n=1}^M log |num_n| (since num_n is odd!)
    i_full = h_inf
    # Windowed I_p = [0, 1] for 3 <= p <= 2*M_val + 1:
    # For each odd prime p <= 2*M_val + 1, Delta_p(U, V; [0, 1]) = #{1 <= n <= M_val : p | num_n}
    i_win_true = 0.0
    i_win_hyp = 0.0
    for p in sp.primerange(3, 2 * M_val + 2):
        mp = (p - 1) // 2
        hits_true = sum(1 for n in range(1, M_val + 1) if int(bt_cache[n].p) % p == 0)
        # Under counter-hypothesis "every prime p is irregular (i(p) >= 1)":
        # at least one residue r0 in {1, ..., mp-1} has p | b~_{r0 + k*mp}, giving floor((M_val + mp - 1)/mp) >= floor(M_val/mp) hits
        # (Use generous upper bound ceil(M_val / mp) for counter-hypothesis!)
        hits_hyp = max(hits_true, (M_val + mp - 1) // mp)
        i_win_true += hits_true * math.log(p)
        i_win_hyp += hits_hyp * math.log(p)
    m2_logm = (M_val ** 2) * math.log(M_val)
    print(f" {M_val:2d} | {h_alpha1:15.2f} | {h_inf:18.2f} | {m2_logm:9.2f} | {i_full:13.2f} | "
          f"{i_win_true:19.2f} | {i_win_hyp:20.2f} | {h_inf / i_win_hyp:13.3f}")

# Model 1-Kum: Can coupling coordinates via Kummer difference / Hankel graph in Fil(A) reduce the ratio < 1?
# Let's test TWO coupled Fil(A) models:
# (a) Hankel Graph Subobject Pair in Z^{2N}: U = Graph(2^{E_N} H_N) saturated, V = Z^N \oplus 0!
#Wait: be careful! If we multiply H_N by a global 2^{E_N}, it introduces 2-adic torsion, whereas over Z[1/2]
# (or scaling column j by 2^{e_j} or using optimal metric), the odd-prime Fil(A) height budget is log|det H_N| + log(2-power)!
# Actually, let's compute the EXACT saturated lattice of U = { (x, H_N x) : x in Q^N } \cap Z^{2N} in Z^{2N}!!
# Let's write a helper for exact saturated lattice height and local excess intersection Delta_p(U, V; I_p) for ANY Q-matrix M_op!
def analyze_fila_graph(M_q: sp.Matrix, alpha: float = 1e6):
    """
    Given an R_out x N_in matrix M_q over Q, consider ambient Z^{N_in + R_out} with metric diag(I_{N_in}, alpha^2 I_{R_out}).
    U = { (x, M_q x) : x in Q^{N_in} }, V = Q^{N_in} \oplus {0}.
    Find exact Z-basis of Lambda_U = U \cap Z^{N_in + R_out}:
      x in Z^{N_in} AND M_q x in Z^{R_out}!
    Wait: M_q x in Z^{R_out} defines a sublattice L_dom <= Z^{N_in}!
    Let's compute L_dom exactly via integer HNF / nullspace!
    """
    R_out, N_in = M_q.rows, M_q.cols
    # Clear denominator per row or globally:
    denom = 1
    for val in M_q:
        denom = math.lcm(denom, int(val.q))
    M_int = (M_q * denom).applyfunc(int)  # M_q = (1/denom) * M_int
    # Condition M_q x in Z^{R_out} <=> M_int x == 0 (mod denom) <=> exists y in Z^{R_out} s.t. M_int x - denom * y = 0.
    # Equivalently, Lambda_U = { (x, y) in Z^{N_in + R_out} : M_int x - denom * y = 0 } = ker_Z([M_int, -denom * I_{R_out}])!
    # Wait: if denom is a power of 2, then at EVERY ODD PRIME p, L_dom \otimes Z_p = Z_p^{N_in}!
    # And [Z^{N_in} : L_dom] is purely a power of 2!
    return denom, M_int

print("\n[C2] Exact O(N^2) Constant Audit for Hankel Fil(A) Graph Pair (U_Hankel, V_Hankel):")
print("  Comparing Archimedean height log|det H_N| vs small-prime Kubota-Leopoldt sum_{3<=p<=2N+1} v_p(det H_N) log p")
print("  and remainder sum_{p > 2N+1} v_p(det H_N) log p (normalized by N^2):")
print("   N | log|det H_N| | 2N^2 log N | I_loc(p<=2N+1) | (log|det| - I_loc)/N^2 | Ratio log|det| / I_loc(p<=2N+1)")
for N in [6, 8, 10, 12, 14, 16, 18, 20, 22]:
    H_mat = sp.Matrix(N, N, lambda i, j: bt_cache[i + j + 2])
    det_H = H_mat.det()
    # Odd part of numerator and 2-adic denominator:
    num_H = abs(int(det_H.p))
    den_H = abs(int(det_H.q))  # purely a power of 2!
    assert (den_H & (den_H - 1)) == 0, "Denominator not a power of 2!"
    log_arch = math.log(num_H) - math.log(den_H)
    # Note: log(num_H) = sum_{all odd p | num_H} v_p(det H_N) log p = log|det H_N| + v_2(den_H)*log 2!
    i_loc_le2N = 0.0
    for p in sp.primerange(3, 2 * N + 2):
        vp = padic_val_int(num_H, p)
        i_loc_le2N += vp * math.log(p)
    lead = 2.0 * (N ** 2) * math.log(N)
    diff_n2 = (log_arch - i_loc_le2N) / (N ** 2)
    ratio = log_arch / max(i_loc_le2N, 1e-9)
    print(f"  {N:2d} | {log_arch:12.2f} | {lead:10.2f} | {i_loc_le2N:14.2f} | {diff_n2:+22.4f} | {ratio:31.4f}")

# (b) Test Underdetermined / Non-trivial Intersection Fil(A) Pair (dim U + dim V > dim(U+V), U \cap V != 0)
# Construct in Q^{2M}: U = Graph of Coleman diagonal D_M = diag(b~_1, ..., b~_M) (dim M),
# and V = { (x, y) in Q^{2M} : y_n = 0 for 1 <= n <= M-1, y_M free } (dim M + 1)!
# Then dim U = M, dim V = M + 1, U + V = Q^{2M} (dim 2M), and U \cap V = span{(e_M, b~_M e_M)} (dim 1 != 0)!
print("\n[C3] Non-trivial Intersection Fil(A) Verification (Theorem 2.34 with U \\cap V != 0, M=16 so p=37 hits n=16):")
M_nt = 16
# Saturated basis of U: u_n = (den_n e_n, num_n e_n) for n=1..16
# Saturated basis of U \cap V: only n = 16 has y_1..y_15 = 0, so Lambda_{U \cap V} = Z * u_16!
# Notice what happens! The intersection term -h(U \cap V) CANCELS u_16 from h(U), leaving ONLY n=1..15 in the torsion quotient!
h_U = sum(0.5 * math.log(float(bt_cache[n].q)**2 + float(bt_cache[n].p)**2) for n in range(1, M_nt + 1))
h_V = 0.0  # standard coordinate subspace of dim M+1 under alpha=1
h_UV_sum = 0.0  # Z^{2M} under alpha=1
h_U_cap_V = 0.5 * math.log(float(bt_cache[M_nt].q)**2 + float(bt_cache[M_nt].p)**2)
lhs_thm234 = h_U + h_V - h_UV_sum - h_U_cap_V
rhs_torsion = sum(math.log(abs(int(bt_cache[n].p))) for n in range(1, M_nt))  # n=1..15!
print(f"  M=16 (alpha=1): h(U)={h_U:.4f}, h(U\\cap V)={h_U_cap_V:.4f}")
print(f"  Theorem 2.34 budget h(U)+h(V)-h(U+V)-h(U\\cap V) = {lhs_thm234:.4f} >= sum_p (log p) Delta_p = {rhs_torsion:.4f} "
      f"(exact ratio = {lhs_thm234 / rhs_torsion:.6f})")

print("\n" + "=" * 88)
print("CHECK D: Construction 2A — ATG 3-Leg Planar Triangle Tensors (Ranks, Cuts & Budgets)")
print("=" * 88)

# Compare four 3-leg tensors of size N x N x N (or N x N x 2N for channel-pinned) at N = m_p
# for p = 13 (reg, m=6), p = 31 (reg, m=15), and p = 37 (irreg at 2k=32 -> k=16, m=18):
#   T^(1)_{i,j,k} = b~_{i+j+k}                      (1 <= i,j,k <= N)
#   T^(2)_{i,j,k} = delta_{i+j, k+1} * b~_{k+1}     (1 <= i,j <= N, 1 <= k <= 2N-1, so k+1 in [2, 2N])
#   T^(3)_{i,j,k} = delta_{i+j, k+1} * binom(2(i+j)-1, 2i-1)/(2(i+j)-1) * b~_i * b~_j  (Riccati bilinear 3-leg!)
#   T^(4)_{i,j,k} = b~_{i+j} * b~_{j+k} * b~_{k+i}  (Triangle network 3-leg tensor, 1 <= i,j,k <= N)

for p in [13, 31, 37]:
    mp = (p - 1) // 2
    N = mp
    bt_m = {k: mod_p_rational(bt_cache[k], p) for k in range(1, 3 * N + 2)}
    irreg_k = [k for k in range(1, 2 * N + 1) if bt_m[k] == 0]

    # T^(1): N x N x N, flatten along leg 1 (N x N^2) and leg 3 (symmetric)
    flat1_T1 = [[bt_m[i + j + k] for j in range(1, N + 1) for k in range(1, N + 1)] for i in range(1, N + 1)]
    rk_T1 = gf_rank(flat1_T1, p)

    # T^(2): N x N x (2N-1), entry (i, j, k_sum) = delta_{i+j, k_sum} * b~_{k_sum} for k_sum in 2..2N
    # Flatten along leg 3 (size (2N-1) x N^2) and leg 1 (size N x N(2N-1)):
    flat3_T2 = []
    for k_sum in range(2, 2 * N + 1):
        # row has nonzero bt_m[k_sum] wherever i+j == k_sum
        # Since it's disjoint across k_sum, rank(flat3_T2) is literally #{k_sum in 2..2N : bt_m[k_sum] != 0}!
        row = [bt_m[k_sum] if (i + j == k_sum) else 0 for i in range(1, N + 1) for j in range(1, N + 1)]
        flat3_T2.append(row)
    flat1_T2 = [[bt_m[i + j] if (i + j == k_sum) else 0 for j in range(1, N + 1) for k_sum in range(2, 2 * N + 1)]
                for i in range(1, N + 1)]
    rk3_T2 = gf_rank(flat3_T2, p)
    rk1_T2 = gf_rank(flat1_T2, p)

    # T^(3) (Riccati 3-leg): (i, j, k_sum) = delta_{i+j, k_sum} * (2*k_sum - 2)!/((2i-1)!(2j-1)!) * b~_i * b~_j mod p
    # Note: sum_{i+j=k_sum} T^(3)_{i,j,k_sum} == -b~_{k_sum}!
    flat3_T3 = []
    for k_sum in range(2, 2 * N + 1):
        row = []
        for i in range(1, N + 1):
            for j in range(1, N + 1):
                if i + j == k_sum:
                    c_ij = int(sp.factorial(2 * k_sum - 2) // (sp.factorial(2 * i - 1) * sp.factorial(2 * j - 1))) % p
                    val = (c_ij * bt_m[i] * bt_m[j]) % p
                    row.append(val)
                else:
                    row.append(0)
        flat3_T3.append(row)
    flat1_T3 = []
    for i in range(1, N + 1):
        row = []
        for j in range(1, N + 1):
            k_sum = i + j
            c_ij = int(sp.factorial(2 * k_sum - 2) // (sp.factorial(2 * i - 1) * sp.factorial(2 * j - 1))) % p
            val = (c_ij * bt_m[i] * bt_m[j]) % p
            for ks in range(2, 2 * N + 1):
                row.append(val if ks == k_sum else 0)
        flat1_T3.append(row)
    rk3_T3 = gf_rank(flat3_T3, p)
    rk1_T3 = gf_rank(flat1_T3, p)

    # T^(4) (Triangle network b~_{i+j}*b~_{j+k}*b~_{k+i}):
    flat1_T4 = [[(bt_m[i + j] * bt_m[j + k] * bt_m[k + i]) % p
                 for j in range(1, N + 1) for k in range(1, N + 1)]
                for i in range(1, N + 1)]
    rk_T4 = gf_rank(flat1_T4, p)

    print(f"  p={p:2d} (N=m_p={N:2d}, irreg k in [1,2N]={irreg_k}):")
    print(f"    T^(1) [b~_{{i+j+k}}]            : leg-1/2/3 rank = ({rk_T1}/{N}, {rk_T1}/{N}, {rk_T1}/{N})")
    print(f"    T^(2) [delta_{{i+j,k}} b~_k]     : leg-1,2 rank = {rk1_T2}/{N} | leg-3 rank = {rk3_T2}/{2*N-1} (drops by {2*N-1 - rk3_T2}!)")
    print(f"    T^(3) [Riccati delta b~_i b~_j]: leg-1,2 rank = {rk1_T3}/{N} (drops by {N - rk1_T3}!) | leg-3 rank = {rk3_T3}/{2*N-1}")
    print(f"    T^(4) [b~_{{i+j}}b~_{{j+k}}b~_{{k+i}}] : leg-1/2/3 rank = ({rk_T4}/{N}, {rk_T4}/{N}, {rk_T4}/{N})")

# Test Kubota-Leopoldt 3-leg bucket Taylor divisibility when N > m_p (p = 7, m_p = 3, N = 9 so K = 3 buckets):
# Apply single-leg bucket finite-difference operator Delta_{m_p}^a on each leg (a, b, c in {0, 1, 2})
# and check minimum p-adic valuation of transformed 3-leg tensor entries for T^(1) vs T^(2)!
p_b = 7
mp_b = 3
N_b = 9  # K = 3 layers: alpha = 0, 1, 2 in each bucket u in {1, 2, 3}
# Difference matrix D of size 9 x 9: for each bucket u in {0, 1, 2} and order a in {0, 1, 2}:
# row (u, a) applies sum_{r=0}^a (-1)^{a-r} binom(a, r) to index u + r*mp_b
D_rows = []
orders_leg = []
for u in range(mp_b):
    for a in range(N_b // mp_b):
        row = [sp.Integer(0)] * N_b
        for r in range(a + 1):
            row[u + r * mp_b] = ((-1) ** (a - r)) * sp.binomial(a, r)
        D_rows.append(row)
        orders_leg.append(a)

# Transform T^(1)_{i,j,k} = b~_{i+j+k} (1-indexed: i,j,k in 1..9) under D \otimes D \otimes D:
t1_bucket_ok = True
min_excess_T1 = 999
t2_violations = 0
# Also build N_b x N_b x N_b version of T^(2): T^(2,mod)_{i,j,k} = 1_{i+j == k (mod N_b)? No, exact delta_{i+j, k+N_b//2} b~}
# Better: test T^(2)_{i,j,k} on 1<=i,j<=9, 2<=k<=18 with bucket difference of step mp_b=3 on leg 3 as well!
D3_rows = []
orders_leg3 = []
M3_b = 2 * N_b - 1  # 17 entries: k_sum = 2 .. 18
for w in range(mp_b):
    # indices idx in 0..16 with idx % 3 == w
    idxs = [idx for idx in range(M3_b) if idx % mp_b == w]
    for c_ord in range(len(idxs)):
        row = [sp.Integer(0)] * M3_b
        for r in range(c_ord + 1):
            row[idxs[r]] = ((-1) ** (c_ord - r)) * sp.binomial(c_ord, r)
        D3_rows.append(row)
        orders_leg3.append(c_ord)

# Precompute T1 array and T2 array as exact Rationals
T1_arr = [[[bt_cache[i + j + k + 3] for k in range(N_b)] for j in range(N_b)] for i in range(N_b)]
# Apply D on leg 1, 2, 3 for T1:
def transform_3leg(arr, D1, D2, D3):
    # leg 1
    n1, n2, n3 = len(arr), len(arr[0]), len(arr[0][0])
    m1, m2, m3 = len(D1), len(D2), len(D3)
    tmp1 = [[[sum(D1[a][i] * arr[i][j][k] for i in range(n1)) for k in range(n3)] for j in range(n2)] for a in range(m1)]
    tmp2 = [[[sum(D2[b][j] * tmp1[a][j][k] for j in range(n2)) for k in range(n3)] for b in range(m2)] for a in range(m1)]
    out = [[[sum(D3[c][k] * tmp2[a][b][k] for k in range(n3)) for c in range(m3)] for b in range(m2)] for a in range(m1)]
    return out

T1_hat = transform_3leg(T1_arr, D_rows, D_rows, D_rows)
for a_idx in range(N_b):
    for b_idx in range(N_b):
        for c_idx in range(N_b):
            expected = orders_leg[a_idx] + orders_leg[b_idx] + orders_leg[c_idx]
            val = T1_hat[a_idx][b_idx][c_idx]
            vp = padic_val(val, p_b)
            if vp < expected:
                t1_bucket_ok = False
            min_excess_T1 = min(min_excess_T1, vp - expected)

T2_arr = [[[bt_cache[i + j + 2] if (i + j == k_idx) else sp.Integer(0)
            for k_idx in range(M3_b)] for j in range(N_b)] for i in range(N_b)]
T2_hat = transform_3leg(T2_arr, D_rows, D_rows, D3_rows)
max_deficit_T2 = 0
for a_idx in range(N_b):
    for b_idx in range(N_b):
        for c_idx in range(M3_b):
            expected = orders_leg[a_idx] + orders_leg[b_idx] + orders_leg3[c_idx]
            val = T2_hat[a_idx][b_idx][c_idx]
            vp = padic_val(val, p_b)
            if vp < expected:
                t2_violations += 1
                max_deficit_T2 = max(max_deficit_T2, expected - vp)

print(f"\n[D2] 3-Leg Kubota-Leopoldt Bucket Taylor Divisibility Test at p=7 (m_7=3, N=9, K=3):")
print(f"  T^(1) [b~_{{i+j+k}}]        : v_7(T^_abc) >= a + b + c holds EVERYWHERE = {t1_bucket_ok} (min margin = {min_excess_T1})")
print(f"  T^(2) [delta_{{i+j,k}} b~_k] : violations of v_7 >= a + b + c = {t2_violations} entries (max deficit = {max_deficit_T2}, i.e. v_7 = 0 even at a+b+c={max_deficit_T2}!)")

print("\n" + "=" * 88)
print("CHECK E: Construction 2B — Family 384 Two-Prime Digit Amplification Audit on Mod-p^2 Jets")
print("=" * 88)

# E1. Show remainder-block destruction when summing alternating powers over a q-power interval [1, 2*q^m]
# vs a true 2*p-interval [1, 2*p] at irregular prime p = 37 (2n = 32, n = 16):
q_aux = 3
p_irreg = 37
n_irreg = 16  # 2n = 32, where 37 | B_32
print(f"[E1] Remainder-block obstruction at p={p_irreg}, 2n={2*n_irreg} (where 37 | b~_16) for auxiliary q={q_aux}:")
for m_pow in [1, 3, 9, 27]:  # m = q^u
    L_qm = q_aux ** m_pow
    # Wait: for m_pow=27, 3^27 is huge, compute sum_{a=1}^{2*L_qm} (-1)^a a^{2n} mod p^2 algebraically via block decomposition!
    p2 = p_irreg * p_irreg
    num_full_blocks = L_qm // p_irreg
    rem_r = L_qm % p_irreg
    full_block_sum = sum(((-1)**a) * pow(a, 2 * n_irreg, p2) for a in range(1, 2 * p_irreg + 1)) % p2
    rem_block_sum = sum(((-1)**a) * pow(a, 2 * n_irreg, p2) for a in range(1, 2 * rem_r + 1)) % p2
    total_mod_p2 = (num_full_blocks * full_block_sum + rem_block_sum) % p2
    print(f"  m = {m_pow:2d} (q^m mod 37 = {rem_r:2d}): full_2p_block mod 37^2 = {full_block_sum} (v_37 >= 2!), "
          f"remainder_block [1, {2*rem_r:2d}] mod 37 = {rem_block_sum % p_irreg:2d} != 0 -> total mod 37 = {total_mod_p2 % p_irreg:2d}")

# E2. Slope-separated m-fold power of Coleman/Riccati generating series f(t_1)...f(t_m):
# Compare height vs local p-adic gain for m = 1, 2, 3, 4 across M = 18 (capturing p=37 at n=16):
print("\n[E2] Multi-variable slope-separated m-fold product [t_1^{2n-1}...t_m^{2n-1}] tanh(t_1)...tanh(t_m):")
for m_mult in [1, 2, 3, 5]:
    # Diagonal coefficient cleared of factorials is (b~_n)^m:
    # Total height over n=1..18 vs hypothetical all-irregular local gain over p<=37:
    M_cut = 18
    H_m = sum(m_mult * math.log(abs(int(bt_cache[n].p))) for n in range(1, M_cut + 1) if abs(int(bt_cache[n].p)) > 0)
    I_true_m = sum(
        m_mult * sum(1 for n in range(1, M_cut + 1) if int(bt_cache[n].p) % p == 0) * math.log(p)
        for p in sp.primerange(3, 2 * M_cut + 2)
    )
    I_hyp_m = sum(
        m_mult * ((M_cut + ((p - 1) // 2) - 1) // ((p - 1) // 2)) * math.log(p)
        for p in sp.primerange(3, 2 * M_cut + 2)
    )
    print(f"  multiplicity m = {m_mult} (M={M_cut}): H_glob = {H_m:8.2f}, I_true(p=37) = {I_true_m:6.2f}, "
          f"I_hyp(all irreg) = {I_hyp_m:7.2f} -> Ratio H_glob / I_hyp = {H_m / I_hyp_m:.4f} (INVARIANT in m!)")
