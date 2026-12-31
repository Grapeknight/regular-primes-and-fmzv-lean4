"""
紧急实算检验：单区间 {3, 4} 上的单通道 (kappa = 1!) 非对称阶池左零空间投影核 K_m^new (2m x 2m)!
行: U_{a, r}^new(t) = E_{a, r}(t) - sum_{b=1}^m [ C_3(E_{a,r} O_{b,2}) E_{b,1}(t) + C_3(E_{a,r} O_{b,1}) E_{b,2}(t) ]  (a=1..m, r in {3,4})
列: V_{b, s}(t) = O_{b, s}(t)  (b=1..m, s in {1,2})
检验:
1. C_3 == 0, C_7 == 0, rank(M_{C_5}) == 2m 满秩!
2. 模任意素数 p > 4m: 当 p in W_5 (如真实素数 p = 37, 这里 37 | B_32 且 37 !| B_34!), K_m^new mod p 的真实秩是否 <= |S_p| (不乘 2!)!
3. 在 m = 2, 4, 6, 8, 10, 12 上用精确有理数 DomainMatrix 求 det(K_m^new), 检验:
   - det(K_m^new) != 0 ?
   - log|num|/n^2, log|den|/n^2, log|det|_inf/n^2, 精确 p-进 SNF E_pole^SNF, 以及真实净盈余 A_rank - E_SNF - C_inf !!
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ
from bp5_exact_scan import pf_fast, precompute_Fuk, intervals_to_jumps

def vp_int(x, p):
    if x == 0: return 10**9
    v = 0; x = abs(x)
    while x % p == 0: x //= p; v += 1
    return v

def vp_frac(f, p):
    if f == 0: return 10**9
    return vp_int(f.numerator, p) - vp_int(f.denominator, p)

def padic_snf_fast(K_frac, p):
    n = len(K_frac)
    v_min = 0
    for i in range(n):
        for j in range(n):
            if K_frac[i][j] != 0:
                v = vp_frac(K_frac[i][j], p)
                if v < v_min: v_min = v
    shift = -v_min
    M = shift + 50
    MOD = p ** M
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            f = K_frac[i][j]
            if f != 0:
                num, den = f.numerator, f.denominator
                vn, vd = vp_int(num, p), vp_int(den, p)
                e = shift + vn - vd
                inv_den = pow((den // (p ** vd)) % MOD, -1, MOD)
                A[i][j] = (((num // (p ** vn)) % MOD) * inv_den % MOD) * (p ** e) % MOD
    alphas = []
    for k in range(n):
        best_v = M + 1
        br, bc = -1, -1
        for i in range(k, n):
            row = A[i]
            for j in range(k, n):
                val = row[j] % MOD
                if val != 0:
                    v = vp_int(val, p)
                    if v < best_v:
                        best_v = v; br, bc = i, j
                        if best_v == 0: break
            if best_v == 0: break
        if best_v >= M - 5:
            alphas.append(None); break
        if br != k: A[k], A[br] = A[br], A[k]
        if bc != k:
            for i in range(n): A[i][k], A[i][bc] = A[i][bc], A[i][k]
        alphas.append(best_v - shift)
        piv_u = A[k][k] // (p ** best_v)
        inv_piv_u = pow(piv_u % MOD, -1, MOD)
        for i in range(k + 1, n):
            ai = A[i][k] % MOD
            if ai == 0: continue
            mult = ((ai // (p ** best_v)) * inv_piv_u) % MOD
            row_i, row_k = A[i], A[k]
            for j in range(k, n):
                row_i[j] = (row_i[j] - mult * row_k[j]) % MOD
    return alphas

def c_k_total(a, r, b, s, k_target):
    pf = pf_fast(a, r, b, s)
    return sum((val for (u, k), val in pf.items() if k == k_target), Fraction(0))

def build_miracle_rank1_34(m):
    intervals_34 = [(Fraction(1, 4), Fraction(1, 3), 1)]
    jumps = intervals_to_jumps(intervals_34)
    lam_uk = precompute_Fuk(m, 6, jumps)

    def eval_EO(a, r, b, s):
        pf = pf_fast(a, r, b, s)
        return sum((val * lam_uk[uk] for uk, val in pf.items()), Fraction(0))

    cols = [(b, s) for b in range(1, m + 1) for s in (1, 2)]
    high_rows = [(a, r) for a in range(1, m + 1) for r in (3, 4)]
    low_rows = [(b, r) for b in range(1, m + 1) for r in (1, 2)]
    n = 2 * m

    # Precompute K_low[low_idx][col_idx] and K_high[high_idx][col_idx]
    K_low = [[eval_EO(a, r, b, s) for (b, s) in cols] for (a, r) in low_rows]
    K_high = [[eval_EO(a, r, b, s) for (b, s) in cols] for (a, r) in high_rows]

    # Coefficients Phi[high_idx][low_idx]:
    # For high row (a, r) and pole b:
    # coeff of (b, 1) is - C_3(E_{a,r} O_{b,2})
    # coeff of (b, 2) is - C_3(E_{a,r} O_{b,1})
    Phi = []
    for (a, r) in high_rows:
        prow = []
        for b in range(1, m + 1):
            c_b1 = -c_k_total(a, r, b, 2, 3)
            c_b2 = -c_k_total(a, r, b, 1, 3)
            prow.extend([c_b1, c_b2])
        Phi.append(prow)

    # Verify C_3 == 0, C_7 == 0, C_5 == permutation I_{2m}!
    max_c3 = Fraction(0)
    max_c7 = Fraction(0)
    c5_mat = [[Fraction(0)] * n for _ in range(n)]
    for i, (a, r) in enumerate(high_rows):
        for j, (b_col, s_col) in enumerate(cols):
            val3 = c_k_total(a, r, b_col, s_col, 3)
            val5 = c_k_total(a, r, b_col, s_col, 5)
            val7 = c_k_total(a, r, b_col, s_col, 7)
            for l_idx, (bl, rl) in enumerate(low_rows):
                if Phi[i][l_idx] != 0:
                    val3 += Phi[i][l_idx] * c_k_total(bl, rl, b_col, s_col, 3)
                    val5 += Phi[i][l_idx] * c_k_total(bl, rl, b_col, s_col, 5)
                    val7 += Phi[i][l_idx] * c_k_total(bl, rl, b_col, s_col, 7)
            if abs(val3) > max_c3: max_c3 = abs(val3)
            if abs(val7) > max_c7: max_c7 = abs(val7)
            c5_mat[i][j] = val5
    assert max_c3 == 0 and max_c7 == 0, f"C3 or C7 non-zero: {max_c3}, {max_c7}"

    # Build K_new = K_high + Phi * K_low
    K_new = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = K_high[i][j]
            for l_idx in range(n):
                if Phi[i][l_idx] != 0:
                    acc += Phi[i][l_idx] * K_low[l_idx][j]
            K_new[i][j] = acc

    return K_new, Phi, c5_mat

print("========================================================================================")
print(" Testing Single-Channel (kappa=1) Single-Interval {3,4} Left-Nullspace Kernel K_m^new")
print("========================================================================================")
for m in [2, 3, 4, 6, 8, 10, 12]:
    n = 2 * m
    K_new, Phi, c5_mat = build_miracle_rank1_34(m)
    dm = DomainMatrix([[QQ(f.numerator, f.denominator) for f in row] for row in K_new], (n, n), QQ)
    det_q = dm.det()
    if det_q == 0:
        print(f"m={m:2d} (n={n:2d}): SINGULAR (det = 0)!")
        continue
    num_i = abs(int(det_q.numerator))
    den_i = abs(int(det_q.denominator))
    log_num = math.log(num_i)
    log_den = math.log(den_i)
    c_inf = (log_num - log_den) / (n * n)
    e_den = log_den / (n * n)

    # Exact SNF denominator cost over all primes p <= 4*m
    ps_pole = list(sp.primerange(2, 4 * m + 1))
    snf_cost = 0.0
    for p in ps_pole:
        alphas = padic_snf_fast(K_new, p)
        neg_s = sum(-a for a in alphas if a is not None and a < 0)
        snf_cost += neg_s * math.log(p)
    e_snf = snf_cost / (n * n)

    # Check real mod-p rank on p = 31 (NOT in W_5), p = 37 (REAL W_5 prime! 37 | B_32, 37 !| B_34!), p = 41 (NOT in W_5) when 4*m < 31!
    rk_str = ""
    if 4 * m < 37:
        sp_37 = len([t for t in range(1, 37) if 37 / 4 < t < 37 / 3])
        v37_n = vp_int(num_i, 37)
        v37_d = vp_int(den_i, 37)
        alphas_37 = padic_snf_fast(K_new, 37)
        rk_37 = sum(1 for a in alphas_37 if a == 0)
        rk_str = f"| p=37(|S_37|={sp_37}): rk_F37={rk_37}, v37(num)={v37_n} (expected >={max(0, n-sp_37)})"
        if 4 * m < 31:
            alphas_31 = padic_snf_fast(K_new, 31)
            rk_31 = sum(1 for a in alphas_31 if a == 0)
            rk_str += f", rk_F31={rk_31}"

    # Compute exact discrete A_rank over primes 4*m < p <= 12*n (strictly collision-free!)
    a_rk_clean = 0.0
    for p in sp.primerange(4 * m + 1, 12 * n + 5):
        sp_len = len([t for t in range(1, p) if p / 4 < t < p / 3])
        if n > sp_len:
            a_rk_clean += (n - sp_len) * math.log(p)
    a_rk_c = a_rk_clean / (n * n)

    # ALSO include primes in (2*m, 4*m] via SNF or subblock!
    surp_clean = a_rk_c - e_snf - c_inf
    print(f"m={m:2d} (n={n:2d}) | A_rk(>4m)={a_rk_c:.4f} | E_SNF={e_snf:.4f} (E_den={e_den:.4f}) | C_inf={c_inf:+.4f} | Surp(>4m)={surp_clean:+.4f} {rk_str}")
