import math
from fractions import Fraction
import sympy as sp
from bp5_exact_scan import pf_fast, precompute_Fuk, intervals_to_jumps

W_3456 = [
    (Fraction(1, 6), Fraction(1, 5), 1),
    (Fraction(1, 5), Fraction(1, 4), -2),
    (Fraction(1, 3), Fraction(2, 5), 3),
]

def padic_det_valuation(mat_frac, p: int, prec: int = 80) -> int:
    """
    Exact p-adic valuation of det(mat_frac) over Q_p using p-adic Gaussian elimination mod p^prec.
    mat_frac is n x n list of Fractions.
    """
    n = len(mat_frac)
    # Find minimum p-adic valuation among all entries to shift into Z_p
    min_v = 0
    parsed = [[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            f = mat_frac[i][j]
            if f == 0:
                parsed[i][j] = (0, 1, 999999)
                continue
            num = f.numerator
            den = f.denominator
            v = 0
            while num % p == 0:
                v += 1
                num //= p
            while den % p == 0:
                v -= 1
                den //= p
            if v < min_v:
                min_v = v
            parsed[i][j] = (num, den, v)

    mod = p ** prec
    A = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            num, den, v = parsed[i][j]
            if v >= 999999:
                A[i][j] = 0
            else:
                shift = v - min_v
                if shift >= prec:
                    A[i][j] = 0
                else:
                    inv_den = pow(den % mod, -1, mod)
                    A[i][j] = (num * inv_den * (p ** shift)) % mod

    total_v = n * min_v
    for col in range(n):
        # Find pivot row >= col with minimal p-adic valuation
        best_r = -1
        best_v = prec + 1
        for r in range(col, n):
            val = A[r][col] % mod
            if val == 0:
                continue
            v = 0
            tmp = val
            while tmp % p == 0:
                v += 1
                tmp //= p
            if v < best_v:
                best_v = v
                best_r = r
                if v == 0:
                    break
        if best_r == -1 or best_v >= prec - 5:
            raise ValueError(f"Precision {prec} too small at p={p}, col={col}, best_v={best_v}")
        if best_r != col:
            A[col], A[best_r] = A[best_r], A[col]
        total_v += best_v
        piv_unit = (A[col][col] // (p ** best_v)) % mod
        inv_piv = pow(piv_unit, -1, mod)
        # Normalize or eliminate below
        for r in range(col + 1, n):
            if A[r][col] == 0:
                continue
            # A[r][col] is divisible by p^best_v by pivot choice!
            factor = ((A[r][col] // (p ** best_v)) * inv_piv) % mod
            for c in range(col, n):
                A[r][c] = (A[r][c] - factor * A[col][c]) % mod
    return total_v

def build_frac_and_c5_matrices(row_list, col_list, jumps):
    max_u = max(max(a for a, _ in row_list), max(b for b, _ in col_list))
    max_k = max(r for _, r in row_list) + max(s for _, s in col_list)
    lam_uk = precompute_Fuk(max_u, max_k, jumps)
    n = len(row_list)
    K_mat = [[Fraction(0, 1)]*n for _ in range(n)]
    C5_mat = [[Fraction(0, 1)]*n for _ in range(n)]
    for i, (a, r) in enumerate(row_list):
        for j, (b, s) in enumerate(col_list):
            pf = pf_fast(a, r, b, s)
            val = Fraction(0, 1)
            c5 = Fraction(0, 1)
            for (u, k), c in pf.items():
                val += c * lam_uk[(u, k)]
                if k == 5:
                    c5 += c
            K_mat[i][j] = val
            C5_mat[i][j] = c5
    return K_mat, C5_mat

def test_family_closure(title, rows, cols, jumps, kappa5: int):
    """
    For W_3456: Sum_{w} - Lambda_w == kappa5 * B_{p-5} * C5 (mod p), where kappa5 = 168!
    Wait: earlier we found (Sum - Lambda)/(c5 * B_{p-5}) = +168 mod p!
    So Lambda == Sum - 168 * B_{p-5} * C5 (mod p).
    Hence if p WAS in W_5 (B_{p-5} = 0 mod p), Lambda would equal Sum mod p!
    To simulate p in W_5 for an arbitrary prime p > 5, we add +168 * (B_{p-5} mod p) * C5 to K_mat!
    Let's verify that for p > 6*a_max, the simulated matrix K_mat^{(p)} indeed has rank <= |S_p| mod p!
    """
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.domains import QQ
    n = len(rows)
    K_mat, C5_mat = build_frac_and_c5_matrices(rows, cols, jumps)
    DM = DomainMatrix([[QQ(f.numerator, f.denominator) for f in row] for row in K_mat], (n, n), QQ)
    det_q = DM.det()
    log_det_inf = math.log(abs(int(det_q.numerator))) - math.log(abs(int(det_q.denominator)))
    log_den_real = math.log(abs(int(det_q.denominator)))

    a_max = max(max(a for a, _ in rows), max(b for b, _ in cols))
    p_limit = int(math.ceil(20.0 * n / 3.0)) + 5

    sum_vp_real_logp = 0.0
    sum_vp_ifW5_logp = 0.0
    sum_poles_only_logp = 0.0
    sum_gain_W5_logp = 0.0

    print(f"\n=== {title} (n={n}, a_max={a_max}) ===")
    for p in sp.primerange(2, p_limit + 1):
        vp_real = padic_det_valuation(K_mat, p, prec=100)
        sum_vp_real_logp += vp_real * math.log(p)
        if p <= 5:
            # Small bad primes for denominators {3,4,5,6}
            vp_w5 = vp_real
        else:
            Bp5 = sp.bernoulli(p - 5)
            bp5_mod = (int(Bp5.p) * pow(int(Bp5.q), -1, p)) % p
            # Add kappa5 * bp5_mod * C5_mat
            shift_c = Fraction(kappa5 * bp5_mod, 1)
            Kp_mat = [
                [K_mat[i][j] + shift_c * C5_mat[i][j] for j in range(n)]
                for i in range(n)
            ]
            vp_w5 = padic_det_valuation(Kp_mat, p, prec=100)
            # Sanity check for large primes p > 6*a_max:
            if p > 6 * a_max:
                # Count |S_p| for W_3456: (1/6, 1/4) \ {p/5} union (1/3, 2/5)
                sp_cnt = sum(1 for t in range(1, p // 2 + 1)
                             if (p / 6 < t < p / 5) or (p / 5 < t < p / 4) or (p / 3 < t < 2 * p / 5))
                expected_min = max(0, n - sp_cnt)
                assert vp_w5 >= expected_min, f"Rank collapse failed at p={p}: vp_w5={vp_w5} < {expected_min}"
        sum_vp_ifW5_logp += vp_w5 * math.log(p)
        if vp_real < 0:
            sum_poles_only_logp += (-vp_real) * math.log(p)
        sum_gain_W5_logp += (vp_w5 - vp_real) * math.log(p)

    print(f"  log|det K_n|_inf / n^2           = {log_det_inf / (n*n):+10.5f}")
    print(f"  log(den det K_n) / n^2           = {log_den_real / (n*n):+10.5f} (check poles <= 20n/3: {sum_poles_only_logp/(n*n):.5f})")
    print(f"  Sum_{{p<=20n/3}} v_p^real log p/n^2 = {sum_vp_real_logp / (n*n):+10.5f}")
    print(f"  Sum_{{p<=20n/3}} v_p^ifW5 log p/n^2 = {sum_vp_ifW5_logp / (n*n):+10.5f}  <-- COMPARE WITH log|det|_inf/n^2!")
    margin = (sum_vp_ifW5_logp - log_det_inf) / (n * n)
    print(f"  >>> NET SURPLUS (LHS_ifW5 - RHS_arch) / n^2 = {margin:+10.5f} <<<")

jumps_3456 = intervals_to_jumps(W_3456)

from bp5_det_experiment import basis_mixed_hti, basis_asym_3_vs_2, basis_alt32

for k in [1, 2, 3]:
    r, c = basis_mixed_hti(k)
    test_family_closure(f"W_3456 + Mixed (10k, k={k})", r, c, jumps_3456, kappa5=168)

# Also test HTI note's parameter ratios X=0.56, Y=0.295, Z=0.145 (2Y-Z = 0.445)!
# E.g. n = 20k: a=1..3k (3,3) [9k]; a=3k+1..9k alt (2,1)/(1,2) [9k]; a=9k+1..11k (1,1) [2k] -> total 20k!
# Here Z = 0.15, 2Y-Z = 0.45, X = 0.55! Very close to (0.56, 0.295, 0.145)!
def basis_hti_20k(k):
    rows, cols = [], []
    for a in range(1, 3 * k + 1):
        rows.extend([(a, 1), (a, 2), (a, 3)])
        cols.extend([(a, 1), (a, 2), (a, 3)])
    for a in range(3 * k + 1, 9 * k + 1):
        if (a - 3 * k) % 2 == 1:
            rows.extend([(a, 1), (a, 2)])
            cols.extend([(a, 1)])
        else:
            rows.extend([(a, 1)])
            cols.extend([(a, 1), (a, 2)])
    for a in range(9 * k + 1, 11 * k + 1):
        rows.append((a, 1))
        cols.append((a, 1))
    return rows, cols

for k in [1, 2]:
    r, c = basis_hti_20k(k)
    test_family_closure(f"W_3456 + HTI_opt (20k, k={k}, Z=0.15, 2Y-Z=0.45, X=0.55)", r, c, jumps_3456, kappa5=168)
