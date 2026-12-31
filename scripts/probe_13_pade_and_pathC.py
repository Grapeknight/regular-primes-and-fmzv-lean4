"""
深度实验 13-4 (路径 A(ii) 与 路径 C):
1. 路径 A(ii): 在固定极点池 {1, ..., M} (步函数 w = {3, 4, 5, 6}) 的高维空间中测试三大单通道 (kappa = 1) 子空间:
   - (A-ii-1) 二项式有限差分基 (Binomial Difference Subspace): 外围一阶块取 Delta^L E_{a,1}(t) = sum_{l=0}^L (-1)^l binom(L, l) E_{a+l, 1}(t) (L = 1, 2, 3, 4),
              利用超几何分子 L! / prod(t +- (a+l)) 在虚轴产生高阶衰减 O(t^{-L-1}) 并检验寄生分母对消!
   - (A-ii-2) Padé 虚轴低频矩消失子空间 (Padé Low-Frequency Moment Vanishing): 在扩展池 M = a_max + L 中选取精确整系数零空间基 P, Q,
              使外围行/列严格消去虚轴核 H_w(t) 在 t -> 0 处的前 L 阶 Taylor 偶/奇矩 (即 sum P_{i,a} a^{-2j} = 0 或 Gauss 主导奇异向量)!
   - (A-ii-3) Legendre-Padé 正交超几何多项式分子基 (shifted Legendre polynomial combinations)!
2. 路径 C: Hermite-Padé 联立有理逼近向量 vs 方阵行列式在 m = 4, 6, 8, 10, 12 上的硬核对比!
所有测试均在 m = 4, 6, 8, 10, 12 上计算精确有理矩阵 DomainMatrix.det() 的真实分子分母分解、p-进 SNF 与净盈余!
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

def pf_fast_clean(a: int, r: int, b: int, s: int):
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

def precompute_Fuk_clean(max_u: int, max_k: int, jumps):
    table = {}
    for u in range(1, max_u + 1):
        for k in range(1, max_k + 1):
            total = Fraction(0, 1)
            for y, c_end in jumps:
                s_y = Fraction(0, 1)
                for i in range(-u - 1, u + 2):
                    diff = abs(Fraction(i, 1) - y)
                    if 0 < diff < u:
                        s_y += Fraction(diff.denominator ** k, diff.numerator ** k)
                total += c_end * s_y
            table[(u, k)] = total
    return table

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
    M = shift + 45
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
        best_v = M + 1; br, bc = -1, -1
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

W_3456_IVALS = [
    (Fraction(1, 6), Fraction(1, 5), 1),
    (Fraction(1, 5), Fraction(1, 4), -2),
    (Fraction(1, 3), Fraction(2, 5), 3),
]
JUMPS_3456 = [(Fraction(1, 6), -1), (Fraction(1, 5), 3), (Fraction(1, 4), -2), (Fraction(1, 3), -3), (Fraction(2, 5), 3)]

def audit_subspace_matrix(name, K_frac, max_pole_used):
    n = len(K_frac)
    dm = DomainMatrix([[QQ(f.numerator, f.denominator) for f in row] for row in K_frac], (n, n), QQ)
    det_q = dm.det()
    if det_q == 0:
        print(f"  {name:44s} | n={n:2d}, M={max_pole_used:2d} | SINGULAR (det=0)!")
        return None
    num_i = abs(int(det_q.numerator))
    den_i = abs(int(det_q.denominator))
    log_num = math.log(num_i)
    log_den = math.log(den_i)
    c_inf = (log_num - log_den) / (n * n)
    e_den = log_den / (n * n)

    ps_pole = list(sp.primerange(2, 6 * max_pole_used + 2))
    snf_cost = 0.0
    for p in ps_pole:
        alphas = padic_snf_fast(K_frac, p)
        neg_s = sum(-a for a in alphas if a is not None and a < 0)
        snf_cost += neg_s * math.log(p)
    e_snf = snf_cost / (n * n)

    # Compute optimistic collision-free + low-collision W_5 rank drop upper bound:
    # Even under the MOST generous bound: for p > 6*M, exact (n - |S_p|)_+; for M < p <= 6*M, exact F_p rank of synthetic W_5 matrix!
    # Wait: let's compute the EXACT synthetic W_5 divisibility gain at EVERY prime p in (M, 7*n]!!
    # How? For any prime p > 2*M (no cross-pole collision a+b=p!), Wait: even for M < p <= 6*M, we know the EXACT mod-p identity!
    # No: when p <= 6*M, denominators p appear in K_frac! When we clear denominators via SNF, what is the maximum possible W_5 rank drop?
    # At p = 37 (a REAL W_5 prime!!), pos_37 = sum_{alpha > 0} alpha IS the exact local SNF positive valuation!!
    a37 = padic_snf_fast(K_frac, 37)
    pos37 = sum(x for x in a37 if x is not None and x > 0)
    neg37 = sum(-x for x in a37 if x is not None and x < 0)

    # Also compute upper-bound A_ideal_shifted = sum_{p > M} (n - |S_p(w)|)_+ log p / n^2 (zero-collision upper bound starting from M!)
    # AND conservative A_clean = sum_{p > 6*M} (n - |S_p(w)|)_+ log p / n^2!
    a_no_coll_bound = 0.0
    a_strict_gt6M = 0.0
    for p in sp.primerange(max_pole_used + 1, int(n / 0.15) + 15):
        sp_cnt = sum(1 for a_iv, b_iv, w_iv in W_3456_IVALS for t in range(1, (p + 1) // 2) if a_iv * p < t < b_iv * p)
        gain = max(0, n - sp_cnt) * math.log(p)
        a_no_coll_bound += gain
        if p > 6 * max_pole_used:
            a_strict_gt6M += gain
    a_ub = a_no_coll_bound / (n * n)
    a_gt6 = a_strict_gt6M / (n * n)

    print(f"  {name:44s} | n={n:2d}, M={max_pole_used:2d} | E_SNF={e_snf:.4f} (E_den={e_den:.4f}) | C_inf={c_inf:+.4f} | E+C={e_snf+c_inf:+.4f} | A_ub(>M)={a_ub:.4f} | p37(+{pos37},-{neg37})")
    return {'n': n, 'M': max_pole_used, 'e_snf': e_snf, 'e_den': e_den, 'c_inf': c_inf, 'a_ub': a_ub, 'a_gt6': a_gt6, 'pos37': pos37, 'neg37': neg37}

def run_path_Aii_experiments():
    print("======================================================================================================")
    print(" [EXP A-2] Path A(ii): Binomial Difference, Padé Moment-Vanishing & Legendre Subspaces on {3,4,5,6}")
    print("======================================================================================================")
    # Test across m = 4, 6, 8, 10, 12!
    # Fix clean mixed-order family parameterized by m (even: m = 4, 6, 8, 10, 12):
    # Let n = 2 * m (so m=4->n=8, m=6->n=12, m=8->n=16, m=10->n=20, m=12->n=24!):
    # Core (3,3): k_core = max(1, m // 4) poles -> 3 * k_core dims
    # Mid alt(2,1)/(1,2): k_mid = 2 * (m // 4) poles -> 3 * (m // 4) dims
    # Outer (1,1): remaining n_out = n - 6*(m//4) dims!
    # Wait: let's match optimal proportions (Z ~ 0.145, W ~ 0.30, X ~ 0.56):
    # For m in [4, 6, 8, 10, 12], set total poles M_base = m, or set n ~ 1.8 * m!
    # Even cleaner: let m in [4, 6, 8, 10, 12] be the POLE PARAMETER:
    #   a = 1 .. m//4 (at least 1): (3,3)
    #   a = m//4 + 1 .. 3*(m//4): alt (2,1)/(1,2)
    #   a = 3*(m//4) + 1 .. m: (1,1)
    # Let's check for m = 4, 6, 8, 10, 12:
    for m in [4, 6, 8, 10, 12]:
        z_end = max(1, round(0.25 * m))
        w_end = z_end + 2 * max(1, round(0.25 * m))
        if w_end >= m:
            w_end = m - 1
        # Pool up to M_max = m + 4 so we can take L = 1, 2, 3, 4 binomial differences / Padé combinations on the outer & mid blocks!
        M_pool = m + 4
        lam_uk = precompute_Fuk_clean(M_pool, 6, JUMPS_3456)

        def build_pool_entry(a, r, b, s):
            pf = pf_fast_clean(a, r, b, s)
            return sum((val * lam_uk[uk] for uk, val in pf.items()), Fraction(0))

        # 0. Baseline standard basis on 1..m:
        rows_0, cols_0 = [], []
        for a in range(1, z_end + 1):
            rows_0.extend([(a, 1), (a, 2), (a, 3)])
            cols_0.extend([(a, 1), (a, 2), (a, 3)])
        for a in range(z_end + 1, w_end + 1):
            if (a - z_end) % 2 == 1:
                rows_0.extend([(a, 1), (a, 2)]); cols_0.extend([(a, 1)])
            else:
                rows_0.extend([(a, 1)]); cols_0.extend([(a, 1), (a, 2)])
        for a in range(w_end + 1, m + 1):
            rows_0.append((a, 1)); cols_0.append((a, 1))
        n = min(len(rows_0), len(cols_0))
        rows_0 = rows_0[:n]
        cols_0 = cols_0[:n]
        print(f"\n--- Pole Scale m = {m} (Matrix Dimension n = {n}, z_end={z_end}, w_end={w_end}) ---")
        K0 = [[build_pool_entry(a, r, b, s) for (b, s) in cols_0] for (a, r) in rows_0]
        audit_subspace_matrix(f"m={m:2d} [0] Baseline Mixed-Order (L=0)", K0, m)

        # 1. Binomial Difference Subspaces L = 1, 2, 3 on ALL r=1 (or outer (1,1)) poles using extra L poles (M = m + L)!
        # Specifically, replace each outer row E_{a,1} (w_end < a <= m) by sum_{l=0}^L (-1)^l binom(L, l) E_{a+l, 1},
        # and each outer col O_{b,1} by sum_{l=0}^L (-1)^l binom(L, l) O_{b+l, 1}!
        # ALSO test applying Delta^L across ALL r=1,2,3 blocks (shifting pole a -> sum (-1)^l binom(L,l) (a+l))!
        for L_diff in [1, 2, 3]:
            M_used = m + L_diff
            # Build P_rows: list of dicts {(a, r): int_coeff}
            u_vecs = []
            for (a, r) in rows_0:
                if a > w_end:
                    u_vecs.append({(a + l, r): ((-1) ** l) * math.comb(L_diff, l) for l in range(L_diff + 1)})
                else:
                    u_vecs.append({(a, r): 1})
            v_vecs = []
            for (b, s) in cols_0:
                if b > w_end:
                    v_vecs.append({(b + l, s): ((-1) ** l) * math.comb(L_diff, l) for l in range(L_diff + 1)})
                else:
                    v_vecs.append({(b, s): 1})
            # Assemble K_sub
            # Precompute needed pool entries
            r_keys = sorted(list(set(k for d in u_vecs for k in d)))
            c_keys = sorted(list(set(k for d in v_vecs for k in d)))
            pool_map = {(ar, bs): build_pool_entry(ar[0], ar[1], bs[0], bs[1]) for ar in r_keys for bs in c_keys}
            K_sub = [[Fraction(0)] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    acc = Fraction(0)
                    for ar, ca in u_vecs[i].items():
                        for bs, cb in v_vecs[j].items():
                            acc += ca * cb * pool_map[(ar, bs)]
                    K_sub[i][j] = acc
            audit_subspace_matrix(f"m={m:2d} [A-ii-1] Outer Binomial Diff L={L_diff}", K_sub, M_used)

        # 2. Full-Matrix Binomial Difference L = 2 (apply Delta^2 to EVERY pole index a in 1..m, using pool 1..m+2):
        L_full = 2
        u_full = [{(a + l, r): ((-1) ** l) * math.comb(L_full, l) for l in range(L_full + 1)} for (a, r) in rows_0]
        v_full = [{(b + l, s): ((-1) ** l) * math.comb(L_full, l) for l in range(L_full + 1)} for (b, s) in cols_0]
        r_keys = sorted(list(set(k for d in u_full for k in d)))
        c_keys = sorted(list(set(k for d in v_full for k in d)))
        pool_map = {(ar, bs): build_pool_entry(ar[0], ar[1], bs[0], bs[1]) for ar in r_keys for bs in c_keys}
        K_full_diff = [[sum(ca * cb * pool_map[(ar, bs)] for ar, ca in u_full[i].items() for bs, cb in v_full[j].items()) for j in range(n)] for i in range(n)]
        audit_subspace_matrix(f"m={m:2d} [A-ii-1b] Full-Pole Binomial Diff L=2", K_full_diff, m + L_full)

        # 3. Padé Exact Low-Frequency Moment Vanishing Subspace (L_pade = 2 moments at t -> 0 on outer+mid pool):
        # Recall E_{a,1}(it) = 2a/(a^2 + t^2) = (2/a) - (2/a^3) t^2 + (2/a^5) t^4 - ...
        # O_{b,1}(it) = 2it/(b^2 + t^2) = i * [ (2/b^2) t - (2/b^4) t^3 + ... ]
        # Take outer pool of size n_out + 2 (using poles w_end+1 .. m+2), and find primitive integer nullspace killing
        # the leading 2 Taylor moments at t = 0: sum c_a * (1/a) = 0 and sum c_a * (1/a^3) = 0 (for rows),
        # and sum d_b * (1/b^2) = 0 and sum d_b * (1/b^4) = 0 (for cols)!
        # Note: killing 1/a and 1/a^3 locally on 3 consecutive poles (a, a+1, a+2) has exact SMALL polynomial solution:
        #   For rows (kill 1/u and 1/u^3 on u in {a, a+1, a+2}):
        #     c_0 / a + c_1 / (a+1) + c_2 / (a+2) = 0
        #     c_0 / a^3 + c_1 / (a+1)^3 + c_2 / (a+2)^3 = 0
        #     Let x_k = c_k / u_k => x_0 + x_1 + x_2 = 0 AND x_0 / a^2 + x_1 / (a+1)^2 + x_2 / (a+2)^2 = 0!
        #     Exact integer solution:
        #       c_0 = a^3 * ((a+2)^2 - (a+1)^2) = a^3 (2a + 3)
        #       c_1 = -(a+1)^3 * ((a+2)^2 - a^2) = -4 (a+1)^4
        #       c_2 = (a+2)^3 * ((a+1)^2 - a^2) = (a+2)^3 (2a + 1) !!
        #   CHECK THIS! E_{a,1}(it) * c_0 + E_{a+1,1}(it) * c_1 + E_{a+2,1}(it) * c_2 = O(t^4) as t -> 0!! (Kills TWO even moments 1 and t^2 with just 3 consecutive poles!)
        #   And for cols O_{b,1}(it) (kill 1/b^2 and 1/b^4 on {b, b+1, b+2}):
        #     Let y_k = d_k / u_k^2 => y_0 + y_1 + y_2 = 0 AND y_0/b^2 + y_1/(b+1)^2 + y_2/(b+2)^2 = 0!
        #     Exact integer solution:
        #       d_0 = b^4 (2b + 3), d_1 = -4 (b+1)^5, d_2 = (b+2)^4 (2b + 1) !!
        u_pade, v_pade = [], []
        for (a, r) in rows_0:
            if a > w_end:
                c0 = (a ** 3) * (2 * a + 3)
                c1 = -4 * ((a + 1) ** 4)
                c2 = ((a + 2) ** 3) * (2 * a + 1)
                g = math.gcd(abs(c0), math.gcd(abs(c1), abs(c2)))
                u_pade.append({(a, 1): c0 // g, (a + 1, 1): c1 // g, (a + 2, 1): c2 // g})
            else:
                u_pade.append({(a, r): 1})
        for (b, s) in cols_0:
            if b > w_end:
                d0 = (b ** 4) * (2 * b + 3)
                d1 = -4 * ((b + 1) ** 5)
                d2 = ((b + 2) ** 4) * (2 * b + 1)
                g = math.gcd(abs(d0), math.gcd(abs(d1), abs(d2)))
                v_pade.append({(b, 1): d0 // g, (b + 1, 1): d1 // g, (b + 2, 1): d2 // g})
            else:
                v_pade.append({(b, s): 1})
        r_keys = sorted(list(set(k for d in u_pade for k in d)))
        c_keys = sorted(list(set(k for d in v_pade for k in d)))
        pool_map = {(ar, bs): build_pool_entry(ar[0], ar[1], bs[0], bs[1]) for ar in r_keys for bs in c_keys}
        K_pade = [[sum(ca * cb * pool_map[(ar, bs)] for ar, ca in u_pade[i].items() for bs, cb in v_pade[j].items()) for j in range(n)] for i in range(n)]
        audit_subspace_matrix(f"m={m:2d} [A-ii-2] Padé O(t^4) Moment-Kill (M=m+2)", K_pade, m + 2)

if __name__ == "__main__":
    run_path_Aii_experiments()
