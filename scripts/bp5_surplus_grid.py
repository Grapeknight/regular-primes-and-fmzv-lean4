import sys, math
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

def pf_fast(a: int, r: int, b: int, s: int):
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

def precompute_Fuk(max_u: int, max_k: int, jumps):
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

def intervals_to_jumps(intervals):
    jmap = {}
    for alpha, beta, w in intervals:
        jmap[beta] = jmap.get(beta, 0) + w
        jmap[alpha] = jmap.get(alpha, 0) - w
    return [(y, c) for y, c in sorted(jmap.items()) if c != 0]

def padic_det_valuation(mat_frac, p: int, prec: int = 100) -> int:
    n = len(mat_frac)
    min_v = 0
    parsed = [[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            f = mat_frac[i][j]
            if f == 0:
                parsed[i][j] = (0, 1, 999999)
                continue
            num, den = f.numerator, f.denominator
            v = 0
            while num % p == 0:
                v += 1; num //= p
            while den % p == 0:
                v -= 1; den //= p
            if v < min_v:
                min_v = v
            parsed[i][j] = (num, den, v)

    mod = p ** prec
    A = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            num, den, v = parsed[i][j]
            if v < 999999 and (v - min_v) < prec:
                A[i][j] = (num * pow(den % mod, -1, mod) * (p ** (v - min_v))) % mod

    total_v = n * min_v
    for col in range(n):
        best_r, best_v = -1, prec + 1
        for r in range(col, n):
            val = A[r][col] % mod
            if val == 0:
                continue
            v, tmp = 0, val
            while tmp % p == 0:
                v += 1; tmp //= p
            if v < best_v:
                best_v, best_r = v, r
                if v == 0:
                    break
        if best_r == -1 or best_v >= prec - 5:
            raise ValueError(f"Precision {prec} too small at p={p}")
        if best_r != col:
            A[col], A[best_r] = A[best_r], A[col]
        total_v += best_v
        inv_piv = pow((A[col][col] // (p ** best_v)) % mod, -1, mod)
        for r in range(col + 1, n):
            if A[r][col] != 0:
                factor = ((A[r][col] // (p ** best_v)) * inv_piv) % mod
                for c in range(col, n):
                    A[r][c] = (A[r][c] - factor * A[col][c]) % mod
    return total_v

def eval_surplus(title, rows, cols, jumps, kappa5: int, mu_float: float):
    n = len(rows)
    max_u = max(max(a for a, _ in rows), max(b for b, _ in cols))
    max_k = max(r for _, r in rows) + max(s for _, s in cols)
    lam_uk = precompute_Fuk(max_u, max_k, jumps)
    K_mat = [[Fraction(0, 1)]*n for _ in range(n)]
    C5_mat = [[Fraction(0, 1)]*n for _ in range(n)]
    for i, (a, r) in enumerate(rows):
        for j, (b, s) in enumerate(cols):
            pf = pf_fast(a, r, b, s)
            val, c5 = Fraction(0, 1), Fraction(0, 1)
            for (u, k), c in pf.items():
                val += c * lam_uk[(u, k)]
                if k == 5:
                    c5 += c
            K_mat[i][j] = val
            C5_mat[i][j] = c5

    DM = DomainMatrix([[QQ(f.numerator, f.denominator) for f in row] for row in K_mat], (n, n), QQ)
    det_q = DM.det()
    if det_q == 0:
        print(f"{title:48s} | n={n:2d} | DET = 0!")
        return
    log_det_inf = math.log(abs(int(det_q.numerator))) - math.log(abs(int(det_q.denominator)))
    log_den = math.log(abs(int(det_q.denominator)))

    p_limit = int(math.ceil(n / mu_float)) + 10
    sum_vp_w5 = 0.0
    sum_vp_real = 0.0
    bad_primes = set()
    for y, _ in jumps:
        for qf in sp.primefactors(y.denominator):
            bad_primes.add(qf)
    bad_primes.add(5)  # since B_{p-5} needs p > 5

    for p in sp.primerange(2, p_limit + 1):
        vp_r = padic_det_valuation(K_mat, p, prec=110)
        sum_vp_real += vp_r * math.log(p)
        if p in bad_primes or p <= 5:
            vp_w = vp_r
        else:
            Bp5 = sp.bernoulli(p - 5)
            bp5_mod = (int(Bp5.p) * pow(int(Bp5.q), -1, p)) % p
            shift_c = Fraction(kappa5 * bp5_mod, 1)
            Kp = [[K_mat[i][j] + shift_c * C5_mat[i][j] for j in range(n)] for i in range(n)]
            vp_w = padic_det_valuation(Kp, p, prec=110)
        sum_vp_w5 += vp_w * math.log(p)

    surplus = (sum_vp_w5 - log_det_inf) / (n * n)
    print(f"{title:48s} | n={n:2d} | arch={log_det_inf/(n*n):+8.4f} | den={log_den/(n*n):7.4f} | ifW5={sum_vp_w5/(n*n):+8.4f} | SURPLUS={surplus:+8.4f}")

W_3456 = [(Fraction(1, 6), Fraction(1, 5), 1), (Fraction(1, 5), Fraction(1, 4), -2), (Fraction(1, 3), Fraction(2, 5), 3)]
W_346 = [(Fraction(1, 6), Fraction(1, 4), 5), (Fraction(1, 4), Fraction(1, 3), -21)]
W_234 = [(Fraction(1, 4), Fraction(1, 3), 2), (Fraction(1, 3), Fraction(1, 2), -5)]

j3456 = intervals_to_jumps(W_3456)
j346 = intervals_to_jumps(W_346)
j234 = intervals_to_jumps(W_234)

for m in [4, 8, 12]:
    b = [(a, r) for a in range(1, m + 1) for r in (1, 2, 3)]
    eval_surplus(f"W_3456 + Sym(1,2,3) m={m}", b, b, j3456, 168, 3/20)

for m in [6, 10, 14]:
    rows, cols = [], []
    for a in range(1, m + 1):
        if a % 2 == 1:
            rows.extend([(a, 1), (a, 2), (a, 3)]); cols.extend([(a, 1), (a, 2)])
        else:
            rows.extend([(a, 1), (a, 2)]); cols.extend([(a, 1), (a, 2), (a, 3)])
    eval_surplus(f"W_3456 + Alt(3,2)/(2,3) m={m}", rows, cols, j3456, 168, 3/20)

for k in [3, 5]:
    rows = [(a, r) for a in range(1, 2*k+1) for r in (1, 2, 3)]
    cols = [(b, s) for b in range(1, 3*k+1) for s in (1, 2)]
    eval_surplus(f"W_3456 + Asym(2k x 3 vs 3k x 2) k={k}", rows, cols, j3456, 168, 3/20)

for m in [6, 10]:
    b23 = [(a, r) for a in range(1, m + 1) for r in (2, 3)]
    eval_surplus(f"W_3456 + Orders(2,3) ONLY m={m}", b23, b23, j3456, 168, 3/20)

for m in [4, 8]:
    b = [(a, r) for a in range(1, m + 1) for r in (1, 2, 3)]
    eval_surplus(f"W_346 + Sym(1,2,3) m={m}", b, b, j346, 3360, 1/6)
    eval_surplus(f"W_234 + Sym(1,2,3) m={m}", b, b, j234, 120, 1/4)
