"""
exp20_part1_2d_and_simplex.py
第一性原理算术实验脚本 (第一部分 & 第二部分基础探测):
1. [Test 1A/1B] 单区间 S_p = (p/4, p/3) ∩ Z 上的二维差核 20-A:
   Sigma(p) = sum_{t1, t2 in S_p, |t1-t2|!=delta} E_{a,r}(t1) O_{delta,w}(t1 - t2) O_{b,s}(t2) mod p
   验证二次部分分式分解的精确各项，并用多素数 CRT + LLL 检验是否存在特征 0 有理常数 + 普通/广义伯努利线性表示。
2. [Test 2] Matsusaka 二维(及三维)有序单纯形 FMZV 嫁接到子区间 S_p = (p/4, p/3):
   在 p = 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 67 及扩展素数集 p <= 199 上，
   精确测定 Z_{3,4}(a, b; p) = sum_{p/4 < t1 < t2 < p/3} t1^{-a} t2^{-b} mod p (权 7 全体指标及低权指标)，
   检验对称部/反对称部结构，以及权 7 全部深度 <= 3 子区间单纯形和是否存在任何非平凡特征 0 纯伯努利线性组合。
3. [Test 1C] 有理分点极点池 u in (1/12)Z (D = 1, 2, 3, 4, 5, 6, 12) 的模 p 极点安全性、裂项性与半整数 (D=2) 精确恒等式验证。
"""
import json
import math
from fractions import Fraction
import sympy as sp

def mod_inv(a, p):
    return pow(int(a) % p, -1, p)

def frac_mod_p(f: Fraction, p: int) -> int:
    return (f.numerator % p) * mod_inv(f.denominator, p) % p

def get_Sp(p: int):
    return list(range(p // 4 + 1, p // 3 + 1))

def bernoulli_mod_p(k_even: int, p: int) -> int:
    b = sp.bernoulli(k_even)
    f = Fraction(int(b.p), int(b.q))
    return frac_mod_p(f, p)

def E_rat_mod(u: Fraction, r: int, t: int, p: int):
    # Returns None if t + u == 0 or t - u == 0 mod p
    u_mod = frac_mod_p(u, p)
    tp = (t + u_mod) % p
    tm = (t - u_mod) % p
    if tp == 0 or tm == 0:
        return None
    val = (pow(tp, -r, p) + ((-1) ** r) * pow(tm, -r, p)) % p
    return val

def O_rat_mod(u: Fraction, s: int, t: int, p: int):
    u_mod = frac_mod_p(u, p)
    tp = (t + u_mod) % p
    tm = (t - u_mod) % p
    if tp == 0 or tm == 0:
        return None
    val = (pow(tp, -s, p) + ((-1) ** (s + 1)) * pow(tm, -s, p)) % p
    return val

def lll_search_mod_primes(vec_by_p, primes_used, basis_names):
    """
    Given a list of primes and for each prime p a vector v(p) in (Z/pZ)^d,
    test whether there exists a rational relation c_0 * v_0(p) + ... + c_{d-1} * v_{d-1}(p) == 0 (mod p)
    for all p in primes_used with small/moderate integer coefficients c_i (via CRT + SymPy LLL).
    Also checks rank over Q / over large prime if we lift or test linear independence!
    Wait: in mod p, a genuine Q-linear relation sum c_i X_i(p) == 0 (mod p) for ALL primes p
    has FIXED integer coefficients (c_0, ..., c_{d-1}) independent of p!
    Wait: wait! Even simpler! Because each relation c_0 X_0(p) + ... + c_{d-1} X_{d-1}(p) == 0 (mod p)
    holds modulo EVERY prime p separately, it is NOT one congruence mod prod(p), it is a SYSTEM of
    congruences:
      sum_j X_j(p_1) c_j = k_1 * p_1
      sum_j X_j(p_2) c_j = k_2 * p_2
      ...
    By CRT, we combine them into ONE congruence modulo M = prod_{i} p_i:
      sum_j Y_j * c_j == 0 (mod M), where Y_j == X_j(p_i) (mod p_i)!
    Then the lattice L = { (c_0, ..., c_{d-1}) in Z^d : sum_j Y_j c_j == 0 (mod M) }
    has covolume M, so random vectors have length ~ M^{1/d}. If a true integer relation exists with ||c|| << M^{1/d},
    LLL immediately finds it and we verify it on HELD-OUT primes!
    """
def exact_lll(basis_rows, delta=Fraction(3, 4)):
    """100% exact rational Gram-Schmidt LLL for small dimension d <= 15 (zero float/SymPy bug)."""
    B = [list(map(int, r)) for r in basis_rows]
    m = len(B)
    n = len(B[0])
    def dot_q(u, v):
        return sum(u[k] * v[k] for k in range(n))

    B_star = [[Fraction(x) for x in r] for r in B]
    mu = [[Fraction(0)] * m for _ in range(m)]
    B_norm = [Fraction(0)] * m

    def update_gs(start_idx=0):
        for i in range(start_idx, m):
            vi = [Fraction(x) for x in B[i]]
            for j in range(i):
                if B_norm[j] == 0:
                    mu[i][j] = Fraction(0)
                else:
                    mu[i][j] = dot_q(B[i], B_star[j]) / B_norm[j]
                    c = mu[i][j]
                    for k_i in range(n):
                        vi[k_i] -= c * B_star[j][k_i]
            B_star[i] = vi
            B_norm[i] = dot_q(vi, vi)

    update_gs(0)
    k = 1
    while k < m:
        for j in range(k - 1, -1, -1):
            # Nearest integer to mu[k][j]
            q = (2 * mu[k][j].numerator + mu[k][j].denominator) // (2 * mu[k][j].denominator)
            if q != 0:
                for idx in range(n):
                    B[k][idx] -= q * B[j][idx]
                mu[k][j] -= q
                for l in range(j):
                    mu[k][l] -= q * mu[j][l]
        if B_norm[k] >= (delta - mu[k][k - 1] ** 2) * B_norm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            update_gs(k - 1)
            k = max(k - 1, 1)
    return B

def lll_search_mod_primes(vec_by_p, primes_used, basis_names):
    """
    Construct the exact d-dimensional sublattice L = { c in Z^d : sum_j Y_j c_j == 0 (mod M) }
    and run 100% exact rational LLL on it.
    """
    d = len(basis_names)
    M = 1
    for p in primes_used:
        M *= p
    Y = [0] * d
    for p in primes_used:
        Mp = M // p
        inv_Mp = pow(Mp, -1, p)
        idem = Mp * inv_Mp
        vp = vec_by_p[p]
        for j in range(d):
            Y[j] = (Y[j] + vp[j] * idem) % M

    # Find an index pivot_j where gcd(Y[pivot_j], M) == 1 (for instance "1" always has Y = 1 mod M!)
    piv = -1
    for j in range(d - 1, -1, -1):
        if math.gcd(Y[j], M) == 1:
            piv = j
            break
    if piv != -1:
        inv_yp = pow(Y[piv], -1, M)
        rows = []
        for j in range(d):
            if j == piv:
                r = [0] * d
                r[piv] = M
                rows.append(r)
            else:
                r = [0] * d
                r[j] = 1
                r[piv] = (-Y[j] * inv_yp) % M
                rows.append(r)
        red = exact_lll(rows)
        short_rels = [(max(abs(x) for x in r), r) for r in red]
        short_rels.sort(key=lambda x: x[0])
        return M, short_rels
    else:
        W = M * 1000
        rows = []
        for j in range(d):
            r = [0] * (d + 1); r[j] = 1; r[d] = W * Y[j]; rows.append(r)
        r_last = [0] * (d + 1); r_last[d] = W * M; rows.append(r_last)
        red = exact_lll(rows)
        short_rels = [(max(abs(x) for x in r[:d]), r[:d]) for r in red if r[d] == 0]
        short_rels.sort(key=lambda x: x[0])
        return M, short_rels

results = {}

# ==============================================================================
# PART 2 FIRST: Matsusaka 2D Simplex FMZV on Sub-interval (p/4, p/3)
# ==============================================================================
print("=" * 80)
print("=== [TEST 2] Sub-interval 2D Ordered Simplex Sum_{p/4 < t1 < t2 < p/3} t1^{-a} t2^{-b} mod p ===")
print("=" * 80, flush=True)

target_primes_p2 = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 67]
extra_primes = [p for p in sp.primerange(71, 200)]
all_primes = target_primes_p2 + extra_primes

# Precompute Bernoulli numbers and H_k(p) for all p in all_primes
B_cache = {}
H_cache = {}
Z2_sub = {}
Z2_full = {}

pairs_to_test = [(1, 1), (1, 2), (2, 1), (2, 3), (3, 2), (1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1)]

for p in all_primes:
    Sp = get_Sp(p)
    B_cache[p] = {
        3: bernoulli_mod_p(p - 3, p) if p >= 5 else 0,
        5: bernoulli_mod_p(p - 5, p) if p >= 7 else 0,
        7: bernoulli_mod_p(p - 7, p) if p >= 11 else 0,
        9: bernoulli_mod_p(p - 9, p) if p >= 11 else 0,
    }
    H_cache[p] = {}
    for k in range(1, 10):
        H_cache[p][k] = sum(pow(t, -k, p) for t in Sp) % p

    # Sub-interval ordered 2D simplex sum
    Z2_sub[p] = {}
    inv_Sp = [mod_inv(t, p) for t in Sp]
    m_sp = len(Sp)
    for (a, b) in pairs_to_test:
        # O(|Sp|) prefix sum!
        pref_a = 0
        tot = 0
        for idx in range(m_sp):
            t_inv = inv_Sp[idx]
            if idx > 0:
                tot = (tot + pref_a * pow(t_inv, b, p)) % p
            pref_a = (pref_a + pow(t_inv, a, p)) % p
        Z2_sub[p][(a, b)] = tot

    # Full-interval ordered 2D simplex sum (for p <= 67 to verify Seki/Matsusaka baseline)
    if p <= 67:
        Z2_full[p] = {}
        inv_full = [0] + [mod_inv(t, p) for t in range(1, p)]
        for (a, b) in [(3, 4), (2, 5), (1, 6)]:
            pref_a = 0
            tot = 0
            for t in range(1, p):
                ti = inv_full[t]
                if t > 1:
                    tot = (tot + pref_a * pow(ti, b, p)) % p
                pref_a = (pref_a + pow(ti, a, p)) % p
            Z2_full[p][(a, b)] = tot

print("\n[2.1] Exact values on p = 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 67:")
print(f"{'p':>3s} | {'|Sp|':>4s} | {'Z_full(3,4)':>11s} {'(-7/2 Bp-7)':>11s} | {'Z_sub(3,4)':>10s} | {'Z_sub(4,3)':>10s} | {'Z_sub(2,5)':>10s} | {'Z_sub(5,2)':>10s} | {'H3*H4-H7 /2':>11s}")
table_p2 = []
for p in target_primes_p2:
    Sp = get_Sp(p)
    # Full interval theoretical: sum_{0<t1<t2<p} t1^{-3} t2^{-4} mod p:
    # By Seki/Hoffman: zeta_p(3, 4) = (-1)^3 binom(7, 3)/2 * B_{p-7}? Let's check ratio with B_{p-7}!
    bp7 = B_cache[p][7]
    zf34 = Z2_full[p][(3, 4)]
    # Check (-35/2? Wait: let's compute exact ratio zf34 * bp7^{-1} mod p)
    # Actually (-1)^4 * binom(7,4)/... wait let's print ratio!
    rat34 = (zf34 * mod_inv(bp7, p)) % p if bp7 != 0 else -1
    if rat34 > p // 2:
        rat34 -= p
    sym34 = ((H_cache[p][3] * H_cache[p][4] - H_cache[p][7]) * mod_inv(2, p)) % p
    zs34 = Z2_sub[p][(3, 4)]
    zs43 = Z2_sub[p][(4, 3)]
    zs25 = Z2_sub[p][(2, 5)]
    zs52 = Z2_sub[p][(5, 2)]
    assert (zs34 + zs43) % p == (H_cache[p][3] * H_cache[p][4] - H_cache[p][7]) % p
    print(f"{p:3d} | {len(Sp):4d} | {zf34:11d} (rat={rat34:4d}) | {zs34:10d} | {zs43:10d} | {zs25:10d} | {zs52:10d} | {sym34:11d}")
    table_p2.append({
        "p": p, "len_Sp": len(Sp),
        "Z_full_34": zf34, "Z_full_34_over_Bp7_mod_p": rat34,
        "Z_sub_34": zs34, "Z_sub_43": zs43, "Z_sub_25": zs25, "Z_sub_52": zs52,
        "Bp3": B_cache[p][3], "Bp5": B_cache[p][5], "Bp7": bp7,
        "H1": H_cache[p][1], "H2": H_cache[p][2], "H3": H_cache[p][3], "H4": H_cache[p][4], "H7": H_cache[p][7]
    })
results["part2_simplex_table"] = table_p2

# Test 2.2: LLL search for ANY rational relation among:
# [Z_sub(3,4), 1, B_{p-3}, B_{p-5}, B_{p-7}, B_{p-9}, B_{p-3}^2]
# AND also among ALL 6 weight-7 depth-2 sub-interval sums + [1, B_{p-3}, B_{p-5}, B_{p-7}]!
train_primes = [p for p in all_primes if 17 <= p <= 113] # 22 primes, M ~ 10^{38}!
holdout_primes = [p for p in all_primes if p > 113]

print("\n[2.2] LLL Exact Relation Audit for Z_sub(3,4) and ALL Weight-7 Depth-2 Sub-interval Simplex Sums:")
for name_test, get_vec, bnames in [
    (
        "Full-interval Sanity Check: Z_full(3,4) vs [1, Bp-3, Bp-5, Bp-7]",
        lambda p: [Z2_full[p][(3, 4)], 1, B_cache[p][3], B_cache[p][5], B_cache[p][7]],
        ["Z_full(3,4)", "1", "B_{p-3}", "B_{p-5}", "B_{p-7}"],
    ),
    (
        "Sub-interval Z_sub(3,4) vs [1, Bp-3, Bp-5, Bp-7, Bp-9, Bp-3^2]",
        lambda p: [Z2_sub[p][(3, 4)], 1, B_cache[p][3], B_cache[p][5], B_cache[p][7], B_cache[p][9], (B_cache[p][3]**2)%p],
        ["Z_sub(3,4)", "1", "B_{p-3}", "B_{p-5}", "B_{p-7}", "B_{p-9}", "B_{p-3}^2"],
    ),
    (
        "Sub-interval Z_sub(2,5) vs [1, Bp-3, Bp-5, Bp-7, Bp-9, Bp-3^2]",
        lambda p: [Z2_sub[p][(2, 5)], 1, B_cache[p][3], B_cache[p][5], B_cache[p][7], B_cache[p][9], (B_cache[p][3]**2)%p],
        ["Z_sub(2,5)", "1", "B_{p-3}", "B_{p-5}", "B_{p-7}", "B_{p-9}", "B_{p-3}^2"],
    ),
    (
        "Sub-interval Z_sub(3,4) vs Extended [1, Bp-3, Bp-5, Bp-7, H1, H2, H4, H6, H3*H4, H1*H6, H2*H5]",
        lambda p: [
            Z2_sub[p][(3, 4)], 1, B_cache[p][3], B_cache[p][5], B_cache[p][7],
            H_cache[p][1], H_cache[p][2], H_cache[p][4], H_cache[p][6],
            (H_cache[p][3]*H_cache[p][4])%p, (H_cache[p][1]*H_cache[p][6])%p, (H_cache[p][2]*H_cache[p][5])%p
        ],
        ["Z_sub(3,4)", "1", "Bp-3", "Bp-5", "Bp-7", "H1", "H2", "H4", "H6", "H3*H4", "H1*H6", "H2*H5"],
    ),
    (
        "ALL 6 Weight-7 Depth-2 Sub-interval Sums [(1,6),(2,5),(3,4),(4,3),(5,2),(6,1)] vs [1, Bp-3, Bp-5, Bp-7]",
        lambda p: [
            Z2_sub[p][(1, 6)], Z2_sub[p][(2, 5)], Z2_sub[p][(3, 4)],
            Z2_sub[p][(4, 3)], Z2_sub[p][(5, 2)], Z2_sub[p][(6, 1)],
            1, B_cache[p][3], B_cache[p][5], B_cache[p][7]
        ],
        ["Z(1,6)", "Z(2,5)", "Z(3,4)", "Z(4,3)", "Z(5,2)", "Z(6,1)", "1", "Bp-3", "Bp-5", "Bp-7"],
    ),
    (
        "ALL 6 Weight-7 Depth-2 Sums vs [1, Bp-3, Bp-5, Bp-7, H1*H6, H2*H5, H3*H4]",
        lambda p: [
            Z2_sub[p][(1, 6)], Z2_sub[p][(2, 5)], Z2_sub[p][(3, 4)],
            Z2_sub[p][(4, 3)], Z2_sub[p][(5, 2)], Z2_sub[p][(6, 1)],
            1, B_cache[p][3], B_cache[p][5], B_cache[p][7],
            (H_cache[p][1]*H_cache[p][6])%p, (H_cache[p][2]*H_cache[p][5])%p, (H_cache[p][3]*H_cache[p][4])%p
        ],
        ["Z(1,6)", "Z(2,5)", "Z(3,4)", "Z(4,3)", "Z(5,2)", "Z(6,1)", "1", "Bp-3", "Bp-5", "Bp-7", "H1*H6", "H2*H5", "H3*H4"],
    ),
]:
    p_list = [p for p in target_primes_p2 if p >= 17] if "Full-interval" in name_test else train_primes
    v_map = {p: get_vec(p) for p in p_list}
    M_mod, rels = lll_search_mod_primes(v_map, p_list, bnames)
    expected_noise = float(M_mod) ** (1.0 / len(bnames))
    best_norm, best_c = rels[0]
    # Check on holdout primes if not full-interval
    hold_ok = True
    if "Full-interval" not in name_test:
        for hp in holdout_primes[:8]:
            vh = get_vec(hp)
            if sum(best_c[j] * vh[j] for j in range(len(bnames))) % hp != 0:
                hold_ok = False
                break
    print(f"  * {name_test}")
    print(f"    M ~ 10^{math.log10(M_mod):.1f}, random lattice norm ~ {expected_noise:.2e}; shortest LLL norm = {best_norm} (holdout_valid={hold_ok})")
    for nrm, cf in rels[:3]:
        # verify on holdout
        ok_i = True
        if "Full-interval" not in name_test:
            for hp in holdout_primes[:8]:
                vh = get_vec(hp)
                if sum(cf[j] * vh[j] for j in range(len(bnames))) % hp != 0:
                    ok_i = False; break
        if ok_i or nrm < 1000:
            terms_str = " + ".join(f"({cf[j]})*{bnames[j]}" for j in range(len(bnames)) if cf[j] != 0)
            print(f"      [VALID={ok_i}, norm={nrm}] {terms_str} == 0")

# ==============================================================================
# PART 1A: Candidate 20-A (2D Difference Kernel on S_p x S_p)
# ==============================================================================
print("\n" + "=" * 80)
print("=== [TEST 1A] Candidate 20-A: 2D Difference Kernel E_{a,r}(t1) O_{delta,w}(t1-t2) O_{b,s}(t2) ===")
print("=" * 80, flush=True)

configs_20A = [
    (1, 2, 1, 3, 1, 2),  # r=2, delta=1, w=3, s=2 -> total weight 7!
    (1, 1, 1, 5, 1, 1),  # r=1, delta=1, w=5, s=1 -> total weight 7!
    (1, 2, 1, 4, 1, 1),  # r=2, delta=1, w=4 (EVEN w!), s=1 -> total weight 7!
    (1, 1, 1, 2, 1, 2),  # r=1, delta=1, w=2 (EVEN w!), s=2 -> total weight 5!
]

res_20A = {}
for (a, r, delta, w, b, s) in configs_20A:
    tag = f"E_({a},{r}) * O_({delta},{w})(t1-t2) * O_({b},{s})"
    vals_p = {}
    for p in all_primes:
        if p <= 4 * (max(a, b) + delta) + 2:
            continue
        Sp = get_Sp(p)
        E_arr = [E_rat_mod(Fraction(a), r, t, p) for t in Sp]
        O_arr = [O_rat_mod(Fraction(b), s, t, p) for t in Sp]
        tot = 0
        for i1, t1 in enumerate(Sp):
            e1 = E_arr[i1]
            acc2 = 0
            for i2, t2 in enumerate(Sp):
                diff = t1 - t2
                if abs(diff) == delta:
                    continue
                c12 = (pow((diff + delta) % p, -w, p) + ((-1) ** (w + 1)) * pow((diff - delta) % p, -w, p)) % p
                acc2 = (acc2 + c12 * O_arr[i2]) % p
            tot = (tot + e1 * acc2) % p
        vals_p[p] = tot

    p_sub = [p for p in train_primes if p in vals_p]
    bnames_A = ["Sigma_20A", "1", "Bp-3", "Bp-5", "Bp-7", "Bp-9", "Bp-3^2"]
    v_map_A = {
        p: [vals_p[p], 1, B_cache[p][3], B_cache[p][5], B_cache[p][7], B_cache[p][9], (B_cache[p][3]**2)%p]
        for p in p_sub
    }
    M_mod, rels = lll_search_mod_primes(v_map_A, p_sub, bnames_A)
    best_norm, best_c = rels[0]
    hold_ok = all(
        (best_c[0]*vals_p[hp] + best_c[1] + best_c[2]*B_cache[hp][3] + best_c[3]*B_cache[hp][5]
         + best_c[4]*B_cache[hp][7] + best_c[5]*B_cache[hp][9] + best_c[6]*(B_cache[hp][3]**2)) % hp == 0
        for hp in holdout_primes[:8]
    )
    # Also test restricted to primes p == 1 mod 12 ONLY! (To prove it's NOT even rational on a fixed residue class mod 12!)
    p_1mod12 = [p for p in all_primes if p % 12 == 1 and p in vals_p]
    v_map_12 = {
        p: [vals_p[p], 1, B_cache[p][3], B_cache[p][5], B_cache[p][7]]
        for p in p_1mod12[:10]
    }
    M_12, rels_12 = lll_search_mod_primes(v_map_12, p_1mod12[:10], ["Sigma_20A", "1", "Bp-3", "Bp-5", "Bp-7"])
    n12, c12 = rels_12[0]
    hold_12 = all(
        (c12[0]*vals_p[hp] + c12[1] + c12[2]*B_cache[hp][3] + c12[3]*B_cache[hp][5] + c12[4]*B_cache[hp][7]) % hp == 0
        for hp in p_1mod12[10:]
    )
    print(f"  * {tag} (weight={r+w+s}, w parity={'ODD' if w%2==1 else 'EVEN'}):")
    print(f"    Sample mod p: " + ", ".join(f"p={p}:{vals_p[p]}" for p in [17, 19, 23, 29, 31, 37, 41, 43, 67] if p in vals_p))
    print(f"    All primes LLL shortest norm = {best_norm} (valid_on_holdout={hold_ok})")
    print(f"    Even on p == 1 (mod 12) ONLY ({len(p_1mod12)} primes): LLL norm = {n12} (valid_on_holdout={hold_12})")
    res_20A[tag] = {
        "sample_vals": {str(p): vals_p[p] for p in [17, 19, 23, 29, 31, 37, 41, 43, 67] if p in vals_p},
        "all_primes_lll_norm": best_norm,
        "all_primes_valid": hold_ok,
        "p_1mod12_lll_norm": n12,
        "p_1mod12_valid": hold_12,
    }
results["part1_20A"] = res_20A

# ==============================================================================
# PART 1C: Fractional Poles u in (1/12)Z (Denominators D = 1, 2, 3, 4, 5, 6, 12)
# ==============================================================================
print("\n" + "=" * 80)
print("=== [TEST 1C] Rational Fractional Poles u = alpha / D on Single Interval S_p = (p/4, p/3) ===")
print("=" * 80, flush=True)

def lambda_half_int(a: int, k: int) -> Fraction:
    """
    Exact closed-form characteristic-0 rational sampling functional for HALF-INTEGER pole
    u = a - 1/2 = (2a - 1)/2 (a >= 1, L = 2a - 1):
    At N_3 = floor(p/3): 2*N_3 + s (for odd s in {-L+2, -L+4, ..., L}):
      3*(2*N_3 + s) == 3*s - 2 (for p=1 mod 3), and for p=2 mod 3 it gives -(3*s' - 2).
      Wait: let's carefully check the sign for odd k vs even k when a >= 2!
    Let's derive the EXACT boundary set for ALL a >= 1, k >= 1 and verify against mod p!
    """
    L = 2 * a - 1
    # Let's compute directly via p = 1 mod 12 asymptotic rational limit:
    # For p = 12*M + 1 (large M): N_4 = 3*M, N_3 = 4*M, S_p = [3M+1, 4M].
    # 1) Even k: O_{L/2, k}(t) = 2^k [ (2t + L)^{-k} - (2t - L)^{-k} ].
    #    Telescoping over t = 3M+1 .. 4M leaves:
    #      + 2^k sum_{j=0}^{L-1} (8M + L - 2j)^{-k}  -  2^k sum_{j=0}^{L-1} (6M + 2 - L + 2j)^{-k}
    #    Now substitute M = (p - 1)/12 == -1/12 (mod p):
    #      8M + s == -8/12 + s = (3s - 2)/3  --> (2^k) * (3 / (3s - 2))^k = (6 / |3s - 2|)^k (since k even!)
    #      6M + s' == -6/12 + s' = (2s' - 1)/2 --> (2^k) * (2 / (2s' - 1))^k = (4 / |2s' - 1|)^k!
    #    WAIT A SECOND! Check if { |3s - 2| : s odd in [-L+2, L] } is invariant under r_3 = 1 vs r_3 = 2 for a >= 2!
    #    Let's test BOTH r_3 = 1 and r_3 = 2 right now in Python!
    acc = Fraction(0)
    if k % 2 == 0:
        for j in range(L):
            s3 = L - 2 * j          # odd in [-L+2, L]
            acc += Fraction(6, abs(3 * s3 - 2)) ** k
            s4 = 2 - L + 2 * j      # odd in [2-L, L]
            acc -= Fraction(4, abs(2 * s4 - 1)) ** k
    else:
        # For odd k and M == -1/12:
        # Let's check what sum_{t=3M+1}^{4M} 2^k [(2t+L)^{-k} + (2t-L)^{-k}] + 2 * sum_{2M < m < 3M} m^{-k} equals!
        # Interior odd numbers j in (6M+1, 8M+1) are 6M+3, 6M+5, ..., 8M-1.
        # Note p - j = 12M + 1 - j = 2*m where m runs over 2M+1, ..., 3M-1 -- WAIT:
        # For p = 12M + 1: p/6 = 2M + 1/6, p/4 = 3M + 1/4, so m in (p/6, p/4) is m = 2M+1, ..., 3M!
        # Corresponding odd j = p - 2m = 12M + 1 - 2m runs over:
        #   m = 3M   -> j = 6M + 1!
        #   m = 2M+1 -> j = 8M - 1!
        # So 2^{k+1} sum_{j in {6M+1, 6M+3, ..., 8M-1}} j^{-k} == -2 H_k^{(4,6)}(p) (mod p)!
        # Now compare multiplicity of each odd number j in sum_{t=3M+1}^{4M} [(2t+L)^{-k} + (2t-L)^{-k}]
        # vs 2 * 1_{j in [6M+1, 8M-1]}!
        # Let M0 be huge symbolically (say M0 = 10000, L < 100):
        M0 = 10000
        mult = {}
        for t in range(3 * M0 + 1, 4 * M0 + 1):
            mult[2 * t + L] = mult.get(2 * t + L, 0) + 1
            mult[2 * t - L] = mult.get(2 * t - L, 0) + 1
        for j in range(6 * M0 + 1, 8 * M0, 2):
            mult[j] = mult.get(j, 0) - 2
        for j, c_mult in mult.items():
            if c_mult == 0:
                continue
            # j is either near 8*M0 or near 6*M0
            if abs(j - 8 * M0) < 4 * L + 10:
                s3 = j - 8 * M0  # j == (3*s3 - 2)/3
                acc += c_mult * (Fraction(6, 3 * s3 - 2) ** k)
            else:
                s4 = j - 6 * M0  # j == (2*s4 - 1)/2
                acc += c_mult * (Fraction(4, 2 * s4 - 1) ** k)
    return acc

frac_poles_audit = {}
test_poles = [
    ("D=1 (u=1)", Fraction(1, 1)),
    ("D=2 (u=1/2)", Fraction(1, 2)),
    ("D=2 (u=3/2)", Fraction(3, 2)),
    ("D=2 (u=5/2)", Fraction(5, 2)),
    ("D=3 (u=2/3 = 1-1/3)", Fraction(2, 3)),
    ("D=3 (u=5/3 = 2-1/3)", Fraction(5, 3)),
    ("D=4 (u=3/4 = 1-1/4)", Fraction(3, 4)),
    ("D=5 (u=2/5)", Fraction(2, 5)),
    ("D=6 (u=1/6)", Fraction(1, 6)),
    ("D=6 (u=5/6)", Fraction(5, 6)),
    ("D=12 (u=1/12)", Fraction(1, 12)),
    ("D=12 (u=5/12)", Fraction(5, 12)),
]

for label, u_pole in test_poles:
    zero_div_primes = []
    safe_primes_k2 = {}
    safe_primes_k3 = {}
    for p in all_primes:
        if p <= 13:
            continue
        Sp = get_Sp(p)
        ok = True
        s2 = 0
        s3 = 0
        for t in Sp:
            v2 = O_rat_mod(u_pole, 2, t, p)
            v3 = O_rat_mod(u_pole, 3, t, p)
            if v2 is None or v3 is None:
                ok = False
                break
            s2 = (s2 + v2) % p
            s3 = (s3 + v3) % p
        if not ok:
            zero_div_primes.append(p)
        else:
            safe_primes_k2[p] = s2
            safe_primes_k3[p] = s3

    # If D = 2, verify against lambda_half_int(a, k) across ALL safe primes (all four classes mod 12!)
    d_val = u_pole.denominator
    exact_match_k2 = None
    exact_match_k3 = None
    if d_val == 2:
        a_idx = (u_pole.numerator + 1) // 2
        lam2 = lambda_half_int(a_idx, 2)
        lam3 = lambda_half_int(a_idx, 3)
        mism2 = [p for p, val in safe_primes_k2.items() if p > 6 * a_idx and val != frac_mod_p(lam2, p)]
        # Recall H_3^{(4,6)}(p) = 21 * B_{p-3} mod p! So -2 * H_3^{(4,6)}(p) = -42 * B_{p-3} mod p!
        mism3 = [
            p for p, val in safe_primes_k3.items()
            if p > 6 * a_idx and val != (frac_mod_p(lam3, p) - 42 * B_cache[p][3]) % p
        ]
        exact_match_k2 = (len(mism2) == 0, str(lam2), mism2[:5])
        exact_match_k3 = (len(mism3) == 0, str(lam3), mism3[:5])
        print(f"  * {label}: zero_div_primes (p>13) = {zero_div_primes}")
        print(f"    -> D=2 Exact Identity Check (ALL p mod 12): k=2 match={exact_match_k2[0]} (lam={lam2}, mism={exact_match_k2[2]}), "
              f"k=3 match={exact_match_k3[0]} (lam={lam3}, -42*Bp-3, mism={exact_match_k3[2]})")
    elif d_val > 1:
        # Test via LLL on safe primes > 30 whether sum O_{u, 2}(t) equals ANY rational constant!
        p_safe_large = [p for p in safe_primes_k2 if p >= 29][:15]
        v_k2 = {p: [safe_primes_k2[p], 1] for p in p_safe_large}
        _, rel_k2 = lll_search_mod_primes(v_k2, p_safe_large, ["sum_O_u_2", "1"])
        nrm2, cf2 = rel_k2[0]
        # Also test k=3 against [1, B_{p-3}]
        v_k3 = {p: [safe_primes_k3[p], 1, B_cache[p][3]] for p in p_safe_large}
        _, rel_k3 = lll_search_mod_primes(v_k3, p_safe_large, ["sum_O_u_3", "1", "Bp-3"])
        nrm3, cf3 = rel_k3[0]
        print(f"  * {label}: zero_div_primes (p>13, count={len(zero_div_primes)}/{len([p for p in all_primes if p>13])}) = {zero_div_primes[:10]}...")
        print(f"    -> On safe primes: LLL norm for O_{{u,2}} == const is {nrm2}; LLL norm for O_{{u,3}} == c0 + c1*Bp-3 is {nrm3}")
    frac_poles_audit[label] = {
        "zero_div_count": len(zero_div_primes),
        "zero_div_sample": zero_div_primes[:10],
        "exact_match_k2": exact_match_k2,
        "exact_match_k3": exact_match_k3,
    }

results["part1_fractional_poles"] = frac_poles_audit

with open(str(__import__("pathlib").Path(__file__).resolve().parent / "out_20_part1_2d_and_simplex.json"), "w", encoding="utf-8") as f:
    json.dump(results, f, indent=2, ensure_ascii=False)
print("\nSaved results to scripts/out_20_part1_2d_and_simplex.json", flush=True)
