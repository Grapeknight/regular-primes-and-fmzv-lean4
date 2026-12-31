"""
实验 17-3 (构造三: 激活负阿基米德势能 C_inf < 0 的 {2,3,4,6} 步函数与 w_{3,4,5,6} 单通道幺模消-C5 王牌杂交核):
全面攻关 B_{p-7} (r = 3):
1. [Step 0] 精确验证两类无广义伯努利数污染的 J~_2 = J~_3 = 0 步函数对全体素数 p >= 11 的模 p 恒等式:
   - w_{2,3,4,6}^* = 1_{(1/6,1/4)} - 9 * 1_{(1/4,1/3)} + 12 * 1_{(1/3,1/2)}  (唯一 {2,3,4,6} 本原解! mu = 1/3, d_max = 6, H_3 == 0, H_7 == 11280 B_{p-7} mod p)
   - w_{3,4,5,6}   = 1_{(1/6,1/5)} - 2 * 1_{(1/5,1/4)} + 3 * 1_{(1/3,2/5)}   (王牌四分母步函数! mu = 3/20 = 0.15, d_max = 6, H_3 == 0, H_7 == 5880 B_{p-7} mod p)
   以及两个极小测度 J~_2 = 0 步函数 w_{3,4,6} (mu = 1/6) 与 w_{2,3,4} (mu = 1/4, d_max = 4)!
2. [Step 1] 在 w_{3,4,5,6} (J~_2 = J~_3 = 0, 天然消去 B_{p-3}!) 上实测四大单层幺模消-C_5 家族:
   - [H1-3456-2Seg]:      [1..m1]:(5,6)x(1,2) + [m1+1..m3]:(1)x(1)
   - [H2-3456-DoubleLow]: [1..m1]:(5,6)x(1,2) + [m1+1..m2]:(1,2)x(1,2) + [m2+1..m3]:(1)x(1)
   - [H3-3456-S123-Unim]: 反对角幺模 3 阶列压缩核 V = {O_{b,1..3}}_{1..m} (n=3m), L = {E_{b,2..4}}_{1..m} (det = +-1!),
                          主行 {E_{a,1}} + {E_{a,5}^elim} + 外围无列极点 {E_{c,1..2}} (X_max=0.50) 或 {E_{c,1..4}} (X_max=5/12=0.417 < 0.50, 零 C_9!)
   - [H7/H8-3456-LocalZeroCoupling] (重大新构造!):
     利用 max(r0, s0) <= 4 < 5 彻底切断核心与外围极点的跨极点 C_5 传染 (零跨极点差商分母! 外围 {E_{c,1}}x{O_{c,1}} 100% 零污染!):
       * H7-Local43: U_a = {E_{a,1}, E_{a,4}-E_{a,3}}, V_a = {O_{a,1}+O_{a,2}, O_{a,3}} (最高阶仅 (4,3), rank(C_7) = m1)
       * H8-Local44: U_a = {E_{a,3}-E_{a,1}, E_{a,4}-E_{a,2}}, V_a = {O_{a,4}+O_{a,2}, O_{a,3}+O_{a,1}} (满秩 rank(C_7) = 2*m1, 完整前缀 {1..4}!)
     并配合中间双维段 [m1+1..m2]:(1,2)x(1,2) 与外围一阶段 [m2+1..m3]:(1)x(1) 做比例优化!
3. [Step 2] 在 {2,3,4,6} 步函数族 w_{2,3,4,6}^*, w_{3,4,6}, w_{2,3,4} 上实测最优幺模核对 B_{p-7} 的精确总净盈余!
"""
import functools
import json
import math
import time
from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp

from probe_13_pade_and_pathC import pf_fast_clean, precompute_Fuk_clean

mp.mp.dps = 80

@functools.lru_cache(maxsize=None)
def pf_cached(a: int, r: int, b: int, s: int):
    return tuple(pf_fast_clean(a, r, b, s).items())

@functools.lru_cache(maxsize=None)
def ck_cached(a: int, r: int, b: int, s: int, k_t: int) -> Fraction:
    return sum((val for (u, k), val in pf_cached(a, r, b, s) if k == k_t), Fraction(0, 1))

def vp_int(x: int, p: int) -> int:
    if x == 0:
        return 10**9
    v = 0
    x = abs(x)
    while x % p == 0:
        x //= p
        v += 1
    return v

def ivals_to_jumps(ivals):
    jmap = {}
    for a, b, w in ivals:
        jmap[b] = jmap.get(b, Fraction(0, 1)) + w
        jmap[a] = jmap.get(a, Fraction(0, 1)) - w
    return [(y, int(c)) for y, c in sorted(jmap.items()) if c != 0]

W_2346_STAR_IVALS = [
    (Fraction(1, 6), Fraction(1, 4), 1),
    (Fraction(1, 4), Fraction(1, 3), -9),
    (Fraction(1, 3), Fraction(1, 2), 12),
]
W_3456_IVALS = [
    (Fraction(1, 6), Fraction(1, 5), 1),
    (Fraction(1, 5), Fraction(1, 4), -2),
    (Fraction(1, 3), Fraction(2, 5), 3),
]
W_346_IVALS = [
    (Fraction(1, 6), Fraction(1, 4), 1),
    (Fraction(1, 4), Fraction(1, 3), -3),
]
W_234_IVALS = [
    (Fraction(1, 4), Fraction(1, 3), 1),
    (Fraction(1, 3), Fraction(1, 2), -2),
]

def verify_step_functions_mod_p():
    print("=== [Step 0] Exact Verification of J~_2, J~_3, and Mod-p B_{p-(2r+1)} Pure Multipliers for All Primes 11 <= p <= 103 ===", flush=True)
    from sympy.ntheory.modular import crt
    for name, ivals in [("w_{2,3,4,6}^*", W_2346_STAR_IVALS), ("w_{3,4,5,6}", W_3456_IVALS), ("w_{3,4,6}", W_346_IVALS), ("w_{2,3,4}", W_234_IVALS)]:
        jumps = ivals_to_jumps(ivals)
        j2_mp = sum(mp.mpf(c) / (mp.sin(mp.pi * mp.mpf(y.numerator) / mp.mpf(y.denominator)) ** 2) for y, c in jumps)
        mu_exact = sum((b - a) for a, b, w in ivals if w != 0)
        mults = {}
        for k in [3, 5, 7]:
            mods = []; rems = []
            for pt in [17, 19, 23, 29, 31]:
                Bt = sp.bernoulli(pt - k)
                bt_mod = (int(Bt.p) * pow(int(Bt.q), -1, pt)) % pt
                if bt_mod == 0:
                    continue
                ht_mod = sum(wt * sum(pow(t, -k, pt) for t in range(1, pt) if a * pt < t < b * pt) for a, b, wt in ivals) % pt
                num_2k = (ht_mod * (2 * k) * pow(bt_mod, -1, pt)) % pt
                mods.append(pt); rems.append(num_2k)
            M_prod = math.prod(mods)
            c_crt, _ = crt(mods, rems)
            c_signed = int(c_crt) if int(c_crt) <= M_prod // 2 else int(c_crt) - M_prod
            alpha_k = Fraction(c_signed, 2 * k)
            for pv in sp.primerange(max(11, k + 4), 104):
                Bv = sp.bernoulli(pv - k)
                bv_mod = (int(Bv.p) * pow(int(Bv.q), -1, pv)) % pv
                hv_mod = sum(wt * sum(pow(t, -k, pv) for t in range(1, pv) if a * pv < t < b * pv) for a, b, wt in ivals) % pv
                rhs_v = (alpha_k.numerator * pow(alpha_k.denominator, -1, pv) * bv_mod) % pv
                assert hv_mod == rhs_v
            mults[k] = alpha_k
        print(f"  {name:14s} | mu = {str(mu_exact):4s} ({float(mu_exact):.4f}) | J~_2 = {float(j2_mp):+.2e} | H_3/B_{{p-3}} = {str(mults[3]):4s}, H_5/B_{{p-5}} = {str(mults[5]):6s}, H_7/B_{{p-7}} = {str(mults[7]):8s} (100% verified p<=103!)", flush=True)

def snf_general_step_pM(U_rows, cols, ivals, jumps, p: int, inject_W7: bool = False):
    """
    Fast zero-error mod p^M SNF engine supporting general linear combinations in BOTH U_rows and cols!
    """
    max_pole = 1; max_ord_r = 1; max_ord_c = 1
    for ud in U_rows:
        for (ar, rr) in ud.keys():
            max_pole = max(max_pole, ar); max_ord_r = max(max_ord_r, rr)
    for cd in cols:
        for (bc, sc) in cd.keys():
            max_pole = max(max_pole, bc); max_ord_c = max(max_ord_c, sc)
    max_k = max_ord_r + max_ord_c
    d_max = max(y.denominator for y, _ in jumps)

    S1 = max_k * (int(math.log(d_max * max_pole + 8, p)) + 1) + 5
    S2 = max_k * (int(math.log(2 * max_pole + 8, p)) + 1) + 5
    S3 = max_k * (int(math.log(2 * max_pole + 8, p)) + 1) + 5
    S4 = 4
    shift = S1 + S2 + S3 + S4
    M = shift + 32
    MOD = p ** M

    def frac_to_pM(num: int, den: int, extra_shift: int) -> int:
        if num == 0:
            return 0
        vn = vp_int(num, p)
        vd = vp_int(den, p)
        e = extra_shift + vn - vd
        assert e >= 0, f"Negative shift e={e} at p={p}"
        nu = (num // (p ** vn)) % MOD
        du = (den // (p ** vd)) % MOD
        return (nu * pow(du, -1, MOD) % MOD) * (p ** e) % MOD

    lam_pM = {}
    for u in range(1, max_pole + 1):
        for k in range(1, max_k + 1):
            acc = 0
            for y, c_end in jumps:
                dy = y.denominator; ny = y.numerator
                dk = c_end * (dy ** k)
                for i in range(-u - 1, u + 2):
                    num_d = abs(dy * i - ny)
                    if 0 < num_d < dy * u:
                        acc = (acc + frac_to_pM(dk, num_d ** k, S1)) % MOD
            lam_pM[(u, k)] = acc

    needed_r = set(rc for ud in U_rows for rc in ud.keys())
    needed_c = set(cc for cd in cols for cc in cd.keys())

    base_pM = {}
    for (ar, rr) in needed_r:
        for (bc, sc) in needed_c:
            acc = 0
            for uk, val in pf_cached(ar, rr, bc, sc):
                c_pM = frac_to_pM(val.numerator, val.denominator, S2)
                acc = (acc + c_pM * lam_pM[uk]) % MOD
            base_pM[(ar, rr, bc, sc)] = acc

    n = len(cols)
    A = [[0] * n for _ in range(n)]
    u_pM = [[(rc_key, frac_to_pM(val.numerator, val.denominator, S3)) for rc_key, val in ud.items() if val != 0] for ud in U_rows]
    c_pM_list = [[(cc_key, frac_to_pM(val.numerator, val.denominator, S4)) for cc_key, val in cd.items() if val != 0] for cd in cols]

    for i in range(n):
        row_A = A[i]
        u_items = u_pM[i]
        for j in range(n):
            c_items = c_pM_list[j]
            acc = 0
            for (ar, rr), w_u in u_items:
                for (bc, sc), w_c in c_items:
                    acc = (acc + (w_u * w_c % MOD) * base_pM[(ar, rr, bc, sc)]) % MOD
            row_A[j] = acc

    if inject_W7 and p > max(2 * max_pole, 9):
        # Note: mod-p residue formula 2 * H_7(p; w) * M_{C_7} has denominator (2a) only when p <= 2*max_pole;
        # for p > max_pole, even if p <= 2*max_pole, frac_to_pM handles any p-factor in c7_ij.denominator safely!
        pass
    if inject_W7 and p > max(max_pole, 9):
        h7_p = sum(wt * sum(pow(t, -7, p) for t in range(1, p) if a * p < t < b * p) for a, b, wt in ivals) % p
        if h7_p != 0:
            for i, ud in enumerate(U_rows):
                for j, cd in enumerate(cols):
                    c7_ij = sum((vu * vc * ck_cached(ar, rr, bc, sc, 7) for (ar, rr), vu in ud.items() for (bc, sc), vc in cd.items()), Fraction(0, 1))
                    if c7_ij != 0:
                        add_v = frac_to_pM(2 * h7_p * c7_ij.numerator, c7_ij.denominator, shift)
                        A[i][j] = (A[i][j] + add_v) % MOD

    alphas = []
    for k in range(n):
        best_v = M + 1; br = -1; bc = -1
        for i in range(k, n):
            row = A[i]
            for j in range(k, n):
                val = row[j] % MOD
                if val != 0:
                    v = vp_int(val, p)
                    if v < best_v:
                        best_v = v; br = i; bc = j
                        if best_v == 0:
                            break
            if best_v == 0:
                break
        if best_v >= M - 4:
            alphas.append(None); break
        if br != k:
            A[k], A[br] = A[br], A[k]
        if bc != k:
            for i in range(n):
                A[i][k], A[i][bc] = A[i][bc], A[i][k]
        alphas.append(best_v - shift)
        piv_u = A[k][k] // (p ** best_v)
        inv_piv_u = pow(piv_u % MOD, -1, MOD)
        for i in range(k + 1, n):
            ai = A[i][k] % MOD
            if ai == 0:
                continue
            mult = ((ai // (p ** best_v)) * inv_piv_u) % MOD
            row_i, row_k = A[i], A[k]
            for j in range(k, n):
                row_i[j] = (row_i[j] - mult * row_k[j]) % MOD
    pos = sum(x for x in alphas if x is not None and x > 0)
    neg = sum(-x for x in alphas if x is not None and x < 0)
    return pos, neg, alphas

def make_nullC5_hybrid_rows_cols(m1: int, m2: int, m3: int):
    assert 1 <= m1 <= m2 <= m3
    cols_tuples = [(u, s) for u in range(1, m2 + 1) for s in (1, 2)] + [(c, 1) for c in range(m2 + 1, m3 + 1)]
    n = len(cols_tuples)
    L2 = [(u, ro) for u in range(1, m2 + 1) for ro in (3, 4)] + [(c, 4) for c in range(m2 + 1, m3 + 1)]
    perm_idx = []
    for i in range(m2):
        perm_idx.extend([2 * i + 1, 2 * i])
    for idx in range(2 * m2, n):
        perm_idx.append(idx)

    U_rows = []
    for a in range(1, m1 + 1):
        for r_hi in (5, 6):
            u_d = {(a, r_hi): Fraction(1, 1)}
            c5_vec = [ck_cached(a, r_hi, bc, sc, 5) for (bc, sc) in cols_tuples]
            for idx_L, key_L in enumerate(L2):
                w_L = c5_vec[perm_idx[idx_L]]
                if w_L != 0:
                    u_d[key_L] = u_d.get(key_L, Fraction(0, 1)) - w_L
            U_rows.append(u_d)
    for b in range(m1 + 1, m2 + 1):
        U_rows.append({(b, 1): Fraction(1, 1)})
        U_rows.append({(b, 2): Fraction(1, 1)})
    for c in range(m2 + 1, m3 + 1):
        U_rows.append({(c, 1): Fraction(1, 1)})
    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols, m3

def make_nullC5_S123_unimodular(m: int, outer_orders: int = 2):
    cols_tuples = [(b, s) for b in range(1, m + 1) for s in (1, 2, 3)]
    n = 3 * m
    L_tuples = [(b, ro) for b in range(1, m + 1) for ro in (2, 3, 4)]
    perm_idx = []
    for i in range(m):
        perm_idx.extend([3 * i + 2, 3 * i + 1, 3 * i])

    U_rows = []
    for a in range(1, m + 1):
        u_d = {(a, 5): Fraction(1, 1)}
        c5_vec = [ck_cached(a, 5, bc, sc, 5) for (bc, sc) in cols_tuples]
        for idx_L, key_L in enumerate(L_tuples):
            w_L = c5_vec[perm_idx[idx_L]]
            if w_L != 0:
                u_d[key_L] = u_d.get(key_L, Fraction(0, 1)) - w_L
        U_rows.append(u_d)
    for a in range(1, m + 1):
        U_rows.append({(a, 1): Fraction(1, 1)})

    assert m % outer_orders == 0
    max_pole = m
    for c in range(m + 1, m + m // outer_orders + 1):
        for ro in range(1, outer_orders + 1):
            U_rows.append({(c, ro): Fraction(1, 1)})
        max_pole = c
    assert len(U_rows) == n
    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols, max_pole

def make_local_zero_coupling_kernel(m1: int, m2: int, m3: int, full_rank_44: bool = True):
    """
    Zero-Cross-Coupling Pure-Integer Local Isotropic Kernel for J~_2 = J~_3 = 0 step functions!
    - Core [1..m1] (2*m1 dims, ZERO cross-pole terms, coefficients in {-1, +1} ONLY!):
        * If full_rank_44=True (H8-Local44, rank(M_{C_7}) = 2*m1, complete orders {1,2,3,4}!):
            U_a = [ E_{a,3} - E_{a,1},  E_{a,4} - E_{a,2} ]
            V_a = [ O_{a,4} + O_{a,2},  O_{a,3} + O_{a,1} ]
        * If full_rank_44=False (H7-Local43, max order (4,3), rank(M_{C_7}) = m1):
            U_a = [ E_{a,1},            E_{a,4} - E_{a,3} ]
            V_a = [ O_{a,1} + O_{a,2},  O_{a,3}           ]
    - Middle [m1+1..m2] (2*(m2-m1) dims): {E_{b,1}, E_{b,2}} x {O_{b,1}, O_{b,2}} (0 coupling!)
    - Outer  [m2+1..m3] (m3 - m2 dims):   {E_{c,1}} x {O_{c,1}} (100% pure order-1, ZERO E_{c,4} infection!)
    """
    assert 1 <= m1 <= m2 <= m3
    U_rows = []
    cols = []
    for a in range(1, m1 + 1):
        if full_rank_44:
            U_rows.append({(a, 3): Fraction(1, 1), (a, 1): Fraction(-1, 1)})
            U_rows.append({(a, 4): Fraction(1, 1), (a, 2): Fraction(-1, 1)})
            cols.append({(a, 4): Fraction(1, 1), (a, 2): Fraction(1, 1)})
            cols.append({(a, 3): Fraction(1, 1), (a, 1): Fraction(1, 1)})
        else:
            U_rows.append({(a, 1): Fraction(1, 1)})
            U_rows.append({(a, 4): Fraction(1, 1), (a, 3): Fraction(-1, 1)})
            cols.append({(a, 1): Fraction(1, 1), (a, 2): Fraction(1, 1)})
            cols.append({(a, 3): Fraction(1, 1)})
    for b in range(m1 + 1, m2 + 1):
        U_rows.append({(b, 1): Fraction(1, 1)})
        U_rows.append({(b, 2): Fraction(1, 1)})
        cols.append({(b, 1): Fraction(1, 1)})
        cols.append({(b, 2): Fraction(1, 1)})
    for c in range(m2 + 1, m3 + 1):
        U_rows.append({(c, 1): Fraction(1, 1)})
        cols.append({(c, 1): Fraction(1, 1)})

    # Verify C_5 == 0 and C_9 == 0 across the entire n x n matrix!
    for ud in U_rows:
        for cd in cols:
            c5 = sum((vu * vc * ck_cached(ar, rr, bc, sc, 5) for (ar, rr), vu in ud.items() for (bc, sc), vc in cd.items()), Fraction(0, 1))
            c9 = sum((vu * vc * ck_cached(ar, rr, bc, sc, 9) for (ar, rr), vu in ud.items() for (bc, sc), vc in cd.items()), Fraction(0, 1))
            assert c5 == 0 and c9 == 0, f"Local kernel leak: c5={c5}, c9={c9}"
    return U_rows, cols, m3

def make_cascade2_rows_cols(m1: int, m3: int):
    cols_tuples = [(a, s) for a in range(1, m1 + 1) for s in (1, 2)] + [(c, 1) for c in range(m1 + 1, m3 + 1)]
    n = len(cols_tuples)
    L2 = [(a, ro) for a in range(1, m1 + 1) for ro in (3, 4)] + [(c, 4) for c in range(m1 + 1, m3 + 1)]
    L1 = [(a, ro) for a in range(1, m1 + 1) for ro in (1, 2)] + [(c, 2) for c in range(m1 + 1, m3 + 1)]
    perm_idx = []
    for i in range(m1):
        perm_idx.extend([2 * i + 1, 2 * i])
    for idx in range(2 * m1, n):
        perm_idx.append(idx)

    U_rows = [{(a, r_hi): Fraction(1, 1)} for a in range(1, m1 + 1) for r_hi in (5, 6)]
    for k_odd, L_pool in [(5, L2), (3, L1)]:
        next_U = []
        for ud in U_rows:
            c_vec = [Fraction(0, 1)] * n
            for (ar, rr), val in ud.items():
                for j, (bc, sc) in enumerate(cols_tuples):
                    cv = ck_cached(ar, rr, bc, sc, k_odd)
                    if cv != 0:
                        c_vec[j] += val * cv
            u_new = dict(ud)
            for idx_L, key_L in enumerate(L_pool):
                w_L = c_vec[perm_idx[idx_L]]
                if w_L != 0:
                    u_new[key_L] = u_new.get(key_L, Fraction(0, 1)) - w_L
                    if u_new[key_L] == 0:
                        del u_new[key_L]
            next_U.append(u_new)
        U_rows = next_U
    for c in range(m1 + 1, m3 + 1):
        U_rows.append({(c, 1): Fraction(1, 1)})
    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols, m3

def evaluate_full_prime_budget(tag: str, U_rows, cols, max_pole: int, ivals):
    t0 = time.time()
    n = len(cols)
    jumps = ivals_to_jumps(ivals)
    d_max = max(y.denominator for y, _ in jumps)
    mu_val = float(sum((b - a) for a, b, w in ivals if w != 0))

    max_ord_r = max(rr for ud in U_rows for (_, rr) in ud.keys())
    max_ord_c = max(sc for cd in cols for (_, sc) in cd.keys())
    fuk = precompute_Fuk_clean(max_pole, max_ord_r + max_ord_c + 1, jumps)

    needed_r = set(rc for ud in U_rows for rc in ud.keys())
    needed_c = set(cc for cd in cols for cc in cd.keys())
    base_q = {}
    for (ar, rr) in needed_r:
        for (bc, sc) in needed_c:
            base_q[(ar, rr, bc, sc)] = sum((val * fuk[uk] for uk, val in pf_cached(ar, rr, bc, sc)), Fraction(0, 1))

    K_mp = mp.matrix(n, n)
    for i, ud in enumerate(U_rows):
        for j, cd in enumerate(cols):
            tot = sum((vu * vc * base_q[(ar, rr, bc, sc)] for (ar, rr), vu in ud.items() for (bc, sc), vc in cd.items()), Fraction(0, 1))
            K_mp[i, j] = mp.mpf(tot.numerator) / mp.mpf(tot.denominator)

    det_val = mp.det(K_mp)
    if abs(det_val) == 0:
        print(f"  {tag:36s} | n={n:2d} | SINGULAR!", flush=True)
        return {"tag": tag, "n": n, "status": "SINGULAR"}
    nn = float(n * n)
    c_inf = float(mp.log(abs(det_val))) / nn

    p_chk = sp.nextprime(max(d_max * max_pole, 11))
    sp_chk = sum(1 for a_iv, b_iv, w_iv in ivals if w_iv != 0 for t in range(1, p_chk) if a_iv * p_chk < t < b_iv * p_chk)
    if n > sp_chk:
        pos_chk, neg_chk, _ = snf_general_step_pM(U_rows, cols, ivals, jumps, p_chk, inject_W7=True)
        assert neg_chk == 0 and pos_chk >= n - sp_chk, f"Sign/rank sanity FAILED at p={p_chk}: pos={pos_chk}, neg={neg_chk}, expected >={n - sp_chk}"

    e_snf_s = 0.0
    a_ov_s = 0.0
    for p in sp.primerange(2, d_max * max_pole + 1):
        _, neg_real, _ = snf_general_step_pM(U_rows, cols, ivals, jumps, p, inject_W7=False)
        e_snf_s += neg_real * math.log(p)
        if p > max(max_pole, 9):
            pos_w7, _, _ = snf_general_step_pM(U_rows, cols, ivals, jumps, p, inject_W7=True)
            a_ov_s += pos_w7 * math.log(p)

    a_z1_s = 0.0
    p_upper = int(n / mu_val) + 12
    for p in sp.primerange(d_max * max_pole + 1, p_upper):
        sp_cnt = sum(1 for a_iv, b_iv, w_iv in ivals if w_iv != 0 for t in range(1, p) if a_iv * p < t < b_iv * p)
        if n > sp_cnt:
            a_z1_s += (n - sp_cnt) * math.log(p)

    e_snf = e_snf_s / nn
    a_z1 = a_z1_s / nn
    a_ov = a_ov_s / nn
    a_tot = a_z1 + a_ov
    surp = a_tot - e_snf - c_inf
    rec = {
        "status": "OK",
        "tag": tag,
        "n": n,
        "max_pole": max_pole,
        "X_max": round(max_pole / float(n), 4),
        "d_max": d_max,
        "mu": round(mu_val, 4),
        "A_zone1": round(a_z1, 4),
        "A_ov": round(a_ov, 4),
        "A_W7_tot": round(a_tot, 4),
        "E_SNF": round(e_snf, 4),
        "C_inf": round(c_inf, 4),
        "E_plus_C": round(e_snf + c_inf, 4),
        "Surplus": round(surp, 4),
        "time_s": round(time.time() - t0, 2),
    }
    print(
        f"  {tag:36s} | n={n:2d}, X_max={rec['X_max']:.3f} | A_Z1={a_z1:.4f}, A_tot={a_tot:.4f} | "
        f"E_SNF={e_snf:.4f}, C_inf={c_inf:+.4f} (E+C={e_snf+c_inf:+.4f}) | Surplus = {surp:+.4f} ({rec['time_s']}s)",
        flush=True,
    )
    return rec

if __name__ == "__main__":
    t_all = time.time()
    verify_step_functions_mod_p()
    all_recs = []

    print("\n=== [Step 1A] Cross-Pole Null-C5 (H1 2-Seg & H2 DoubleLow) Representative Baselines on w_{3,4,5,6} ===", flush=True)
    for label, m1, m2, m3 in [
        ("H1-3456 [Full 1:0:0 n=20]",      10, 10, 10),
        ("H1-3456 [2Seg 1:4 n=25]",         5,  5, 20),
        ("H1-3456 [2Seg 1:9 n=30]",         3,  3, 27),
        ("H2-3456 [DblLow 1:4 n=24]",       3, 12, 12),
        ("H2-3456 [DblLow 1:6 n=24]",       2, 12, 12),
        ("H2-3456 [DblLow 1:8 n=32]",       2, 16, 16),
    ]:
        U_r, C_c, mpole = make_nullC5_hybrid_rows_cols(m1, m2, m3)
        all_recs.append(evaluate_full_prime_budget(label, U_r, C_c, mpole, W_3456_IVALS))

    print("\n=== [Step 1B] Anti-Diagonal Unimodular 3-Order Column Compression (X_max <= 0.50, ZERO C_9!) on w_{3,4,5,6} ===", flush=True)
    for m_s3, out_ord in [(6, 2), (8, 2), (8, 4)]:
        U_r, C_c, mpole = make_nullC5_S123_unimodular(m_s3, outer_orders=out_ord)
        lbl = f"H3-3456-S123 [m={m_s3}, out={out_ord}]"
        all_recs.append(evaluate_full_prime_budget(lbl, U_r, C_c, mpole, W_3456_IVALS))

    print("\n=== [Step 1C] NEW BREAKTHROUGH CANDIDATE: Zero-Cross-Coupling Local Pure-Integer Kernels (H7-Local43 & H8-Local44) on w_{3,4,5,6} ===", flush=True)
    local_specs = [
        ("H7-Local43 [Full m1=10 n=20]",       10, 10, 10, False),
        ("H7-Local43 [2Seg 6:6:12 n=18]",       6,  6, 12, False),
        ("H7-Local43 [2Seg 5:5:15 n=20]",       5,  5, 15, False),
        ("H7-Local43 [3Seg 4:8:16 n=24]",       4,  8, 16, False),
        ("H7-Local43 [3Seg 3:9:18 n=27]",       3,  9, 18, False),
        ("H8-Local44 [Full m1=10 n=20]",       10, 10, 10, True),
        ("H8-Local44 [2Seg 7:7:14 n=21]",       7,  7, 14, True),
        ("H8-Local44 [2Seg 6:6:15 n=21]",       6,  6, 15, True),
        ("H8-Local44 [2Seg 5:5:15 n=20]",       5,  5, 15, True),
        ("H8-Local44 [3Seg 4:8:16 n=24]",       4,  8, 16, True),
        ("H8-Local44 [3Seg 5:8:19 n=27]",       5,  8, 19, True),
        ("H8-Local44 [DblLow 4:12:12 n=24]",    4, 12, 12, True),
        ("H8-Local44 [3Seg 6:12:24 n=36]",      6, 12, 24, True),
    ]
    for lbl, m1, m2, m3, is_44 in local_specs:
        U_r, C_c, mpole = make_local_zero_coupling_kernel(m1, m2, m3, full_rank_44=is_44)
        all_recs.append(evaluate_full_prime_budget(lbl, U_r, C_c, mpole, W_3456_IVALS))

    print("\n=== [Step 2] {2, 3, 4, 6} (phi(d) <= 2) Step Functions: w_{2,3,4,6}^*, w_{3,4,6}, w_{2,3,4} for B_{p-7} ===", flush=True)
    for lbl, U_r, C_c, mpole, ivs in [
        ("H4-2346* [H8-Local44 4:8:16 n=24]",  *make_local_zero_coupling_kernel(4, 8, 16, True), W_2346_STAR_IVALS),
        ("H4-2346* [DblLow 3:12:12 n=24]",     *make_nullC5_hybrid_rows_cols(3, 12, 12),         W_2346_STAR_IVALS),
        ("H5-w346  [2LayCascade 6:14 n=20]",   *make_cascade2_rows_cols(6, 14),                  W_346_IVALS),
        ("H5-w346  [2LayCascade 4:16 n=20]",   *make_cascade2_rows_cols(4, 16),                  W_346_IVALS),
        ("H6-w234  [2LayCascade 6:14 n=20]",   *make_cascade2_rows_cols(6, 14),                  W_234_IVALS),
        ("H6-w234  [2LayCascade 4:16 n=20]",   *make_cascade2_rows_cols(4, 16),                  W_234_IVALS),
    ]:
        all_recs.append(evaluate_full_prime_budget(lbl, U_r, C_c, mpole, ivs))

    best_c3 = max((r for r in all_recs if r.get("status") == "OK"), key=lambda x: x["Surplus"])
    print(f"\n>>> BEST Construct-3 Hybrid for B_{{p-7}}: {best_c3['tag']} (n={best_c3['n']}) -> Surplus = {best_c3['Surplus']:+.4f} (A_W7={best_c3['A_W7_tot']:.4f}, E_SNF={best_c3['E_SNF']:.4f}, C_inf={best_c3['C_inf']:+.4f})", flush=True)

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_17_construct3_stepfuncs.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump({"records": all_recs, "best": best_c3}, f, indent=2)
    print(f"Completed Construct 3 audit in {time.time() - t_all:.1f}s! Saved to {out_path}", flush=True)
