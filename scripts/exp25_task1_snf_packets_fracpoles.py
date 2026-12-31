"""
实验 25-1 (战役三 · 任务 25.1):
单通道 B_{p-7} (Z_A(7) != 0) 最优核 Variant 1C 的全素数 Q_p-SNF 物理极限审计 (直达 n <= 64 + 连续极限剖面)、
三维混合基与外围消-C3 压缩变体、连续位移差分包 (Newton / Falling-Factorial & OMAP 奇矩消失包)
以及有理分点极点 a in (1/Q)Z 双轨混合核的 100% 精确算术测试!

严格遵守铁律:
- 所有文件 100% 位于 ./ 内
- 所有极点分母成本用精确有理矩阵与模 p^M Smith 标准型 (SNF) 实测 (小中尺度与 DomainMatrix(QQ).det() 逐素数零误差对账)
- 所有阿基米德率用 100 位 mpmath 实测 + 解析 Hadamard / Cauchy-Stieltjes 分块界交叉核对
"""
import functools
import json
import math
import time
from fractions import Fraction
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ, ZZ
import mpmath as mp

from probe_13_pade_and_pathC import pf_fast_clean, precompute_Fuk_clean

mp.mp.dps = 130
trapz_fn = getattr(np, "trapezoid", getattr(np, "trapz", None))

I_34_IVALS = [(Fraction(1, 4), Fraction(1, 3), 1)]
I_34_JUMPS = [(Fraction(1, 4), -1), (Fraction(1, 3), 1)]


def vp_int(x: int, p: int) -> int:
    if x == 0:
        return 10**9
    v = 0
    x = abs(x)
    while x % p == 0:
        x //= p
        v += 1
    return v


def vp_frac(f: Fraction, p: int) -> int:
    if f == 0:
        return 10**9
    return vp_int(f.numerator, p) - vp_int(f.denominator, p)


# ============================================================================
# 1. General Rational-Pole Partial Fraction Engine (supports u, v in (1/2)Z_{>0} and general Q_{>0})
# ============================================================================
@functools.lru_cache(maxsize=None)
def pf_rational_EO(u: Fraction, r: int, v: Fraction, s: int):
    """
    Exact partial fraction expansion of E_{u, r}(t) * O_{v, s}(t) in terms of {O_{w, k}(t)}
    for arbitrary positive rational poles u, v > 0!
    Returns tuple of ((pole_Fraction, order_k), coeff_Fraction).
    """
    u = Fraction(u)
    v = Fraction(v)
    res = {}
    if u == v:
        res[(u, r + s)] = Fraction(1, 1)
        two_u = 2 * u
        for k in range(1, max(r, s) + 1):
            val = Fraction(0, 1)
            if k <= r:
                val -= Fraction(math.comb(r + s - k - 1, r - k), 1) / (two_u ** (r + s - k))
            if k <= s:
                val += Fraction(math.comb(r + s - k - 1, s - k), 1) / (two_u ** (r + s - k))
            if val != 0:
                res[(u, k)] = res.get((u, k), Fraction(0, 1)) + val
    else:
        vu = v - u
        uv_sum = u + v
        for k in range(1, r + 1):
            j = r - k
            t1 = Fraction(math.comb(s + j - 1, j) * ((-1) ** j), 1) / (vu ** (s + j))
            t2 = -Fraction(math.comb(s + j - 1, j), 1) / (uv_sum ** (s + j))
            if t1 + t2 != 0:
                res[(u, k)] = t1 + t2
        uv = u - v
        for k in range(1, s + 1):
            j = s - k
            t1 = Fraction(math.comb(r + j - 1, j) * ((-1) ** j), 1) / (uv ** (r + j))
            t2 = Fraction(math.comb(r + j - 1, j), 1) / (uv_sum ** (r + j))
            if t1 + t2 != 0:
                res[(v, k)] = t1 + t2
    return tuple(res.items())


@functools.lru_cache(maxsize=None)
def ck_rational(u: Fraction, r: int, v: Fraction, s: int, k_t: int, track: str = "all") -> Fraction:
    """
    track == 'all': sum of k_t-th odd partial fraction coeffs over all poles
    track == 'int': sum over integer poles w.denominator == 1
    track == 'half': sum over half-integer poles w.denominator == 2
    """
    tot = Fraction(0, 1)
    for (w, k), val in pf_rational_EO(u, r, v, s):
        if k != k_t:
            continue
        if track == "all" or (track == "int" and w.denominator == 1) or (track == "half" and w.denominator == 2):
            tot += val
    return tot


@functools.lru_cache(maxsize=None)
def lambda_34_dual_O(w: Fraction, k: int) -> Fraction:
    """
    Exact characteristic-0 rational sampling functional Lambda_{3,4}(O_{w, k})
    for w in Z_{>0} (integer track) or w in Z_{>0} - 1/2 (half-integer track, Theorem 20.2(3)).
    """
    w = Fraction(w)
    if w.denominator == 1:
        u = int(w.numerator)
        total = Fraction(0, 1)
        for d_end, c_end in [(4, -1), (3, 1)]:
            s_y = Fraction(0, 1)
            for i in range(-u - 1, u + 2):
                num_d = abs(d_end * i - 1)
                if 0 < num_d < d_end * u:
                    s_y += Fraction(d_end ** k, num_d ** k)
            total += c_end * s_y
        return total
    elif w.denominator == 2:
        # w = a - 1/2 = (2a - 1)/2 -> a = (w.numerator + 1) // 2
        a = (int(w.numerator) + 1) // 2
        assert w == Fraction(2 * a - 1, 2) and a >= 1
        if k % 2 == 0:
            s1 = sum((Fraction(6, abs(3 * (2 * a - 1 - 2 * j) - 2)) ** k for j in range(2 * a - 1)), Fraction(0, 1))
            s2 = sum((Fraction(4, abs(2 * (3 - 2 * a + 2 * j) - 1)) ** k for j in range(2 * a - 1)), Fraction(0, 1))
            return s1 - s2
        else:
            L = 2 * a - 1
            M0 = max(1000, 12 * L + 60)
            mult = {}
            for t in range(3 * M0 + 1, 4 * M0 + 1):
                mult[2 * t + L] = mult.get(2 * t + L, 0) + 1
                mult[2 * t - L] = mult.get(2 * t - L, 0) + 1
            for j in range(6 * M0 + 1, 8 * M0, 2):
                mult[j] = mult.get(j, 0) - 2
            acc = Fraction(0, 1)
            for j, c_mult in mult.items():
                if c_mult == 0:
                    continue
                if abs(j - 8 * M0) < 2 * L + 10:
                    s3 = j - 8 * M0
                    acc += c_mult * (Fraction(6, 3 * s3 - 2) ** k)
                else:
                    s4 = j - 6 * M0
                    acc += c_mult * (Fraction(4, 2 * s4 - 1) ** k)
            return acc
    else:
        raise ValueError(f"Unsupported pole denominator {w} for characteristic-0 telescoping on {{3,4}}")


@functools.lru_cache(maxsize=None)
def eval_EO_34_exact(u: Fraction, r: int, v: Fraction, s: int) -> Fraction:
    return sum((val * lambda_34_dual_O(w, k) for (w, k), val in pf_rational_EO(u, r, v, s)), Fraction(0, 1))


# ============================================================================
# 2. Fast & Exact Q_p-SNF + Conservative Frame + Analytic Archimedean Bound Engine
# ============================================================================
def build_exact_K_matrix(U_rows, cols):
    """Build exact n x n matrix of Fraction on single interval {3,4} (supports integer & half-integer poles)."""
    n = len(cols)
    assert len(U_rows) == n
    needed_r = set(rc for ud in U_rows for rc in ud.keys())
    needed_c = set(cc for cd in cols for cc in cd.keys())
    pair_cache = {}
    for (ur, rr) in needed_r:
        u_f = Fraction(ur)
        for (vc, sc) in needed_c:
            v_f = Fraction(vc)
            pair_cache[(ur, rr, vc, sc)] = eval_EO_34_exact(u_f, rr, v_f, sc)

    K_frac = [[Fraction(0, 1)] * n for _ in range(n)]
    for i, ud in enumerate(U_rows):
        row = K_frac[i]
        u_items = [(rc, val) for rc, val in ud.items() if val != 0]
        for j, cd in enumerate(cols):
            tot = Fraction(0, 1)
            for (ur, rr), vu in u_items:
                for (vc, sc), vc_w in cd.items():
                    if vc_w != 0:
                        tot += vu * vc_w * pair_cache[(ur, rr, vc, sc)]
            row[j] = tot
    return K_frac


def snf_from_K_frac_pM(K_frac, p: int, extra_mod_p_mat=None):
    """
    Exact Q_p Smith Normal Form valuations alpha_1 <= ... <= alpha_n of K_frac (plus optional p^0 mod-p perturbation
    matrix extra_mod_p_mat for W_k synthetic rank-drop testing in collision zone).
    """
    n = len(K_frac)
    v_min = 0
    for i in range(n):
        for j in range(n):
            f = K_frac[i][j]
            if f != 0:
                v = vp_frac(f, p)
                if v < v_min:
                    v_min = v
    if extra_mod_p_mat is not None:
        for i in range(n):
            for j in range(n):
                f = extra_mod_p_mat[i][j]
                if f != 0:
                    v = vp_frac(f, p)
                    if v < v_min:
                        v_min = v

    shift = -v_min
    M = shift + 40
    MOD = p ** M

    def to_pM(f: Fraction) -> int:
        if f == 0:
            return 0
        num, den = f.numerator, f.denominator
        vn, vd = vp_int(num, p), vp_int(den, p)
        e = shift + vn - vd
        assert e >= 0
        nu = (num // (p ** vn)) % MOD
        du = (den // (p ** vd)) % MOD
        return (nu * pow(du, -1, MOD) % MOD) * (p ** e) % MOD

    A = [[0] * n for _ in range(n)]
    for i in range(n):
        ri = A[i]
        ki = K_frac[i]
        if extra_mod_p_mat is None:
            for j in range(n):
                ri[j] = to_pM(ki[j])
        else:
            ei = extra_mod_p_mat[i]
            for j in range(n):
                ri[j] = (to_pM(ki[j]) + to_pM(ei[j])) % MOD

    alphas = []
    for k in range(n):
        best_v = M + 1
        br = -1
        bc = -1
        for i in range(k, n):
            row = A[i]
            for j in range(k, n):
                val = row[j] % MOD
                if val != 0:
                    v = vp_int(val, p)
                    if v < best_v:
                        best_v = v
                        br = i
                        bc = j
                        if best_v == 0:
                            break
            if best_v == 0:
                break
        if best_v >= M - 5:
            alphas.append(None)
            break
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


def conservative_row_col_pole_cost(K_frac, max_p_collide: int):
    """
    Compute conservative local Z_(p) frame pole costs WITHOUT cross-row/col SNF elimination:
    1) E_cons_col: column-by-column clearing min_i v_p(K_{i,j})
    2) E_cons_row: row-by-row clearing min_j v_p(K_{i,j})
    3) E_cons_greedy_bipartite: min(E_cons_col, E_cons_row) per prime p
    """
    n = len(K_frac)
    nn = float(n * n)
    s_col = 0.0
    s_row = 0.0
    s_min = 0.0
    for p in sp.primerange(2, max_p_collide + 1):
        lp = math.log(p)
        c_cost = 0
        for j in range(n):
            vmin = 0
            for i in range(n):
                f = K_frac[i][j]
                if f != 0:
                    v = vp_frac(f, p)
                    if v < vmin:
                        vmin = v
            c_cost += (-vmin)
        r_cost = 0
        for i in range(n):
            vmin = 0
            for j in range(n):
                f = K_frac[i][j]
                if f != 0:
                    v = vp_frac(f, p)
                    if v < vmin:
                        vmin = v
            r_cost += (-vmin)
        s_col += c_cost * lp
        s_row += r_cost * lp
        s_min += min(c_cost, r_cost) * lp
    return s_col / nn, s_row / nn, s_min / nn


def hadamard_and_block_cauchy_bound(K_mp, n: int) -> float:
    """
    Rigorous analytic upper bound on C_inf = (1/n^2) log |det K|_inf via row-wise Euclidean Hadamard bound:
    log |det K| <= sum_{i=1}^n log ||K_{i, *}||_2.
    (Also serves as strict upper bound cross-check for exact mpmath log|det K|/n^2!)
    """
    acc = mp.mpf(0)
    for i in range(n):
        s2 = mp.mpf(0)
        for j in range(n):
            s2 += K_mp[i, j] ** 2
        acc += mp.mpf("0.5") * mp.log(s2)
    return float(acc / (n * n))


def full_bp7_audit(tag: str, U_rows, cols, verify_qq_det: bool = False):
    """
    100% rigorous full-prime Q_p-SNF + conservative frame comparison + exact residue check + 100d mpmath audit for B_{p-7} on {3,4}.
    Supports both integer poles and half-integer poles (dual track).
    """
    t0 = time.time()
    n = len(cols)
    nn = float(n * n)

    # Determine max collision threshold and verify C_3 == 0, C_5 == 0, C_9 == 0, q_p(2) == 0:
    max_p_collide = 1
    max_pole_val = 0.0
    has_half = False
    for d_list in (U_rows, cols):
        for ud in d_list:
            for (u, _) in ud.keys():
                uf = Fraction(u)
                max_pole_val = max(max_pole_val, float(uf))
                if uf.denominator == 1:
                    max_p_collide = max(max_p_collide, 4 * int(uf.numerator))
                elif uf.denominator == 2:
                    has_half = True
                    a_h = (int(uf.numerator) + 1) // 2
                    max_p_collide = max(max_p_collide, 6 * a_h)

    # Residue verification matrices:
    # Mod-p congruence on {3,4}:
    # sum_{S_p} F(t) == Lambda(F) + 4 C_1^{int}(F) q_p(2) + sum_{r>=1} 2 (c_r^{(3,4)} C_{2r+1}^{int} - c_r^{(4,6)} C_{2r+1}^{half}) B_{p-(2r+1)}
    c_34 = {1: 5, 2: 75, 3: 1005, 4: Fraction(40325, 3), 5: 182505}
    c_46 = {1: 21, 2: 651, 3: 18669, 4: 544215, 5: 16292073}

    nz_q2 = 0
    nz_B3 = 0
    nz_B5 = 0
    nz_B9 = 0
    M_B7_frac = [[Fraction(0, 1)] * n for _ in range(n)]
    m7_qq = []

    for i, ud in enumerate(U_rows):
        row7_qq = []
        for j, cd in enumerate(cols):
            if has_half:
                c1_int = sum((vu * vc * ck_rational(Fraction(ur), rr, Fraction(vc_p), sc, 1, "int")
                              for (ur, rr), vu in ud.items() for (vc_p, sc), vc in cd.items()), Fraction(0, 1))
                if c1_int != 0:
                    nz_q2 += 1
            for r_idx, k_odd in [(1, 3), (2, 5), (3, 7), (4, 9)]:
                c_int = sum((vu * vc * ck_rational(Fraction(ur), rr, Fraction(vc_p), sc, k_odd, "int")
                             for (ur, rr), vu in ud.items() for (vc_p, sc), vc in cd.items()), Fraction(0, 1))
                c_half = sum((vu * vc * ck_rational(Fraction(ur), rr, Fraction(vc_p), sc, k_odd, "half")
                              for (ur, rr), vu in ud.items() for (vc_p, sc), vc in cd.items()), Fraction(0, 1)) if has_half else Fraction(0, 1)
                eff = 2 * (c_34[r_idx] * c_int - c_46[r_idx] * c_half)
                if r_idx == 1 and eff != 0:
                    nz_B3 += 1
                elif r_idx == 2 and eff != 0:
                    nz_B5 += 1
                elif r_idx == 4 and eff != 0:
                    nz_B9 += 1
                elif r_idx == 3:
                    # Store (c_int, c_half) or effective B_{p-7} coeff for rank & W_7 injection:
                    M_B7_frac[i][j] = (c_int, c_half)
                    row7_qq.append(QQ(eff.numerator, eff.denominator))
        m7_qq.append(row7_qq)

    r7 = len(DomainMatrix(m7_qq, (n, n), QQ).rref()[1])

    # Fast exact mpmath assembly via cached base_mp (avoids huge rational LCM across n rows!):
    needed_r = set((Fraction(ur), rr) for ud in U_rows for (ur, rr) in ud.keys())
    needed_c = set((Fraction(vc), sc) for cd in cols for (vc, sc) in cd.keys())
    base_mp = {}
    for (ur, rr) in needed_r:
        for (vc, sc) in needed_c:
            f_val = eval_EO_34_exact(ur, rr, vc, sc)
            base_mp[(ur, rr, vc, sc)] = mp.mpf(f_val.numerator) / mp.mpf(f_val.denominator)

    K_mp = mp.matrix(n, n)
    for i, ud in enumerate(U_rows):
        u_mp = [((Fraction(ur), rr), mp.mpf(vu.numerator) / mp.mpf(vu.denominator)) for (ur, rr), vu in ud.items() if vu != 0]
        for j, cd in enumerate(cols):
            acc = mp.mpf(0)
            for (ur, rr), w_u in u_mp:
                for (vc, sc), vc_v in cd.items():
                    if vc_v != 0:
                        w_c = mp.mpf(vc_v.numerator) / mp.mpf(vc_v.denominator)
                        acc += w_u * w_c * base_mp[(ur, rr, Fraction(vc), sc)]
            K_mp[i, j] = acc

    det_mp = mp.det(K_mp)
    if det_mp == 0 or abs(det_mp) < mp.mpf("1e-235"):
        P_CERT = 1000003
        A_ct = [[0] * n for _ in range(n)]
        base_ct = {k: ((eval_EO_34_exact(*k).numerator % P_CERT) * pow(eval_EO_34_exact(*k).denominator % P_CERT, -1, P_CERT)) % P_CERT for k in base_mp.keys()}
        for i, ud in enumerate(U_rows):
            u_ct = [((Fraction(ur), rr), ((vu.numerator % P_CERT) * pow(vu.denominator % P_CERT, -1, P_CERT)) % P_CERT) for (ur, rr), vu in ud.items() if vu != 0]
            for j, cd in enumerate(cols):
                acc_c = 0
                for (ur, rr), wu in u_ct:
                    for (vc, sc), vcv in cd.items():
                        if vcv != 0:
                            wc = ((vcv.numerator % P_CERT) * pow(vcv.denominator % P_CERT, -1, P_CERT)) % P_CERT
                            acc_c = (acc_c + (wu * wc % P_CERT) * base_ct[(ur, rr, Fraction(vc), sc)]) % P_CERT
                A_ct[i][j] = acc_c
        rk_ct = 0
        for col_i in range(n):
            piv = -1
            for r_i in range(rk_ct, n):
                if A_ct[r_i][col_i] != 0:
                    piv = r_i; break
            if piv == -1:
                continue
            A_ct[rk_ct], A_ct[piv] = A_ct[piv], A_ct[rk_ct]
            inv_pv = pow(A_ct[rk_ct][col_i], -1, P_CERT)
            for r_i in range(rk_ct + 1, n):
                if A_ct[r_i][col_i] != 0:
                    mf = (A_ct[r_i][col_i] * inv_pv) % P_CERT
                    for c_j in range(col_i, n):
                        A_ct[r_i][c_j] = (A_ct[r_i][c_j] - mf * A_ct[rk_ct][c_j]) % P_CERT
            rk_ct += 1
        if rk_ct < n:
            print(f"  {tag:42s} | n={n:2d} | SINGULAR (mod {P_CERT} rank {rk_ct} < {n})!", flush=True)
            return {"tag": tag, "n": n, "status": "SINGULAR"}
        if det_mp == 0:
            mp.mp.dps = 500
            # Re-evaluate at 500 dps if extreme decay < 1e-240!
            K_mp500 = mp.matrix(n, n)
            b500 = {k: mp.mpf(eval_EO_34_exact(*k).numerator) / mp.mpf(eval_EO_34_exact(*k).denominator) for k in base_mp.keys()}
            for i, ud in enumerate(U_rows):
                for j, cd in enumerate(cols):
                    K_mp500[i, j] = sum((mp.mpf(vu.numerator)/mp.mpf(vu.denominator)) * (mp.mpf(vcv.numerator)/mp.mpf(vcv.denominator)) * b500[(Fraction(ur), rr, Fraction(vc), sc)]
                                        for (ur, rr), vu in ud.items() if vu != 0 for (vc, sc), vcv in cd.items() if vcv != 0)
            det_mp = mp.det(K_mp500)
            mp.mp.dps = 130

    c_inf = float(mp.log(abs(det_mp)) / nn)
    c_inf_hadamard = hadamard_and_block_cauchy_bound(K_mp, n)
    assert c_inf <= c_inf_hadamard + 1e-9

    # Optional exact DomainMatrix(QQ).det() cross-check at small/medium n:
    det_qq_den_rate = None
    v67_exact = None
    if verify_qq_det or n <= 16:
        K_frac = build_exact_K_matrix(U_rows, cols)
        dm_q = DomainMatrix([[QQ(f.numerator, f.denominator) for f in row] for row in K_frac], (n, n), QQ)
        dq = dm_q.det()
        assert dq != QQ.zero
        num_i = abs(int(dq.numerator))
        den_i = abs(int(dq.denominator))
        det_qq_den_rate = float(mp.log(mp.mpf(den_i)) / nn)
        c_inf_qq = float(mp.log(mp.mpf(num_i) / mp.mpf(den_i)) / nn)
        assert abs(c_inf - c_inf_qq) < 1e-10
        v67_exact = vp_int(num_i, 67) if num_i % 67 == 0 else (-vp_int(den_i, 67) if den_i % 67 == 0 else 0)
    else:
        dq = None

    # Direct mod p^M assembly engine (supports both integer and half-integer poles, 50x faster than giant Fraction LCM!):
    all_wk = set()
    for (ur, rr) in needed_r:
        for (vc, sc) in needed_c:
            for wk, _ in pf_rational_EO(ur, rr, vc, sc):
                all_wk.add(wk)

    def fast_dual_snf_both_p(p: int, also_w7: bool = False):
        max_k = 14
        max_c_den = 0
        max_c_num = 0
        for ud in U_rows:
            for _, vu in ud.items():
                if vu != 0:
                    max_c_den = max(max_c_den, vp_int(vu.denominator, p))
                    max_c_num = max(max_c_num, vp_int(vu.numerator, p))
        for cd in cols:
            for _, vc in cd.items():
                if vc != 0:
                    max_c_den = max(max_c_den, vp_int(vc.denominator, p))
                    max_c_num = max(max_c_num, vp_int(vc.numerator, p))

        S1 = max_k * (int(math.log(max_p_collide + 12, p)) + 2) + 6
        S2 = max_k * (int(math.log(4 * max_pole_val + 12, p)) + 2) + 14
        S3 = max_c_den + 6
        S4 = max_c_den + 6
        shift = S1 + S2 + S3 + S4
        M = shift + (n // 2 + 2) * max_c_num + 120
        MOD = p ** M

        def f2pM(f: Fraction, extra_s: int) -> int:
            if f == 0:
                return 0
            vn = vp_int(f.numerator, p)
            vd = vp_int(f.denominator, p)
            e = extra_s + vn - vd
            assert e >= 0, f"Neg shift e={e} at p={p}, f={f}"
            nu = (f.numerator // (p ** vn)) % MOD
            du = (f.denominator // (p ** vd)) % MOD
            return (nu * pow(du, -1, MOD) % MOD) * (p ** e) % MOD

        lam_pM = {wk: f2pM(lambda_34_dual_O(wk[0], wk[1]), S1) for wk in all_wk}
        base_pM = {}
        for (ur, rr) in needed_r:
            for (vc, sc) in needed_c:
                acc = 0
                for wk, val in pf_rational_EO(ur, rr, vc, sc):
                    acc += f2pM(val, S2) * lam_pM[wk]
                base_pM[(ur, rr, vc, sc)] = acc % MOD

        u_pM = [[((Fraction(ur), rr), f2pM(vu, S3)) for (ur, rr), vu in ud.items() if vu != 0] for ud in U_rows]
        c_pM = [[((Fraction(vc), sc), f2pM(vc_v, S4)) for (vc, sc), vc_v in cd.items() if vc_v != 0] for cd in cols]

        # Step 1 of 2-step matmul: T_mat[kr][j] = sum_{(kc, wc)} base_pM[(kr, kc)] * wc % MOD
        T_mat = {}
        for kr in needed_r:
            t_row = [0] * n
            for j in range(n):
                cj = c_pM[j]
                if len(cj) == 1:
                    kc, wc = cj[0]
                    t_row[j] = (base_pM[(kr[0], kr[1], kc[0], kc[1])] * wc) % MOD
                else:
                    s_c = 0
                    for kc, wc in cj:
                        s_c += base_pM[(kr[0], kr[1], kc[0], kc[1])] * wc
                    t_row[j] = s_c % MOD
            T_mat[kr] = t_row

        # Step 2 of 2-step matmul with deferred modulo:
        A_base = [[0] * n for _ in range(n)]
        for i in range(n):
            ri = A_base[i]
            ui = u_pM[i]
            for j in range(n):
                s_r = 0
                for kr, wu in ui:
                    s_r += wu * T_mat[kr][j]
                ri[j] = s_r % MOD

        cc_cost = 0
        cr_cost = 0
        for j in range(n):
            vmin = 0
            for i in range(n):
                val = A_base[i][j]
                if val != 0:
                    v = vp_int(val, p) - shift
                    if v < vmin:
                        vmin = v
            cc_cost += (-vmin)
        for i in range(n):
            vmin = 0
            for j in range(n):
                val = A_base[i][j]
                if val != 0:
                    v = vp_int(val, p) - shift
                    if v < vmin:
                        vmin = v
            cr_cost += (-vmin)

        def run_snf(A_in):
            A = [row[:] for row in A_in]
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
            return pos, neg

        pos_r, neg_r = run_snf(A_base)
        pos_w = 0
        if also_w7:
            A_w7 = [row[:] for row in A_base]
            h7_34 = sum(pow(t, -7, p) for t in range(1, p) if p / 4 < t < p / 3) % p
            h7_46 = sum(pow(t, -7, p) for t in range(1, p) if p / 6 < t < p / 4) % p if has_half else 0
            for i in range(n):
                for j in range(n):
                    c_int, c_half = M_B7_frac[i][j]
                    if c_int != 0 or c_half != 0:
                        ex_f = 2 * h7_34 * c_int - 2 * h7_46 * c_half
                        if ex_f != 0:
                            A_w7[i][j] = (A_w7[i][j] + f2pM(ex_f, shift)) % MOD
            pos_w, _ = run_snf(A_w7)
        return pos_r, neg_r, pos_w, cc_cost, cr_cost

    e_snf_s = 0.0
    s_col = 0.0
    s_row = 0.0
    s_min = 0.0
    a_ov_w7_s = 0.0
    a_ov_real_s = 0.0
    pole_unroll_bound = int(math.ceil(max_pole_val)) if not has_half else int(math.ceil(2 * max_pole_val))

    for p in sp.primerange(2, max_p_collide + 1):
        lp = math.log(p)
        need_w7 = p > max(pole_unroll_bound, 9)
        pos_real, neg_real, pos_w7, cc_cost, cr_cost = fast_dual_snf_both_p(p, also_w7=need_w7)
        if dq is not None:
            num_i = abs(int(dq.numerator))
            den_i = abs(int(dq.denominator))
            vp_dq = (vp_int(num_i, p) if num_i % p == 0 else 0) - (vp_int(den_i, p) if den_i % p == 0 else 0)
            assert pos_real - neg_real == vp_dq, f"SNF mismatch at p={p}: {pos_real}-{neg_real} != {vp_dq}"
        e_snf_s += neg_real * lp
        s_col += cc_cost * lp
        s_row += cr_cost * lp
        s_min += min(cc_cost, cr_cost) * lp

        if need_w7:
            a_ov_real_s += pos_real * lp
            a_ov_w7_s += pos_w7 * lp

    e_cons_col = s_col / nn
    e_cons_row = s_row / nn
    e_cons_min = s_min / nn

    # Zone I (collision-free primes p > max_p_collide up to 12*n):
    # Note: if nz_q2 == 0 and nz_B3 == 0 and nz_B5 == 0 and nz_B9 == 0, then for p in W_7, rank_p(K) <= |S_p|!
    # If nz_q2 > 0 (uneliminated q_p(2)), rank_p(K) <= |S_p| + rank(M_{q2})! Let's account strictly honestly!
    rk_leak = 0
    if nz_q2 > 0 or nz_B3 > 0 or nz_B5 > 0 or nz_B9 > 0:
        # Compute exact generic leak rank if any obstacle is non-zero!
        leak_qq = []
        for i, ud in enumerate(U_rows):
            r_l = []
            for j, cd in enumerate(cols):
                # generic random prime combination of obstacles
                c1_i = sum((vu * vc * ck_rational(Fraction(ur), rr, Fraction(vc_p), sc, 1, "int")
                            for (ur, rr), vu in ud.items() for (vc_p, sc), vc in cd.items()), Fraction(0, 1)) if has_half else Fraction(0, 1)
                c3_a = sum((vu * vc * ck_rational(Fraction(ur), rr, Fraction(vc_p), sc, 3, "all")
                            for (ur, rr), vu in ud.items() for (vc_p, sc), vc in cd.items()), Fraction(0, 1))
                c5_a = sum((vu * vc * ck_rational(Fraction(ur), rr, Fraction(vc_p), sc, 5, "all")
                            for (ur, rr), vu in ud.items() for (vc_p, sc), vc in cd.items()), Fraction(0, 1))
                c9_a = sum((vu * vc * ck_rational(Fraction(ur), rr, Fraction(vc_p), sc, 9, "all")
                            for (ur, rr), vu in ud.items() for (vc_p, sc), vc in cd.items()), Fraction(0, 1))
                comb = 101 * c1_i + 103 * c3_a + 107 * c5_a + 109 * c9_a
                r_l.append(QQ(comb.numerator, comb.denominator))
            leak_qq.append(r_l)
        rk_leak = len(DomainMatrix(leak_qq, (n, n), QQ).rref()[1])

    a_z1_w7_s = 0.0
    a_z1_triv_s = 0.0
    for p in sp.primerange(max_p_collide + 1, 12 * n + 15):
        sp_cnt = (p - 1) // 3 - (p // 4)
        eff_rk_w7 = sp_cnt + rk_leak
        if n > eff_rk_w7:
            a_z1_w7_s += (n - eff_rk_w7) * math.log(p)
        if n > eff_rk_w7 + r7:
            a_z1_triv_s += (n - eff_rk_w7 - r7) * math.log(p)

    e_snf = e_snf_s / nn
    a_w7 = (a_z1_w7_s + a_ov_w7_s) / nn
    a_triv = (a_z1_triv_s + a_ov_real_s) / nn
    delta_a_excl = a_w7 - a_triv
    surp_snf = a_w7 - e_snf - c_inf
    surp_cons = a_w7 - e_cons_min - c_inf
    # Budget completion ratio eta: (A_W7 + max(0, -C_inf)) / (E_SNF + max(0, C_inf))
    num_eta = a_w7 + max(0.0, -c_inf)
    den_eta = e_snf + max(0.0, c_inf)
    eta_pct = 100.0 * num_eta / den_eta if den_eta > 0 else 0.0

    rec = {
        "status": "OK",
        "tag": tag,
        "n": n,
        "max_pole": max_pole_val,
        "X_max": round(max_pole_val / float(n), 4),
        "p_collide_thresh": max_p_collide,
        "rank_C7": r7,
        "r7_over_n": round(r7 / float(n), 4),
        "rk_leak": rk_leak,
        "nz_obstacles": {"q2": nz_q2, "B3": nz_B3, "B5": nz_B5, "B9": nz_B9},
        "A_W7_SNF": round(a_w7, 4),
        "A_triv": round(a_triv, 4),
        "Delta_A_W7_excl": round(delta_a_excl, 4),
        "E_cons_col": round(e_cons_col, 4),
        "E_cons_row": round(e_cons_row, 4),
        "E_cons_min": round(e_cons_min, 4),
        "E_SNF": round(e_snf, 4),
        "SNF_tax_saved_vs_cons": round(e_cons_min - e_snf, 4),
        "det_den_rate": round(det_qq_den_rate, 4) if det_qq_den_rate is not None else None,
        "C_inf": round(c_inf, 4),
        "C_inf_Hadamard_ub": round(c_inf_hadamard, 4),
        "Surplus_cons": round(surp_cons, 4),
        "Surplus_SNF": round(surp_snf, 4),
        "eta_SNF_pct": round(eta_pct, 2),
        "v67_exact": v67_exact,
        "time_s": round(time.time() - t0, 2),
    }
    print(
        f"  {tag:42s} | n={n:2d}, Xm={rec['X_max']:.3f}, r7={rec['r7_over_n']:.2f}, lk={rk_leak} | "
        f"A_W7={a_w7:.4f} (excl={delta_a_excl:.4f}) | E_cons={e_cons_min:.4f} -> E_SNF={e_snf:.4f} (save {e_cons_min-e_snf:+.4f}) | "
        f"C_inf={c_inf:+.4f} (<={c_inf_hadamard:+.2f}) | Surp={surp_snf:+.4f} (eta={eta_pct:.1f}%) [{rec['time_s']}s]",
        flush=True,
    )
    return rec


# ============================================================================
# 3. Kernel Builders for Task 25.1
# ============================================================================
def elim_C5_C3_unimodular_on_V12(raw_rows, m_col: int, kill_C5: bool = True, kill_C3: bool = True):
    """
    Given col basis V = {O_{b,1}, O_{b,2}}_{1 <= b <= m_col} (n = 2*m_col),
    apply exact unimodular involution elimination using L2 = {E_{b,3}, E_{b,4}}_{1..m_col}
    and L1 = {E_{b,1}, E_{b,2}}_{1..m_col}.
    """
    cols_tuples = [(Fraction(b, 1), s) for b in range(1, m_col + 1) for s in (1, 2)]
    n = 2 * m_col
    L2 = [(Fraction(b, 1), ro) for b in range(1, m_col + 1) for ro in (3, 4)]
    L1 = [(Fraction(b, 1), ro) for b in range(1, m_col + 1) for ro in (1, 2)]
    perm_idx = []
    for i in range(m_col):
        perm_idx.extend([2 * i + 1, 2 * i])

    U_rows = [dict(ud) for ud in raw_rows]
    stages = []
    if kill_C5:
        stages.append((5, L2))
    if kill_C3:
        stages.append((3, L1))

    for k_odd, L_ell in stages:
        next_rows = []
        for ud in U_rows:
            c_vec = [Fraction(0, 1)] * n
            for (ar, rr), val in ud.items():
                af = Fraction(ar)
                for j, (bc, sc) in enumerate(cols_tuples):
                    cv = ck_rational(af, rr, bc, sc, k_odd, "all")
                    if cv != 0:
                        c_vec[j] += val * cv
            u_next = dict(ud)
            for idx_L, key_L in enumerate(L_ell):
                w_L = c_vec[perm_idx[idx_L]]
                if w_L != 0:
                    u_next[key_L] = u_next.get(key_L, Fraction(0, 1)) - w_L
                    if u_next[key_L] == 0:
                        del u_next[key_L]
            next_rows.append(u_next)
        U_rows = next_rows
    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols


def make_variant_1C_general(m1_dbl: int, m2_sng5: int, m3_col1: int, outer_ord: int = 2):
    """
    3D-mixed generalized Variant 1C on {3,4} for B_{p-7}:
    - [1 .. m1_dbl]: cols {O_1, O_2}, core rows {E_5, E_6}
    - [m1_dbl+1 .. m2_sng5]: cols {O_1, O_2}, core row {E_5} (NO order 6!)
    - [m2_sng5+1 .. m3_col1]: single col {O_1} (or {O_2}), aux L2={E_4}, L1={E_2}, free row {E_1}
    - Disjoint outer poles c > m3_col1 (NO columns!): {E_{c, 1}, ..., E_{c, outer_ord}}!
      * Note: when outer_ord in {3, 4}, E_{c, 3} and E_{c, 4} at c != b have C_5 == C_7 == C_9 == 0
        on V (since max(4, 2) = 4 < 5!), and only need L1 to kill C_3!!
    """
    assert 0 <= m1_dbl <= m2_sng5 <= m3_col1
    cols_tuples = (
        [(Fraction(b, 1), s) for b in range(1, m2_sng5 + 1) for s in (1, 2)]
        + [(Fraction(b, 1), 1) for b in range(m2_sng5 + 1, m3_col1 + 1)]
    )
    n = len(cols_tuples)
    L2 = (
        [(Fraction(b, 1), ro) for b in range(1, m2_sng5 + 1) for ro in (3, 4)]
        + [(Fraction(b, 1), 4) for b in range(m2_sng5 + 1, m3_col1 + 1)]
    )
    L1 = (
        [(Fraction(b, 1), ro) for b in range(1, m2_sng5 + 1) for ro in (1, 2)]
        + [(Fraction(b, 1), 2) for b in range(m2_sng5 + 1, m3_col1 + 1)]
    )
    perm_idx = []
    for i in range(m2_sng5):
        perm_idx.extend([2 * i + 1, 2 * i])
    for idx in range(2 * m2_sng5, n):
        perm_idx.append(idx)

    raw_rows = []
    for a in range(1, m1_dbl + 1):
        raw_rows.append({(Fraction(a, 1), 5): Fraction(1, 1)})
        raw_rows.append({(Fraction(a, 1), 6): Fraction(1, 1)})
    for a in range(m1_dbl + 1, m2_sng5 + 1):
        raw_rows.append({(Fraction(a, 1), 5): Fraction(1, 1)})
    for b in range(m2_sng5 + 1, m3_col1 + 1):
        raw_rows.append({(Fraction(b, 1), 1): Fraction(1, 1)})

    rem = n - len(raw_rows)
    assert rem >= 0 and rem % outer_ord == 0
    for c in range(m3_col1 + 1, m3_col1 + rem // outer_ord + 1):
        for ro in range(1, outer_ord + 1):
            raw_rows.append({(Fraction(c, 1), ro): Fraction(1, 1)})

    # Apply unimodular cascade (L2 kills C_5, L1 kills C_3):
    U_rows = []
    for ud in raw_rows:
        u_cur = dict(ud)
        for k_odd, L_ell in [(5, L2), (3, L1)]:
            c_vec = [Fraction(0, 1)] * n
            for (ar, rr), val in u_cur.items():
                for j, (bc, sc) in enumerate(cols_tuples):
                    cv = ck_rational(ar, rr, bc, sc, k_odd, "all")
                    if cv != 0:
                        c_vec[j] += val * cv
            for idx_L, key_L in enumerate(L_ell):
                w_L = c_vec[perm_idx[idx_L]]
                if w_L != 0:
                    u_cur[key_L] = u_cur.get(key_L, Fraction(0, 1)) - w_L
                    if u_cur[key_L] == 0:
                        del u_cur[key_L]
        U_rows.append(u_cur)

    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols


def make_newton_diff_packet(start_pole: int, d_diff: int, ord_r: int) -> dict:
    """
    Newton / Falling-factorial finite difference packet:
    Delta_a^d E_{a, ord_r}(t) = sum_{l=0}^d (-1)^{d-l} binom(d, l) E_{a+l, ord_r}(t).
    """
    pkt = {}
    for l in range(d_diff + 1):
        w = ((-1) ** (d_diff - l)) * math.comb(d_diff, l)
        pkt[(Fraction(start_pole + l, 1), ord_r)] = Fraction(w, 1)
    return pkt


def make_omap_odd_moment_packet(start_pole: int, d_moments: int) -> dict:
    """
    Primitive integer Odd-Moment-Annihilating Packet (OMAP) on {a, a+1, ..., a+d}:
    sum_{l=0}^d w_l E_{a+l, 1}(t) such that sum_{l=0}^d w_l (a+l)^{2j-1} = 0 for j = 1, ..., d!
    Achieves O(t^{-(2d+2)}) decay at infinity using ONLY 1st-order poles!
    """
    poles = [start_pole + l for l in range(d_moments + 1)]
    if d_moments == 0:
        return {(Fraction(start_pole, 1), 1): Fraction(1, 1)}
    mat = []
    for j in range(1, d_moments + 1):
        pwr = 2 * j - 1
        mat.append([QQ(x ** pwr, 1) for x in poles])
    dm = DomainMatrix(mat, (d_moments, d_moments + 1), QQ)
    # Nullspace of d x (d+1) matrix has dimension 1:
    # Compute exact cofactor vector via determinants of minors!
    weights = []
    for col_skip in range(d_moments + 1):
        sub = [[mat[r][c] for c in range(d_moments + 1) if c != col_skip] for r in range(d_moments)]
        det_sub = DomainMatrix(sub, (d_moments, d_moments), QQ).det()
        w_int = ((-1) ** col_skip) * int(det_sub.numerator)
        weights.append(w_int)
    g = 0
    for w in weights:
        g = math.gcd(g, abs(w))
    if g > 1:
        weights = [w // g for w in weights]
    return {(Fraction(poles[l], 1), 1): Fraction(weights[l], 1) for l in range(d_moments + 1) if weights[l] != 0}


def make_1C_packet_kernel(m_col: int, m1_dbl: int = 0, core_diff_d: int = 0, core_ord: int = 5,
                          outer_mode: str = "newton", outer_diff_d: int = 2, col_diff_d: int = 0):
    """
    Packet-enhanced Variant 1C for Task 25.1(a):
    - Core rows: Delta_a^{core_diff_d} E_{a, core_ord}(t) for a = 1..m_col (plus order 6 on 1..m1_dbl)
      Wait: if core_diff_d > 0, core poles reach m_col + core_diff_d; if <= m_col we keep within m_col or extend cols/outer cleanly!
      To avoid accidental overlap between extended core poles (m_col+1 .. m_col+core_diff_d) and outer poles:
      Notice any pole c > m_col has NO column in V, so E_{c, core_ord} on V has C_7 == 0 (since s <= 2 < 7 and core_ord <= 5 < 7)!
      Wait: E_{c, 5} on V={O_{b,1..2}} (b <= m_col < c) HAS non-zero C_5 (since r=5 >= 5), which L2={E_{b,3..4}}_{b<=m_col} ALSO kills unimodularly!
    - Outer rows (rem = m_col - m1_dbl rows, at poles starting after max(m_col, m_col + core_diff_d)):
      * outer_mode == 'newton': Delta_c^{outer_diff_d} E_{c, 1}(t) (1st-order continuous poles ONLY!)
      * outer_mode == 'omap':   OMAP_c^{(outer_diff_d)} E_{c, 1}(t) (1st-order poles with O(t^{-(2d+2)}) decay!)
      * outer_mode == 'newton_E12': half E1 packets, half E2 packets (keeps smaller X_max!)
    """
    raw_rows = []
    for a in range(1, m1_dbl + 1):
        raw_rows.append(make_newton_diff_packet(a, core_diff_d, core_ord))
        raw_rows.append(make_newton_diff_packet(a, core_diff_d, core_ord + 1))
    for a in range(m1_dbl + 1, m_col + 1):
        raw_rows.append(make_newton_diff_packet(a, core_diff_d, core_ord))

    rem = 2 * m_col - len(raw_rows)
    c_start = m_col + core_diff_d + 1
    if outer_mode == "newton":
        for idx in range(rem):
            raw_rows.append(make_newton_diff_packet(c_start + idx, outer_diff_d, 1))
    elif outer_mode == "omap":
        for idx in range(rem):
            raw_rows.append(make_omap_odd_moment_packet(c_start + idx, outer_diff_d))
    elif outer_mode == "newton_E12":
        assert rem % 2 == 0
        for idx in range(rem // 2):
            raw_rows.append(make_newton_diff_packet(c_start + idx, outer_diff_d, 1))
            raw_rows.append(make_newton_diff_packet(c_start + idx, outer_diff_d, 2))
    else:
        raise ValueError(outer_mode)

    U_rows, cols = elim_C5_C3_unimodular_on_V12(raw_rows, m_col, kill_C5=True, kill_C3=True)

    if col_diff_d > 0:
        # Bilateral packet: replace V = {O_{b,1}, O_{b,2}}_{1..m_col} by difference packets in {1..m_col+col_diff_d}?
        # Wait: if cols change to span poles up to m_col + col_diff_d, we must eliminate (C_5, C_3) on the NEW cols!
        m_amb = m_col + col_diff_d
        # First eliminate on full ambient V_amb of size 2*m_amb, then restrict cols to 2*m_col difference packets!
        U_amb, _ = elim_C5_C3_unimodular_on_V12(raw_rows, m_amb, kill_C5=True, kill_C3=True)
        # Caution: ensure outer c_start > m_amb! Let's rebuild with c_start = m_amb + core_diff_d + 1:
        raw_rows2 = raw_rows[: m_col + m1_dbl]
        c_st2 = max(m_amb, m_col + core_diff_d) + 1
        for idx in range(rem // 2):
            raw_rows2.append(make_newton_diff_packet(c_st2 + idx, outer_diff_d, 1))
            raw_rows2.append(make_newton_diff_packet(c_st2 + idx, outer_diff_d, 2))
        U_rows, _ = elim_C5_C3_unimodular_on_V12(raw_rows2, m_amb, kill_C5=True, kill_C3=True)
        new_cols = []
        for b in range(1, m_col + 1):
            for s in (1, 2):
                cpkt = {}
                for l in range(col_diff_d + 1):
                    w = ((-1) ** (col_diff_d - l)) * math.comb(col_diff_d, l)
                    cpkt[(Fraction(b + l, 1), s)] = Fraction(w, 1)
                new_cols.append(cpkt)
        cols = new_cols

    return U_rows, cols


def make_shifted_order43_packet_kernel(m: int, use_diff_row: bool = True):
    """
    Balanced order-4 row packet x order-3 col basis (4 + 3 = 7 -> C_7 != 0, 4 + 3 < 9 -> C_9 == 0, MAX ROW ORDER = 4!):
    - Cols: V = {O_{b, 1}, O_{b, 2}, O_{b, 3}}_{1 <= b <= m} (dim n = 3*m)
    - Low pool to kill (C_3, C_5) (size 6*m):
      L = {E_{a, 1..4}}_{1 <= a <= m} U {E_{c, 1}, E_{c, 3}}_{m+1 <= c <= 2m}
      (Notice: E_{a,2..4} kills C_5 anti-diagonally unimodularly; Wait - if E_{a,4} is in L, then high_rows must use poles > m or
       Wait: E_{c,4} at c in m+1..2m has c != b so C_7(E_{c,4} O_{b,3}) = 0! To get C_7 != 0 from 4+3=7, row pole MUST overlap b in 1..m!)
      Aha! Let's check: in {1..m}, if high row is Delta_a^1 E_{a, 4} = E_{a+1, 4} - E_{a, 4} (or E_{a, 5} - E_{a+1, 5}),
      can L avoid E_{a, 4} on some poles? Wait: on O_{b, 1}, ONLY order >= 4 even functions have C_5(E_{u,r} O_{b,1}) != 0:
      specifically C_5(E_{b,4} O_{b,1}) = 1, while for c != b, C_5(E_{c,4} O_{b,1}) = 0 (since max(4,1)=4<5)!!
      PROFOUND IDENTITY: On O_{b,1}, NO order <= 4 function at ANY c != b can produce C_5! ONLY E_{b,4} (or E_{u,5}) produces C_5 on O_{b,1}!
      Therefore, if all row orders are <= 4, E_{b,4} is 100% consumed to kill C_5 on O_{b,1} (or O_{b,1} must be excluded from V)!
      What if V only uses {O_{b, 2}, O_{b, 3}} (NO O_{b,1}!! dim n = 2*m)?
      LET'S CHECK THIS!! If V = {O_{b, 2}, O_{b, 3}}_{1 <= b <= m} (n = 2*m):
      - On V = {O_{b,2}, O_{b,3}}, what is M_{C_5} of L2 = {E_{b, 2}, E_{b, 3}}_{1 <= b <= m}?!
        (2, 2)->4<5: 0; (2, 3)->5: +1; (3, 2)->5: +1; (3, 3)->6 (max(3,3)=3<5!): 0!!
        IT IS UNIMODULAR ANTI-DIAGONAL I_m (x) [[0,1],[1,0]] USING ONLY {E_{b,2}, E_{b,3}}!! E_{b,4} IS COMPLETELY FREE!!
      - Then to kill C_3 on V = {O_{b,2}, O_{b,3}} (2*m constraints):
        We have {E_{b, 1}}_{1..m} (m rows) + {E_{c, 1}}_{m+1..2m} (m rows, pure 1st-order Cauchy!) -> total 2*m rows of order <= 1!!
      - And our 2*m MAIN ROWS are {E_{a, 4}} (or Delta_a^d E_{a, 4}!!) + {E_{c, 2}} (or 2*m rows of E_{a,4} and E_{a,5}) with MAX ROW ORDER ONLY 4!!
    """
    cols_tuples = [(Fraction(b, 1), s) for b in range(1, m + 1) for s in (2, 3)]
    n = 2 * m
    # Low pool (4m rows) to kill (C_5, C_3) on V = {O_{b,2}, O_{b,3}}_{1..m}:
    # C_5 pool: {E_{b,2}, E_{b,3}}_{1..m} (unimodular!)
    # C_3 pool: {E_{b,1}}_{1..m} U {E_{c,1}}_{m+1..2m} (1st-order Cauchy!)
    low_pool = (
        [(Fraction(b, 1), 2) for b in range(1, m + 1)]
        + [(Fraction(b, 1), 3) for b in range(1, m + 1)]
        + [(Fraction(b, 1), 1) for b in range(1, 2 * m + 1)]
    )
    assert len(low_pool) == 4 * m

    # High rows (2m rows, MAX ORDER = 4!):
    # m rows of E_{a, 4} (or Delta_a^1 E_{a, 4}) on 1..m (4 + 3 = 7 -> rank(C_7) = m = 0.50*n, 4 + 3 < 9 -> C_9 == 0!)
    # + m rows of low-order outer {E_{c, 2}}_{m+1..2m} (2 + 3 = 5, max(2,3)=3 < 5 -> C_5 == 0, only C_3 eliminated via 1st-order Cauchy!)
    raw_high = []
    for a in range(1, m + 1):
        if use_diff_row and a < m:
            raw_high.append({(Fraction(a + 1, 1), 4): Fraction(1, 1), (Fraction(a, 1), 4): Fraction(-1, 1)})
        else:
            raw_high.append({(Fraction(a, 1), 4): Fraction(1, 1)})
    for c in range(m + 1, 2 * m + 1):
        raw_high.append({(Fraction(c, 1), 2): Fraction(1, 1)})

    # Solve exact rational left nullspace: U = raw_high - M_high * M_low^{-1} * low_pool
    def build_c35_dm(r_list):
        rows_qq = []
        for rd in r_list:
            d = {rd: Fraction(1, 1)} if isinstance(rd, tuple) else rd
            vec = []
            for k_odd in (3, 5):
                for (bc, sc) in cols_tuples:
                    val = sum((w * ck_rational(ur, rr, bc, sc, k_odd, "all") for (ur, rr), w in d.items()), Fraction(0, 1))
                    vec.append(QQ(val.numerator, val.denominator))
            rows_qq.append(vec)
        return DomainMatrix(rows_qq, (len(r_list), 2 * n), QQ)

    M_low = build_c35_dm(low_pool)
    assert M_low.det() != QQ.zero
    M_high = build_c35_dm(raw_high)
    Phi = -(M_high * M_low.inv())

    U_rows = []
    for i in range(n):
        ud = dict(raw_high[i])
        for k_idx, lp_key in enumerate(low_pool):
            q_val = Phi[i, k_idx].element
            if q_val != QQ.zero:
                f_val = Fraction(int(q_val.numerator), int(q_val.denominator))
                ud[lp_key] = ud.get(lp_key, Fraction(0, 1)) + f_val
                if ud[lp_key] == 0:
                    del ud[lp_key]
        U_rows.append(ud)
    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols


def make_1C_half_int_pure(m_col: int, m1_dbl: int = 0):
    """
    Pure Half-Integer Variant 1C (poles u = a - 1/2 in (1/2)Z):
    - Cols V = {O_{b-1/2, 1}, O_{b-1/2, 2}}_{1 <= b <= m_col}
    - Core {E_{a-1/2, 5}} (unimodularly killing C_5^{half}, C_3^{half}) + disjoint outer {E_{c-1/2, 1}, E_{c-1/2, 2}}!
    """
    cols_tuples = [(Fraction(2 * b - 1, 2), s) for b in range(1, m_col + 1) for s in (1, 2)]
    n = 2 * m_col
    L2 = [(Fraction(2 * b - 1, 2), ro) for b in range(1, m_col + 1) for ro in (3, 4)]
    L1 = [(Fraction(2 * b - 1, 2), ro) for b in range(1, m_col + 1) for ro in (1, 2)]
    perm_idx = []
    for i in range(m_col):
        perm_idx.extend([2 * i + 1, 2 * i])

    raw_rows = []
    for a in range(1, m1_dbl + 1):
        raw_rows.append({(Fraction(2 * a - 1, 2), 5): Fraction(1, 1)})
        raw_rows.append({(Fraction(2 * a - 1, 2), 6): Fraction(1, 1)})
    for a in range(m1_dbl + 1, m_col + 1):
        raw_rows.append({(Fraction(2 * a - 1, 2), 5): Fraction(1, 1)})
    rem = n - len(raw_rows)
    assert rem % 2 == 0
    for c in range(m_col + 1, m_col + rem // 2 + 1):
        raw_rows.append({(Fraction(2 * c - 1, 2), 1): Fraction(1, 1)})
        raw_rows.append({(Fraction(2 * c - 1, 2), 2): Fraction(1, 1)})

    U_rows = []
    for ud in raw_rows:
        u_cur = dict(ud)
        for k_odd, L_ell in [(5, L2), (3, L1)]:
            c_vec = [Fraction(0, 1)] * n
            for (ar, rr), val in u_cur.items():
                for j, (bc, sc) in enumerate(cols_tuples):
                    cv = ck_rational(ar, rr, bc, sc, k_odd, "half")
                    if cv != 0:
                        c_vec[j] += val * cv
            for idx_L, key_L in enumerate(L_ell):
                w_L = c_vec[perm_idx[idx_L]]
                if w_L != 0:
                    u_cur[key_L] = u_cur.get(key_L, Fraction(0, 1)) - w_L
                    if u_cur[key_L] == 0:
                        del u_cur[key_L]
        U_rows.append(u_cur)
    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols


def make_1C_dual_track_half_outer(m_col: int, kill_q2: bool = True):
    """
    Dual-Track Integer Core + Half-Integer Disjoint Outer Kernel for B_{p-7} (Task 25.1b):
    - Cols: pure integer V = {O_{b, 1}, O_{b, 2}}_{1 <= b <= m_col} (n = 2*m_col, col collision <= 4*m_col = 2*n!)
    - First m_col rows: integer core {E_{a, 5}^{elim}}_{1 <= a <= m_col} (unimodularly kills C_5, C_3, zero q_p(2)!)
    - Remaining m_col rows:
      * If kill_q2 == False: half-integer {E_{c-1/2, 1}, E_{c-1/2, 2}}_{1 <= c <= m_col/2} (collision <= 6*(m_col/2) = 3*m_col = 1.5*n < 2*n!
        Zero B_{p-3}, B_{p-5}, B_{p-9}, ONLY leaks rank m_col of q_p(2)!)
      * If kill_q2 == True: left nullspace of C_1^{int} inside {E_{c-1/2, 1}, E_{c-1/2, 2}}_{1 <= c <= 3*m_col/2}
        (3*m_col basis functions - 2*m_col C_1^{int} constraints = m_col clean rows with ZERO q_p(2), ZERO B_{p-3}, ZERO B_{p-5}, ZERO B_{p-9}!)
    """
    assert m_col % 2 == 0
    raw_core = [{(Fraction(a, 1), 5): Fraction(1, 1)} for a in range(1, m_col + 1)]
    U_core, cols = elim_C5_C3_unimodular_on_V12(raw_core, m_col, kill_C5=True, kill_C3=True)
    cols_tuples = [(Fraction(b, 1), s) for b in range(1, m_col + 1) for s in (1, 2)]

    if not kill_q2:
        U_half = []
        for c in range(1, m_col // 2 + 1):
            U_half.append({(Fraction(2 * c - 1, 2), 1): Fraction(1, 1)})
            U_half.append({(Fraction(2 * c - 1, 2), 2): Fraction(1, 1)})
        return U_core + U_half, cols
    else:
        m_half_amb = (3 * m_col) // 2
        cand_half = [(Fraction(2 * c - 1, 2), ro) for c in range(1, m_half_amb + 1) for ro in (1, 2)]
        # Build 3*m_col x 2*m_col matrix of C_1^{int}:
        # We want vectors w in QQ^{3*m_col} such that w^T M_{C_1} = 0 -> M_{C_1}^T w = 0!
        mat_T = []
        for (bc, sc) in cols_tuples:
            row_q = []
            for (uh, rh) in cand_half:
                c1 = ck_rational(uh, rh, bc, sc, 1, "int")
                row_q.append(QQ(c1.numerator, c1.denominator))
            mat_T.append(row_q)
        dm_T = DomainMatrix(mat_T, (2 * m_col, 3 * m_col), QQ)
        rref_dm, pivots = dm_T.rref()
        pivot_set = set(pivots)
        free_cols = [idx for idx in range(3 * m_col) if idx not in pivot_set]
        assert len(free_cols) >= m_col
        U_half = []
        for f_idx in free_cols[:m_col]:
            vec = {cand_half[f_idx]: Fraction(1, 1)}
            for r_i, p_col in enumerate(pivots):
                q_v = -rref_dm[r_i, f_idx].element
                if q_v != QQ.zero:
                    vec[cand_half[p_col]] = Fraction(int(q_v.numerator), int(q_v.denominator))
            # Clear common denominator of row to make primitive Z-combination of basis functions?
            # Wait: scaling a row by integer L increases |det|_inf by log L and increases pos_p by v_p(L),
            # keeping A_W - E_SNF - C_inf invariant (except if v_p(L) cancels negative SNF vs adds positive SNF!).
            # WAIT A SECOND! Let's think carefully about row scaling invariance in A_W - E_SNF - C_inf!
            # Suppose we multiply row i of K by an integer L (prime factors p <= 6*M).
            # At p | L: all entries of row i gain +v_p(L), so alpha_k -> alpha'_k >= alpha_k with sum(alpha'_k - alpha_k) = v_p(L).
            # If row i previously had negative valuation (pole!), multiplying by p REDUCES E_SNF by 1*log p AND INCREASES C_inf by 1*log p -> net E_SNF + C_inf UNCHANGED!
            # If p > max_p_collide (Zone I), multiplying by L with prime factor p > max_p_collide would increase C_inf without helping Zone I (where A_Z1 is capped at (n-|S_p|)), so NEVER multiply by primes > max_p_collide!
            # Clearing row denominator lcm (whose primes are ALL <= 3*m_col <= max_p_collide!) puts the linear combination in Z-span of {E_{u,r}}, avoiding artificial fractional coefficients!
            den_lcm = 1
            for fv in vec.values():
                den_lcm = math.lcm(den_lcm, fv.denominator)
            vec_int = {k: v * den_lcm for k, v in vec.items()}
            g_num = 0
            for fv in vec_int.values():
                g_num = math.gcd(g_num, abs(int(fv.numerator)))
            if g_num > 1:
                vec_int = {k: Fraction(int(v.numerator) // g_num, 1) for k, v in vec_int.items()}
            U_half.append(vec_int)
        return U_core + U_half, cols


def probe_asymptotic_1C_profile(p_probe: int, ord6_frac_num: int, ord6_frac_den: int, outer_ord: int, inject_W7: bool, max_n: int = 156):
    """
    Fast mod p^M SNF continuous-limit profile for Variant 1C down to deep multi-period folding!
    Uses exp17's ultra-fast modular builder adapted for Variant 1C!
    """
    from exp17_construct3_opt_and_1C import make_variant_1C_rows_cols, snf_general_step_pM

    # Unit step: m_col = ord6_frac_den * outer_ord * k_step so (m_col - m1_dbl) is divisible by outer_ord
    base_mc = math.lcm(ord6_frac_den, outer_ord)
    if ((base_mc - (base_mc * ord6_frac_num) // ord6_frac_den) % outer_ord) != 0:
        base_mc *= outer_ord
    n_unit = 2 * base_mc
    m1_unit = (base_mc * ord6_frac_num) // ord6_frac_den
    rem_unit = n_unit - (base_mc + m1_unit)
    mpole_unit = base_mc + rem_unit // outer_ord
    X_max = mpole_unit / float(n_unit)
    u_z1 = 4.0 * X_max
    A_z1 = ((12.0 - u_z1) ** 2) / 24.0

    k_max = max(2, max_n // n_unit)
    pts = [(u_z1, max(0.0, 1.0 - u_z1 / 12.0), 0.0)]
    for k in range(1, k_max + 1):
        mc = base_mc * k
        md = m1_unit * k
        n = 2 * mc
        u = p_probe / float(n)
        if u >= u_z1:
            continue
        U_r, C_c, _ = make_variant_1C_rows_cols(mc, md, outer_max_ord=outer_ord)
        pos, neg, _ = snf_general_step_pM(U_r, C_c, I_34_IVALS, I_34_JUMPS, p_probe, inject_W7=inject_W7)
        pts.append((u, pos / float(n), neg / float(n)))

    pts.sort(key=lambda x: x[0])
    us = np.array([x[0] for x in pts])
    gs = np.array([x[1] for x in pts])
    es = np.array([x[2] for x in pts])
    A_ov = float(trapz_fn(gs, us)) + 0.5 * us[0] * gs[0]
    E_samp = float(trapz_fn(es, us))
    e_plat = float(np.max(es))
    E_est = E_samp + us[0] * float(es[0])
    E_cons_plat = E_samp + us[0] * e_plat
    return {
        "p_probe": p_probe,
        "ord6_ratio": f"{ord6_frac_num}/{ord6_frac_den}",
        "outer_ord": outer_ord,
        "X_max": round(X_max, 4),
        "u_min": round(float(us[0]), 4),
        "n_max_tested": n_unit * k_max,
        "A_zone1": round(A_z1, 4),
        "A_ov": round(A_ov, 4),
        "A_tot_inf": round(A_z1 + A_ov, 4),
        "e_plat": round(e_plat, 4),
        "e_at_umin": round(float(es[0]), 4),
        "E_SNF_est_inf": round(E_est, 4),
        "E_SNF_plat_inf": round(E_cons_plat, 4),
        "A_minus_E_est_inf": round(A_z1 + A_ov - E_est, 4),
    }


if __name__ == "__main__":
    t_all = time.time()
    results = {
        "part1A_variant1C_large_n": [],
        "part1A_asymptotic_profiles": [],
        "part1B_3D_mixed_and_outer34": [],
        "part1C_difference_packets": [],
        "part1D_fractional_poles": [],
    }

    print("====================================================================================", flush=True)
    print(" [Part 1A] Variant 1C Exact Q_p-SNF vs Conservative Local Frame up to n = 64", flush=True)
    print("====================================================================================", flush=True)
    specs_1A = [
        # 0% ord6 (m1_dbl = 0, r7 = 50%, X_max = 0.750) up to n = 64!
        ("1C [0% ord6, out=E12]",  8,  8,  8, 2, True),   # n=16 (with exact QQ det verification!)
        ("1C [0% ord6, out=E12]",  0, 12, 12, 2, False),  # n=24
        ("1C [0% ord6, out=E12]",  0, 16, 16, 2, False),  # n=32
        ("1C [0% ord6, out=E12]",  0, 20, 20, 2, False),  # n=40
        ("1C [0% ord6, out=E12]",  0, 24, 24, 2, False),  # n=48
        ("1C [0% ord6, out=E12]",  0, 28, 28, 2, False),  # n=56
        ("1C [0% ord6, out=E12]",  0, 32, 32, 2, False),  # n=64!
        # Wait: first item above had m1_dbl=8 (that's 100% ord6 = C1-Full n=16 baseline!). Let's also include 0% ord6 n=16 explicitly!
        ("1C [0% ord6, out=E12]",  0,  8,  8, 2, True),   # n=16
        # 33.3% ord6 (r7 = 66.7%, X_max = 0.667) up to n = 60!
        ("1C [33% ord6, out=E12]", 2,  6,  6, 2, True),   # n=12
        ("1C [33% ord6, out=E12]", 4, 12, 12, 2, False),  # n=24
        ("1C [33% ord6, out=E12]", 6, 18, 18, 2, False),  # n=36
        ("1C [33% ord6, out=E12]", 8, 24, 24, 2, False),  # n=48
        ("1C [33% ord6, out=E12]",10, 30, 30, 2, False),  # n=60!
        # 25% ord6 (r7 = 62.5%, X_max = 0.6875) at n = 32, 48, 64:
        ("1C [25% ord6, out=E12]", 4, 16, 16, 2, False),  # n=32
        ("1C [25% ord6, out=E12]", 6, 24, 24, 2, False),  # n=48
        ("1C [25% ord6, out=E12]", 8, 32, 32, 2, False),  # n=64!
    ]
    # Fix label for baseline C1-Full n=16 first item:
    specs_1A[0] = ("C1-Full [100% ord6, Xm=0.50]", 8, 8, 8, 2, True)

    for lbl, m1, m2, m3, oo, vqq in specs_1A:
        U_r, C_c = make_variant_1C_general(m1, m2, m3, outer_ord=oo)
        rec = full_bp7_audit(f"{lbl} n={len(C_c)}", U_r, C_c, verify_qq_det=vqq)
        results["part1A_variant1C_large_n"].append(rec)

    print("\n--- [Part 1A-2] Continuous-Limit SNF Profiles (p=37 deep folding & pure natural p=67) ---", flush=True)
    for num_o, den_o, oo in [(0, 1, 2), (1, 4, 2), (1, 3, 2), (1, 2, 2)]:
        pr37 = probe_asymptotic_1C_profile(37, num_o, den_o, oo, inject_W7=True, max_n=156)
        pr67 = probe_asymptotic_1C_profile(67, num_o, den_o, oo, inject_W7=False, max_n=156)
        results["part1A_asymptotic_profiles"].extend([pr37, pr67])
        print(f"  [Asymp 1C ord6={num_o}/{den_o}, out=E1..{oo}] p=37 (u_min={pr37['u_min']:.3f}): A_inf={pr37['A_tot_inf']:.4f}, E_SNF_inf={pr37['E_SNF_est_inf']:.4f}, A-E={pr37['A_minus_E_est_inf']:+.4f} | PureNat p=67: A_inf={pr67['A_tot_inf']:.4f}, E_plat_inf={pr67['E_SNF_plat_inf']:.4f}", flush=True)

    print("\n====================================================================================", flush=True)
    print(" [Part 1B] 3D Mixed-Order Variants & High-Compression Disjoint Outer {E_{c,1..3/4}}", flush=True)
    print("====================================================================================", flush=True)
    specs_1B = [
        # Disjoint outer with {E_{c,1}, E_{c,2}, E_{c,3}} (L1-unimodular C3 elimination, X_max drops from 0.750 to 0.667!):
        ("1C-OutE123 [0% ord6, Xm=0.667]",   0, 12, 12, 3),  # n=24
        ("1C-OutE123 [0% ord6, Xm=0.667]",   0, 18, 18, 3),  # n=36
        ("1C-OutE123 [0% ord6, Xm=0.667]",   0, 24, 24, 3),  # n=48
        ("1C-OutE123 [0% ord6, Xm=0.667]",   0, 30, 30, 3),  # n=60
        # Disjoint outer with {E_{c,1..4}} (L1-unimodular C3 elimination, X_max drops to 0.625!):
        ("1C-OutE1234 [0% ord6, Xm=0.625]",  0, 12, 12, 4),  # n=24
        ("1C-OutE1234 [0% ord6, Xm=0.625]",  0, 20, 20, 4),  # n=40
        ("1C-OutE1234 [0% ord6, Xm=0.625]",  0, 28, 28, 4),  # n=56
        # True 3D mixed: (m1_dbl, m2_sng5, m3_col1) + disjoint outer E12!
        ("1C-3DMix [dbl=0, sng5=12, col1=4, outE12]", 0, 12, 16, 2),  # n=28
        ("1C-3DMix [dbl=4, sng5=12, col1=4, outE12]", 4, 12, 16, 2),  # n=28
        ("1C-3DMix [dbl=0, sng5=18, col1=6, outE12]", 0, 18, 24, 2),  # n=42
        ("1C-3DMix [dbl=6, sng5=18, col1=6, outE12]", 6, 18, 24, 2),  # n=42
        ("1C-3DMix [dbl=0, sng5=16, col1=8, outE12]", 0, 16, 24, 2),  # n=40
    ]
    for lbl, m1, m2, m3, oo in specs_1B:
        U_r, C_c = make_variant_1C_general(m1, m2, m3, outer_ord=oo)
        rec = full_bp7_audit(f"{lbl} n={len(C_c)}", U_r, C_c)
        results["part1B_3D_mixed_and_outer34"].append(rec)

    print("\n====================================================================================", flush=True)
    print(" [Part 1C] Task 25.1(a): Continuous-Shift Difference Packets (Newton / OMAP / Shifted-4x3)", flush=True)
    print("====================================================================================", flush=True)
    # 1C-0: Verify order-dropped packet Delta^1 E_{a, 4} on V={O_{b,1..2}} loses C_7 (rank_C7 == 0):
    U_drop, C_drop = make_1C_packet_kernel(8, m1_dbl=0, core_diff_d=1, core_ord=4, outer_mode="newton_E12", outer_diff_d=0)
    results["part1C_difference_packets"].append(full_bp7_audit("Pkt-DropOrd [Delta^1 E4 x V12 -> r7=0]", U_drop, C_drop))

    # 1C-1: Shifted order-(4 x 3) packet kernel (Delta^1 E_{a,4} x {O_{b,2}, O_{b,3}}, MAX ROW ORDER = 4, r7 = 50%!):
    for m_s in [6, 10, 14]:
        for use_df, df_tag in [(False, "PointE4"), (True, "Delta1E4")]:
            U_s43, C_s43 = make_shifted_order43_packet_kernel(m_s, use_diff_row=use_df)
            results["part1C_difference_packets"].append(
                full_bp7_audit(f"Pkt-Shift4x3 [{df_tag} x O23] n={2*m_s}", U_s43, C_s43, verify_qq_det=(m_s == 6))
            )

    # 1C-2: Outer 1st-order Newton Difference Packets & OMAP Odd-Moment Packets (eliminating 2nd-order outer poles!):
    pkt_specs = [
        ("1C-OutPkt [Newton d=0 (pure E1)]",  12, 0, "newton",    0, 0),
        ("1C-OutPkt [Newton d=2 on E1]",      12, 0, "newton",    2, 0),
        ("1C-OutPkt [Newton d=4 on E1]",      12, 0, "newton",    4, 0),
        ("1C-OutPkt [OMAP d=1 O(t^-4) E1]",   12, 0, "omap",      1, 0),
        ("1C-OutPkt [OMAP d=2 O(t^-6) E1]",   12, 0, "omap",      2, 0),
        ("1C-OutPkt [Newton d=2 on E12]",     12, 0, "newton_E12",2, 0),
        ("1C-OutPkt [Newton d=4 on E12]",     12, 0, "newton_E12",4, 0),
        ("1C-OutPkt [Newton d=2 on E12]",     20, 0, "newton_E12",2, 0),
        # Core high-order Newton difference packets Delta_a^d E_{a,5}:
        ("1C-CorePkt [Delta^1 E5 + E12]",     12, 1, "newton_E12",0, 0),
        ("1C-CorePkt [Delta^2 E5 + E12]",     12, 2, "newton_E12",0, 0),
        ("1C-CorePkt [Delta^2 E5 + Out d=2]", 12, 2, "newton_E12",2, 0),
        ("1C-CorePkt [Delta^2 E5 + Out d=2]", 20, 2, "newton_E12",2, 0),
        # Bilateral (Row + Column) Newton difference packets:
        ("1C-BilatPkt [Core d=1, Out d=1, Col d=1]", 12, 1, "newton_E12", 1, 1),
        ("1C-BilatPkt [Core d=2, Out d=2, Col d=2]", 12, 2, "newton_E12", 2, 2),
    ]
    for lbl, mc, cd_d, omode, od_d, col_d in pkt_specs:
        U_p, C_p = make_1C_packet_kernel(mc, m1_dbl=0, core_diff_d=cd_d, core_ord=5,
                                         outer_mode=omode, outer_diff_d=od_d, col_diff_d=col_d)
        results["part1C_difference_packets"].append(full_bp7_audit(f"{lbl} n={2*mc}", U_p, C_p))

    print("\n====================================================================================", flush=True)
    print(" [Part 1D] Task 25.1(b): Fractional Poles a in (1/2)Z Pure & Dual-Track B_{p-7} Kernels", flush=True)
    print("====================================================================================", flush=True)
    # 1D-1: Pure Half-Integer Variant 1C (check natural p = 127 probe too!)
    for mc in [6, 12, 18]:
        U_hi, C_hi = make_1C_half_int_pure(mc, m1_dbl=0)
        rec_hi = full_bp7_audit(f"1C-HalfIntPure [0% ord6] n={2*mc}", U_hi, C_hi, verify_qq_det=(mc == 6))
        # Natural zero-intervention check at p = 127 (|S_127^{(4,6)}| = 10, |S_127^{(3,4)}| = 11!):
        if 2 * mc > 11 and 6 * (mc + mc // 2) < 127:
            K_hi = build_exact_K_matrix(U_hi, C_hi)
            pos127, neg127, _ = snf_from_K_frac_pM(K_hi, 127)
            rec_hi["natural_p127_SNF"] = [pos127, neg127]
            print(f"    -> Pure Natural p=127 check on n={2*mc}: SNF_127 = (+{pos127}, -{neg127}) (|S_127|=11 -> expected >= +{2*mc-11})!", flush=True)
        results["part1D_fractional_poles"].append(rec_hi)

    # 1D-2: Dual-Track Integer Core + Half-Integer Disjoint Outer (with and without killing Fermat quotient q_p(2)):
    for mc in [6, 8, 10, 12]:
        U_dt_raw, C_dt_raw = make_1C_dual_track_half_outer(mc, kill_q2=False)
        results["part1D_fractional_poles"].append(
            full_bp7_audit(f"1C-DualTrack [HalfOuter, raw q2] n={2*mc}", U_dt_raw, C_dt_raw, verify_qq_det=(mc == 6))
        )
        U_dt_clean, C_dt_clean = make_1C_dual_track_half_outer(mc, kill_q2=True)
        results["part1D_fractional_poles"].append(
            full_bp7_audit(f"1C-DualTrack [HalfOuter, Kill-q2] n={2*mc}", U_dt_clean, C_dt_clean, verify_qq_det=(mc <= 8))
        )

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_25_task1_bp7.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\nCompleted full Task 25.1 audit in {time.time() - t_all:.1f}s! Saved to {out_path}", flush=True)
