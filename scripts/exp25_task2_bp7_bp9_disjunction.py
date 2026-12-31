"""
实验 25-2 (战役三 · 任务 25.2):
完全脱离 (B_{p-3}, B_{p-5}) 的高阶纯尾二元析取 (B_{p-7}, B_{p-9}) != (0, 0) [即 (Z_A(7), Z_A(9)) != (0, 0)] 破局测试!
同时涵盖:
  1. [Step 0] 步函数精确模 p 纯伯努利同余核验 (11 <= p <= 109 全体素数 0 误差):
     - 单区间 I_{3,4} = (1/4, 1/3)                     [mu = 1/12, d_max = 4, 纯天然双零探针 p = 67: H_7 == H_9 == 0 mod 67!]
     - 最小分母消-J_3 双区间 w_{2,3,4}^{(J_3=0)}        [c = {2:5, 3:-7, 4:2}, mu = 1/4, d_max = 4, H_3 == 0 mod p!]
     - 紧凑消-J_3 双区间 w_{3,4,6}^{(J_3=0)}            [5*1_{(1/6,1/4)} - 21*1_{(1/4,1/3)}, mu = 1/6, d_max = 6, H_3 == 0 mod p!]
     - 双零王牌步函数 w_{3,4,5,6}                       [mu = 3/20, d_max = 6, J~_2 = 0 且 H_3 == 0 mod p!]
     - 唯一 {2,3,4,6} 双零解 w_{2,3,4,6}^*             [mu = 1/3, d_max = 6, J~_2 = 0 且 H_3 == 0 mod p!]
  2. [Route 2A] 单区间 {3, 4} 放开 (H_7, H_9) 双通道幺模与合流 Cauchy 家族 (n <= 64):
     - Disj79-1C-Odd57:        核心用纯奇阶 {E_{a,5}, E_{a,7}} (彻底砍掉偶高阶 6, 8!) + 无列外围 {E_{c,1}, E_{c,2}}
     - Disj79-1C-Triple567:    少量核心点堆 3 行 {E_5, E_6, E_7} 或 4 行 {E_5..E_8} + 大比例无列外围 {E_1, E_2} 增强 |C_inf|!
     - Disj79-1C-CrossOrdDiff: 核心跨阶差组合 E_{a,5}^{elim} - alpha E_{a,7}^{elim} + 连续位移差分包融合!
     - Disj79-S1234-Clean:     4 阶列 {O_{b,1..4}} 合流 Cauchy-幺模核 (原版 (5,6) 与砍 6 阶 1C 版 (5 + out E12), X_max = 0.50!)
  3. [Route 2B] 最小分母消-J_3 双区间 {2, 3, 4} (c = {2:5, 3:-7, 4:2}, d_max = 4) + 单级幺模对合消-J_5 家族:
     - W234-Unim1L-DblLow:     [1..m1]:(5,6)x(1,2) (单级消 C_5) + [m1+1..m2]:(1,2)x(1,2) (免消, X_max = 0.50!)
     - W234-1C-OutE1234:       列锁死 <= m_col, 核心 {E_5} 单级消 C_5 + 无列免消外围 {E_{c,1..4}} (零 L_1 耦合!)
     - W234-S123-Disj79:       3 阶列反对角幺模压缩核 {E_1, E_5^elim, E_6^elim} x {O_{1..3}} (零外围极点, X_max = 1/3 = 0.333!)
     - W234-S1234-Disj79:      4 阶列反对角幺模压缩核 {E_5^elim, E_6^elim} + 外围 {E_{c,1..4}} x {O_{1..4}} (X_max = 0.375!)
     - W234-Local44 / Asym1x3: 零跨极点耦合纯 +-1 局部双边迷向核 (含全新 1x3 非对称阶<=4 迷向块!)
  4. [Route 2C] 紧凑消-J_3 步函数 w_{3,4,6}^{(J_3=0)} 与双零步函数 w_{3,4,5,6} 上的 S123-Disj79 (X_max=1/3)、S1234-Disj79、Local44/Asym1x3 全谱对比!
  5. [Route 2D] 大尺度 n <= 60 连续极限剖面与纯天然 p = 67 (单区间 {3,4} 双零 H_7=H_9=0, 任意步函数真实 W_9 H_9=0) 零干预交叉核验!
"""
import functools
import json
import math
import time
from fractions import Fraction
import numpy as np
import sympy as sp
from sympy.ntheory.modular import crt
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ
import mpmath as mp

from probe_13_pade_and_pathC import pf_fast_clean, precompute_Fuk_clean

mp.mp.dps = 130
trapz_fn = getattr(np, "trapezoid", getattr(np, "trapz", None))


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


# Step functions dictionary:
I_34_IVALS = [(Fraction(1, 4), Fraction(1, 3), 1)]
# Minimal-denominator J_3=0 step function on {2,3,4}: jumps at 1/4: -2, 1/3: +7, 1/2: -5 (i.e. c = {2:5, 3:-7, 4:2} up to sign!)
W_234_J3ZERO_IVALS = [
    (Fraction(1, 4), Fraction(1, 3), 2),
    (Fraction(1, 3), Fraction(1, 2), -5),
]
# Compact mu=1/6 J_3=0 step function on {3,4,6}:
W_346_J3ZERO_IVALS = [
    (Fraction(1, 6), Fraction(1, 4), 5),
    (Fraction(1, 4), Fraction(1, 3), -21),
]
# Dual-zero J~_2 = J_3 = 0 step function on {3,4,5,6}:
W_3456_IVALS = [
    (Fraction(1, 6), Fraction(1, 5), 1),
    (Fraction(1, 5), Fraction(1, 4), -2),
    (Fraction(1, 3), Fraction(2, 5), 3),
]
# Unique {2,3,4,6} dual-zero J~_2 = J_3 = 0 step function:
W_2346_STAR_IVALS = [
    (Fraction(1, 6), Fraction(1, 4), 1),
    (Fraction(1, 4), Fraction(1, 3), -9),
    (Fraction(1, 3), Fraction(1, 2), 12),
]


def verify_all_step_functions():
    print("====================================================================================", flush=True)
    print(" [Step 0] Exact Mod-p Pure Bernoulli Identity Verification (11 <= p <= 109, 0 error)", flush=True)
    print("====================================================================================", flush=True)
    out_meta = {}
    for name, ivals in [
        ("I_{3,4}", I_34_IVALS),
        ("w_{2,3,4}^{(J3=0)} [c={2:5,3:-7,4:2}]", W_234_J3ZERO_IVALS),
        ("w_{3,4,6}^{(J3=0)}", W_346_J3ZERO_IVALS),
        ("w_{3,4,5,6}", W_3456_IVALS),
        ("w_{2,3,4,6}^*", W_2346_STAR_IVALS),
    ]:
        jumps = ivals_to_jumps(ivals)
        d_max = max(y.denominator for y, _ in jumps)
        mu_ex = sum((b - a) for a, b, w in ivals if w != 0)
        j2_mp = sum(mp.mpf(c) / (mp.sin(mp.pi * mp.mpf(y.numerator) / mp.mpf(y.denominator)) ** 2) for y, c in jumps)
        mults = {}
        for k in [3, 5, 7, 9, 11]:
            mods, rems = [], []
            for pt in [17, 19, 23, 29, 31, 41, 43, 47, 53]:
                Bt = sp.bernoulli(pt - k)
                bt_mod = (int(Bt.p) * pow(int(Bt.q), -1, pt)) % pt
                if bt_mod == 0:
                    continue
                ht_mod = sum(wt * sum(pow(t, -k, pt) for t in range(1, pt) if a * pt < t < b * pt) for a, b, wt in ivals) % pt
                # Multiply by 6*k to clear potential denominator 3 at k=9:
                num_6k = (ht_mod * (6 * k) * pow(bt_mod, -1, pt)) % pt
                mods.append(pt)
                rems.append(num_6k)
            M_prod = math.prod(mods)
            c_crt, _ = crt(mods, rems)
            c_signed = int(c_crt) if int(c_crt) <= M_prod // 2 else int(c_crt) - M_prod
            alpha_k = Fraction(c_signed, 6 * k)
            for pv in sp.primerange(max(13, k + 4), 110):
                Bv = sp.bernoulli(pv - k)
                bv_mod = (int(Bv.p) * pow(int(Bv.q), -1, pv)) % pv
                hv_mod = sum(wt * sum(pow(t, -k, pv) for t in range(1, pv) if a * pv < t < b * pv) for a, b, wt in ivals) % pv
                rhs_v = (alpha_k.numerator * pow(alpha_k.denominator, -1, pv) * bv_mod) % pv
                assert hv_mod == rhs_v, f"Mismatch on {name} at k={k}, p={pv}"
            mults[k] = str(alpha_k)
        out_meta[name] = {
            "mu": str(mu_ex),
            "d_max": d_max,
            "jumps": [(str(y), c) for y, c in jumps],
            "J2_tilde": round(float(j2_mp), 6),
            "H_over_B": mults,
        }
        print(
            f"  {name:38s} | mu={str(mu_ex):4s}, d_max={d_max} | J~_2={float(j2_mp):+8.3f} | "
            f"H3/B={mults[3]:3s}, H5/B={mults[5]:5s}, H7/B={mults[7]:6s}, H9/B={mults[9]:8s}, H11/B={mults[11]}",
            flush=True,
        )
    return out_meta


# ============================================================================
# Ultra-Fast Zero-Error Mod-p^M Direct Assembly SNF & Disjunction (B_{p-7}, B_{p-9}) Auditor
# ============================================================================
def fast_snf_and_cons_step_pM(U_rows, cols, ivals, jumps, p: int, sparse_active_cks=None):
    """
    Ultra-fast direct mod-p^M assembly (zero giant Fraction common-denominator bottleneck!):
    Returns:
      pos_val, neg_val, cons_col_cost, cons_row_cost
    When active_odd_ks is non-empty (e.g. (7,) for B_{p-7} or (7, 9) for (B_{p-7}, B_{p-9}) disjunction),
    adds sum_{k in active_odd_ks} 2 * H_k(p; w) * M_{C_k} to simulate p in cap_{k} W_k in collision zone!
    """
    max_pole = 1
    max_ord_r = 1
    max_ord_c = 1
    max_coeff_den_v = 0
    for ud in U_rows:
        for (ar, rr), val in ud.items():
            max_pole = max(max_pole, int(ar))
            max_ord_r = max(max_ord_r, rr)
            if val != 0:
                max_coeff_den_v = max(max_coeff_den_v, vp_int(val.denominator, p))
    for cd in cols:
        for (bc, sc), val in cd.items():
            max_pole = max(max_pole, int(bc))
            max_ord_c = max(max_ord_c, sc)
            if val != 0:
                max_coeff_den_v = max(max_coeff_den_v, vp_int(val.denominator, p))

    max_k = max_ord_r + max_ord_c
    d_max = max(y.denominator for y, _ in jumps)

    S1 = max_k * (int(math.log(d_max * max_pole + 8, p)) + 1) + 5
    S2 = max_k * (int(math.log(2 * max_pole + 8, p)) + 1) + 5
    S3 = max_coeff_den_v + max_k * (int(math.log(2 * max_pole + 8, p)) + 1) + 5
    S4 = max_coeff_den_v + 4
    shift = S1 + S2 + S3 + S4
    M = shift + 34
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
                dy = y.denominator
                ny = y.numerator
                dk = c_end * (dy ** k)
                for i in range(-u - 1, u + 2):
                    num_d = abs(dy * i - ny)
                    if 0 < num_d < dy * u:
                        acc = (acc + frac_to_pM(dk, num_d ** k, S1)) % MOD
            lam_pM[(u, k)] = acc

    needed_r = set((int(ar), rr) for ud in U_rows for (ar, rr) in ud.keys())
    needed_c = set((int(bc), sc) for cd in cols for (bc, sc) in cd.keys())

    base_pM = {}
    for (ar, rr) in needed_r:
        for (bc, sc) in needed_c:
            acc = 0
            for uk, val in pf_cached(ar, rr, bc, sc):
                acc += frac_to_pM(val.numerator, val.denominator, S2) * lam_pM[uk]
            base_pM[(ar, rr, bc, sc)] = acc % MOD

    n = len(cols)
    u_pM = [[((int(ar), rr), frac_to_pM(val.numerator, val.denominator, S3)) for (ar, rr), val in ud.items() if val != 0] for ud in U_rows]
    c_pM = [[((int(bc), sc), frac_to_pM(val.numerator, val.denominator, S4)) for (bc, sc), val in cd.items() if val != 0] for cd in cols]

    T_mat = {}
    for kr in needed_r:
        t_row = [0] * n
        for j in range(n):
            cj = c_pM[j]
            if len(cj) == 1:
                kc, wc = cj[0]
                t_row[j] = (base_pM[(kr[0], kr[1], kc[0], kc[1])] * wc) % MOD
            else:
                sc_s = 0
                for kc, wc in cj:
                    sc_s += base_pM[(kr[0], kr[1], kc[0], kc[1])] * wc
                t_row[j] = sc_s % MOD
        T_mat[kr] = t_row

    A_base = [[0] * n for _ in range(n)]
    for i in range(n):
        row_A = A_base[i]
        u_items = u_pM[i]
        for j in range(n):
            acc = 0
            for key_r, w_u in u_items:
                acc += w_u * T_mat[key_r][j]
            row_A[j] = acc % MOD

    cons_col = 0
    cons_row = 0
    for j in range(n):
        vmin = 0
        for i in range(n):
            val = A_base[i][j]
            if val != 0:
                v = vp_int(val, p) - shift
                if v < vmin:
                    vmin = v
        cons_col += (-vmin)
    for i in range(n):
        vmin = 0
        for j in range(n):
            val = A_base[i][j]
            if val != 0:
                v = vp_int(val, p) - shift
                if v < vmin:
                    vmin = v
        cons_row += (-vmin)

    def run_snf_on(A_in):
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

    pos_r, neg_r = run_snf_on(A_base)
    pos_wk = 0
    if sparse_active_cks:
        A_wk = [row[:] for row in A_base]
        for k_odd, nz_entries in sparse_active_cks.items():
            if p > k_odd + 2 and nz_entries:
                hk_p = sum(wt * sum(pow(t, -k_odd, p) for t in range(1, p) if a * p < t < b * p) for a, b, wt in ivals) % p
                if hk_p != 0:
                    two_hk = 2 * hk_p
                    for i, j, num_c, den_c in nz_entries:
                        add_v = frac_to_pM(two_hk * num_c, den_c, shift)
                        A_wk[i][j] = (A_wk[i][j] + add_v) % MOD
        pos_wk, _ = run_snf_on(A_wk)

    return pos_r, neg_r, pos_wk, cons_col, cons_row


def audit_general_disjunction(tag: str, U_rows, cols, ivals, target_ks=(7, 9), step_kills_J3: bool = False):
    """
    Rigorous full-prime Q_p-SNF + 90d mpmath + Hadamard bound + pure natural p=67 audit
    for either single-channel B_{p-7} (target_ks=(7,)) or high-order disjunction (B_{p-7}, B_{p-9}) != (0,0) (target_ks=(7,9))!
    """
    t0 = time.time()
    n = len(cols)
    nn = float(n * n)
    jumps = ivals_to_jumps(ivals)
    d_max = max(y.denominator for y, _ in jumps)
    mu_val = float(sum((b - a) for a, b, w in ivals if w != 0))

    max_pole = 1
    max_ord_r = 1
    max_ord_c = 1
    for ud in U_rows:
        for (ar, rr) in ud.keys():
            max_pole = max(max_pole, int(ar))
            max_ord_r = max(max_ord_r, rr)
    for cd in cols:
        for (bc, sc) in cd.keys():
            max_pole = max(max_pole, int(bc))
            max_ord_c = max(max_ord_c, sc)

    # Verify residue matrices C_3, C_5, C_7, C_9, C_11, C_13 and cache sparse active entries:
    def build_MC_qq_and_sparse(k_odd: int):
        mat = []
        sp_list = []
        for i, ud in enumerate(U_rows):
            row = []
            for j, cd in enumerate(cols):
                v = sum((vu * vc * ck_cached(int(ar), rr, int(bc), sc, k_odd)
                         for (ar, rr), vu in ud.items() for (bc, sc), vc in cd.items()), Fraction(0, 1))
                if v != 0:
                    sp_list.append((i, j, v.numerator, v.denominator))
                row.append(QQ(v.numerator, v.denominator))
            mat.append(row)
        return mat, sp_list

    _, sp3 = build_MC_qq_and_sparse(3)
    _, sp5 = build_MC_qq_and_sparse(5)
    m7_qq, sp7 = build_MC_qq_and_sparse(7)
    m9_qq, sp9 = build_MC_qq_and_sparse(9)
    _, sp11 = build_MC_qq_and_sparse(11)
    _, sp13 = build_MC_qq_and_sparse(13)
    nz3, nz5, nz7, nz9, nz11, nz13 = len(sp3), len(sp5), len(sp7), len(sp9), len(sp11), len(sp13)

    if not step_kills_J3:
        assert nz3 == 0, f"{tag}: C_3 NOT eliminated ({nz3} non-zero) on step function with H_3 != 0!"
    assert nz5 == 0, f"{tag}: C_5 NOT eliminated ({nz5} non-zero)!"
    assert nz11 == 0 and nz13 == 0, f"{tag}: Higher residue leak C_11={nz11}, C_13={nz13}!"
    if 9 not in target_ks:
        assert nz9 == 0, f"{tag}: C_9 leak ({nz9}) in pure B_{{p-7}} mode!"

    sparse_map = {7: sp7}
    if 9 in target_ks:
        sparse_map[9] = sp9

    rk7 = len(DomainMatrix(m7_qq, (n, n), QQ).rref()[1])
    rk9 = len(DomainMatrix(m9_qq, (n, n), QQ).rref()[1]) if 9 in target_ks else 0
    if 9 in target_ks:
        comb_qq = [[m7_qq[i][j] * QQ(101, 1) + m9_qq[i][j] * QQ(103, 1) for j in range(n)] for i in range(n)]
        rk_probe = len(DomainMatrix(comb_qq, (n, n), QQ).rref()[1])
    else:
        rk_probe = rk7

    # Fast exact 260-digit mpmath assembly + instant mod-prime p_cert=1000003 exact non-singularity certificate!
    fuk = precompute_Fuk_clean(max_pole, max_ord_r + max_ord_c + 1, jumps)
    needed_r = set((int(ar), rr) for ud in U_rows for (ar, rr) in ud.keys())
    needed_c = set((int(bc), sc) for cd in cols for (bc, sc) in cd.keys())
    P_CERT = 1000003
    base_mp = {}
    base_cert = {}
    for (ar, rr) in needed_r:
        for (bc, sc) in needed_c:
            val_f = sum((val * fuk[uk] for uk, val in pf_cached(ar, rr, bc, sc)), Fraction(0, 1))
            base_mp[(ar, rr, bc, sc)] = mp.mpf(val_f.numerator) / mp.mpf(val_f.denominator)
            base_cert[(ar, rr, bc, sc)] = ((val_f.numerator % P_CERT) * pow(val_f.denominator % P_CERT, -1, P_CERT)) % P_CERT

    K_mp = mp.matrix(n, n)
    K_cert = [[0] * n for _ in range(n)]
    for i, ud in enumerate(U_rows):
        u_mp = [((int(ar), rr), mp.mpf(vu.numerator) / mp.mpf(vu.denominator)) for (ar, rr), vu in ud.items() if vu != 0]
        u_ct = [((int(ar), rr), ((vu.numerator % P_CERT) * pow(vu.denominator % P_CERT, -1, P_CERT)) % P_CERT) for (ar, rr), vu in ud.items() if vu != 0]
        for j, cd in enumerate(cols):
            acc = mp.mpf(0)
            acc_ct = 0
            for idx_u, ((ar, rr), w_u) in enumerate(u_mp):
                w_uct = u_ct[idx_u][1]
                for (bc, sc), vc in cd.items():
                    if vc != 0:
                        w_c = mp.mpf(vc.numerator) / mp.mpf(vc.denominator)
                        w_cct = ((vc.numerator % P_CERT) * pow(vc.denominator % P_CERT, -1, P_CERT)) % P_CERT
                        acc += w_u * w_c * base_mp[(ar, rr, int(bc), sc)]
                        acc_ct = (acc_ct + (w_uct * w_cct % P_CERT) * base_cert[(ar, rr, int(bc), sc)]) % P_CERT
            K_mp[i, j] = acc
            K_cert[i][j] = acc_ct

    A_ct = [row[:] for row in K_cert]
    det_ct = 1
    for col_i in range(n):
        piv = -1
        for r_i in range(col_i, n):
            if A_ct[r_i][col_i] != 0:
                piv = r_i; break
        if piv == -1:
            det_ct = 0; break
        if piv != col_i:
            A_ct[col_i], A_ct[piv] = A_ct[piv], A_ct[col_i]
            det_ct = (P_CERT - det_ct) % P_CERT
        pv_val = A_ct[col_i][col_i]
        det_ct = (det_ct * pv_val) % P_CERT
        inv_pv = pow(pv_val, -1, P_CERT)
        for r_i in range(col_i + 1, n):
            if A_ct[r_i][col_i] != 0:
                m_f = (A_ct[r_i][col_i] * inv_pv) % P_CERT
                for c_j in range(col_i, n):
                    A_ct[r_i][c_j] = (A_ct[r_i][c_j] - m_f * A_ct[col_i][c_j]) % P_CERT

    if det_ct == 0:
        print(f"  {tag:46s} | n={n:2d} | SINGULAR (mod {P_CERT} == 0)!", flush=True)
        return {"tag": tag, "n": n, "status": "SINGULAR"}

    det_val = mp.det(K_mp)
    assert det_val != 0, f"mp.det underflow despite non-zero mod {P_CERT} det={det_ct}!"

    c_inf = float(mp.log(abs(det_val)) / nn)
    had_ub = float(sum((mp.mpf("0.5") * mp.log(sum(K_mp[i, j] ** 2 for j in range(n))) for i in range(n)), mp.mpf(0)) / nn)

    e_snf_s = 0.0
    e_cons_min_s = 0.0
    a_ov_wk_s = 0.0
    a_ov_real_s = 0.0
    max_p_col = d_max * max_pole
    min_valid_p = max(max_pole, max(target_ks) + 2)

    for p in sp.primerange(2, max_p_col + 1):
        lp = math.log(p)
        need_wk = p > min_valid_p
        pos_real, neg_real, pos_wk, cc_cost, cr_cost = fast_snf_and_cons_step_pM(
            U_rows, cols, ivals, jumps, p, sparse_active_cks=(sparse_map if need_wk else None)
        )
        e_snf_s += neg_real * lp
        e_cons_min_s += min(cc_cost, cr_cost) * lp
        if need_wk:
            a_ov_real_s += pos_real * lp
            a_ov_wk_s += pos_wk * lp

    # Pure natural p = 67 zero-intervention check!
    pos67, neg67, _, _, _ = fast_snf_and_cons_step_pM(U_rows, cols, ivals, jumps, 67, sparse_active_cks=None)

    a_z1_wk_s = 0.0
    a_z1_triv_s = 0.0
    p_upper = int(n / mu_val) + 14
    for p in sp.primerange(max_p_col + 1, p_upper):
        lp = math.log(p)
        sp_cnt = sum(1 for a_iv, b_iv, w_iv in ivals if w_iv != 0 for t in range(1, p) if a_iv * p < t < b_iv * p)
        if n > sp_cnt:
            a_z1_wk_s += (n - sp_cnt) * lp
        if n > sp_cnt + rk_probe:
            a_z1_triv_s += (n - sp_cnt - rk_probe) * lp

    e_snf = e_snf_s / nn
    e_cons = e_cons_min_s / nn
    a_wk = (a_z1_wk_s + a_ov_wk_s) / nn
    a_triv = (a_z1_triv_s + a_ov_real_s) / nn
    delta_excl = a_wk - a_triv
    surp = a_wk - e_snf - c_inf
    eta_pct = 100.0 * (a_wk + max(0.0, -c_inf)) / (e_snf + max(0.0, c_inf))

    rec = {
        "status": "OK",
        "tag": tag,
        "target": f"B_{{p-7}}..B_{{p-{max(target_ks)}}}",
        "n": n,
        "max_pole": max_pole,
        "X_max": round(max_pole / float(n), 4),
        "d_max": d_max,
        "mu": round(mu_val, 4),
        "rk7": rk7,
        "rk9": rk9,
        "rk_probe_over_n": round(rk_probe / float(n), 3),
        "A_W_SNF": round(a_wk, 4),
        "A_triv": round(a_triv, 4),
        "Delta_A_excl": round(delta_excl, 4),
        "E_cons_min": round(e_cons, 4),
        "E_SNF": round(e_snf, 4),
        "C_inf": round(c_inf, 4),
        "C_inf_Hadamard_ub": round(had_ub, 4),
        "Surplus_SNF": round(surp, 4),
        "eta_SNF_pct": round(eta_pct, 2),
        "natural_p67_SNF": [pos67, neg67],
        "time_s": round(time.time() - t0, 2),
    }
    print(
        f"  {tag:46s} | n={n:2d}, Xm={rec['X_max']:.3f}, rk=({rk7},{rk9})/{n} | "
        f"A_W={a_wk:.4f} (excl={delta_excl:.4f}) | E_SNF={e_snf:.4f}, C_inf={c_inf:+.4f} | "
        f"Surp={surp:+.4f} (eta={eta_pct:.1f}%) | p67=(+{pos67},-{neg67}) [{rec['time_s']}s]",
        flush=True,
    )
    return rec


# ============================================================================
# Kernel Builders for Task 25.2: (B_{p-7}, B_{p-9}) != (0, 0) Disjunction
# ============================================================================
def elim_unimodular_on_V12_int(raw_rows, m_col: int, kill_C5: bool = True, kill_C3: bool = True):
    cols_tuples = [(b, s) for b in range(1, m_col + 1) for s in (1, 2)]
    n = 2 * m_col
    L2 = [(b, ro) for b in range(1, m_col + 1) for ro in (3, 4)]
    L1 = [(b, ro) for b in range(1, m_col + 1) for ro in (1, 2)]
    perm_idx = []
    for i in range(m_col):
        perm_idx.extend([2 * i + 1, 2 * i])

    stages = []
    if kill_C5:
        stages.append((5, L2))
    if kill_C3:
        stages.append((3, L1))

    U_rows = []
    for ud in raw_rows:
        u_cur = dict(ud)
        for k_odd, L_ell in stages:
            c_vec = [Fraction(0, 1)] * n
            for (ar, rr), val in u_cur.items():
                for j, (bc, sc) in enumerate(cols_tuples):
                    cv = ck_cached(int(ar), rr, bc, sc, k_odd)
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


def make_disj79_1C_multicore(m_col: int, m_active: int, core_ords=(5, 7), outer_ord: int = 2, kill_C3: bool = True):
    """
    On V = {O_{b,1}, O_{b,2}}_{1..m_col} (n = 2*m_col):
    For 1 <= a <= m_active, use orders in `core_ords` (subset of {5, 6, 7, 8}, all <= 8 so 8+2=10 < 11 -> ZERO C_11 leak!).
    Remaining n - m_active*len(core_ords) rows placed at disjoint outer poles c > m_col using {E_{c,1..outer_ord}}!
    """
    raw_rows = []
    for a in range(1, m_active + 1):
        for ro in core_ords:
            raw_rows.append({(a, ro): Fraction(1, 1)})
    rem = 2 * m_col - len(raw_rows)
    assert rem >= 0 and rem % outer_ord == 0
    for c in range(m_col + 1, m_col + rem // outer_ord + 1):
        for ro in range(1, outer_ord + 1):
            raw_rows.append({(c, ro): Fraction(1, 1)})
    return elim_unimodular_on_V12_int(raw_rows, m_col, kill_C5=True, kill_C3=kill_C3)


def make_disj79_1C_cross_order_comb(m_col: int, alpha_7: Fraction, outer_ord: int = 2):
    """
    Combine E_{a, 5} + alpha_7 * E_{a, 7} on 1..m_col (1 row per core pole, activating BOTH C_7 and C_9 simultaneously!)
    plus disjoint outer {E_{c, 1..outer_ord}}!
    """
    raw_rows = []
    for a in range(1, m_col + 1):
        d = {(a, 5): Fraction(1, 1)}
        if alpha_7 != 0:
            d[(a, 7)] = alpha_7
        raw_rows.append(d)
    rem = m_col
    assert rem % outer_ord == 0
    for c in range(m_col + 1, m_col + rem // outer_ord + 1):
        for ro in range(1, outer_ord + 1):
            raw_rows.append({(c, ro): Fraction(1, 1)})
    return elim_unimodular_on_V12_int(raw_rows, m_col, kill_C5=True, kill_C3=True)


def make_disj79_S1234_on_34(m: int, mode: str = "ord5_outE12"):
    """
    4th-order column confluent-Cauchy-unimodular kernel on single interval {3,4} for (B_{p-7}, B_{p-9}) != (0,0)!
    - Cols: V_4 = {O_{b, 1}, O_{b, 2}, O_{b, 3}, O_{b, 4}}_{1 <= b <= m} (n = 4*m, col poles <= m = 0.25*n!)
    - Low pool (8*m rows, ZERO parasitic primes! All poles <= 2*m = 0.50*n!):
      {E_{u, 1}, E_{u, 2}, E_{u, 3}, E_{u, 4}}_{1 <= u <= 2*m}
    - High/Main rows (4*m rows):
      * mode == 'full56':      {E_{a,5}, E_{a,6}}_{1..2m} (X_max = 0.500, max row ord 6)
      * mode == 'ord5_only':   {E_{a,5}}_{1..2m} U {E_{c,1}, E_{c,2}}_{2m+1..3m} (NO order 6! Max row ord = 5, X_max = 0.750!)
      * mode == 'ord56_core_out12': {E_{a,5}, E_{a,6}}_{1..m} U {E_{c,1}, E_{c,2}}_{2m+1..3m} (core poles <= m only!)
        Wait: at c in m+1..2m, E_{c,1..4} are ALREADY in low_pool, so free/main rows at low orders must use c > 2m,
        OR at u in 1..2m we can use {E_{u, 5}}_{1..2m} (2m rows) + {E_{a, 6}}_{1..m} (m rows) + {E_{c,1..2}}_{2m+1..2.5m} (m rows, X_max = 0.625)!
      * mode == 'core5678_Xm050': {E_{a, 5}, E_{a, 6}}_{1..m} (2m rows) + {E_{c, 5}, E_{c, 6}}_{m+1..2m} is full56;
        what about {E_{a, 5}}_{1..m} + {E_{c, 5}, E_{c, 6}, E_{c, 7}}_{m+1..2m}? Notice at c in m+1..2m (disjoint from b in 1..m!),
        max(7, 4) = 7 < 11 -> E_{c, 7}, E_{c, 8}, E_{c, 9}, E_{c, 10} ALL have C_11 == 0 on V_4!!
    """
    cols_tuples = [(b, s) for b in range(1, m + 1) for s in (1, 2, 3, 4)]
    n = 4 * m
    low_pool = [(u, r) for u in range(1, 2 * m + 1) for r in (1, 2, 3, 4)]

    if mode == "full56":
        raw_high = [(u, r) for u in range(1, 2 * m + 1) for r in (5, 6)]
    elif mode == "ord5_outE12":
        raw_high = [(u, 5) for u in range(1, 2 * m + 1)] + [(c, r) for c in range(2 * m + 1, 3 * m + 1) for r in (1, 2)]
    elif mode == "ord5_core_outE1234":
        assert m % 2 == 0
        raw_high = (
            [(a, 5) for a in range(1, 2 * m + 1)]
            + [(c, r) for c in range(2 * m + 1, 2 * m + m // 2 + 1) for r in (1, 2, 3, 4)]
        )
    else:
        raise ValueError(mode)

    def build_c35_dm(r_list):
        mat = []
        for (ur, rr) in r_list:
            vec = []
            for k_odd in (3, 5):
                for (bc, sc) in cols_tuples:
                    v = ck_cached(ur, rr, bc, sc, k_odd)
                    vec.append(QQ(v.numerator, v.denominator))
            mat.append(vec)
        return DomainMatrix(mat, (len(r_list), 2 * n), QQ)

    M_low = build_c35_dm(low_pool)
    assert M_low.det() != QQ.zero
    M_high = build_c35_dm(raw_high)
    Phi = -(M_high * M_low.inv())

    U_rows = []
    for i, hr in enumerate(raw_high):
        ud = {hr: Fraction(1, 1)}
        for k_idx, lp_key in enumerate(low_pool):
            qv = Phi[i, k_idx].element
            if qv != QQ.zero:
                fv = Fraction(int(qv.numerator), int(qv.denominator))
                ud[lp_key] = ud.get(lp_key, Fraction(0, 1)) + fv
                if ud[lp_key] == 0:
                    del ud[lp_key]
        U_rows.append(ud)
    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols


def make_J3zero_S123_unimodular(m: int, mode: str = "Xm033_E156"):
    """
    100% Unimodular Anti-Diagonal 3rd-Order Column Kernel on ANY J_3=0 step function (kills C_5 ONLY, zero C_11 leak!):
    - Cols: V_3 = {O_{b, 1}, O_{b, 2}, O_{b, 3}}_{1 <= b <= m} (dim n = 3*m)
    - Aux pool: L^{(3)} = {E_{b, 2}, E_{b, 3}, E_{b, 4}}_{1 <= b <= m} -> M_{C_5} = I_m (x) anti_diag(1,1,1) in GL_{3m}(Z)!
    - Modes:
      * 'Xm033_E156':  per pole a in 1..m: {E_{a,1} (free!), E_{a,5}^elim, E_{a,6}^elim} -> ZERO outer poles, X_max = 1/3 = 0.3333!
      * 'Xm033_E157':  per pole a in 1..m: {E_{a,1}, E_{a,5}^elim, E_{a,7}^elim} (pure odd high orders 5,7! 7+3=10<11 -> C_11==0, X_max = 0.3333!)
      * 'Xm042_E15_out4': per pole a in 1..m: {E_{a,1}, E_{a,5}^elim} (NO order 6!) + m/4 outer poles {E_{c,1..4}} (100% free! X_max = 5/12 = 0.4167!)
      * 'Xm050_E15_out2': per pole a in 1..m: {E_{a,1}, E_{a,5}^elim} + m/2 outer poles {E_{c,1..2}} (X_max = 0.500, NO order 6, NO C_9 even!)
    """
    cols_tuples = [(b, s) for b in range(1, m + 1) for s in (1, 2, 3)]
    n = 3 * m
    L3 = [(b, ro) for b in range(1, m + 1) for ro in (2, 3, 4)]
    perm_idx = []
    for i in range(m):
        perm_idx.extend([3 * i + 2, 3 * i + 1, 3 * i])

    raw_rows = []
    if mode == "Xm033_E156":
        for a in range(1, m + 1):
            raw_rows.extend([{(a, 1): Fraction(1, 1)}, {(a, 5): Fraction(1, 1)}, {(a, 6): Fraction(1, 1)}])
    elif mode == "Xm033_E157":
        for a in range(1, m + 1):
            raw_rows.extend([{(a, 1): Fraction(1, 1)}, {(a, 5): Fraction(1, 1)}, {(a, 7): Fraction(1, 1)}])
    elif mode == "Xm042_E15_out4":
        assert m % 4 == 0
        for a in range(1, m + 1):
            raw_rows.extend([{(a, 1): Fraction(1, 1)}, {(a, 5): Fraction(1, 1)}])
        for c in range(m + 1, m + m // 4 + 1):
            for ro in (1, 2, 3, 4):
                raw_rows.append({(c, ro): Fraction(1, 1)})
    elif mode == "Xm050_E15_out2":
        assert m % 2 == 0
        for a in range(1, m + 1):
            raw_rows.extend([{(a, 1): Fraction(1, 1)}, {(a, 5): Fraction(1, 1)}])
        for c in range(m + 1, m + m // 2 + 1):
            for ro in (1, 2):
                raw_rows.append({(c, ro): Fraction(1, 1)})
    else:
        raise ValueError(mode)

    U_rows = []
    for ud in raw_rows:
        u_cur = dict(ud)
        c5_vec = [Fraction(0, 1)] * n
        for (ar, rr), val in u_cur.items():
            for j, (bc, sc) in enumerate(cols_tuples):
                cv = ck_cached(ar, rr, bc, sc, 5)
                if cv != 0:
                    c5_vec[j] += val * cv
        for idx_L, key_L in enumerate(L3):
            w_L = c5_vec[perm_idx[idx_L]]
            if w_L != 0:
                u_cur[key_L] = u_cur.get(key_L, Fraction(0, 1)) - w_L
                if u_cur[key_L] == 0:
                    del u_cur[key_L]
        U_rows.append(u_cur)
    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols


def make_J3zero_S1234_unimodular(m: int, outer_ord: int = 4):
    """
    100% Unimodular Anti-Diagonal 4th-Order Column Kernel on ANY J_3=0 step function for (B_{p-7}, B_{p-9}):
    - Cols: V_4 = {O_{b, 1}, O_{b, 2}, O_{b, 3}, O_{b, 4}}_{1 <= b <= m} (dim n = 4*m, col poles <= 0.25*n!)
    - Aux pool: L^{(4)} = {E_{b, 1}, E_{b, 2}, E_{b, 3}, E_{b, 4}}_{1 <= b <= m} -> M_{C_5} = I_m (x) anti_diag(1,1,1,1) in GL_{4m}(Z)!
    - Core rows: {E_{a, 5}^elim, E_{a, 6}^elim}_{1 <= a <= m} (2*m rows, 6+4=10 < 11 -> ZERO C_11 leak!)
    - Disjoint outer rows (2*m rows, 100% FREE zero C_5 since max(outer_ord, 4) = 4 < 5!):
      {E_{c, 1..outer_ord}} for c = m+1 .. m + 2m/outer_ord!
      When outer_ord == 4: max_pole = 1.5*m -> X_max = 1.5/4 = 0.375!!
    """
    assert (2 * m) % outer_ord == 0
    cols_tuples = [(b, s) for b in range(1, m + 1) for s in (1, 2, 3, 4)]
    n = 4 * m
    L4 = [(b, ro) for b in range(1, m + 1) for ro in (1, 2, 3, 4)]
    perm_idx = []
    for i in range(m):
        perm_idx.extend([4 * i + 3, 4 * i + 2, 4 * i + 1, 4 * i])

    raw_rows = []
    for a in range(1, m + 1):
        raw_rows.append({(a, 5): Fraction(1, 1)})
        raw_rows.append({(a, 6): Fraction(1, 1)})
    for c in range(m + 1, m + (2 * m) // outer_ord + 1):
        for ro in range(1, outer_ord + 1):
            raw_rows.append({(c, ro): Fraction(1, 1)})

    U_rows = []
    for ud in raw_rows:
        u_cur = dict(ud)
        c5_vec = [Fraction(0, 1)] * n
        for (ar, rr), val in u_cur.items():
            for j, (bc, sc) in enumerate(cols_tuples):
                cv = ck_cached(ar, rr, bc, sc, 5)
                if cv != 0:
                    c5_vec[j] += val * cv
        for idx_L, key_L in enumerate(L4):
            w_L = c5_vec[perm_idx[idx_L]]
            if w_L != 0:
                u_cur[key_L] = u_cur.get(key_L, Fraction(0, 1)) - w_L
                if u_cur[key_L] == 0:
                    del u_cur[key_L]
        U_rows.append(u_cur)
    cols = [{ct: Fraction(1, 1)} for ct in cols_tuples]
    return U_rows, cols


def make_J3zero_local_zero_coupling(m1: int, m2: int, m3: int, mode: str = "44_sym"):
    """
    Zero-Cross-Pole-Coupling Pure +-1 Local Isotropic Kernels on J_3=0 step functions (NO order >= 5 poles at all!!):
    - mode == '44_sym' (H8-Local44):
        [1..m1]: U_a = {E_3 - E_1, E_4 - E_2}, V_a = {O_4 + O_2, O_3 + O_1} (2x2 per pole, r7 = 2*m1)
        [m1+1..m2]: {E_1, E_2} x {O_1, O_2}
        [m2+1..m3]: {E_1} x {O_1}
    - mode == 'asym_1x3' (NEW 1-row x 3-col local isotropic block + disjoint outer {E_{c,1..4}}!):
        [1..m1]: U_a = {E_{a,4} - E_{a,2}} (1 row), V_a = {O_{a,2}, O_{a,4}, O_{a,1} + O_{a,3}} (3 cols! C_5 == 0, C_7 != 0, C_9 == 0!)
        [m1+1..m2]: {E_1, E_2} x {O_1, O_2}
        Disjoint outer (2*m1 rows, NO cols!): {E_{c, 1..4}} for c = m2+1 .. m2 + m1/2!
        Notice n = 3*m1 + 2*(m2-m1), max_pole = m2 + m1/2 -> at m2 = m1, X_max = 1.5*m1 / (3*m1) = 0.500 with MAX ORDER <= 4!
    """
    U_rows = []
    cols = []
    if mode == "44_sym":
        for a in range(1, m1 + 1):
            U_rows.append({(a, 3): Fraction(1, 1), (a, 1): Fraction(-1, 1)})
            U_rows.append({(a, 4): Fraction(1, 1), (a, 2): Fraction(-1, 1)})
            cols.append({(a, 4): Fraction(1, 1), (a, 2): Fraction(1, 1)})
            cols.append({(a, 3): Fraction(1, 1), (a, 1): Fraction(1, 1)})
        for b in range(m1 + 1, m2 + 1):
            for k in (1, 2):
                U_rows.append({(b, k): Fraction(1, 1)})
                cols.append({(b, k): Fraction(1, 1)})
        for c in range(m2 + 1, m3 + 1):
            U_rows.append({(c, 1): Fraction(1, 1)})
            cols.append({(c, 1): Fraction(1, 1)})
    elif mode == "asym_1x3":
        assert m1 % 2 == 0
        for a in range(1, m1 + 1):
            U_rows.append({(a, 4): Fraction(1, 1), (a, 2): Fraction(-1, 1)})
            cols.append({(a, 2): Fraction(1, 1)})
            cols.append({(a, 4): Fraction(1, 1)})
            cols.append({(a, 1): Fraction(1, 1), (a, 3): Fraction(1, 1)})
        for b in range(m1 + 1, m2 + 1):
            for k in (1, 2):
                U_rows.append({(b, k): Fraction(1, 1)})
                cols.append({(b, k): Fraction(1, 1)})
        for c in range(m2 + 1, m2 + m1 // 2 + 1):
            for ro in (1, 2, 3, 4):
                U_rows.append({(c, ro): Fraction(1, 1)})
    else:
        raise ValueError(mode)
    return U_rows, cols


def make_J3zero_1L_1C(m_col: int, m1_dbl: int = 0, outer_ord: int = 4, core_ords_single=(5,)):
    """
    Single-layer (kill C_5 ONLY!) Variant 1C on J_3=0 step functions:
    - Cols: V = {O_{b,1}, O_{b,2}}_{1..m_col} (n = 2*m_col)
    - Aux: L_2 = {E_{b,3}, E_{b,4}}_{1..m_col} ONLY (NO L_1 needed! {E_{b,1}, E_{b,2}} are NOT touched!)
      WAIT A SECOND! Because L_1 = {E_{b,1}, E_{b,2}} is NOT used as auxiliary pool on J_3=0 step functions,
      {E_{b,1}, E_{b,2}} are 100% FREE on the SAME poles 1..m_col (with 2+2=4 < 5 -> ZERO C_5!)!!
      That means we don't even need outer poles > m_col if we put {E_{b,1}} on 1..m_col -> X_max = 0.500!!
    """
    raw_rows = []
    for a in range(1, m1_dbl + 1):
        raw_rows.append({(a, 5): Fraction(1, 1)})
        raw_rows.append({(a, 6): Fraction(1, 1)})
    for a in range(m1_dbl + 1, m_col + 1):
        for ro in core_ords_single:
            raw_rows.append({(a, ro): Fraction(1, 1)})

    rem = 2 * m_col - len(raw_rows)
    assert rem >= 0
    if outer_ord == 0:
        # Use SAME-POLE free {E_{a, 1}} (and {E_{a, 2}}) on 1..m_col -> X_max = 0.500!!
        idx_add = 0
        for ro_free in (1, 2):
            for a in range(m_col, 0, -1):
                if idx_add < rem:
                    raw_rows.append({(a, ro_free): Fraction(1, 1)})
                    idx_add += 1
    else:
        assert rem % outer_ord == 0
        for c in range(m_col + 1, m_col + rem // outer_ord + 1):
            for ro in range(1, outer_ord + 1):
                raw_rows.append({(c, ro): Fraction(1, 1)})

    return elim_unimodular_on_V12_int(raw_rows, m_col, kill_C5=True, kill_C3=False)


if __name__ == "__main__":
    t_start = time.time()
    step_meta = verify_all_step_functions()
    out_data = {
        "step_functions_meta": step_meta,
        "route_2A_single_interval_34": [],
        "route_2B_min_denom_W234": [],
        "route_2C_W346_and_W3456": [],
    }

    print("\n====================================================================================", flush=True)
    print(" [Route 2A] Single Interval {3, 4}: (B_{p-7}, B_{p-9}) != (0, 0) Dual-Signal Kernels", flush=True)
    print("====================================================================================", flush=True)
    # 2A-1: Compare Variant 1C (pure B_{p-7}) vs MultiCore (5,7), (5,6,7), (5,6,7,8) on {3,4}:
    specs_2A_mc = [
        # Baseline 1C [0% ord6] for reference on same engine:
        ("34-Ref1C [pure Bp7: m_act=m, (5), outE12]",      16, 16, (5,),          2, (7,)),
        ("34-Ref1C [pure Bp7: m_act=m, (5), outE12]",      24, 24, (5,),          2, (7,)),
        # Disj79: Pure odd high orders {5, 7} on half of core poles -> X_max = 0.750 or full core poles -> X_max = 0.500!
        ("34-Disj79 [Odd(5,7) full m, Xm=0.50]",           12, 12, (5, 7),        2, (7, 9)),
        ("34-Disj79 [Odd(5,7) full m, Xm=0.50]",           20, 20, (5, 7),        2, (7, 9)),
        ("34-Disj79 [Odd(5,7) 50% m + outE12, Xm=0.75]",   16,  8, (5, 7),        2, (7, 9)),
        ("34-Disj79 [Odd(5,7) 50% m + outE12, Xm=0.75]",   24, 12, (5, 7),        2, (7, 9)),
        # Disj79: Triple orders {5, 6, 7} on 1/3 or 2/3 of core poles + outE12:
        ("34-Disj79 [Triple(5,6,7) 33% m + outE12]",       12,  4, (5, 6, 7),     2, (7, 9)),
        ("34-Disj79 [Triple(5,6,7) 33% m + outE12]",       24,  8, (5, 6, 7),     2, (7, 9)),
        ("34-Disj79 [Triple(5,6,7) 50% m + outE12]",       16,  8, (5, 6, 7),     2, (7, 9)),
        ("34-Disj79 [Triple(5,6,7) 50% m + outE12]",       24, 12, (5, 6, 7),     2, (7, 9)),
        ("34-Disj79 [Triple(5,6,7) 67% m, Xm=0.50!]",      18, 12, (5, 6, 7),     2, (7, 9)),
        # Disj79: Quad orders {5, 6, 7, 8} across full ratio grid up to n=60!
        ("34-Disj79 [Quad(5..8) 25% m + outE12]",          16,  4, (5, 6, 7, 8),  2, (7, 9)),
        ("34-Disj79 [Quad(5..8) 25% m + outE12]",          24,  6, (5, 6, 7, 8),  2, (7, 9)),
        ("34-Disj79 [Quad(5..8) 25% m + outE12]",          32,  8, (5, 6, 7, 8),  2, (7, 9)),
        ("34-Disj79 [Quad(5..8) 33% m + outE12]",          12,  4, (5, 6, 7, 8),  2, (7, 9)),
        ("34-Disj79 [Quad(5..8) 33% m + outE12]",          24,  8, (5, 6, 7, 8),  2, (7, 9)),
        ("34-Disj79 [Quad(5..8) 33% m + outE12]",          30, 10, (5, 6, 7, 8),  2, (7, 9)),
        ("34-Disj79 [Triple(5,6,7) 33% m + outE12]",       30, 10, (5, 6, 7),     2, (7, 9)),
        ("34-Disj79 [Quad(5..8) 20% m + outE12]",          20,  4, (5, 6, 7, 8),  2, (7, 9)),
        ("34-Disj79 [Quad(5..8) 20% m + outE12]",          30,  6, (5, 6, 7, 8),  2, (7, 9)),
        ("34-Disj79 [Quad(5..8) 50% m, Xm=0.50!]",         16,  8, (5, 6, 7, 8),  2, (7, 9)),
        ("34-Disj79 [Quad(5..8) 50% m, Xm=0.50!]",         24, 12, (5, 6, 7, 8),  2, (7, 9)),
    ]
    for lbl, mc, ma, cords, oo, tks in specs_2A_mc:
        U_r, C_c = make_disj79_1C_multicore(mc, ma, core_ords=cords, outer_ord=oo, kill_C3=True)
        out_data["route_2A_single_interval_34"].append(
            audit_general_disjunction(f"{lbl} n={2*mc}", U_r, C_c, I_34_IVALS, target_ks=tks, step_kills_J3=False)
        )

    # 2A-2: Cross-order difference E_5 +- E_7 + outE12 on {3,4}:
    for mc in [16, 24]:
        for a7, atag in [(Fraction(-1, 1), "E5-E7"), (Fraction(1, 1), "E5+E7")]:
            U_r, C_c = make_disj79_1C_cross_order_comb(mc, a7, outer_ord=2)
            out_data["route_2A_single_interval_34"].append(
                audit_general_disjunction(f"34-Disj79 [{atag} + outE12] n={2*mc}", U_r, C_c, I_34_IVALS, target_ks=(7, 9), step_kills_J3=False)
            )

    # 2A-3: 4th-order column S1234 confluent-Cauchy-unimodular kernels on {3,4} (full56 vs ord5-only 1C!):
    for m_s4 in [4, 6, 8]:
        for md, mtag in [
            ("full56", "34-S1234 [full (5,6)x(1..4), Xm=0.50]"),
            ("ord5_outE12", "34-S1234-1C [ord5 + outE12, NO ord6]"),
            ("ord5_core_outE1234", "34-S1234-1C [ord5 + outE1..4, Xm=0.625]"),
        ]:
            U_r, C_c = make_disj79_S1234_on_34(m_s4, mode=md)
            out_data["route_2A_single_interval_34"].append(
                audit_general_disjunction(f"{mtag} n={4*m_s4}", U_r, C_c, I_34_IVALS, target_ks=(7, 9), step_kills_J3=False)
            )

    print("\n====================================================================================", flush=True)
    print(" [Route 2B] Min-Denom J3=0 Dual-Interval w_{2,3,4} (c={2:5,3:-7,4:2}, d_max=4) + 1-Layer Kill-C5", flush=True)
    print("====================================================================================", flush=True)
    # 2B-1: Single-layer 1C on w_{2,3,4}^{(J_3=0)} (both same-pole free E1 [Xm=0.50!] and disjoint outer E1..4!):
    for mc in [12, 20, 28]:
        # Same-pole free E1 + E5^elim -> X_max = 0.500, NO order 6, NO C_9 (works for BOTH Bp7 and Disj79!):
        U_r, C_c = make_J3zero_1L_1C(mc, m1_dbl=0, outer_ord=0, core_ords_single=(5,))
        out_data["route_2B_min_denom_W234"].append(
            audit_general_disjunction(f"W234-1L [SamePole E1+E5, Xm=0.50] n={2*mc}", U_r, C_c, W_234_J3ZERO_IVALS, target_ks=(7, 9), step_kills_J3=True)
        )
        # Disjoint outer E1..4:
        U_r2, C_c2 = make_J3zero_1L_1C(mc, m1_dbl=0, outer_ord=4, core_ords_single=(5,))
        out_data["route_2B_min_denom_W234"].append(
            audit_general_disjunction(f"W234-1L [Core E5 + OutE1..4, Xm=0.625] n={2*mc}", U_r2, C_c2, W_234_J3ZERO_IVALS, target_ks=(7, 9), step_kills_J3=True)
        )

    # 2B-2: High-compression X_max = 1/3 = 0.3333 Anti-Diagonal Unimodular S123 & X_max = 0.375 S1234 on w_{2,3,4}^{(J_3=0)}!
    for m_3 in [8, 12, 16]:
        for md, mtag, tks in [
            ("Xm033_E156",     "W234-S123 [E1,E5,E6 x O1..3, Xm=0.333!]", (7, 9)),
            ("Xm033_E157",     "W234-S123 [E1,E5,E7 x O1..3, Xm=0.333!]", (7, 9)),
            ("Xm042_E15_out4", "W234-S123 [E1,E5+Out4, NO ord6, Xm=0.417]", (7,)),
            ("Xm050_E15_out2", "W234-S123 [E1,E5+Out2, NO ord6, Xm=0.500]", (7,)),
        ]:
            U_r, C_c = make_J3zero_S123_unimodular(m_3, mode=md)
            out_data["route_2B_min_denom_W234"].append(
                audit_general_disjunction(f"{mtag} n={3*m_3}", U_r, C_c, W_234_J3ZERO_IVALS, target_ks=tks, step_kills_J3=True)
            )

    for m_4 in [6, 10, 14]:
        U_r, C_c = make_J3zero_S1234_unimodular(m_4, outer_ord=4)
        out_data["route_2B_min_denom_W234"].append(
            audit_general_disjunction(f"W234-S1234 [E5,E6+Out4 x O1..4, Xm=0.375!] n={4*m_4}", U_r, C_c, W_234_J3ZERO_IVALS, target_ks=(7, 9), step_kills_J3=True)
        )

    # 2B-3: Zero-cross-pole-coupling local +-1 isotropic kernels on w_{2,3,4}^{(J_3=0)}:
    for m1, m2, m3 in [(6, 12, 16), (10, 10, 10), (8, 16, 20)]:
        U_loc, C_loc = make_J3zero_local_zero_coupling(m1, m2, m3, mode="44_sym")
        out_data["route_2B_min_denom_W234"].append(
            audit_general_disjunction(f"W234-Local44 [{m1}:{m2}:{m3}] n={len(C_loc)}", U_loc, C_loc, W_234_J3ZERO_IVALS, target_ks=(7, 9), step_kills_J3=True)
        )
    for m1, m2 in [(8, 8), (8, 12), (12, 12)]:
        U_asym, C_asym = make_J3zero_local_zero_coupling(m1, m2, m2, mode="asym_1x3")
        out_data["route_2B_min_denom_W234"].append(
            audit_general_disjunction(f"W234-LocalAsym1x3 [{m1}:{m2}, ord<=4] n={len(C_asym)}", U_asym, C_asym, W_234_J3ZERO_IVALS, target_ks=(7,), step_kills_J3=True)
        )

    print("\n====================================================================================", flush=True)
    print(" [Route 2C] Compact w_{3,4,6}^{(J3=0)} (mu=1/6) & Dual-Zero w_{3,4,5,6} (mu=3/20, J~2=J3=0)", flush=True)
    print("====================================================================================", flush=True)
    for sname, sivals in [("W346", W_346_J3ZERO_IVALS), ("W3456", W_3456_IVALS)]:
        # S123 X_max = 1/3 = 0.3333 (newly unlocked by (B_{p-7}, B_{p-9}) disjunction!):
        for m_3 in [8, 12, 16]:
            U_r, C_c = make_J3zero_S123_unimodular(m_3, mode="Xm033_E156")
            out_data["route_2C_W346_and_W3456"].append(
                audit_general_disjunction(f"{sname}-S123 [E1,E5,E6, Xm=0.333!] n={3*m_3}", U_r, C_c, sivals, target_ks=(7, 9), step_kills_J3=True)
            )
        # S1234 X_max = 0.375 (newly unlocked by (B_{p-7}, B_{p-9}) disjunction!):
        for m_4 in [6, 10]:
            U_r, C_c = make_J3zero_S1234_unimodular(m_4, outer_ord=4)
            out_data["route_2C_W346_and_W3456"].append(
                audit_general_disjunction(f"{sname}-S1234 [E5,E6+Out4, Xm=0.375!] n={4*m_4}", U_r, C_c, sivals, target_ks=(7, 9), step_kills_J3=True)
            )
        # Same-pole 1-layer E1+E5 (X_max = 0.500, NO order 6!):
        for mc in [12, 18]:
            U_r, C_c = make_J3zero_1L_1C(mc, m1_dbl=0, outer_ord=0, core_ords_single=(5,))
            out_data["route_2C_W346_and_W3456"].append(
                audit_general_disjunction(f"{sname}-1L [SamePole E1+E5, Xm=0.50] n={2*mc}", U_r, C_c, sivals, target_ks=(7, 9), step_kills_J3=True)
            )
        # New LocalAsym1x3 (max order <= 4, zero cross-pole coupling, works for pure B_{p-7} too!):
        for m1, m2 in [(8, 8), (8, 14), (6, 15)]:
            U_asym, C_asym = make_J3zero_local_zero_coupling(m1, m2, m2, mode="asym_1x3")
            out_data["route_2C_W346_and_W3456"].append(
                audit_general_disjunction(f"{sname}-LocalAsym1x3 [{m1}:{m2}, ord<=4] n={len(C_asym)}", U_asym, C_asym, sivals, target_ks=(7,), step_kills_J3=True)
            )

    out_p = str(__import__("pathlib").Path(__file__).resolve().parent / "out_25_task2_bp7bp9.json")
    with open(out_p, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2)
    print(f"\nCompleted full Task 25.2 audit in {time.time() - t_start:.1f}s! Saved to {out_p}", flush=True)
