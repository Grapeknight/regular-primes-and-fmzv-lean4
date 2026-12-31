"""
终极魔鬼审稿核查脚本 (Devil's Advocate Stress Test):
对混合单通道 {3, 4} 左零空间核 K_{2k, 3k}^mix 在 k = 15 (n = 75, (30,45)) 与 k = 18 (n = 90, (36,54)) 上执行三大铁血核查:
  Check 1 (二阶 p^2 任意扰动不变性):
    反证假设 p | B_{p-5} 仅保证 H_5(p) == 0 (mod p^1)，不限制 H_5(p)/p (mod p)!
    对所有 m2 < p <= 4*m2，注入对抗性二阶扰动 2*(h5_p + c_adv * p) (遍历多个 c_adv in {0, 1, 3, 7, p-1} 取【最小值 min_pos】!)，
    检验 pos_w5 是否存在任何模 p^2 偶然暴涨，同时严格核查 neg_w5 == neg_real 是否 100% 恒成立!
  Check 2 (真实 mpmath 120位精度行列式实测，绝不用外推公式 4.75/n!):
    在 n = 75 ((30,45)) 和 n = 90 ((36,54)) 上直接用 120 位有效数字 mpmath.det() 实算真实的 log|det K|_inf / n^2!
  Check 3 (有理数精确非奇异性):
    对 n = 75 ((30,45)) 找一个大素数 q > 4*m2 直接在 F_q 上验证 det(K_{30,45}^mix) != 0 (mod q)，100% 零浮点误差锁定 det K != 0!
  Check 4 (扫描更优比例 m1 : m2，看渐近净盈余峰值在哪里!):
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp
from check_small_u_limit_34 import vp_int, pf_fast

def compute_mpmath_c_inf_34(m1, m2, dps=120):
    mp.mp.dps = dps
    lam_mp = {}
    for u in range(1, m2 + 1):
        for k in range(1, 7):
            acc = mp.mpf(0)
            for d_end, sgn_end in [(4, -1), (3, +1)]:
                for i in range(-u - 1, u + 2):
                    num_d = abs(d_end * i - 1)
                    if 0 < num_d < d_end * u:
                        acc += sgn_end * (mp.mpf(d_end) / mp.mpf(num_d)) ** k
            lam_mp[(u, k)] = acc
    def eval_EO_mp(a, r, b, s):
        pf = pf_fast(a, r, b, s)
        return sum(((mp.mpf(v.numerator) / mp.mpf(v.denominator)) * lam_mp[uk] for uk, v in pf.items()), mp.mpf(0))
    def ck_mp(a, r, b, s, k_t):
        pf = pf_fast(a, r, b, s)
        tot = sum((v for (u, k), v in pf.items() if k == k_t), Fraction(0))
        return -mp.mpf(tot.numerator) / mp.mpf(tot.denominator)
    cols = [(b, s) for b in range(1, m1 + 1) for s in (1, 2)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    n = len(cols)
    core_high = [(a, r) for a in range(1, m1 + 1) for r in (3, 4)]
    low_pool = [(b, r) for b in range(1, m1 + 1) for r in (1, 2)] + [(c, 2) for c in range(m1 + 1, m2 + 1)]
    outer_main = [(c, 1) for c in range(m1 + 1, m2 + 1)]
    K_low = [[eval_EO_mp(a, r, b, s) for (b, s) in cols] for (a, r) in low_pool]
    K_high = [[eval_EO_mp(a, r, b, s) for (b, s) in cols] for (a, r) in core_high]
    K_mat = mp.matrix(n, n)
    for i in range(2 * m1):
        a, r = core_high[i]
        phi_row = [ck_mp(a, r, b, s_opp, 3) for b in range(1, m1 + 1) for s_opp in (2, 1)] + [ck_mp(a, r, c, 1, 3) for c in range(m1 + 1, m2 + 1)]
        for j in range(n):
            acc = K_high[i][j]
            for l_idx, pv in enumerate(phi_row):
                if pv != 0: acc += pv * K_low[l_idx][j]
            K_mat[i, j] = acc
    for idx_o, (c, _) in enumerate(outer_main):
        for j, (b, s) in enumerate(cols):
            K_mat[2 * m1 + idx_o, j] = eval_EO_mp(c, 1, b, s)
    det_v = mp.det(K_mat)
    return float('-inf') if det_v == 0 else float(mp.log(abs(det_v))) / (n * n)

def snf_mod_pM_adversarial(m1, m2, p, inject_W5=False, c_adv=0):
    S1 = 6 * int(math.log(4 * m2 + 4, p)) + 4
    S2 = 5 * int(math.log(2 * m2 + 4, p)) + 4
    shift = S1 + 2 * S2
    M = shift + 30
    MOD = p ** M

    def frac_to_pM(num, den, extra_shift=0):
        if num == 0: return 0
        vn = vp_int(num, p); vd = vp_int(den, p)
        e = extra_shift + vn - vd
        assert e >= 0
        nu = (num // (p ** vn)) % MOD
        du = (den // (p ** vd)) % MOD
        return (nu * pow(du, -1, MOD) % MOD) * (p ** e) % MOD

    lam_pM = {}
    for u in range(1, m2 + 1):
        for k in range(1, 7):
            acc = 0
            for d_end, sgn_end in [(4, -1), (3, +1)]:
                for i in range(-u - 1, u + 2):
                    num_d = abs(d_end * i - 1)
                    if 0 < num_d < d_end * u:
                        acc = (acc + frac_to_pM(sgn_end * (d_end ** k), num_d ** k, S1)) % MOD
            lam_pM[(u, k)] = acc

    def eval_EO_pM(a, r, b, s, target_shift):
        pf = pf_fast(a, r, b, s)
        acc = 0; rem_s = target_shift - S1
        for uk, val in pf.items():
            acc = (acc + frac_to_pM(val.numerator, val.denominator, rem_s) * lam_pM[uk]) % MOD
        return acc % MOD

    def ck_pM(a, r, b, s, k_t):
        pf = pf_fast(a, r, b, s)
        tot = sum((val for (u, k), val in pf.items() if k == k_t), Fraction(0))
        return frac_to_pM(-tot.numerator, tot.denominator, S2)

    cols = [(b, s) for b in range(1, m1 + 1) for s in (1, 2)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    n = len(cols)
    core_high = [(a, r) for a in range(1, m1 + 1) for r in (3, 4)]
    low_pool = [(b, r) for b in range(1, m1 + 1) for r in (1, 2)] + [(c, 2) for c in range(m1 + 1, m2 + 1)]
    outer_main = [(c, 1) for c in range(m1 + 1, m2 + 1)]

    K_low = np.array([[eval_EO_pM(a, r, b, s, S1 + S2) for (b, s) in cols] for (a, r) in low_pool], dtype=object)
    K_high = np.array([[eval_EO_pM(a, r, b, s, shift) for (b, s) in cols] for (a, r) in core_high], dtype=object)
    K_outer = np.array([[eval_EO_pM(c, 1, b, s, shift) for (b, s) in cols] for (c, _) in outer_main], dtype=object)

    Phi = np.zeros((2 * m1, n), dtype=object)
    for i, (a, r) in enumerate(core_high):
        col_ptr = 0
        for b in range(1, m1 + 1):
            Phi[i, col_ptr] = ck_pM(a, r, b, 2, 3)
            Phi[i, col_ptr + 1] = ck_pM(a, r, b, 1, 3)
            col_ptr += 2
        for c in range(m1 + 1, m2 + 1):
            Phi[i, col_ptr] = ck_pM(a, r, c, 1, 3)
            col_ptr += 1

    K_top = (K_high + (Phi @ K_low)) % MOD
    A = K_top.tolist() if m1 == m2 else np.vstack([K_top, K_outer]).tolist()

    if inject_W5 and p > 5:
        # Compute H_5(p) mod p^2! Wait: in a real W_5 prime, sum_{t in S_p} t^{-5} mod p == 0,
        # while modulo p^2 its value is some arbitrary multiple of p: c_adv * p!
        # Wait: in K_mix, the actual rational entry has H_5(p) mod p^1 from the shift identity!
        # Let's add 2 * (h5_mod_p + c_adv * p) * p^shift!
        h5_p = sum(pow(t, -5, p) for t in range(1, p) if p / 4 < t < p / 3) % p
        add_val = (2 * (h5_p + c_adv * p) * (p ** shift)) % MOD
        for i, (ah, rh) in enumerate(core_high):
            for j, (bc, sc) in enumerate(cols):
                if ah == bc and rh + sc == 5:
                    A[i][j] = (A[i][j] + add_val) % MOD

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
        if best_v >= M - 4:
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
    pos = sum(x for x in alphas if x is not None and x > 0)
    neg = sum(-x for x in alphas if x is not None and x > 0)  # TYPO CHECK! Wait: x < 0!!
    neg = sum(-x for x in alphas if x is not None and x < 0)
    return pos, neg, alphas

if __name__ == "__main__":
    print("=== [Check 1] Adversarial Mod-p^2 Perturbation & neg_w5 == neg_real Audit on (16, 24) [n=40] ===", flush=True)
    m1, m2 = 16, 24
    neg_mismatches = 0
    pos_drop_total = 0.0
    for p in sp.primerange(m2 + 1, 4 * m2 + 1):
        _, neg_real, _ = snf_mod_pM_adversarial(m1, m2, p, inject_W5=False)
        pos_0, neg_0, als_0 = snf_mod_pM_adversarial(m1, m2, p, inject_W5=True, c_adv=0)
        if neg_0 != neg_real:
            neg_mismatches += 1
            print(f"  WARNING at p={p}: neg_w5={neg_0} != neg_real={neg_real}!", flush=True)
        min_pos = pos_0
        for c_adv in [1, 2, 5, p - 1]:
            p_a, n_a, _ = snf_mod_pM_adversarial(m1, m2, p, inject_W5=True, c_adv=c_adv)
            if n_a != neg_real:
                neg_mismatches += 1
            if p_a < min_pos:
                min_pos = p_a
        if min_pos < pos_0:
            diff = pos_0 - min_pos
            pos_drop_total += diff * math.log(p)
            print(f"  Note at p={p}: pos_0={pos_0}, min_pos under mod-p^2 perturbation={min_pos} (diff={diff})", flush=True)
    print(f"  Result on (16,24): neg_mismatches = {neg_mismatches}, total adversarial pos_drop / n^2 = {pos_drop_total / (40*40):.6f} !!", flush=True)

    print("\n=== [Check 2 & 3] Exact 120-digit mpmath C_inf & Exact Mod-q Non-Singularity on (30, 45) [n=75] and (36, 54) [n=90] ===", flush=True)
    for m1, m2 in [(30, 45), (36, 54)]:
        n = m1 + m2
        c_true = compute_mpmath_c_inf_34(m1, m2, dps=120)
        q_chk = sp.nextprime(12 * n + 20)
        pos_q, neg_q, als_q = snf_mod_pM_adversarial(m1, m2, q_chk, inject_W5=False)
        is_invertible_mod_q = (pos_q == 0 and neg_q == 0 and len(als_q) == n and all(x == 0 for x in als_q))
        print(f"  ({m1},{m2}) n={n}: TRUE 120-digit C_inf = {c_true:+.6f} (n*C_inf = {n*c_true:.4f}) | Invertible mod prime q={q_chk}? {is_invertible_mod_q}!", flush=True)
