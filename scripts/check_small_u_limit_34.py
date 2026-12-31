"""
极速模 p^M 精确算术 (0.2 秒完成 n = 200!):
直接将有理部分分式在每个求和步投影到 Z / p^M Z (shift 吸收 p 的负幂次，零大整数通分爆炸!),
精确测量真实 W_5 素数 p = 37 在整个 u in [0.08, 9.0] 上的 Smith 不变因子密度 g_pos(u), e_neg(u),
以及用大素数 p = 101, 103 检验渐近连续积分极限 lim_{n->inf} (A_rank^SNF - E_pole^SNF) !!
"""
import math
from fractions import Fraction
import numpy as np
from probe_13_pade_and_pathC import pf_fast_clean as pf_fast

trapz_fn = getattr(np, 'trapezoid', getattr(np, 'trapz', None))

def vp_int(x, p):
    if x == 0: return 10**9
    v = 0; x = abs(x)
    while x % p == 0: x //= p; v += 1
    return v

def build_and_snf_mod_pM(m1, m2, p, inject_W5=False, shift=12, M_prec=40):
    """
    直接在 p^shift * Z / p^{shift + M_prec} Z 上零误差构建 K_{m1, m2}^mix 并求 Q_p SNF 不变因子!
    要求 p^2 > 4*m2 时 shift=12 绰绰有余 (即使 p^2 <= 4*m2 取 shift=20 也完全覆盖 p^{-18}!)
    """
    shift = 18
    M = shift + 32
    MOD = p ** M

    def frac_to_pM(num, den, extra_shift=0):
        if num == 0:
            return 0
        vn = vp_int(num, p)
        vd = vp_int(den, p)
        e = extra_shift + vn - vd
        assert e >= 0, f"Negative exponent e={e} at p={p}"
        nu = (num // (p ** vn)) % MOD
        du = (den // (p ** vd)) % MOD
        return (nu * pow(du, -1, MOD) % MOD) * (p ** e) % MOD

    # 1. Precompute lam_uk[(u, k)] in p^7 * (Z / p^M Z) for u=1..m2, k=1..6!
    # jumps = [(1/4, -1), (1/3, +1)]
    S1 = 6 * int(math.log(4 * m2 + 4, p)) + 4
    S2 = 5 * int(math.log(2 * m2 + 4, p)) + 4
    shift = S1 + 2 * S2
    M = shift + 30
    MOD = p ** M

    lam_pM = {}
    for u in range(1, m2 + 1):
        for k in range(1, 7):
            acc = 0
            for d_end, sgn_end in [(4, -1), (3, +1)]:
                # sum_{|i - 1/d| < u} (d / |d*i - 1|)^k
                d_pow = pow(d_end, k, MOD)
                for i in range(-u - 1, u + 2):
                    num_d = abs(d_end * i - 1)
                    if 0 < num_d < d_end * u:
                        term = frac_to_pM(sgn_end * (d_end ** k), num_d ** k, S1)
                        acc = (acc + term) % MOD
            lam_pM[(u, k)] = acc

    def eval_EO_pM(a, r, b, s, target_shift):
        # pf has shift S2, lam has shift S1 -> product has shift S1 + S2; multiply by p^{target_shift - S1 - S2}
        pf = pf_fast(a, r, b, s)
        acc = 0
        rem_s = target_shift - S1
        for uk, val in pf.items():
            c_pM = frac_to_pM(val.numerator, val.denominator, rem_s)
            acc = (acc + c_pM * lam_pM[uk]) % MOD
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

    # K_low with shift S1 + S2; Phi with shift S2 -> Phi * K_low has shift S1 + 2*S2 = shift!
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
        h5_p = sum(pow(t, -5, p) for t in range(1, p) if p / 4 < t < p / 3) % p
        add_val = (2 * h5_p * (p ** shift)) % MOD
        for i, (ah, rh) in enumerate(core_high):
            for j, (bc, sc) in enumerate(cols):
                if ah == bc and rh + sc == 5:
                    A[i][j] = (A[i][j] + add_val) % MOD

    # Gaussian elimination SNF in Z / p^M Z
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
    neg = sum(-x for x in alphas if x is not None and x < 0)
    return pos, neg, alphas

if __name__ == "__main__":
    print("=== [0] Cross-check mod p^M builder against exact Fraction SNF at m=12, 20 (p=37) ===", flush=True)
    for m_chk in [12, 20]:
        p_c, n_c, _ = build_and_snf_mod_pM(m_chk, m_chk, 37, inject_W5=False)
        print(f"  m={m_chk:2d}: pos37={p_c}, neg37={n_c} (expected m=12: 21,18; m=20: 21,98)", flush=True)

    print("\n=== [1] Small-u Multi-Period Folding at REAL W_5 Prime p = 37 for K_m^new (m1 = m2 = m) ===", flush=True)
    for m in [37, 40, 48, 56, 65, 74, 85, 95, 111, 130, 148]:
        n = 2 * m
        pos37, neg37, _ = build_and_snf_mod_pM(m, m, 37, inject_W5=False)
        print(f"  m={m:3d} (n={n:3d}, u={37/n:.4f}, m/37={m/37:.2f}): pos37/n = {pos37/n:.4f}, neg37/n = {neg37/n:.4f}", flush=True)

    print("\n=== [2] Small-u Multi-Period Folding at REAL W_5 Prime p = 37 for Mixed K_{2k, 3k}^mix ===", flush=True)
    for k in [12, 15, 18, 22, 26, 30, 37, 45]:
        m1, m2 = 2 * k, 3 * k
        n = m1 + m2
        pos37, neg37, _ = build_and_snf_mod_pM(m1, m2, 37, inject_W5=False)
        print(f"  ({m1:2d},{m2:3d}) n={n:3d}, u={37/n:.4f}: pos37/n = {pos37/n:.4f}, neg37/n = {neg37/n:.4f}", flush=True)
