"""
黄金比例冠军 m1 : m2 = 3 : 4 (m1 = 3k, m2 = 4k, n = 7k) 全量收官核验脚本:
1. 检验所有 k = 1..20 中使 q = 84*k + 1 为素数的 Bachmann Lemma 3 模 q 分解:
   验证 det(V(S_q)) mod q != 0 (理论 100% 定理) 与 det(U^mix(S_q)) mod q != 0!
2. 对 k = 2, 3, 4, 6, 8, 10, 11, 12 (即 n = 14, 21, 28, 42, 56, 70, 77, 84):
   计算全素数精确 SNF 极点成本 E_SNF、精确 W_5 秩亏收益 A_W5、120 位 mpmath 真实阿基米德率 C_inf，
   以及真实有限维总净盈余 Total_Surplus(n) = A_W5 - E_SNF - C_inf !!
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
from check_small_u_limit_34 import build_and_snf_mod_pM, pf_fast
from devil_advocate_verification import compute_mpmath_c_inf_34

print("=== [1] Non-Singularity mod q = 84*k + 1 for Champion Mixed Kernel K_{3k, 4k}^mix (n = 7k) ===", flush=True)
for k in range(1, 26):
    q = 84 * k + 1
    if not sp.isprime(q):
        continue
    m1, m2 = 3 * k, 4 * k
    n = 7 * k
    Sq = list(range(21 * k + 1, 28 * k + 1))
    assert len(Sq) == n

    def E_mod(a, r, t):
        return (pow(t + a, -r, q) + ((-1) ** r) * pow(t - a, -r, q)) % q
    def O_mod(b, s, t):
        return (pow(t + b, -s, q) - ((-1) ** s) * pow(t - b, -s, q)) % q

    cols = [(b, s) for b in range(1, m1 + 1) for s in (1, 2)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    core_high = [(a, r) for a in range(1, m1 + 1) for r in (3, 4)]
    low_pool = [(b, r) for b in range(1, m1 + 1) for r in (1, 2)] + [(c, 2) for c in range(m1 + 1, m2 + 1)]
    outer_main = [(c, 1) for c in range(m1 + 1, m2 + 1)]

    V_mat = np.array([[O_mod(b, s, t) for t in Sq] for (b, s) in cols], dtype=np.int64)
    E_low = np.array([[E_mod(a, r, t) for t in Sq] for (a, r) in low_pool], dtype=np.int64)
    E_high = np.array([[E_mod(a, r, t) for t in Sq] for (a, r) in core_high], dtype=np.int64)
    E_out = np.array([[E_mod(c, 1, t) for t in Sq] for (c, _) in outer_main], dtype=np.int64)

    Phi_q = np.zeros((2 * m1, n), dtype=np.int64)
    for i, (a, r) in enumerate(core_high):
        ptr = 0
        for b in range(1, m1 + 1):
            for s_opp in (2, 1):
                tot = -sum((v for (u, kw), v in pf_fast(a, r, b, s_opp).items() if kw == 3), Fraction(0))
                Phi_q[i, ptr] = (tot.numerator * pow(tot.denominator, -1, q)) % q
                ptr += 1
        for c in range(m1 + 1, m2 + 1):
            tot = -sum((v for (u, kw), v in pf_fast(a, r, c, 1).items() if kw == 3), Fraction(0))
            Phi_q[i, ptr] = (tot.numerator * pow(tot.denominator, -1, q)) % q
            ptr += 1

    U_top = (E_high + Phi_q @ E_low) % q
    U_mat = np.vstack([U_top, E_out]) % q

    # Fast modular rank/det check over GF(q) via Gaussian elimination mod q!
    def det_mod_q(M_arr, mod_q):
        A = [row[:] for row in M_arr.tolist()]
        sz = len(A)
        d = 1
        for idx in range(sz):
            piv = -1
            for r_i in range(idx, sz):
                if A[r_i][idx] % mod_q != 0:
                    piv = r_i; break
            if piv == -1:
                return 0
            if piv != idx:
                A[idx], A[piv] = A[piv], A[idx]
                d = (-d) % mod_q
            pv = A[idx][idx] % mod_q
            d = (d * pv) % mod_q
            inv_pv = pow(pv, -1, mod_q)
            for r_i in range(idx + 1, sz):
                f = (A[r_i][idx] * inv_pv) % mod_q
                if f != 0:
                    row_r = A[r_i]; row_k = A[idx]
                    for c_j in range(idx, sz):
                        row_r[c_j] = (row_r[c_j] - f * row_k[c_j]) % mod_q
        return d

    d_U = det_mod_q(U_mat, q)
    d_V = det_mod_q(V_mat, q)
    print(f"  k={k:2d} (n={n:3d}), q=84k+1={q:4d} (prime): det(U^mix) mod q = {d_U:4d} ({'!=0' if d_U!=0 else 'ZERO!'}), det(V) mod q = {d_V:4d} ({'!=0' if d_V!=0 else 'ZERO!'})", flush=True)

print("\n=== [2] Full-Prime-Sum + 120-digit mpmath Finite-n Breakthrough Table for K_{3k, 4k}^mix (n = 7k) ===", flush=True)
print(f"{'(m1,m2)':>9s} | {'n':>3s} | {'A_gt4m2':>8s} | {'A_W5(all)':>10s} | {'E_SNF(all)':>10s} | {'A_W5 - E_SNF':>13s} | {'C_inf(120d)':>11s} | {'Total Surp':>11s}", flush=True)
for k in [2, 3, 4, 6, 8, 10, 11, 12]:
    m1, m2 = 3 * k, 4 * k
    n = 7 * k
    e_snf_s = 0.0
    a_ov_s = 0.0
    for p in sp.primerange(2, 4 * m2 + 1):
        _, neg_real, _ = build_and_snf_mod_pM(m1, m2, p, inject_W5=False)
        e_snf_s += neg_real * math.log(p)
        if p > m2:
            pos_w5, _, _ = build_and_snf_mod_pM(m1, m2, p, inject_W5=True)
            a_ov_s += pos_w5 * math.log(p)
    a_gt4_s = 0.0
    for p in sp.primerange(4 * m2 + 1, 12 * n + 10):
        sp_len = (p - 1) // 3 - (p // 4)
        if n > sp_len:
            a_gt4_s += (n - sp_len) * math.log(p)
    nn = float(n * n)
    a_gt4 = a_gt4_s / nn
    a_all = (a_gt4_s + a_ov_s) / nn
    e_all = e_snf_s / nn
    c_inf = compute_mpmath_c_inf_34(m1, m2, dps=120)
    surp = a_all - e_all - c_inf
    print(f"({m1:2d},{m2:2d})   | {n:3d} | {a_gt4:8.4f} | {a_all:10.4f} | {e_all:10.4f} | {a_all - e_all:+13.4f} | {c_inf:+11.6f} | {surp:+11.5f}", flush=True)
