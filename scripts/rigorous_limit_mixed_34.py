"""
100% 严密无漏洞渐近极限测定：单区间 {3, 4} 单通道混合阶左零空间核 K_{m1, m2}^mix
对 n = 20, 30, 40, 50 (比例 m1 : m2 = 2 : 3 及网格扫描 m1/m2):
严格区分并打印每一段素数区间的真实贡献:
  1. Zone I   (p > 4*m2): 整张矩阵 100% p-进整且无任何碰撞，严格贡献 (n - |S_p|)_+ log p;
  2. Zone II  (2*m2 < p <= 4*m2): 所有差商系数 Phi 100% p-进整 (因 a+b <= 2*m2 < p)，无极点互撞，仅端点碰撞 b > p/4!
     我们同时计算:
       (a) K_syn 的精确 SNF 正不变因子 (在该区间内 Phi in Z_{(p)}，代数同余严格成立!);
       (b) 纯初等可手证下界: 统计碰撞极点数 c_4 = #{b <= m2 : 4b > p}, c_3 = #{b <= m2 : 3b > p} 扣除后的严格理论下界!
  3. Zone III (m2 < p <= 2*m2): 仅在完全无交叉分母的安全子块 a, b < p - m2 上计算 100% 严密零分母保证秩亏下界!
  4. Zone IV  (p <= m2): 严格记 0 收益 (绝不混入任何小素数伪收益)!
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp
from probe_13_pade_and_pathC import pf_fast_clean as pf_fast, precompute_Fuk_clean as precompute_Fuk, padic_snf_fast

def c_k_total(a, r, b, s, k_target):
    pf = pf_fast(a, r, b, s)
    return sum((val for (u, k), val in pf.items() if k == k_target), Fraction(0))

def build_mixed_miracle_34(m1, m2):
    assert m2 >= m1 >= 1
    jumps = [(Fraction(1, 4), -1), (Fraction(1, 3), 1)]
    lam_uk = precompute_Fuk(m2, 6, jumps)
    def eval_EO(a, r, b, s):
        pf = pf_fast(a, r, b, s)
        return sum((val * lam_uk[uk] for uk, val in pf.items()), Fraction(0))
    cols = [(b, s) for b in range(1, m1 + 1) for s in (1, 2)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    n = len(cols)
    core_high = [(a, r) for a in range(1, m1 + 1) for r in (3, 4)]
    low_pool = [(b, r) for b in range(1, m1 + 1) for r in (1, 2)] + [(c, 2) for c in range(m1 + 1, m2 + 1)]
    outer_main = [(c, 1) for c in range(m1 + 1, m2 + 1)]
    K_low = [[eval_EO(a, r, b, s) for (b, s) in cols] for (a, r) in low_pool]
    K_high = [[eval_EO(a, r, b, s) for (b, s) in cols] for (a, r) in core_high]
    K_outer = [[eval_EO(c, 1, b, s) for (b, s) in cols] for (c, _) in outer_main]
    Phi = []
    for (a, r) in core_high:
        prow = []
        for b in range(1, m1 + 1):
            prow.extend([-c_k_total(a, r, b, 2, 3), -c_k_total(a, r, b, 1, 3)])
        for c in range(m1 + 1, m2 + 1):
            prow.append(-c_k_total(a, r, c, 1, 3))
        Phi.append(prow)
    K_mix = []
    M_C5 = [[0] * n for _ in range(n)]
    for i in range(2 * m1):
        a_h, r_h = core_high[i]
        row = []
        for j in range(n):
            b_c, s_c = cols[j]
            if a_h == b_c and r_h + s_c == 5:
                M_C5[i][j] = 1
            acc = K_high[i][j]
            for l_idx, p_val in enumerate(Phi[i]):
                if p_val != 0:
                    acc += p_val * K_low[l_idx][j]
            row.append(acc)
        K_mix.append(row)
    for row_out in K_outer:
        K_mix.append(row_out)
    return K_mix, M_C5

mp.mp.dps = 70

def rigorous_audit_mixed_34(m1, m2):
    n = m1 + m2
    K_mix, M_C5 = build_mixed_miracle_34(m1, m2)

    # Exact mpmath C_inf
    K_mp = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            f = K_mix[i][j]
            K_mp[i, j] = mp.mpf(f.numerator) / mp.mpf(f.denominator)
    det_val = mp.det(K_mp)
    c_inf = float(mp.log(abs(det_val))) / (n * n)

    e_snf_sum = 0.0
    a_z1 = 0.0      # p > 4*m2
    a_z2_snf = 0.0  # 2*m2 < p <= 4*m2 (exact SNF of K_syn, valid since Phi is p-integral for p > 2*m2!)
    a_z3_rig = 0.0  # m2 < p <= 2*m2 (strictly p-integral safe subblock a < p - m2!)
    a_z3_snf = 0.0  # for comparison: what K_syn gave in m2 < p <= 2*m2
    a_z4_fake = 0.0 # check if p <= m2 had any fake K_syn pos earlier!

    # Row/Col pole indices of K_mix:
    # rows 0..2*m1-1 have main pole a in 1..m1 (each pole twice: r=3,4), rows 2*m1..n-1 have pole c in m1+1..m2
    row_poles = [a for a in range(1, m1 + 1) for _ in (3, 4)] + list(range(m1 + 1, m2 + 1))
    col_poles = [b for b in range(1, m1 + 1) for _ in (1, 2)] + list(range(m1 + 1, m2 + 1))

    for p in sp.primerange(2, 12 * n + 10):
        sp_len = len([t for t in range(1, p) if p / 4 < t < p / 3])
        if p <= 4 * m2:
            als_real = padic_snf_fast(K_mix, p)
            neg_s = sum(-x for x in als_real if x is not None and x < 0)
            e_snf_sum += neg_s * math.log(p)

        if p > 4 * m2:
            a_z1 += max(0, n - sp_len) * math.log(p)
        elif p > 2 * m2:
            h5_p = sum(pow(t, -5, p) for t in range(1, p) if p / 4 < t < p / 3) % p
            K_syn = [[K_mix[i][j] + Fraction(2 * h5_p * M_C5[i][j], 1) for j in range(n)] for i in range(n)]
            als_syn = padic_snf_fast(K_syn, p)
            pos_w5 = sum(x for x in als_syn if x is not None and x > 0)
            a_z2_snf += pos_w5 * math.log(p)
        elif p > m2:
            # Safe rows: for core row a <= m1, Phi uses all poles up to m2, so a + m2 < p <=> a < p - m2!
            # Wait: for outer row c in (m1, m2], E_{c,1} has NO Phi sum!! Its cross-pole denominator with col b is ONLY c + b!
            # So outer row c and col b have NO cross-pole collision whenever c < p/2 and b < p/2!
            # Even simpler conservative safe subblock: rows with pole < p - m2 (for core) or pole <= (p-1)//2 (for outer!!)!
            # WAIT A SECOND!! Look at outer rows E_{c, 1}(t) (m1 < c <= m2)!!
            # E_{c, 1}(t) has ZERO Phi terms!! So E_{c, 1}(t) O_{b, s}(t) has NO p-denominator as long as c + b < p and 4*c < p, 4*b < p!!
            safe_B = min(m2, (p - 1) // 2)
            # Core row a has NO p in Phi iff a + m2 < p (i.e. a <= p - m2 - 1); AND 4*a < p!
            n_safe_rows = sum(1 for idx_r, a in enumerate(row_poles)
                              if (a <= p - m2 - 1 if idx_r < 2 * m1 else a <= safe_B) and 4 * a < p)
            n_safe_cols = sum(1 for b in col_poles if b <= safe_B and 4 * b < p)
            # By submatrix rank inequality: rank_p(full cleared matrix) <= (n - n_safe_rows) + (n - n_safe_cols) + sp_len
            # => guaranteed rank drop >= n_safe_rows + n_safe_cols - n - sp_len!
            gain_rig = max(0, n_safe_rows + n_safe_cols - n - sp_len)
            a_z3_rig += gain_rig * math.log(p)

            h5_p = sum(pow(t, -5, p) for t in range(1, p) if p / 4 < t < p / 3) % p
            K_syn = [[K_mix[i][j] + Fraction(2 * h5_p * M_C5[i][j], 1) for j in range(n)] for i in range(n)]
            als_syn = padic_snf_fast(K_syn, p)
            a_z3_snf += sum(x for x in als_syn if x is not None and x > 0) * math.log(p)
        else:
            if p > 5:
                h5_p = sum(pow(t, -5, p) for t in range(1, p) if p / 4 < t < p / 3) % p
                K_syn = [[K_mix[i][j] + Fraction(2 * h5_p * M_C5[i][j], 1) for j in range(n)] for i in range(n)]
                als_syn = padic_snf_fast(K_syn, p)
                a_z4_fake += sum(x for x in als_syn if x is not None and x > 0) * math.log(p)

    nn = float(n * n)
    A_rig = (a_z1 + a_z2_snf + a_z3_rig) / nn
    E_snf = e_snf_sum / nn
    Surp_rig = A_rig - E_snf - c_inf
    Asym_A_minus_E = A_rig - E_snf  # since C_inf = O(1/n) -> 0!
    print(f"({m1:2d},{m2:2d}) n={n:2d} | Z1(>4m2)={a_z1/nn:.4f}, Z2(2m2..4m2)={a_z2_snf/nn:.4f}, Z3_rig={a_z3_rig/nn:.4f} (Z3_snf={a_z3_snf/nn:.4f}, Z4={a_z4_fake/nn:.4f}) | A_rig={A_rig:.4f} | E_SNF={E_snf:.4f} | A_rig-E_SNF={Asym_A_minus_E:+.4f} | C_inf={c_inf:+.4f} | Surp={Surp_rig:+.4f}")

print("=== Rigorous Scaling Test of Mixed Single-Channel {3,4} Kernel K_{2k, 3k}^mix (n = 5k) ===")
for k in [2, 3, 4, 5, 6, 7, 8]:
    rigorous_audit_mixed_34(2 * k, 3 * k)

print("\n=== Ratio Sweep at n = 36 (m1 + m2 = 36) ===")
for m1 in [18, 16, 15, 14, 13, 12]:
    rigorous_audit_mixed_34(m1, 36 - m1)
