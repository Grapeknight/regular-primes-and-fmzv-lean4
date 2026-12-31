"""
测试全新杂交构造 [B3-Hybrid]:
将单通道 (kappa = 1) 混合阶左零空间消-C3 核 K_{m1, m2}^mix 与满足 J~_2 = 0 的低碰撞三分母步函数:
  (i)  w_{346}^{(J2=0)}: c = {3: 3, 4: -4, 6: 1}  (J~_2 = 0, mu = 1/6 = 0.1667, 仅 3 个碰撞端点 1/6, 1/4, 1/3, 无分母 5!)
  (ii) w_{234}^{(J2=0)}: c = {2: 2, 3: -3, 4: 1}  (J~_2 = 0, mu = 1/4 = 0.2500, d_max = 4!)
相结合!
验证: 外围 (m2 - m1) 维一阶块 E_{c,1} O_{b,1} 因 J~_2 = 0 且 C_3 = 0 彻底消除无穷和常数项，激活虚轴负势能 C_inf < 0!
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp
from probe_13_pade_and_pathC import pf_fast_clean as pf_fast, precompute_Fuk_clean as precompute_Fuk, padic_snf_fast

mp.mp.dps = 70

def c_k_total(a, r, b, s, k_target):
    pf = pf_fast(a, r, b, s)
    return sum((val for (u, k), val in pf.items() if k == k_target), Fraction(0))

def build_hybrid_nullC3(m1, m2, jumps):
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

def test_hybrid_step(name, ivals, d_max, mu_val, pairs):
    # intervals to jumps: for (a, b, w), jump_c = w(y-) - w(y+) -> at beta: +w, at alpha: -w
    jmap = {}
    for a, b, w in ivals:
        jmap[b] = jmap.get(b, 0) + w
        jmap[a] = jmap.get(a, 0) - w
    jumps = [(y, c) for y, c in sorted(jmap.items()) if c != 0]
    print(f"\n=== Hybrid Test: {name} | d_max={d_max}, mu={mu_val:.4f}, jumps={jumps} ===")
    for m1, m2 in pairs:
        n = m1 + m2
        K_mix, M_C5 = build_hybrid_nullC3(m1, m2, jumps)
        K_mp = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                f = K_mix[i][j]
                K_mp[i, j] = mp.mpf(f.numerator) / mp.mpf(f.denominator)
        det_v = mp.det(K_mp)
        if abs(det_v) == 0:
            print(f"  ({m1:2d},{m2:2d}) n={n:2d}: SINGULAR!")
            continue
        c_inf = float(mp.log(abs(det_v))) / (n * n)
        e_snf_sum = 0.0
        for p in sp.primerange(2, d_max * m2 + 2):
            als = padic_snf_fast(K_mix, p)
            e_snf_sum += sum(-x for x in als if x is not None and x < 0) * math.log(p)
        e_snf = e_snf_sum / (n * n)
        # Upper bound A_ub(>m2) (zero-collision from m2 to n/mu) & strict A_gt(>d_max*m2):
        a_ub_s = 0.0
        a_gt_s = 0.0
        for p in sp.primerange(m2 + 1, int(n / mu_val) + 10):
            sp_cnt = sum(1 for a_iv, b_iv, w_iv in ivals for t in range(1, (p + 1) // 2) if a_iv * p < t < b_iv * p)
            g = max(0, n - sp_cnt) * math.log(p)
            a_ub_s += g
            if p > d_max * m2:
                a_gt_s += g
        nn = float(n * n)
        a37 = padic_snf_fast(K_mix, 37)
        pos37 = sum(x for x in a37 if x is not None and x > 0)
        neg37 = sum(-x for x in a37 if x is not None and x < 0)
        print(f"  ({m1:2d},{m2:2d}) n={n:2d} | E_SNF={e_snf:.4f} | C_inf={c_inf:+.4f} | E+C={e_snf+c_inf:+.4f} | A_gt({d_max}m2)={a_gt_s/nn:.4f}, A_ub(>m2)={a_ub_s/nn:.4f} | p37(+{pos37},-{neg37})")

if __name__ == "__main__":
    # 1. w_{346} with J2 = 0: c = {6: 1, 4: -4, 3: 3} => on (1/6, 1/4) w=1; on (1/4, 1/3) w=-3!
    ivals_346_j2 = [(Fraction(1, 6), Fraction(1, 4), 1), (Fraction(1, 4), Fraction(1, 3), -3)]
    test_hybrid_step("w_{346} (J2=0, mu=1/6)", ivals_346_j2, 6, 1.0/6.0, [(4, 16), (6, 18), (8, 16), (5, 25), (6, 24)])

    # 2. w_{234} with J2 = 0: c = {4: 1, 3: -3, 2: 2} => on (1/4, 1/3) w=1; on (1/3, 1/2) w=-2!
    ivals_234_j2 = [(Fraction(1, 4), Fraction(1, 3), 1), (Fraction(1, 3), Fraction(1, 2), -2)]
    test_hybrid_step("w_{234} (J2=0, mu=1/4, d_max=4)", ivals_234_j2, 4, 0.25, [(4, 16), (6, 18), (5, 25)])
