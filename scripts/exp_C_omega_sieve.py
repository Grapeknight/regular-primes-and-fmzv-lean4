r"""
方向 C 实验脚本（增强版）：小素因子平均 omega_y(A_n)、二阶相关性、Selberg 加权筛与极小极大对偶障碍实测
保存路径：scripts/exp_C_omega_sieve.py
运行环境：python (Python 3.10+)
"""

import time
import math
import json
import hashlib
from fractions import Fraction
import numpy as np
import sympy as sp

def fast_irregular_indices_up_to(y_max):
    """
    利用模 p 的 Riccati/Euler 三角二次递推 + NumPy 点积，快速精确计算所有奇素数 3 <= p <= y_max
    的不规则指标集 I_p = {1 <= a <= m_p - 1 : p | num(B_{2a}/(2a))}, 其中 m_p = (p-1)/2.
    """
    primes = list(sp.primerange(3, y_max + 1))
    I_dict = {3: []}
    for p in primes:
        if p == 3:
            continue
        m = (p - 1) // 2
        c = np.zeros(m, dtype=np.int64)
        if m > 1:
            c[1] = pow(12, p - 2, p)
        for n in range(2, m):
            s = int(np.dot(c[1:n], c[n - 1:0:-1])) % p
            c[n] = (-s * pow(2 * n + 1, p - 2, p)) % p
        zeros = [int(n) for n in range(1, m) if c[n] == 0]
        I_dict[p] = zeros
    return primes, I_dict

def selberg_lambda_weights(z):
    """经典 Selberg 筛系数 lambda_d (d <= z)"""
    sqfree = [1] * (z + 1)
    mu = [1] * (z + 1)
    phi = list(range(z + 1))
    for p in sp.primerange(2, z + 1):
        for multiple in range(p, z + 1, p):
            mu[multiple] *= -1
            phi[multiple] = phi[multiple] // p * (p - 1)
        p2 = p * p
        for multiple in range(p2, z + 1, p2):
            sqfree[multiple] = 0
            mu[multiple] = 0

    J = sum(1.0 / phi[m] for m in range(1, z + 1) if sqfree[m])
    lam = [0.0] * (z + 1)
    for d in range(1, z + 1):
        if not sqfree[d]:
            continue
        num = 0.0
        max_k = z // d
        for k in range(1, max_k + 1):
            if sqfree[k] and math.gcd(k, d) == 1:
                num += 1.0 / phi[k]
        lam[d] = mu[d] * num / J
    return lam

def deterministic_max_order_index(p):
    """第 20 节分散相位最大阶单次命中反例 V_n 的指标 a_p in [p/6, p/3], gcd(2a_p - 1, p-1) = 1"""
    m = (p - 1) // 2
    lo = max(1, int(math.ceil(p / 6.0)))
    hi = min(m - 2, int(math.floor(p / 3.0)))
    cands = [a for a in range(lo, hi + 1) if math.gcd(2 * a - 1, p - 1) == 1]
    if not cands:
        cands = [a for a in range(1, m - 1) if math.gcd(2 * a - 1, p - 1) == 1]
    if not cands:
        cands = [max(1, m - 2)]
    h = int(hashlib.sha256(str(p).encode()).hexdigest()[:16], 16)
    return cands[h % len(cands)]

def main():
    t0 = time.time()
    print("=== 方向 C（增强版）：omega_y(A_n) 小素因子平均、二阶相关性与加权筛对偶障碍实验 ===")

    y_max = 5000
    primes, I_real = fast_irregular_indices_up_to(y_max)
    print(f"已计算 3 <= p <= {y_max} (共 {len(primes)} 个奇素数) 的精确不规则指标集, 耗时 {time.time()-t0:.2f}s")

    # 1. 前 300 项真实大整数 A_n = |num(B_{2n}/(2n))| 精确交叉核验 + 二阶整除 p^2 | A_n 检测
    N_exact = 300
    A_exact = [0] * (N_exact + 1)
    for n in range(1, N_exact + 1):
        bn = sp.bernoulli(2 * n)
        f = Fraction(int(bn.p), int(bn.q)) / (2 * n)
        A_exact[n] = abs(f.numerator)

    check_primes = [p for p in primes if p <= 1000]
    mismatch_cnt = 0
    p2_div_hits = []
    for p in primes:
        m = (p - 1) // 2
        iset = set(I_real[p])
        p2 = p * p
        do_full_check = (p <= 1000)
        if not do_full_check and not iset:
            continue
        for n in range(1, N_exact + 1):
            div_kummer = ((n % m) in iset)
            if do_full_check:
                div_real = (A_exact[n] % p == 0)
                if div_real != div_kummer:
                    mismatch_cnt += 1
            if div_kummer and (A_exact[n] % p2 == 0):
                val = A_exact[n]
                v = 0
                while val % p == 0:
                    v += 1
                    val //= p
                p2_div_hits.append((p, n, n % m, v))

    print(f"[C1] 1 <= n <= {N_exact}, 3 <= p <= 1000 (共 {N_exact * len(check_primes)} 对): 整除等价性误差 = {mismatch_cnt}")
    print(f"[C1] 在 1 <= n <= {N_exact}, 3 <= p <= {y_max} 中发现二阶整除 p^2 | A_n 的实例: {p2_div_hits}")

    # 2. 构造两个单次命中反例模型 T_n (同相 -2) 与 V_n (分散相位最大阶)
    I_model_T = {}
    I_model_V = {}
    for p in primes:
        if p < 11:
            I_model_T[p] = []
            I_model_V[p] = []
        else:
            m = (p - 1) // 2
            I_model_T[p] = [m - 2]
            I_model_V[p] = [deterministic_max_order_index(p)]

    # 3. 不同截断 y 下的一阶均值、有限基准 B(y)、二阶方差比与跨素数精确协方差
    print("\n--- [C2] 一阶平均 (对比 log log y 及有限单次命中基准 B_11(y))、二阶方差比与跨素数协方差 ---")
    c2_records = []
    for y in [100, 300, 1000, 3000, 5000]:
        M = int(math.ceil(y * math.log(y)))
        lly = math.log(math.log(y))
        ps_y = [p for p in primes if p <= y]
        # 精确有限单次命中基准 B_11(y) = sum_{11 <= p <= y} 2/(p-1), 以及全奇素数基准 B_3(y) = sum_{3 <= p <= y} 2/(p-1)
        B11_y = sum(2.0 / (p - 1) for p in ps_y if p >= 11)
        B3_y = sum(2.0 / (p - 1) for p in ps_y)

        om_A = np.zeros(M + 1, dtype=np.int32)
        om_T = np.zeros(M + 1, dtype=np.int32)
        om_V = np.zeros(M + 1, dtype=np.int32)
        for p in ps_y:
            m = (p - 1) // 2
            for a in I_real[p]:
                om_A[a:M + 1:m] += 1
            for a in I_model_T[p]:
                om_T[a:M + 1:m] += 1
            for a in I_model_V[p]:
                om_V[a:M + 1:m] += 1
        om_A, om_T, om_V = om_A[1:], om_T[1:], om_V[1:]

        mean_A, var_A, max_A = float(om_A.mean()), float(om_A.var()), int(om_A.max())
        mean_T, var_T, max_T = float(om_T.mean()), float(om_T.var()), int(om_T.max())
        mean_V, var_V, max_V = float(om_V.mean()), float(om_V.var()), int(om_V.max())

        def exact_offdiag_cov(I_map):
            active = [(p, (p - 1) // 2, I_map[p]) for p in ps_y if len(I_map[p]) > 0]
            cov_sum = 0.0
            L = len(active)
            for i in range(L):
                p, mp, Ip = active[i]
                kp = len(Ip)
                for j in range(i + 1, L):
                    q, mq, Iq = active[j]
                    kq = len(Iq)
                    g = math.gcd(mp, mq)
                    if g == 1:
                        continue
                    cnt_mod_g = {}
                    for a in Ip:
                        r = a % g
                        cnt_mod_g[r] = cnt_mod_g.get(r, 0) + 1
                    matches = sum(cnt_mod_g.get(b % g, 0) for b in Iq)
                    cov_sum += 2.0 * (g * matches - kp * kq) / float(mp * mq)
            return cov_sum

        cov_A = exact_offdiag_cov(I_real)
        cov_T = exact_offdiag_cov(I_model_T)
        cov_V = exact_offdiag_cov(I_model_V)

        rec = {
            "y": y, "M": M, "log_log_y": round(lly, 4),
            "B3_y": round(B3_y, 4), "B11_y": round(B11_y, 4),
            "A": {"mean": round(mean_A, 4), "mean_over_lly": round(mean_A / lly, 4), "mean_over_B11": round(mean_A / B11_y, 4), "var_over_mean": round(var_A / mean_A, 4), "max": max_A, "offdiag_cov": round(cov_A, 4)},
            "T": {"mean": round(mean_T, 4), "mean_over_lly": round(mean_T / lly, 4), "mean_over_B11": round(mean_T / B11_y, 4), "var_over_mean": round(var_T / mean_T, 4), "max": max_T, "offdiag_cov": round(cov_T, 4)},
            "V": {"mean": round(mean_V, 4), "mean_over_lly": round(mean_V / lly, 4), "mean_over_B11": round(mean_V / B11_y, 4), "var_over_mean": round(var_V / mean_V, 4), "max": max_V, "offdiag_cov": round(cov_V, 4)},
        }
        c2_records.append(rec)
        print(f"  y={y:4d}, M={M:5d}, 2*lly={2*lly:.3f}, B_3(y)={B3_y:.3f}, B_11(y)={B11_y:.3f}:")
        print(f"    真实 A_n : mean={mean_A:.4f} (mean/B_11={mean_A/B11_y:.4f}), Var/Mean={var_A/mean_A:.4f}, max={max_A:2d}, Cov_off={cov_A:+.4f}")
        print(f"    反例 T_n : mean={mean_T:.4f} (mean/B_11={mean_T/B11_y:.4f}), Var/Mean={var_T/mean_T:.4f}, max={max_T:2d}, Cov_off={cov_T:+.4f}")
        print(f"    反例 V_n : mean={mean_V:.4f} (mean/B_11={mean_V/B11_y:.4f}), Var/Mean={var_V/mean_V:.4f}, max={max_V:2d}, Cov_off={cov_V:+.4f}")

    # 4. 6 种非负筛权 w_n >= 0 在 y = 3000, M = 30000 下的极小极大对偶对比:
    #    同时展示 (a) 全合法候选集 A_p^(full) [仅剔除已证明的 2a <= sqrt(p/log p), d in {2,4,6}, 2a = p-3]
    #            (b) 最大特征阶子集 A_p^(max-ord) [额外限定 gcd(2a-1, p-1) = 1]
    y = 3000
    M = 30000
    lly = math.log(math.log(y))
    ps_y = [p for p in primes if p <= y]
    B11_y = sum(2.0 / (p - 1) for p in ps_y if p >= 11)
    print(f"\n--- [C3] 6 种非负筛权 w_n >= 0 的加权均值 vs 全指标敌手下界 Adv_Min_Full 与最大阶下界 Adv_Min_MaxOrd (y={y}, M={M}, B_11(y)={B11_y:.4f}) ---")

    om_A = np.zeros(M + 1, dtype=np.float64)
    om_T = np.zeros(M + 1, dtype=np.float64)
    om_V = np.zeros(M + 1, dtype=np.float64)
    for p in ps_y:
        m = (p - 1) // 2
        for a in I_real[p]:
            om_A[a:M + 1:m] += 1.0
        for a in I_model_T[p]:
            om_T[a:M + 1:m] += 1.0
        for a in I_model_V[p]:
            om_V[a:M + 1:m] += 1.0
    om_A, om_T, om_V = om_A[1:], om_T[1:], om_V[1:]

    weights = {}
    w1 = np.ones(M, dtype=np.float64)
    weights["W1_Uniform"] = w1 / w1.sum()

    w2 = np.zeros(M, dtype=np.float64)
    for q in sp.primerange(2, M + 1):
        w2[q - 1] = 1.0
    weights["W2_Prime_n"] = w2 / w2.sum()

    w3 = np.zeros(M, dtype=np.float64)
    for n in range(2, M + 1):
        if sp.isprime(2 * n - 1):
            w3[n - 1] = 1.0
    weights["W3_ShiftedPrime_2n_eq_q_plus_1"] = w3 / w3.sum()

    z_sel = 50
    lam = selberg_lambda_weights(z_sel)
    s_arr = np.zeros(M + 1, dtype=np.float64)
    for d in range(1, z_sel + 1):
        if lam[d] != 0.0:
            s_arr[d:M + 1:d] += lam[d]
    w4 = (s_arr[1:] ** 2)
    weights["W4_Selberg_Sieve_n_z50"] = w4 / w4.sum()

    tau = np.zeros(M + 1, dtype=np.float64)
    for d in range(1, M + 1):
        tau[d:M + 1:d] += 1.0
    w5 = (tau[1:] ** 2)
    weights["W5_DivisorSquare_PoleEscape"] = w5 / w5.sum()

    s_anti_T = np.zeros(M + 3, dtype=np.float64)
    for d in range(1, z_sel + 1):
        if lam[d] != 0.0:
            s_anti_T[d:M + 3:d] += lam[d]
    w6 = (s_anti_T[3:M + 3] ** 2)
    weights["W6_Selberg_AntiResonance_n_plus_2"] = w6 / w6.sum()

    cand_full = {}
    cand_maxord = {}
    for p in ps_y:
        if p < 11:
            continue
        m = (p - 1) // 2
        low_cut = math.sqrt(p / math.log(p)) / 2.0
        full_list = []
        max_list = []
        for a in range(1, m - 1):  # 剔除末项 a = m - 1 (即 2a = p - 3)
            if a <= low_cut:
                continue
            g = math.gcd(2 * a - 1, p - 1)
            d_ord = (p - 1) // g
            if d_ord in (2, 4, 6):  # 第 10/14 节严格删除的固定低阶
                continue
            full_list.append(a)
            if g == 1:
                max_list.append(a)
        if not full_list:
            full_list = list(range(1, m))
        if not max_list:
            max_list = full_list
        cand_full[p] = full_list
        cand_maxord[p] = max_list

    c3_records = []
    for wname, w in weights.items():
        val_A = float(np.dot(w, om_A))
        val_T = float(np.dot(w, om_T))
        val_V = float(np.dot(w, om_V))

        adv_min_full = 0.0
        adv_max_full = 0.0
        adv_min_maxord = 0.0
        after_pole_avg = 0.0
        large_sieve_D = 0.0

        for p in ps_y:
            m = (p - 1) // 2
            rem = M % m
            w_pad = np.pad(w, (0, m - rem)) if rem != 0 else w
            col_sums = w_pad.reshape(-1, m).sum(axis=0)
            S_mod_m = np.roll(col_sums, 1)

            large_sieve_D += m * float(np.sum((S_mod_m - 1.0 / m) ** 2))
            if p >= 11:
                s0 = float(S_mod_m[0])
                after_pole_avg += (1.0 - s0) / (m - 1)
                sf = S_mod_m[cand_full[p]]
                sm = S_mod_m[cand_maxord[p]]
                adv_min_full += float(sf.min())
                adv_max_full += float(sf.max())
                adv_min_maxord += float(sm.min())

        ls_rhs_scale = (M + 0.25 * y * y) * float(np.sum(w ** 2))
        rec = {
            "weight": wname,
            "mean_A": round(val_A, 4),
            "mean_T": round(val_T, 4),
            "mean_V": round(val_V, 4),
            "Adv_Min_Full": round(adv_min_full, 4),
            "Adv_Min_MaxOrd": round(adv_min_maxord, 4),
            "AfterPole_Avg": round(after_pole_avg, 4),
            "Adv_Max_Full": round(adv_max_full, 4),
            "B11_y": round(B11_y, 4),
            "Ratio_V_to_AdvMinFull": round(val_V / max(adv_min_full, 1e-9), 4),
            "LargeSieve_D": round(large_sieve_D, 4),
            "LargeSieve_Bound_Scale": round(ls_rhs_scale, 4),
        }
        c3_records.append(rec)
        print(f"  [{wname}]:")
        print(f"    加权均值: A_n = {val_A:.4f} | T_n = {val_T:.4f} | V_n = {val_V:.4f}  (对比均匀基准 B_11(y) = {B11_y:.4f})")
        print(f"    敌手下界(全合法集) Adv_Min_Full = {adv_min_full:.4f} | 敌手下界(仅最大阶) Adv_Min_MaxOrd = {adv_min_maxord:.4f} | 敌手上界 = {adv_max_full:.4f}")
        print(f"    模 m_p 不均匀度 D_LS = {large_sieve_D:.3f} (大筛尺度 (M+y^2/4)||w||_2^2 = {ls_rhs_scale:.3f})")

    out_C = {
        "exact_check_errors": mismatch_cnt,
        "p2_div_hits_n_le_300_p_le_5000": p2_div_hits,
        "C2_moments_and_cov": c2_records,
        "C3_weighted_sieves": c3_records,
    }
    with open(str(__import__("pathlib").Path(__file__).resolve().parent / "out_C_summary.json"), "w", encoding="utf-8") as f:
        json.dump(out_C, f, indent=2, ensure_ascii=False)
    print(f"\n方向 C（增强版）实验全部完成! 总耗时 {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
