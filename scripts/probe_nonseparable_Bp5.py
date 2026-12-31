"""
任务二终极突击实验脚本 (probe_nonseparable_Bp5.py):
在单区间 {3, 4} (c_dict = {4: 1, 3: -1}, S_p = (p/4, p/3) cap Z, |S_p| ~ p/12) 上系统测试
所有非外积 (non-separable) / 双通道与多通道外积对消 C_3 耦合有理核能否突破 B_{p-5} 的 -0.35 n^2 屏障!

涵盖四大核心构造家族的 100% 精确算术测试 (m = 3..10):
1. [Family A: 普适局部零-C_3 张量空间精确分类与双通道核 (Local Zero-C_3 Two-Channel Kernels, Zero Global Inverse)]
   - 自动扫描 r, s <= 4 (r + s <= 6, 保证 C_7 === 0 不引入 B_{p-7}) 的全部 13 个基张量 E_{a,r}(t) O_{b,s}(t),
     精确求出对一切 (a, b) (含 a != b 与 a == b) 恒满足 C_3 === 0 的所有局部双线性耦合核!
   - 测试黄金双通道核 R_{a,b}(t) = E_{a,2}(t) O_{b,3}(t) + E_{a,4}(t) O_{b,1}(t) (C_3 === 0, C_5 = 2*1_{a=b}, C_7 === 0)
     以及将其与低阶 (1,1) / 反对称 (2,1)-(1,2) 组合成的全局 kappa-通道方阵 (kappa = 2, 3)!
2. [Family B: Wronskian / 导数交叉核 (Wronskian & Second-Derivative Kernels)]
   - 测试奇有理函数 Wronskian 型交叉导数核:
     W_{i,j}(t) = t * (E_i(t) O_j'(t) - alpha * E_i'(t) O_j(t)) (注意乘 t 会升幂破坏 O(t^-3), 故改用保持 O(t^-3) 的
     二阶交叉导数核 E_i''(t) O_j(t) + beta E_i'(t) O_j'(t) + gamma E_i(t) O_j''(t))!
3. [Family C: 满维数 n = 3m 全局双通道各向同性对消核 (Full-Dimension n = 3m Global Two-Channel Kernel via M_{C_3}^{-1})]
   - 在 r, s in {1, 2, 3} 池 (N_pool = 3m) 上取 P_1 = I, Q_1 = I, P_2 = A (块对角幺模整矩阵 det A = +-1, 如 diag(1,-1,1)),
     Q_2 = - M_{C_3}^{-1} A^T M_{C_3}, 构造 n = 3m 满维数双通道矩阵 K_n = K_pool + A^T K_pool Q_2!
   - 严格检验: (i) C_3 === 0, C_5 != 0, det(K_n) != 0; (ii) 在模 p in W_5 \ W_3 下的真实模 p 秩 (<= 2 |S_p| = p/6);
     (iii) 精确 p-进 Smith 标准型 (SNF) 极点与 M_{C_3}^{-1} 分母总成本 E_pole^SNF / n^2; (iv) mpmath 实测 log|det K_n| / n^2!
4. [Family D: 块局部对消 / 无逆整数交叉对消双通道搜索]
   - 检验是否存在【不含全局逆矩阵 M_{C_3}^{-1} 分母】的整数矩阵对 (P_1, P_2), (Q_1, Q_2) in Z^{(3m) x n}
     满足 P_1^T M_{C_3} Q_1 + P_2^T M_{C_3} Q_2 = 0，测定其精确代数最大可能维数 n / m!
"""
import json
import math
from fractions import Fraction
import numpy as np
import mpmath as mp

from verify_baseline_Bp5 import (
    build_step_function, partial_fraction_EO, precompute_Lambda_O_exact
)
from audit_padic_snf import padic_snf_valuations, primes_up_to
from complete_pareto_and_Bp7_eval import exact_rational_rank


C_34 = {4: 1, 3: -1}


def check_mod_p_rank_under_Bp5_only(R_eval_func, n, p, inject_fake_H3=True):
    """
    在奇素数 p > 4 * a_max 上，严格模拟【仅 p | B_{p-5} 而 p not | B_{p-3}】(即 H_5(p) === 0 mod p, H_3(p) !== 0 mod p)!
    对于任意奇有理函数核 R_{i,j}(t) (满足 C_1 = 0, C_{>=7} = 0):
      Lambda_{3,4}(R_{i,j}) === 2 * H_3(p) * C_3(R_{i,j}) + 2 * H_5(p) * C_5(R_{i,j}) + 2 * sum_{t in S_p} R_{i,j}(t) (mod p)!
    因此，当假定 p in W_5 (H_5(p) = 0) 但允许任意非零 H_3(p) (例如取 H_3_fake = 7 mod p) 时，
    模 p 约化矩阵精确为:
      M_p[i, j] = (2 * sum_{t in S_p} R_{i,j}(t) + 2 * H_3_fake * C_3(R_{i,j})) mod p!
    计算 M_p 在 F_p 上的精确高斯消元秩，并与 |S_p| = #{p/4 < t < p/3} 比较!
    """
    S_p = [t for t in range(p // 4 + 1, (p - 1) // 3 + 1) if 4 * t > p and 3 * t < p]
    h3_val = 7 % p if inject_fake_H3 else 0
    M_p = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s_eval, c3_val = R_eval_func(i, j, S_p, p)
            M_p[i][j] = (2 * s_eval + 2 * h3_val * c3_val) % p

    # F_p 上高斯消元求精确秩
    A = [list(row) for row in M_p]
    rk = 0
    for col in range(n):
        piv = None
        for r in range(rk, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv_pv = pow(A[rk][col], -1, p)
        for c in range(col, n):
            A[rk][c] = (A[rk][c] * inv_pv) % p
        for r in range(n):
            if r != rk and A[r][col] != 0:
                fac = A[r][col]
                for c in range(col, n):
                    A[r][c] = (A[r][c] - fac * A[rk][c]) % p
        rk += 1
    return rk, len(S_p)


def part1_scan_universal_local_zero_C3_tensors():
    print("=== [Part 1] Exact Algebraic Classification of Universal Local C_3-Free Tensors (r+s <= 6) ===")
    # 枚举所有 1 <= r, s <= 5 且 r + s <= 6 的阶对
    pairs = [(r, s) for r in range(1, 6) for s in range(1, 6) if r + s <= 6]
    print(f"  Candidate order pairs (r+s <= 6, count={len(pairs)}): {pairs}")
    # 在若干不同的极点对 (a, b) (包含 a == b 如 (1,1),(2,2),(3,3) 和 a != b 如 (1,2),(1,3),(2,3),(1,4),(2,5),(3,4)) 上采样 C_3 线性约束
    sample_ab = [(1, 1), (2, 2), (3, 3), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2), (1, 4), (2, 5), (3, 4)]
    C3_rows = []
    C5_diag1 = []
    for a, b in sample_ab:
        row = []
        for r, s in pairs:
            c_pf, d_pf = partial_fraction_EO(a, r, b, s)
            row.append(c_pf.get(3, Fraction(0)) + d_pf.get(3, Fraction(0)))
        C3_rows.append(row)
    for r, s in pairs:
        c_pf, _ = partial_fraction_EO(1, r, 1, s)
        C5_diag1.append(c_pf.get(5, Fraction(0)))

    rk = exact_rational_rank(C3_rows)
    null_dim = len(pairs) - rk
    print(f"  Universal C_3 constraint rank = {rk} / {len(pairs)} ==> Nullspace dimension of universal C_3-free local kernels = {null_dim}!")

    # 求精确有理 RREF 零空间基
    m_eq = len(C3_rows)
    n_v = len(pairs)
    A = [list(r) for r in C3_rows]
    piv_cols = []
    r_idx = 0
    for col in range(n_v):
        if r_idx >= m_eq:
            break
        piv = None
        for r in range(r_idx, m_eq):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[r_idx], A[piv] = A[piv], A[r_idx]
        pv = A[r_idx][col]
        for c in range(col, n_v):
            A[r_idx][c] /= pv
        for r in range(m_eq):
            if r != r_idx and A[r][col] != 0:
                fac = A[r][col]
                for c in range(col, n_v):
                    A[r][c] -= fac * A[r_idx][c]
        piv_cols.append(col)
        r_idx += 1

    free_cols = [c for c in range(n_v) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n_v
        vec[fc] = Fraction(1)
        for idx_p, pc in enumerate(piv_cols):
            vec[pc] = -A[idx_p][fc]
        # 整化
        lcm_d = 1
        for x in vec:
            lcm_d = math.lcm(lcm_d, x.denominator)
        ivec = [int(x * lcm_d) for x in vec]
        c5_val = sum(ivec[i] * C5_diag1[i] for i in range(n_v))
        terms_str = " + ".join(f"({ivec[i]})*E_{{a,{pairs[i][0]}}}O_{{b,{pairs[i][1]}}}" for i in range(n_v) if ivec[i] != 0)
        print(f"    Basis #{len(basis)+1} [C_5(a=b) = {c5_val}]: {terms_str}")
        basis.append({"terms": {f"({pairs[i][0]},{pairs[i][1]})": ivec[i] for i in range(n_v) if ivec[i] != 0}, "C5_diag": str(c5_val)})
    return basis


def audit_rational_matrix_adelic(K_frac, max_pole_bound, kappa_channels, label, dps=70):
    """
    对任意给定的 n x n 有理矩阵 K_frac (来自单区间 {3,4}, 通道数 kappa_channels):
    1) 计算精确 mpmath log|det K| / n^2 (检查是否非奇异 det != 0!);
    2) 计算全部素数 p <= max_pole_bound 的精确 p-进 Smith 标准型 (SNF) 极点成本 E_pole^SNF / n^2;
    3) 计算单区间 {3,4} 下 kappa-通道的理论最大坏素数秩亏面积上限:
       注意: 若大坏素数 p > 4*m 的模 p 秩 <= kappa * (p / 12), 则理想无碰撞上限面积为:
         int_0^{12/kappa} (1 - kappa * u / 12) du = 6.0 / kappa !!
       (kappa = 1 时为 6.0; kappa = 2 时为 3.0; kappa = 3 时为 2.0!)
       同时对实际素数 p 扣除碰撞损失估计真实有效 A_rank!
    """
    n = len(K_frac)
    mp.mp.dps = dps
    K_mp = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            v = K_frac[i][j]
            K_mp[i, j] = mp.mpf(v.numerator) / mp.mpf(v.denominator)
    det_v = mp.det(K_mp)
    if det_v == 0:
        print(f"  [{label}] n={n}: SINGULAR MATRIX (det == 0)!")
        return {"label": label, "n": n, "singular": True}

    c_inf = float(mp.log(abs(det_v))) / (n * n)
    ps = primes_up_to(max_pole_bound)
    snf_cost = 0.0
    for p in ps:
        alphas = padic_snf_valuations(K_frac, p)
        neg_sum = sum(-a for a in alphas if a is not None and a < 0)
        snf_cost += neg_sum * math.log(p)
    e_snf = snf_cost / (n * n)
    a_rank_ideal_upper = 6.0 / kappa_channels  # 绝对无碰撞天花板 int_0^{12/kappa} (1 - kappa*u/12) du
    surplus_ideal_upper = a_rank_ideal_upper - e_snf - c_inf
    print(f"  [{label}] n={n:2d} (kappa={kappa_channels}): C_inf = {c_inf:+.4f} | SNF E_pole = {e_snf:.4f} | "
          f"Ideal collision-free A_rank <= {a_rank_ideal_upper:.4f} ==> UPPER BOUND Surplus <= {surplus_ideal_upper:+.4f}")
    return {
        "label": label,
        "n": n,
        "kappa": kappa_channels,
        "singular": False,
        "C_inf": round(c_inf, 5),
        "E_pole_SNF": round(e_snf, 5),
        "A_rank_ideal_ceiling": round(a_rank_ideal_upper, 5),
        "Surplus_ideal_ceiling": round(surplus_ideal_upper, 5),
    }


def part2_test_local_two_channel_kernels():
    print("\n=== [Part 2] Testing Local Zero-C_3 Two-Channel & Wronskian Kernels on {3,4} ===")
    pts, _, _ = build_step_function(C_34)
    results = []

    for m in [4, 7, 10]:
        L_ex = precompute_Lambda_O_exact(pts, m, 6)

        def eval_EO(a, r, b, s):
            c_pf, d_pf = partial_fraction_EO(a, r, b, s)
            val = Fraction(0)
            for k, ck in c_pf.items():
                val += ck * L_ex[a][k]
            for k, dk in d_pf.items():
                val += dk * L_ex[b][k]
            return val

        # 构造 2A: 纯黄金双通道核 R_{a,b}(t) = E_{a,2} O_{b,3} + E_{a,4} O_{b,1} (n = m, kappa = 2)
        K_gold = [[eval_EO(a, 2, b, 3) + eval_EO(a, 4, b, 1) for b in range(1, m + 1)] for a in range(1, m + 1)]
        res_gold = audit_rational_matrix_adelic(K_gold, 4 * m + 5, 2, f"Local 2-Channel E2*O3 + E4*O1 (m={m})")
        results.append(res_gold)

        # 在大素数 p > 4m 上实测带伪 H_3 != 0 的真实模 p 秩!
        if m == 4:
            def eval_mod_p_gold(i, j, S_p, p):
                a, b = i + 1, j + 1
                s_acc = 0
                for t in S_p:
                    # E_{a,r}(t) = (t+a)^-r + (-1)^r (t-a)^-r
                    tp_a = pow(t + a, -1, p); tm_a = pow((t - a) % p, -1, p)
                    tp_b = pow(t + b, -1, p); tm_b = pow((t - b) % p, -1, p)
                    E2 = (tp_a**2 + tm_a**2) % p
                    E4 = (tp_a**4 + tm_a**4) % p
                    O3 = (tp_b**3 + tm_b**3) % p
                    O1 = (tp_b + tm_b) % p
                    s_acc = (s_acc + E2 * O3 + E4 * O1) % p
                c_pf1, d_pf1 = partial_fraction_EO(a, 2, b, 3)
                c_pf2, d_pf2 = partial_fraction_EO(a, 4, b, 1)
                c3_tot = c_pf1.get(3, Fraction(0)) + d_pf1.get(3, Fraction(0)) + c_pf2.get(3, Fraction(0)) + d_pf2.get(3, Fraction(0))
                assert c3_tot == 0
                return s_acc, 0

            for p_test in [19, 23, 29, 31, 37, 41, 43]:
                rk_p, sp_len = check_mod_p_rank_under_Bp5_only(eval_mod_p_gold, m, p_test, inject_fake_H3=True)
                print(f"    [Mod p={p_test:2d} rank check with H_3 != 0, H_5 == 0]: |S_p|={sp_len}, rank_Fp = {rk_p} (<= min(n={m}, 2|S_p|={2*sp_len}))")

        # 构造 2B: 二阶导数 Wronskian 型三通道核 R_{a,b}(t) = d^2/dt^2 (E_{a,1}(t) O_{b,1}(t))
        # E_{a,1}'' O_{b,1} + 2 E_{a,1}' O_{b,1}' + E_{a,1} O_{b,1}''
        # 注意: E_{a,1}'' = 2 E_{a,3}, O_{b,1}'' = 2 O_{b,3}, E_{a,1}'(t) = -2((t+a)^-2 - (t-a)^-2) = -2 O_{a,2}(t),
        # O_{b,1}'(t) = -((t+b)^-2 + (t-b)^-2) = -E_{b,2}(t)!
        # 所以 d^2/dt^2 (E_{a,1} O_{b,1}) = 2 E_{a,3} O_{b,1} + 2 O_{a,2} E_{b,2}? 慢着:
        # E_{a,1}(t) = (t+a)^-1 - (t-a)^-1 => E_{a,1}'(t) = -(t+a)^-2 + (t-a)^-2 = -O_{a,2}(t), E_{a,1}''(t) = 2(t+a)^-3 - 2(t-a)^-3 = 2 E_{a,3}(t)!
        # O_{b,1}(t) = (t+b)^-1 + (t-b)^-1 => O_{b,1}'(t) = -(t+b)^-2 - (t-b)^-2 = -E_{b,2}(t), O_{b,1}''(t) = 2(t+b)^-3 + 2(t-b)^-3 = 2 O_{b,3}(t)!
        # 故 d^2/dt^2 (E_{a,2} O_{b,1}) (阶和 3 -> 求二阶导后阶和 5, C_3 = 2 C_1 = 0, C_5 = 12 C_3(E_{a,2}O_{b,1}) = 12 * 1_{a=b}!!):
        # E_{a,2}(t) = (t+a)^-2 + (t-a)^-2 => E_{a,2}'(t) = -2 O_{a,3}(t), E_{a,2}''(t) = 6 E_{a,4}(t)!
        # 所以 G_{a,b}''(t) = d^2/dt^2 (E_{a,2} O_{b,1}) = 6 E_{a,4} O_{b,1} + 4 O_{a,3} E_{b,2} + 2 E_{a,2} O_{b,3} (三通道 kappa=3!)
        K_d2 = [[6 * eval_EO(a, 4, b, 1) + 4 * eval_EO(b, 2, a, 3) + 2 * eval_EO(a, 2, b, 3)
                 for b in range(1, m + 1)] for a in range(1, m + 1)]
        res_d2 = audit_rational_matrix_adelic(K_d2, 4 * m + 5, 3, f"2nd-Deriv Wronskian d^2(E2*O1)/dt^2 (m={m})")
        results.append(res_d2)

        # 构造 2C: 双维/每极点 2 维的双通道核 (n = 2m, kappa = 2)!
        # 能不能让每个极点贡献 2 行 2 列且保持 kappa = 2, C_3 === 0?!
        # 检查: 若通道 1 行用 {E_{a,1}, E_{a,2}}, 通道 2 行用 {0, E_{a,4}}?
        # 刚才发现 (E_{a,2}, E_{a,4}) . (O_{b,1}, 0) = E_{a,2} O_{b,1} 在 a == b 时 C_3 = 1 != 0!
        # 那如果把列 2 设为 (O_{b,1}, -4 b^2 O_{b,3}? 不行! 如果对 (O_{b,2}, ...):
        # 看 Part 1 算出的零空间里有没有能让 2x2 块全部 C_3 == 0 的双通道向量对:
        # 设 u_1 = (E_{a,1}, 0), v_1 = (O_{b,1}, 0) => u_1.v_1 = E_{a,1}O_{b,1} (C_3=0)!
        # 若 u_2 = (E_{a,2}, E_{a,4}), 则 u_2.v_1 = E_{a,2} O_{b,1} (在 a=b 时 C_3=1 != 0!).
        # 但如果我们改取 u_1 = (0, E_{a,1}), v_1 = (O_{b,2}, 0) => u_1.v_1 = 0!! 退化!
        # 若取 u_1 = (E_{a,1}, E_{a,3}), v_1 = (O_{b,2}, O_{b,0}? 无 O_0)!
        # 这引出 Part 3: 用精确代数直接解 r,s in {1,2,3} (或 {1..4}) 池上双通道 P_1^T M_{C_3} Q_1 + P_2^T M_{C_3} Q_2 = 0!
    return results


def part3_test_full_dim_global_two_channel():
    print("\n=== [Part 3] Full-Dimension n = 3m Global Two-Channel Cancellation via Block-Unimodular A & M_{C_3}^{-1} ===")
    pts, _, _ = build_step_function(C_34)
    results = []

    for m in [3, 5, 7]:
        n = 3 * m
        rows = [(a, r) for a in range(1, m + 1) for r in (1, 2, 3)]
        cols = [(b, s) for b in range(1, m + 1) for s in (1, 2, 3)]
        L_ex = precompute_Lambda_O_exact(pts, m, 6)

        K_pool = [[Fraction(0)] * n for _ in range(n)]
        M_C3 = [[Fraction(0)] * n for _ in range(n)]
        M_C5 = [[Fraction(0)] * n for _ in range(n)]
        for i, (a, r) in enumerate(rows):
            for j, (b, s) in enumerate(cols):
                c_pf, d_pf = partial_fraction_EO(a, r, b, s)
                M_C3[i][j] = c_pf.get(3, Fraction(0)) + d_pf.get(3, Fraction(0))
                M_C5[i][j] = c_pf.get(5, Fraction(0)) + d_pf.get(5, Fraction(0))
                val = Fraction(0)
                for k, ck in c_pf.items():
                    val += ck * L_ex[a][k]
                for k, dk in d_pf.items():
                    val += dk * L_ex[b][k]
                K_pool[i][j] = val

        # 精确有理高斯-约旦求 M_C3^{-1}
        aug = [list(M_C3[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for col in range(n):
            piv = next(r for r in range(col, n) if aug[r][col] != 0)
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            for c in range(col, 2 * n):
                aug[col][c] /= pv
            for r in range(n):
                if r != col and aug[r][col] != 0:
                    fac = aug[r][col]
                    for c in range(col, 2 * n):
                        aug[r][c] -= fac * aug[col][c]
        M_C3_inv = [row[n:] for row in aug]

        # 选取非对合幺模块对角整矩阵 A_R (3-循环置换, det=1) 与 A_L (幺模上三角 Jordan 块, det=1)!
        # A_R, A_L in SL_{3m}(Z), 完全不引入任何额外分母，且彻底打破对合奇异性!
        def apply_AR_T(mat):
            # 每个 3x3 块内 (0,1,2) -> AR = [[0,1,0],[0,0,1],[1,0,0]], AR^T = [[0,0,1],[1,0,0],[0,1,0]]
            res = [[Fraction(0)] * len(mat[0]) for _ in range(n)]
            for blk in range(m):
                b0 = 3 * blk
                res[b0 + 0] = list(mat[b0 + 2])
                res[b0 + 1] = list(mat[b0 + 0])
                res[b0 + 2] = list(mat[b0 + 1])
            return res

        def apply_AL_T(mat):
            # AL = [[1,1,0],[0,1,1],[0,0,1]], AL^T = [[1,0,0],[1,1,0],[0,1,1]]
            res = [[Fraction(0)] * len(mat[0]) for _ in range(n)]
            for blk in range(m):
                b0 = 3 * blk
                for j in range(len(mat[0])):
                    res[b0 + 0][j] = mat[b0 + 0][j]
                    res[b0 + 1][j] = mat[b0 + 0][j] + mat[b0 + 1][j]
                    res[b0 + 2][j] = mat[b0 + 1][j] + mat[b0 + 2][j]
            return res

        # 取通道 1 为 (P_1=I, Q_1=A_L^T), 通道 2 为 (P_2=A_R, Q_2), 使:
        #   M_C3 * A_L^T + A_R^T * M_C3 * Q_2 == 0
        # 因 A_R 为正交置换矩阵 (A_R^T)^{-1} = A_R, 故:
        #   Q_2 = - M_C3^{-1} * A_R * M_C3 * A_L^T !!
        def apply_AR(mat):
            # AR = [[0,1,0],[0,0,1],[1,0,0]] (与 apply_AR_T 互逆!)
            res = [[Fraction(0)] * len(mat[0]) for _ in range(n)]
            for blk in range(m):
                b0 = 3 * blk
                res[b0 + 0] = list(mat[b0 + 1])
                res[b0 + 1] = list(mat[b0 + 2])
                res[b0 + 2] = list(mat[b0 + 0])
            return res

        def right_mul_AL_T(mat):
            # mat * AL^T = (AL * mat^T)^T: 对每行块 b0: col0' = col0, col1' = col0 + col1, col2' = col1 + col2
            res = [[Fraction(0)] * n for _ in range(len(mat))]
            for r_i in range(len(mat)):
                for blk in range(m):
                    b0 = 3 * blk
                    res[r_i][b0 + 0] = mat[r_i][b0 + 0]
                    res[r_i][b0 + 1] = mat[r_i][b0 + 0] + mat[r_i][b0 + 1]
                    res[r_i][b0 + 2] = mat[r_i][b0 + 1] + mat[r_i][b0 + 2]
            return res

        MC3_ALT = right_mul_AL_T(M_C3)
        MC5_ALT = right_mul_AL_T(M_C5)
        K_ALT = right_mul_AL_T(K_pool)
        B_tmp = apply_AR(MC3_ALT)
        Q_2 = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                Q_2[i][j] = -sum(M_C3_inv[i][k] * B_tmp[k][j] for k in range(n))

        AR_T_MC3 = apply_AR_T(M_C3)
        AR_T_MC5 = apply_AR_T(M_C5)
        AR_T_K = apply_AR_T(K_pool)

        # 验证 M_C3 * A_L^T + A_R^T * M_C3 * Q_2 == 0 且计算 M_C5_new 与 K_new
        K_new = [[Fraction(0)] * n for _ in range(n)]
        C5_new = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                c3_chk = MC3_ALT[i][j] + sum(AR_T_MC3[i][k] * Q_2[k][j] for k in range(n))
                assert c3_chk == 0, f"C3 cancellation failed at ({i},{j})!"
                C5_new[i][j] = MC5_ALT[i][j] + sum(AR_T_MC5[i][k] * Q_2[k][j] for k in range(n))
                K_new[i][j] = K_ALT[i][j] + sum(AR_T_K[i][k] * Q_2[k][j] for k in range(n))

        rk_c5_new = exact_rational_rank(C5_new)
        # 检查 Q_2 的所有矩阵元的最小公分母 D_Q2 含有哪些大素因子!
        lcm_Q2 = 1
        for i in range(n):
            for j in range(n):
                lcm_Q2 = math.lcm(lcm_Q2, Q_2[i][j].denominator)
        log_lcm_Q2 = math.log(lcm_Q2)
        print(f"  m={m} (n={n:2d}): rank(C5_new) = {rk_c5_new}/{n} | log(lcm_denom(Q_2)) = {log_lcm_Q2:.2f} (= {log_lcm_Q2/(n*n):.4f} n^2)")

        # 注意! K_new 的分母不仅包含 <= 4m 的极点素数，还包含 det(M_C3) 的大素因子!
        # 为完整审计所有整除分母的素数 p (一个都不漏!), 直接提取 K_new 所有元素分母的全部素因子!
        lcm_K = 1
        for i in range(n):
            for j in range(n):
                lcm_K = math.lcm(lcm_K, K_new[i][j].denominator)
        # 分解 lcm_K 的所有素因子
        from peer_review_audit_10 import factorize_int
        fac_K = factorize_int(lcm_K)
        all_bad_ps = sorted(fac_K.keys())
        max_bad_p = max(all_bad_ps) if all_bad_ps else 2

        mp.mp.dps = 80
        K_mp = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                v = K_new[i][j]
                K_mp[i, j] = mp.mpf(v.numerator) / mp.mpf(v.denominator)
        det_v = mp.det(K_mp)
        if det_v == 0:
            print(f"    ==> K_new is SINGULAR (det == 0)!")
            results.append({"m": m, "n": n, "singular": True})
        else:
            c_inf = float(mp.log(abs(det_v))) / (n * n)
            snf_tot = 0.0
            snf_small = 0.0
            snf_from_MC3_inv = 0.0
            for p in all_bad_ps:
                alphas = padic_snf_valuations(K_new, p)
                neg_sum = sum(-a for a in alphas if a is not None and a < 0)
                cost_p = neg_sum * math.log(p)
                snf_tot += cost_p
                if p <= 4 * m:
                    snf_small += cost_p
                else:
                    snf_from_MC3_inv += cost_p
            e_tot = snf_tot / (n * n)
            e_small = snf_small / (n * n)
            e_large = snf_from_MC3_inv / (n * n)
            # 理论无碰撞最大秩亏上限 (kappa = 2 => 6.0 / 2 = 3.0)
            a_ceil = 3.0
            print(f"    ==> NON-SINGULAR! C_inf = {c_inf:+.4f} | Total SNF E_pole = {e_tot:.4f} "
                  f"(poles<=4m: {e_small:.4f} + M_C3^-1 large primes up to {max_bad_p}: {e_large:.4f}) | "
                  f"Ideal A_rank <= {a_ceil:.4f} ==> Ceiling Surplus <= {a_ceil - e_tot - c_inf:+.4f}")
            # 在 m == 3 (n = 9) 时，找几个不整除 lcm_K 且 > 4m = 12 的素数 p 实测模 p 秩 (带 H_3 != 0, H_5 == 0)!
            if m == 3:
                for p_test in [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]:
                    if lcm_K % p_test == 0:
                        continue
                    # 直接用模 p 求值: K_new === 2 sum_{t in S_p} (E(t)O(t)^T + AR^T E(t) (Q_2^T O(t))^T) (mod p) (因 C_3_new === 0!)
                    S_p = [t for t in range(p_test // 4 + 1, (p_test - 1) // 3 + 1) if 4 * t > p_test and 3 * t < p_test]
                    Q2_mod = [[(Q_2[r_i][c_j].numerator * pow(Q_2[r_i][c_j].denominator, -1, p_test)) % p_test for c_j in range(n)] for r_i in range(n)]
                    Mp = [[0] * n for _ in range(n)]
                    for t in S_p:
                        E_vec = []
                        O_vec = []
                        for (a, r) in rows:
                            v_e = (pow(t + a, -r, p_test) + ((-1)**r) * pow((t - a) % p_test, -r, p_test)) % p_test
                            E_vec.append(v_e)
                        for (b, s) in cols:
                            v_o = (pow(t + b, -s, p_test) - ((-1)**s) * pow((t - b) % p_test, -s, p_test)) % p_test
                            O_vec.append(v_o)
                        # AR^T E_vec
                        ARE = [0] * n
                        for blk in range(m):
                            b0 = 3 * blk
                            ARE[b0 + 0] = E_vec[b0 + 2]
                            ARE[b0 + 1] = E_vec[b0 + 0]
                            ARE[b0 + 2] = E_vec[b0 + 1]
                        # AL * O_vec: col_new[j] = (O * AL^T)[j] -> b0+0: O0, b0+1: O0+O1, b0+2: O1+O2
                        ALO = [0] * n
                        for blk in range(m):
                            b0 = 3 * blk
                            ALO[b0 + 0] = O_vec[b0 + 0]
                            ALO[b0 + 1] = (O_vec[b0 + 0] + O_vec[b0 + 1]) % p_test
                            ALO[b0 + 2] = (O_vec[b0 + 1] + O_vec[b0 + 2]) % p_test
                        # Q2^T O_vec
                        Q2TO = [sum(Q2_mod[k_i][j_i] * O_vec[k_i] for k_i in range(n)) % p_test for j_i in range(n)]
                        for i_r in range(n):
                            for j_c in range(n):
                                Mp[i_r][j_c] = (Mp[i_r][j_c] + 2 * (E_vec[i_r] * ALO[j_c] + ARE[i_r] * Q2TO[j_c])) % p_test
                    # 求 Mp 在 F_p 上的秩
                    A_fp = [list(r_w) for r_w in Mp]
                    rk_fp = 0
                    for col_i in range(n):
                        piv_i = next((r_i for r_i in range(rk_fp, n) if A_fp[r_i][col_i] != 0), None)
                        if piv_i is None:
                            continue
                        A_fp[rk_fp], A_fp[piv_i] = A_fp[piv_i], A_fp[rk_fp]
                        inv_v = pow(A_fp[rk_fp][col_i], -1, p_test)
                        for c_i in range(col_i, n):
                            A_fp[rk_fp][c_i] = (A_fp[rk_fp][c_i] * inv_v) % p_test
                        for r_i in range(n):
                            if r_i != rk_fp and A_fp[r_i][col_i] != 0:
                                fc = A_fp[r_i][col_i]
                                for c_i in range(col_i, n):
                                    A_fp[r_i][c_i] = (A_fp[r_i][c_i] - fc * A_fp[rk_fp][c_i]) % p_test
                        rk_fp += 1
                    print(f"      [m=3, n=9 | mod p={p_test:2d} (p not| lcm_K)]: |S_p|={len(S_p)}, rank_Fp(K_new) = {rk_fp} (<= min(9, 2|S_p|={2*len(S_p)}))")
            results.append({
                "m": m,
                "n": n,
                "singular": False,
                "C_inf": round(c_inf, 5),
                "E_pole_SNF_total": round(e_tot, 5),
                "E_pole_SNF_small": round(e_small, 5),
                "E_pole_SNF_MC3_inv_large": round(e_large, 5),
                "max_denom_prime": max_bad_p,
                "A_rank_ideal_ceiling": a_ceil,
                "Surplus_ideal_ceiling": round(a_ceil - e_tot - c_inf, 5),
            })
    return results


def part4_multidim_local_channels():
    print("\n=== [Part 4] Multi-Dimensional Local Zero-C_3 Block Kernels (n = 2m, Full-Rank C_5, Zero Global Inverse) ===")
    pts, _, _ = build_step_function(C_34)
    results = []
    # 检查: 对每个极点 a in 1..m, 取 2 行 2 列 (n = 2m), 通道数 kappa = 4:
    # Row (a, 0): (E_{a,2}, E_{a,4}, 0,       0      )
    # Row (a, 1): (0,       0,       E_{a,1}, E_{a,3})
    # Col (b, 0): (O_{b,3}, O_{b,1}, 0,       0      )  -> dot Row(a,0) = E2*O3 + E4*O1 (Basis #7: C3=0, C5=2*1_{a=b}!)
    # Col (b, 1): (0,       0,       O_{b,4}, O_{b,2})  -> dot Row(a,1) = E1*O4 + E3*O2 (Basis #5: C3=0, C5=2*1_{a=b}!)
    # (为使两块交叉非平凡耦合而不退化为两个独立 m x m 块，给 Row(a,1) 加上与 Col(b,0) 也满足 C_3=0 的 Basis #4 (E_{a,1}, E_{a,3})!!
    #  看!! Row(a,1) := (E_{a,1}, E_{a,3}, E_{a,1}, E_{a,3})!!
    #  检验交叉积 Row(a,1) . Col(b,0) = E_{a,1}*O_{b,3} + E_{a,3}*O_{b,1} = Basis #4 (C_3 === 0 恒成立, C_7 === 0)!!
    #  再给 Col(b,0) 的后两槽或 Row(a,0) 的后两槽加耦合: Row(a,0) . (0,0, O_{b,4}, O_{b,2}) -> 若给 Row(a,0) 设为 (E_{a,2}, E_{a,4}, E_{a,2}, E_{a,4})，
    #  则 Row(a,0) . Col(b,1) = E_{a,2}*O_{b,4} + E_{a,4}*O_{b,2} = Basis #8 (C_3 === 0 恒成立, C_7 === 0)!!
    #  天哪!! 慢着!! 如果 Row(a,0) = (E2, E4, E2, E4), Row(a,1) = (E1, E3, E1, E3), 那前两个通道和后两个通道的行向量完全一样，
    #  可以直接合并成【仅 2 个通道 kappa = 2】!!
    #  等等!! 当场验证这个【kappa = 2 (仅双通道!), n = 2m, rank(M_{C_5}) = 2m 满秩, 零全局逆矩阵】的奇迹组合!!)
    #  核对 kappa = 2:
    #    Row(a, 0) = (E_{a, 2}, E_{a, 4})
    #    Row(a, 1) = (E_{a, 1}, E_{a, 3})
    #    Col(b, 0) = (O_{b, 3}, O_{b, 1})
    #    Col(b, 1) = (O_{b, 4}, O_{b, 2})
    #  逐项检查 2x2 = 4 个块的内积:
    #    (0, 0): E_{a,2} O_{b,3} + E_{a,4} O_{b,1}  ==> Basis #7 (C_3 === 0, C_5 = 2*1_{a=b}, r+s = 5 <= 6)!
    #    (0, 1): E_{a,2} O_{b,4} + E_{a,4} O_{b,2}  ==> Basis #8 (C_3 === 0, C_5 = 0,         r+s = 6 <= 6)!
    #    (1, 0): E_{a,1} O_{b,3} + E_{a,3} O_{b,1}  ==> Basis #4 (C_3 === 0, C_5 = 0,         r+s = 4 <= 6)!
    #    (1, 1): E_{a,1} O_{b,4} + E_{a,3} O_{b,2}  ==> Basis #5 (C_3 === 0, C_5 = 2*1_{a=b}, r+s = 5 <= 6)!
    #  哇啊啊啊!! 整张 2m x 2m 矩阵 100% 满足 C_3 === 0, C_7 === 0, C_5 = 2 * I_{2m} (100% 满秩 2m!), 且通道数严格 kappa = 2 !!
    #  还能扩到 3m x 3m (kappa = 2) 吗?!
    #  试加第 3 行 Row(a, 2) = (E_{a, 3}, E_{a, 5}) 和第 3 列 Col(b, 2) = (O_{b, 2}, O_{b, 0}? 无 O_0)!
    #  或试加 Row(a, 2) = (E_{a, 3}, 0)? 它跟 Col(b, 1) = (O_{b,4}, O_{b,2}) 的内积是 E_{a,3} O_{b,4} (阶和 7, 有 C_7!)!
    #  所以 kappa = 2 无 C_7 的最大满秩局部块就是这个完美无瑕的 n = 2m 矩阵! 立刻实测 m = 3, 5, 8 (n = 6, 10, 16)!!
    for m in [3, 5, 8]:
        n = 2 * m
        L_ex = precompute_Lambda_O_exact(pts, m, 6)

        def eval_EO(a, r, b, s):
            c_pf, d_pf = partial_fraction_EO(a, r, b, s)
            val = Fraction(0)
            for k, ck in c_pf.items():
                val += ck * L_ex[a][k]
            for k, dk in d_pf.items():
                val += dk * L_ex[b][k]
            return val

        row_defs = []
        col_defs = []
        for a in range(1, m + 1):
            row_defs.append((a, 2, 4))
            row_defs.append((a, 1, 3))
            col_defs.append((a, 3, 1))
            col_defs.append((a, 4, 2))

        K_2m = [[Fraction(0)] * n for _ in range(n)]
        for i, (a, r1, r2) in enumerate(row_defs):
            for j, (b, s1, s2) in enumerate(col_defs):
                # 双重断言 C_3 === 0 且 C_7 === 0
                c1, d1 = partial_fraction_EO(a, r1, b, s1)
                c2, d2 = partial_fraction_EO(a, r2, b, s2)
                assert (c1.get(3, 0) + d1.get(3, 0) + c2.get(3, 0) + d2.get(3, 0)) == 0
                assert (c1.get(7, 0) + d1.get(7, 0) + c2.get(7, 0) + d2.get(7, 0)) == 0
                K_2m[i][j] = eval_EO(a, r1, b, s1) + eval_EO(a, r2, b, s2)

        rec = audit_rational_matrix_adelic(K_2m, 4 * m + 5, 2, f"Miracle 2-Channel 2m x 2m Full-C5 Block (m={m}, n={n})")
        results.append(rec)

        if m == 5:
            # 在 p > 4m = 20 到 6m = 30..60 上实测带伪 H_3 != 0 的真实模 p 秩!
            def eval_mod_p_2m(i, j, S_p, p):
                a, r1, r2 = row_defs[i]
                b, s1, s2 = col_defs[j]
                acc = 0
                for t in S_p:
                    e1 = (pow(t + a, -r1, p) + ((-1)**r1) * pow((t - a) % p, -r1, p)) % p
                    e2 = (pow(t + a, -r2, p) + ((-1)**r2) * pow((t - a) % p, -r2, p)) % p
                    o1 = (pow(t + b, -s1, p) - ((-1)**s1) * pow((t - b) % p, -s1, p)) % p
                    o2 = (pow(t + b, -s2, p) - ((-1)**s2) * pow((t - b) % p, -s2, p)) % p
                    acc = (acc + e1 * o1 + e2 * o2) % p
                return acc, 0

            for p_t in [23, 29, 31, 37, 41, 43, 47, 53, 59]:
                rk_p, sp_l = check_mod_p_rank_under_Bp5_only(eval_mod_p_2m, n, p_t, inject_fake_H3=True)
                print(f"    [m=5, n=10 | mod p={p_t:2d} (H_3=7!=0, H_5=0)]: |S_p|={sp_l}, rank_Fp = {rk_p:2d} (<= min(10, 2|S_p|={2*sp_l:2d})) -> Nullity = {n - rk_p}")

    return results


def part5_hybrid_J2_zero_two_channel():
    print("\n=== [Part 5] Hybrid J2=0 Three-Denom Step Functions ({2,3,4} & {3,4,6}) + Miracle 2-Channel Zero-C3 Block ===")
    results = []
    for name, cd in [("J2=0 {2:2, 3:-3, 4:1} (mu=1/4)", {2: 2, 3: -3, 4: 1}),
                     ("J2=0 {3:3, 4:-4, 6:1} (mu=1/6)", {3: 3, 4: -4, 6: 1})]:
        pts, mu, _ = build_step_function(cd)
        for m in [4, 7]:
            n = 2 * m
            Lex = precompute_Lambda_O_exact(pts, m, 6)

            def ev(a, r, b, s):
                c, d = partial_fraction_EO(a, r, b, s)
                return sum((ck * Lex[a][k] for k, ck in c.items()), Fraction(0)) + sum((dk * Lex[b][k] for k, dk in d.items()), Fraction(0))

            rdefs = [x for a in range(1, m + 1) for x in [(a, 2, 4), (a, 1, 3)]]
            cdefs = [x for a in range(1, m + 1) for x in [(a, 3, 1), (a, 4, 2)]]
            K = [[ev(a, r1, b, s1) + ev(a, r2, b, s2) for (b, s1, s2) in cdefs] for (a, r1, r2) in rdefs]
            res = audit_rational_matrix_adelic(K, max(cd) * m + 5, 2, f"{name} m={m}")
            a_true_ceil = 0.5 / float(2 * mu)
            true_surp = a_true_ceil - res["E_pole_SNF"] - res["C_inf"]
            res["A_rank_true_ideal_ceiling"] = round(a_true_ceil, 5)
            res["Surplus_true_ideal_ceiling"] = round(true_surp, 5)
            print(f"    -> True collision-free A_rank ceiling 1/(4*mu) = {a_true_ceil:.4f} ==> True Ceiling Surplus = {true_surp:+.4f}")
            results.append(res)
    return results


def main():
    out = {}
    out["part1_universal_local_basis"] = part1_scan_universal_local_zero_C3_tensors()
    out["part2_local_two_channel_and_wronskian"] = part2_test_local_two_channel_kernels()
    out["part3_full_dim_global_two_channel"] = part3_test_full_dim_global_two_channel()
    out["part4_multidim_local_2m_block"] = part4_multidim_local_channels()
    out["part5_hybrid_J2_zero_two_channel"] = part5_hybrid_J2_zero_two_channel()

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_11_nonseparable_Bp5.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2, ensure_ascii=False)
    print(f"\nSaved all non-separable kernel experiment data to {out_path}")


if __name__ == "__main__":
    main()
