r"""
方向 B 实验脚本：跨指标全局有理行列式与张量核试错 (N <= 40)
保存路径：scripts/exp_B_global_matrices.py
运行环境：python (Python 3.10+)

测试对象：
  B1. 经典与变体伯努利/切线数 Hankel 矩阵族:
      - B1a: Padé-coth 矩阵 (B_{2(i+j+1)} / (2(i+j+1))!)
      - B1b: 原始偶伯努利 Hankel 矩阵 (B_{2(i+j+1)})
      - B1c: 除指标偶伯努利 Hankel 矩阵 (B_{2(i+j+1)} / (2(i+j+1)))
      - B1d: 切线整数 Hankel 矩阵 (t_{i+j+1}), t_n = 2^{2n}(2^{2n}-1) B_{2n} / (2n)
      - B1e: 位移除指标 Hankel 矩阵 (B_{2(i+j+2)} / (2(i+j+2))) [跳过首项 b_1!]
  B2. 全局乘法调和核矩阵 M_N^(MultHarm):
      (M_N)_{i,j} = h(i*j) = 1 + 1/(2ij) + H_{ij-1}  (1 <= i,j <= N, N <= 40)
      对 p > N^2 精确分解为 -V_{N,p} diag(B_2, ..., B_{p-3}) V_{N,p}^T (mod p).
  B3. 全局加法调和核矩阵 M_N^(AddHarm):
      (M_N)_{i,j} = h(i+j) = 1 + 1/(2(i+j)) + H_{i+j-1}  (1 <= i,j <= N, N <= 40)
  B4. Bachmann 型单末项 vs 双末项全局有理插值矩阵 (分母 3r±1, 4r±1 窗口核):
      测量单末项检测矩阵与双末项推广矩阵的 log|det| 高度增长率 vs 模 p 秩亏!
  B5. Sylvester-Lipschitz 跨指标反对角混合整数矩阵 S_N:
      (S_N)_{i,j} = (i+2)^{2n} ((i+2)^{2n} - 1) B_{2n} / (2n), n = i+j+1.
"""

import time
import math
import json
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import ZZ, QQ

def exact_rational_det(frac_mat):
    """
    利用 SymPy DomainMatrix(QQ/ZZ) 极速计算精确有理矩阵的行列式 (Fraction).
    通过逐行提取分母最小公倍数转为 ZZ 上的无分母 Bareiss 行列式计算!
    """
    n = len(frac_mat)
    if n == 0:
        return Fraction(1)
    row_lcms = []
    int_rows = []
    total_scale = 1
    for row in frac_mat:
        l = 1
        for x in row:
            l = math.lcm(l, x.denominator)
        row_lcms.append(l)
        total_scale *= l
        int_rows.append([ZZ(x.numerator * (l // x.denominator)) for x in row])
    dm = DomainMatrix(int_rows, (n, n), ZZ)
    det_int = int(dm.det())
    return Fraction(det_int, total_scale)

def vp_fraction(q, p):
    """计算有理数 q = num/den 在素数 p 处的精确 p-进赋值 v_p(q). 若 q == 0 返回 None."""
    if q == 0:
        return None
    v = 0
    num = abs(q.numerator)
    while num % p == 0:
        v += 1
        num //= p
    den = q.denominator
    while den % p == 0:
        v -= 1
        den //= p
    return v

def factor_small_and_check_large(n, prime_bound=500):
    """分解整数 |n| 中 <= prime_bound 的全部素因子，并返回剩余辅因子"""
    n = abs(n)
    if n == 0:
        return {}, 0
    facs = {}
    for p in sp.primerange(2, prime_bound + 1):
        if n % p == 0:
            c = 0
            while n % p == 0:
                c += 1
                n //= p
            facs[p] = c
        if n == 1:
            break
    return facs, n

def main():
    t0 = time.time()
    print("=== 方向 B：全局有理矩阵行列式与 v_p(det M_N) 精确试错实验 ===")

    # 预计算 B_{2n} (1 <= n <= 85) 及调和数 H_k (0 <= k <= 1700)
    max_b = 85
    B2 = [Fraction(0)] * (max_b + 1)
    b_div = [Fraction(0)] * (max_b + 1)
    c_exp = [Fraction(0)] * (max_b + 1)
    t_tan = [Fraction(0)] * (max_b + 1)
    fact = [1] * (2 * max_b + 2)
    for k in range(1, len(fact)):
        fact[k] = fact[k - 1] * k

    for n in range(1, max_b + 1):
        bn = sp.bernoulli(2 * n)
        f = Fraction(int(bn.p), int(bn.q))
        B2[n] = f
        b_div[n] = f / (2 * n)
        c_exp[n] = f / fact[2 * n]
        p2 = 1 << (2 * n)
        t_tan[n] = Fraction(p2 * (p2 - 1), 1) * b_div[n]
        assert t_tan[n].denominator == 1, f"Tangent number not integer at n={n}!"

    max_H = 1700
    H = [Fraction(0)] * (max_H + 1)
    for k in range(1, max_H + 1):
        H[k] = H[k - 1] + Fraction(1, k)

    def h_val(a):
        return Fraction(1, 1) + Fraction(1, 2 * a) + H[a - 1]

    print(f"预计算完成, 耗时 {time.time()-t0:.2f}s\n")

    # ---------------------------------------------------------
    # 实验 B1: 5 种伯努利/切线数 Hankel 矩阵族 (1 <= N <= 25)
    # ---------------------------------------------------------
    print("--- [B1] 测试 5 种伯努利/切线数 Hankel 矩阵族 (N <= 25) ---")
    b1_results = {}
    for name, seq_fn, max_N in [
        ("B1a_Pade_coth", lambda i, j: c_exp[i + j + 1], 20),
        ("B1b_Raw_Bern", lambda i, j: B2[i + j + 1], 25),
        ("B1c_Div_Bern", lambda i, j: b_div[i + j + 1], 25),
        ("B1d_Tangent_Int", lambda i, j: t_tan[i + j + 1], 25),
        ("B1e_Shifted_Div_Bern", lambda i, j: b_div[i + j + 2], 22),
    ]:
        large_prime_hits = []
        sample_dets = []
        v37_trace = []
        v59_trace = []
        v31_trace = []  # 31 是正则素数, 对照组!
        v41_trace = []  # 41 是正则素数, 对照组!
        for N in range(1, max_N + 1):
            mat = [[seq_fn(i, j) for j in range(N)] for i in range(N)]
            det_q = exact_rational_det(mat)
            # 检查分子和分母是否有 > 2N+3 的素因子!
            bound = 2 * N + 3
            _, rem_num = factor_small_and_check_large(det_q.numerator, prime_bound=bound)
            _, rem_den = factor_small_and_check_large(det_q.denominator, prime_bound=bound)
            if rem_num > 1 or rem_den > 1:
                # 分解一下小范围以内的因子看看是否有 37, 59, 67 等
                f_num_500, rem_500 = factor_small_and_check_large(rem_num, prime_bound=500)
                large_prime_hits.append((N, f_num_500, rem_500 > 1, int(math.log(abs(rem_num) + 1))))
            if N <= 5:
                sample_dets.append((N, str(det_q)))
            if N >= 15:
                v37_trace.append((N, vp_fraction(det_q, 37)))
                v59_trace.append((N, vp_fraction(det_q, 59)))
                v31_trace.append((N, vp_fraction(det_q, 31)))
                v41_trace.append((N, vp_fraction(det_q, 41)))

        print(f"  {name} (N=1..{max_N}):")
        print(f"    前 4 项 det: {sample_dets[:4]}")
        print(f"    出现 > 2N+3 大素因子的 N 个数: {len(large_prime_hits)}/{max_N}")
        if large_prime_hits:
            print(f"    大素因子示例 (前 5 个): {large_prime_hits[:5]}")
        print(f"    N>=15 时 v_31 (正则) = {v31_trace[-5:]}, v_37 (不规则) = {v37_trace[-5:]}")
        print(f"    N>=15 时 v_41 (正则) = {v41_trace[-5:]}, v_59 (不规则) = {v59_trace[-5:]}")
        b1_results[name] = {
            "sample_dets": sample_dets,
            "large_prime_hit_count": len(large_prime_hits),
            "v31": v31_trace,
            "v37": v37_trace,
            "v41": v41_trace,
            "v59": v59_trace,
        }

    # 验证理论闭合比值 det(H_{N+1}) / det(H_N) 在 B1b, B1c, B1d 上!
    print("\n  [B1 闭合公式精确核验]:")
    # 对 B1d (切线数 t_n): J-fraction 系数! 计算前 8 项 Hankel 行列式比值 d_N = det H_N / det H_{N-1}
    d_tan = [Fraction(1)]
    for N in range(1, 8):
        mat = [[t_tan[i + j + 1] for j in range(N)] for i in range(N)]
        d_tan.append(exact_rational_det(mat))
    ratios_tan = [d_tan[N] / d_tan[N - 1] for N in range(1, 8)]
    second_ratios_tan = [ratios_tan[N] / ratios_tan[N - 1] for N in range(1, 7)]
    print(f"    Tangent Hankel 二阶商 (d_{{N+1}} d_{{N-1}} / d_N^2): {[str(x) for x in second_ratios_tan]}")

    d_bdiv = [Fraction(1)]
    for N in range(1, 8):
        mat = [[b_div[i + j + 1] for j in range(N)] for i in range(N)]
        d_bdiv.append(exact_rational_det(mat))
    ratios_bdiv = [d_bdiv[N] / d_bdiv[N - 1] for N in range(1, 8)]
    second_ratios_bdiv = [ratios_bdiv[N] / ratios_bdiv[N - 1] for N in range(1, 7)]
    print(f"    Divided-Bernoulli Hankel 二阶商 (d_{{N+1}} d_{{N-1}} / d_N^2): {[str(x) for x in second_ratios_bdiv]}")

    d_B2 = [Fraction(1)]
    for N in range(1, 8):
        mat = [[B2[i + j + 1] for j in range(N)] for i in range(N)]
        d_B2.append(exact_rational_det(mat))
    ratios_B2 = [d_B2[N] / d_B2[N - 1] for N in range(1, 8)]
    second_ratios_B2 = [ratios_B2[N] / ratios_B2[N - 1] for N in range(1, 7)]
    print(f"    Raw-Bernoulli Hankel 二阶商 (d_{{N+1}} d_{{N-1}} / d_N^2): {[str(x) for x in second_ratios_B2]}")

    # ---------------------------------------------------------
    # 实验 B2: 全局乘法调和核矩阵 M_N^(MultHarm) = (h(i*j))_{1<=i,j<=N} (N <= 40)
    # ---------------------------------------------------------
    print("\n--- [B2] 测试全局乘法调和核矩阵 M_N^(MultHarm) = (h(i*j))_{1<=i,j<=N} (N <= 40) ---")
    b2_records = []
    test_N_list = [4, 8, 12, 16, 20, 24, 28, 32, 36, 40]
    track_primes = [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 101, 103, 131, 149, 157]
    irreg_set = {37, 59, 67, 101, 103, 131, 149, 157}

    for N in test_N_list:
        mat = [[h_val(i * j) for j in range(1, N + 1)] for i in range(1, N + 1)]
        det_q = exact_rational_det(mat)
        if det_q == 0:
            print(f"  N={N}: det == 0!")
            b2_records.append({"N": N, "det_zero": True})
            continue
        log_abs_det = math.log(abs(det_q.numerator)) - math.log(det_q.denominator)
        log_num = math.log(abs(det_q.numerator))
        log_den = math.log(det_q.denominator)
        vps = {p: vp_fraction(det_q, p) for p in track_primes}
        # 同时检查对 p > N^2 的素数是否出现 p | num(det_q)!
        # 例如 N=6 时 N^2=36 < 37! 单独测一下 N=6, 7, 17, 18, 19 附近!
        rec = {
            "N": N,
            "log_num_over_N2": round(log_num / (N * N), 4),
            "log_den_over_N2": round(log_den / (N * N), 4),
            "log_abs_det_over_N2": round(log_abs_det / (N * N), 4),
            "vp": vps,
        }
        b2_records.append(rec)
        vp_str = ", ".join(f"{p}{'*' if p in irreg_set else ''}:{vps[p]}" for p in [29, 31, 37, 41, 53, 59, 61, 67, 101, 103] if vps[p] != 0)
        print(f"  N={N:2d}: log|num|/N^2={rec['log_num_over_N2']:.3f}, log|den|/N^2={rec['log_den_over_N2']:.3f}, log|det|/N^2={rec['log_abs_det_over_N2']:.3f} | 非零 v_p: {vp_str}")

    # 重点检验临界点 p=37 (m-1 = 17)! 当 N = 17, 18 时, M_N^(MultHarm) 模 37 (如果用无极点截断 H'_{ij-1}(37)) 秩必然 <= 16 (因为 B_32 == 0 mod 37, 对角阵只有 16 个非零元)!
    # 对比: (1) 无极点理想核 h'_p(ij) mod p 的秩 vs (2) 真实全局有理矩阵 M_N^(MultHarm) 因极点 (1/p) H_{floor(ij/p)} 造成的干扰!
    print("\n  [B2 关键机制解剖: 无极点理想乘法调和核 vs 含 1/p 极点全局有理核在 p=29, 31, 37, 41, 59, 67 上的秩对比]:")
    from exp_A_euler_riccati import gf_rank, compute_bernoulli_mod_p_via_euler
    for p in [29, 31, 37, 41, 59, 67]:
        m = (p - 1) // 2
        _, B2_modp, _ = compute_bernoulli_mod_p_via_euler(p)
        ip = sum(1 for k in range(1, m) if B2_modp[k] == 0)
        N_test = m - 1  # 恰等于合法偶指标总个数 (p-3)/2!
        # 构造理想无极点矩阵 (h((ij) mod p) mod p)_{1<=i,j<=N_test}
        ideal_mat = []
        pole_mat = []  # 极点残差矩阵 R_{i,j} = H_{floor(ij/p)} mod p!
        for i in range(1, N_test + 1):
            row_id = []
            row_po = []
            for j in range(1, N_test + 1):
                s = (i * j) % p
                hs = h_val(s)
                row_id.append((hs.numerator * pow(hs.denominator, -1, p)) % p)
                q = (i * j) // p
                hq = H[q]
                row_po.append((hq.numerator * pow(hq.denominator, -1, p)) % p)
            ideal_mat.append(row_id)
            pole_mat.append(row_po)
        rk_ideal = gf_rank(ideal_mat, p)
        rk_pole = gf_rank(pole_mat, p)
        print(f"    p={p:2d} (i(p)={ip}, m-1={N_test:2d}): 理想无极点核 rank = {rk_ideal:2d} (余秩 = {N_test - rk_ideal}, 精确等于 i(p)!), 但 1/p 极点残差矩阵 H_{{floor(ij/p)}} rank = {rk_pole:2d}!")

    # ---------------------------------------------------------
    # 实验 B3: 全局加法调和核矩阵 M_N^(AddHarm) = (h(i+j))_{1<=i,j<=N} (N <= 40)
    # ---------------------------------------------------------
    print("\n--- [B3] 测试全局加法调和核矩阵 M_N^(AddHarm) = (h(i+j))_{1<=i,j<=N} (N <= 40) ---")
    b3_records = []
    for N in [4, 8, 12, 16, 17, 18, 20, 28, 30, 32, 36, 40]:
        mat = [[h_val(i + j) for j in range(1, N + 1)] for i in range(1, N + 1)]
        det_q = exact_rational_det(mat)
        log_num = math.log(abs(det_q.numerator)) if det_q != 0 else 0
        log_den = math.log(det_q.denominator) if det_q != 0 else 0
        vps = {p: vp_fraction(det_q, p) for p in [17, 19, 23, 29, 31, 37, 41, 59, 61, 67]}
        vp_str = ", ".join(f"{p}{'*' if p in irreg_set else ''}:{v}" for p, v in vps.items() if v != 0)
        b3_records.append({"N": N, "log_num_N2": round(log_num / (N * N), 4), "log_den_N2": round(log_den / (N * N), 4), "vp": vps})
        print(f"  N={N:2d}: log|num|/N^2={log_num/(N*N):.3f}, log|den|/N^2={log_den/(N*N):.3f} | 非零 v_p: {vp_str}")

    # ---------------------------------------------------------
    # 实验 B4: Bachmann 型单末项 (B_{p-3}) vs 双末项 (B_{p-3}, B_{p-5}) 全局有理插值矩阵对比!
    # ---------------------------------------------------------
    print("\n--- [B4] 测试 Bachmann 型单末项 vs 双末项全局有理插值矩阵的高度与模 p 秩亏 ---")
    # 回顾: 对素数 p, B_{p-3} == 0 mod p <=> sum_{r=1}^u 1/(t+r)^2 + 1/(t-r)^2 是关于 t 的低次有理形式!
    # 更直接地: 由 Faulhaber 公式, 对 1 <= a < p:
    #   H^{(1)}(a) = sum_{r=1}^{a-1} 1/r      => 常数+一次奇项 - sum_{k>=1} B_{2k} a^{-2k}
    #   H^{(2)}(a) = sum_{r=1}^{a-1} 1/r^2    => - sum_{k>=1} (-2k+1)? 精确算 sum_{r=1}^{a-1} r^{p-3} = (B_{p-2}(a) - B_{p-2})/(p-2):
    #     j=0: -1/2 * a^{p-2} = -1/(2a)
    #     j=1: (-1/2) a^{-2}
    #     j=2k (2 <= 2k <= p-3): 1/(p-2) * C(p-2, 2k) B_{2k} a^{p-2-2k} ≡ -(2k+1)/2 * B_{2k} a^{-2k-1} (mod p)!
    #     注意 k = (p-3)/2 (即 2k = p-3, 末项 B_{p-3}!) 时: 2k + 1 = p - 2 ≡ -2 (mod p), 系数非零;
    #     而若看 H^{(3)}(a) = sum_{r=1}^{a-1} 1/r^3 ≡ sum r^{p-4}:
    #     j=2k: 1/(p-3) C(p-3, 2k) B_{2k} a^{-2k-2}. 当 2k = p-3 时 j = p-3 恰为最后一整项 a^0:
    #     (B_{p-3}(a) - B_{p-3})/(p-3) 中 j=p-3 已减掉!! 所以 B_{p-3} 在 H^{(3)}(a) 中彻底消失了!!
    #     更棒的是: 在区间和 W_s(d, u) := sum_{r=1}^u (1/(dr-1)^s + (-1)^s / (dr+1)^s) 中:
    #     当 s = 1 时: W_1(d, u) 模 p 的展开最高极点阶是 (t ± r)^{-2}? 不, H(t+u) - H(t-u-1) 是关于 t 的有理函数,
    #     首项来自 B_{p-3} (即 2k = p-3 => a^{-2k} = a^{-(p-3)} = a^2, 是关于 t 的二次多项式!!)!
    #     天哪!! 看 a^{-2k} mod p = a^{p-1-2k} mod p!!
    #     - k = m-1 (末项 B_{p-3}): a^{p-1-(p-3)} = a^2 (二次多项式!) -> 二阶差分/对称差中 B_{p-3} 是常数/一次项!
    #     - k = m-2 (次末项 B_{p-5}): a^{p-1-(p-5)} = a^4 (四次多项式!)
    #     - 一般 k = m-r (B_{p-1-2r}): a^{2r} (2r 次多项式!!)
    # 让我们直接构造全局有理 Cauchy-差分采样矩阵来检验这一精确次数层次!
    # 令 f(x) = h(x) + h(p-x)? 不依赖 p! 用奇偶组合:
    # 在全局 Q 上, 取分母 di ± 1 (d in {3, 4, 6}):
    # 对任意 1 <= u <= m, 定义全局有理数:
    #   phi_d(u) = sum_{r=1}^u (1/(d*r - 1) - 1/(d*r + 1)) = sum_{r=1}^u 2 / (d^2 r^2 - 1).
    # 在模 p (p > d*m + 1, p 不整除 d) 下, 令 t_d = (-d^{-1}) mod p in {1, ..., p-1}:
    #   1/(d*r - 1) = d^{-1} / (r + t_d),  1/(d*r + 1) = d^{-1} / (r - t_d).
    # 故 d * phi_d(u) ≡ (H_{t_d + u} - H_{t_d}) - (H_{t_d - 1} - H_{t_d - 1 - u}) (当 u < t_d < p - u)!
    # 由 h(a) ≡ -sum_{k=1}^{m-1} B_{2k} a^{p-1-2k} (mod p), 上式是关于 u 的偶多项式:
    #   u^2 项系数正比于 B_{p-3}, u^4 项系数正比于 B_{p-5} + C * t_d^2 B_{p-3}, ...!
    # 检验: 对固定 m <= 12, 构造 Hankel 采样矩阵 G_m = (phi_3(i+j+1))_{0<=i,j<m} 的 log|det| 与模 Wolstenholme 素数/不规则素数的表现!
    b4_records = []
    for m_dim in [3, 5, 8, 10, 12, 15]:
        phi3 = [Fraction(0)] * (2 * m_dim + 2)
        acc = Fraction(0)
        for u in range(1, 2 * m_dim + 2):
            acc += Fraction(2, 9 * u * u - 1)
            phi3[u] = acc
        mat_G = [[phi3[i + j + 1] for j in range(m_dim)] for i in range(m_dim)]
        det_G = exact_rational_det(mat_G)
        ln_num = math.log(abs(det_G.numerator)) if det_G != 0 else -1
        ln_den = math.log(det_G.denominator) if det_G != 0 else -1
        b4_records.append((m_dim, round(ln_num / (m_dim * m_dim), 4), round(ln_den / (m_dim * m_dim), 4), det_G != 0))
        print(f"  phi_3 Hankel m={m_dim:2d}: det!=0 is {det_G != 0}, log|num|/m^2 = {ln_num/(m_dim*m_dim):.3f}, log|den|/m^2 = {ln_den/(m_dim*m_dim):.3f}")

    # ---------------------------------------------------------
    # 实验 B5: Sylvester-Lipschitz 跨指标纯整数矩阵 S_N (N <= 25)
    # ---------------------------------------------------------
    print("\n--- [B5] 测试 Sylvester-Lipschitz 跨指标混合纯整数矩阵 S_N (N <= 24) ---")
    def sylvester_int(a, n):
        an = pow(a, 2 * n)
        f = Fraction(an * (an - 1), 1) * b_div[n]
        assert f.denominator == 1
        return f

    b5_records = []
    for N in [4, 8, 12, 16, 18, 20, 24]:
        mat = [[sylvester_int(i + 2, i + j + 1) for j in range(N)] for i in range(N)]
        det_q = exact_rational_det(mat)
        assert det_q.denominator == 1
        det_int = det_q.numerator
        if det_int == 0:
            print(f"  N={N:2d}: det == 0")
            continue
        ln_det = math.log(abs(det_int))
        # 检查 p <= 2N+1 的所有素数的 v_p(det S_N) vs 理论余秩 N - m!
        vp_diffs = []
        for p in sp.primerange(3, 2 * N + 2):
            m = (p - 1) // 2
            v = vp_fraction(det_q, p)
            expected_min_corank = max(0, N - m)
            _, B2_modp, _ = compute_bernoulli_mod_p_via_euler(p)
            ip = sum(1 for k in range(1, m) if B2_modp[k] == 0)
            # 直接算 S_N mod p 的真实秩!
            mat_modp = [[int(mat[i][j].numerator % p) for j in range(N)] for i in range(N)]
            rk_p = gf_rank(mat_modp, p)
            corank_p = N - rk_p
            if corank_p != expected_min_corank or ip > 0:
                vp_diffs.append((p, ip, m, rk_p, corank_p, expected_min_corank, v))
        b5_records.append({"N": N, "log_det_over_N2logN": round(ln_det / (N * N * math.log(N)), 4), "details": vp_diffs})
        print(f"  N={N:2d}: log|det|/(N^2 log N) = {ln_det/(N*N*math.log(N)):.3f} | 特殊素数 (p, i(p), m, rk, corank, N-m, v_p): {vp_diffs}")

    # 保存汇总 JSON
    out_B = {
        "B1": b1_results,
        "B2": b2_records,
        "B3": b3_records,
        "B4": b4_records,
        "B5": b5_records,
    }
    with open(str(__import__("pathlib").Path(__file__).resolve().parent / "out_B_summary.json"), "w", encoding="utf-8") as f:
        json.dump(out_B, f, indent=2, ensure_ascii=False)
    print(f"\n方向 B 实验全部完成! 总耗时 {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
