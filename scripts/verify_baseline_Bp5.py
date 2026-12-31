"""
精准基准校准与有限维精确算术检验脚本：
针对单独隔离 B_{p-5} (及 B_{p-7}) 的步函数采样矩阵 K_n = (Lambda_w(E_{a,r} O_{b,s}))
1. 验证 HigherTerminalIndices.md 基准参数 {3,4,5,6}, (X,Y,Z)=(0.56,0.295,0.145) 的真实有限维 log|det K_n|/n^2、
   精确局部 p-进分母指数 e_p 以及坏素数模 p 秩亏 (n - rank_p)，复现 ~ -0.36 n^2 赤字。
2. 建立无近似误差的理论渐近泛函（局部秩亏面积 A_rank、精确局部格指数成本 E_pole、Andréief 库仑平衡势能 C_inf）。
"""
import math
from fractions import Fraction
import numpy as np
from scipy import integrate, optimize

def euler_phi(n):
    res = n
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            res -= res // p
        p += 1
    if x > 1:
        res -= res // x
    return res

def prime_factors(n):
    pf = []
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            pf.append(p)
            while x % p == 0:
                x //= p
        p += 1
    if x > 1:
        pf.append(x)
    return pf

def J_tilde(k, d):
    """
    反射轨道 k 阶矩权重:
    对 d >= 3: J_k(d) = d^k * prod_{l|d} (1 - l^{-k}), 对应 (0, 1/2) 中 phi(d)/2 个本原端点。
    对 d == 2: 2 * J_k(2) = 2 * (2^k - 1), 对应反射不动点 y = 1/2 (单个端点)。
    返回精确整数 (因为对 k >= 1, J_k(d) 恒为正整数)。
    """
    pf = prime_factors(d)
    num = d ** k
    for l in pf:
        num = num // (l ** k) * (l ** k - 1)
    if d == 2:
        return 2 * num
    return num

def m_tilde(d):
    """(0, 1/2] 中分母为 d 的本原端点个数"""
    return 1 if d == 2 else euler_phi(d) // 2

def primitive_endpoints(d):
    """返回 (0, 1/2] 中分母为 d 的全部既约分数 Fraction(a, d)"""
    if d == 2:
        return [Fraction(1, 2)]
    pts = []
    for a in range(1, (d + 1) // 2):
        if math.gcd(a, d) == 1:
            pts.append(Fraction(a, d))
    return pts

def build_step_function(c_dict):
    """
    给定 {d: c_d}, 检验跳跃总和 == 0，返回排序后的端点跳跃列表 [(y_frac, jump), ...] 及支撑总测度 mu(w)。
    """
    total_jump = sum(c * m_tilde(d) for d, c in c_dict.items())
    assert total_jump == 0, f"Total jump must be 0, got {total_jump}"
    jumps = {}
    for d, c in c_dict.items():
        if c == 0:
            continue
        for y in primitive_endpoints(d):
            jumps[y] = jumps.get(y, 0) + c
    sorted_pts = sorted((y, jmp) for y, jmp in jumps.items() if jmp != 0)
    # 计算支撑测度 mu(w) in (0, 1/2)
    cur_w = 0
    prev_y = Fraction(0, 1)
    mu = Fraction(0, 1)
    intervals = []
    for y, jmp in sorted_pts:
        if cur_w != 0 and y > prev_y:
            mu += (y - prev_y)
            intervals.append((prev_y, y, cur_w))
        cur_w += jmp
        prev_y = y
    assert cur_w == 0, f"End value must return to 0, got {cur_w}"
    return sorted_pts, mu, intervals

def partial_fraction_EO(a, r, b, s):
    """
    精确有理数计算 E_{a,r}(t) * O_{b,s}(t) = sum_{k=1}^{r+s} c_k O_{a,k}(t) + sum_{k=1}^{r+s} d_k O_{b,k}(t)
    其中:
      E_{a,r}(t) = (t+a)^{-r} + (-1)^r (t-a)^{-r}
      O_{b,s}(t) = (t+b)^{-s} - (-1)^s (t-b)^{-s}
    注意在 t = -u 处:
      O_{u,k}(t) 的主部就是 (t+u)^{-k} (无其他在 -u 处的奇点)。
    因此 c_k 恰为 E_{a,r}(t) O_{b,s}(t) 在 t = -a 处 Laurent 展开中 (t+a)^{-k} 的系数!
    同理 (当 b != a 时) d_k 恰为 E_{a,r}(t) O_{b,s}(t) 在 t = -b 处 Laurent 展开中 (t+b)^{-k} 的系数!
    """
    # 用截断幂级数 (围绕 t = -a 令 eps = t + a, 即 t = -a + eps) 精确求 Laurent 系数!
    if a == b:
        # E_{a,r}(-a+eps) = eps^{-r} + (-1)^r (-2a + eps)^{-r}
        # O_{a,s}(-a+eps) = eps^{-s} - (-1)^s (-2a + eps)^{-s}
        max_order = r + s
        # 我们需要到 eps^{-1}，故无奇异项需展开到 eps^{max_order - 1}
        def reg_series(sign_factor, power, deg):
            # sign_factor * (-2a + eps)^{-power} = sign_factor * (-2a)^{-power} * (1 - eps/(2a))^{-power}
            base = Fraction(sign_factor, (-2 * a) ** power)
            coeffs = [Fraction(0)] * (deg + 1)
            binom = Fraction(1)
            inv2a = Fraction(1, 2 * a)
            for m in range(deg + 1):
                if m > 0:
                    binom = binom * (power + m - 1) / m
                coeffs[m] = base * binom * (inv2a ** m)
            return coeffs

        deg_E = s - 1
        reg_E = reg_series((-1) ** r, r, max(0, deg_E))
        deg_O = r - 1
        reg_O = reg_series(-((-1) ** s), s, max(0, deg_O))

        c = {}
        # 1) eps^{-r} * eps^{-s} = eps^{-(r+s)}
        c[r + s] = c.get(r + s, Fraction(0)) + 1
        # 2) eps^{-r} * reg_O[m] eps^m = eps^{-(r-m)} for 0 <= m <= r-1
        for m in range(r):
            k = r - m
            c[k] = c.get(k, Fraction(0)) + reg_O[m]
        # 3) reg_E[m] eps^m * eps^{-s} = eps^{-(s-m)} for 0 <= m <= s-1
        for m in range(s):
            k = s - m
            c[k] = c.get(k, Fraction(0)) + reg_E[m]
        return c, {}
    else:
        # a != b:
        # 在 t = -a + eps 处, E_{a,r} 奇异主部为 eps^{-r} (正则部乘 O_{b,s} 不产生负幂!),
        # 故 c_k (1 <= k <= r) 仅来自 eps^{-r} * O_{b,s}(-a + eps)!
        def eval_shift_series(u_pole, sign_second, power, t0, deg):
            # 计算 (t0 + u_pole + eps)^{-power} + sign_second * (t0 - u_pole + eps)^{-power} 到 eps^deg
            res = [Fraction(0)] * (deg + 1)
            for delta, sgn in [(t0 + u_pole, 1), (t0 - u_pole, sign_second)]:
                base = Fraction(sgn, delta ** power)
                binom = Fraction(1)
                inv_d = Fraction(-1, delta)
                for m in range(deg + 1):
                    if m > 0:
                        binom = binom * (power + m - 1) / m
                    res[m] += base * binom * (inv_d ** m)
            return res

        O_at_minus_a = eval_shift_series(b, -((-1) ** s), s, -a, r - 1)
        c = {}
        for m in range(r):
            c[r - m] = O_at_minus_a[m]

        E_at_minus_b = eval_shift_series(a, (-1) ** r, r, -b, s - 1)
        d = {}
        for m in range(s):
            d[s - m] = E_at_minus_b[m]
        return c, d

def precompute_Lambda_O(sorted_pts, max_a, max_k):
    """
    预计算 Lambda_w(O_{a, k}) = - sum_{y in Y} c(y) sum_{|i - y| < a} |i - y|^{-k}
    返回浮点数组 L_float[a, k] 和精确有理数 (可选)
    """
    L_fl = np.zeros((max_a + 1, max_k + 1), dtype=np.float64)
    for y_frac, jmp in sorted_pts:
        y = float(y_frac)
        for a in range(1, max_a + 1):
            # |i - y| < a  <=>  y - a < i < y + a
            i_min = math.floor(y - a) + 1
            i_max = math.ceil(y + a) - 1
            vals = np.abs(np.arange(i_min, i_max + 1, dtype=np.float64) - y)
            for k in range(1, max_k + 1):
                L_fl[a, k] -= jmp * np.sum(vals ** (-k))
    return L_fl

def precompute_Lambda_O_exact(sorted_pts, max_a, max_k):
    L_ex = [[Fraction(0)] * (max_k + 1) for _ in range(max_a + 1)]
    for y_frac, jmp in sorted_pts:
        for a in range(1, max_a + 1):
            # y - a < i < y + a
            # since y = num/den with 0 < num < den (or 1/2), y - a is not integer!
            low = y_frac - a
            high = y_frac + a
            i_min = low.numerator // low.denominator + 1
            i_max = (high.numerator - 1) // high.denominator
            for i in range(i_min, i_max + 1):
                diff = abs(i - y_frac)
                inv = Fraction(1, 1) / diff
                pw = Fraction(1, 1)
                for k in range(1, max_k + 1):
                    pw *= inv
                    L_ex[a][k] -= jmp * pw
    return L_ex

def build_mixed_matrix_float(sorted_pts, n_target, X_param=0.56, Y_param=0.295, Z_param=0.145):
    """
    按 HigherTerminalIndices.md 混合阶构造 n x n 浮点矩阵 K_n 并计算 log|det K_n| / n^2:
    a <= Z*n: (3,3)
    Z*n < a <= (2Y - Z)*n: 交替 (2,1), (1,2)
    (2Y - Z)*n < a <= X*n: (1,1)
    """
    a_max = max(1, int(round(X_param * n_target)))
    z_cut = int(round(Z_param * n_target))
    w_cut = int(round((2 * Y_param - Z_param) * n_target))
    rows = []
    cols = []
    alt = 0
    for a in range(1, a_max + 1):
        if a <= z_cut:
            R, S = 3, 3
        elif a <= w_cut:
            if alt % 2 == 0:
                R, S = 2, 1
            else:
                R, S = 1, 2
            alt += 1
        else:
            R, S = 1, 1
        for r in range(1, R + 1):
            rows.append((a, r))
        for s in range(1, S + 1):
            cols.append((a, s))
    # 截齐为方阵
    n = min(len(rows), len(cols))
    rows = rows[:n]
    cols = cols[:n]

    L_fl = precompute_Lambda_O(sorted_pts, a_max, 6)
    K = np.zeros((n, n), dtype=np.float64)
    # 也可直接用虚轴积分 + 常数对角块核对! 这里先用精确有理部分分式浮点化 (注意大 a 时部分分式相减会有浮点抵消!
    # 为防止大 n 时部分分式浮点抵消，改用精确虚轴积分公式直接算矩阵元!)
    return rows, cols, a_max

def H_kernel(t, sorted_pts):
    """
    精确闭合核函数 H_w(t) = pi * sinh(2*pi*t) * sum_{y in Y} c(y) / (cosh(2*pi*t) - cos(2*pi*y))
    对大 t 使用渐近无溢出形式!
    """
    t = np.asarray(t, dtype=np.float64)
    res = np.zeros_like(t)
    # 使用 q = exp(-2*pi*t): sinh(2pi t)/(cosh(2pi t) - cos(2pi y)) = (1 - q^2) / (1 - 2 cos(2pi y) q + q^2)
    # 因 sum c(y) = 0, 减去常数 1 后为: 2 q (cos(2pi y) - q) / (1 - 2 cos(2pi y) q + q^2)! 绝对无大数抵消、无溢出!
    q = np.exp(-2.0 * np.pi * t)
    for y_frac, jmp in sorted_pts:
        cy = math.cos(2.0 * np.pi * float(y_frac))
        res += jmp * (2.0 * q * (cy - q)) / (1.0 - 2.0 * cy * q + q * q)
    return np.pi * res

def build_matrix_via_integral(sorted_pts, c_dict, rows, cols):
    """
    利用无数值抵消的虚轴积分公式 (当 sum c_d J~_2 = sum c_d J~_3 = 0 时!):
    Lambda_w(E_{a,r} O_{b,s}) = - C^diag_{(a,r),(b,s)} + (i / pi) int_0^inf E_{a,r}(it) O_{b,s}(it) H_w(t) dt
    注意:
      E_{a,1}(it) = -2a / (-t^2 - a^2) = 2a / (t^2 + a^2)
      E_{a,2}(it) = (it+a)^{-2} + (it-a)^{-2} = 2(a^2 - t^2) / (t^2 + a^2)^2
      E_{a,3}(it) = (it+a)^{-3} - (it-a)^{-3} = (-6 a^2 it + 2 it^3) ... 等等!
    直接用复数 z = 1j * t 计算 E_{a,r}(1j*t) * O_{b,s}(1j*t), 乘 1j/pi * H_w(t) 取实部即可!
    """
    J2 = sum(c * J_tilde(2, d) for d, c in c_dict.items())
    J3 = sum(c * J_tilde(3, d) for d, c in c_dict.items())
    assert J2 == 0 and J3 == 0, f"Integral representation requires J2=J3=0, got J2={J2}, J3={J3}"
    J4 = sum(c * J_tilde(4, d) for d, c in c_dict.items())
    J5 = sum(c * J_tilde(5, d) for d, c in c_dict.items())
    J6 = sum(c * J_tilde(6, d) for d, c in c_dict.items())
    zeta_vals = {
        4: (np.pi ** 4) / 90.0,
        5: 1.0369277551433699263,
        6: (np.pi ** 6) / 945.0,
    }
    J_vals = {4: J4, 5: J5, 6: J6}

    # Gauss-Legendre 节点在 t in [0, T_max] (H_w(t) ~ exp(-2pi t), T_max=12 精度达 1e-32!)
    # 分段高斯积分 [0, 0.5], [0.5, 2.0], [2.0, 6.0], [6.0, 14.0]
    segs = [(0.0, 0.5, 64), (0.5, 2.0, 64), (2.0, 6.0, 64), (6.0, 14.0, 48)]
    t_nodes = []
    w_nodes = []
    for a0, b0, ng in segs:
        x, w = np.polynomial.legendre.leggauss(ng)
        t_seg = 0.5 * (b0 - a0) * x + 0.5 * (a0 + b0)
        w_seg = 0.5 * (b0 - a0) * w
        t_nodes.append(t_seg)
        w_nodes.append(w_seg)
    t_nodes = np.concatenate(t_nodes)
    w_nodes = np.concatenate(w_nodes)
    Hw = H_kernel(t_nodes, sorted_pts)
    weight = w_nodes * Hw / np.pi  # (1/pi) H_w(t) dt

    n = len(rows)
    E_mat = np.zeros((n, len(t_nodes)), dtype=np.complex128)
    O_mat = np.zeros((n, len(t_nodes)), dtype=np.complex128)
    it = 1j * t_nodes
    for idx, (a, r) in enumerate(rows):
        E_mat[idx] = (it + a) ** (-r) + ((-1) ** r) * (it - a) ** (-r)
    for idx, (b, s) in enumerate(cols):
        O_mat[idx] = (it + b) ** (-s) - ((-1) ** s) * (it - b) ** (-s)

    # 积分项: Re( 1j * E_mat @ diag(weight) @ O_mat.T )
    K_int = np.real(1j * (E_mat * weight[None, :]) @ O_mat.T)

    # 加上对角无穷和常数块:
    # 注意 Lambda_w(O_{a,k}) = - sum_y c(y) sum_{|i-y|<a} |i-y|^{-k}
    #                        = - zeta(k) * J~_k + sum_y c(y) sum_{|i-y|>=a} |i-y|^{-k}
    #                        = - zeta(k) * J~_k + (i/pi) int_0^inf O_{a,k}(it) H_w(t) dt!
    # 所以当 a == b 且 r + s >= 4 时, 常数项为 - sum_{k=4}^{r+s} c_k(a,r;a,s) * zeta(k) * J~_k!
    K_const = np.zeros((n, n), dtype=np.float64)
    for i, (a, r) in enumerate(rows):
        for j, (b, s) in enumerate(cols):
            if a == b and r + s >= 4:
                c_pf, _ = partial_fraction_EO(a, r, a, s)
                val = 0.0
                for k, ck in c_pf.items():
                    if k >= 4:
                        val -= float(ck) * zeta_vals[k] * J_vals[k]
                K_const[i, j] = val

    return K_const + K_int

if __name__ == "__main__":
    c_base = {6: 1, 5: -3, 4: 2, 3: 3}
    pts, mu, ivs = build_step_function(c_base)
    print("Baseline step function {3,4,5,6}:")
    print("  mu =", mu, "=", float(mu))
    for k in range(2, 7):
        print(f"  J~_{k} =", sum(c * J_tilde(k, d) for d, c in c_base.items()))

    # 1. 小规模 n=8 校验: 精确有理数矩阵 vs 虚轴积分矩阵 (误差应 < 1e-13!)
    rows8, cols8, amax8 = build_mixed_matrix_float(pts, 12)
    n8 = len(rows8)
    K_int8 = build_matrix_via_integral(pts, c_base, rows8, cols8)
    L_ex8 = precompute_Lambda_O_exact(pts, amax8, 6)
    K_ex8 = np.zeros((n8, n8), dtype=np.float64)
    for i, (a, r) in enumerate(rows8):
        for j, (b, s) in enumerate(cols8):
            c_pf, d_pf = partial_fraction_EO(a, r, b, s)
            s_val = Fraction(0)
            for k, ck in c_pf.items():
                s_val += ck * L_ex8[a][k]
            for k, dk in d_pf.items():
                s_val += dk * L_ex8[b][k]
            K_ex8[i, j] = float(s_val)
    max_diff = np.max(np.abs(K_int8 - K_ex8))
    print(f"Check exact vs imaginary-axis integral at n={n8}: max_diff = {max_diff:.3e}")

    # 2. 用高精度 mpmath 或 SVD/slogdet 测算真实有限维 log|det K_n| / n^2 ?
    # 注意: K_n 条件数随 n 指数增大 (约 exp(c n^2) / n^2? 不! log|det| ~ -c n^2, 平均奇异值 ~ exp(-c n)!)
    # 当 n=40 时 exp(-c n) ~ 1e-30 可能会触及 float64 机器精度 1e-16!
    # 让我们检查一下是否有 mpmath!
    try:
        import mpmath as mp
        print("mpmath available:", mp.__version__)
    except ImportError:
        print("mpmath NOT available, will check precision.")
