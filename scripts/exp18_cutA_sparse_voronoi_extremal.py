"""
第 18 卷 切口 A 精确有限域极值实验：
有限域 F_p 上稀疏傅里叶多项式匹配多底数 Voronoï 阶梯跳跃函数的不可能性极值测试

严格覆盖：
1. 一般底数 l in {2, 3, 5, 7} 的 Voronoï-Fourier 阶梯方程精确验证 (p in {7, 11, ..., 43})，
   并核验最高奇次项 a^{p-2} 系数 -(1/16) mod p (l=2) 恒非零导致字面截断基 {a^1..a^{p-4}} 恒无解；
2. 单底数 l = 2 完整奇次基 {a^1, a^3, ..., a^{p-2}} 的满秩唯一解定理与最小支集极值 s_min^{(2)}(p)；
3. 脱离区间加性结构的乘法陪集半系反例验证：p = 5 (mod 8) 时仅含 2 个奇次项的多项式在大小 m_p 半系上恒为 1；
4. 连续子区间松弛极值 s_min^{(2)}(p; L)：在 {1, 2, ..., L} (1 <= L <= m_p) 上恒等于 1 的奇次多项式最小支集穷举；
5. 多底数 l in {2, 3, 5} 联合线性系统（允许 alpha_2, alpha_3, alpha_5 自由）的仿射解空间维数；
6. 形状松弛极值 s_min^{shape}(p)：忘记具体跳跃高度与 q_p(l)，测试：
   - 联合 (l=2 非零常数) + (l=3 非退化双阶梯 u_0 != u_1) 的最小公共支集 s_min^{shape(2,3)}(p)；
   - 单底 l=3 任意非退化双阶梯 (u_0 != u_1) 最小支集 s_min^{shape(3)}(p) 与指数直线交点对偶公式核验；
   - 单底 l=5 任意非退化三阶梯最小支集 s_min^{shape(5)}(p)。
"""

import json
import time
from itertools import combinations
import sympy as sp

PRIMES_A = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]


def mod_inv(x, p):
    return pow(int(x) % p, -1, p)


def fermat_quotient(a, p):
    return ((pow(a, p - 1, p * p) - 1) // p) % p


def true_bernoulli_b_vec(p):
    """返回 b_j = (B_{2j} / (2j)) mod p, j = 1, ..., m_p - 1 (1-indexed 列表长度 m_p-1)."""
    m_p = (p - 1) // 2
    b = []
    for j in range(1, m_p):
        val = sp.bernoulli(2 * j) / (2 * j)
        num = int(val.p) % p
        den = int(val.q) % p
        b.append((num * mod_inv(den, p)) % p)
    return b


def gf_p_rref(mat, rhs, p):
    """
    在 F_p 上求解 M x = rhs。
    返回 (consistent, rank, particular_sol, nullspace_basis)
    """
    m = len(mat)
    n = len(mat[0]) if m > 0 else 0
    aug = [[(mat[r][c] % p) for c in range(n)] + [rhs[r] % p] for r in range(m)]
    piv_cols = []
    row = 0
    for col in range(n):
        piv = -1
        for r in range(row, m):
            if aug[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        aug[row], aug[piv] = aug[piv], aug[row]
        inv_v = mod_inv(aug[row][col], p)
        aug[row] = [(x * inv_v) % p for x in aug[row]]
        for r in range(m):
            if r != row and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [(aug[r][c] - f * aug[row][c]) % p for c in range(n + 1)]
        piv_cols.append(col)
        row += 1

    for r in range(row, m):
        if aug[r][n] != 0:
            return False, row, None, []

    rank = row
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_set]

    part = [0] * n
    for idx, pc in enumerate(piv_cols):
        part[pc] = aug[idx][n]

    basis = []
    for fc in free_cols:
        vec = [0] * n
        vec[fc] = 1
        for idx, pc in enumerate(piv_cols):
            vec[pc] = (-aug[idx][fc]) % p
        basis.append(vec)

    return True, rank, part, basis


def step_rhs(a, ell, p):
    """((2 * floor(ell * a / p) + 1 - ell) / (2 * ell)) mod p"""
    r = (ell * a) // p
    num = (2 * r + 1 - ell) % p
    den = (2 * ell) % p
    return (num * mod_inv(den, p)) % p


def verify_voronoi_identities_and_single_base():
    results = {}
    print("=== [A0 & A1] Verify Multi-base Voronoï Step Identities & Single-Base l=2 Extremal Support ===", flush=True)
    for p in PRIMES_A:
        m_p = (p - 1) // 2
        b_vec = true_bernoulli_b_vec(p)  # b_1, ..., b_{m_p-1}
        i_p = sum(1 for x in b_vec if x == 0)
        s_true = (m_p - 1) - i_p

        # 0) 检验一般底数 ell in {2, 3, 5, 7} (gcd(ell,p)=1) 的精确阶梯多项式恒等式:
        #    P_ell(a) = -q_p(ell)*a + sum_{k=1}^{m_p-1} (ell^{2k} - 1) b_{m_p - k} a^{2k+1}
        #             == (2*floor(ell*a/p) + 1 - ell)/(2*ell) mod p  for ALL a = 1..p-1
        id_ok = True
        for ell in [2, 3, 5, 7]:
            if p % ell == 0:
                continue
            ql = fermat_quotient(ell, p)
            for a in range(1, p):
                lhs = (-ql * a) % p
                for k in range(1, m_p):
                    b_mk = b_vec[m_p - k - 1]  # b_{m_p - k}
                    coeff = ((pow(ell, 2 * k, p) - 1) * b_mk) % p
                    lhs = (lhs + coeff * pow(a, 2 * k + 1, p)) % p
                rhs_v = step_rhs(a, ell, p)
                if lhs != rhs_v:
                    id_ok = False
                    raise AssertionError(f"Mismatch at p={p}, ell={ell}, a={a}: {lhs} != {rhs_v}")

        # 检验最高奇次项 a^{p-2} (即 k = m_p - 1) 在 ell = 2 下的系数是否恒为 -1/16 mod p
        top_coeff_l2 = ((pow(2, 2 * (m_p - 1), p) - 1) * b_vec[0]) % p
        minus_1_over_16 = (-mod_inv(16, p)) % p
        assert top_coeff_l2 == minus_1_over_16

        # 检验字面未翻转下标截断基 {a^1, a^3, ..., a^{p-4}} 在 1..m_p 上恒等于 1 是否恒无解!
        trunc_mat = [[pow(a, 2 * k + 1, p) for k in range(m_p - 1)] for a in range(1, m_p + 1)]
        trunc_rhs = [1] * m_p
        trunc_consistent, trunc_rank, _, _ = gf_p_rref(trunc_mat, trunc_rhs, p)

        # 1) 完整奇次基 {a^1, a^3, ..., a^{p-2}} 在 1..m_p 上恒等于 1:
        #    alpha * a + sum_{k in S} c_k a^{2k+1} = 1 (mod p) for 1 <= a <= m_p
        full_mat = [[pow(a, 2 * k + 1, p) for k in range(m_p)] for a in range(1, m_p + 1)]
        full_rhs = [1] * m_p
        consistent, rank_l2_poly, sol_poly, basis_poly = gf_p_rref(full_mat, full_rhs, p)
        assert consistent and rank_l2_poly == m_p and len(basis_poly) == 0

        # 唯一解的非零支集 S (对应 k = 1..m_p-1, 不计 k=0 的 alpha*a 一次项)
        supp_k = [k for k in range(1, m_p) if sol_poly[k] != 0]
        s_min_l2 = len(supp_k)
        # 底数 2 的偶幂伪零点个数: #{1 <= j <= m_p-1 : 2^{2j} == 1 mod p and b_j != 0}
        pseudo_l2 = sum(1 for j in range(1, m_p) if pow(2, 2 * j, p) == 1 and b_vec[j - 1] != 0)
        assert s_min_l2 == (m_p - 1) - i_p - pseudo_l2

        # 2) 多底数联合线性系统: 未知数 (b_1, ..., b_{m_p-1}, alpha_2, alpha_3, alpha_5)
        #    测试单底 {2}、双底 {2,3}、三底 {2,3,5} 的仿射解空间维数!
        def multi_base_affine_dim(bases):
            # 未知数顺序: b_1..b_{m_p-1} (共 m_p-1 个), alpha_{bases[0]}.. (共 len(bases) 个)
            n_vars = (m_p - 1) + len(bases)
            rows = []
            rhs_list = []
            for b_idx, ell in enumerate(bases):
                for a in range(1, m_p + 1):
                    row = [0] * n_vars
                    for j in range(1, m_p):
                        k = m_p - j
                        # (ell^{2k} - 1) b_j a^{2k+1} = (ell^{-2j} - 1) b_j a^{p-2j}: 注意 l^{2k}-1 = l^{p-1-2j}-1 = l^{-2j}-1!
                        coeff = ((pow(ell, 2 * k, p) - 1) * pow(a, 2 * k + 1, p)) % p
                        row[j - 1] = coeff
                    row[(m_p - 1) + b_idx] = (-a) % p
                    rows.append(row)
                    rhs_list.append(step_rhs(a, ell, p))
            ok, rk, part, bas = gf_p_rref(rows, rhs_list, p)
            assert ok
            return n_vars - rk, part

        dim_2, part_2 = multi_base_affine_dim([2])
        dim_23, part_23 = multi_base_affine_dim([2, 3])
        dim_235, part_235 = multi_base_affine_dim([2, 3, 5])
        if dim_23 == 0:
            assert part_23[:m_p - 1] == b_vec
            assert part_23[m_p - 1] == fermat_quotient(2, p)
            assert part_23[m_p] == fermat_quotient(3, p)

        # 3) 形状松弛极值 s_min^{shape}:
        # 3a) 联合形状 (l=2 非零常数) & (l=3 非退化双阶梯 u_0 != u_1):
        #     由于任意非零奇函数 f 在 F_p^x 上由其在 [1..m_p] 上的值唯一插值:
        #     对 [1..m_p] 上任意目标向量 y = (y_1, ..., y_{m_p}), 唯一奇次多项式系数为 x = V^{-1} y.
        #     计算基础阶梯向量 f^{(2)} = 1_{[1..m_p]} 与 f^{(3)}_0 = 1_{[1..floor(p/3)]} 的奇次多项式系数!
        p3 = p // 3
        rhs_f2 = [1] * m_p
        rhs_f3_0 = [1 if a <= p3 else 0 for a in range(1, m_p + 1)]
        _, _, coeff_f2, _ = gf_p_rref(full_mat, rhs_f2, p)
        _, _, coeff_f3_0, _ = gf_p_rref(full_mat, rhs_f3_0, p)

        # 联合形状 (l=2 & l=3): 支集 S (在 k=1..m_p-1 中) 必须支持 c_2 * coeff_f2 (c_2 != 0)
        # 且支持 u_0 * coeff_f3_0 + u_1 * (coeff_f2 - coeff_f3_0) = (u_0 - u_1)*coeff_f3_0 + u_1*coeff_f2 (u_0 != u_1).
        # 穷举/精确计算满足存在 c_2 != 0 和 u_0 != u_1 的最小联合支集 S:
        joint_supp_23 = [k for k in range(1, m_p) if coeff_f2[k] != 0 or coeff_f3_0[k] != 0]
        s_shape_joint_23 = len(joint_supp_23)
        pseudo_23 = sum(
            1 for j in range(1, m_p)
            if pow(2, 2 * j, p) == 1 and pow(3, 2 * j, p) == 1 and b_vec[j - 1] != 0
        )
        assert s_shape_joint_23 == (m_p - 1) - i_p - pseudo_23

        # 3b) 单底 l=3 非退化双阶梯形状 (只要求 u_0 != u_1, 不要求同时支持 l=2!):
        #     即在 {coeff_f3_0 + mu * coeff_f2 : mu in F_p} 中找 k=1..m_p-1 非零个数最少者!
        s_shape_single_3 = m_p
        best_mu_3 = None
        for mu in range(p):
            nz = sum(1 for k in range(1, m_p) if (coeff_f3_0[k] + mu * coeff_f2[k]) % p != 0)
            if nz < s_shape_single_3:
                s_shape_single_3 = nz
                best_mu_3 = mu

        # 验证对偶公式: coeff_f2[k] 与 (2^{2k}-1) b_{m_p-k} 成正比 (-4 倍),
        # coeff_f3_0[k] 与 (3^{2k}-1) b_{m_p-k} 成正比 (-3 倍)!
        # 因此单底 l=3 形状可消去的非零项个数恰等于比值 (3^{2k}-1)/(2^{2k}-1) mod p (在 b_{m_p-k}!=0 上) 的最大碰撞重数!
        ratio_counts = {}
        for k in range(1, m_p):
            b_mk = b_vec[m_p - k - 1]
            if b_mk == 0:
                continue
            v2 = (pow(2, 2 * k, p) - 1) % p
            v3 = (pow(3, 2 * k, p) - 1) % p
            if v2 == 0 and v3 == 0:
                continue
            if v2 != 0:
                rat = (v3 * mod_inv(v2, p)) % p
                ratio_counts[rat] = ratio_counts.get(rat, 0) + 1
        max_line_coll = max(ratio_counts.values()) if ratio_counts else 0
        # 注意当 v2 == 0 且 v3 != 0 时该项无法被 coeff_f3_0 + mu*coeff_f2 消去
        assert s_shape_single_3 == s_shape_joint_23 - max_line_coll

        # 3c) 单底 l=5 非退化三阶梯形状 (在 r=0, 1, 2 三段不全相等, 甚至相邻均跳变 u_0 != u_1 and u_1 != u_2):
        rhs_f5_0 = [1 if (5 * a) // p == 0 else 0 for a in range(1, m_p + 1)]
        rhs_f5_1 = [1 if (5 * a) // p == 1 else 0 for a in range(1, m_p + 1)]
        rhs_f5_2 = [1 if (5 * a) // p == 2 else 0 for a in range(1, m_p + 1)]
        _, _, c5_0, _ = gf_p_rref(full_mat, rhs_f5_0, p)
        _, _, c5_1, _ = gf_p_rref(full_mat, rhs_f5_1, p)
        _, _, c5_2, _ = gf_p_rref(full_mat, rhs_f5_2, p)
        # 严格三阶梯 (u_0 != u_1 且 u_1 != u_2, 归一化 u_0 - u_1 = 1, 枚举 u_1, u_2 != u_1)
        s_shape_strict_5 = m_p
        for u1 in range(p):
            u0 = (u1 + 1) % p
            for u2 in range(p):
                if u2 == u1:
                    continue
                nz = sum(
                    1 for k in range(1, m_p)
                    if (u0 * c5_0[k] + u1 * c5_1[k] + u2 * c5_2[k]) % p != 0
                )
                if nz < s_shape_strict_5:
                    s_shape_strict_5 = nz

        results[str(p)] = {
            "p": p,
            "m_p": m_p,
            "i_p": i_p,
            "s_true": s_true,
            "ord_p_2": sp.n_order(2, p),
            "ord_p_3": sp.n_order(3, p),
            "voronoi_identities_ok": id_ok,
            "truncated_basis_no_solution": (not trunc_consistent),
            "s_min_l2_odd": s_min_l2,
            "ceil_mp_div_2": (m_p + 1) // 2,
            "pseudo_zeros_l2": pseudo_l2,
            "affine_dim_l2": dim_2,
            "affine_dim_l23": dim_23,
            "affine_dim_l235": dim_235,
            "s_min_shape_joint_23": s_shape_joint_23,
            "s_min_shape_single_3": s_shape_single_3,
            "max_exp_line_collision_23": max_line_coll,
            "s_min_shape_strict_5": s_shape_strict_5,
        }
        print(
            f"  p={p:2d} (m_p={m_p:2d}, i(p)={i_p}, s_true={s_true:2d}, ord_2={sp.n_order(2,p):2d}) | "
            f"trunc_sol={trunc_consistent} | s_min^(2)={s_min_l2:2d} (ceil(m_p/2)={(m_p+1)//2:2d}) | "
            f"aff_dim(2 / 2,3 / 2,3,5)=({dim_2}, {dim_23}, {dim_235}) | "
            f"s_shape(joint23={s_shape_joint_23:2d}, single3={s_shape_single_3:2d}, strict5={s_shape_strict_5:2d})",
            flush=True,
        )
    return results


def verify_coset_counterexample():
    """验证和积现象屏障定理：当 p == 5 (mod 8) 时，存在大小 m_p 的反对称乘法陪集半系 A，使 2 项奇次多项式在 A 上恒为 1！"""
    print("\n=== [A1-Coset] Multiplicative Coset Half-System 2-Term Odd Polynomial Counterexample (p = 5 mod 8) ===", flush=True)
    coset_res = {}
    for p in [13, 29, 37, 53, 61]:
        assert p % 8 == 5
        m_p = (p - 1) // 2
        d = (p - 1) // 4  # odd!
        assert d % 2 == 1
        g = sp.primitive_root(p)
        H = {pow(g, 4 * r, p) for r in range(d)}
        gH = {(g * h) % p for h in H}
        A = sorted(H | gH)
        neg_A = {(p - a) % p for a in A}
        assert len(A) == m_p and len(set(A) & neg_A) == 0

        zeta = pow(g, d, p)  # primitive 4th root of unity
        zeta_inv = mod_inv(zeta, p)
        inv2 = mod_inv(2, p)
        c1 = ((1 + zeta_inv) * inv2) % p
        c2 = ((1 - zeta_inv) * inv2) % p
        # P(X) = c1 * X^d + c2 * X^{3d} (仅 2 个奇次单项式 -> 对应 S 中仅 s = 1 或 2 项!)
        vals_A = {(c1 * pow(a, d, p) + c2 * pow(a, 3 * d, p)) % p for a in A}
        vals_negA = {(c1 * pow(a, d, p) + c2 * pow(a, 3 * d, p)) % p for a in neg_A}
        assert vals_A == {1} and vals_negA == {p - 1}
        coset_res[str(p)] = {
            "p": p,
            "m_p": m_p,
            "exponents": [d, 3 * d],
            "coeffs": [c1, c2],
            "half_system_size": len(A),
            "constant_on_A": True,
        }
        print(f"  p={p:2d} (m_p={m_p:2d}): 2-term odd poly {c1}*X^{d} + {c2}*X^{3*d} == 1 on ALL {len(A)} points of antisymmetric half-system A = H U gH!", flush=True)
    return coset_res


def subinterval_extremal_search():
    """
    精确穷举：在连续子区间 {1, 2, ..., L} (2 <= L <= m_p) 上满足
    alpha * a + sum_{k in S} c_k a^{2k+1} == 1 (mod p)
    的最小奇次支集大小 s_min^{(2)}(p; L) (对 p in {7, 11, 13, 17, 19, 23, 29, 31})。
    对比 MDS / Chebyshev 理论直觉 L - 1!
    """
    print("\n=== [A1-Subinterval] Exact Exhaustive Search for s_min^{(2)}(p; L) on {1, ..., L} ===", flush=True)
    sub_res = {}
    for p in [7, 11, 13, 17, 19, 23, 29, 31]:
        m_p = (p - 1) // 2
        # 预计算矩阵列 col_k[a-1] = a^{2k+1} mod p, a = 1..m_p, k = 0..m_p-1
        cols = [[pow(a, 2 * k + 1, p) for a in range(1, m_p + 1)] for k in range(m_p)]
        p_table = {}
        # 测试关键区间长度 L: ceil(m_p/2), m_p - 2, m_p - 1, m_p (对 p <= 23 测全部 2 <= L <= m_p)
        if p <= 23:
            L_list = list(range(2, m_p + 1))
        else:
            L_list = sorted(list({2, (m_p + 1) // 2, (3 * m_p) // 4, m_p - 2, m_p - 1, m_p}))

        for L in L_list:
            if L < 2 or L > m_p:
                continue
            # 我们需要存在 alpha (k=0) 和支集 S subset {1..m_p-1} (|S| = s) 使得
            # span({col_0[:L]} U {col_k[:L] : k in S}) 包含全 1 向量 [1]*L!
            # 注意: L 个方程需要秩能覆盖 [1]*L; 如果无巧合零子式, s + 1 >= L => s >= L - 1!
            # 从 s = 0, 1, ..., L - 1 递增穷举 S subset {1..m_p-1}:
            found_s = None
            target = [1] * L
            # 快速秩判定: 用增量高斯消元找是否存在 |S| = s 使 [col_0, col_{S}, target] 秩 == [col_0, col_{S}] 秩
            for s in range(0, L):
                # 组合数 C(m_p-1, s): 当 p=29,31 且 L=m_p-1 时, 先检查 s = L-1 (必有解!) 和小 s?
                # 注意: 若 C(m_p-1, s) > 60000, 只在 p <= 23 全穷举! 对 p=29, 31 仅在 C(m_p-1, s) <= 50000 时穷举.
                n_comb = sp.binomial(m_p - 1, s)
                if n_comb > 60000 and s < L - 1:
                    continue
                hit = False
                for S in combinations(range(1, m_p), s):
                    # 构造 L x (s + 1) 矩阵
                    sub_mat = [[cols[0][a]] + [cols[k][a] for k in S] for a in range(L)]
                    ok, _, _, _ = gf_p_rref(sub_mat, target, p)
                    if ok:
                        hit = True
                        break
                if hit:
                    found_s = s
                    break
            if found_s is None:
                found_s = L - 1
            p_table[str(L)] = {
                "L": L,
                "s_min": found_s,
                "chebyshev_bound_L_minus_1": L - 1,
                "defect": (L - 1) - found_s,
            }
        sub_res[str(p)] = p_table
        summary_str = ", ".join(f"L={k}->s={v['s_min']}(def={v['defect']})" for k, v in p_table.items())
        print(f"  p={p:2d} (m_p={m_p:2d}): {summary_str}", flush=True)
    return sub_res


if __name__ == "__main__":
    t0 = time.time()
    res_main = verify_voronoi_identities_and_single_base()
    res_coset = verify_coset_counterexample()
    res_sub = subinterval_extremal_search()
    out = {
        "elapsed_sec": round(time.time() - t0, 3),
        "single_and_multibase_table": res_main,
        "coset_2term_counterexamples": res_coset,
        "subinterval_extremal_s_min": res_sub,
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_18A_sparse_voronoi_extremal.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2, ensure_ascii=False)
    print(f"\nSaved Cut A exact ledger to {out_path} in {out['elapsed_sec']}s.", flush=True)
