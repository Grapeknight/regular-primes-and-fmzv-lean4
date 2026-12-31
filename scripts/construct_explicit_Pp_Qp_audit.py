"""
显式局部标架 (P_p, Q_p) 构造与全素数 100% 零漏洞审计器:
目标: 对每一个素数 p, 构造 100% 显式闭式矩阵 P_p, Q_p in GL_{2n}(Q_p) (不含任何数值搜索或高斯主元猜测!),
使得 \tilde{M} = P_p * \hat{K} * Q_p 严格满足:
  (1) \tilde{M} in M_{2n}(Z_{(p)})  (逐元素 v_p >= 0, 零违例!);
  (2) E_p^{explicit} := v_p(det P_p) + v_p(det Q_p) 给出显式初等公式;
  (3) 对 p > m2 且 p in W_5, rank_{F_p}(\tilde{M} mod p) <= 2n - G_p^{explicit} (从而 v_p(det K) >= G_p^{explicit} - E_p^{explicit});
  (4) 渐近净盈余常数 c_0 = lim_{k->inf} (1/n^2) sum_p (G_p^{explicit} - E_p^{explicit}) log p > 0!

先在 k = 2 (m1=6, m2=8, n=14) 的 Zone III 素数 p = 11, 13 上测试双极点桶 {u1, p - u1} 的最简闭式 Newton 差商基 + 碰撞点求值消元!
"""
import math
from fractions import Fraction
import numpy as np
import sympy as sp
from probe_13_pade_and_pathC import pf_fast_clean as pf_fast
from check_small_u_limit_34 import vp_int

def vp_frac(q: Fraction, p: int) -> int:
    if q == 0:
        return 999
    return vp_int(q.numerator, p) - vp_int(q.denominator, p)

def build_exact_M_2n_fraction(m1: int, m2: int):
    """Build exact 2n x 2n matrix M = [M_C3 | Lambda_{3,4}] over Q (for k <= 6 fast exact Fraction audit)."""
    lam_uk = {}
    for u in range(1, m2 + 1):
        for kw in range(1, 7):
            acc = Fraction(0)
            for d_end, sgn_end in [(4, -1), (3, +1)]:
                for i in range(-u - 1, u + 2):
                    num_d = abs(d_end * i - 1)
                    if 0 < num_d < d_end * u:
                        acc += Fraction(sgn_end * (d_end ** kw), num_d ** kw)
            lam_uk[(u, kw)] = acc

    L_rows = [(b, r0) for b in range(1, m1 + 1) for r0 in (1, 2)] + [(c, 2) for c in range(m1 + 1, m2 + 1)]
    R_rows = [(a, r) for a in range(1, m1 + 1) for r in (3, 4)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    all_rows = L_rows + R_rows
    V_cols = [(b, s) for b in range(1, m1 + 1) for s in (1, 2)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    n = len(V_cols)

    M = [[Fraction(0) for _ in range(2 * n)] for _ in range(2 * n)]
    for i, (u, rho) in enumerate(all_rows):
        for j, (v, s) in enumerate(V_cols):
            pf = pf_fast(u, rho, v, s)
            M[i][j] = sum((val for (uk_u, kw), val in pf.items() if kw == 3), Fraction(0))
            M[i][n + j] = sum((val * lam_uk[uk] for uk, val in pf.items()), Fraction(0))
    return M, all_rows, V_cols, lam_uk

# Let's test Confluent Newton Basis on each folded bucket B_alpha for Zone III (m2 < p <= 2*m2)!
# Wait: what IS the Confluent Newton Basis for a 2-pole bucket {u1, u2} with u1 + u2 = p (u1 < p/2 < u2)?
# Look! For pole u1 (multiplicity R1 in {2, 4}): w1 = +u1, eps1 = +1.
# For pole u2 = p - u1 (multiplicity R2 in {2, 4}): w2 = -u2 = u1 - p, eps2 = -1! Note w1 - w2 = +p !!
# Consider the rational functions:
#   f_{1, r}(t) = E_{u1, r}(t) = (t + u1)^{-r} + (-1)^r (t - u1)^{-r}   (1 <= r <= R1)
#   f_{2, r}(t) = (-1)^r E_{u2, r}(t) = (t + w2)^{-r} + (-1)^r (t - w2)^{-r}  (1 <= r <= R2), where w2 = u1 - p!
# The Confluent Newton Basis on node sequence (w1 repeated R1 times, then w2 repeated R2 times) is:
#   For m = 1..R1:
#     Phi_m(t) = (t + w1)^{-m} + (-1)^m (t - w1)^{-m} = E_{u1, m}(t)  (UNCHANGED!)
#   For m = R1 + 1 .. R1 + R2 (write m = R1 + r2, 1 <= r2 <= R2):
#     Phi_{R1 + r2}(t) = (t + w1)^{-R1} (t + w2)^{-r2} + (-1)^{R1 + r2} (t - w1)^{-R1} (t - w2)^{-r2} !!
# WAIT A SECOND!!
# Express Phi_{R1 + r2}(t) as an EXPLICIT closed-form linear combination of {f_{1, r}}_{r=1..R1} and {f_{2, q}}_{q=1..r2}!!
# Partial fraction of 1 / ((t + w1)^{R1} (t + w2)^{r2}) where w1 - w2 = p:
#   1 / ((t + w1)^{R1} (t + w2)^{r2})
#   = sum_{r=1}^{R1} comb(R1 - r + r2 - 1, r2 - 1) * (-1)^{R1 - r} / (w2 - w1)^{R1 + r2 - r} * (t + w1)^{-r}
#   + sum_{q=1}^{r2} comb(r2 - q + R1 - 1, R1 - 1) * (-1)^{r2 - q} / (w1 - w2)^{R1 + r2 - q} * (t + w2)^{-q} !!
# Since w1 - w2 = p and w2 - w1 = -p:
#   The coefficient of f_{2, r2}(t) (when q = r2) is 1 / p^{R1} !!
#   So this basis transformation matrix T_row is LOWER TRIANGULAR with diagonal (1, ..., 1 [R1 times], p^{-R1}, ..., p^{-R1} [R2 times]),
#   hence det(T_row) = p^{- R1 * R2} => v_p(det T_row) = - R1 * R2 !!
# AND similarly on V_cols (multiplicities S1, S2 in {1, 2}):
#   Psi_s(t) = O_{u1, s}(t) for 1 <= s <= S1,
#   Psi_{S1 + s2}(t) = (t + w1)^{-S1} (t + w2)^{-s2} + (-1)^{S1 + s2 + 1} (t - w1)^{-S1} (t - w2)^{-s2} !!
#   T_col is Triangular with diagonal (1 [S1 times], p^{-S1} [S2 times]) => v_p(det T_col) = - S1 * S2 !!

# HOLD EVERYTHING!! LET'S TEST WHAT M LOOKS LIKE IN THIS EXACT CLOSED-FORM CONFLUENT NEWTON BASIS AT k = 2, p = 11 and p = 13 !!
def newton_row_combo(u1, R1, u2, R2, p):
    """Return (R1+R2) x (R1+R2) matrix T over Fraction expressing Phi_1..Phi_{R1+R2} in terms of [E_{u1,1..R1}, E_{u2,1..R2}]."""
    assert u1 + u2 == p
    D = R1 + R2
    T = [[Fraction(0) for _ in range(D)] for _ in range(D)]
    for r in range(1, R1 + 1):
        T[r - 1][r - 1] = Fraction(1)
    # w1 = u1, w2 = u1 - p => w1 - w2 = p, w2 - w1 = -p. Note f_{2, q} = (-1)^q E_{u2, q}!
    for r2 in range(1, R2 + 1):
        row_i = R1 + r2 - 1
        for r in range(1, R1 + 1):
            c = Fraction(math.comb(R1 - r + r2 - 1, r2 - 1) * ((-1) ** (R1 - r)), (-p) ** (R1 + r2 - r))
            T[row_i][r - 1] = c
        for q in range(1, r2 + 1):
            c = Fraction(math.comb(r2 - q + R1 - 1, R1 - 1) * ((-1) ** (r2 - q)), (p) ** (R1 + r2 - q))
            T[row_i][R1 + q - 1] = c * ((-1) ** q)
    return T

def newton_col_combo(u1, S1, u2, S2, p):
    """Return (S1+S2) x (S1+S2) matrix Q^T expressing Psi_1..Psi_{S1+S2} in terms of [O_{u1,1..S1}, O_{u2,1..S2}]."""
    assert u1 + u2 == p
    D = S1 + S2
    T = [[Fraction(0) for _ in range(D)] for _ in range(D)]
    for s in range(1, S1 + 1):
        T[s - 1][s - 1] = Fraction(1)
    # Note g_{2, q} = (-1)^{q+1} O_{u2, q}!
    for s2 in range(1, S2 + 1):
        row_j = S1 + s2 - 1
        for s in range(1, S1 + 1):
            c = Fraction(math.comb(S1 - s + s2 - 1, s2 - 1) * ((-1) ** (S1 - s)), (-p) ** (S1 + s2 - s))
            T[row_j][s - 1] = c
        for q in range(1, s2 + 1):
            c = Fraction(math.comb(s2 - q + S1 - 1, S1 - 1) * ((-1) ** (s2 - q)), (p) ** (S1 + s2 - q))
            T[row_j][S1 + q - 1] = c * ((-1) ** (q + 1))
    return T

m1, m2 = 6, 8
M_mat, all_rows, V_cols, _ = build_exact_M_2n_fraction(m1, m2)
n = len(V_cols)

for p in [11, 13]:
    print(f"\n================ [Test Newton Basis at k=2 (m1=6, m2=8), p={p}] ================")
    # Build global P_newton (2n x 2n) and Q_newton (2n x 2n) applying Newton basis to EVERY paired bucket {u1, p-u1}!
    P_newt = [[Fraction(1 if i == j else 0) for j in range(2 * n)] for i in range(2 * n)]
    Q_newt = [[Fraction(1 if i == j else 0) for j in range(2 * n)] for i in range(2 * n)]
    vp_det_P = 0
    vp_det_Q = 0
    for u1 in range(max(1, p - m2), (p - 1) // 2 + 1):
        u2 = p - u1
        if u2 > m2: continue
        r1_idx = [next(i for i, x in enumerate(all_rows) if x == (u1, r)) for r in (range(1, 5) if u1 <= m1 else range(1, 3))]
        r2_idx = [next(i for i, x in enumerate(all_rows) if x == (u2, r)) for r in (range(1, 5) if u2 <= m1 else range(1, 3))]
        R1, R2 = len(r1_idx), len(r2_idx)
        T_r = newton_row_combo(u1, R1, u2, R2, p)
        comb_r = r1_idx + r2_idx
        for a_i, gi in enumerate(comb_r):
            for b_j in range(2 * n): P_newt[gi][b_j] = Fraction(0)
            for b_i, gj in enumerate(comb_r):
                P_newt[gi][gj] = T_r[a_i][b_i]
        vp_det_P -= R1 * R2

        c1_idx = [next(j for j, x in enumerate(V_cols) if x == (u1, s)) for s in (range(1, 3) if u1 <= m1 else range(1, 2))]
        c2_idx = [next(j for j, x in enumerate(V_cols) if x == (u2, s)) for s in (range(1, 3) if u2 <= m1 else range(1, 2))]
        S1, S2 = len(c1_idx), len(c2_idx)
        T_c = newton_col_combo(u1, S1, u2, S2, p)
        comb_c = c1_idx + c2_idx
        # Apply to BOTH left (C3) and right (Lambda) V-columns, or ONLY right V-columns?! Let's check BOTH!
        for offset, mult_cnt in [(0, 1), (n, 1)]:
            for a_i, gi in enumerate(comb_c):
                for b_j in range(2 * n): Q_newt[b_j][offset + gi] = Fraction(0)
                for b_i, gj in enumerate(comb_c):
                    Q_newt[gj + offset][gi + offset] = T_c[a_i][b_i]
            vp_det_Q -= S1 * S2

    # Multiply P_newt * M * Q_newt and inspect v_p of every block!
    P_sp = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in P_newt])
    M_sp = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in M_mat])
    Q_sp = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in Q_newt])
    MN_sp = P_sp * M_sp * Q_sp

    min_v_left = 999
    min_v_right = 999
    for i in range(2 * n):
        for j in range(n):
            q = MN_sp[i, j]
            if q != 0:
                min_v_left = min(min_v_left, vp_int(int(q.p), p) - vp_int(int(q.q), p))
        for j in range(n, 2 * n):
            q = MN_sp[i, j]
            if q != 0:
                min_v_right = min(min_v_right, vp_int(int(q.p), p) - vp_int(int(q.q), p))
    print(f"  vp(det P_newt) + vp(det Q_newt) = {vp_det_P} + {vp_det_Q} = {vp_det_P + vp_det_Q}")
    print(f"  After Newton basis: min v_p(Left C3 block) = {min_v_left}, min v_p(Right Lambda block) = {min_v_right}")
    # Print v_p of Left C3 block for paired bucket u1 = p - 8 (e.g., u1=3, u2=8 at p=11)!
    u1_t = p - 8
    u2_t = 8
    r_sub = [i for i, (u, _) in enumerate(all_rows) if u in (u1_t, u2_t)]
    c_sub = [j for j, (v, _) in enumerate(V_cols) if v in (u1_t, u2_t)]
    print(f"  Bucket ({u1_t}, {u2_t}) Left C3 v_p:")
    for i in r_sub:
        print("   ", f"{str(all_rows[i]):8s}:", [vp_int(int(MN_sp[i, j].p), p) - vp_int(int(MN_sp[i, j].q), p) if MN_sp[i, j] != 0 else 99 for j in c_sub])
    print(f"  Bucket ({u1_t}, {u2_t}) Right Lambda v_p:")
    for i in r_sub:
        print("   ", f"{str(all_rows[i]):8s}:", [vp_int(int(MN_sp[i, n + j].p), p) - vp_int(int(MN_sp[i, n + j].q), p) if MN_sp[i, n + j] != 0 else 99 for j in c_sub])
