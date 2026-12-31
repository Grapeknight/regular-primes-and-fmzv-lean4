"""
1秒极速精确核算:
1. [Gap 2 通用桶行列式质因子全集 P_max]:
   直接用有理数 (与 p0, alpha, k 完全无关的符号折返位移 w = 0, -1, +1) 算出所有可能出现在 p0 in (8/3 k, 3k] (即 4k < 1.5 p0) 中的通用桶矩阵的精确有理行列式及其分子质因子!
   一旦列出全部有限个质因子 (如 19 等), 则对一切满足 p0 in (8/3 k, 3k] 且 p0 > P_max 的素数 p0, det K_{3k, 4k}^mix != 0 100% 纯代数封闭得证!
2. [Gap 1 Zone III (m2 < p <= 2*m2) 显式初等标架 (P_p, Q_p) 与净盈余常数 c_0 > 0]:
   测试最简洁的 100% 显式分块标架在 k = 2..12 全素数上的零违例整性与连续极限 c_0!
"""
import math
from fractions import Fraction
import sympy as sp
import numpy as np
from check_small_u_limit_34 import build_and_snf_mod_pM

# ==============================================================================
# PART 1: Universal Symbolic Bucket Matrices for Gap 2 (when 8/3 k < p0 <= 3k)
# ==============================================================================
# When 8/3 k < p0 <= 3k (so m1 = 3k >= p0, m2 = 4k < 1.5 * p0):
# What are ALL possible buckets B_alpha for alpha in {0, 1, ..., (p0-1)/2}?
# 1) alpha = 0: single pole u = p0 <= 3k = m1 -> ALWAYS Core ('C'), with 4*p0 > 3*p0 > 2*p0 > p0:
#    Wait: how many multiples of p0 are in 0 < |4i - 1| < 4*p0 and 0 < |3i - 1| < 3*p0?!
#    - For d = 4: |4i - 1| < 4*p0 with p0 | |4i - 1| => |4i - 1| in {1*p0, 3*p0} (since 4i-1 is odd!).
#      So mu_4(p0, kw) = -(4/1)^kw - (4/3)^kw!
#    - For d = 3: |3i - 1| < 3*p0 with p0 | |3i - 1| => |3i - 1| in {1*p0, 2*p0} (since gcd(3,p0)=1!).
#      So mu_3(p0, kw) = +(3/1)^kw + (3/2)^kw!
#    Let's write a completely general universal bucket builder given:
#      poles_spec = list of (role in {'C', 'O'}, eps in {+1, -1}, shift_m in Z, step_4_list, step_3_list, is_alpha_zero)
#    where u = eps * alpha + shift_m * p0, so w = eps * u = alpha + (eps * shift_m) * p0 => delta = eps * shift_m in Z!

def universal_lam_coeff(c4_mults, c3_mults, kw: int) -> Fraction:
    """Coefficient of p0^{-kw} in Lambda_{3,4}(O_{u, kw}), where |4i-1| = m*p0 for m in c4_mults, |3i-1| = m*p0 for m in c3_mults."""
    acc = Fraction(0)
    for m in c3_mults:
        acc += Fraction(3, m) ** kw
    for m in c4_mults:
        acc -= Fraction(4, m) ** kw
    return acc

def universal_pf_top(eps1, d1, r, eps2, d2, s, is_alpha_zero=False):
    """
    Exact coefficient of p0^{-(r+s-kw)} in partial fraction of E_{u1, r} * O_{u2, s}
    when u1 = eps1*alpha + m1_p*p0 (so eps1*u1 = alpha + d1*p0) and eps2*u2 = alpha + d2*p0!
    Wait: E_{u, r}(t) = eps^r * E_r(t; alpha + d*p0), O_{u, s}(t) = eps^{s+1} * O_s(t; alpha + d*p0)!
    And O_kw(t; alpha + d*p0) = eps_pole^{kw+1} * O_{u_pole, kw}(t)!
    Let's compute directly by substituting a large symbolic prime or exact rational formula!
    """
    # Even simpler and 100% bug-free: evaluate on two distinct primes p_a = 101, p_b = 103 with concrete alpha
    # OR write the exact rational formula AND cross-check against build_M_2n_mod_p0!
    res = []  # list of (pole_idx in {1, 2}, kw, coeff_of_p0^{-(r+s-kw)})
    sgn_pre = (eps1 ** r) * (eps2 ** (s + 1))
    if d1 == d2:
        # Same pole! u1 == u2 (so eps1 == eps2)
        res.append((1, r + s, Fraction(1)))
        if is_alpha_zero:
            # u1 = d1 * p0 (with eps1=+1, alpha=0), so 2*u1 = (2*d1)*p0!
            two_d = 2 * d1
            for kw in range(1, max(r, s) + 1):
                val = Fraction(0)
                if kw <= r:
                    val -= Fraction(math.comb(r + s - kw - 1, r - kw), two_d ** (r + s - kw))
                if kw <= s:
                    val += Fraction(math.comb(r + s - kw - 1, s - kw), two_d ** (r + s - kw))
                if val != 0:
                    res.append((1, kw, val))
    else:
        # Distinct poles in same folded bucket! w1 = alpha + d1*p0, w2 = alpha + d2*p0.
        # Note: if alpha != 0, w1 + w2 = 2*alpha + (d1+d2)*p0 is NOT 0 mod p0! Only w2 - w1 = (d2 - d1)*p0 is 0 mod p0!
        # Wait: what if alpha == 0?! If alpha == 0 and m2 < 2*p0, bucket alpha=0 has ONLY ONE pole u = p0!
        assert not is_alpha_zero
        diff21 = d2 - d1  # (w2 - w1) / p0, non-zero integer!
        for kw in range(1, r + 1):
            j = r - kw
            # From 1/(t + w1)^r * 1/(t + w2)^s at t = -w1: (w2 - w1)^{-(s+j)} * (-1)^j * comb(s+j-1, j)
            c = Fraction(math.comb(s + j - 1, j) * ((-1) ** j), diff21 ** (s + j))
            # Multiply by sgn_pre and map O_kw(t; w1) back to O_{u1, kw}(t) which brings factor eps1^{kw+1}
            res.append((1, kw, c * sgn_pre * (eps1 ** (kw + 1))))
        diff12 = d1 - d2
        for kw in range(1, s + 1):
            j = s - kw
            c = Fraction(math.comb(r + j - 1, j) * ((-1) ** j), diff12 ** (r + j))
            res.append((2, kw, c * sgn_pre * (eps2 ** (kw + 1))))
    return res

def compute_universal_bucket_det(poles_cfg, is_alpha_zero=False) -> Fraction:
    """
    poles_cfg: list of tuples (role in {'C','O'}, eps in {+1,-1}, d in Z, c4_mults, c3_mults)
    Returns exact rational determinant of the universal scaled bucket block!
    """
    L_rows = []
    R_rows = []
    V_cols = []
    for idx, (role, eps, d, c4m, c3m) in enumerate(poles_cfg):
        if role == 'C':
            L_rows.extend([(idx, 1), (idx, 2)])
            R_rows.extend([(idx, 3), (idx, 4)])
            V_cols.extend([(idx, 1), (idx, 2)])
        else:
            L_rows.append((idx, 2))
            R_rows.append((idx, 1))
            V_cols.append((idx, 1))
    all_rows = L_rows + R_rows
    nb = len(V_cols)
    mat = [[Fraction(0) for _ in range(2 * nb)] for _ in range(2 * nb)]
    for i, (p_i, rho) in enumerate(all_rows):
        _, eps1, d1, c4_1, c3_1 = poles_cfg[p_i]
        # Left block: C3 (only survives mod p0 if raw pole order == r_wt + c_wt = rho + s - 3!)
        # Wait: universal_pf_top returns terms of exact order p0^{-(rho + s - kw)}.
        # For C3 (kw = 3), order is p0^{-(rho + s - 3)}, which multiplied by p0^{(rho-1)+(s-2)} = p0^{rho+s-3} gives EXACT order p0^0!
        for j, (p_j, s) in enumerate(V_cols):
            _, eps2, d2, _, _ = poles_cfg[p_j]
            pf_terms = universal_pf_top(eps1, d1, rho, eps2, d2, s, is_alpha_zero=is_alpha_zero)
            c3_val = sum((val for (which, kw, val) in pf_terms if kw == 3), Fraction(0))
            mat[i][j] = c3_val
            # Right block: Lambda_{3,4}. Scaled by p0^{(rho-1)+(s+1)} = p0^{rho+s}.
            # Term (which, kw, val) has p0^{-(rho+s-kw)} * (lam_top * p0^{-kw}) = p0^{-(rho+s)}!
            lam_val = Fraction(0)
            for (which, kw, val) in pf_terms:
                pole_owner = p_i if which == 1 else p_j
                _, _, _, c4m, c3m = poles_cfg[pole_owner]
                lam_val += val * universal_lam_coeff(c4m, c3m, kw)
            mat[i][nb + j] = lam_val
    sp_mat = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in mat])
    d_rat = sp_mat.det()
    return Fraction(int(d_rat.p), int(d_rat.q))

print("=== [Part 1] Enumerating ALL Possible Universal Bucket Configurations for 2k < p0 <= 3k ===")
# Let's enumerate all valid step combinations when 8/3 k < p0 <= 3k (so m1 = 3k >= p0, m2 = 4k < 1.5*p0)!
# For alpha = 0: u = p0 <= m1 ('C'), 4u = 4p0 -> c4=[1,3], 3u = 3p0 -> c3=[1,2].
det_a0 = compute_universal_bucket_det([('C', +1, 1, [1, 3], [1, 2])], is_alpha_zero=True)
print(f"  [alpha = 0] Single pole u = p0 ('C'): exact universal det = {det_a0} (num factors: {sp.factorint(abs(det_a0.numerator))})")

# For alpha in {1, ..., (p0-1)/2} when 8/3 k < p0 <= 3k:
# Note u1 = alpha in (0, p0/2):
#   Possible (c4_1, c3_1) for u1 in (0, p0/2):
#     - Region A1: 0 < u1 < p0/4       => c4=[],  c3=[]
#     - Region A2: p0/4 < u1 < p0/3    => c4=[1], c3=[]
#     - Region A3: p0/3 < u1 < p0/2    => c4=[1], c3=[1]
#   Pole u2 = p0 - alpha in (p0/2, p0) (since p0 <= 3k = m1, u2 is ALWAYS 'C'!):
#     Note u2 = p0 - u1! So:
#     - If u1 in A1 (u1 < p0/4 => 3p0/4 < u2 < p0):
#         4*u2 in (3p0, 4p0) => c4_2 = [1, 3]; 3*u2 in (9p0/4, 3p0) > 2p0 => c3_2 = [1, 2]!
#     - If u1 in A2 (p0/4 < u1 < p0/3 => 2p0/3 < u2 < 3p0/4):
#         4*u2 in (8p0/3, 3p0) < 3p0 => c4_2 = [1]; 3*u2 in (2p0, 9p0/4) > 2p0 => c3_2 = [1, 2]!
#     - If u1 in A3 (p0/3 < u1 < p0/2 => p0/2 < u2 < 2p0/3):
#         4*u2 in (2p0, 8p0/3) < 3p0 => c4_2 = [1]; 3*u2 in (1.5p0, 2p0) < 2p0 => c3_2 = [1]!
#   Pole u3 = p0 + alpha in (p0, 1.5*p0):
#     Since m2 = 4k < 1.5*p0, u3 may be ABSENT (if p0 + alpha > 4k), OR Core 'C' (if p0 + alpha <= 3k), OR Outer 'O' (if 3k < p0 + alpha <= 4k)!
#     What are (c4_3, c3_3) for u3 = p0 + u1 in (p0, 1.5*p0)?
#       4*u3 = 4*p0 + 4*u1 in (4p0, 6p0):
#         - if u1 < p0/4 (A1): 4*u3 in (4p0, 5p0) => c4_3 = [1, 3]
#         - if u1 > p0/4 (A2, A3): 4*u3 in (5p0, 6p0) => c4_3 = [1, 3, 5]
#       3*u3 = 3*p0 + 3*u1 in (3p0, 4.5p0):
#         - if u1 < p0/3 (A1, A2): 3*u3 in (3p0, 4p0) => c3_3 = [1, 2]
#         - if u1 > p0/3 (A3): 3*u3 in (4p0, 4.5p0) => c3_3 = [1, 2, 4]
#   WAIT A SECOND!! THERE ARE ONLY 3 * 3 = 9 UNIVERSAL BUCKET CONFIGURATIONS IN THE ENTIRE UNIVERSE FOR 8/3 k < p0 <= 3k!!
configs_A = [
    ("A1 (0 < alpha < p0/4)",    [],  [],  [1, 3], [1, 2], [1, 3],    [1, 2]),
    ("A2 (p0/4 < alpha < p0/3)", [1], [],  [1],    [1, 2], [1, 3, 5], [1, 2]),
    ("A3 (p0/3 < alpha < p0/2)", [1], [1], [1],    [1],    [1, 3, 5], [1, 2, 4]),
]
all_bad_primes = set()
for name, c4_1, c3_1, c4_2, c3_2, c4_3, c3_3 in configs_A:
    for u3_status in ["absent", "C", "O"]:
        cfg = [('C', +1, 0, c4_1, c3_1), ('C', -1, -1, c4_2, c3_2)]
        if u3_status in ("C", "O"):
            cfg.append((u3_status, +1, +1, c4_3, c3_3))
        d_val = compute_universal_bucket_det(cfg, is_alpha_zero=False)
        facs = sp.factorint(abs(d_val.numerator)) if d_val != 0 else "ZERO!!"
        if d_val != 0:
            all_bad_primes.update(facs.keys())
        print(f"  {name:26s} | u3={u3_status:6s} | det = {str(d_val):28s} | num_primes = {facs}")

print(f"\n  ==> ALL BAD PRIMES across all 10 universal configurations for p0 in (8/3 k, 3k]: {sorted(all_bad_primes)} !!")
