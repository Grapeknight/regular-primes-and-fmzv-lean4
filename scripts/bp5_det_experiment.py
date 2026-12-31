import math
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ
from bp5_exact_scan import pf_fast, precompute_Fuk, build_K_matrix, intervals_to_jumps

# Step functions to test
W_3456 = [
    (Fraction(1, 6), Fraction(1, 5), 1),
    (Fraction(1, 5), Fraction(1, 4), -2),
    (Fraction(1, 3), Fraction(2, 5), 3),
]  # mu = 3/20 = 0.15, 1/(2*mu) = 3.3333, J2 = 0, J3 = 0

W_346 = [
    (Fraction(1, 6), Fraction(1, 4), 5),
    (Fraction(1, 4), Fraction(1, 3), -21),
]  # mu = 1/6 = 0.1667, 1/(2*mu) = 3.0000, J3 = 0

W_234 = [
    (Fraction(1, 4), Fraction(1, 3), 2),
    (Fraction(1, 3), Fraction(1, 2), -5),
]  # mu = 1/4 = 0.25, 1/(2*mu) = 2.0000, d_max = 4, J3 = 0

def analyze_config(name, step_ivals, mu_frac, gen_basis_fn, param_list):
    jumps = intervals_to_jumps(step_ivals)
    mu = float(mu_frac)
    ideal_area = 1.0 / (2.0 * mu)
    print(f"\n==================================================================")
    print(f"Config: {name} | mu = {mu_frac} ({mu:.4f}) | Ideal Area 1/(2*mu) = {ideal_area:.4f}")
    print(f"==================================================================")
    print(f"{'param':>5s} | {'n':>3s} | {'det!=0':>6s} | {'log|det|/n^2':>13s} | {'log(den)/n^2':>13s} | {'log|num|/n^2':>13s} | {'IdealArea':>9s}")
    for m in param_list:
        rows, cols = gen_basis_fn(m)
        assert len(rows) == len(cols)
        n = len(rows)
        DM = build_K_matrix(rows, cols, jumps)
        det_q = DM.det()  # exact QQ element!
        if det_q == 0:
            print(f"{m:5d} | {n:3d} | {'ZERO!':>6s} |")
            continue
        num = abs(int(det_q.numerator))
        den = abs(int(det_q.denominator))
        log_num = math.log(num) if num > 0 else 0.0
        log_den = math.log(den) if den > 0 else 0.0
        log_det = log_num - log_den
        sgn = "+" if det_q > 0 else "-"
        print(f"{m:5d} | {n:3d} | {sgn:>6s} | {log_det/(n*n):13.5f} | {log_den/(n*n):13.5f} | {log_num/(n*n):13.5f} | {ideal_area:9.5f}")

# Basis generators:
# 1. Symmetric (1,2,3) x (1,2,3): n = 3m
def basis_sym33(m):
    b = [(a, r) for a in range(1, m + 1) for r in (1, 2, 3)]
    return b, b

# 2. Alternating (1,2,3)/(1,2) vs (1,2)/(1,2,3): for m even, n = 5m/2
def basis_alt32(m):
    rows, cols = [], []
    for a in range(1, m + 1):
        if a % 2 == 1:
            rows.extend([(a, 1), (a, 2), (a, 3)])
            cols.extend([(a, 1), (a, 2)])
        else:
            rows.extend([(a, 1), (a, 2)])
            cols.extend([(a, 1), (a, 2), (a, 3)])
    return rows, cols

# 3. Asymmetric: rows a=1..2k, r=1,2,3 (n=6k); cols b=1..3k, s=1,2 (n=6k)
def basis_asym_3_vs_2(k):
    rows = [(a, r) for a in range(1, 2 * k + 1) for r in (1, 2, 3)]
    cols = [(b, s) for b in range(1, 3 * k + 1) for s in (1, 2)]
    return rows, cols

# 4. Mixed orders (HTI style: Z ~ 0.15 (3,3), Y ~ 0.30 alt (2,1)/(1,2), rest up to X ~ 0.56 (1,1)):
def basis_mixed_hti(k):
    # Let's make an explicit clean family parameterized by k:
    # a = 1..k: (1,2,3) on both (3k)
    # a = k+1..3k: alt (1,2)/(1) vs (1)/(1,2) (3k)
    # a = 3k+1..7k: (1) on both (4k)
    # Total n = 10k! Here Z = 0.10, 2Y-Z = 0.30, X = 0.70!
    rows, cols = [], []
    for a in range(1, k + 1):
        rows.extend([(a, 1), (a, 2), (a, 3)])
        cols.extend([(a, 1), (a, 2), (a, 3)])
    for a in range(k + 1, 3 * k + 1):
        if (a - k) % 2 == 1:
            rows.extend([(a, 1), (a, 2)])
            cols.extend([(a, 1)])
        else:
            rows.extend([(a, 1)])
            cols.extend([(a, 1), (a, 2)])
    for a in range(3 * k + 1, 7 * k + 1):
        rows.append((a, 1))
        cols.append((a, 1))
    return rows, cols

analyze_config("W_3456 + Sym (3,3)", W_3456, Fraction(3, 20), basis_sym33, [1, 2, 4, 6, 8, 10, 12])
analyze_config("W_3456 + Alt (3,2)/(2,3)", W_3456, Fraction(3, 20), basis_alt32, [2, 4, 6, 8, 10, 12, 14])
analyze_config("W_3456 + Asym (2k x 3) vs (3k x 2)", W_3456, Fraction(3, 20), basis_asym_3_vs_2, [1, 2, 3, 4, 5, 6])
analyze_config("W_3456 + Mixed (10k)", W_3456, Fraction(3, 20), basis_mixed_hti, [1, 2, 3, 4])
analyze_config("W_234 + Mixed (10k)", W_234, Fraction(1, 4), basis_mixed_hti, [1, 2, 3, 4])
analyze_config("W_346 + Mixed (10k)", W_346, Fraction(1, 6), basis_mixed_hti, [1, 2, 3, 4])
