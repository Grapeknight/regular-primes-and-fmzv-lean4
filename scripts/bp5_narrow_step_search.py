import math
from fractions import Fraction
import sympy as sp
from scipy.optimize import milp, LinearConstraint, Bounds
import numpy as np

from bp5_surplus_grid import eval_surplus, intervals_to_jumps

def J_eff(d: int, k: int) -> int:
    primes = sp.primefactors(d)
    val = d ** k
    for l in primes:
        val = val // (l ** k) * (l ** k - 1)
    return 2 * val if d == 2 else val

# 1. Use MILP (Mixed-Integer Linear Programming via scipy.optimize.milp) to find the MINIMUM SUPPORT MEASURE mu
# step function w on (0, 1/2) built from denominators in D_set, satisfying:
#   sum_d m_d * c_d = 0
#   sum_d J3_eff(d) * c_d = 0
#   (optionally) sum_d J2_eff(d) * c_d = 0
#   sum_d J5_eff(d) * c_d != 0 (e.g. >= 1)

def search_min_support_step(D_set, kill_J2=True, kill_J4=False, max_jump=50):
    # Collect all primitive endpoints in (0, 1/2]
    pts_by_d = {}
    all_pts = set()
    for d in D_set:
        pts = [Fraction(1, 2)] if d == 2 else [Fraction(a, d) for a in range(1, (d + 1) // 2) if math.gcd(a, d) == 1]
        pts_by_d[d] = pts
        all_pts.update(pts)
    sorted_pts = sorted(all_pts)
    # Intervals between consecutive endpoints: I_0 = (0, p_0) is always 0 because no jump at 0!
    # Wait: intervals are (p_idx, p_{idx+1}) for idx = 0 .. len(sorted_pts)-2!
    # Value of w on (p_idx, p_{idx+1}) is sum_{d} c_d * #{pt in pts_by_d[d] : pt <= p_idx}!
    M_ivals = len(sorted_pts) - 1
    lengths = [float(sorted_pts[i+1] - sorted_pts[i]) for i in range(M_ivals)]
    frac_lengths = [sorted_pts[i+1] - sorted_pts[i] for i in range(M_ivals)]

    n_d = len(D_set)
    # Variables:
    # x[0 .. n_d-1]: integer jumps c_d in [-max_jump, max_jump]
    # z[0 .. M_ivals-1]: binary indicator z_i in {0, 1}, where z_i = 1 if w != 0 on interval i!
    # Big-M constraint: -BigM * z_i <= w_i <= BigM * z_i
    BigM = max_jump * n_d * 4

    c_obj = np.zeros(n_d + M_ivals)
    for i in range(M_ivals):
        c_obj[n_d + i] = lengths[i]  # Minimize exact support measure mu!

    integrality = np.ones(n_d + M_ivals)  # all integer/binary
    lb = np.array([-max_jump]*n_d + [0]*M_ivals, dtype=float)
    ub = np.array([max_jump]*n_d + [1]*M_ivals, dtype=float)

    A_rows = []
    b_l = []
    b_u = []

    # Eq 1: sum m_d c_d = 0 (so w jumps back to 0 at 1/2!)
    row_m = [len(pts_by_d[d]) for d in D_set] + [0]*M_ivals
    A_rows.append(row_m); b_l.append(0.0); b_u.append(0.0)

    # Eq 2: sum J3_eff(d) c_d = 0
    row_j3 = [float(J_eff(d, 3)) for d in D_set] + [0]*M_ivals
    A_rows.append(row_j3); b_l.append(0.0); b_u.append(0.0)

    if kill_J2:
        row_j2 = [float(J_eff(d, 2)) for d in D_set] + [0]*M_ivals
        A_rows.append(row_j2); b_l.append(0.0); b_u.append(0.0)

    if kill_J4:
        row_j4 = [float(J_eff(d, 4)) for d in D_set] + [0]*M_ivals
        A_rows.append(row_j4); b_l.append(0.0); b_u.append(0.0)

    # Nonzero J5: sum J5_eff(d) c_d >= 1
    row_j5 = [float(J_eff(d, 5)) for d in D_set] + [0]*M_ivals
    A_rows.append(row_j5); b_l.append(1.0); b_u.append(np.inf)

    # Interval support indicator constraints:
    # w_i - BigM * z_i <= 0  and  w_i + BigM * z_i >= 0
    for i in range(M_ivals):
        pt_left = sorted_pts[i]
        coeff_w = [sum(1 for pt in pts_by_d[d] if pt <= pt_left) for d in D_set]
        r1 = coeff_w + [-BigM if j == i else 0 for j in range(M_ivals)]
        A_rows.append(r1); b_l.append(-np.inf); b_u.append(0.0)
        r2 = coeff_w + [BigM if j == i else 0 for j in range(M_ivals)]
        A_rows.append(r2); b_l.append(0.0); b_u.append(np.inf)

    res = milp(c=c_obj, integrality=integrality, bounds=Bounds(lb, ub),
               constraints=LinearConstraint(np.array(A_rows, dtype=float), b_l, b_u))
    if not res.success:
        print(f"MILP failed for D_set={D_set}: {res.message}")
        return None
    sol = [int(round(res.x[k])) for k in range(n_d)]
    g = math.gcd(*[abs(x) for x in sol if x != 0])
    sol = [x // g for x in sol]
    # Reconstruct exact intervals
    ivals = []
    mu_exact = Fraction(0, 1)
    for i in range(M_ivals):
        pt_left = sorted_pts[i]
        w_val = sum(sol[k] * sum(1 for pt in pts_by_d[D_set[k]] if pt <= pt_left) for k in range(n_d))
        if w_val != 0:
            ivals.append((sorted_pts[i], sorted_pts[i+1], w_val))
            mu_exact += frac_lengths[i]
    active_d = [(D_set[k], sol[k]) for k in range(n_d) if sol[k] != 0]
    j5_exact = sum(c * J_eff(d, 5) for d, c in active_d)
    # kappa5 in (Sum - Lambda) = kappa5 * B_{p-5} * C5:
    # Recall H_5 = (sum c_d_down * J_5(d)) / 10 * B_{p-5}, and internal sum is 2 * H_5 * C_5!
    # Wait: upward jump c_d = -c_d_down! Let's check with W_3456:
    # W_3456 upward jumps: d=6:+1, d=5:-3, d=4:+2, d=3:+3 -> -sum(c_up * J5) / 5:
    # -(1*7502 - 3*3124 + 2*992 + 3*242) = -(7502 - 9372 + 1984 + 726) = -840! Wait: earlier kappa5 was +168 = 840 / 5!
    # Yes!! kappa5 = - sum(c_up * J5_eff) // 5! Let's check: for W_3456, c_up = [3, 2, -3, 1] -> j5_exact = +840?
    # Wait: 3*242 + 2*992 - 3*3124 + 1*7502 = 726 + 1984 - 9372 + 7502 = +840! And 840 // 5 = +168!! Exact!
    assert j5_exact % 5 == 0
    kappa5 = j5_exact // 5
    print(f"MILP D_set={D_set} (J2={kill_J2}, J4={kill_J4}): mu = {mu_exact} ({float(mu_exact):.5f}), 1/(2mu) = {1/(2*float(mu_exact)):.3f}, active={active_d}, kappa5={kappa5}")
    return mu_exact, ivals, kappa5, active_d

print("=== Step 1: MILP Global Minimum-Support Step Function Search ===")
for D_test, kj2, kj4, mj in [
    ([2, 3, 4, 5, 6], False, False, 100),
    ([2, 3, 4, 5, 6], True, False, 100),
    ([2, 3, 4, 5, 6, 8, 10, 12], False, False, 100),
    ([2, 3, 4, 5, 6, 8, 10, 12], True, False, 100),
    ([2, 3, 4, 5, 6, 8, 10, 12], True, True, 200),
    ([2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15], True, False, 100),
    ([2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24], True, False, 100),
]:
    search_min_support_step(D_test, kill_J2=kj2, kill_J4=kj4, max_jump=mj)

# 2. Also test refined mixed-order configurations on W_3456 WITHOUT (3,3) 6th-order waste!
print("\n=== Step 2: Refined Mixed-Order Scan on W_3456 (Eliminating 6th-order waste) ===")
W_3456 = [(Fraction(1, 6), Fraction(1, 5), 1), (Fraction(1, 5), Fraction(1, 4), -2), (Fraction(1, 3), Fraction(2, 5), 3)]
j3456 = intervals_to_jumps(W_3456)

# Family parameterized by (n32_pairs, n22, n21_pairs, n11):
# - First n32_pairs*2 poles: alternating (1,2,3)/(1,2) and (1,2)/(1,2,3) -> contributes 5 * n32_pairs dims (NO r+s=6!)
# - Next n22 poles: (1,2) on both -> contributes 2 * n22 dims
# - Next n21_pairs*2 poles: alternating (1,2)/(1) and (1)/(1,2) -> contributes 3 * n21_pairs dims
# - Next n11 poles: (1) on both -> contributes n11 dims
def make_clean_mixed(n32_p, n22, n21_p, n11):
    rows, cols = [], []
    a = 1
    for _ in range(n32_p):
        rows.extend([(a, 1), (a, 2), (a, 3)]); cols.extend([(a, 1), (a, 2)]); a += 1
        rows.extend([(a, 1), (a, 2)]); cols.extend([(a, 1), (a, 2), (a, 3)]); a += 1
    for _ in range(n22):
        rows.extend([(a, 1), (a, 2)]); cols.extend([(a, 1), (a, 2)]); a += 1
    for _ in range(n21_p):
        rows.extend([(a, 1), (a, 2)]); cols.extend([(a, 1)]); a += 1
        rows.extend([(a, 1)]); cols.extend([(a, 1), (a, 2)]); a += 1
    for _ in range(n11):
        rows.append((a, 1)); cols.append((a, 1)); a += 1
    return rows, cols

configs = [
    ("Alt32(2p)+Alt21(3p)+11(1)", 2, 0, 3, 1),   # n = 10 + 9 + 1 = 20
    ("Alt32(3p)+Alt21(3p)+11(1)", 3, 0, 3, 1),   # n = 15 + 9 + 1 = 25
    ("Alt32(2p)+22(3)+Alt21(2p)+11(2)", 2, 3, 2, 2), # n = 10 + 6 + 6 + 2 = 24
    ("Alt32(3p)+22(4)+11(2)", 3, 4, 0, 2),       # n = 15 + 8 + 2 = 25
    ("Alt32(4p)+Alt21(2p)+11(0)", 4, 0, 2, 0),   # n = 20 + 6 = 26
    ("33(3)+22(3)+Alt21(2p)+11(2)", -3, 3, 2, 2), # compare with (3,3)
]

for label, p1, p2, p3, p4 in configs:
    if p1 > 0:
        r, c = make_clean_mixed(p1, p2, p3, p4)
        eval_surplus(f"W_3456 {label}", r, c, j3456, 168, 3/20)
        r2, c2 = make_clean_mixed(2*p1, 2*p2, 2*p3, 2*p4)
        eval_surplus(f"W_3456 2x {label}", r2, c2, j3456, 168, 3/20)
