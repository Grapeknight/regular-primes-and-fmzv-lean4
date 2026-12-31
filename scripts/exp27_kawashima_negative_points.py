# -*- coding: utf-8 -*-
r"""
Experiment 27.1k: Testing Negative-Integer Interpolation Basis / Kawashima Transform
on K_m(I_w^{nu=0} x I_w^{nu=0}) AND Printing Exact Pivots for w = 2, 3, 4!

Key test from hint:
1. Evaluate K_m in negative-integer Lagrange / Newton falling-rising bases:
   - Basis A (rising binomials): b_i^+(X) := binom(X + i, i) = (-1)^i b_i(-1 - X)!
   - Basis B (Lagrange basis at X = -1, -2, ..., -m)!
   - Basis C (Lagrange basis at X = 0, 1, ..., m - 1)!
   Check what Lambda_{u * v}(P_a(X) P_b(X)) equals in each basis!!
2. Print exact LDL^T / Gaussian pivots of K_{F_{w+1}}(I_w^{nu=0}) for w = 2, 3, 4!

Sandbox rule: strictly inside ./
"""

import math
import sys
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices, hoffman_dual
from exp21_task2_nullspace_and_low_nu import (
    stuffle_dict,
    nu_ones,
    precompute_lambda_bl_exact_rational,
    build_K_matrix_exact,
)
from exp27_det_factorization_probe import fmt_factored_rat


def eval_lambda_poly(s_dict, poly_X, max_deg, lam_bl):
    """
    Given formal index dict s_dict = {s: coeff} and SymPy polynomial poly_X in X of degree <= max_deg,
    expand poly_X in binomial basis b_l(X) = binom(X, l) via forward differences at X = 0, 1, ..., max_deg,
    and return exact Fraction value Lambda_{s_dict}(poly_X)!
    """
    X = sp.Symbol('X')
    p_fn = sp.Poly(poly_X, X, domain='QQ')
    vals = [Fraction(p_fn.eval(n).p, p_fn.eval(n).q) for n in range(max_deg + 1)]
    # Newton forward differences at 0: c_l = Delta^l f(0)
    c_bin = []
    cur = vals[:]
    for l in range(max_deg + 1):
        c_bin.append(cur[0])
        cur = [cur[idx + 1] - cur[idx] for idx in range(len(cur) - 1)]

    tot = Fraction(0, 1)
    for l, cl in enumerate(c_bin):
        if cl == 0:
            continue
        sl = Fraction(0, 1)
        for s_idx, mult in s_dict.items():
            if s_idx:
                sl += mult * lam_bl[s_idx][l]
        tot += cl * sl
    return tot


def main():
    lam_bl = precompute_lambda_bl_exact_rational(10, 20)
    X = sp.Symbol('X')

    print("=== 1. Testing Lagrange Basis at Negative Integers X = -1, -2, ..., -m (m = 3) ===")
    m = 3
    # Lagrange basis L_a(X) for a = 1..m such that L_a(-b) = delta_{a, b} for b = 1..m!
    L_neg = []
    for a in range(1, m + 1):
        num = sp.Integer(1)
        den = sp.Integer(1)
        for b in range(1, m + 1):
            if b != a:
                num *= (X + b)
                den *= (-a + b)
        L_neg.append(num / den)

    # Also Lagrange basis at X = 0, 1, ..., m - 1: L_pos[a](b) = delta_{a, b}
    L_pos = []
    for a in range(m):
        num = sp.Integer(1)
        den = sp.Integer(1)
        for b in range(m):
            if b != a:
                num *= (X - b)
                den *= (a - b)
        L_pos.append(num / den)

    U4 = [k for k in gen_indices(4) if nu_ones(k) == 0]  # [(), (2,), (3,), (2,2), (4,)]
    print(f"  U4 = {U4}")
    for name, basis in [("Lagrange at {-1,-2,-3}", L_neg), ("Lagrange at {0,1,2}", L_pos)]:
        print(f"\n  --- Basis: {name} (m = 3) ---")
        for u in [(), (2,), (3,), (2, 2)]:
            for v in [(), (2,), (3,), (2, 2)]:
                if (sum(u), u) > (sum(v), v):
                    continue
                st = stuffle_dict(u, v)
                blk = [[str(eval_lambda_poly(st, basis[i] * basis[j], 2 * m - 2, lam_bl))
                        for j in range(m)] for i in range(m)]
                print(f"    (u={str(u):6s}, v={str(v):6s}): {blk}")

    print("\n=== 2. Exact Pivots of K_{F_{w+1}}(I_w^{nu=0}) for w = 2, 3, 4 ===")
    for w in [2, 3, 4]:
        Uw = [k for k in gen_indices(w) if nu_ones(k) == 0]
        m0 = len(Uw)
        # Order rows by (delta = i - e(u) DESCENDING, then i, then u)!
        # Wait: let's test BOTH standard ordering (i, u) AND anti-diagonal co-depth ordering!
        Uw_c = [{k: Fraction(1, 1)} for k in Uw]
        dm = build_K_matrix_exact(Uw_c, Uw_c, 1, 1, m0, lam_bl)
        labels = [(i, u) for i in range(m0) for u in Uw]
        rows = dm.to_list()
        n = len(rows)
        mat = [[Fraction(int(x.numerator), int(x.denominator)) for x in r] for r in rows]
        print(f"\n  [w = {w}, m0 = {m0}, size {n}x{n}]:")
        det = Fraction(1, 1)
        for col in range(n):
            piv = next(r for r in range(col, n) if mat[r][col] != 0)
            if piv != col:
                mat[col], mat[piv] = mat[piv], mat[col]
                labels[col], labels[piv] = labels[piv], labels[col]
                det = -det
            pv = mat[col][col]
            det *= pv
            print(f"    col {col:2d} (row_lbl={str(labels[col]):14s}): pv = {str(pv):18s} = {fmt_factored_rat(pv)}")
            for r in range(col + 1, n):
                if mat[r][col] != 0:
                    fac = mat[r][col] / pv
                    for c2 in range(col + 1, n):
                        mat[r][c2] -= fac * mat[col][c2]
        print(f"    TOTAL DET = {fmt_factored_rat(det)}")


if __name__ == "__main__":
    main()
