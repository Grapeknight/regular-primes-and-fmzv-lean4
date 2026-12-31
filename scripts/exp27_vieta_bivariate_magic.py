# -*- coding: utf-8 -*-
r"""
Experiment 27.1v: Evaluating the 4-Variable Generating Function of G_m^{dep1}
via the Exact Vieta Formula we just derived!

Recall:
  For u in D_m = {(), (2), (3), ..., (m)} (let index 0 be (), and index alpha = a - 1 in {1, ..., m-1} be (alpha + 1)):
  Sum_{alpha >= 1} Lambda_{(alpha+1)}(b_l) * u^alpha  =  ( binom(u - 1, l) - (-1)^l ) / (l + 1) !!

What is the exact bivariate polynomial
  P_l(u, v) := Sum_{alpha >= 1, beta >= 1} Lambda_{(alpha+1) * (beta+1)}(b_l) * u^alpha * v^beta  ?!
Let's print P_l(u, v) for l = 0, 1, 2, 3, 4, 5 in BOTH monomial basis (u, v) AND shifted binomial / (u-1, v-1) basis!!

Sandbox rule: strictly inside ./
"""

import sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task2_nullspace_and_low_nu import stuffle_dict
from exp27_filtration_secret import precompute_lam_bl_for_needed


def main():
    D10 = [()] + [(k,) for k in range(2, 12)]
    needed = set()
    for a in D10:
        for b in D10:
            for s_idx in stuffle_dict(a, b).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 12)

    u, v = sp.symbols('u v')
    w1, w2 = sp.symbols('w1 w2')  # w1 = u - 1, w2 = v - 1

    print("=== 1. Exact Bivariate Polynomial P_l(u, v) = sum_{a,b>=2} Lambda_{(a)*(b)}(b_l) u^{a-1} v^{b-1} ===")
    for l in range(1, 7):
        poly_uv = sp.Integer(0)
        for a in range(2, l + 2):
            for b in range(2, l + 3 - a):
                st = stuffle_dict((a,), (b,))
                val = Fraction(0, 1)
                for s_idx, mult in st.items():
                    if s_idx:
                        val += mult * lam_bl[s_idx][l]
                if val != 0:
                    poly_uv += sp.Rational(val.numerator, val.denominator) * (u ** (a - 1)) * (v ** (b - 1))
        poly_uv = sp.expand(poly_uv)
        # Substitute u = 1 + w1, v = 1 + w2
        poly_w = sp.expand(poly_uv.subs({u: 1 + w1, v: 1 + w2}))
        print(f"\n  l = {l} (l+1 = {l+1}):")
        print(f"    (l+1) * P_{l}(u, v)       = {sp.factor((l + 1) * poly_uv)}")
        print(f"    (l+1) * P_{l}(1+w1, 1+w2) = {sp.expand((l + 1) * poly_w)}")

    # WAIT A SECOND! Evaluate P_l(u, v) + ( (), (b) ) + ( (a), () ) at INTEGER POINTS u, v in {1, 2, 3, ...}!!
    print("\n=== 2. Evaluating Total Generating Function Q_l(u, v) at Positive Integer Points u, v in {0, 1, 2, 3, 4}! ===")
    # Define Q_l(u, v) := sum_{a>=2} Lambda_{(a)}(b_l) u^{a-1} + sum_{b>=2} Lambda_{(b)}(b_l) v^{b-1} + P_l(u, v)
    # Wait: that corresponds to setting empty index () <-> constant term 1 in (1 + sum_{a>=2} u^{a-1} (a))!!
    # HOLD EVERYTHING!!
    # LOOK AT THE FORMAL ELEMENT E(u) := () + sum_{a=2}^inf u^{a-1} * (a)  in A^{nu=0}[[u]] !!
    # What is E(u) * E(v) ?!
    # E(u) * E(v) = () + sum_{a>=2} u^{a-1} (a) + sum_{b>=2} v^{b-1} (b) + sum_{a,b>=2} u^{a-1} v^{b-1} (a)*(b) !!
    # Let's evaluate Lambda_{E(u) * E(v)}(b_l) for u, v in {0, 1, 2, 3, 4, 5}!!
    for l in range(1, 7):
        Q_uv = sp.Rational(1, l + 1) * (sp.binomial(u - 1, l) - (-1)**l) + \
               sp.Rational(1, l + 1) * (sp.binomial(v - 1, l) - (-1)**l)
        for a in range(2, l + 2):
            for b in range(2, l + 3 - a):
                st = stuffle_dict((a,), (b,))
                val = Fraction(0, 1)
                for s_idx, mult in st.items():
                    if s_idx:
                        val += mult * lam_bl[s_idx][l]
                Q_uv += sp.Rational(val.numerator, val.denominator) * (u ** (a - 1)) * (v ** (b - 1))
        Q_uv = sp.expand(Q_uv)
        grid = [[str(Q_uv.subs({u: nu, v: nv})) for nv in range(6)] for nu in range(6)]
        print(f"  l = {l}: Q_{l}(u, v) for u,v in 0..5:")
        for nu in range(6):
            print(f"    u={nu}: {grid[nu]}")


if __name__ == "__main__":
    main()
