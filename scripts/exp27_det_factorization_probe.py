# -*- coding: utf-8 -*-
r"""
Experiment 27.1i: Exact Rational Determinants & Prime Factorizations of
  1) K_{F_{w+1}}(I_w^{nu=0} x I_w^{nu=0}) for w = 2, 3, 4, 5!
  2) G_m := K_m(B_m x B_m) (size m^2 x m^2, where B_m = first m no-one indices) for m = 2, 3, 4, 5, 6!
  3) Exact Schur factorization K_m(I_w^{nu=0}) = T_{w, m} * G_m * T_{w, m}^T and structure of T_{w, m}!

If det(K_{F_{w+1}}) and det(G_m) factor into pure small primes (smooth numbers!),
their exact closed-form factorization will jump right off the screen!

Sandbox rule: strictly inside ./
"""

import math
import sys
import time
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices
from exp21_task2_nullspace_and_low_nu import (
    stuffle_dict,
    nu_ones,
    build_K_matrix_exact,
)
from exp27_filtration_secret import gen_no_one_by_codepth, precompute_lam_bl_for_needed


def exact_det_qq_fast(dm_qq):
    """Fast exact determinant of DomainMatrix over QQ via Gaussian elimination in QQ or ZZ Bareiss."""
    # DomainMatrix over QQ has .det() using Bareiss/charpoly? Wait: dm_qq.lu() or Bareiss over ZZ!
    rows = dm_qq.to_list()
    n = len(rows)
    if n == 0:
        return Fraction(1, 1)
    # Standard exact Fraction Gaussian elimination is O(n^3), for n=64 it's 64^3/3 ~ 87,000 ops (< 0.1s in Python!)
    mat = [[Fraction(int(x.numerator), int(x.denominator)) for x in r] for r in rows]
    det = Fraction(1, 1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if mat[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return Fraction(0, 1)
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
            det = -det
        pv = mat[col][col]
        det *= pv
        for r in range(col + 1, n):
            if mat[r][col] != 0:
                fac = mat[r][col] / pv
                row_c = mat[col]
                row_r = mat[r]
                for c2 in range(col + 1, n):
                    row_r[c2] -= fac * row_c[c2]
    return det


def fmt_factored_rat(f):
    if f == 0:
        return "0"
    sgn = "-" if f < 0 else "+"
    num = abs(f.numerator)
    den = f.denominator
    fn = sp.factorint(num) if num > 1 else {}
    fd = sp.factorint(den) if den > 1 else {}
    s_num = " * ".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in sorted(fn.items())) or "1"
    s_den = " * ".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in sorted(fd.items())) or "1"
    return f"{sgn} ({s_num}) / ({s_den})"


def main():
    t0 = time.time()
    # Precompute needed indices up to weight 12 and l <= 18
    U_w5 = [k for k in gen_indices(6) if nu_ones(k) == 0]
    needed = set()
    for u in U_w5:
        for v in U_w5:
            for s_idx in stuffle_dict(u, v).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 18)
    print(f"Precomputed lam_bl for {len(needed)} stuffle products in {time.time()-t0:.2f}s.")

    print("\n=== 1. Exact Factorizations of det_QQ K_{F_{w+1}}(I_w^{nu=0} x I_w^{nu=0}) for w = 2, 3, 4, 5 ===")
    for w in [2, 3, 4, 5]:
        Uw = [k for k in gen_indices(w) if nu_ones(k) == 0]
        Uw_c = [{k: Fraction(1, 1)} for k in Uw]
        m0 = len(Uw)
        t1 = time.time()
        dm = build_K_matrix_exact(Uw_c, Uw_c, 1, 1, m0, lam_bl)
        det_val = exact_det_qq_fast(dm)
        print(f"  w = {w} (m0 = F_{w+1} = {m0}, size {m0*m0:2d}x{m0*m0:2d}) [{time.time()-t1:.2f}s]:")
        print(f"    Uw  = {Uw}")
        print(f"    det = {fmt_factored_rat(det_val)}")

    print("\n=== 2. Exact Factorizations of Base Core G_m := K_m(B_m x B_m) (m^2 x m^2) for m = 2..7 ===")
    # Order all no-one indices in U_w5 by (weight, lex)
    B_pool = sorted(U_w5, key=lambda u: (sum(u), u))
    print(f"  Ordered B_pool (first 10): {B_pool[:10]}")
    for m in range(2, 8):
        Bm = B_pool[:m]
        Bm_c = [{k: Fraction(1, 1)} for k in Bm]
        t1 = time.time()
        dm_G = build_K_matrix_exact(Bm_c, Bm_c, 1, 1, m, lam_bl)
        det_G = exact_det_qq_fast(dm_G)
        print(f"  m = {m} (size {m*m:2d}x{m*m:2d}, B_{m} = {Bm}) [{time.time()-t1:.2f}s]:")
        print(f"    det(G_{m}) = {fmt_factored_rat(det_G)}")

    print("\n=== 3. Exact Verification of K_m(I_w^{nu=0}) == T_{w,m} * G_m * T_{w,m}^T for w = 6 (A=13), m = 2, 3, 4, 5 ===")
    U6 = [k for k in gen_indices(6) if nu_ones(k) == 0]
    U6_c = [{k: Fraction(1, 1)} for k in U6]
    for m in [2, 3, 4, 5]:
        Bm = B_pool[:m]
        Bm_c = [{k: Fraction(1, 1)} for k in Bm]
        dm_full = build_K_matrix_exact(U6_c, U6_c, 1, 1, m, lam_bl)
        dm_G = build_K_matrix_exact(Bm_c, Bm_c, 1, 1, m, lam_bl)
        dm_cross = build_K_matrix_exact(U6_c, Bm_c, 1, 1, m, lam_bl)  # (13*m) x (m^2)
        # T_{w, m} = dm_cross * dm_G^{-1}
        T_wm = dm_cross * dm_G.inv()
        recon = T_wm * dm_G * T_wm.transpose()
        diff = dm_full - recon
        is_zero = all(x == 0 for r in diff.to_list() for x in r)
        print(f"  w=6, m={m} (size {13*m}x{13*m} factored via {m*m}x{m*m}): EXACT ZERO ERROR = {is_zero}!")


if __name__ == "__main__":
    main()
