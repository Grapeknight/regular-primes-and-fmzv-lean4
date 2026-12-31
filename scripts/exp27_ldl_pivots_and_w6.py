# -*- coding: utf-8 -*-
r"""
Experiment 27.1j: Inspecting the Exact Gaussian / LDL^T Pivots of K_{F_{w+1}}(I_w^{nu=0}),
Testing w = 6 (169 x 169) Exact Determinant over QQ, and Printing T_{w, m}!

WAIT A SECOND: For w = 2, 3, 4, 5, we just discovered that
    det_QQ K_{F_{w+1}}(I_w^{nu=0} x I_w^{nu=0}) = +- 1 / (pure small prime powers)!!
Let's check w = 6 (169 x 169) and inspect the exact pivot sequence and transformation matrix!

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
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones, build_K_matrix_exact
from exp27_filtration_secret import precompute_lam_bl_for_needed
from exp27_det_factorization_probe import fmt_factored_rat


def gauss_pivots_qq(dm_qq):
    """Return list of (pivot_row_used, pivot_col, pivot_value_Fraction) during Gaussian elimination."""
    rows = dm_qq.to_list()
    n = len(rows)
    mat = [[Fraction(int(x.numerator), int(x.denominator)) for x in r] for r in rows]
    pivots_info = []
    det = Fraction(1, 1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if mat[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return det * 0, pivots_info
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
            det = -det
        pv = mat[col][col]
        det *= pv
        pivots_info.append((col, piv, pv))
        for r in range(col + 1, n):
            if mat[r][col] != 0:
                fac = mat[r][col] / pv
                row_c = mat[col]
                row_r = mat[r]
                for c2 in range(col + 1, n):
                    row_r[c2] -= fac * row_c[c2]
    return det, pivots_info


def main():
    t0 = time.time()
    U6 = [k for k in gen_indices(6) if nu_ones(k) == 0]
    needed = set()
    for u in U6:
        for v in U6:
            for s_idx in stuffle_dict(u, v).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 28)
    print(f"Precomputed lam_bl for w<=6 ({len(needed)} products) in {time.time()-t0:.2f}s.")

    print("\n=== 1. Testing w = 6 (m0 = F_7 = 13, size 169 x 169) Exact Determinant over QQ! ===")
    t1 = time.time()
    U6_c = [{k: Fraction(1, 1)} for k in U6]
    dm6 = build_K_matrix_exact(U6_c, U6_c, 1, 1, 13, lam_bl)
    # Use DomainMatrix.det() over QQ (or charpoly / lu)! Let's test dm6.det() speed on 64x64 first or bareiss over ZZ!
    # Clear row denominators to get DomainMatrix over ZZ, then dm_zz.det() uses fast FLINT/SymPy Bareiss!
    from sympy.polys.domains import ZZ
    rows6 = dm6.to_list()
    den_scale = 1
    zz_rows = []
    for r in rows6:
        lcm_d = 1
        for x in r:
            d = int(x.denominator)
            if d != 1:
                lcm_d = math.lcm(lcm_d, d)
        den_scale *= lcm_d
        zz_rows.append([ZZ(int(x.numerator) * (lcm_d // int(x.denominator))) for x in r])
    dm6_zz = DomainMatrix(zz_rows, (169, 169), ZZ)
    print(f"  Built 169x169 ZZ matrix in {time.time()-t1:.2f}s. Computing exact Bareiss det...")
    t2 = time.time()
    det_zz = int(dm6_zz.det())
    det_w6 = Fraction(det_zz, den_scale)
    print(f"  Computed 169x169 exact det in {time.time()-t2:.2f}s!!")
    print(f"  w = 6 (m0 = 13, 169x169) EXACT det = {fmt_factored_rat(det_w6)} !!")

    print("\n=== 2. Inspecting Pivots for w = 2, 3, 4 under Co-Depth / Monomial / Binomial Orderings ===")
    for w in [2, 3, 4]:
        Uw = [k for k in gen_indices(w) if nu_ones(k) == 0]
        m0 = len(Uw)
        # Order rows/cols by delta = i - e(u) DESCENDING, then wt(u), then i!
        labels = [(i, u) for i in range(m0) for u in Uw]
        # Build dict of entries
        Uw_c = [{k: Fraction(1, 1)} for k in Uw]
        dm = build_K_matrix_exact(Uw_c, Uw_c, 1, 1, m0, lam_bl)
        det_v, pivs = gauss_pivots_qq(dm)
        print(f"\n  [w = {w}, m0 = {m0}, size {m0*m0}x{m0*m0}] det = {fmt_factored_rat(det_v)}")
        for col, piv_r, pv in pivs:
            print(f"    step {col:2d} (label={str(labels[col]):14s}, swapped_from={piv_r:2d}): pivot = {str(pv):20s} = {fmt_factored_rat(pv)}")


if __name__ == "__main__":
    main()
