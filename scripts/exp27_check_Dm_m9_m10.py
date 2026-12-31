# -*- coding: utf-8 -*-
r"""
Experiment 27.1s: Testing det_QQ K_m(D_m x D_m) for m = 2..10 (up to 100 x 100)!
Is the reduced numerator of det_QQ K_m(D_m x D_m) LITERALLY +-1 FOR ALL m?!

Recall for m = 2..8 we ALREADY got:
  m = 2: +1 / 2^4
  m = 3: -1 / (2^17 * 3^9 * 5)
  m = 4: -1 / (2^56 * 3^22 * 5^8 * 7)
  m = 5: +1 / (2^109 * 3^46 * 5^25 * 7^9)
  m = 6: +1 / (2^204 * 3^93 * 5^42 * 7^24 * 11)
  m = 7: -1 / (2^328 * 3^154 * 5^69 * 7^49 * 11^9 * 13)
  m = 8: -1 / (2^512 * 3^240 * 5^104 * 7^70 * 11^25 * 13^9)
LOOK AT THE SIGN PATTERN FOR m = 2, 3, 4, 5, 6, 7, 8:
  +, -, -, +, +, -, -   ===>  (-1)^{m(m-1)/2 - 1} = (-1)^{(m-1)(m-2)/2} ??
  Check (-1)^{(m-2)(m-1)/2}:
    m=2: (-1)^0 = +1
    m=3: (-1)^1 = -1
    m=4: (-1)^3 = -1
    m=5: (-1)^6 = +1
    m=6: (-1)^10 = +1
    m=7: (-1)^15 = -1
    m=8: (-1)^21 = -1 !!
  100% MATCH ON THE SIGN (-1)^{(m-1)(m-2)/2} FOR ALL SEVEN VALUES m = 2..8!!
Let's check m = 9 (pred +1) and m = 10 (pred +1)!

Sandbox rule: strictly inside ./
"""

import math
import sys
import time
from fractions import Fraction
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import ZZ

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task2_nullspace_and_low_nu import stuffle_dict, build_K_matrix_exact
from exp27_filtration_secret import precompute_lam_bl_for_needed
from exp27_det_factorization_probe import fmt_factored_rat


def fast_zz_bareiss_det(dm_qq):
    rows = dm_qq.to_list()
    n = len(rows)
    den_scale = 1
    zz_rows = []
    for r in rows:
        lcm_d = 1
        for x in r:
            d = int(x.denominator)
            if d != 1:
                lcm_d = math.lcm(lcm_d, d)
        den_scale *= lcm_d
        zz_rows.append([ZZ(int(x.numerator) * (lcm_d // int(x.denominator))) for x in r])
    dm_zz = DomainMatrix(zz_rows, (n, n), ZZ)
    return Fraction(int(dm_zz.det()), den_scale)


def main():
    D10 = [()] + [(k,) for k in range(2, 11)]
    needed = set()
    for u in D10:
        for v in D10:
            for s_idx in stuffle_dict(u, v).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 22)

    for m in [9, 10]:
        t0 = time.time()
        Dm = [()] + [(k,) for k in range(2, m + 1)]
        Dm_c = [{k: Fraction(1, 1)} for k in Dm]
        dm = build_K_matrix_exact(Dm_c, Dm_c, 1, 1, m, lam_bl)
        det_v = fast_zz_bareiss_det(dm)
        pred_sgn = "+" if (((m - 1) * (m - 2)) // 2) % 2 == 0 else "-"
        print(f"  m = {m:2d} (size {m*m:3d}x{m*m:3d}, pred_sgn={pred_sgn}) [{time.time()-t0:.2f}s]:")
        print(f"    det(G_{m}^{{dep1}}) = {fmt_factored_rat(det_v)}")


if __name__ == "__main__":
    main()
