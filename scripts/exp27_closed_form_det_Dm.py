# -*- coding: utf-8 -*-
r"""
Experiment 27.1t: Decoding the EXACT Closed-Form Product Formula for
    det_QQ G_m^{dep1} = det_QQ K_m(D_m x D_m)   (m = 2..10)
via First Ratios R_m = det(G_m)/det(G_{m-1}) and Second Ratios Q_m = R_m / R_{m-1}!

Once we see the exact closed form of Q_m and R_m, we will immediately recognize
the exact matrix factorization of G_m^{dep1}!

Sandbox rule: strictly inside ./
"""

import sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp27_det_factorization_probe import fmt_factored_rat


def main():
    # Exact values computed in Experiments 27.1o, 27.1p, 27.1s for m = 2..10:
    dets = {
        2: Fraction(1, 2**4),
        3: Fraction(-1, (2**17) * (3**9) * 5),
        4: Fraction(-1, (2**56) * (3**22) * (5**8) * 7),
        5: Fraction(1, (2**109) * (3**46) * (5**25) * (7**9)),
        6: Fraction(1, (2**204) * (3**93) * (5**42) * (7**24) * 11),
        7: Fraction(-1, (2**328) * (3**154) * (5**69) * (7**49) * (11**9) * 13),
        8: Fraction(-1, (2**512) * (3**240) * (5**104) * (7**70) * (11**25) * (13**9)),
        9: Fraction(1, (2**712) * (3**360) * (5**153) * (7**101) * (11**49) * (13**25) * 17),
        10: Fraction(1, (2**988) * (3**480) * (5**220) * (7**139) * (11**80) * (13**49) * (17**9) * 19),
    }

    print("=== 1. First Ratios R_m = det(G_m) / det(G_{m-1}) for m = 3..10 ===")
    R = {}
    for m in range(3, 11):
        R[m] = dets[m] / dets[m - 1]
        print(f"  m = {m:2d}: R_{m:2d} = {fmt_factored_rat(R[m])}")

    print("\n=== 2. Second Ratios Q_m = R_m / R_{m-1} for m = 4..10 ===")
    Q = {}
    for m in range(4, 11):
        Q[m] = R[m] / R[m - 1]
        print(f"  m = {m:2d}: Q_{m:2d} = {fmt_factored_rat(Q[m])}")

    print("\n=== 3. Compare det(G_m) with Powers of Hilbert Determinant det(H_m)! ===")
    # Recall det(H_m) where (H_m)_{i,j} = 1/(i + j + 1) or 1/(i + j - 1) (0 <= i,j < m):
    # c_m = prod_{k=1}^{m-1} (k!)^2 => det(1/(i+j+1))_{0<=i,j<m} = (prod_{k=0}^{m-1} k!)^4 / prod_{k=0}^{2m-1} k!
    def hilbert_det(m, shift=1):
        # det( 1 / (i + j + shift) )_{0 <= i, j < m} = prod_{0<=i<j<m} (i - j)^2 / prod_{0<=i,j<m} (i + j + shift)
        num = 1
        for i in range(m):
            for j in range(i + 1, m):
                num *= (j - i) ** 2
        den = 1
        for i in range(m):
            for j in range(m):
                den *= (i + j + shift)
        return Fraction(num, den)

    for m in range(2, 11):
        dh1 = hilbert_det(m, shift=1)  # 1/(i+j+1), max denom 2m-1!
        # Check ratio det(G_m) / (dh1)^m !!
        rat_h = dets[m] / (dh1 ** m)
        print(f"  m = {m:2d}: det(G_m) / [det_Hilbert(m, shift=1)]^{m} = {fmt_factored_rat(rat_h)}")


if __name__ == "__main__":
    main()
