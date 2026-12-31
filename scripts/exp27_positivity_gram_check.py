# -*- coding: utf-8 -*-
r"""
Experiment 27.1y: Testing Positivity / Gram Structure under the Involution Q(X) -> Q(-1 - X)
and Sign Twists (-1)^{wt(u)}!

Notice: Map J_m: Q[X]_{<m} -> Q[X]_{<m} defined by (J_m Q)(X) := Q(-1 - X) is an invertible
linear involution on Q[X]_{<m} with det(J_m) = (-1)^{m(m-1)/2} = +-1!
Let's check the eigenvalues / quadratic form of:
  1) K_m itself (signature n_+, n_-)
  2) K_m twisted on the right by Q(X) -> Q(-1 - X) (note: b_j(-1 - X) = (-1)^j binom(X + j, j) = (-1)^j sum_{a=0}^j binom(j, a) b_a(X)!)
  3) With weight parity twist (-1)^{wt(u)} or (-1)^i!

Sandbox rule: strictly inside ./
"""

import math
import sys
from fractions import Fraction
import numpy as np

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.stdout.reconfigure(line_buffering=True)

from exp21_task1_ss_remainder import gen_indices
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones, build_K_matrix_exact
from exp27_filtration_secret import precompute_lam_bl_for_needed


def main():
    I4 = gen_indices(4)
    needed = set()
    for u in I4:
        for v in I4:
            for s_idx in stuffle_dict(u, v).keys():
                if s_idx:
                    needed.add(s_idx)
    lam_bl = precompute_lam_bl_for_needed(needed, 16)

    for name, pool, m_list in [
        ("No-One I_3^{nu=0} (A=3)", [k for k in gen_indices(3) if nu_ones(k) == 0], [2, 3, 4]),
        ("No-One I_4^{nu=0} (A=5)", [k for k in gen_indices(4) if nu_ones(k) == 0], [3, 5, 6]),
        ("Full Pool I_3 (A=8)", gen_indices(3), [3, 4]),
        ("Pure Depth-1 D_4 (A=4)", [(), (2,), (3,), (4,)], [4]),
    ]:
        A = len(pool)
        pool_c = [{k: Fraction(1, 1)} for k in pool]
        print(f"\n=== {name} ===")
        for m in m_list:
            dm = build_K_matrix_exact(pool_c, pool_c, 1, 1, m, lam_bl)
            K_np = np.array([[float(Fraction(int(x.numerator), int(x.denominator))) for x in r]
                             for r in dm.to_list()], dtype=np.float64)
            eigs_K = np.linalg.eigvalsh(K_np)
            n_pos = int(np.sum(eigs_K > 1e-11))
            n_neg = int(np.sum(eigs_K < -1e-11))
            n_zer = A * m - n_pos - n_neg

            # Build involution matrix J_m on {b_0, ..., b_{m-1}}:
            # b_j(-1 - X) = (-1)^j binom(X + j, j) = (-1)^j sum_{a=0}^j binom(j, j - a) b_a(X) = (-1)^j sum_{a=0}^j binom(j, a) b_a(X)
            # Wait: let's check at X = 0: b_j(-1) = (-1)^j; RHS at X=0 is (-1)^j * binom(j, 0) = (-1)^j.
            # At X = 1: b_j(-2) = (-1)^j (j + 1); RHS at X=1 is (-1)^j * (1 + j). Exact!
            J_m = np.zeros((m, m), dtype=np.float64)
            for a in range(m):
                for j in range(a, m):
                    J_m[a, j] = ((-1) ** j) * math.comb(j, a)
            J_big = np.kron(J_m, np.eye(A))

            # Also weight-sign diagonal W_big: (-1)^{wt(u)} or (-1)^{wt(u)-1}
            w_sgn = np.array([(-1) ** sum(u) for u in pool], dtype=np.float64)
            W_big = np.kron(np.eye(m), np.diag(w_sgn))

            H1 = K_np @ J_big
            H1_sym = 0.5 * (H1 + H1.T)
            eigs_H1 = np.linalg.eigvalsh(H1_sym)

            H2 = W_big @ K_np @ J_big
            H2_sym = 0.5 * (H2 + H2.T)
            eigs_H2 = np.linalg.eigvalsh(H2_sym)

            print(f"  m={m} ({A*m}x{A*m}): K inertia (+,-,0)=({n_pos},{n_neg},{n_zer}) | "
                  f"sym(K*J) (+,-)=({int(np.sum(eigs_H1>1e-11))},{int(np.sum(eigs_H1<-1e-11))}) | "
                  f"sym(W*K*J) (+,-)=({int(np.sum(eigs_H2>1e-11))},{int(np.sum(eigs_H2<-1e-11))})")


if __name__ == "__main__":
    main()
