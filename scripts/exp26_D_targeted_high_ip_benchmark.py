#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
Experiment 26-D: Targeted End-to-End \vec{\Psi}_p^{(L)} Zero-Background Collision & Stirling Binomial
Moment Reconstruction on Landmark High-Irregularity Primes (i(p) = 3, 4, 5, including p = 78,233 where
\binom{i(p)}{5} = 1 > 0!).
"""

import json
import math
import time
import numpy as np
import sympy as sp
from exp26_C_higher_binomial_moments_siegel import (
    PrimeChirpEvaluator,
    compute_signed_stirling1_table,
    check_quadratic_residue_generation,
    get_R_reps,
)


def test_single_landmark_prime(p: int, s_table: dict, odd_bases: list, R_map: dict) -> dict:
    mp = (p - 1) // 2
    avail_ells = [ell for ell in odd_bases if ell * ell < p]
    min_L = None
    for idx_e in range(len(avail_ells) + 1):
        sub_ells = avail_ells[:idx_e]
        if check_quadratic_residue_generation(p, [4] + [e * e for e in sub_ells]):
            min_L = 2 if idx_e == 0 else sub_ells[-1]
            break
    assert min_L is not None
    L_use = max(3, min_L)
    ells_use = [ell for ell in avail_ells if ell <= L_use]

    ev = PrimeChirpEvaluator(p)
    bp = ev.eval_bernoulli_spectrum()
    irreg_even_indices = [int(2 * (k + 1)) for k in np.nonzero(bp == 0)[0]]
    i_p = len(irreg_even_indices)

    cols = [ev.eval_raw_subinterval_sum(2, R_map[2]), ev.eval_raw_subinterval_sum(4, R_map[4])]
    for ell in ells_use:
        cols.append(ev.eval_raw_subinterval_sum(ell, R_map[ell]))
        cols.append(ev.eval_raw_subinterval_sum(ell * ell, R_map[ell * ell]))
    mat = np.column_stack(cols)

    zero_mask = np.all(mat == 0, axis=1)
    zero_even_indices = [int(2 * (k + 1)) for k in np.nonzero(zero_mask)[0]]
    assert zero_even_indices == irreg_even_indices

    nz_mat = np.ascontiguousarray(mat[~zero_mask])
    row_view = nz_mat.view(np.dtype((np.void, nz_mat.dtype.itemsize * nz_mat.shape[1])))
    _, cnt_nz = np.unique(row_view, return_counts=True)
    nz_accidental_collisions = int(np.sum(cnt_nz * (cnt_nz - 1)))
    assert nz_accidental_collisions == 0

    Er_emp = {r: (i_p ** r) + int(np.sum(cnt_nz ** r)) for r in (2, 3, 4, 5, 6)}
    for r in (2, 3, 4, 5, 6):
        assert Er_emp[r] == (mp - 1) + (i_p ** r - i_p)

    stirling_recon = {}
    for R in (2, 3, 4, 5):
        num_st = sum(s_table[(R, r)] * (Er_emp[r] - (mp - 1)) for r in range(2, R + 1))
        assert num_st == math.factorial(R) * math.comb(i_p, R)
        stirling_recon[f"R={R}"] = num_st // math.factorial(R)

    return {
        "p": p,
        "mp_minus_1": mp - 1,
        "i_p": i_p,
        "irregular_even_indices_2k": irreg_even_indices,
        "min_generating_L": min_L,
        "used_L": L_use,
        "vector_dim_D": int(mat.shape[1]),
        "nonzero_accidental_collisions": nz_accidental_collisions,
        "empirical_Er_minus_mp1": {f"r={r}": Er_emp[r] - (mp - 1) for r in (2, 3, 4, 5)},
        "stirling_reconstructed_binomial_moments": stirling_recon,
        "true_binomial_moments": {f"R={R}": math.comb(i_p, R) for R in (2, 3, 4, 5)},
    }


def main():
    t0 = time.time()
    s_table = compute_signed_stirling1_table(8)
    odd_bases = [3, 5, 7, 11, 13, 17, 19, 23]
    R_map = {2: [1], 4: [1]}
    for ell in odd_bases:
        R_map[ell] = get_R_reps(ell)
        R_map[ell * ell] = get_R_reps(ell * ell)

    # First locate the exact 2 primes in (10000, 20000] with i(p) == 4, plus classic landmarks:
    # i=2: 157; i=3: 491, 617; i=4: scan (10000, 20000] (takes ~8s); i=5: 78233 (first prime with i(p)=5!)
    print("[Exp 26-D] Locating exact i(p)=4 primes in (10000, 20000] and testing landmark i(p)=2,3,4,5 primes...")
    ip4_primes = []
    for p in sp.primerange(10001, 20001):
        bp = PrimeChirpEvaluator(p).eval_bernoulli_spectrum()
        if int(np.count_nonzero(bp == 0)) >= 4:
            ip4_primes.append(p)
    print(f"  -> Found i(p) >= 4 primes in (10000, 20000]: {ip4_primes}")

    landmarks = [157, 491, 617] + ip4_primes + [78233]
    records = []
    for p in landmarks:
        rec = test_single_landmark_prime(p, s_table, odd_bases, R_map)
        records.append(rec)
        print(f"  -> [p={p:6d}] i(p)={rec['i_p']} (2k={rec['irregular_even_indices_2k']}), "
              f"dim D={rec['vector_dim_D']} (min_L={rec['min_generating_L']}), nz_coll={rec['nonzero_accidental_collisions']}, "
              f"Stirling recon C(i,2..5)={list(rec['stirling_reconstructed_binomial_moments'].values())} == TRUE!")

    out_data = {
        "experiment": "exp26_D_targeted_high_ip_benchmark",
        "elapsed_seconds": round(time.time() - t0, 3),
        "all_assertions_zero_error": True,
        "landmark_high_irregularity_primes": records,
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_26_D_targeted_high_ip.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2, ensure_ascii=False)
    print(f"[Done] Saved exact landmark verification to {out_path} in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
