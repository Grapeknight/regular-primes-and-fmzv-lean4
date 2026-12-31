# -*- coding: utf-8 -*-
r"""
Experiment 24.1: Exact Non-Singularity Certificates, Rank Thresholds m_min(w),
and Density-One Tower Analysis for Bounded-Weight FMZV Non-Vanishing Primes P_FMZV(W).

Sandbox rule: strictly inside ./
"""

import json
import math
import time
import sympy as sp

from exp21_task1_ss_remainder import gen_indices, hoffman_dual
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones


def precompute_diff_mod_p(indices_needed, max_l, p_mod):
    """
    Directly compute Lambda_k(b_l) mod p_mod for all k in indices_needed and 0 <= l <= max_l,
    assuming p_mod > max_l + 1 so all integers 1..max_l+1 are invertible mod p_mod!
    Way faster than rational Fractions for large weights (w up to 14, max_l up to 40)!
    """
    assert p_mod > max_l + 1
    max_wt = max((sum(k) for k in indices_needed if k), default=0)
    inv = [0] * (max_l + 2)
    for a in range(1, max_l + 2):
        inv[a] = pow(a, -1, p_mod)
    inv_pow = [[0] * (max_wt + 1) for _ in range(max_l + 2)]
    for a in range(1, max_l + 2):
        cur = 1
        for w in range(max_wt + 1):
            inv_pow[a][w] = cur
            cur = (cur * inv[a]) % p_mod

    # Collect all duals and their prefixes needed for DP
    duals_needed = set()
    for k in indices_needed:
        if not k:
            continue
        kv = hoffman_dual(k)
        for pref_len in range(1, len(kv) + 1):
            duals_needed.add(kv[:pref_len])

    duals_sorted = sorted(duals_needed, key=lambda g: (len(g), g))
    zeta_arr = {(): [1] * (max_l + 3)}
    diff_arr = {}
    for gamma in duals_sorted:
        pref = gamma[:-1]
        last = gamma[-1]
        z_pref = zeta_arr[pref]
        d_cur = [0] * (max_l + 2)
        z_cur = [0] * (max_l + 3)
        acc = 0
        for a in range(1, max_l + 2):
            z_cur[a] = acc
            val = (z_pref[a] * inv_pow[a][last]) % p_mod
            d_cur[a] = val
            acc = (acc + val) % p_mod
        z_cur[max_l + 2] = acc
        zeta_arr[gamma] = z_cur
        diff_arr[gamma] = d_cur

    lam_mod = {(): [0] * (max_l + 1)}
    for k in indices_needed:
        if not k:
            continue
        kv = hoffman_dual(k)
        w = sum(k)
        dkv = diff_arr[kv]
        arr = [0] * (max_l + 1)
        for l in range(max_l + 1):
            val = dkv[l + 1]
            if (l + w - 1) % 2 == 1:
                val = (-val) % p_mod
            arr[l] = val
        lam_mod[k] = arr
    return lam_mod


def rank_and_det_K_mod_p(U_list, V_list, R_mult, C_mult, m, p_mod):
    """
    Build K_m(U_list x V_list) with row degree < R_mult*m and col degree < C_mult*m
    directly over F_{p_mod} (p_mod > (R_mult + C_mult)*m) and return (N_rows, N_cols, rank, det_if_square).
    """
    max_i = R_mult * m - 1
    max_j = C_mult * m - 1
    max_l = max_i + max_j
    assert p_mod > max_l + 1

    # Collect all stuffle products u * v
    A = len(U_list)
    B = len(V_list)
    pair_stuffle = [[None] * B for _ in range(A)]
    needed = set()
    for a_i, u in enumerate(U_list):
        for b_i, v in enumerate(V_list):
            st = stuffle_dict(u, v)
            pair_stuffle[a_i][b_i] = st
            for s_idx in st.keys():
                if s_idx:
                    needed.add(s_idx)

    lam_mod = precompute_diff_mod_p(needed, max_l, p_mod)

    # Sequence seq[a_i][b_i][l] = Lambda_{u*v}(b_l) mod p_mod
    pair_seq = [[None] * B for _ in range(A)]
    for a_i in range(A):
        for b_i in range(B):
            seq = [0] * (max_l + 1)
            for s_idx, mult in pair_stuffle[a_i][b_i].items():
                if not s_idx:
                    continue
                m_mod = mult % p_mod
                ls = lam_mod[s_idx]
                for l in range(max_l + 1):
                    if ls[l]:
                        seq[l] = (seq[l] + m_mod * ls[l]) % p_mod
            pair_seq[a_i][b_i] = seq

    C_ijl = [[None] * (max_j + 1) for _ in range(max_i + 1)]
    for i in range(max_i + 1):
        for j in range(max_j + 1):
            lst = []
            for l in range(max(i, j), i + j + 1):
                c = (math.comb(l, i) * math.comb(i, i + j - l)) % p_mod
                if c:
                    lst.append((l, c))
            C_ijl[i][j] = lst

    mat = []
    for i in range(max_i + 1):
        for a_i in range(A):
            row = [0] * ((max_j + 1) * B)
            col_ptr = 0
            for j in range(max_j + 1):
                cl = C_ijl[i][j]
                for b_i in range(B):
                    seq = pair_seq[a_i][b_i]
                    val = 0
                    for l, cij in cl:
                        val = (val + cij * seq[l]) % p_mod
                    row[col_ptr] = val
                    col_ptr += 1
            mat.append(row)

    N_r = len(mat)
    N_c = len(mat[0]) if N_r else 0
    rk = 0
    det_val = 1 if N_r == N_c else None
    for col in range(N_c):
        piv = None
        for r in range(rk, N_r):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            det_val = 0 if N_r == N_c else None
            continue
        if piv != rk:
            mat[rk], mat[piv] = mat[piv], mat[rk]
            if det_val is not None:
                det_val = (-det_val) % p_mod
        pv = mat[rk][col]
        if det_val is not None:
            det_val = (det_val * pv) % p_mod
        inv_pv = pow(pv, -1, p_mod)
        r_piv = mat[rk]
        for r in range(rk + 1, N_r):
            fac = mat[r][col]
            if fac:
                mul = (fac * inv_pv) % p_mod
                rr = mat[r]
                for c_k in range(col, N_c):
                    rr[c_k] = (rr[c_k] - mul * r_piv[c_k]) % p_mod
        rk += 1
    if N_r == N_c and rk < N_r:
        det_val = 0
    return N_r, N_c, rk, det_val


def run_probe():
    t0 = time.time()
    print("=== Probing Symmetric K_m(I_w x I_w) (R=C=1) Full Rank & Non-Singularity ===")
    results = {}

    for w in [2, 3, 4, 5, 6]:
        Iw = gen_indices(w)
        A = len(Iw)
        print(f"\n--- Full Pool I_{w} x I_{w} (A = {A}, W_probe = {2*w - 1}) ---")
        results[f"I_{w}_full"] = []
        # Test m from max(1, w-1) up to w + 4
        m_list = list(range(max(1, w - 1), w + 5)) if w <= 5 else [5, 6, 7, 8]
        for m in m_list:
            # Test first prime > 2*m and a large prime 10007 to separate mod-p accident from true rank over Q!
            p_small = int(sp.nextprime(2 * m))
            p_big = 10007
            t1 = time.time()
            N, _, rk_big, det_big = rank_and_det_K_mod_p(Iw, Iw, 1, 1, m, p_big)
            _, _, rk_sm, det_sm = rank_and_det_K_mod_p(Iw, Iw, 1, 1, m, p_small)
            # If det_sm == 0 while det_big != 0, test next couple primes!
            cert_p, cert_det = p_small, det_sm
            if det_big != 0 and det_sm == 0:
                p_try = p_small
                for _ in range(5):
                    p_try = int(sp.nextprime(p_try))
                    _, _, _, d_try = rank_and_det_K_mod_p(Iw, Iw, 1, 1, m, p_try)
                    if d_try != 0:
                        cert_p, cert_det = p_try, d_try
                        break
            dt = time.time() - t1
            print(f"  m={m:2d} (size {N:3d}x{N:3d}): rank_mod_10007 = {rk_big:3d}/{N:3d} (corank={N-rk_big}), "
                  f"cert(p={cert_p}, det={cert_det}) [{dt:.2f}s]")
            results[f"I_{w}_full"].append({
                "m": m, "N": N, "rank_10007": rk_big, "corank": N - rk_big,
                "p_scale": cert_p, "det_mod_p": cert_det
            })

    print("\n=== Probing No-One Subsets I_w^{nu=0} (Fibonacci dimension, ZERO nu-pole tax!) ===")
    for w in [4, 5, 6, 7, 8, 9]:
        Uw = [k for k in gen_indices(w) if nu_ones(k) == 0]
        A = len(Uw)
        max_dual_dep = max((len(hoffman_dual(k)) for k in Uw if k), default=1)
        print(f"\n--- No-One Pool I_{w}^{{nu=0}} (A = {A}, max_dual_dep = {max_dual_dep}, W_probe = {2*w-1}) ---")
        results[f"I_{w}_nu0"] = []
        m_start = max(1, max_dual_dep - 1)
        m_end = max_dual_dep + 3 if A * (max_dual_dep + 3) <= 500 else max_dual_dep + 1
        for m in range(m_start, m_end + 1):
            p_small = int(sp.nextprime(2 * m))
            p_big = 10007
            t1 = time.time()
            N, _, rk_big, det_big = rank_and_det_K_mod_p(Uw, Uw, 1, 1, m, p_big)
            cert_p, cert_det = None, 0
            if det_big != 0:
                p_try = p_small
                for _ in range(5):
                    _, _, _, d_try = rank_and_det_K_mod_p(Uw, Uw, 1, 1, m, p_try)
                    if d_try != 0:
                        cert_p, cert_det = p_try, d_try
                        break
                    p_try = int(sp.nextprime(p_try))
            dt = time.time() - t1
            print(f"  m={m:2d} (size {N:3d}x{N:3d}): rank_mod_10007 = {rk_big:3d}/{N:3d} (corank={N-rk_big}), "
                  f"cert(p={cert_p}, det={cert_det}) [{dt:.2f}s]")
            results[f"I_{w}_nu0"].append({
                "m": m, "N": N, "rank_10007": rk_big, "corank": N - rk_big,
                "p_scale": cert_p, "det_mod_p": cert_det
            })

    print("\n=== Probing {1, 2}-Entry Subsets I_w^{{1,2}} (dual depth <= floor(w/2)+1, SMALL m_0!) ===")
    for w in [4, 5, 6, 7, 8]:
        Uw = [k for k in gen_indices(w) if all(x in (1, 2) for x in k)]
        A = len(Uw)
        max_dual_dep = max((len(hoffman_dual(k)) for k in Uw if k), default=1)
        print(f"\n--- {{1,2}}-Pool I_{w}^{{{{1,2}}}} (A = {A}, max_dual_dep = {max_dual_dep}, W_probe = {2*w-1}) ---")
        results[f"I_{w}_12"] = []
        for m in range(max(1, max_dual_dep), max_dual_dep + 4):
            if A * m > 480:
                break
            p_small = int(sp.nextprime(2 * m))
            p_big = 10007
            t1 = time.time()
            N, _, rk_big, det_big = rank_and_det_K_mod_p(Uw, Uw, 1, 1, m, p_big)
            cert_p, cert_det = None, 0
            if det_big != 0:
                p_try = p_small
                for _ in range(5):
                    _, _, _, d_try = rank_and_det_K_mod_p(Uw, Uw, 1, 1, m, p_try)
                    if d_try != 0:
                        cert_p, cert_det = p_try, d_try
                        break
                    p_try = int(sp.nextprime(p_try))
            dt = time.time() - t1
            print(f"  m={m:2d} (size {N:3d}x{N:3d}): rank_mod_10007 = {rk_big:3d}/{N:3d} (corank={N-rk_big}), "
                  f"cert(p={cert_p}, det={cert_det}) [{dt:.2f}s]")
            results[f"I_{w}_12"].append({
                "m": m, "N": N, "rank_10007": rk_big, "corank": N - rk_big,
                "p_scale": cert_p, "det_mod_p": cert_det
            })

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_24_probe_w5_w6.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(results, fp, indent=2)
    print(f"\nSaved probe results to {out_path} in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    run_probe()
