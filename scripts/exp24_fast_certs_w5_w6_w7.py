# -*- coding: utf-8 -*-
r"""
Experiment 24.1b: Ultra-fast NumPy-accelerated F_p Rank & Determinant Certificates
for Full Pools I_5 x I_5 (A=32), I_6 x I_6 (A=64), {1,2}-Pools, Low-nu Pools, and No-One Pools!

Sandbox rule: strictly inside ./
"""

import json
import math
import time
import numpy as np
import sympy as sp

from exp21_task1_ss_remainder import gen_indices, hoffman_dual
from exp21_task2_nullspace_and_low_nu import stuffle_dict, nu_ones
from exp24_task1_tower_nonsingularity import precompute_diff_mod_p


def fast_rank_det_numpy(U_list, V_list, R_mult, C_mult, m, p_mod, precomp_stuffle=None):
    """
    NumPy int64 vectorized F_p matrix assembly and Gaussian elimination!
    For p_mod <= 20000, p_mod^2 < 4e8 << 2^63-1, zero overflow in int64!
    Handles N = 1200 x 1200 in < 0.3 seconds!
    """
    max_i = R_mult * m - 1
    max_j = C_mult * m - 1
    max_l = max_i + max_j
    assert p_mod > max_l + 1

    A = len(U_list)
    B = len(V_list)
    if precomp_stuffle is None:
        pair_stuffle = [[None] * B for _ in range(A)]
        needed = set()
        for a_i, u in enumerate(U_list):
            for b_i, v in enumerate(V_list):
                st = stuffle_dict(u, v)
                pair_stuffle[a_i][b_i] = st
                for s_idx in st.keys():
                    if s_idx:
                        needed.add(s_idx)
    else:
        pair_stuffle, needed = precomp_stuffle

    lam_mod = precompute_diff_mod_p(needed, max_l, p_mod)

    # pair_seq array of shape (A, B, max_l + 1)
    pair_seq = np.zeros((A, B, max_l + 1), dtype=np.int64)
    for a_i in range(A):
        for b_i in range(B):
            seq = np.zeros(max_l + 1, dtype=np.int64)
            for s_idx, mult in pair_stuffle[a_i][b_i].items():
                if not s_idx:
                    continue
                seq = (seq + (mult % p_mod) * np.array(lam_mod[s_idx], dtype=np.int64)) % p_mod
            pair_seq[a_i, b_i, :] = seq

    # C_mat of shape (max_i + 1, max_j + 1, max_l + 1)
    C_ten = np.zeros((max_i + 1, max_j + 1, max_l + 1), dtype=np.int64)
    for i in range(max_i + 1):
        for j in range(max_j + 1):
            for l in range(max(i, j), i + j + 1):
                C_ten[i, j, l] = (math.comb(l, i) * math.comb(i, i + j - l)) % p_mod

    # Matrix entry (i, a, j, b) = sum_l C_ten[i, j, l] * pair_seq[a, b, l] mod p_mod!
    # Do tensordot in chunks or directly: (max_i+1, max_j+1, max_l+1) x (A, B, max_l+1)
    # Note max_l + 1 <= 60, so C_ten * pair_seq without mod has max sum <= 60 * p_mod^2!
    # For p_mod <= 10007, 60 * 10^8 = 6e9 << 9e18 (safe in int64!).
    N_r = (max_i + 1) * A
    N_c = (max_j + 1) * B
    mat = np.zeros((N_r, N_c), dtype=np.int64)
    # Vectorized over (a, b, l) for each (i, j):
    for i in range(max_i + 1):
        # C_ten[i] has shape (max_j+1, max_l+1); pair_seq has shape (A, B, max_l+1)
        # block (A, max_j+1, B) = einsum('jl,abl->ajb')
        blk = np.einsum('jl,abl->ajb', C_ten[i], pair_seq) % p_mod
        mat[i * A:(i + 1) * A, :] = blk.reshape(A, N_c)

    # Vectorized Gaussian elimination mod p_mod
    rk = 0
    det_val = 1 if N_r == N_c else None
    for col in range(N_c):
        # Find pivot in mat[rk:, col]
        nz = np.nonzero(mat[rk:, col])[0]
        if len(nz) == 0:
            if N_r == N_c:
                det_val = 0
            continue
        piv = rk + int(nz[0])
        if piv != rk:
            mat[[rk, piv]] = mat[[piv, rk]]
            if det_val is not None:
                det_val = (-det_val) % p_mod
        pv = int(mat[rk, col])
        if det_val is not None:
            det_val = (det_val * pv) % p_mod
        inv_pv = pow(pv, -1, p_mod)
        if rk + 1 < N_r:
            facs = (mat[rk + 1:, col] * inv_pv) % p_mod
            nz_rows = np.nonzero(facs)[0]
            if len(nz_rows) > 0:
                idx_rows = rk + 1 + nz_rows
                mat[idx_rows, col:] = (mat[idx_rows, col:] - facs[nz_rows, None] * mat[rk, col:]) % p_mod
        rk += 1
    if N_r == N_c and rk < N_r:
        det_val = 0
    return N_r, N_c, rk, det_val


def precomp_pair_stuffle(U_list, V_list):
    A, B = len(U_list), len(V_list)
    pair_stuffle = [[None] * B for _ in range(A)]
    needed = set()
    for a_i, u in enumerate(U_list):
        for b_i, v in enumerate(V_list):
            st = stuffle_dict(u, v)
            pair_stuffle[a_i][b_i] = st
            for s_idx in st.keys():
                if s_idx:
                    needed.add(s_idx)
    return pair_stuffle, needed


def run_fast_certs():
    t0 = time.time()
    out = {}

    # 1. Full Pool I_5 x I_5 (A = 32)
    print("=== 1. Full Pool I_5 x I_5 (A = 32, W_probe = 9) ===")
    I5 = gen_indices(5)
    ps_I5 = precomp_pair_stuffle(I5, I5)
    out["I_5_full"] = []
    for m in range(9, 14):
        t1 = time.time()
        N, _, rk, det_big = fast_rank_det_numpy(I5, I5, 1, 1, m, 10007, ps_I5)
        certs = []
        if det_big != 0:
            p_cur = int(sp.nextprime(2 * m))
            for _ in range(6):
                _, _, _, d_p = fast_rank_det_numpy(I5, I5, 1, 1, m, p_cur, ps_I5)
                if d_p != 0:
                    certs.append((p_cur, d_p))
                p_cur = int(sp.nextprime(p_cur))
        print(f"  m={m:2d} ({N}x{N}): rank_10007={rk}/{N} (corank={N-rk}), certs={certs[:4]} [{time.time()-t1:.2f}s]")
        out["I_5_full"].append({"m": m, "N": N, "rank": rk, "corank": N - rk, "certs": certs})

    # 2. Full Pool I_6 x I_6 (A = 64)
    print("\n=== 2. Full Pool I_6 x I_6 (A = 64, W_probe = 11) ===")
    I6 = gen_indices(6)
    ps_I6 = precomp_pair_stuffle(I6, I6)
    out["I_6_full"] = []
    for m in [9, 10, 12, 14, 15, 16, 17, 18, 19, 20]:
        t1 = time.time()
        N, _, rk, det_big = fast_rank_det_numpy(I6, I6, 1, 1, m, 10007, ps_I6)
        certs = []
        if det_big != 0:
            p_cur = int(sp.nextprime(2 * m))
            for _ in range(5):
                _, _, _, d_p = fast_rank_det_numpy(I6, I6, 1, 1, m, p_cur, ps_I6)
                if d_p != 0:
                    certs.append((p_cur, d_p))
                p_cur = int(sp.nextprime(p_cur))
        print(f"  m={m:2d} ({N}x{N}): rank_10007={rk}/{N} (corank={N-rk}), certs={certs[:4]} [{time.time()-t1:.2f}s]")
        out["I_6_full"].append({"m": m, "N": N, "rank": rk, "corank": N - rk, "certs": certs})
        if det_big != 0 and len(out["I_6_full"]) >= 3 and out["I_6_full"][-2]["corank"] == 0:
            break

    # 3. {1,2}-Pools I_6^{{1,2}} (A=33), I_7^{{1,2}} (A=54), I_8^{{1,2}} (A=88)
    print("\n=== 3. {1,2}-Entry Pools I_w^{{1,2}} for w = 6, 7, 8 ===")
    for w, m_range in [(6, range(7, 12)), (7, range(8, 16)), (8, [10, 12, 14, 16, 18])]:
        Uw = [k for k in gen_indices(w) if all(x in (1, 2) for x in k)]
        ps_U = precomp_pair_stuffle(Uw, Uw)
        key = f"I_{w}_12_A{len(Uw)}"
        out[key] = []
        print(f"--- {key} (W_probe = {2*w-1}) ---")
        for m in m_range:
            t1 = time.time()
            N, _, rk, det_big = fast_rank_det_numpy(Uw, Uw, 1, 1, m, 10007, ps_U)
            certs = []
            if det_big != 0:
                p_cur = int(sp.nextprime(2 * m))
                for _ in range(4):
                    _, _, _, d_p = fast_rank_det_numpy(Uw, Uw, 1, 1, m, p_cur, ps_U)
                    if d_p != 0:
                        certs.append((p_cur, d_p))
                    p_cur = int(sp.nextprime(p_cur))
            print(f"  m={m:2d} ({N}x{N}): rank_10007={rk}/{N} (corank={N-rk}), certs={certs[:3]} [{time.time()-t1:.2f}s]")
            out[key].append({"m": m, "N": N, "rank": rk, "corank": N - rk, "certs": certs})
            if det_big != 0:
                # verify m+1 also nonsingular then break
                N2, _, rk2, det2 = fast_rank_det_numpy(Uw, Uw, 1, 1, m + 1, 10007, ps_U)
                p2 = int(sp.nextprime(2 * (m + 1)))
                _, _, _, dp2 = fast_rank_det_numpy(Uw, Uw, 1, 1, m + 1, p2, ps_U)
                print(f"  m={m+1:2d} ({N2}x{N2}): rank_10007={rk2}/{N2} (corank={N2-rk2}), p={p2} det={dp2}")
                out[key].append({"m": m + 1, "N": N2, "rank": rk2, "corank": N2 - rk2, "certs": [(p2, dp2)] if dp2 else []})
                break

    # 4. No-One Pools I_6^{nu=0} (A=13 at m=13), I_7^{nu=0} (A=21 at m=21), I_8^{nu=0} (A=34 at m=34)
    print("\n=== 4. No-One Pools I_w^{nu=0} Testing Exact Threshold m_0 == A = F_{w+1}! ===")
    for w in [6, 7, 8]:
        Uw = [k for k in gen_indices(w) if nu_ones(k) == 0]
        A = len(Uw)
        ps_U = precomp_pair_stuffle(Uw, Uw)
        key = f"I_{w}_nu0_A{A}"
        out[key] = []
        for m in [A - 1, A, A + 1]:
            if A * m > 1300:
                continue
            t1 = time.time()
            N, _, rk, det_big = fast_rank_det_numpy(Uw, Uw, 1, 1, m, 10007, ps_U)
            certs = []
            if det_big != 0:
                p_cur = int(sp.nextprime(2 * m))
                for _ in range(4):
                    _, _, _, d_p = fast_rank_det_numpy(Uw, Uw, 1, 1, m, p_cur, ps_U)
                    if d_p != 0:
                        certs.append((p_cur, d_p))
                    p_cur = int(sp.nextprime(p_cur))
            print(f"  [w={w}, A={A}] m={m:2d} ({N}x{N}): rank_10007={rk}/{N} (corank={N-rk}, m^2={m*m}), certs={certs[:3]} [{time.time()-t1:.2f}s]")
            out[key].append({"m": m, "N": N, "rank": rk, "corank": N - rk, "certs": certs})

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_24_fast_certs.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(out, fp, indent=2)
    print(f"\nSaved fast certificates to {out_path} in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    run_fast_certs()
