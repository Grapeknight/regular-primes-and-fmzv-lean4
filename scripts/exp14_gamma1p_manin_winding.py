#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Experiment 14A-2: Weight-2 Level Gamma_1(p) Manin Symbols, Boundary-Free Anti-Star Cuspidal Quotient M_2(Gamma_1(p))^-,
Pure {0, +-1} Sparse Relation Matrices, Winding Element Krylov Subspace, Characteristic-0 Determinant Height
(Serre Plancherel Law vs Sato-Tate), and Character-Folded Mod-p Kernel Scan up to p = 163 (capturing i(157) = 2).

Strictly self-contained inside scripts/.
"""

import json
import math
import time
import mpmath as mp
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import ZZ, QQ

from exp14_routeB_moments_and_demjanenko import compute_bp_all_k_fast, rank_mod_p_fast, primitive_root_prime

def heilbronn_merel(ell: int):
    """Merel (1994) universal Heilbronn matrices of determinant ell: ad - bc = ell, a > b >= 0, d > c >= 0."""
    mats = []
    for b in range(ell):
        for c in range(ell):
            val = ell + b * c
            for a in range(b + 1, val + 1):
                if val % a == 0:
                    d = val // a
                    if d > c:
                        mats.append((a, b, c, d))
    return mats

def build_gamma1_manin_data(p: int, sign: int = -1):
    r"""
    Construct Manin symbol generators X_1(p) = (F_p^2 \ {0}) / {+-1} of size m = (p^2 - 1)/2,
    2-term, 3-term, and star-involution (sign = -1 for anti-star M_2^-, sign = +1 for M_2^+)
    pure {0, +-1} relation rows, boundary map B, Hecke matrices T_2, T_3, T_5, and diamond <2>, <3>, <5>.
    """
    half = (p - 1) // 2
    syms = []
    idx = {}
    for u in range(p):
        for v in range(p):
            if (u == 0 and v == 0) or u > half or (u == 0 and v > half):
                continue
            idx[(u, v)] = len(syms)
            syms.append((u, v))

    def get_idx(u: int, v: int) -> int:
        u %= p
        v %= p
        if u > half or (u == 0 and v > half):
            u = (-u) % p
            v = (-v) % p
        return idx[(u, v)]

    def inv(x: int) -> int:
        return pow(x, p - 2, p)

    m = len(syms)
    rels = []
    # 2-term: [u, v] + [v, -u] = 0
    seen2 = set()
    for i, (u, v) in enumerate(syms):
        j = get_idx(v, -u)
        pair = (i, j) if i <= j else (j, i)
        if pair not in seen2:
            seen2.add(pair)
            row = [0] * m
            row[i] += 1
            row[j] += 1
            rels.append(row)

    # 3-term: [u, v] + [v, -u-v] + [-u-v, u] = 0
    seen3 = set()
    for i, (u, v) in enumerate(syms):
        j = get_idx(v, -u - v)
        k = get_idx(-u - v, u)
        trip = tuple(sorted((i, j, k)))
        if trip not in seen3:
            seen3.add(trip)
            row = [0] * m
            row[i] += 1
            row[j] += 1
            row[k] += 1
            rels.append(row)

    # Star involution eta([u, v]) = [-u, v]:
    # For M_2^- (sign = -1): impose [u, v] + [-u, v] = 0 (quotienting out +1 eigenspace!)
    # For M_2^+ (sign = +1): impose [u, v] - [-u, v] = 0 (quotienting out -1 eigenspace!)
    seen_star = set()
    for i, (u, v) in enumerate(syms):
        j = get_idx(-u, v)
        pair = (i, j) if i <= j else (j, i)
        if pair not in seen_star:
            seen_star.add(pair)
            row = [0] * m
            row[i] += 1
            row[j] -= sign  # if sign == -1: [u,v] + [-u,v] = 0; if sign == +1: [u,v] - [-u,v] = 0
            if any(row):
                rels.append(row)

    # Boundary map B (p - 1 cusps)
    def cusp_c0(x):
        x %= p
        return (p - x if x > half else x) - 1

    def cusp_cinf(x):
        x %= p
        return half + (p - x if x > half else x) - 1

    B = [[0] * m for _ in range(p - 1)]
    for i, (u, v) in enumerate(syms):
        B[cusp_c0(u) if u != 0 else cusp_cinf(inv(v))][i] += 1
        B[cusp_c0(v) if v != 0 else cusp_cinf(inv(u))][i] -= 1

    def build_T_and_diamond(ell: int):
        T = [[0] * m for _ in range(m)]
        mats = heilbronn_merel(ell)
        for j, (u, v) in enumerate(syms):
            for (a, b, c, d) in mats:
                # Using adjT: (d*u - b*v, -c*u + a*v) which derives directly from delta * g = h * M^T
                i = get_idx(d * u - b * v, -c * u + a * v)
                T[i][j] += 1
        D = [[0] * m for _ in range(m)]
        for j, (u, v) in enumerate(syms):
            D[get_idx(ell * u, ell * v)][j] = 1
        return T, D

    return syms, get_idx, rels, B, build_T_and_diamond

def induced_operator_on_quotient_QQ(rels, T_op, m: int):
    """
    Given relation matrix `rels` (rows = relations in Q^m) and operator matrix `T_op` (m x m, preserving im(rels^T)),
    compute the exact matrix of `T_op` on the quotient Q^m / span(rows of rels) using DomainMatrix over QQ!
    Notice: since Gamma_1(p) (p >= 5) is torsion-free and star-relation only has 2-torsion,
    selecting pivot coordinate basis vectors e_{j} complementary to pivot columns of RREF(rels)
    gives an explicit basis of Q^m / span(rows of rels) (and Z[1/2]^m / span(rows of rels))!
    Wait: let's verify! If R is row-reduced to RREF with pivot columns P and non-pivot columns F (|F| = dim),
    then {e_f : f in F} projects to a basis of Q^m / rowspace(R)!!
    Proof: rowspace(R) has pivot 1 in each col p in P and 0 in other P-cols, so any vector v in Q^m
    can be uniquely reduced modulo rowspace(R) to have 0 in all P-cols!
    Let R_rref have pivot cols P: for each p_idx, row r_idx has 1 at p_idx and entries R_rref[r_idx, f] at f in F.
    Then in the quotient, e_{p_idx} ≡ - sum_{f in F} R_rref[r_idx, f] * e_f !!
    THIS REDUCES QUOTIENT PROJECTION TO O(m^2) DIRECT SUBSTITUTION WITHOUT ANY MATRIX SOLVE!!
    """
    dm_R = DomainMatrix([[QQ(x) for x in r] for r in rels], (len(rels), m), QQ)
    rref_R, pivots = dm_R.rref()
    piv_set = set(pivots)
    free_cols = [c for c in range(m) if c not in piv_set]
    dim_q = len(free_cols)
    if dim_q == 0:
        return [], free_cols

    # Convert rref_R to dense list of lists over QQ (only len(pivots) non-zero rows!)
    rref_list = rref_R.to_Matrix().tolist()  # wait: avoid sympy Expr! use to_ddm() or rep!
    rref_ddm = rref_R.to_ddm()

    # Map each basis vector e_j (0 <= j < m) to its coordinates in free_cols basis of length dim_q:
    # proj[j][k] = coeff of e_{free_cols[k]} in (e_j mod rowspace(R))
    free_pos = {f: idx_f for idx_f, f in enumerate(free_cols)}
    proj = [[QQ.zero] * dim_q for _ in range(m)]
    for idx_f, f in enumerate(free_cols):
        proj[f][idx_f] = QQ.one
    for r_idx, p_col in enumerate(pivots):
        row_r = rref_ddm[r_idx]
        for idx_f, f in enumerate(free_cols):
            val = row_r[f]
            if val != QQ.zero:
                proj[p_col][idx_f] = -val

    # Now column k (for f = free_cols[k]) of T_op maps e_f -> sum_{i=0}^{m-1} T_op[i][f] * e_i
    # Modulo rowspace(R), this equals sum_{i: T_op[i][f] != 0} T_op[i][f] * proj[i] !
    ind_mat = [[QQ.zero] * dim_q for _ in range(dim_q)]
    for col_k, f in enumerate(free_cols):
        for i in range(m):
            t_if = T_op[i][f]
            if t_if != 0:
                t_qq = QQ(t_if)
                p_i = proj[i]
                for row_l in range(dim_q):
                    if p_i[row_l] != QQ.zero:
                        ind_mat[row_l][col_k] += t_qq * p_i[row_l]
    return ind_mat, free_cols

def character_folded_mod_p_scan(p: int, aux_ells=(2, 3, 5)):
    """
    Fold M_2(Gamma_1(p))^- modulo p onto the (p + 1) orbits of P^1(F_p) under diamond action!
    Standard P^1(F_p) representatives:
      0 <= v < p : rep_v = (1, v)   [index v]
      infinity   : rep_p = (0, 1)   [index p]
    For any (u, v) != (0, 0) mod p:
      - if u != 0: (u, v) = u * (1, u^{-1} v mod p), scale factor s = u mod p, rep index = (u^{-1} v) % p;
      - if u == 0: (0, v) = v * (0, 1),              scale factor s = v mod p, rep index = p.
    For an even character eps_a(s) = s^{2a} mod p (with 2a in {0, 2, ..., p - 3}):
    in cohomology (functions F on X_1(p) satisfying <d>F = d^{2a} F, i.e., F(d*u, d*v) = d^{2a} F(u, v)):
      F(u, v) = s^{2a} * F(rep(u, v))!
    Wait: check diamond variance carefully!
    If (<d> [u, v]) = [d*u, d*v], then dual operator (<d>^T F)([u, v]) = F(d*u, d*v).
    So (<ell>^T F) = ell^{2a} F means F(d*u, d*v) = d^{2a} F(u, v)!
    Let's check T_ell^T F on rep_j = (u0, v0):
      (T_ell^T F)(u0, v0) = sum_{M in H_ell} F( (u0, v0) * adj(M)^T )!
    And Eisenstein operator (T_ell - 1 - ell*<ell>)^T F = 0 on eps_a-eigenspace becomes simply:
      sum_{M in H_ell} s(M)^{2a} F(rep(M)) - (1 + ell^{2a + 1}) F(u0, v0) == 0 (mod p)!!
    Let's verify which 2k corresponds to 2a: 1 + ell^{2a + 1} == 1 + ell^{2k - 1} (mod p) <=> 2a = 2k - 2!!
    Size of matrix for EACH character 2a: ONLY (3*(p+1) + |aux_ells|*(p+1)) x (p + 1)!!
    For p = 157, p + 1 = 158 columns!! Runs in milliseconds!!
    """
    invs = [0] + [pow(x, p - 2, p) for x in range(1, p)]

    def decompose_p1(u: int, v: int):
        u %= p
        v %= p
        if u != 0:
            return u, (invs[u] * v) % p
        else:
            return v, p

    reps = [(1, v) for v in range(p)] + [(0, 1)]
    n_cols = p + 1

    # Precompute image transitions for 2-term, 3-term, anti-star, and Heilbronn matrices
    trans_2 = [decompose_p1(v, -u) for (u, v) in reps]
    trans_3a = [decompose_p1(v, -u - v) for (u, v) in reps]
    trans_3b = [decompose_p1(-u - v, u) for (u, v) in reps]
    trans_anti = [decompose_p1(-u, v) for (u, v) in reps]
    trans_hecke = {}
    for ell in aux_ells:
        mats = heilbronn_merel(ell)
        t_list = []
        for (u, v) in reps:
            imgs = []
            for (a, b, c, d) in mats:
                # Dual of column-action T[get_idx(u2,v2)][j] += 1 is row j: sum_{M} F(u2, v2)!
                imgs.append(decompose_p1(d * u - b * v, -c * u + a * v))
            t_list.append(imgs)
        trans_hecke[ell] = t_list

    hit_2k_from_manin = []
    total_ker_dim = 0
    per_char_dims = {}

    # Loop over all even exponents 2a in {0, 2, 4, ..., p - 3}
    for two_a in range(0, p - 1, 2):
        # Precompute s^{2a} mod p for s in 0..p-1
        s_pow = [0] + [pow(s, two_a, p) for s in range(1, p)]
        rows = []
        for j in range(n_cols):
            # 2-term: F(rep_j) + s2^{2a} F(idx2) = 0
            s2, idx2 = trans_2[j]
            r2 = [0] * n_cols
            r2[j] = (r2[j] + 1) % p
            r2[idx2] = (r2[idx2] + s_pow[s2]) % p
            if any(r2):
                rows.append(r2)

            # 3-term
            sa, idxa = trans_3a[j]
            sb, idxb = trans_3b[j]
            r3 = [0] * n_cols
            r3[j] = (r3[j] + 1) % p
            r3[idxa] = (r3[idxa] + s_pow[sa]) % p
            r3[idxb] = (r3[idxb] + s_pow[sb]) % p
            if any(r3):
                rows.append(r3)

            # Anti-star: F(rep_j) + s_anti^{2a} F(idx_anti) = 0
            st, idxt = trans_anti[j]
            rst = [0] * n_cols
            rst[j] = (rst[j] + 1) % p
            rst[idxt] = (rst[idxt] + s_pow[st]) % p
            if any(rst):
                rows.append(rst)

        # First check dimension of M_2(Gamma_0(p), omega^{2a})^- if needed, then add Hecke Eisenstein rows
        for ell in aux_ells:
            if ell == p:
                continue
            eig = (1 + pow(ell, two_a + 1, p)) % p
            t_list = trans_hecke[ell]
            for j in range(n_cols):
                rh = [0] * n_cols
                rh[j] = (-eig) % p
                for (sh, idxh) in t_list[j]:
                    rh[idxh] = (rh[idxh] + s_pow[sh]) % p
                if any(rh):
                    rows.append(rh)

        rk = rank_mod_p_fast(rows, p)
        nullity = n_cols - rk
        if nullity > 0:
            total_ker_dim += nullity
            two_k = two_a + 2  # Wait: let's record both two_a and two_a + 2 to inspect exact character duality!
            per_char_dims[two_a] = nullity
            hit_2k_from_manin.append((two_a, nullity))

    return total_ker_dim, hit_2k_from_manin

def compute_theoretical_height_constants():
    """
    Exact Petersson Self-Adjoint Phase-Locked Jensen Asymptotic Law (Theorem A.3):
    On S_2(Gamma_0(p), eps) with nontrivial character eps(ell) = exp(2 pi i phi),
    Petersson self-adjointness T_ell^* = <ell>^{-1} T_ell locks the phase of a_ell(f):
      a_ell(f) = exp(pi i phi) * 2 * sqrt(ell) * cos(theta),   theta in [0, pi].
    Hence |a_ell(f) - 1 - ell * eps(ell)| = |ell * z^2 - (2*sqrt(ell)*cos(theta)) * z + 1| with z = exp(pi i phi).
    The quadratic ell * z^2 - (2*sqrt(ell)*cos(theta)) * z + 1 = 0 has discriminant
      4 * ell * cos^2(theta) - 4 * ell = -4 * ell * sin^2(theta) <= 0,
    so BOTH roots have modulus 1 / sqrt(ell) < 1 strictly inside the unit circle for ALL theta in [0, pi]!
    By Jensen's formula, averaging over z on the unit circle annihilates theta identically and yields:
      lim_{p -> inf, ord_p(ell) -> inf} (1 / g(X_1(p))) * log |det(T_ell - 1 - ell<ell> | S_2(Gamma_1(p))^-)| = log(ell),
      i.e., log |Delta_{Manin}^{(ell)}(p)| = (log(ell) / 24) * p^2 + O_ell(p)!
    """
    c2_per_g = math.log(2.0)
    c2_p2 = math.log(2.0) / 24.0
    c3_per_g = math.log(3.0)
    c3_p2 = math.log(3.0) / 24.0
    return c2_per_g, c2_p2, c3_per_g, c3_p2

def complex_folded_log_det(p: int, ell: int = 2) -> float:
    """Compute log |det(T_ell - 1 - ell<ell> | S_2(Gamma_1(p))^-)| in O(p^4) via Hermitian character folding on P^1(F_p)."""
    invs = [0] + [pow(x, p - 2, p) for x in range(1, p)]
    def dec(u, v):
        u %= p; v %= p
        return (u, (invs[u] * v) % p) if u != 0 else (v, p)
    reps = [(1, v) for v in range(p)] + [(0, 1)]
    t2 = [dec(v, -u) for u, v in reps]
    t3a = [dec(v, -u - v) for u, v in reps]
    t3b = [dec(-u - v, u) for u, v in reps]
    tant = [dec(-u, v) for u, v in reps]
    mats = heilbronn_merel(ell)
    th = [[dec(d * u - b * v, -c * u + a * v) for (a, b, c, d) in mats] for (u, v) in reps]
    g = primitive_root_prime(p)
    dlog = [0] * p
    cur = 1
    for e in range(p - 1):
        dlog[cur] = e
        cur = (cur * g) % p
    tot_ld = 0.0
    for two_a in range(0, p - 1, 2):
        om = np.array([0j] + [np.exp(2j * np.pi * two_a * dlog[s] / (p - 1)) for s in range(1, p)])
        rows = []
        for j in range(p + 1):
            r = np.zeros(p + 1, dtype=np.complex128); r[j] += 1; r[t2[j][1]] += om[t2[j][0]]; rows.append(r)
            r = np.zeros(p + 1, dtype=np.complex128); r[j] += 1; r[t3a[j][1]] += om[t3a[j][0]]; r[t3b[j][1]] += om[t3b[j][0]]; rows.append(r)
            r = np.zeros(p + 1, dtype=np.complex128); r[j] += 1; r[tant[j][1]] += om[tant[j][0]]; rows.append(r)
        R_mat = np.array(rows)
        evals, evecs = np.linalg.eigh(R_mat.conj().T @ R_mat)
        null_cols = [i for i, ev in enumerate(evals) if ev < 1e-12]
        if not null_cols:
            continue
        basis = evecs[:, null_cols]
        eig_eis = 1.0 + float(ell) * om[ell]
        E_mat = np.zeros((p + 1, p + 1), dtype=np.complex128)
        for j in range(p + 1):
            E_mat[j, j] -= eig_eis
            for (sh, idxh) in th[j]:
                E_mat[j, idxh] += om[sh]
        _, ld = np.linalg.slogdet(basis.conj().T @ E_mat @ basis)
        tot_ld += float(ld)
    return tot_ld

def main():
    t0 = time.time()
    c2_per_g, c2_p2, c3_per_g, c3_p2 = compute_theoretical_height_constants()
    print(f"Theoretical Petersson-Jensen Asymptotic Height Constants (Theorem A.3):")
    print(f"  ell = 2: log(2) = {c2_per_g:.8f} per dim  (=> {c2_p2:.8f} * p^2)")
    print(f"  ell = 3: log(3) = {c3_per_g:.8f} per dim  (=> {c3_p2:.8f} * p^2)")

    print("\nPart 1: Full pure {0, +-1} boundary-free anti-star Manin matrix M_2(Gamma_1(p))^- scan (11 <= p <= 73)...")
    primes_full = list(sp.primerange(11, 74))
    full_records = []
    all_dim_match = True
    all_boundary_zero = True
    all_ker_match = True

    for p in primes_full:
        syms, get_idx, rels_minus, B, build_TD = build_gamma1_manin_data(p, sign=-1)
        m = len(syms)
        g1_expected = (p - 5) * (p - 7) // 24

        # 1. Verify mod-p rank of rels_minus equals m - g1_expected (zero p-torsion and zero boundary!)
        rk_R_mod_p = rank_mod_p_fast(rels_minus, p)
        dim_minus_mod_p = m - rk_R_mod_p
        if dim_minus_mod_p != g1_expected:
            all_dim_match = False

        # Verify boundary B vanishes identically on anti-star subspace (i.e. B(x - eta(x)) == 0 for all symbols)
        for j, (u, v) in enumerate(syms):
            j_eta = get_idx(-u, v)
            for c_row in range(p - 1):
                if B[c_row][j] != B[c_row][j_eta]:
                    all_boundary_zero = False

        # 2. Build SINGLE pure sparse {0, +-1, +-2, +-3} matrix stacking rels_minus and (T_ell - 1 - ell<ell>)^T
        T2, D2 = build_TD(2)
        T3, D3 = build_TD(3)
        T5, D5 = build_TD(5)

        def op_E_transpose_rows(T, D, ell):
            # E = T - I - ell * D; E^T has row j = col j of E
            rows_E = []
            for j in range(m):
                row = [0] * m
                for i in range(m):
                    val = T[i][j] - (1 if i == j else 0) - ell * D[i][j]
                    if val != 0:
                        row[i] = val
                rows_E.append(row)
            return rows_E

        E2_T = op_E_transpose_rows(T2, D2, 2)
        E3_T = op_E_transpose_rows(T3, D3, 3)
        E5_T = op_E_transpose_rows(T5, D5, 5)

        ker_T2_only = m - rank_mod_p_fast(rels_minus + E2_T, p)
        ker_T2_T3_T5 = m - rank_mod_p_fast(rels_minus + E2_T + E3_T + E5_T, p)

        bp = compute_bp_all_k_fast(p)
        ip_true = sum(1 for val in bp if val == 0)
        if ker_T2_T3_T5 != ip_true:
            all_ker_match = False

        # 3. Compute exact characteristic-0 determinant det( (T_2 - 1 - 2<2>) | M_2(Gamma_1(p))^- )
        # For p <= 43 (g_1 <= 57), compute exact integer via DomainMatrix over QQ!
        # For 47 <= p <= 73 (and higher), compute log|det| rapidly via Hermitian character-folded P^1(F_p) projection!
        exact_det_str = None
        vp_det = None
        if p <= 43:
            E2_op = [[T2[i][j] - (1 if i == j else 0) - 2 * D2[i][j] for j in range(m)] for i in range(m)]
            ind_E2_qq, free_cols = induced_operator_on_quotient_QQ(rels_minus, E2_op, m)
            assert len(ind_E2_qq) == g1_expected, f"QQ dim mismatch at p={p}"
            dm_E2 = DomainMatrix(ind_E2_qq, (g1_expected, g1_expected), QQ)
            det_qq = dm_E2.det()
            assert det_qq.denominator == 1, f"Non-integral char-0 det at p={p}: {det_qq}"
            det_int = abs(int(det_qq.numerator))
            exact_det_str = str(det_int)
            log_det = math.log(det_int) if det_int > 0 else 0.0
            vp = 0
            tmp = det_int
            while tmp > 0 and tmp % p == 0:
                vp += 1
                tmp //= p
            vp_det = vp
        else:
            log_det = complex_folded_log_det(p, ell=2)

        # 4. Non-trivial generator [1, 3] diamond-orbit & Hecke-Krylov dimension test (for p <= 43)
        # Note: [1, 2] vanishes in M_2^- because {1/2, 1} + {-1/2, -1} = {0, 1} = 0; [1, 3] is the minimal non-zero symbol!
        winding_diamond_dim = None
        winding_krylov_dim = None
        if p <= 43:
            u0, v0 = (1, 3)
            orbit_vecs = []
            for d_val in range(1, (p - 1) // 2 + 1):
                vec = [0] * m
                vec[get_idx(d_val * u0, d_val * v0)] = 1
                orbit_vecs.append(vec)
            rk_base = rk_R_mod_p
            winding_diamond_dim = rank_mod_p_fast(rels_minus + orbit_vecs, p) - rk_base
            krylov_vecs = [v[:] for v in orbit_vecs]
            cur_vecs = [v[:] for v in orbit_vecs]
            for _ in range(6):
                nxt_vecs = []
                for vec in cur_vecs:
                    img = [0] * m
                    for j_col, val in enumerate(vec):
                        if val != 0:
                            for i_row in range(m):
                                if T2[i_row][j_col] != 0:
                                    img[i_row] = (img[i_row] + val * T2[i_row][j_col]) % p
                    nxt_vecs.append(img)
                krylov_vecs.extend(nxt_vecs)
                cur_vecs = nxt_vecs
            winding_krylov_dim = rank_mod_p_fast(rels_minus + krylov_vecs, p) - rk_base

        rec = {
            "p": p,
            "num_manin_symbols": m,
            "genus_X1_p": g1_expected,
            "i_p": ip_true,
            "ker_T2_only_mod_p": ker_T2_only,
            "ker_T2_T3_T5_mod_p": ker_T2_T3_T5,
            "vp_char0_det_T2": vp_det,
            "exact_char0_det_T2": exact_det_str,
            "log_char0_det_T2": round(log_det, 4),
            "log_det_per_genus": round(log_det / g1_expected, 6) if g1_expected > 0 else None,
            "log_det_over_p2": round(log_det / (p * p), 6),
            "winding_diamond_orbit_dim": winding_diamond_dim,
            "winding_T2_krylov_dim": winding_krylov_dim
        }
        full_records.append(rec)
        print(f"  p={p:2d} (g1={g1_expected:3d}): i(p)={ip_true}, ker(E2,E3,E5)={ker_T2_T3_T5}, "
              f"ker(E2)={ker_T2_only}, vp(det)={vp_det}, log|det|/g1={rec['log_det_per_genus']:.5f} "
              f"(log2={c2_per_g:.5f}), diamond_dim={winding_diamond_dim} -> Krylov_dim={winding_krylov_dim}")

    print(f"\n  ALL 11 <= p <= 73 boundary vanishes on anti-star M_2(Gamma_1(p))^-: {all_boundary_zero}")
    print(f"  ALL 11 <= p <= 73 dim_Fp M_2(Gamma_1(p))^- == g(X_1(p)): {all_dim_match}")
    print(f"  ALL 11 <= p <= 73 pure {0,+-1} matrix nullity(R^-, E2^T, E3^T, E5^T) == i(p) EXACTLY: {all_ker_match}")

    print("\nPart 2: Character-folded P^1(F_p) Manin scan for ALL odd primes 11 <= p <= 163 (testing i(157)=2!)...")
    folded_primes = list(sp.primerange(11, 164))
    folded_mismatches = 0
    irregular_highlights = []
    for p in folded_primes:
        bp = compute_bp_all_k_fast(p)
        true_irreg_2k = [2 * k for k in range(1, (p - 1) // 2) if bp[k - 1] == 0]
        ip_true = len(true_irreg_2k)
        tot_ker, manin_hits = character_folded_mod_p_scan(p, aux_ells=(2, 3, 5))
        if tot_ker != ip_true:
            folded_mismatches += 1
        if ip_true > 0:
            irregular_highlights.append({
                "p": p,
                "i_p": ip_true,
                "true_irregular_2k": true_irreg_2k,
                "manin_character_hits_2a_and_dim": manin_hits,
                # Check exact character relation between 2k and 2a!
                "sum_2k_plus_2a_mod_p_minus_1": [ (true_irreg_2k[idx] + manin_hits[idx][0]) % (p - 1)
                                                  if len(manin_hits) == len(true_irreg_2k) else None
                                                  for idx in range(len(manin_hits)) ],
                "diff_2k_minus_2a": [ (true_irreg_2k[idx] - manin_hits[idx][0])
                                      if len(manin_hits) == len(true_irreg_2k) else None
                                      for idx in range(len(manin_hits)) ]
            })

    print(f"  Character-folded P^1(F_p) scan mismatches across ALL primes 11 <= p <= 163: {folded_mismatches} / {len(folded_primes)}")
    print("  Irregular prime character-component microscope (11 <= p <= 163):")
    for h in irregular_highlights:
        print(f"    p={h['p']:3d}: i(p)={h['i_p']}, true 2k={h['true_irregular_2k']}, "
              f"Manin hit (2a, dim)={h['manin_character_hits_2a_and_dim']}")

    # Part 3: Microscope on p = 37 (first irregular prime, 37 | B_32)!
    # Factor exact_char0_det_T2 for p = 13, 17, 19, 23, 29, 31, 37!
    print("\nPart 3: Characteristic-0 Determinant Prime Factorization Microscope (p = 13..37):")
    det_factorizations = {}
    for rec in full_records:
        p = rec["p"]
        if rec["exact_char0_det_T2"] is not None and p <= 37:
            val = int(rec["exact_char0_det_T2"])
            fac_str = " * ".join(f"{q}^{e}" if e > 1 else f"{q}" for q, e in sorted(sp.factorint(val).items()))
            det_factorizations[p] = fac_str
            print(f"    p={p:2d} (g1={rec['genus_X1_p']:2d}, i(p)={rec['i_p']}): |det_Z(T2 - 1 - 2<2>)| = {fac_str}")

    # Also evaluate large-p asymptotic convergence up to p = 199
    asymptotic_tail = []
    for p_big in [101, 127, 157, 199]:
        g1_big = (p_big - 5) * (p_big - 7) // 24
        ld2 = complex_folded_log_det(p_big, ell=2)
        ld3 = complex_folded_log_det(p_big, ell=3)
        asymptotic_tail.append({
            "p": p_big,
            "genus_X1_p": g1_big,
            "log_det_E2_per_g1": round(ld2 / g1_big, 6),
            "E2_gap_times_p": round((ld2 / g1_big - c2_per_g) * p_big, 3),
            "log_det_E3_per_g1": round(ld3 / g1_big, 6),
            "E3_gap_times_p": round((ld3 / g1_big - c3_per_g) * p_big, 3)
        })
        print(f"    Asymptotic check p={p_big:3d} (g1={g1_big:4d}): E2/g1={ld2/g1_big:.5f} (log2={c2_per_g:.5f}, diff*p={(ld2/g1_big-c2_per_g)*p_big:.2f}), "
              f"E3/g1={ld3/g1_big:.5f} (log3={c3_per_g:.5f}, diff*p={(ld3/g1_big-c3_per_g)*p_big:.2f})")

    elapsed = time.time() - t0
    out_summary = {
        "elapsed_seconds": round(elapsed, 2),
        "jensen_log2_per_genus_const": round(c2_per_g, 8),
        "jensen_log2_over_p2_const": round(c2_p2, 8),
        "jensen_log3_per_genus_const": round(c3_per_g, 8),
        "jensen_log3_over_p2_const": round(c3_p2, 8),
        "all_boundary_zero_on_anti_star_up_to_73": all_boundary_zero,
        "all_dim_match_g1_up_to_73": all_dim_match,
        "all_pure_sparse_ker_equals_ip_up_to_73": all_ker_match,
        "folded_scan_mismatches_11_to_163": folded_mismatches,
        "irregular_character_microscope_11_to_163": irregular_highlights,
        "char0_det_factorizations_11_to_37": det_factorizations,
        "asymptotic_tail_101_to_199": asymptotic_tail,
        "full_manin_records_11_to_73": full_records
    }
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_14A_gamma1p_manin.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_summary, f, indent=2, ensure_ascii=False)
    print(f"\nCompleted Gamma_1(p) Manin & Winding audit in {elapsed:.2f}s! Saved to {out_path}")

if __name__ == "__main__":
    main()
