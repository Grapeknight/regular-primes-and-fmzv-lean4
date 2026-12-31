"""
exp20_part1_fractional_poles_snf.py
有理分点极点池 u in Q_{>0} (重点: 唯一精确裂项且零除零的半整数极点池 D=2: u = a - 1/2,
以及整数+半整数双轨池与跨轨 q_p(2) Fermat 商涌现恒等式) 在 m = 4, 6, 8, 10 (及大尺度 n=40) 上的
精确有理行列式 DomainMatrix(QQ).det()、全素数模 p^M SNF (E_SNF, A_W5, A_W7) 与 C_inf 完整实测脚本!
"""
import json
import math
from fractions import Fraction
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ
import mpmath as mp

mp.mp.dps = 60

def vp_int(x: int, p: int) -> int:
    if x == 0:
        return 10 ** 9
    v = 0
    x = abs(x)
    while x % p == 0:
        x //= p
        v += 1
    return v

def pf_general_Q(u: Fraction, r: int, v: Fraction, s: int):
    """
    Exact partial fraction expansion over Q of E_{u, r}(t) * O_{v, s}(t)
    into sum_{(w, kw)} c_{w, kw} * O_{w, kw}(t), valid for ANY positive rationals u, v > 0!
    """
    res = {}
    if u == v:
        res[(u, r + s)] = Fraction(1)
        two_u = 2 * u
        for kw in range(1, max(r, s) + 1):
            c1 = math.comb(r + s - kw - 1, s - kw) if kw <= s else 0
            c2 = math.comb(r + s - kw - 1, r - kw) if kw <= r else 0
            diff = c1 - c2
            if diff != 0:
                res[(u, kw)] = Fraction(diff) / (two_u ** (r + s - kw))
    else:
        # At w = u, 1 <= kw <= r
        for kw in range(1, r + 1):
            j = r - kw
            comb_v = math.comb(s + j - 1, j)
            val = Fraction(comb_v) * (
                (Fraction(-1) ** j) / ((v - u) ** (s + j)) - Fraction(1) / ((u + v) ** (s + j))
            )
            if val != 0:
                res[(u, kw)] = val
        # At w = v, 1 <= kw <= s
        for kw in range(1, s + 1):
            j = s - kw
            comb_u = math.comb(r + j - 1, j)
            val = Fraction(comb_u) * (
                (Fraction(-1) ** j) / ((u - v) ** (r + j)) + Fraction(1) / ((u + v) ** (r + j))
            )
            if val != 0:
                res[(v, kw)] = val
    return res

def lambda_34_int(a: int, k: int) -> Fraction:
    acc = Fraction(0)
    for d_end, sgn in [(3, 1), (4, -1)]:
        for i in range(-a - 1, a + 2):
            denom = abs(d_end * i - 1)
            if 0 < denom < d_end * a:
                acc += sgn * (Fraction(d_end, denom) ** k)
    return acc

def lambda_34_half(a: int, k: int) -> Fraction:
    """Exact characteristic-0 rational sampling functional on S_p=(p/4, p/3) for u = a - 1/2 (a >= 1)."""
    L = 2 * a - 1
    acc = Fraction(0)
    if k % 2 == 0:
        for j in range(L):
            s3 = L - 2 * j
            acc += Fraction(6, abs(3 * s3 - 2)) ** k
            s4 = 2 - L + 2 * j
            acc -= Fraction(4, abs(2 * s4 - 1)) ** k
    else:
        # Take M0 = 1000 >> L so 2*M0 = 2000 >> 4*L (left boundary near 6*M0 and right boundary near 8*M0 are separated by > 1800!)
        M0 = 1000
        assert M0 > 10 * L + 50
        mult = {}
        for t in range(3 * M0 + 1, 4 * M0 + 1):
            mult[2 * t + L] = mult.get(2 * t + L, 0) + 1
            mult[2 * t - L] = mult.get(2 * t - L, 0) + 1
        for j in range(6 * M0 + 1, 8 * M0, 2):
            mult[j] = mult.get(j, 0) - 2
        for j, c_mult in mult.items():
            if c_mult == 0:
                continue
            if abs(j - 8 * M0) < 2 * L + 10:
                s3 = j - 8 * M0
                acc += c_mult * (Fraction(6, 3 * s3 - 2) ** k)
            else:
                assert abs(j - 6 * M0) < 2 * L + 10
                s4 = j - 6 * M0
                acc += c_mult * (Fraction(4, 2 * s4 - 1) ** k)
    return acc

def lambda_34_any_half_or_int(u: Fraction, k: int) -> Fraction:
    if u.denominator == 1:
        return lambda_34_int(int(u.numerator), k)
    elif u.denominator == 2:
        a = (int(u.numerator) + 1) // 2
        return lambda_34_half(a, k)
    else:
        raise ValueError(f"Unsupported pole {u}")

# ==============================================================================
# STEP 0: Verify Cross-Track Fermat Quotient q_p(2) Emergence Theorem!
# ==============================================================================
print("=" * 80)
print("=== [STEP 0] Verification of Cross-Track Fermat Quotient q_p(2) Emergence Theorem ===")
print("=" * 80, flush=True)

for (u_row, r_row, v_col, s_col) in [
    (Fraction(1, 1), 1, Fraction(1, 2), 1),
    (Fraction(2, 1), 2, Fraction(3, 2), 1),
    (Fraction(1, 2), 2, Fraction(1, 1), 2),
]:
    pf = pf_general_Q(u_row, r_row, v_col, s_col)
    lam_const = sum(val * lambda_34_any_half_or_int(w, kw) for (w, kw), val in pf.items())
    c1_int = sum(val for (w, kw), val in pf.items() if kw == 1 and w.denominator == 1)
    c1_half = sum(val for (w, kw), val in pf.items() if kw == 1 and w.denominator == 2)
    assert c1_int + c1_half == 0
    c3_int = sum(val for (w, kw), val in pf.items() if kw == 3 and w.denominator == 1)
    c3_half = sum(val for (w, kw), val in pf.items() if kw == 3 and w.denominator == 2)

    mismatches = []
    for p in sp.primerange(17, 150):
        Sp = range(p // 4 + 1, p // 3 + 1)
        # Direct mod p sum
        lhs = 0
        ur_p = (u_row.numerator * pow(u_row.denominator, -1, p)) % p
        vc_p = (v_col.numerator * pow(v_col.denominator, -1, p)) % p
        for t in Sp:
            e_val = (pow((t + ur_p) % p, -r_row, p) + ((-1) ** r_row) * pow((t - ur_p) % p, -r_row, p)) % p
            o_val = (pow((t + vc_p) % p, -s_col, p) + ((-1) ** (s_col + 1)) * pow((t - vc_p) % p, -s_col, p)) % p
            lhs = (lhs + e_val * o_val) % p
        qp2 = ((pow(2, p - 1, p * p) - 1) // p) % p
        bp3_f = sp.bernoulli(p - 3)
        bp3 = (int(bp3_f.p) * pow(int(bp3_f.q), -1, p)) % p
        # RHS: lam_const + 4 * c1_int * q_p(2) + (10 * c3_int - 42 * c3_half) * B_{p-3}
        rhs_f = lam_const
        rhs = (rhs_f.numerator * pow(rhs_f.denominator, -1, p)) % p
        c1_mod = (c1_int.numerator * pow(c1_int.denominator, -1, p)) % p
        eff_c3 = 10 * c3_int - 42 * c3_half
        c3_mod = (eff_c3.numerator * pow(eff_c3.denominator, -1, p)) % p
        rhs = (rhs + 4 * c1_mod * qp2 + c3_mod * bp3) % p
        if lhs != rhs:
            mismatches.append((p, lhs, rhs))
    print(f"  * E_({u_row},{r_row}) * O_({v_col},{s_col}): c1_int = {c1_int}, lam_const = {lam_const}, mismatches (17<=p<150) = {len(mismatches)}")

# ==============================================================================
# STEP 1: Build Exact Rational Matrix & Exact Mod p^M SNF for Pure Integer vs Pure Half-Integer
# ==============================================================================
def build_exact_unimodular_kernel_Q(poles, target_r: int, m1_count: int):
    """
    Build exact Q-matrix K for single-channel unimodular cascade kernel on `poles` = [u_1, ..., u_m2]:
      m1 = m1_count (core poles with {2r-1, 2r} x {1, 2}),
      m2 - m1 = outer poles with {1} x {1}.
      target_r = 2 (B_{p-5}, 1-layer cascade eliminating C_3)
      target_r = 3 (B_{p-7}, 2-layer cascade eliminating C_5 then C_3).
    Note: Since ALL poles are in the SAME track (all integers OR all half-integers),
    C_1 === 0 automatically, and eliminating C_{2l+1} = sum_{u} c_{u, 2l+1} is 100% identical
    to eliminating the mod-p coefficient of B_{p-(2l+1)} via the exact permutation matrix J_perm!
    """
    m2 = len(poles)
    m1 = m1_count
    cols = [(poles[i], s) for i in range(m1) for s in (1, 2)] + [(poles[i], 1) for i in range(m1, m2)]
    n = len(cols)
    outer_rows = [(poles[i], 1) for i in range(m1, m2)]

    # Precompute basic pairings Lambda(E_{u,r} O_{v,s}) and C_{2l+1}(E_{u,r} O_{v,s})
    max_ord = 2 * target_r
    lam_cache = {}
    for u in poles:
        for kw in range(1, max_ord + 3):
            lam_cache[(u, kw)] = lambda_34_any_half_or_int(u, kw)

    def pair_lam_and_C(u, r, v, s):
        pf = pf_general_Q(u, r, v, s)
        lv = sum(val * lam_cache[(w, kw)] for (w, kw), val in pf.items())
        c_odd = {}
        for l_idx in range(1, target_r + 1):
            kw_t = 2 * l_idx + 1
            c_odd[kw_t] = sum((val for (w, kw), val in pf.items() if kw == kw_t), Fraction(0))
        return lv, c_odd

    # Represent each core row as a dict {(u, r): coeff in Q}
    core_init = [{(poles[i], r): Fraction(1)} for i in range(m1) for r in (2 * target_r - 1, 2 * target_r)]

    # Cascade l = target_r - 1 down to 1
    curr_rows = core_init
    for l_idx in range(target_r - 1, 0, -1):
        kw_elim = 2 * l_idx + 1
        # Auxiliary layer L_l:
        L_l = [(poles[i], r) for i in range(m1) for r in (2 * l_idx - 1, 2 * l_idx)] + [
            (poles[i], 2 * l_idx) for i in range(m1, m2)
        ]
        # J_perm swaps pairs in first 2*m1 and is identity on last m2 - m1
        def j_perm_idx(col_idx):
            if col_idx < 2 * m1:
                return col_idx ^ 1
            return col_idx

        new_rows = []
        for r_dict in curr_rows:
            # Compute row's C_{kw_elim} against all cols
            c_vec = [Fraction(0)] * n
            for (u_term, r_term), coef in r_dict.items():
                if coef == 0:
                    continue
                for j, (v_col, s_col) in enumerate(cols):
                    _, codd = pair_lam_and_C(u_term, r_term, v_col, s_col)
                    if codd[kw_elim] != 0:
                        c_vec[j] += coef * codd[kw_elim]
            upd = dict(r_dict)
            for j in range(n):
                if c_vec[j] != 0:
                    aux_ur = L_l[j_perm_idx(j)]
                    upd[aux_ur] = upd.get(aux_ur, Fraction(0)) - c_vec[j]
            new_rows.append(upd)
        curr_rows = new_rows

    for (u_out, r_out) in outer_rows:
        curr_rows.append({(u_out, r_out): Fraction(1)})

    # Assemble K in Q^{n x n} and verify M_{C_3} == ... == M_{C_{2r-1}} == 0!
    K_mat = [[Fraction(0)] * n for _ in range(n)]
    max_check_err = Fraction(0)
    for i, r_dict in enumerate(curr_rows):
        for j, (v_col, s_col) in enumerate(cols):
            acc_l = Fraction(0)
            c_chk = {2 * l + 1: Fraction(0) for l in range(1, target_r)}
            for (u_term, r_term), coef in r_dict.items():
                if coef == 0:
                    continue
                lv, codd = pair_lam_and_C(u_term, r_term, v_col, s_col)
                acc_l += coef * lv
                for kw_c in c_chk:
                    c_chk[kw_c] += coef * codd[kw_c]
            K_mat[i][j] = acc_l
            for kw_c, vv in c_chk.items():
                assert vv == 0, f"Residue C_{kw_c} not zero!"
    return K_mat, curr_rows, cols

def snf_qp_from_Q_matrix(K_mat, cols, core_m1, target_r, p: int, inject_Wp: bool, is_half: bool):
    """Exact Q_p SNF invariant factors (+pos, -neg) of K_mat (or K_mat mod W_{2r+1} probe)."""
    n = len(K_mat)
    # Find max p-denominator exponent in K_mat
    max_vd = 0
    for i in range(n):
        for j in range(n):
            f = K_mat[i][j]
            if f.numerator != 0:
                vd = vp_int(f.denominator, p)
                if vd > max_vd:
                    max_vd = vd
    shift = max_vd + 2
    M = shift + n * (max_vd + 2) // 2 + 25
    # Cap M safely yet large enough for exact determinant valuation
    M = max(M, shift + 45)
    MOD = p ** M

    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            f = K_mat[i][j]
            if f.numerator == 0:
                A[i][j] = 0
            else:
                vn = vp_int(f.numerator, p)
                vd = vp_int(f.denominator, p)
                e = shift + vn - vd
                nu = (f.numerator // (p ** vn)) % MOD
                du = (f.denominator // (p ** vd)) % MOD
                A[i][j] = (nu * pow(du, -1, MOD) % MOD) * (p ** e) % MOD

    if inject_Wp and p > 2 * target_r + 3:
        kw_t = 2 * target_r + 1
        if not is_half:
            # Lambda_{3,4}(F) == sum_{t in S_p} F(t) - 2 H_{2r+1}^{(3,4)}(p) C_{2r+1}(F) mod p
            # Wait: let's check sign! Earlier we proved sum_{t in S_p} O_{a, k} == Lambda(O_{a, k}) + 2 H_k^{(3,4)}(p)!
            # WAIT A SECOND! If sum == Lambda + 2 H_k, then when H_k == 0 (p in W_{2r+1}), Lambda == sum (rank <= |Sp|)!
            # When p is NOT in W_{2r+1} (H_k != 0), Lambda == sum - 2 H_k * M_{C_k}, so to simulate H_k == 0 (rank <= |Sp|),
            # we must ADD +2 * H_k^{(3,4)}(p) * M_{C_k} to Lambda so that Lambda + 2 H_k M_{C_k} == sum_{t in S_p} U(t) V(t)^T (mod p)!
            hk = sum(pow(t, -kw_t, p) for t in range(p // 4 + 1, p // 3 + 1)) % p
            add_val = (2 * hk * (p ** shift)) % MOD
        else:
            # For half-integer poles: sum_{t in S_p} O_{a-1/2, k} == Lambda_half - 2 H_k^{(4,6)}(p)!
            # So Lambda_half == sum + 2 H_k^{(4,6)}(p) * M_{C_k}!
            # Thus to cancel the Bernoulli term and leave pure rank-|Sp| evaluation sum_{t in S_p} U(t) V(t)^T (mod p),
            # we must SUBTRACT 2 * H_k^{(4,6)}(p) * M_{C_k} from Lambda_half!
            hk_46 = sum(pow(t, -kw_t, p) for t in range(p // 6 + 1, p // 4 + 1)) % p
            add_val = ((-2 * hk_46) % p) * (p ** shift) % MOD

        # On core rows i < 2*core_m1: row (a, 2r-1) pairs with (a, 2) -> C_{2r+1}=1; row (a, 2r) pairs with (a, 1) -> C_{2r+1}=1!
        for a_i in range(core_m1):
            # row 2*a_i is order 2r-1 -> col 2*a_i + 1 (order 2)
            A[2 * a_i][2 * a_i + 1] = (A[2 * a_i][2 * a_i + 1] + add_val) % MOD
            # row 2*a_i + 1 is order 2r -> col 2*a_i (order 1)
            A[2 * a_i + 1][2 * a_i] = (A[2 * a_i + 1][2 * a_i] + add_val) % MOD

    pos_sum = 0
    neg_sum = 0
    for k in range(n):
        best_v = M + 1
        br, bc = -1, -1
        for i in range(k, n):
            row = A[i]
            for j in range(k, n):
                val = row[j] % MOD
                if val != 0:
                    v = vp_int(val, p)
                    if v < best_v:
                        best_v = v
                        br, bc = i, j
                        if best_v == 0:
                            break
            if best_v == 0:
                break
        if best_v > M:
            # 0 pivot mod p^M -> high positive valuation
            pos_sum += (M - shift)
            continue
        if br != k:
            A[k], A[br] = A[br], A[k]
        if bc != k:
            for i in range(n):
                A[i][k], A[i][bc] = A[i][bc], A[i][k]
        e_piv = best_v - shift
        if e_piv > 0:
            pos_sum += e_piv
        elif e_piv < 0:
            neg_sum += (-e_piv)

        piv_unit = (A[k][k] // (p ** best_v)) % MOD
        inv_unit = pow(piv_unit, -1, MOD)
        for i in range(k + 1, n):
            val = A[i][k] % MOD
            if val != 0:
                # best_v <= vp(val) guaranteed
                fac = ((val // (p ** best_v)) * inv_unit) % MOD
                rk = A[k]
                ri = A[i]
                for j in range(k, n):
                    ri[j] = (ri[j] - fac * rk[j]) % MOD
    return pos_sum, neg_sum

def audit_kernel_exact(label, poles, target_r, m1_count, is_half):
    m2 = len(poles)
    K_mat, _, cols = build_exact_unimodular_kernel_Q(poles, target_r, m1_count)
    n = len(K_mat)

    # 1. Exact determinant over Q via SymPy DomainMatrix(QQ).det()!
    dm = DomainMatrix([[QQ(f.numerator, f.denominator) for f in row] for row in K_mat], (n, n), QQ)
    det_q = dm.det()
    det_num = int(det_q.numerator)
    det_den = int(det_q.denominator)
    assert det_num != 0, f"Singular matrix for {label}!"

    # C_inf = log|det K| / n^2
    log_det = float(mp.log(mp.mpf(abs(det_num))) - mp.log(mp.mpf(det_den)))
    c_inf = log_det / (n * n)
    log_den_n2 = float(mp.log(mp.mpf(det_den))) / (n * n)

    # 2. All-prime SNF audit:
    # Collision bound: for integer poles max p <= 4*m2; for half-integer poles max p <= 6*m2!
    p_coll_max = (6 * m2) if is_half else (4 * m2)
    e_snf_log = 0.0
    a_wp_log = 0.0
    # Check that sum_{p} (neg_p - pos_p_real) * log(p) == log(det_den) - log|det_num|? Wait:
    # Only primes dividing det_num or det_den have non-zero (pos_real - neg_real)!
    # For E_SNF, we sum neg_p * log(p) over ALL primes p <= p_coll_max (for p > p_coll_max, K_mat is p-integral so neg_p = 0!).
    for p in sp.primerange(2, p_coll_max + 1):
        pos_real, neg_real = snf_qp_from_Q_matrix(K_mat, cols, m1_count, target_r, p, inject_Wp=False, is_half=is_half)
        e_snf_log += neg_real * math.log(p)
        # Verify det valuation consistency!
        v_det = vp_int(det_num, p) - vp_int(det_den, p)
        assert pos_real - neg_real == v_det, f"SNF mismatch at p={p}: {pos_real}-{neg_real} != {v_det}"

        if p > 2 * target_r + 3:
            pos_wp, neg_wp = snf_qp_from_Q_matrix(K_mat, cols, m1_count, target_r, p, inject_Wp=True, is_half=is_half)
            a_wp_log += pos_wp * math.log(p)

    # For p_coll_max < p <= 12*n: zero collision -> pos_wp = max(0, n - |S_p|)!
    for p in sp.primerange(p_coll_max + 1, 12 * n + 1):
        len_sp = p // 3 - p // 4
        if n > len_sp:
            a_wp_log += (n - len_sp) * math.log(p)

    e_snf = e_snf_log / (n * n)
    a_wp = a_wp_log / (n * n)
    surp = a_wp - e_snf - c_inf

    # Check natural probe prime valuation: p=37 (for r=2), p=67 (for r=3 int), p=127 (for r=3 half, since 18669 = 3*49*127!)
    v37 = vp_int(det_num, 37) - vp_int(det_den, 37)
    v67 = vp_int(det_num, 67) - vp_int(det_den, 67)
    v127 = vp_int(det_num, 127) - vp_int(det_den, 127)

    return {
        "label": label, "m2": m2, "m1": m1_count, "n": n, "target_r": target_r, "is_half": is_half,
        "E_SNF": round(e_snf, 6), "log_den_det": round(log_den_n2, 6),
        "A_Wp": round(a_wp, 6), "C_inf": round(c_inf, 6), "Surplus": round(surp, 6),
        "v37": v37, "v67": v67, "v127": v127
    }

all_snf_rows = []
print("\n" + "=" * 95)
print("=== [STEP 1] Exact SNF + DomainMatrix(QQ).det() Audit: Integer vs Half-Integer Poles (m = 4, 6, 8, 10) ===")
print("=" * 95)
print(f"{'Kernel Family':<28s} | {'m':>2s} | {'n':>2s} | {'E_SNF':>8s} | {'A_Wp':>8s} | {'C_inf':>8s} | {'Surplus':>9s} | {'Nat Probe v_p(det)'}")
print("-" * 95, flush=True)

for target_r, b_name in [(2, "Bp-5"), (3, "Bp-7")]:
    for m in [4, 6, 8, 10]:
        # 1) Full-order Integer poles {1, ..., m}
        int_poles = [Fraction(a, 1) for a in range(1, m + 1)]
        r_int = audit_kernel_exact(f"{b_name} Int-Full (1..m)", int_poles, target_r, m, is_half=False)
        all_snf_rows.append(r_int)
        pr_str_i = f"v37={r_int['v37']:+d}" if target_r == 2 else f"v67={r_int['v67']:+d}"
        print(f"{r_int['label']:<28s} | {m:2d} | {r_int['n']:2d} | {r_int['E_SNF']:8.4f} | {r_int['A_Wp']:8.4f} | {r_int['C_inf']:8.4f} | {r_int['Surplus']:+9.4f} | {pr_str_i}", flush=True)

        # 2) Full-order Half-Integer poles {1/2, 3/2, ..., m - 1/2}
        half_poles = [Fraction(2 * a - 1, 2) for a in range(1, m + 1)]
        r_half = audit_kernel_exact(f"{b_name} HalfInt-Full (a-1/2)", half_poles, target_r, m, is_half=True)
        all_snf_rows.append(r_half)
        pr_str_h = f"v37={r_half['v37']:+d}" if target_r == 2 else f"v127={r_half['v127']:+d}"
        print(f"{r_half['label']:<28s} | {m:2d} | {r_half['n']:2d} | {r_half['E_SNF']:8.4f} | {r_half['A_Wp']:8.4f} | {r_half['C_inf']:8.4f} | {r_half['Surplus']:+9.4f} | {pr_str_h}", flush=True)

    # Also test 3:4 mixed ratio at m2 = 8 (m1=6, n=14) and m2 = 12 (m1=9, n=21)
    for (m1, m2) in [(6, 8), (9, 12)]:
        int_poles = [Fraction(a, 1) for a in range(1, m2 + 1)]
        r_im = audit_kernel_exact(f"{b_name} Int-Mix 3:4", int_poles, target_r, m1, is_half=False)
        all_snf_rows.append(r_im)
        pr_str_i = f"v37={r_im['v37']:+d}" if target_r == 2 else f"v67={r_im['v67']:+d}"
        print(f"{r_im['label']:<28s} | {m2:2d} | {r_im['n']:2d} | {r_im['E_SNF']:8.4f} | {r_im['A_Wp']:8.4f} | {r_im['C_inf']:8.4f} | {r_im['Surplus']:+9.4f} | {pr_str_i}", flush=True)

        half_poles = [Fraction(2 * a - 1, 2) for a in range(1, m2 + 1)]
        r_hm = audit_kernel_exact(f"{b_name} HalfInt-Mix 3:4", half_poles, target_r, m1, is_half=True)
        all_snf_rows.append(r_hm)
        pr_str_h = f"v37={r_hm['v37']:+d}" if target_r == 2 else f"v127={r_hm['v127']:+d}"
        print(f"{r_hm['label']:<28s} | {m2:2d} | {r_hm['n']:2d} | {r_hm['E_SNF']:8.4f} | {r_hm['A_Wp']:8.4f} | {r_hm['C_inf']:8.4f} | {r_hm['Surplus']:+9.4f} | {pr_str_h}", flush=True)
    print("-" * 95, flush=True)

# ==============================================================================
# STEP 2: Dual-Track {1..m_int} U {1/2 .. m_half - 1/2} with C1_int Elimination (Zero q_p(2)!)
# ==============================================================================
print("\n" + "=" * 95)
print("=== [STEP 2] Dual-Track Mixed Integer + Half-Integer Poles (Eliminating q_p(2) & C_3) ===")
print("=" * 95, flush=True)
# Can we combine integer poles {1..3k} (threshold 12k) and half-integer poles {1/2..2k-1/2} (threshold 12k)
# while avoiding q_p(2)?
# Notice: if rows AND cols contain BOTH tracks, then M_{C1_int} has rank = min(#int_poles_involved, #half_poles_involved) * ...
# Wait: what if we test an exact left-nullspace elimination of BOTH C1_int (on all columns) AND effective R_3 = 10*C3_int - 42*C3_half
# for B_{p-5} at k = 1 (3 int + 2 half = 5 poles) and k = 2 (6 int + 4 half = 10 poles), checking det(K) over Q!
for m_eq in [3, 4, 5]:
    dt_poles = [Fraction(a, 1) for a in range(1, m_eq + 1)] + [Fraction(2 * b - 1, 2) for b in range(1, m_eq + 1)]
    # Equal tracks m_i = m_h = m_eq -> n = 2*m_eq (same pole span m_eq = n/2 as Int-Full!).
    # Auxiliary pool {E_{u, 1}, E_{u, 2}} has dim 4*m_eq = 2*n:
    # {E_{u, 1}} forms an exact block-antidiagonal 2m x 2m Cauchy matrix on C1_int,
    # and {E_{u, 2}} forms a diagonal invertible matrix on R_3 = 10*C3_int - 42*C3_half!
    cols_dt = [(u, 1) for u in dt_poles]
    n_dt = len(cols_dt)
    high_dt = [(u, 4) for u in dt_poles]
    low_dt = [(u, r) for u in dt_poles for r in (1, 2)]

    lam_dt = {(u, kw): lambda_34_any_half_or_int(u, kw) for u in dt_poles for kw in range(1, 7)}
    def get_c_constraints(u, r, v, s):
        pf = pf_general_Q(u, r, v, s)
        lv = sum(val * lam_dt[(w, kw)] for (w, kw), val in pf.items())
        c1_i = sum((val for (w, kw), val in pf.items() if kw == 1 and w.denominator == 1), Fraction(0))
        c3_i = sum((val for (w, kw), val in pf.items() if kw == 3 and w.denominator == 1), Fraction(0))
        c3_h = sum((val for (w, kw), val in pf.items() if kw == 3 and w.denominator == 2), Fraction(0))
        r3_eff = 10 * c3_i - 42 * c3_h
        return lv, c1_i, r3_eff

    M_low_q = []
    K_low_q = []
    for (u, r) in low_dt:
        r_con = []
        r_kl = []
        for (v, s) in cols_dt:
            lv, c1i, r3e = get_c_constraints(u, r, v, s)
            r_kl.append(QQ(lv.numerator, lv.denominator))
            r_con.append((c1i, r3e))
        row_m = [QQ(x[0].numerator, x[0].denominator) for x in r_con] + [QQ(x[1].numerator, x[1].denominator) for x in r_con]
        M_low_q.append(row_m)
        K_low_q.append(r_kl)

    dm_Mlow = DomainMatrix(M_low_q, (2 * n_dt, 2 * n_dt), QQ)
    det_Mlow = dm_Mlow.det()
    p_bound_dt = 6 * m_eq
    print(f"  * m_eq={m_eq} (n={n_dt}, {m_eq} int + {m_eq} half poles, max coll={p_bound_dt}): det(M_low) != 0 ? {det_Mlow != 0}", flush=True)
    if det_Mlow != 0:
        M_high_q = []
        K_high_q = []
        for (u, r) in high_dt:
            r_con = []
            r_kh = []
            for (v, s) in cols_dt:
                lv, c1i, r3e = get_c_constraints(u, r, v, s)
                r_kh.append(QQ(lv.numerator, lv.denominator))
                r_con.append((c1i, r3e))
            row_m = [QQ(x[0].numerator, x[0].denominator) for x in r_con] + [QQ(x[1].numerator, x[1].denominator) for x in r_con]
            M_high_q.append(row_m)
            K_high_q.append(r_kh)
        dm_Mhigh = DomainMatrix(M_high_q, (n_dt, 2 * n_dt), QQ)
        dm_Klow = DomainMatrix(K_low_q, (2 * n_dt, n_dt), QQ)
        dm_Khigh = DomainMatrix(K_high_q, (n_dt, n_dt), QQ)
        Phi_dm = dm_Mhigh * dm_Mlow.inv()
        K_dt_dm = dm_Khigh - Phi_dm * dm_Klow
        det_Kdt = K_dt_dm.det()
        d_num = int(det_Kdt.numerator)
        d_den = int(det_Kdt.denominator)
        tmp = d_den
        for p in sp.primerange(2, p_bound_dt + 1):
            while tmp % p == 0:
                tmp //= p
        para_log = float(mp.log(mp.mpf(tmp))) / (n_dt * n_dt) if tmp > 1 else 0.0
        log_den_tot = float(mp.log(mp.mpf(d_den))) / (n_dt * n_dt)
        c_inf_dt = float(mp.log(mp.mpf(abs(d_num))) - mp.log(mp.mpf(d_den))) / (n_dt * n_dt)
        v37_dt = vp_int(d_num, 37) - vp_int(d_den, 37)
        print(f"    -> det(K_dt) != 0: {d_num != 0}, v_37(det K_dt) = {v37_dt:+d} (expected +{max(0, n_dt - 3)}), "
              f"log|den|/n^2 = {log_den_tot:.4f} (parasitic >{p_bound_dt}: {para_log:.4f}), C_inf = {c_inf_dt:+.4f}", flush=True)

with open(str(__import__("pathlib").Path(__file__).resolve().parent / "out_20_fractional_poles_snf.json"), "w", encoding="utf-8") as f:
    json.dump(all_snf_rows, f, indent=2, ensure_ascii=False)
print("\nSaved SNF audit to scripts/out_20_fractional_poles_snf.json", flush=True)
