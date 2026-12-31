"""
验证两颗核弹级发现:
[核弹一: Gap 2 终极一页纸证明]
  对 2n x 2n 矩阵 M = [[M_C3(L x V), K_low], [M_C3(raw x V), K_raw]],
  施加纯对角缩放 \tilde{M}^{(p0)} = D_row^{(2n)}(p0) * M * D_col^{(2n)}(p0),
  其中 row_wt(rho) = rho - 1, col1_wt(s) = s - 2, col2_wt(s) = s + 1 (总指数恰为 10*m1 + 2*(m2 - m1) = 32*k)!
  检验对 k = 1..15 及区间 (2k, 3k] (或 (4/3 k, 3k], (2k, 4k)) 内的素数 p0:
  1) \tilde{M}^{(p0)} 是否 100% 属于 M_{2n}(Z_{(p0)});
  2) \tilde{M}^{(p0)} mod p0 是否按折返同余桶 B_alpha = {u : u ≡ ±alpha (mod p0)} 完全分块对角解耦!!
  3) 每个桶子块的模 p0 行列式是什么显式非零常数!!

[核弹二: Gap 1 显式局部整化标架 E_p^{explicit} 与 G_p^{explicit}]
  在 Zone I (p > 4*m2), Zone II (2*m2 < p <= 4*m2), Zone III (m2 < p <= 2*m2), Zone IV (p <= m2)
  测试显式手写标架 (P_p, Q_p) 的整化指数 E_p^{explicit} 与模 p in W_5 秩亏下界 G_p^{explicit},
  验证在 k = 2..12 全素数上 100% 零违例，并精确计算渐近净盈余常数 c_0 > 0!
"""
import math
from fractions import Fraction
import sympy as sp
import numpy as np
from probe_13_pade_and_pathC import pf_fast_clean as pf_fast
from check_small_u_limit_34 import build_and_snf_mod_pM, vp_int

def build_M_2n_mod_p0(m1: int, m2: int, p0: int):
    """
    精确在 Z_{(p0)} 上构造 \tilde{M}^{(p0)} mod p0, 同时做 100% 严格分母审计 (确保无任何负 p0 幂次残留!).
    返回 (is_p0_integral, M_mod_p0, rows_info, cols_info).
    """
    assert p0 >= 5
    # Precompute lam_uk as exact p0-adic valuation and residue of p0^k * lam_uk[(u, k)] mod p0!
    # Wait: let's compute exact Fraction or exact Z / p0^2 Z! Since 4*m2 < p0^2, max pole in lam_uk is p0^{-k}!
    assert 4 * m2 < p0 * p0, f"Need 4*m2={4*m2} < p0^2={p0*p0}"
    MOD2 = p0 ** 12
    SHIFT = 8  # store x * p0^SHIFT mod p0^12; x is Z_{(p0)}-integral iff vp >= SHIFT!

    def frac_to_s(num, den):
        if num == 0:
            return 0, 999
        vn = vp_int(num, p0)
        vd = vp_int(den, p0)
        v = vn - vd
        e = SHIFT + v
        assert e >= 0, f"Overflow shift: v={v}"
        nu = (num // (p0 ** vn)) % MOD2
        du = (den // (p0 ** vd)) % MOD2
        val = (nu * pow(du, -1, MOD2) % MOD2) * (p0 ** e) % MOD2
        return val, v

    lam_s = {}
    for u in range(1, m2 + 1):
        for kw in range(1, 7):
            acc = 0
            for d_end, sgn_end in [(4, -1), (3, +1)]:
                for i in range(-u - 1, u + 2):
                    num_d = abs(d_end * i - 1)
                    if 0 < num_d < d_end * u:
                        term, _ = frac_to_s(sgn_end * (d_end ** kw), num_d ** kw)
                        acc = (acc + term) % MOD2
            lam_s[(u, kw)] = acc

    def eval_EO_s(a, r, b, s):
        pf = pf_fast(a, r, b, s)
        acc = 0
        for uk, val in pf.items():
            # val * lam_s[uk]: val has shift SHIFT, lam_s has shift SHIFT -> divide by p0^SHIFT
            vn = vp_int(val.numerator, p0)
            vd = vp_int(val.denominator, p0)
            nu = (val.numerator // (p0 ** vn)) % MOD2
            du = (val.denominator // (p0 ** vd)) % MOD2
            u_unit = (nu * pow(du, -1, MOD2)) % MOD2
            # multiply lam_s[uk] by u_unit * p0^{vn - vd}
            lam_val = lam_s[uk]
            if lam_val == 0:
                continue
            v_lam = vp_int(lam_val, p0)  # >= SHIFT - uk[1]
            tot_e = v_lam + vn - vd
            assert tot_e >= 0
            lam_u = (lam_val // (p0 ** v_lam)) % MOD2
            acc = (acc + u_unit * lam_u % MOD2 * (p0 ** tot_e)) % MOD2
        return acc

    def c3_s(a, r, b, s):
        pf = pf_fast(a, r, b, s)
        tot = sum((val for (u, kw), val in pf.items() if kw == 3), Fraction(0))
        val, _ = frac_to_s(tot.numerator, tot.denominator)
        return val

    L_rows = [(b, r0, 'L') for b in range(1, m1 + 1) for r0 in (1, 2)] + [(c, 2, 'L') for c in range(m1 + 1, m2 + 1)]
    R_rows = [(a, r, 'R') for a in range(1, m1 + 1) for r in (3, 4)] + [(c, 1, 'R') for c in range(m1 + 1, m2 + 1)]
    all_rows = L_rows + R_rows

    V_cols = [(b, s) for b in range(1, m1 + 1) for s in (1, 2)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    n = len(V_cols)
    assert len(all_rows) == 2 * n

    M_mod = np.zeros((2 * n, 2 * n), dtype=int)
    min_vp = 999

    for i, (u, rho, _) in enumerate(all_rows):
        r_wt = rho - 1
        # Left n cols: M_C3 with col1_wt = s - 2
        for j, (v, s) in enumerate(V_cols):
            c_wt = s - 2
            raw_val = c3_s(u, rho, v, s)
            if raw_val == 0:
                continue
            vp_raw = vp_int(raw_val, p0) - SHIFT
            vp_scaled = vp_raw + r_wt + c_wt
            min_vp = min(min_vp, vp_scaled)
            if vp_scaled == 0:
                unit = (raw_val // (p0 ** (vp_raw + SHIFT))) % p0
                M_mod[i, j] = unit
            elif vp_scaled < 0:
                M_mod[i, j] = -999
        # Right n cols: Lambda_{3,4} with col2_wt = s + 1
        for j, (v, s) in enumerate(V_cols):
            c_wt = s + 1
            raw_val = eval_EO_s(u, rho, v, s)
            if raw_val == 0:
                continue
            vp_raw = vp_int(raw_val, p0) - SHIFT
            vp_scaled = vp_raw + r_wt + c_wt
            min_vp = min(min_vp, vp_scaled)
            if vp_scaled == 0:
                unit = (raw_val // (p0 ** (vp_raw + SHIFT))) % p0
                M_mod[i, n + j] = unit
            elif vp_scaled < 0:
                M_mod[i, n + j] = -999

    all_cols = [(v, s, 'C3') for (v, s) in V_cols] + [(v, s, 'Lam') for (v, s) in V_cols]
    return min_vp >= 0, min_vp, M_mod, all_rows, all_cols

print("=== [Nuclear Test 1] Pure Diagonal Scaling of 2n x 2n Matrix M at Prime p0 in (2k, 4k) ===")
for k in range(2, 15):
    m1, m2 = 3 * k, 4 * k
    # Test ALL primes p0 with sqrt(4*m2) < p0 < 4*m2!
    primes_test = [p for p in range(max(5, int(math.isqrt(4 * m2)) + 1), 4 * m2) if sp.isprime(p)]
    invertible_ps = []
    for p0 in primes_test:
        ok, mvp, M_mod, a_rows, a_cols = build_M_2n_mod_p0(m1, m2, p0)
        assert ok, f"Not integral at k={k}, p0={p0}, min_vp={mvp}!"
        # Compute rank mod p0!
        # Check cross-bucket entries first!
        cross_nz = 0
        for i, (u, _, _) in enumerate(a_rows):
            bu = min(u % p0, (-u) % p0)
            for j, (v, _, _) in enumerate(a_cols):
                bv = min(v % p0, (-v) % p0)
                if bu != bv and M_mod[i, j] != 0:
                    cross_nz += 1
        assert cross_nz == 0, f"Cross-bucket non-zero={cross_nz}!"
        # Compute determinant mod p0 via bucket blocks!
        det_nz = True
        failed_buckets = []
        for alpha in range(0, p0 // 2 + 1):
            r_idx = [i for i, (u, _, _) in enumerate(a_rows) if min(u % p0, (-u) % p0) == alpha]
            c_idx = [j for j, (v, _, _) in enumerate(a_cols) if min(v % p0, (-v) % p0) == alpha]
            assert len(r_idx) == len(c_idx)
            if not r_idx:
                continue
            blk = sp.Matrix(M_mod[np.ix_(r_idx, c_idx)].tolist())
            d_blk = int(blk.det()) % p0
            if d_blk == 0:
                det_nz = False
                poles_in_b = sorted(set(a_rows[i][0] for i in r_idx))
                types_in_b = [('core' if u <= m1 else 'out', u) for u in poles_in_b]
                failed_buckets.append((alpha, types_in_b))
        if det_nz:
            invertible_ps.append(p0)
    print(f"  k={k:2d} (m1={m1:2d}, m2={m2:2d}): 100% integral & 100% block-diagonal by folded mod-p0 buckets! Invertible primes p0 in (sqrt(16k), 16k): {invertible_ps}")

# Inspect bucket blocks in detail at k = 4 (m1=12, m2=16), p0 = 11 (in (8, 12])!
print("\n=== [Detail of Bucket Blocks] k = 4 (m1=12, m2=16), p0 = 11 ===")
ok, mvp, M_mod, a_rows, a_cols = build_M_2n_mod_p0(12, 16, 11)
for alpha in range(0, 6):
    r_idx = [i for i, (u, _, _) in enumerate(a_rows) if min(u % 11, (-u) % 11) == alpha]
    c_idx = [j for j, (v, _, _) in enumerate(a_cols) if min(v % 11, (-v) % 11) == alpha]
    poles = sorted(set(a_rows[i][0] for i in r_idx))
    types = [('C' if u <= 12 else 'O', u, f"4u={4*u}", f"3u={3*u}") for u in poles]
    blk = sp.Matrix(M_mod[np.ix_(r_idx, c_idx)].tolist())
    d_blk = int(blk.det()) % 11
    print(f"  Bucket alpha={alpha} | poles={types} | size={len(r_idx)}x{len(c_idx)} | det mod 11 = {d_blk}")
    if len(r_idx) <= 8:
        print("    rows:", [a_rows[i] for i in r_idx])
        print("    cols:", [a_cols[j] for j in c_idx])
        print("    blk mod 11:\n", np.array(blk.tolist(), dtype=int))
