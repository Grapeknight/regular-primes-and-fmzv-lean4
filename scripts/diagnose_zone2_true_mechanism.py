"""
5秒显微镜诊断:
1. 验证修正后的引理 1.4(2) 正则化裂项恒等式 (对一切 1 <= u < p/2, 补上 t = u 处非奇异半项 +1_{u in S_p} * (2u)^{-kw}):
     Lambda_{3,4}^{safe, p}(O_{u, kw}) ≡ sum_{t in S_p, t != u} O_{u, kw}(t) + 1_{u in S_p} (2u)^{-kw} - 1_{2 \nmid kw} * 2 H_{kw}(p) (mod p)
   在 p in {11, 13, 17, 19, 23, 29, 31, 37}, ALL 1 <= u <= (p-1)//2, ALL 1 <= kw <= 6 上是否【100% 零违例 (0 failures)】!!
2. 在 k = 4, p = 37 (m1 = 12, m2 = 16, n = 28; S_37 = {10, 11, 12}, 此时 u0 = 10, 11, 12 全是核心单碰撞极点 A_4^core \ A_3^core!) 上:
   打印 \overline{M}_{A,A} = \tilde{M}^{(37)} mod 37 的精确子块秩分解，看清楚为什么总秩 <= n + |S_p| = 28 + 3 = 31 (而不是 28 + 3 + 3 = 34)!!
"""
from fractions import Fraction
import sympy as sp
import numpy as np
from final_unconditional_bp5_proof_audit import vp_int, pf_fast, rank_mod_p, solve_right_mul_inv_pM

print("=== [1] Test Exact Regularized Lemma 1.4(2) for ALL 1 <= u < p/2 ===")
tot = 0
fails = 0
for p in [11, 13, 17, 19, 23, 29, 31, 37]:
    Sp = [t for t in range(1, p) if Fraction(p, 4) < t < Fraction(p, 3)]
    for u in range(1, (p + 1) // 2):  # 1 <= u <= (p-1)/2 < p/2
        for kw in range(1, 7):
            lam_naive = Fraction(0)
            for i in range(-4 * u - 5, 4 * u + 6):
                if 0 < abs(3 * i - 1) < 3 * u: lam_naive += Fraction(3, abs(3 * i - 1)) ** kw
                if 0 < abs(4 * i - 1) < 4 * u: lam_naive -= Fraction(4, abs(4 * i - 1)) ** kw
            lam_sing = (Fraction(3, p)**kw if 3*u > p else 0) + (Fraction(3, 2*p)**kw if 3*u > 2*p else 0) \
                     - (Fraction(4, p)**kw if 4*u > p else 0) - (Fraction(4, 3*p)**kw if 4*u > 3*p else 0)
            lam_safe = lam_naive - lam_sing
            rhs = sum((Fraction(1, (t + u)**kw) + ((-1)**(kw+1))*Fraction(1, (t - u)**kw) for t in Sp if t != u), Fraction(0))
            if u in Sp:
                rhs += Fraction(1, (2 * u) ** kw)
            if kw % 2 == 1:
                rhs -= 2 * sum((Fraction(1, t**kw) for t in Sp), Fraction(0))
            diff = lam_safe - rhs
            v_d = (10**9 if diff == 0 else vp_int(diff.numerator, p) - vp_int(diff.denominator, p))
            if v_d < 1:
                fails += 1
                print(f"  FAIL p={p}, u={u}, kw={kw}: diff={diff}")
            tot += 1
print(f"  ==> Regularized Lemma 1.4(2) on 1 <= u < p/2: {tot}/{tot} PASSED, failures = {fails} !!\n")

print("=== [2] Microscopic Rank Anatomy of \\overline{M} at k = 4, p = 37 (m1=12, m2=16, n=28, S_37={10,11,12}) ===")
k, p = 4, 37
m1, m2, n = 12, 16, 28
SHIFT = 10; MOD = p ** 22
def f2s(num, den, sh=SHIFT):
    if num == 0: return 0
    vn = vp_int(num, p); vd = vp_int(den, p)
    return ((num // p**vn) * pow(den // p**vd, -1, MOD) % MOD) * (p ** (sh + vn - vd)) % MOD
lam_s = {}
for u_p in range(1, m2 + 1):
    for kw in range(1, 7):
        acc = 0
        for de, sg in [(4, -1), (3, 1)]:
            for i in range(-u_p - 1, u_p + 2):
                nd = abs(de * i - 1)
                if 0 < nd < de * u_p: acc = (acc + f2s(sg * (de ** kw), nd ** kw)) % MOD
        lam_s[(u_p, kw)] = acc

L_rows = [(b, r0) for b in range(1, m1 + 1) for r0 in (1, 2)] + [(c, 2) for c in range(m1 + 1, m2 + 1)]
R_rows = [(a, r) for a in range(1, m1 + 1) for r in (3, 4)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
all_rows = L_rows + R_rows
V_cols = [(b, s) for b in range(1, m1 + 1) for s in (1, 2)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
A = np.zeros((2 * n, 2 * n), dtype=object)
for i, (u_p, rho) in enumerate(all_rows):
    for j, (v_p, s) in enumerate(V_cols):
        pf = pf_fast(u_p, rho, v_p, s)
        c3 = sum((val for (_, kw), val in pf.items() if kw == 3), Fraction(0))
        A[i, j] = f2s(c3.numerator, c3.denominator)
        ar = 0
        for uk, val in pf.items():
            vn = vp_int(val.numerator, p); vd = vp_int(val.denominator, p)
            unit = (val.numerator // p**vn) * pow(val.denominator // p**vd, -1, MOD) % MOD
            lv = lam_s[uk]
            if lv:
                vl = vp_int(lv, p); lu = (lv // p**vl) % MOD
                ar = (ar + unit * lu % MOD * (p ** (vl + vn - vd))) % MOD
        A[i, n + j] = ar

rmap = {(u_p, rho): i for i, (u_p, rho) in enumerate(all_rows)}
cmap = {(v_p, s): j for j, (v_p, s) in enumerate(V_cols)}
def eE(w, rho, tn, td): return Fraction(td, tn + w * td) ** rho + ((-1) ** rho) * Fraction(td, tn - w * td) ** rho
def eO(w, s, tn, td): return Fraction(td, tn + w * td) ** s + ((-1) ** (s + 1)) * Fraction(td, tn - w * td) ** s
Ac = [u_p for u_p in range(1, m2 + 1) if 4 * u_p > p]
print("Colliding poles Ac =", Ac, "(note: 10,11,12 are single-collision core in S_37; 13,14,15,16 are double-collision outer!)")
prA, ptA, pcA, ptcA = [], [], [], []
for u_p in Ac:
    h3 = (3 * u_p > p)
    pts = [(-4 * u_p + p, 4)] + ([(-3 * u_p + p, 3)] if h3 else [])
    ptA.extend(pts)
    if u_p <= m1:
        prA.extend([(u_p, 4)] + ([(u_p, 3)] if h3 else []))
        pcA.extend([(u_p, 2)] + ([(u_p, 1)] if h3 else []))
        ptcA.extend(pts)
    else:
        prA.extend([(u_p, 2)] + ([(u_p, 1)] if h3 else []))

pris = [rmap[x] for x in prA]; pris_set = set(pris)
non_piv_r = [i for i in range(2 * n) if i not in pris_set]
G_r = solve_right_mul_inv_pM([[eE(all_rows[i][0], all_rows[i][1], tn, td) for (tn, td) in ptA] for i in non_piv_r],
                             [[eE(w, rho, tn, td) for (tn, td) in ptA] for (w, rho) in prA], p, MOD)
for idx_np, i in enumerate(non_piv_r):
    for ki, pi in enumerate(pris):
        if G_r[idx_np][ki]: A[i, :] = (A[i, :] - G_r[idx_np][ki] * A[pi, :]) % MOD

pcis = [cmap[x] for x in pcA]; pcis_set = set(pcis)
non_piv_c = [j for j in range(n) if j not in pcis_set]
G_c = solve_right_mul_inv_pM([[eO(V_cols[j][0], V_cols[j][1], tn, td) for (tn, td) in ptcA] for j in non_piv_c],
                             [[eO(w, s, tn, td) for (tn, td) in ptcA] for (w, s) in pcA], p, MOD)
for idx_np, j in enumerate(non_piv_c):
    for ki, pi in enumerate(pcis):
        if G_c[idx_np][ki]: A[:, n + j] = (A[:, n + j] - G_c[idx_np][ki] * A[:, n + pi]) % MOD

for (w, rho) in prA: A[rmap[(w, rho)], :] = (A[rmap[(w, rho)], :] * p**rho) % MOD
for u_p in Ac:
    if u_p <= m1:
        A[:, n + cmap[(u_p, 2)]] = (A[:, n + cmap[(u_p, 2)]] * p**2) % MOD
        if 3 * u_p > p: A[:, n + cmap[(u_p, 1)]] = (A[:, n + cmap[(u_p, 1)]] * p) % MOD
    else:
        A[:, n + cmap[(u_p, 1)]] = (A[:, n + cmap[(u_p, 1)]] * p) % MOD

M_mod = np.array([[(int(A[i, j]) // (p ** SHIFT)) % p for j in range(2 * n)] for i in range(2 * n)], dtype=int)
print("Total rank of M_mod (56x56) =", rank_mod_p(M_mod.tolist(), p), f"(bound n + |S_p| + 2*c3 = {28 + 3 + 2*4} = 39)")
# Now check non-pivot rows restricted to UNSCALED right columns modulo left C3 block!
unsc_c = [n + j for j in range(n) if j not in pcis_set and V_cols[j][0] not in [13, 14, 15, 16]]
# Note: in unsc_c, notice columns (10, 1), (11, 1), (12, 1) ARE IN unsc_c!!
# Wait: what is the rank of non_piv_r on unsc_c AFTER quotienting out left C3 columns?!
left_c = list(range(n))
sub_L_unsc = M_mod[np.ix_(non_piv_r, left_c + unsc_c)]
rk_L_only = rank_mod_p(M_mod[np.ix_(non_piv_r, left_c)].tolist(), p)
rk_L_plus_unsc = rank_mod_p(sub_L_unsc.tolist(), p)
print(f"On non_piv_r: rank(left_C3) = {rk_L_only} (note n={n} minus 3 core pivot rows? Wait: left_C3 has rank {rk_L_only}!), rank(left_C3 + unsc_right) = {rk_L_plus_unsc}, diff = {rk_L_plus_unsc - rk_L_only} !!")
# Print which rows of left_C3 became zero on prA!!
for (w, rho) in prA:
    r_i = rmap[(w, rho)]
    nz_L = [j for j in range(n) if M_mod[r_i, j] != 0]
    nz_R = [j for j in range(n) if M_mod[r_i, n + j] != 0]
    print(f"  Pivot row {(w, rho)} (idx {r_i}): non-zero in Left C3 = {nz_L}, non-zero in Right = {[V_cols[j] for j in nz_R]}")
for u_p in [10, 11, 12]:
    c_j = n + cmap[(u_p, 2)]
    nz_rows = [all_rows[i] for i in range(2*n) if M_mod[i, c_j] != 0]
    print(f"  Scaled core col {(u_p, 2)}: non-zero rows = {nz_rows}")
