"""
0.3秒精确定位: 在 task-55 的显式整化矩阵 \overline{M} = \tilde{M}^{(p)} mod p 中,
为什么真实 1-step corank 恒等于 n_A - |S_p| - 2*c_{A,3} (积分净盈余 +0.0846 > 0!),
比 trivial 3-line bound (n_A - |S_p| - 2*c_{A,3} - min(2*m1_A, n_B), 净盈余 -0.0232) 整整高出 +min(2*m1_A, n_B) (+0.1132)!!
我们只需在缩减后的方阵 \overline{N} = [[K_{A,A}^{mix_trunc}, M_{C3,(A,B)}^(raw), 0], [X_{B,A}, M_{C3,(B,B)}, \Lambda_{B,B}]] 上
检查左边那一块列 [K_{A,A}^{mix_trunc}; X_{B,A}] 的秩为什么 <= |S_p| + 2*c_{A,3} !!
"""
import numpy as np
from fractions import Fraction

def vp_int(x, p):
    if x == 0: return 999
    v = 0; x = abs(x)
    while x % p == 0: x //= p; v += 1
    return v

def pf_fast(a, r, b, s):
    res = {}
    if a == b:
        res[(a, r + s)] = Fraction(1, 1)
        two_a = 2 * a
        for k in range(1, max(r, s) + 1):
            val = Fraction(0, 1)
            if k <= r: val -= Fraction(math.comb(r + s - k - 1, r - k), two_a ** (r + s - k))
            if k <= s: val += Fraction(math.comb(r + s - k - 1, s - k), two_a ** (r + s - k))
            if val != 0: res[(a, k)] = res.get((a, k), Fraction(0, 1)) + val
    else:
        ba = b - a; ab_sum = a + b
        for k in range(1, r + 1):
            j = r - k
            v = Fraction(math.comb(s + j - 1, j) * ((-1) ** j), ba ** (s + j)) - Fraction(math.comb(s + j - 1, j), ab_sum ** (s + j))
            if v != 0: res[(a, k)] = v
        ab = a - b
        for k in range(1, s + 1):
            j = s - k
            v = Fraction(math.comb(r + j - 1, j) * ((-1) ** j), ab ** (r + j)) + Fraction(math.comb(r + j - 1, j), ab_sum ** (r + j))
            if v != 0: res[(b, k)] = v
    return res

import math, sympy as sp

def rank_mod_p(mat, p):
    if not mat or not mat[0]: return 0
    A = [r[:] for r in mat]; nr, nc = len(A), len(A[0]); r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if A[i][c] % p != 0), -1)
        if piv == -1: continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c] % p, -1, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(r + 1, nr):
            f = A[i][c] % p
            if f: A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(nc)]
        r += 1
    return r

# Test at k = 4 (m1=12, m2=16, n=28) for Zone III primes p = 19, 23, 29, 31!
m1, m2, n = 12, 16, 28
for p in [19, 23, 29, 31]:
    SHIFT = 10; MOD = p ** 20
    def f2s(num, den, sh=SHIFT):
        if num == 0: return 0
        vn = vp_int(num, p); vd = vp_int(den, p)
        return ((num // p**vn) * pow(den // p**vd, -1, MOD) % MOD) * (p ** (sh + vn - vd)) % MOD
    lam_s = {}
    for u in range(1, m2 + 1):
        for kw in range(1, 7):
            acc = 0
            for de, sg in [(4, -1), (3, 1)]:
                for i in range(-u - 1, u + 2):
                    nd = abs(de * i - 1)
                    if 0 < nd < de * u: acc = (acc + f2s(sg * (de ** kw), nd ** kw)) % MOD
            lam_s[(u, kw)] = acc
    L_rows = [(b, r0) for b in range(1, m1 + 1) for r0 in (1, 2)] + [(c, 2) for c in range(m1 + 1, m2 + 1)]
    R_rows = [(a, r) for a in range(1, m1 + 1) for r in (3, 4)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    all_rows = L_rows + R_rows
    V_cols = [(b, s) for b in range(1, m1 + 1) for s in (1, 2)] + [(c, 1) for c in range(m1 + 1, m2 + 1)]
    A = np.zeros((2 * n, 2 * n), dtype=object)
    h5 = sum(pow(t, -5, p) for t in range(1, p) if p / 4 < t < p / 3) % p
    for i, (u, rho) in enumerate(all_rows):
        for j, (v, s) in enumerate(V_cols):
            pf = pf_fast(u, rho, v, s)
            c3 = sum((val for (_, kw), val in pf.items() if kw == 3), Fraction(0))
            A[i, j] = f2s(c3.numerator, c3.denominator)
            ar = 0
            for uk, val in pf.items():
                vn = vp_int(val.numerator, p); vd = vp_int(val.denominator, p)
                unit = (val.numerator // p**vn) * pow(val.denominator // p**vd, -1, MOD) % MOD
                lv = lam_s[uk]
                if lv == 0: continue
                vl = vp_int(lv, p); lu = (lv // p**vl) % MOD
                ar = (ar + unit * lu % MOD * (p ** (vl + vn - vd))) % MOD
            if rho + s >= 5:
                c5 = sum((val for (_, kw), val in pf.items() if kw == 5), Fraction(0))
                if c5: ar = (ar + f2s(2 * h5 * c5.numerator, c5.denominator)) % MOD
            A[i, n + j] = ar
    rmap = {(u, rho): i for i, (u, rho) in enumerate(all_rows)}
    cmap = {(v, s): j for j, (v, s) in enumerate(V_cols)}
    def eE(w, rho, tn, td): return Fraction(td, tn + w*td)**rho + ((-1)**rho)*Fraction(td, tn - w*td)**rho
    def eO(w, s, tn, td): return Fraction(td, tn + w*td)**s + ((-1)**(s+1))*Fraction(td, tn - w*td)**s
    Ac = [u for u in range(1, min(m2 + 1, p - m2)) if 4 * u > p]
    prA, ptA, pcA, ptcA = [], [], [], []
    for u in Ac:
        h3 = (3 * u > p); pts = [(-4*u+p, 4)] + ([(-3*u+p, 3)] if h3 else []); ptA.extend(pts)
        if u <= m1: prA.extend([(u, 4)] + ([(u, 3)] if h3 else [])); pcA.extend([(u, 2)] + ([(u, 1)] if h3 else [])); ptcA.extend(pts)
        else: prA.extend([(u, 2)] + ([(u, 1)] if h3 else []))
    if prA:
        Einv = sp.Matrix([[eE(w, rho, tn, td) for (tn, td) in ptA] for (w, rho) in prA]).inv()
        pris = [rmap[x] for x in prA]
        for i, (w, rho) in enumerate(all_rows):
            if i in pris: continue
            gs = sp.Matrix([[eE(w, rho, tn, td) for (tn, td) in ptA]]) * Einv
            for ki, pi in enumerate(pris):
                g = gs[0, ki]
                if g: gm = f2s(int(g.p), int(g.q), 0); A[i, :] = (A[i, :] - gm * A[pi, :]) % MOD
    if pcA:
        Oinv = sp.Matrix([[eO(w, s, tn, td) for (tn, td) in ptcA] for (w, s) in pcA]).inv()
        pcis = [cmap[x] for x in pcA]
        for j, (w, s) in enumerate(V_cols):
            if j in pcis: continue
            gs = sp.Matrix([[eO(w, s, tn, td) for (tn, td) in ptcA]]) * Oinv
            for ki, pi in enumerate(pcis):
                g = gs[0, ki]
                if g: gm = f2s(int(g.p), int(g.q), 0); A[:, n+j] = (A[:, n+j] - gm * A[:, n+pi]) % MOD
    for (w, rho) in prA: A[rmap[(w, rho)], :] = (A[rmap[(w, rho)], :] * p**rho) % MOD
    for u in Ac:
        if u <= m1:
            A[:, n+cmap[(u,2)]] = (A[:, n+cmap[(u,2)]] * p**2) % MOD
            if 3*u > p: A[:, n+cmap[(u,1)]] = (A[:, n+cmap[(u,1)]] * p) % MOD
        else: A[:, n+cmap[(u,1)]] = (A[:, n+cmap[(u,1)]] * p) % MOD

    Bp = list(range(max(1, p - m2), m2 + 1))
    for u in Bp:
        for rho in ((1,2,3,4) if u <= m1 else (1,2)):
            if rho > 1: A[rmap[(u, rho)], :] = (A[rmap[(u, rho)], :] * p**(rho-1)) % MOD
        for s in ((1,2) if u <= m1 else (1,)):
            A[:, n+cmap[(u, s)]] = (A[:, n+cmap[(u, s)]] * p**(s+1)) % MOD
    # 1 shared pivot row per paired bucket {u1, p-u1} in B!
    for u2 in range(p // 2 + 1, m2 + 1):
        u1 = p - u2
        # Both u1 (if >= 1) and u2 are in Bp!
        pair_rows = []
        for u, sgn_o in ([(u1, 1), (u2, -1)] if u1 >= 1 else [(u2, -1)]):
            if 4 * u < p: continue
            for rho in ([1,2,3,4] if u <= m1 else [1,2]):
                mu = (lam_s[(u, rho)] // (p ** (SHIFT - rho))) % p
                if mu != 0:
                    # Wait: O_{b,s}(-u2) ≡ - O_{b,s}(-u1) mod p! Check sign of (-1)^{s+1} O_{b,s}(-u)!
                    pair_rows.append((rmap[(u, rho)], (sgn_o * mu) % p))
        if pair_rows:
            ip, mp = pair_rows[-1]
            invm = pow(mp, -1, p)
            for ic, mc in pair_rows[:-1]:
                mult = (mc * invm) % p
                A[ic, :] = (A[ic, :] - mult * A[ip, :]) % MOD
            A[ip, :] = (A[ip, :] * p) % MOD

    # Check integrality of 1-shared-pivot!
    min_v = min((vp_int(int(A[i,j]), p) - SHIFT for i in range(2*n) for j in range(2*n) if A[i,j]%MOD != 0), default=0)
    M_bar = np.array([[(int(A[i,j]) // p**SHIFT) % p for j in range(2*n)] for i in range(2*n)], dtype=int)
    Sp = (p - 1)//3 - p//4
    c1A = [j for j, (v, _) in enumerate(V_cols) if v < p - m2]
    c2A = [n + j for j in c1A]
    rA_L = [i for i in range(n) if all_rows[i][0] < p - m2]
    rA_R = [i for i in range(n, 2*n) if all_rows[i][0] < p - m2]
    rB   = [i for i in range(2*n) if all_rows[i][0] >= p - m2]
    # Check rank of Left column block after eliminating J_{3,A}!
    # Note J_{3,A} is M_bar[rA_L, c1A]!
    J3A_inv = np.linalg.inv(M_bar[np.ix_(rA_L, c1A)]).astype(int) % p  # permutation matrix! J3A^-1 = J3A!
    K_AA_trunc = (M_bar[np.ix_(rA_R, c2A)] - M_bar[np.ix_(rA_R, c1A)] @ J3A_inv @ M_bar[np.ix_(rA_L, c2A)]) % p
    X_BA = M_bar[np.ix_(rB, c2A)]
    rk_top = rank_mod_p(K_AA_trunc.tolist(), p)
    rk_stack = rank_mod_p(np.vstack([K_AA_trunc, X_BA]).tolist(), p)
    rk_tot = rank_mod_p(M_bar.tolist(), p)
    cA3 = sum(1 for u in Ac if 3*u > p)
    print(f"p={p:2d}: min_vp={min_v} (INTEGRAL={min_v>=0}) | |Sp|={Sp}, cA3={cA3}, n_A={len(c1A)}, n_B={n-len(c1A)} | rk(K_AA_trunc)={rk_top}, rk([K_AA; X_BA])={rk_stack} | tot_rk={rk_tot}, corank={2*n - rk_tot}")
