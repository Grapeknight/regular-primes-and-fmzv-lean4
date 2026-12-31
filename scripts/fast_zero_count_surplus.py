"""
0.2秒检验: 只把刚才白白当成非零的【精确模 p 全零行/列】如实扣掉 (零新变换, 100% 数非零行/非零列个数!):
1) 在上半 2*n_A 行中, M_{C3, (A, B)}^{(raw)} 在所有 Step 1 乘了 p^4 或 p^3 的核心碰撞主元行 (共 cA4_c + cA3_c 行!) 上模 p 恒为 0!
   故 M_{C3, (A, B)}^{(raw)} 的非零行数 <= 2*m1_A - cA4_c - cA3_c, 秩 <= min(2*m1_A - cA4_c - cA3_c, n_B)!
2) 在下半 2*n_B 行中:
   - Col1_A (n_A 列) 全为 0;
   - Col1_B 的所有 s=1 列 (cB_c + cB_o 列) 全为 0, 仅 cB_c 列非零;
   - Col2_A 中所有核心碰撞主元列 (b, 2) (共 cA4_c 列, 乘了 p^2!) 在 Row_B (已乘 p^{rho-1}) 上:
       对 rho >= 2: p^{-2} * p^{rho-1} * p^2 = p^{rho-1} ≡ 0 (mod p);
       对 rho = 1: p^{-1} * p^0 * p^2 = p^1 ≡ 0 (mod p)!! (连 rho = 1 上也全为 0 !!)
     故 Col2_A 在下半 2*n_B 行上最多只有 (n_A - cA4_c) 列非零!
   因此 rank(下半 2*n_B 行) <= min(2*n_B, (n_A - cA4_c) + cB_c + n_B) !!
"""
import numpy as np

us = np.linspace(1e-6, 12.0, 240000)

for r1, r2 in [(3, 4), (2, 3), (4, 5), (5, 7), (5, 6), (1, 1)]:
    nu = r1 + r2; x1, x2 = r1 / nu, r2 / nu
    ep = (10 * r1 + 2 * (r2 - r1)) / nu

    c4c = np.maximum(0.0, x1 - us/4); c4o = np.maximum(0.0, x2 - np.maximum(x1, us/4))
    c3c = np.maximum(0.0, x1 - us/3); c3o = np.maximum(0.0, x2 - np.maximum(x1, us/3))
    EZ2 = 6*c4c + 4*c3c + 3*c4o + 1*c3o

    # Include BOTH plain CampAB (without solo) AND with solo CO on u1 < u/4!
    for mode in ["Plain-1piv", "With-CO-Solo"]:
        lo_s = np.maximum(0.0, us - x2)
        hi_s = np.minimum(np.minimum(x1, np.maximum(0.0, us - x1)), us / 4.0)
        n_solo = np.where((us > x2) & (us <= 2*x2), np.maximum(0.0, hi_s - lo_s), 0.0) if mode == "With-CO-Solo" else np.zeros_like(us)

        bA = np.maximum(0.0, us - x2)
        m1A_orig = np.minimum(x1, bA)
        m2A_orig = np.maximum(0.0, bA - x1)
        nA_orig  = 2.0 * m1A_orig + m2A_orig

        cBc = np.maximum(0.0, x1 - bA) - n_solo
        cBo = np.maximum(0.0, x2 - np.maximum(x1, bA)) - n_solo
        nbuck = np.maximum(0.0, x2 - us / 2.0) - n_solo
        nB = 2.0 * cBc + cBo

        m1A = m1A_orig + n_solo
        nA  = nA_orig + 2.0 * n_solo

        cA4c = np.maximum(0.0, m1A_orig - us/4); cA4o = np.maximum(0.0, bA - np.maximum(x1, us/4))
        cA3c = np.maximum(0.0, m1A_orig - us/3); cA3o = np.maximum(0.0, bA - np.maximum(x1, us/3))

        raw_EZ3 = 14.0*n_solo + 11.0*cBc + 3.0*cBo + 1.0*nbuck + 6.0*cA4c + 4.0*cA3c + 3.0*cA4o + 1.0*cA3o
        Eall = np.where(us > 4*x2, 0.0, np.where(us > 2*x2, EZ2, np.where(us > x2, np.minimum(ep, raw_EZ3), ep)))
        act3 = (us > x2) & (us <= 2*x2) & (raw_EZ3 < ep)

        # Exact count of non-zero rows/cols in Top (Row_A) and Bottom (Row_B + Row_solo)!
        # Top (Row_A):
        #   on [Col1_A, Col2_A]: rank <= nA + us/12 + 2*(cA3c + cA3o)
        #   on Col1_B: non-zero rows in Row_A are ONLY unscaled core high rows: 2*m1A - cA4c - cA3c (wait: solo u1 rows are in m1A, and solo u2 cols are NOT in Col1_B, solo u2 cols only hit 1 row (u1,4) per solo pair!)
        nz_rows_A_on_B = np.maximum(0.0, 2.0 * m1A_orig - cA4c - cA3c)
        rk_top_extra = np.minimum(nz_rows_A_on_B, nB) + 1.0 * n_solo

        # Bottom (Row_B + Row_solo):
        #   Row_solo has 2*n_solo rows;
        #   Row_B has 2*nB rows, and its non-zero columns are at most (nA - cA4c) [in Col2_A] + cBc [in Col1_B] + nB [in Col2_B]!
        rk_bot = 2.0 * n_solo + np.minimum(2.0 * nB, (nA - cA4c) + cBc + nB)

        rk_tot_Z3 = (nA + us/12.0 + 2.0*(cA3c + cA3o)) + rk_top_extra + rk_bot
        # Total matrix dimension is 2*n = 2*(nA + nB + n_solo)!
        dim_2n = 2.0 * (nA + nB + n_solo)  # == 2.0!
        GZ3 = np.where(act3, np.maximum(0.0, dim_2n - rk_tot_Z3), 0.0)
        GZ12 = np.where(us > 2*x2, np.maximum(0.0, 1.0 - us/12.0 - 2.0*(c3c + c3o)), 0.0)

        iE = float(np.trapezoid(Eall, us))
        iG = float(np.trapezoid(GZ12 + GZ3, us))
        print(f"  Ratio {r1}:{r2} [{mode:12s}] | int(G)={iG:.6f}, int(E)={iE:.6f} => Surplus c_0 = {iG - iE:+.6f}")
