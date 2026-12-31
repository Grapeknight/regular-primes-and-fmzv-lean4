"""
0.2秒检验 OO 桶 4行->2秩 (一阶行落入 W_A 贡献 0 + 二阶行偶导数 O'_{b,s}(-c2) ≡ +O'_{b,s}(-c1) 共线贡献 1 + 主元行贡献 1 = 2秩!) 后的竖切+横切净盈余 c_0!!
甚至对 CO 桶和 CC 桶也一样:
在任意双极点桶 {u1, u2} (u1 + u2 = p) 中, 选 (u2, 1) 一阶行作为 Step 3 的唯一主元行 (因为 u2 > p/2 => mu_p(u2, 1) in {-1, +1/2, -5/6} 对一切 p > 5 恒非零!! Wait: check if (u2, 1) in CC/CO bucket has C1_B or C2_B issues when subtracted from other rows!):
  - Check (u2, 1) in CC bucket (u2 <= m1): in L_B, Row (u2, 1) has a '1' in Col1_B(u2, 2)! Subtracting O(1)*Row(u2, 1) from other rows in B keeps Col1_B O(1) (100% integral since col1_wt(B)=0!), and on Col2_B Row(u2, 1) has p^{-(1+s)} * p^{s+1} = O(1) (100% integral!)! Then scaling Row(u2, 1) by p^1 makes Row(u2, 1) ZERO mod p on Col1_B AND Col2_B!!
  - AND after subtracting mult*Row(u2, 1) from Row(u1, 1), Row(u1, 1) on [Col1_A, Col2_A] has ZERO poles and ZERO C_3, C_5 => lies 100% in W_A (adds 0 rank on [Col1_A, Col2_A]!!)!!
  - AND Row(u1, 2) and Row(u2, 2) on [Col1_A, Col2_A] are BOTH proportional to the EVEN derivative vector ((-1)^{s+1} O'_{b,s}(-u1)) => collinear (jointly add <= 1 rank instead of 2!!)!!
"""
import numpy as np

us = np.linspace(1e-6, 12.0, 240000)

for r1, r2 in [(3, 4), (5, 7), (2, 3), (4, 5)]:
    nu = r1 + r2; x1, x2 = r1 / nu, r2 / nu
    ep = (10 * r1 + 2 * (r2 - r1)) / nu

    c4c = np.maximum(0.0, x1 - us/4); c4o = np.maximum(0.0, x2 - np.maximum(x1, us/4))
    c3c = np.maximum(0.0, x1 - us/3); c3o = np.maximum(0.0, x2 - np.maximum(x1, us/3))
    EZ2 = 6*c4c + 4*c3c + 3*c4o + 1*c3o

    bA = np.maximum(0.0, us - x2)
    m1A = np.minimum(x1, bA); m2A = np.maximum(0.0, bA - x1); nA = 2.0*m1A + m2A
    cBc = np.maximum(0.0, x1 - bA); cBo = np.maximum(0.0, x2 - np.maximum(x1, bA))
    nbuck = np.maximum(0.0, x2 - us / 2.0)  # number of paired buckets {u1, u2} in B (note: when p is odd, every pole in B=[p-m2, m2] is paired!)
    nB = 2.0*cBc + cBo

    cA4c = np.maximum(0.0, m1A - us/4); cA4o = np.maximum(0.0, bA - np.maximum(x1, us/4))
    cA3c = np.maximum(0.0, m1A - us/3); cA3o = np.maximum(0.0, bA - np.maximum(x1, us/3))

    hi_u1_safe = np.minimum(x1, us / 4.0)
    n_uncoll_CO = np.where((us > x2) & (us <= 2*x2), np.maximum(0.0, np.minimum(hi_u1_safe, np.maximum(0.0, us - x1)) - bA), 0.0)
    n_uncoll_CC = np.where((us > x2) & (us <= 2*x2), np.maximum(0.0, hi_u1_safe - np.maximum(bA, us - x1)), 0.0)
    save_uncoll = 2.0 * n_uncoll_CO + 1.0 * n_uncoll_CC

    E_FA = 11.0*cBc + 3.0*cBo + 1.0*nbuck + 6.0*cA4c + 4.0*cA3c + 3.0*cA4o + 1.0*cA3o - save_uncoll

    nz_rows_A_on_B = np.maximum(0.0, 2.0 * m1A - cA4c - cA3c)
    nz_Col2A_on_B  = np.maximum(0.0, nA - (cA4c + cA3c + cA4o))
    rk_horiz = (nA + us/12.0 + 2.0*(cA3c + cA3o)) + np.minimum(nz_rows_A_on_B, nB) + np.minimum(2.0 * nB, nz_Col2A_on_B + cBc + nB)

    # Vertical cut with (u2, 1) as pivot row of each paired bucket {u1, u2} in B:
    # In EVERY paired bucket {u1, u2} (total `nbuck` buckets, spanning all 2*nB rows of Row_B):
    #   - Row (u1, 1) mod p on [Col1_A, Col2_A] lies in W_A -> saves 1 row per bucket (`-nbuck`)!
    #   - Row (u1, 2) and Row (u2, 2) on [Col1_A, Col2_A] are collinear (or if 4*u1 < p, Row(u1, 2) is in W_A/0) -> saves 1 MORE row per bucket (`-nbuck`)!
    #   Total extra rank of Row_B outside W_A on [Col1_A, Col2_A] is at most: 2*nB - 2*nbuck = 2*cBc (ZERO for all OO buckets, 2 for CO, 4 for CC!!)!!
    extra_RowB_outside_WA = np.maximum(0.0, 2.0 * nB - 2.0 * nbuck)
    rk_vert = 2.0 * nB + (nA + us/12.0 + 2.0*(cA3c + cA3o)) + np.minimum(extra_RowB_outside_WA, nz_Col2A_on_B)

    G_comb = np.where((us > x2) & (us <= 2*x2) & (E_FA < ep), np.maximum(0.0, 2.0 - np.minimum(rk_horiz, rk_vert)), 0.0)
    Eall = np.where(us > 4*x2, 0.0, np.where(us > 2*x2, EZ2, np.where(us > x2, np.minimum(ep, E_FA), ep)))
    GZ12 = np.where(us > 2*x2, np.maximum(0.0, 1.0 - us/12.0 - 2.0*(c3c + c3o)), 0.0)

    iE = float(np.trapezoid(Eall, us))
    iG = float(np.trapezoid(GZ12 + G_comb, us))
    print(f"Ratio {r1}:{r2} | int(G)={iG:.6f}, int(E)={iE:.6f} => Surplus c_0 = {iG - iE:+.6f}")
