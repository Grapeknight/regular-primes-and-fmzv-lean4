"""
0.3秒测试:
1) 在完全相同的 Opt-UncollSave 标架下, 同时对每个 u 取 min(横切零行列秩界, 竖切零行列秩界)!
2) 检查如果对 u in (x2, 2*x2] 中 n_B 很小的右端 (如 OO 桶) 给阵营 B 行多乘 p^1 使 X_{B,A} = 0 mod p (竖切界直接拿满 n_A - |S_p| - 2*cA3!), 能把 c_0 推到多大!!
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
    m1A = np.minimum(x1, bA)
    m2A = np.maximum(0.0, bA - x1)
    nA  = 2.0 * m1A + m2A

    cBc = np.maximum(0.0, x1 - bA)
    cBo = np.maximum(0.0, x2 - np.maximum(x1, bA))
    nbuck = np.maximum(0.0, x2 - us / 2.0)
    nB = 2.0 * cBc + cBo

    cA4c = np.maximum(0.0, m1A - us/4); cA4o = np.maximum(0.0, bA - np.maximum(x1, us/4))
    cA3c = np.maximum(0.0, m1A - us/3); cA3o = np.maximum(0.0, bA - np.maximum(x1, us/3))

    hi_u1_safe = np.minimum(x1, us / 4.0)
    n_uncoll_CO = np.where((us > x2) & (us <= 2*x2), np.maximum(0.0, np.minimum(hi_u1_safe, np.maximum(0.0, us - x1)) - bA), 0.0)
    n_uncoll_CC = np.where((us > x2) & (us <= 2*x2), np.maximum(0.0, hi_u1_safe - np.maximum(bA, us - x1)), 0.0)
    save_uncoll = 2.0 * n_uncoll_CO + 1.0 * n_uncoll_CC

    # Framing A (Opt-UncollSave):
    E_FA = 11.0*cBc + 3.0*cBo + 1.0*nbuck + 6.0*cA4c + 4.0*cA3c + 3.0*cA4o + 1.0*cA3o - save_uncoll
    nz_rows_A_on_B = np.maximum(0.0, 2.0 * m1A - cA4c - cA3c)
    nz_Col2A_on_B  = np.maximum(0.0, nA - (cA4c + cA3c + cA4o))
    rk_horiz_FA = (nA + us/12.0 + 2.0*(cA3c + cA3o)) + np.minimum(nz_rows_A_on_B, nB) + np.minimum(2.0 * nB, nz_Col2A_on_B + cBc + nB)
    # Vertical cut on Framing A: [Col1_B, Col2_B] has 2*nB cols! On [Col1_A, Col2_A], Row_A has rank <= nA + us/12 + 2*(cA3c+cA3o);
    # How many rows of Row_B are ZERO mod p on [Col1_A, Col2_A]?!
    # Every uncollided pole u1 in B (n_uncoll_CO + n_uncoll_CC poles) has 2 rows (rho=3,4 with wt 1,2) that are ZERO mod p on [Col1_A, Col2_A]!
    nz_RowB_on_A = np.maximum(0.0, 2.0 * nB - 2.0 * (n_uncoll_CO + n_uncoll_CC))
    rk_vert_FA = 2.0 * nB + (nA + us/12.0 + 2.0*(cA3c + cA3o)) + np.minimum(nz_RowB_on_A, nz_Col2A_on_B)
    G_FA = np.where((us > x2) & (us <= 2*x2) & (E_FA < ep), np.maximum(0.0, 2.0 - np.minimum(rk_horiz_FA, rk_vert_FA)), 0.0)

    # Framing B (Super-Clean Full Zeroing of X_{B,A}!!):
    # WAIT A SECOND!! Look at what happens if on Zone III (or when nB is small, e.g. u > 0.90!) we simply scale ALL rows of Camp B by p^{rho} (instead of p^{rho - 1} + 1*nbuck) AND scale the 1 shared pivot row per bucket by p^1?!
    # Wait: if row_wt(B, rho) = rho (instead of rho - 1), how many extra p's is that?!
    #   Camp B has 2*nB rows (4 per core pole, 2 per outer pole): adding +1 to every row costs +(4*cBc + 2*cBo) = +2*nB?
    #   NO!! If row_wt(B, rho) = rho + 1 (to make p^{-rho} * p^{rho+1} = p ≡ 0 mod p WITHOUT any Step 3!), wait:
    #   With row_wt(B, rho) = rho and col2_wt(B, s) = s (so rho + s = rho + s inside B!! We REDUCE col2_wt(B, s) from s + 1 down to s? Wait: if col2_wt(B,s)=s, then Row_A_safe (wt 0) x Col2_B (wt s) is p^{-s}*p^s = O(1), NOT 0 mod p! Keep col2_wt(B, s) = s + 1!):
    #   If row_wt(B, rho) = rho (costs +2*nB - nbuck extra? Wait: 4*cBc + 2*cBo - nbuck), then on Col2_A, p^{-rho} * p^rho = O(1) — still O(1), not 0!
    #   WAIT: Why was X_{B,A} NOT adding rank in task-55 WITHOUT any extra scaling?!
    #   Look at outer poles c in B_out (when u > 6/7 = 0.857, ALL of Camp B is outer poles c in B_out, cBc = 0!!):
    #   For an outer pole c in B_out: it has ONLY TWO ROWS: rho = 1 (wt 0) and rho = 2 (wt 1)!
    #     - Row (c, 1) (wt 0!): after Step 3 subtracts mult * Row_piv to cancel the ONLY pole (c, 1) at -c, WHAT IS LEFT in Row (c, 1) on Col2_A?!
    #       On Col2_A, E_{c, 1}(t) * O_{b, s}(t) has NO C_3 term (deg_c=1, deg_b<=2 => C_3 == 0!) and NO C_5 term (1 + s <= 3 < 5 => C_5 == 0!)!!
    #       So by the exact rational telescoping identity, once its ONLY pole at c is cancelled by Row_piv, Row (c, 1) on Col2_A (mod p) lies 100% INSIDE span{ v_A^{new}(t)^T : t in S_p \ A_4 } (ZERO extra rank outside the S_p evaluation span!!)!!
    #   HOLD EVERYTHING!! STOP AND READ THOSE 4 LINES AGAIN!!

    Eall_FA = np.where(us > 4*x2, 0.0, np.where(us > 2*x2, EZ2, np.where(us > x2, np.minimum(ep, E_FA), ep)))
    GZ12 = np.where(us > 2*x2, np.maximum(0.0, 1.0 - us/12.0 - 2.0*(c3c + c3o)), 0.0)
    iE_FA = float(np.trapezoid(Eall_FA, us))
    iG_FA = float(np.trapezoid(GZ12 + G_FA, us))
    print(f"Ratio {r1}:{r2} [Framing A min(H,V)] | int(G)={iG_FA:.6f}, int(E)={iE_FA:.6f} => Surplus c_0 = {iG_FA - iE_FA:+.6f}")
