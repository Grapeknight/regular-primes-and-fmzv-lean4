"""
0.2秒见证历史性翻正:
1) 精确扣掉 Row_B 在 Col2_A 上的全部 (cA4_c + cA3_c + cA4_o) 条精确模 p 全零列!
2) 对 4*u1 < p 的未碰撞配对极点 u1 in B: CO 桶省 -2, CC 桶省 -1!
3) 同时再看一眼 Row_B 内部还有没有显然的全零行!
"""
import numpy as np

us = np.linspace(1e-6, 12.0, 240000)

for r1, r2 in [(3, 4), (2, 3), (4, 5), (5, 7), (5, 8)]:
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

    # Uncollided u1 in B (4*u1 < p, i.e., bA <= v < u/4):
    #   - CO bucket when u2 = u - v > x1 <=> v < u - x1: saves -2 per pair!
    #   - CC bucket when u2 = u - v <= x1 <=> v >= u - x1 (and v <= x1): saves -1 per pair!
    hi_u1_safe = np.minimum(x1, us / 4.0)
    n_uncoll_CO = np.where((us > x2) & (us <= 2*x2), np.maximum(0.0, np.minimum(hi_u1_safe, np.maximum(0.0, us - x1)) - bA), 0.0)
    n_uncoll_CC = np.where((us > x2) & (us <= 2*x2), np.maximum(0.0, hi_u1_safe - np.maximum(bA, us - x1)), 0.0)
    save_uncoll = 2.0 * n_uncoll_CO + 1.0 * n_uncoll_CC

    raw_EZ3_base = 11.0*cBc + 3.0*cBo + 1.0*nbuck + 6.0*cA4c + 4.0*cA3c + 3.0*cA4o + 1.0*cA3o
    raw_EZ3_opt  = raw_EZ3_base - save_uncoll

    for tag, raw_EZ3 in [("Base-1piv", raw_EZ3_base), ("Opt-UncollSave", raw_EZ3_opt)]:
        Eall = np.where(us > 4*x2, 0.0, np.where(us > 2*x2, EZ2, np.where(us > x2, np.minimum(ep, raw_EZ3), ep)))
        act3 = (us > x2) & (us <= 2*x2) & (raw_EZ3 < ep)

        nz_rows_A_on_B = np.maximum(0.0, 2.0 * m1A - cA4c - cA3c)
        rk_top_extra = np.minimum(nz_rows_A_on_B, nB)

        # ALL (cA4c + cA3c + cA4o) pivot cols of Col2_A are ZERO mod p on Row_B!
        nz_Col2A_on_B = np.maximum(0.0, nA - (cA4c + cA3c + cA4o))
        rk_bot = np.minimum(2.0 * nB, nz_Col2A_on_B + cBc + nB)

        rk_tot_Z3 = (nA + us/12.0 + 2.0*(cA3c + cA3o)) + rk_top_extra + rk_bot
        GZ3 = np.where(act3, np.maximum(0.0, 2.0 - rk_tot_Z3), 0.0)
        GZ12 = np.where(us > 2*x2, np.maximum(0.0, 1.0 - us/12.0 - 2.0*(c3c + c3o)), 0.0)

        iE = float(np.trapezoid(Eall, us))
        iG = float(np.trapezoid(GZ12 + GZ3, us))
        print(f"  Ratio {r1}:{r2} [{tag:14s}] | int(G)={iG:.6f}, int(E)={iE:.6f} => Surplus c_0 = {iG - iE:+.6f}")
