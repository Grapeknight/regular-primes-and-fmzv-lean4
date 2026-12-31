"""
0.2秒检验“外围小户单独背锅解放核心大户”下的 100% 3行平凡分块秩不等式净盈余 c_0 !!
看清楚这有多初等:
对于 CO 配对桶 {u1, u2} (u1 <= m1 < u2 = p - u1 <= m2) 且 4*u1 < p (u1 完全无碰撞!):
  把 u1 留在安全阵营 A (权重全 0!), 只把外围极点 u2 放入背锅阵营 B_solo, 赋予纯对角正权重:
    row_wt(u2, 2) = 4, row_wt(u2, 1) = 3, col1_wt(u2, 1) = 2, col2_wt(u2, 1) = 5  (总权重 = 4+3+2+5 = 14, 连半步初等消元都不需要, 100% 纯对角!!)!
  而且看模 p 秩:
    - Col1(u2, 1) 乘了 p^2, 在所有 b != u1 行上 O(1)*p^2 ≡ 0 (mod p), 只在 u1 的 (u1, 4) 行上 (p^{-2}*p^2 = O(1)) 非零 -> 至多增加 1 个秩 (或者按列数总共也才 1 列)!
    - Col2(u2, 1) 乘了 p^5, 在所有 b != u1 行上 p^{-1}*p^5 ≡ 0 (mod p), 只在 (u1, 4) 行上非零 -> 与 Col1(u2, 1) 在 Row_A 上共线在【同一行 (u1, 4)】上 (两列在 Row_A 上联合秩 <= 1 !!)!
    - Row(u2, 2) 和 Row(u2, 1) 总共只有 2 行 -> 至多增加 2 个秩!
"""
import numpy as np

us = np.linspace(1e-6, 12.0, 240000)

for r1, r2 in [(3, 4), (2, 3), (4, 5), (5, 7), (5, 8), (3, 5)]:
    nu = r1 + r2; x1, x2 = r1 / nu, r2 / nu
    ep = (10 * r1 + 2 * (r2 - r1)) / nu

    c4c = np.maximum(0.0, x1 - us/4); c4o = np.maximum(0.0, x2 - np.maximum(x1, us/4))
    c3c = np.maximum(0.0, x1 - us/3); c3o = np.maximum(0.0, x2 - np.maximum(x1, us/3))
    EZ2 = 6*c4c + 4*c3c + 3*c4o + 1*c3o

    # In Zone III (x2 < u <= 2*x2):
    # Paired poles have u1 in [u - x2, u/2), u2 = u - u1 in (u/2, x2].
    # Which pairs {u1, u2} have u1 <= x1 < u2 (CO pair) AND u1 < u/4 (u1 uncollided)?!
    #   u2 > x1 <=> u - u1 > x1 <=> u1 < u - x1!
    #   So u1 in [max(0, u - x2), min(x1, u - x1, u/4, u/2))!
    lo_solo = np.maximum(0.0, us - x2)
    hi_solo = np.minimum(np.minimum(x1, np.maximum(0.0, us - x1)), us / 4.0)
    n_CO_solo = np.where((us > x2) & (us <= 2*x2), np.maximum(0.0, hi_solo - lo_solo), 0.0)

    # What if we ALSO let u2 solo-carry CO pairs even when u1 > u/4 (using Zone-II rank-1 clearing on u1 first: cost 6 or 10 on u1 + 14 on u2 = 20 or 24 vs 15; not cheaper in E, so ONLY solo-carry when u1 < u/4, OR when 3u1 < p < 4u1 where E=6+14=20 vs 15, wait: let's check both solo on u1<u/4 and solo on u1<u/3!)
    # First check solo ONLY on u1 < u/4 (where u1 costs 0 + u2 costs 14 = 14 <= 15!!):
    bA = np.maximum(0.0, us - x2)
    m1A_orig = np.minimum(x1, bA)
    # Remaining Camp B poles (excluding the n_CO_solo pairs where u1 moved to Camp A_safe and u2 moved to B_solo!):
    cBc_rem = np.maximum(0.0, x1 - bA) - n_CO_solo
    cBo_rem = np.maximum(0.0, x2 - np.maximum(x1, bA)) - n_CO_solo
    nbuck_rem = np.maximum(0.0, x2 - us / 2.0) - n_CO_solo
    nB_rem = 2.0 * cBc_rem + cBo_rem
    m1A_new = m1A_orig + n_CO_solo

    cA4c = np.maximum(0.0, m1A_orig - us/4); cA4o = np.maximum(0.0, bA - np.maximum(x1, us/4))
    cA3c = np.maximum(0.0, m1A_orig - us/3); cA3o = np.maximum(0.0, bA - np.maximum(x1, us/3))

    raw_EZ3 = (14.0 * n_CO_solo
             + 11.0 * cBc_rem + 3.0 * cBo_rem + 1.0 * nbuck_rem
             + 6.0 * cA4c + 4.0 * cA3c + 3.0 * cA4o + 1.0 * cA3o)
    Eall = np.where(us > 4*x2, 0.0, np.where(us > 2*x2, EZ2, np.where(us > x2, np.minimum(ep, raw_EZ3), ep)))

    # 100% Trivial 3-line Submatrix Rank Bound on M_bar:
    #   - Row_A (now 2*(n_A + 2*n_CO_solo) rows):
    #       * on [Col1_A, Col2_A]: rank <= n_A_new + |S_p| + 2*cA3
    #       * on [Col1_B_rem, Col2_B_rem]: Col2_B_rem is 0, Col1_B_rem has nB_rem cols => adds <= nB_rem
    #       * on [Col1_B_solo, Col2_B_solo]: for EACH solo pair, BOTH Col1(u2,1) (wt 2) and Col2(u2,1) (wt 5) are 0 mod p on ALL of Row_A EXCEPT the single row (u1, 4)!! Wait: even without noticing it's 1 row, there are 2*n_CO_solo cols (or 1 non-zero row per solo pair => adds <= n_CO_solo !! Let's print BOTH +1*n_CO_solo and +2*n_CO_solo!)
    #   - Bottom rows (Row_B_rem has 2*nB_rem rows, Row_B_solo has 2*n_CO_solo rows):
    #       total bottom rows = 2*nB_rem + 2*n_CO_solo!
    #   Total 2n - rank:
    #     With 1 non-zero row (u1, 4) per solo pair:
    #       2n - rank >= (2*n_A_new + 2*nB_rem + 2*n_CO_solo) - (n_A_new + us/12 + 2*(cA3c+cA3o) + nB_rem + 1*n_CO_solo + 2*nB_rem + 2*n_CO_solo)
    #                  = n_A_new - us/12 - 2*(cA3c+cA3o) - nB_rem - n_CO_solo
    #                  = (1 - us/12) - 2*nB_rem - 2*n_CO_solo - 2*(cA3c+cA3o) !  (compare old: lost 2*3 = 6 per CO pair; NOW loses ONLY 2 per CO pair -> SAVES +4 RANK PER PAIR!!)
    act3 = (us > x2) & (us <= 2*x2) & (raw_EZ3 < ep)
    GZ12 = np.where(us > 2*x2, np.maximum(0.0, 1.0 - us/12.0 - 2.0*(c3c + c3o)), 0.0)
    GZ3_1row = np.where(act3, np.maximum(0.0, (1.0 - us/12.0) - 2.0*nB_rem - 2.0*n_CO_solo - 2.0*(cA3c + cA3o)), 0.0)
    GZ3_2col = np.where(act3, np.maximum(0.0, (1.0 - us/12.0) - 2.0*nB_rem - 3.0*n_CO_solo - 2.0*(cA3c + cA3o)), 0.0)

    iE = float(np.trapezoid(Eall, us))
    iG1 = float(np.trapezoid(GZ12 + GZ3_1row, us))
    iG2 = float(np.trapezoid(GZ12 + GZ3_2col, us))
    print(f"Ratio {r1}:{r2} | int(E)={iE:.5f} | int(G_2col)={iG2:.5f} (c_0={iG2-iE:+.6f}) | int(G_1row)={iG1:.5f} (c_0={iG1-iE:+.6f})")
