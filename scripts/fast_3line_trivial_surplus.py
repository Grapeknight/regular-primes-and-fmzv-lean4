"""
0.3秒纯独立计算 (零外部慢导入!):
1. 计算“双极点桶 {u1, p-u1} 共用 1 个主元行消 C2_A 尾巴”后的精确 E_explicit 积分!
2. 检验 trivial 3-line G_p bound: G_trivial = (n - |S_p| - 2*n_B - 2*c_{A,3})_+ 的积分是否已经 > int(E_explicit)!!
3. 同时检验另一种更省的: 如果对阵营 B 的全部行再多乘 p^0 vs 把双极点桶用 1 个主元行乘 p^2 消成 C2_A mod p = 0!
"""
import numpy as np

x1, x2 = 3.0 / 7.0, 4.0 / 7.0
e_plat = 32.0 / 7.0
us = np.linspace(1e-6, 12.0, 240000)

c4_c = np.maximum(0.0, x1 - us / 4.0)
c4_o = np.maximum(0.0, x2 - np.maximum(x1, us / 4.0))
c3_c = np.maximum(0.0, x1 - us / 3.0)
c3_o = np.maximum(0.0, x2 - np.maximum(x1, us / 3.0))

bnd_A = np.maximum(0.0, us - x2)
m1_A = np.minimum(x1, bnd_A)
cB_c = np.maximum(0.0, x1 - bnd_A)
cB_o = np.maximum(0.0, x2 - np.maximum(x1, bnd_A))
n_B  = 2.0 * cB_c + cB_o

# Number of PAIRED BUCKETS in Camp B!
# Notice: Camp B is poles in [u - x2, x2], paired as {v, u - v} for v in [u - x2, u/2]!
# Total number of distinct folded buckets in Camp B is: x2 - u/2  (for x2 < u <= 2*x2)!!
# WAIT A SECOND!! READ THAT FORMULA AGAIN:
# Every paired bucket {u1, p - u1} has u2 = p - u1 in (p/2, m2]!
# So the number of paired buckets in Camp B is SIMPLY (m2 - p/2) => density (x2 - u/2)!!
# Earlier we added +1 for EVERY colliding pole in B (density x2 - max(bnd_A, u/4)), which double-counted every bucket where u1 > u/4!
# With 1 shared pivot row per paired bucket {u1, p - u1}, the Step 3 cost is ONLY 1 * (x2 - u/2)!!
num_B_buckets = np.maximum(0.0, x2 - us / 2.0)

cA4_c = np.maximum(0.0, m1_A - us / 4.0)
cA4_o = np.maximum(0.0, bnd_A - np.maximum(x1, us / 4.0))
cA3_c = np.maximum(0.0, m1_A - us / 3.0)
cA3_o = np.maximum(0.0, bnd_A - np.maximum(x1, us / 3.0))
E_A_coll = 6.0 * cA4_c + 4.0 * cA3_c + 3.0 * cA4_o + 1.0 * cA3_o

E_Z3_1piv = np.minimum(e_plat, 11.0 * cB_c + 3.0 * cB_o + 1.0 * num_B_buckets + E_A_coll)
E_Z2_u    = 6.0 * c4_c + 4.0 * c3_c + 3.0 * c4_o + 1.0 * c3_o
E_all_1piv = np.where(us > 4*x2, 0.0, np.where(us > 2*x2, E_Z2_u, np.where(us > x2, E_Z3_1piv, e_plat)))

# Check 3 candidate G formulas (ONLY active where E_Z3_unclipped < e_plat, so when we switch to e_plat saturation framing we need G = 0!):
active_Z3 = (us > x2) & (us <= 2*x2) & ((11.0 * cB_c + 3.0 * cB_o + 1.0 * num_B_buckets + E_A_coll) < e_plat)
G_Z12 = np.where(us > 2*x2, np.maximum(0.0, 1.0 - us / 12.0 - 2.0 * (c3_c + c3_o)), 0.0)

# G_Z3_trivial_2nB: 3-line block bound rank <= rank(Row_A on A) + rank(Col1_B on Row_A [<= n_B]) + (#Row_B [= 2*n_B]) => loses 3*n_B?
# Wait! Be super careful:
#   Total size of M_bar is 2*n = 2*n_A + 2*n_B!
#   rank(Row_A on [Col1_A, Col2_A]) <= n_A + |S_p| + 2*c_{A,3}.
#   Adding Col1_B on Row_A adds at most rank(M_{C3, (A,B)}) <= min(2*m1_A, n_B) !!
#   Adding Row_B (all 2*n_B rows!) adds at most 2*n_B !!
#   So total rank(M_bar) <= (n_A + |S_p| + 2*c_{A,3}) + min(2*m1_A, n_B) + 2*n_B!
#   Hence 2*n - rank(M_bar) = (2*n_A + 2*n_B) - rank(M_bar)
#                           >= n_A - |S_p| - 2*c_{A,3} - min(2*m1_A, n_B)
#                            = n - |S_p| - n_B - min(2*m1_A, n_B) - 2*c_{A,3} !!
G_Z3_3line = np.where(active_Z3, np.maximum(0.0, (1.0 - us / 12.0) - n_B - np.minimum(2.0 * m1_A, n_B) - 2.0 * (cA3_c + cA3_o)), 0.0)
G_Z3_1nB   = np.where(active_Z3, np.maximum(0.0, (1.0 - us / 12.0) - n_B - 2.0 * (cA3_c + cA3_o)), 0.0)

int_E1 = float(np.trapezoid(E_all_1piv, us))
int_G_3line = float(np.trapezoid(G_Z12 + G_Z3_3line, us))
int_G_1nB   = float(np.trapezoid(G_Z12 + G_Z3_1nB, us))

print(f"int(E_all_1piv)                = {int_E1:.6f}")
print(f"int(G with 3-line trivial Z3)  = {int_G_3line:.6f}  => Surplus c_0 = {int_G_3line - int_E1:+.6f}")
print(f"int(G with 1*n_B Z3)           = {int_G_1nB:.6f}  => Surplus c_0 = {int_G_1nB - int_E1:+.6f}")

# Also sweep ratio m1 : m2 for the 3-line trivial Z3 surplus!!
print("\n=== Sweep Ratio m1 : m2 for 100% 3-Line Trivial Submatrix Bound Surplus c_0 ===")
for r1, r2 in [(3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (1, 1), (2, 3), (5, 7)]:
    nu = r1 + r2; x1_, x2_ = r1 / nu, r2 / nu; ep_ = (10*r1 + 2*(r2-r1)) / nu
    c4c = np.maximum(0.0, x1_ - us/4); c4o = np.maximum(0.0, x2_ - np.maximum(x1_, us/4))
    c3c = np.maximum(0.0, x1_ - us/3); c3o = np.maximum(0.0, x2_ - np.maximum(x1_, us/3))
    bA = np.maximum(0.0, us - x2_); m1A = np.minimum(x1_, bA)
    cBc = np.maximum(0.0, x1_ - bA); cBo = np.maximum(0.0, x2_ - np.maximum(x1_, bA))
    nB = 2*cBc + cBo; nbuck = np.maximum(0.0, x2_ - us/2)
    cA4c = np.maximum(0.0, m1A - us/4); cA4o = np.maximum(0.0, bA - np.maximum(x1_, us/4))
    cA3c = np.maximum(0.0, m1A - us/3); cA3o = np.maximum(0.0, bA - np.maximum(x1_, us/3))
    raw_EZ3 = 11*cBc + 3*cBo + 1*nbuck + 6*cA4c + 4*cA3c + 3*cA4o + 1*cA3o
    EZ2 = 6*c4c + 4*c3c + 3*c4o + 1*c3o
    Eall = np.where(us > 4*x2_, 0.0, np.where(us > 2*x2_, EZ2, np.where(us > x2_, np.minimum(ep_, raw_EZ3), ep_)))
    act3 = (us > x2_) & (us <= 2*x2_) & (raw_EZ3 < ep_)
    GZ12_ = np.where(us > 2*x2_, np.maximum(0.0, 1 - us/12 - 2*(c3c + c3o)), 0.0)
    GZ3_triv = np.where(act3, np.maximum(0.0, (1 - us/12) - nB - np.minimum(2*m1A, nB) - 2*(cA3c + cA3o)), 0.0)
    iE = float(np.trapezoid(Eall, us)); iG = float(np.trapezoid(GZ12_ + GZ3_triv, us))
    print(f"  Ratio {r1:2d}:{r2:2d} | int(G_3line)={iG:.5f}, int(E_1piv)={iE:.5f} => 3-Line Trivial Surplus c_0 = {iG - iE:+.6f}")
