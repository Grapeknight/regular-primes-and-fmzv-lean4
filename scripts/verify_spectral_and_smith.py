import math
import cmath

def mahler_cyclotomic_unit(p):
    """计算所有 1 <= a <= p-1 的分圆单位 eta_a = (zeta_p^a - 1)/(zeta_p - 1) 的绝对对数 Weil 高度 h(eta_a)"""
    max_h = 0.0
    max_a = 1
    for a in range(1, p):
        s = 0.0
        for r in range(1, p):
            num = abs(math.sin(math.pi * a * r / p))
            den = abs(math.sin(math.pi * r / p))
            val = num / den
            if val > 1.0:
                s += math.log(val)
        h = s / (p - 1)
        if h > max_h:
            max_h = h
            max_a = a
    return max_h, max_a

def voronoi_char_sum_heights(p):
    """计算 Q(zeta_{p-1}) 中本原奇特征和 w = sum_{a=(p+1)/2}^{p-1} chi(a) 的绝对对数高度 h([1:w])
    以及它在模 p 下的零点个数（与不规则指标 i_prim(p) 对比）"""
    # 找模 p 原根 g
    m = p - 1
    primes_m = []
    tmp = m
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            primes_m.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        primes_m.append(tmp)
    g = 2
    while True:
        if all(pow(g, m // q, p) != 1 for q in primes_m):
            break
        g += 1

    # 离散对数表 ind_g(a) mod (p-1)
    ind = {}
    cur = 1
    for j in range(m):
        ind[cur] = j
        cur = (cur * g) % p

    # 对所有本原奇指数 u (gcd(u, p-1) == 1) 计算复数嵌入下的 |tau_u(w)| 和模 p 值
    prim_u = [u for u in range(1, m, 2) if math.gcd(u, m) == 1]
    h_proj = 0.0
    h_weil = 0.0
    mod_p_zeros = []
    for u in prim_u:
        # 复嵌入: omega(g) -> exp(2*pi*i * u / m)
        z_sum = 0j
        mod_sum = 0
        for a in range((p + 1) // 2, p):
            j = ind[a]
            z_sum += cmath.exp(2j * math.pi * ((u * j) % m) / m)
            mod_sum = (mod_sum + pow(a, u, p)) % p
        h_proj += 0.5 * math.log(1.0 + abs(z_sum) ** 2)
        h_weil += max(0.0, math.log(abs(z_sum))) if abs(z_sum) > 0 else 0.0
        # 注意 (2^{u+1} - 1) B_{u+1}/(u+1) = sum_{a=(p+1)/2}^{p-1} a^u (mod p)
        if mod_sum == 0:
            mod_p_zeros.append(u + 1)
    phi_m = len(prim_u)
    h_proj /= phi_m
    h_weil /= phi_m
    return phi_m, h_proj, h_weil, mod_p_zeros

print("=== 1. 分圆单位 eta_a 的最大绝对 Weil 高度测试 ===")
catalan_G = sum((-1)**k / (2*k + 1)**2 for k in range(10000))
print(f"2*Catalan/pi = {2 * catalan_G / math.pi:.6f}, log(2) = {math.log(2):.6f}")
for p in [11, 37, 101, 257, 593]:
    mh, ma = mahler_cyclotomic_unit(p)
    print(f"p = {p:3d}: max_a h(eta_a) = {mh:.6f} (attained at a = {ma})")

print("\n=== 2. 奇特征和 w_1 in Q(zeta_{p-1}) 的绝对高度 vs 本原不规则零点测试 ===")
for p in [37, 59, 67, 101, 131, 157, 593]:
    phi_m, h_proj, h_weil, zeros = voronoi_char_sum_heights(p)
    lhs_1st_layer = (len(zeros) / phi_m) * math.log(p)
    print(f"p = {p:3d}: phi(p-1) = {phi_m:3d}, h_2(w_1) = {h_proj:.4f}, 0.5*log(p) = {0.5*math.log(p):.4f}, "
          f"prim_zeros(2k) = {zeros}, LHS_gain = {lhs_1st_layer:.4f} <= 2*h_2 = {2*h_proj:.4f}")
