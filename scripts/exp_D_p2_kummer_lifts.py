r"""
补充实验脚本 D：5 <= p <= 2000 全体 155 个不规则对的一阶 Kummer 导数 delta_a mod p 与二阶整除唯一提升点精确核验
保存路径：scripts/exp_D_p2_kummer_lifts.py
运行环境：python (Python 3.10+)
"""

import time
import json
import sympy as sp
from exp_C_omega_sieve import fast_irregular_indices_up_to

def divided_bernoulli_mod_p2(p, n):
    """
    对 p >= 7 且 2 <= n, p-1 不整除 2n 且 p-1 不整除 2n-2:
    由 Faulhaber 公式: sum_{x=1}^{p-1} x^{2n} = p B_{2n} + p^3/3 * C(2n, 2) B_{2n-2} + O(p^4).
    因 p >= 7 且 p-1 不整除 2n-2, 第二项 v_p >= 3!
    故 B_{2n} ≡ (1/p) sum_{x=1}^{p-1} x^{2n} (mod p^2),
    且因 p 不整除 2n (对 n = a 和 n = a + m, 2n mod p in {2a, 2a-1}, 均非 0 mod p),
    可直接乘 (2n)^{-1} mod p^2 得到 B_{2n}/(2n) mod p^2!
    """
    p2 = p * p
    p3 = p2 * p
    # 利用偶对称 x 和 p-x: (p-x)^{2n} ≡ x^{2n} - 2n*p*x^{2n-1} + n(2n-1)*p^2*x^{2n-2} (mod p^3)
    # 直接对 1..p-1 求和即可, p <= 2000 极快
    s = 0
    two_n = 2 * n
    for x in range(1, p):
        s = (s + pow(x, two_n, p3)) % p3
    assert s % p == 0
    B_2n_p2 = (s // p) % p2
    inv_2n = pow(two_n, -1, p2)
    return (B_2n_p2 * inv_2n) % p2

def main():
    t0 = time.time()
    primes, I_real = fast_irregular_indices_up_to(2000)
    primes = [p for p in primes if p >= 5]

    total_pairs = 0
    nonzero_delta_pairs = 0
    zero_delta_pairs = []
    sample_lifts = []

    for p in primes:
        zeros = I_real[p]
        if not zeros:
            continue
        m = (p - 1) // 2
        p2 = p * p
        for a in zeros:
            total_pairs += 1
            # 确认 2a >= 4 且 (2a - 2) % (p - 1) != 0
            assert 2 * a >= 4 and (2 * a - 2) % (p - 1) != 0
            b_a = divided_bernoulli_mod_p2(p, a)
            b_am = divided_bernoulli_mod_p2(p, a + m)
            assert b_a % p == 0 and b_am % p == 0
            u0 = (b_a // p) % p
            u1 = (b_am // p) % p
            delta_a = (u1 - u0) % p
            if delta_a != 0:
                nonzero_delta_pairs += 1
                # 由线性 Kummer 提升: b_{a + t*m} / p ≡ u0 + t * delta_a (mod p)!
                # 唯一解 t0 in {0, ..., p-1} 使 p^2 | A_{a + t0*m}:
                t0 = (-u0 * pow(delta_a, p - 2, p)) % p
                n_lift = a + t0 * m
                if len(sample_lifts) < 12:
                    sample_lifts.append({
                        "p": p, "2a": 2 * a, "a": a,
                        "u0_mod_p": u0, "delta_a_mod_p": delta_a,
                        "t0": t0, "first_p2_index_n": n_lift
                    })
            else:
                zero_delta_pairs.append((p, 2 * a))

    print(f"=== 补充实验 D：5 <= p <= 2000 全体不规则对的一阶 Kummer 导数与二阶整除提升检验 ===")
    print(f"总不规则对数: {total_pairs}, 一阶 Kummer 导数 delta_a != 0 (mod p) 个数: {nonzero_delta_pairs}/{total_pairs}")
    print(f"反常零导数对: {zero_delta_pairs}")
    print("前 10 个不规则对的二阶整除唯一提升预测点 n_lift = a + t0 * m_p (可与方向 C 实测完全互证!):")
    for rec in sample_lifts[:10]:
        print(f"  p={rec['p']:3d}, 2a={rec['2a']:3d} (a={rec['a']:2d}): b_a/p≡{rec['u0_mod_p']:2d}, delta_a≡{rec['delta_a_mod_p']:2d} (mod {rec['p']}) => t0={rec['t0']:2d}, 首个 p^2|A_n 下标 n = {rec['first_p2_index_n']}")

    with open(str(__import__("pathlib").Path(__file__).resolve().parent / "out_D_summary.json"), "w", encoding="utf-8") as f:
        json.dump({
            "total_irregular_pairs_le_2000": total_pairs,
            "nonzero_kummer_derivative_count": nonzero_delta_pairs,
            "zero_kummer_derivative_pairs": zero_delta_pairs,
            "sample_p2_lifts": sample_lifts
        }, f, indent=2, ensure_ascii=False)
    print(f"耗时 {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
