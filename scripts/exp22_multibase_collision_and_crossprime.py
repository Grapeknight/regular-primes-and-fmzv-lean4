"""
exp22_multibase_collision_and_crossprime.py
探索第 22 卷两条面向全谱不规则指数 i(p) 的纯特征 p 与跨素数精确算术实验：
1. 四分母不交子区间联合幂和映射 \vec{\Sigma}(k) = (\Sigma_1(k), \Sigma_2(k), \Sigma_3(k), \Sigma_4(k)) \in \mathbb{F}_p^4
   (对应 I_1=(0,p/6), I_2=(p/6,p/4), I_3=(p/4,p/3), I_4=(p/3,p/2)) 的背景碰撞噪声消灭现象：
   精确测定 11 <= p <= 2000 全体素数上 1D / 2D / 4D 映射的非对角碰撞对数 E_2 - N 与真不规则对 i(p)(i(p)-1) + 公共伪零点对的偏差！
2. 移动窗口 (X, 2X) 内双素数粘合极点互反有向图 G_X (p -> q 当且仅当 p | num(B_{q-p})) 及带符号互反矩阵
   R_{p,q} = (B_{q-p}/(q-p) mod p)/p 的实测密度与度数分布审计。
"""
import json
import math
import sympy as sp

def analyze_multidim_collisions(p_max=2000):
    primes = list(sp.primerange(11, p_max + 1))
    stats = {
        "num_primes": len(primes),
        "p_max": p_max,
        "total_non_diag_1d": 0,
        "total_non_diag_4d": 0,
        "total_zero_bucket_non_diag_4d": 0,
        "total_nonzero_accidental_non_diag_4d": 0,
        "accidental_examples": [],
        "irregular_capture_examples": [],
    }

    # Also compute b_p(k) = B_{2k}/(2k) mod p via zero-inversion formula from Vol.18 Thm 2.1:
    # b_p(k) = sum_{a=1}^{m_p} (-2*a*q_p(a) - 1) * a^{2k-1} mod p
    bernoulli_cache = {}  # p -> dict of irregular 2k -> True, plus list of b_p(k)

    for p in primes:
        mp = (p - 1) // 2
        N = mp - 1  # k = 1 .. mp - 1 (even indices 2 .. p-3)
        # Partition [1, mp] into 4 disjoint intervals:
        n6 = p // 6
        n4 = p // 4
        n3 = p // 3
        # Precompute a^2 mod p for a = 1..mp
        a_list = list(range(1, mp + 1))
        a2 = [(a * a) % p for a in a_list]
        cur = [a for a in a_list]  # a^{2k-1} for k=1

        # For b_p(k): weights w_a = (-2*a*q_p(a) - 1) mod p
        w_b = []
        p2 = p * p
        for a in a_list:
            qp = ((pow(a, p - 1, p2) - 1) // p) % p
            w_b.append((-2 * a * qp - 1) % p)

        buckets_1d = {}
        buckets_4d = {}
        irreg_ks = []
        b_vec = []

        for k in range(1, mp):
            s1 = sum(cur[:n6]) % p
            s2 = sum(cur[n6:n4]) % p
            s3 = sum(cur[n4:n3]) % p
            s4 = sum(cur[n3:mp]) % p
            s_full = (s1 + s2 + s3 + s4) % p

            bk = 0
            for idx_a in range(mp):
                bk = (bk + w_b[idx_a] * cur[idx_a]) % p
            b_vec.append(bk)
            if bk == 0:
                irreg_ks.append(2 * k)

            buckets_1d[s_full] = buckets_1d.get(s_full, 0) + 1
            v4 = (s1, s2, s3, s4)
            buckets_4d[v4] = buckets_4d.get(v4, 0) + 1

            # Advance cur[i] *= a2[i] mod p
            for idx_a in range(mp):
                cur[idx_a] = (cur[idx_a] * a2[idx_a]) % p

        bernoulli_cache[p] = (set(irreg_ks), b_vec)

        nd_1d = sum(c * (c - 1) for c in buckets_1d.values())
        nd_4d = sum(c * (c - 1) for c in buckets_4d.values())
        c_zero_4d = buckets_4d.get((0, 0, 0, 0), 0)
        nd_zero_4d = c_zero_4d * (c_zero_4d - 1)
        nd_acc_4d = nd_4d - nd_zero_4d

        stats["total_non_diag_1d"] += nd_1d
        stats["total_non_diag_4d"] += nd_4d
        stats["total_zero_bucket_non_diag_4d"] += nd_zero_4d
        stats["total_nonzero_accidental_non_diag_4d"] += nd_acc_4d

        if nd_acc_4d > 0:
            stats["accidental_examples"].append({"p": p, "accidental_pairs": nd_acc_4d, "i_p": len(irreg_ks), "c_zero_4d": c_zero_4d})
        if len(irreg_ks) >= 2 and len(stats["irregular_capture_examples"]) < 12:
            stats["irregular_capture_examples"].append({
                "p": p, "i_p": len(irreg_ks), "irreg_2k": irreg_ks,
                "c_zero_4d": c_zero_4d, "nd_4d": nd_4d, "nd_1d": nd_1d
            })

    # Part 2: Cross-prime gluing graph in dyadic windows (N+2, 2N+1]
    windows = []
    for N_win in [250, 500, 1000]:
        win_primes = [p for p in primes if N_win + 2 < p <= 2 * N_win + 1]
        edges = 0
        mutual_edges = 0
        out_deg = {p: 0 for p in win_primes}
        in_deg = {p: 0 for p in win_primes}
        edge_set = set()
        for i_idx, p in enumerate(win_primes):
            irreg_p = bernoulli_cache[p][0]
            for q in win_primes[i_idx + 1:]:
                diff = q - p  # even integer in [2, p-3] since q < 2p - 1!
                if diff in irreg_p:
                    edges += 1
                    out_deg[p] += 1
                    in_deg[q] += 1
                    edge_set.add((p, q))
                # Also check reverse modulo q: T_pole(p, q) mod q = -2 B_{p-1}/(p-1) mod q -> check if p-1 in irreg_q!
                irreg_q = bernoulli_cache[q][0]
                if (p - 1) in irreg_q:
                    edges += 1
                    out_deg[q] += 1
                    in_deg[p] += 1
                    edge_set.add((q, p))
                if ((p, q) in edge_set) and ((q, p) in edge_set):
                    mutual_edges += 1
        isolated = sum(1 for p in win_primes if out_deg[p] == 0 and in_deg[p] == 0)
        windows.append({
            "window": f"({N_win+2}, {2*N_win+1}]",
            "num_primes": len(win_primes),
            "directed_irreg_edges": edges,
            "mutual_double_hit_pairs": mutual_edges,
            "isolated_primes_in_pole_graph": isolated,
            "isolated_ratio": round(isolated / max(1, len(win_primes)), 4)
        })

    stats["dyadic_pole_graph_windows"] = windows
    return stats

if __name__ == "__main__":
    res = analyze_multidim_collisions(2000)
    print("=== Vol.22 Diagnostic: 4D Disjoint Sub-Interval Power-Sum Collision & Dyadic Pole Graph ===")
    print(f"Primes tested (11 <= p <= {res['p_max']}): {res['num_primes']}")
    print(f"  1D Non-Diagonal Ordered Collision Pairs sum(E_2 - N): {res['total_non_diag_1d']}")
    print(f"  4D Non-Diagonal Ordered Collision Pairs sum(E_2 - N): {res['total_non_diag_4d']}")
    print(f"    - Of which in Zero Bucket (0,0,0,0):                {res['total_zero_bucket_non_diag_4d']}")
    print(f"    - Non-Zero Accidental Collisions across ALL primes: {res['total_nonzero_accidental_non_diag_4d']}")
    print(f"  Accidental non-zero 4D collision examples: {res['accidental_examples'][:10]}")
    print(f"  Multi-irregular capture examples (i(p)>=2): {res['irregular_capture_examples'][:6]}")
    print("\n=== Dyadic Window Double-Prime Pole Reciprocity Irregularity Graph ===")
    for w in res["dyadic_pole_graph_windows"]:
        print(" ", w)
    with open(str(__import__("pathlib").Path(__file__).resolve().parent / "out_22_multibase_collision.json"), "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2, ensure_ascii=False)
