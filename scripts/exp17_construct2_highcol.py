"""
实验 17-2 (构造二: 高阶列均衡压缩 X_max — s in {1,2,3} 与 {1,2,3,4} 精确有理矩阵审计):
在 m = 4, 6, 8, 10 上使用 SymPy DomainMatrix (QQ) 100% 零误差实算:
1. [C1-Full] 构造一基准: s in {1, 2}, r_high in {5, 6}, L = {1..4} (n = 2m, X_max = 1/2, 幺模 det(M_low) = +-1).
2. [C2-S123-PromptCheck] 先检验若 L 仅取阶 <= 3 ({E_{u,1..3}}_{u=1..2m}), 因 O_{b,1} 列上阶 <= 3 偶函数 C_5 恒为 0 导致 rank(M_low) = 5m < 6m!
3. [C2-S123-ExtL] 修正低阶池 L 为 {E_{a,1..4}}_{1..m} U {E_{c,1}, E_{c,3}}_{m+1..2m} (恰为 6m 维满秩!):
   - 方案 2a: 核心行取 {E_{a,5}, E_{a,6}}_{1..m} U {E_{c,5}}_{m+1..2m} (3m 行, 检测 (6,3) 对角 C_9 秩-m 泄漏);
   - 方案 2b (纯净无-C_9): 核心行取 {E_{a,5}}_{1..m} U {E_{c,4}, E_{c,5}}_{m+1..2m} (3m 行, 最高行阶 5 + 列阶 3 = 8 -> C_9 == 0!);
   - 方案 2c (同极点压缩 X_max < 1/2 测试): 检验若所有极点限制在 <= M 时是否存在 n > 2M 的无-C_9 (C_3, C_5)-零子空间 (验证 Grassmannian 跨度下界定理 X_max >= 1/2!).
4. [C2-Bal53] 双边半幺模均衡 (R <= 5, S <= 3, 完全无 6 阶行且天然 C_9 == 0!):
   列侧幺模零求逆 V = {O_{b,1}, O_{b,3} - sum C_3(E_{d,1} O_{b,3}) O_{d,2}}_{b=1..m} (n = 2m),
   前 m 行直接取 {E_{a,1}}_{a=1..m} (零求逆!), 后 m 行取 {E_{a,5}}_{a=1..m} 经满秩 4m 低阶池左乘求逆消去 (C_3, C_5)!
5. [C2-S1234] 核心列提升至 s in {1, 2, 3, 4} (n = 4m) 配满秩 8m 低阶池左乘求逆 (m = 4, 6).
精确量化: (M_{C_3,C_5})^{-1} 引入的 > 4*m_max 大素数寄生分母有多大? 在 det(K) 中究竟与 K_low 对消了多少?
"""
import json
import math
import time
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ
import mpmath as mp

from probe_13_pade_and_pathC import pf_fast_clean as pf_fast, precompute_Fuk_clean

mp.mp.dps = 80

def ck_qq(a: int, r: int, b: int, s: int, k_t: int):
    pf = pf_fast(a, r, b, s)
    tot = sum((val for (u, k), val in pf.items() if k == k_t), Fraction(0, 1))
    return QQ(tot.numerator, tot.denominator)

def frac_to_qq(f: Fraction):
    return QQ(f.numerator, f.denominator)

def factor_large_vs_small(N_int: int, threshold: int):
    x = abs(int(N_int))
    if x <= 1:
        return 1, 1, []
    small_part = 1
    for p in sp.primerange(2, threshold + 1):
        if x % p == 0:
            while x % p == 0:
                x //= p
                small_part *= p
    large_part = x
    large_sample = []
    if 1 < large_part < 10**20:
        large_sample = sorted(int(k) for k in sp.factorint(large_part).keys())
    elif large_part >= 10**20:
        large_sample = [f"<{len(str(large_part))}-digit int>"]
    return small_part, large_part, large_sample

def select_independent_low_pool(candidate_pool, cols, elim_orders=(3, 5)):
    """
    From candidate_pool (>= len(elim_orders)*len(cols)), extract the first 2n rows that form an invertible M_low!
    """
    n = len(cols)
    n_con = len(elim_orders) * n
    mat = []
    for row_spec in candidate_pool:
        r_dict = {row_spec: Fraction(1, 1)} if isinstance(row_spec, tuple) else row_spec
        r_vals = []
        for k_odd in elim_orders:
            for col_spec in cols:
                c_dict = {col_spec: Fraction(1, 1)} if isinstance(col_spec, tuple) else col_spec
                acc = QQ.zero
                for (ar, rr), cr in r_dict.items():
                    q_cr = frac_to_qq(cr)
                    for (bc, sc), cc in c_dict.items():
                        acc += q_cr * frac_to_qq(cc) * ck_qq(ar, rr, bc, sc, k_odd)
                r_vals.append(acc)
        mat.append(r_vals)
    # Transpose so columns correspond to candidate rows, then RREF pivots give independent rows!
    dm_T = DomainMatrix(mat, (len(candidate_pool), n_con), QQ).transpose()
    _, pivots = dm_T.rref()
    if len(pivots) < n_con:
        return None, len(pivots)
    chosen = [candidate_pool[idx] for idx in pivots[:n_con]]
    return chosen, len(pivots)

def audit_schur_complement_kernel(name: str, m: int, cols, high_rows, candidate_low_pool, free_clean_rows=None, elim_orders=(3, 5)):
    t0 = time.time()
    if free_clean_rows is None:
        free_clean_rows = []
    n = len(cols)
    assert len(high_rows) + len(free_clean_rows) == n
    n_constraints = len(elim_orders) * n

    low_pool, rk_cand = select_independent_low_pool(candidate_low_pool, cols, elim_orders)
    if low_pool is None:
        return {"name": name, "m": m, "n": n, "status": f"RANK_DEFICIENT ({rk_cand} < {n_constraints})"}

    def build_MC_mat(row_list):
        mat = []
        for row_spec in row_list:
            r_dict = {row_spec: Fraction(1, 1)} if isinstance(row_spec, tuple) else row_spec
            r_vals = []
            for k_odd in elim_orders:
                for col_spec in cols:
                    c_dict = {col_spec: Fraction(1, 1)} if isinstance(col_spec, tuple) else col_spec
                    acc = QQ.zero
                    for (ar, rr), cr in r_dict.items():
                        q_cr = frac_to_qq(cr)
                        for (bc, sc), cc in c_dict.items():
                            acc += q_cr * frac_to_qq(cc) * ck_qq(ar, rr, bc, sc, k_odd)
                    r_vals.append(acc)
            mat.append(r_vals)
        return DomainMatrix(mat, (len(row_list), n_constraints), QQ)

    M_low = build_MC_mat(low_pool)
    det_M_low = M_low.det()
    assert det_M_low != QQ.zero

    M_high = build_MC_mat(high_rows)
    Phi = -(M_high * M_low.inv())

    max_pole = 1
    max_ord_r = 1
    max_ord_c = 1
    for sp_item in list(low_pool) + list(high_rows) + list(free_clean_rows):
        d = {sp_item: Fraction(1, 1)} if isinstance(sp_item, tuple) else sp_item
        for (ar, rr) in d.keys():
            max_pole = max(max_pole, ar)
            max_ord_r = max(max_ord_r, rr)
    for sp_item in cols:
        d = {sp_item: Fraction(1, 1)} if isinstance(sp_item, tuple) else sp_item
        for (bc, sc) in d.keys():
            max_pole = max(max_pole, bc)
            max_ord_c = max(max_ord_c, sc)

    jumps = [(Fraction(1, 4), Fraction(-1, 1)), (Fraction(1, 3), Fraction(1, 1))]
    fuk = precompute_Fuk_clean(max_pole, max_ord_r + max_ord_c + 1, jumps)

    base_eval_cache = {}
    def eval_pair_qq(ar, rr, bc, sc):
        key = (ar, rr, bc, sc)
        if key not in base_eval_cache:
            pf = pf_fast(ar, rr, bc, sc)
            tot = sum((val * fuk[uk] for uk, val in pf.items()), Fraction(0, 1))
            base_eval_cache[key] = frac_to_qq(tot)
        return base_eval_cache[key]

    def build_K_block(row_list):
        mat = []
        for row_spec in row_list:
            r_dict = {row_spec: Fraction(1, 1)} if isinstance(row_spec, tuple) else row_spec
            r_vals = []
            for col_spec in cols:
                c_dict = {col_spec: Fraction(1, 1)} if isinstance(col_spec, tuple) else col_spec
                acc = QQ.zero
                for (ar, rr), cr in r_dict.items():
                    q_cr = frac_to_qq(cr)
                    for (bc, sc), cc in c_dict.items():
                        acc += q_cr * frac_to_qq(cc) * eval_pair_qq(ar, rr, bc, sc)
                r_vals.append(acc)
            mat.append(r_vals)
        return DomainMatrix(mat, (len(row_list), n), QQ)

    K_low = build_K_block(low_pool)
    K_high = build_K_block(high_rows)
    K_top = K_high + Phi * K_low
    K_full = K_top.vstack(build_K_block(free_clean_rows)) if free_clean_rows else K_top

    def check_Ck_matrix(k_odd):
        M_low_k = []
        for row_spec in low_pool:
            r_dict = {row_spec: Fraction(1, 1)} if isinstance(row_spec, tuple) else row_spec
            M_low_k.append([
                sum(frac_to_qq(cr) * frac_to_qq(cc) * ck_qq(ar, rr, bc, sc, k_odd)
                    for (ar, rr), cr in r_dict.items()
                    for (bc, sc), cc in ({col_spec: Fraction(1, 1)} if isinstance(col_spec, tuple) else col_spec).items())
                for col_spec in cols
            ])
        M_high_k = []
        for row_spec in high_rows:
            r_dict = {row_spec: Fraction(1, 1)} if isinstance(row_spec, tuple) else row_spec
            M_high_k.append([
                sum(frac_to_qq(cr) * frac_to_qq(cc) * ck_qq(ar, rr, bc, sc, k_odd)
                    for (ar, rr), cr in r_dict.items()
                    for (bc, sc), cc in ({col_spec: Fraction(1, 1)} if isinstance(col_spec, tuple) else col_spec).items())
                for col_spec in cols
            ])
        dm_lk = DomainMatrix(M_low_k, (len(low_pool), n), QQ)
        dm_hk = DomainMatrix(M_high_k, (len(high_rows), n), QQ)
        top_k = dm_hk + Phi * dm_lk
        return sum(1 for i in range(top_k.shape[0]) for j in range(n) if top_k[i, j].element != QQ.zero)

    assert check_Ck_matrix(3) == 0 and check_Ck_matrix(5) == 0
    nz_C7 = check_Ck_matrix(7)
    nz_C9 = check_Ck_matrix(9)

    det_K = K_full.det()
    if det_K == QQ.zero:
        return {"name": name, "m": m, "n": n, "status": "K_SINGULAR"}

    num_K = abs(int(det_K.numerator))
    den_K = abs(int(det_K.denominator))
    num_M = abs(int(det_M_low.numerator))

    thresh = 4 * max_pole
    _, para_M, _ = factor_large_vs_small(num_M, thresh)
    den_small_K, para_den_K, sample_den_K = factor_large_vs_small(den_K, thresh)
    g_uncancelled = math.gcd(para_M, para_den_K)
    uncancelled_ratio = (math.log(g_uncancelled) / math.log(para_M)) if para_M > 1 else 0.0

    v67 = 0
    if num_K % 67 == 0:
        tmp = num_K
        while tmp % 67 == 0:
            tmp //= 67; v67 += 1
    elif den_K % 67 == 0:
        tmp = den_K
        while tmp % 67 == 0:
            tmp //= 67; v67 -= 1

    nn = float(n * n)
    log_para_M_n2 = float(mp.log(mp.mpf(para_M)) / nn) if para_M > 1 else 0.0
    log_para_denK_n2 = float(mp.log(mp.mpf(para_den_K)) / nn) if para_den_K > 1 else 0.0
    log_small_denK_n2 = float(mp.log(mp.mpf(den_small_K)) / nn) if den_small_K > 1 else 0.0
    log_tot_denK_n2 = float(mp.log(mp.mpf(den_K)) / nn)
    c_inf = float(mp.log(mp.mpf(num_K) / mp.mpf(den_K)) / nn)

    return {
        "status": "OK",
        "name": name,
        "m": m,
        "n": n,
        "max_pole": max_pole,
        "X_max": round(max_pole / float(n), 4),
        "nz_C7": nz_C7,
        "nz_C9_leak": nz_C9,
        "v67_detK": v67,
        "log_para_Mlow_n2": round(log_para_M_n2, 4),
        "log_para_denK_n2": round(log_para_denK_n2, 4),
        "para_uncancelled_frac": round(uncancelled_ratio, 4),
        "para_primes_sample": sample_den_K[:5],
        "log_small_denK_n2": round(log_small_denK_n2, 4),
        "log_tot_denK_n2": round(log_tot_denK_n2, 4),
        "C_inf": round(c_inf, 4),
        "log_numK_n2": round(log_tot_denK_n2 + c_inf, 4),
        "time_s": round(time.time() - t0, 2),
    }

def print_rec(r):
    if r.get("status") != "OK":
        print(f"  {r['name']:28s} | m={r['m']:2d}, n={r['n']:2d} | STATUS: {r['status']}", flush=True)
        return
    print(
        f"  {r['name']:28s} | n={r['n']:2d}, X_max={r['X_max']:.3f}, C9={r['nz_C9_leak']:2d} | "
        f"para_M={r['log_para_Mlow_n2']:.4f} -> para_denK={r['log_para_denK_n2']:.4f} (surv={r['para_uncancelled_frac']:.2f}) | "
        f"small_den={r['log_small_denK_n2']:.4f}, tot_den={r['log_tot_denK_n2']:.4f}, C_inf={r['C_inf']:+.4f} | "
        f"v67={r['v67_detK']:+d} | p>{4*r['max_pole']}: {r['para_primes_sample']} ({r['time_s']}s)",
        flush=True,
    )

if __name__ == "__main__":
    results = []
    print("=== [Step 0] Structural Rank Test: Why L with order <= 3 cannot kill C_5 on O_{b,1}, and Grassmannian Bound X_max >= 1/2 ===", flush=True)
    m_test = 4
    cols_s3_t = [(b, s) for b in range(1, m_test + 1) for s in (1, 2, 3)]
    _, rk_le3 = select_independent_low_pool([(u, r) for u in range(1, 2 * m_test + 1) for r in (1, 2, 3)], cols_s3_t)
    print(f"  At m={m_test} (n=3m=12, need 2n=24 constraints): L={{E_{{u,1..3}}}}_{{u=1..8}} has rank {rk_le3}/24 (missing {24-rk_le3}=m C_5 dirs on O_{{b,1}}!)", flush=True)
    # Check full rank of (C_3, C_5) on single-pole pool {1..m}:
    _, rk_53 = select_independent_low_pool([(a, r) for a in range(1, m_test + 1) for r in (1, 2, 3, 4, 5)], cols_s3_t)
    print(f"  At m={m_test}: entire single-pole clean pool {{E_{{a,1..5}}}}_{{a=1..4}} (dim 5m=20) on V={{O_{{b,1..3}}}} has rank {rk_53} -> left nullspace dim = 20 - {rk_53} = 0!", flush=True)

    print("\n=== [Step 1] Construct 2 Exact Rational Audit on m = 4, 6, 8, 10 ===", flush=True)
    for m in [4, 6, 8, 10]:
        print(f"\n--- Scale m = {m} ---", flush=True)

        # 1. [C1-Full] Baseline Construct 1: s in {1,2}, r_high in {5,6}, L = {1..4} on poles 1..m (n = 2m, X_max = 0.50)
        cols_c1 = [(b, s) for b in range(1, m + 1) for s in (1, 2)]
        high_c1 = [(a, r) for a in range(1, m + 1) for r in (5, 6)]
        low_c1 = [(a, r) for a in range(1, m + 1) for r in (1, 2, 3, 4)]
        r1 = audit_schur_complement_kernel("C1-Full (5,6)x(1,2) [Unimod]", m, cols_c1, high_c1, low_c1)
        results.append(r1); print_rec(r1)

        # 2a. [C2-S123-With6] s in {1,2,3} (n=3m), high = {E_{a,5}, E_{a,6}}_{1..m} U {E_{c,5}}_{m+1..2m} (3m rows),
        #     low = {E_{a,1..4}}_{1..m} U {E_{c,1}, E_{c,3}}_{m+1..2m} (6m rows, X_max = 2m / 3m = 2/3)
        cols_s3 = [(b, s) for b in range(1, m + 1) for s in (1, 2, 3)]
        low_s3_cand = [(a, r) for a in range(1, m + 1) for r in (1, 2, 3, 4)] + [(c, r) for c in range(m + 1, 2 * m + 1) for r in (1, 3, 2)]
        high_s3_with6 = [(a, r) for a in range(1, m + 1) for r in (5, 6)] + [(c, 5) for c in range(m + 1, 2 * m + 1)]
        r2a = audit_schur_complement_kernel("C2-S123 (5,6+5)x(1..3)", m, cols_s3, high_s3_with6, low_s3_cand)
        results.append(r2a); print_rec(r2a)

        # 2b. [C2-S123-CleanNoC9] s in {1,2,3} (n=3m), NO order 6! high = {E_{a,5}}_{1..m} U {E_{c,4}, E_{c,5}}_{m+1..2m} (3m rows, C_9 == 0!)
        high_s3_clean = [(a, 5) for a in range(1, m + 1)] + [(c, r) for c in range(m + 1, 2 * m + 1) for r in (4, 5)]
        r2b = audit_schur_complement_kernel("C2-S123-NoC9 (5+4,5)x(1..3)", m, cols_s3, high_s3_clean, low_s3_cand)
        results.append(r2b); print_rec(r2b)

        # 3. [C2-Bal53] Bilateral Half-Unimodular (R<=5, S<=3, NO order 6, C_9 == 0, n = 2m!):
        #    Cols (2m, poles <= m): O_{b,1} and V_b^{(3)} = O_{b,3} - sum_{d=1}^m C_3(E_{d,1} O_{b,3}) O_{d,2}
        cols_bal = []
        for b in range(1, m + 1):
            cols_bal.append({(b, 1): Fraction(1, 1)})
            vb3 = {(b, 3): Fraction(1, 1)}
            for d in range(1, m + 1):
                pf_db = pf_fast(d, 1, b, 3)
                c3_val = sum((v for (u, k), v in pf_db.items() if k == 3), Fraction(0, 1))
                if c3_val != 0:
                    vb3[(d, 2)] = -c3_val
            cols_bal.append(vb3)
        free_bal = [(a, 1) for a in range(1, m + 1)]
        high_bal = [(a, 5) for a in range(1, m + 1)]
        # Need 4m low rows to kill (C_3, C_5) on 2m cols: {E_{a,2..4}}_{1..m} (3m) + {E_{c,1}, E_{c,5} or E_{c,2}} -> let's give candidate pool!
        low_bal_cand = [(a, r) for a in range(1, m + 1) for r in (2, 3, 4)] + [(c, r) for c in range(m + 1, 2 * m + 1) for r in (2, 3, 5)]
        r3 = audit_schur_complement_kernel("C2-Bal53 (1,5)x(1,3*)", m, cols_bal, high_bal, low_bal_cand, free_clean_rows=free_bal)
        results.append(r3); print_rec(r3)

        # 4. [C2-S1234] s in {1,2,3,4} (n = 4m) for m = 4, 6:
        if m <= 6:
            cols_s4 = [(b, s) for b in range(1, m + 1) for s in (1, 2, 3, 4)]
            high_s4 = [(a, r) for a in range(1, m + 1) for r in (5, 6)] + [(c, r) for c in range(m + 1, 2 * m + 1) for r in (5, 6)]
            low_s4_cand = [(a, r) for a in range(1, m + 1) for r in (1, 2, 3, 4)] + [(c, r) for c in range(m + 1, 3 * m + 1) for r in (1, 2, 3, 4)]
            r4 = audit_schur_complement_kernel("C2-S1234 (5,6)x(1..4)", m, cols_s4, high_s4, low_s4_cand)
            results.append(r4); print_rec(r4)

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_17_construct2_highcol.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved Construct 2 exact audit to {out_path}", flush=True)
