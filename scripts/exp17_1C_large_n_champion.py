"""
精测 Variant 1C (列约束无列外围幺模核) 在单区间 {3, 4} 上大尺度 n = 16, 24, 32, 40, 48, 56 的收敛极限:
对比:
  - 1C [0% ord6, out=E12]   (r7/n = 0.50, 完全砍掉 6 阶行, 外围双行 {E1, E2})
  - 1C [33% ord6, out=E12]  (r7/n = 0.667, X_max = 2/3, 黄金无平凡水分分界点!)
  - 1C [50% ord6, out=E12]  (r7/n = 0.75, X_max = 0.625)
以及在纯天然探针 p = 67 上的零干预验证!
"""
import json
from exp17_construct3_opt_and_1C import (
    make_variant_1C_rows_cols,
    audit_with_trivial_decomposition,
    I_34_IVALS,
    I_34_JUMPS,
    snf_general_step_pM,
)

if __name__ == "__main__":
    recs = []
    print("=== [1] Pure Natural p = 67 (|S_67|=6, ZERO intervention) Check on Variant 1C ===", flush=True)
    for tag, mc, md in [("0% ord6 (n=16)", 8, 0), ("33% ord6 (n=12)", 6, 2), ("50% ord6 (n=16)", 8, 4)]:
        U_r, C_c, mpole = make_variant_1C_rows_cols(mc, md, outer_max_ord=2)
        pos67, neg67, _ = snf_general_step_pM(U_r, C_c, I_34_IVALS, I_34_JUMPS, 67, inject_W7=False)
        print(f"  Variant 1C {tag:18s} (max_pole={mpole:2d}): PURE NATURAL SNF_67 = (+{pos67}, -{neg67}) (expected +{2*mc - 6}, -0)!", flush=True)
        assert pos67 == 2 * mc - 6 and neg67 == 0

    print("\n=== [2] Large-n Convergence of Variant 1C on Single Interval {3, 4} for B_{p-7} ===", flush=True)
    specs = [
        # 0% ord6 (m1_d = 0, r7/n = 50%):
        ("1C [0% ord6, r7=50%] n=16",   8,  0, 2),
        ("1C [0% ord6, r7=50%] n=24",  12,  0, 2),
        ("1C [0% ord6, r7=50%] n=32",  16,  0, 2),
        ("1C [0% ord6, r7=50%] n=40",  20,  0, 2),
        ("1C [0% ord6, r7=50%] n=48",  24,  0, 2),
        # 33.3% ord6 (m1_d = m_col/3, r7/n = 66.7%, X_max = 2/3):
        ("1C [33% ord6, r7=67%] n=12",  6,  2, 2),
        ("1C [33% ord6, r7=67%] n=24", 12,  4, 2),
        ("1C [33% ord6, r7=67%] n=36", 18,  6, 2),
        ("1C [33% ord6, r7=67%] n=48", 24,  8, 2),
        # 50% ord6 (m1_d = m_col/2, r7/n = 75%, X_max = 0.625):
        ("1C [50% ord6, r7=75%] n=16",  8,  4, 2),
        ("1C [50% ord6, r7=75%] n=32", 16,  8, 2),
        ("1C [50% ord6, r7=75%] n=48", 24, 12, 2),
    ]
    for lbl, mc, md, oo in specs:
        U_r, C_c, mpole = make_variant_1C_rows_cols(mc, md, outer_max_ord=oo)
        r = audit_with_trivial_decomposition(lbl, U_r, C_c, mpole, I_34_IVALS)
        if r:
            recs.append(r)

    out_p = str(__import__("pathlib").Path(__file__).resolve().parent / "out_17_1C_large_n.json")
    with open(out_p, "w", encoding="utf-8") as f:
        json.dump(recs, f, indent=2)
    print(f"Saved to {out_p}", flush=True)
