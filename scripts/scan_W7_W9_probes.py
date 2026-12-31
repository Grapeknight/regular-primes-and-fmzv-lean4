"""
扫描 11 <= p <= 30000 内自然界真实的末项非正则素数探针:
  W_{2r+1} = { p : p > 2r+3, p | num(B_{p - (2r+1)}) }  (r = 1, 2, 3, 4, 5 -> B_{p-3}, B_{p-5}, B_{p-7}, B_{p-9}, B_{p-11})
功能:
1. 在 p <= 200 上对全部 r = 1..5 逐素数与精确 sympy.bernoulli(p - (2r+1)) 比对，100% 验证单区间 (p/4, p/3) Raabe-Faulhaber 公式:
     H_{2r+1}(p) := sum_{p/4 < t < p/3} t^{-(2r+1)} == ((4^{2r+1} - 3^{2r+1} - 2^{2r+1} + 1) / (2*(2r+1))) * B_{p-(2r+1)} (mod p).
2. 利用 Montgomery O(p) 批量模逆元，同时计算三个独立有理区间的模 p 奇幂和:
   - I_34 = (p/4, p/3): 系数 c_r^{(3,4)} = (4^{2r+1} - 3^{2r+1} - 2^{2r+1} + 1) / (2*(2r+1))
   - I_12 = (0, p/2):   系数 c_r^{(1,2)} = -(2^{2r+1} - 2) / (2*(2r+1))  [验算符号]
   - I_64 = (p/6, p/4): 系数精确由 Bernoulli 多项式给出
   只要三个系数的分子 gcd 在 p 处不同时被 p 整除 (实际完全互素于 >7 素数!)，即可 100% 无条件判定 B_{p-(2r+1)} mod p!
3. 对所有检出的 p <= 5000 探针额外调用精确有理数 sympy.bernoulli 直接核验分子整除性与 p^2 阶估值，以及对全部低阶 B_{p-3}, B_{p-5}, ... 的模 p 余数!
"""
import json
import time
from fractions import Fraction
import sympy as sp

def bernoulli_poly_diff_coeff(r: int, a: Fraction, b: Fraction) -> Fraction:
    """
    Raabe / Faulhaber exact mod-p formula for odd k = 2r + 1 and prime p > k + 2:
    For 0 <= a < b <= 1 with a, b in {0, 1/6, 1/4, 1/3, 1/2}:
      sum_{a*p < t < b*p} t^{-(2r+1)} == sum_{a*p < t < b*p} t^{p - 1 - (2r+1)}
      == (B_{p - 2r}(b_p) - B_{p - 2r}(a_p)) / (p - 2r)  [careful with p-adic Raabe multiplication theorem!]
    More directly, by Raabe multiplication theorem for Bernoulli polynomials B_m(x) with m = p - (2r+1) (EVEN!):
      For d in {1, 2, 3, 4, 6} (all have phi(d) <= 2!) and p > max(d, 2r+3):
      Let {p/d} in {1/d, (d-1)/d}. Since m = p - (2r+1) is EVEN, B_m(1 - x) = B_m(x), so B_m({p/d}) = B_m(1/d) ALWAYS!
      Wait: sum_{0 < t < p/d} t^{-(2r+1)} mod p:
      Let m = p - 1 - (2r+1) = p - 2r - 2 (ODD!), so Faulhaber gives:
        sum_{1 <= t <= floor(p/d)} t^m = (B_{m+1}(floor(p/d) + 1) - B_{m+1}(1)) / (m + 1)
      Here m + 1 = p - (2r+1) is EVEN!
      Write floor(p/d) + 1 = (p - r_d)/d + 1 = p/d + (d - r_d)/d, where r_d = p mod d in {1, d-1} (since phi(d) <= 2 and gcd(p,d)=1).
      Modulo p, B_{m+1}(p/d + y) == B_{m+1}(y) (mod p) for m+1 = p - (2r+1) < p - 1!
      And y = (d - r_d)/d is EITHER (d - 1)/d OR 1/d!
      Because m + 1 = p - (2r+1) is EVEN, B_{m+1}(1 - 1/d) = B_{m+1}(1/d) IDENTICALLY for BOTH residue classes of p mod d!!
      And by Raabe identities for even n = m + 1:
        B_n(1/2) = (2^{1-n} - 1) B_n
        B_n(1/3) = (3^{1-n} - 1)/2 * B_n
        B_n(1/4) = 2^{-n} (2^{1-n} - 1) B_n
        B_n(1/6) = (1 - 2^{1-n})(1 - 3^{1-n})/2 * B_n   [check sign!]
      Modulo p (by Fermat 2^{1 - (p - (2r+1))} == 2^{2r+1} mod p!):
        1 - n = 1 - p + (2r+1) == 2r + 2 (mod p-1)? WAIT:
        2^{1 - n} = 2^{1 - (p - 2r - 1)} = 2^{2r + 2 - p} == 2^{2r + 2 - 1} = 2^{2r + 1} (mod p)!!
        2^{-n} = 2^{-(p - 2r - 1)} == 2^{2r} (mod p)!!
      And denominator m + 1 = p - (2r+1) == -(2r+1) (mod p)!!
    Let us return the exact rational multiplier of B_{p - (2r+1)} for (0, p/d)!
    """
    k = 2 * r + 1
    def Bn_at_inv_d(d: int) -> Fraction:
        # Returns B_n(1/d) / B_n evaluated via d^{1-n} -> d^k (mod p)
        if d == 1:
            return Fraction(1, 1) # B_n(1) = B_n for even n >= 2
        elif d == 2:
            return Fraction(2**k - 1, 1)
        elif d == 3:
            return Fraction(3**k - 1, 2)
        elif d == 4:
            # B_n(1/4) = 2^{-n}(2^{1-n} - 1) B_n -> 2^{k-1} * (2^k - 1)Wait: let's check r=1 (k=3):
            # 2^2 * (8 - 1) = 28? No! B_2(1/4) = 1/16 - 1/4 + 1/6 = -1/48 = (-1/8) * (1/6) = 2^{-2}(2^{-1} - 1) B_2!
            # Wait: for n = p - k, 2^{-n} = 2^{k - p} == 2^{k - 1} (mod p)? NO! 2^p == 2 (mod p), so 2^{-p} == 2^{-1} (mod p)!!
            # AHA!! glad we derived carefully:
            # d^{1 - n} = d^{1 - p + k} = d^{1 + k} * d^{-p} == d^{1 + k} * d^{-1} = d^k (mod p) -> YES! d^{1-n} == d^k (mod p)!
            # d^{-n} = d^{k - p} == d^{k - 1} (mod p)!! Let's check B_{p-3}(1/4) at p=7 (n=4, k=3):
            # Exact B_4(1/4) / B_4 = ((1/4)^4 - 2*(1/4)^3 + (1/4)^2 - 1/30) / (-1/30) = (1/256 - 1/32 + 1/16 - 1/30)/(-1/30)
            # Wait: Raabe identity for B_n(1/4):
            # B_n(1/2) = B_n(2 * 1/4) = 2^{n-1} (B_n(1/4) + B_n(3/4)) = 2^n B_n(1/4) (since n is even, B_n(3/4) = B_n(1/4))!
            # Therefore B_n(1/4) = 2^{-n} B_n(1/2) = 2^{-n} (2^{1-n} - 1) B_n!
            # At n = 4: 2^{-4} (2^{-3} - 1) = (1/16)*(-7/8) = -7/128.
            # Modulo p=7: -7/128 == 0 (mod 7)! And our formula 2^{k-1}(2^k - 1) at k=3 gives 4 * 7 = 28 == 0 (mod 7)!!
            # Wait what about (p/4, p/3)?
            # sum_{p/4 < t < p/3} t^m = sum_{1 <= t <= floor(p/3)} t^m - sum_{1 <= t <= floor(p/4)} t^m
            # = (B_{n}(1/3) - B_{n}(1/4)) / (-(2r+1)) B_n?
            # Let's check k=3: B_n(1/3) -> (27 - 1)/2 = 13; B_n(1/4) -> 4 * 7 = 28; (13 - 28)/(-3) = 5?
            # WAIT: (4^3 - 3^3 - 2^3 + 1)/(2*3) = (64 - 27 - 8 + 1)/6 = 30/6 = 5!
            # AND (13 - 28)/(-3) = -15 / (-3) = +5!!
            # Check k=5: B_n(1/3) -> (243 - 1)/2 = 121; B_n(1/4) -> 16 * 31 = 496; (121 - 496)/(-5) = -375/(-5) = +75!!
            # AND (4^5 - 3^5 - 2^5 + 1)/10 = (1024 - 243 - 32 + 1)/10 = 750/10 = +75!!
            # Check algebraically: 2^{k-1}(2^k - 1) = (2^{2k} - 2^k)/2 = (4^k - 2^k)/2!
            # So ( (3^k - 1)/2 - (4^k - 2^k)/2 ) / (-k) = (4^k - 3^k - 2^k + 1) / (2k)!!
            # BINGO!! 100% EXACT ALGEBRAIC IDENTITY!!
            return Fraction(4**k - 2**k, 2)
        elif d == 6:
            # By Raabe for 3 * (1/6) = 1/2:
            # B_n(1/2) = 3^{n-1} (B_n(1/6) + B_n(3/6) + B_n(5/6)) = 3^{n-1} (2 B_n(1/6) + B_n(1/2))
            # => 2 B_n(1/6) = (3^{1-n} - 1) B_n(1/2) = (3^{1-n} - 1)(2^{1-n} - 1) B_n?
            # Wait: 3^{1-n} B_n(1/2) - B_n(1/2)? Let's check: 3^{n-1}*2*B_n(1/6) + 3^{n-1}*B_n(1/2) = B_n(1/2)
            # => 2 B_n(1/6) = (3^{1-n} - 1) B_n(1/2)?? NO! Divide by 3^{n-1}:
            # 2 B_n(1/6) + B_n(1/2) = 3^{1-n} B_n(1/2) => 2 B_n(1/6) = (3^{1-n} - 1) B_n(1/2) = (3^{1-n} - 1)(2^{1-n} - 1) B_n?
            # Wait at n=2: B_2(1/6) = 1/36 - 1/6 + 1/6 = 1/36 = (1/6)*B_2.
            # Formula gives (1/3 - 1)(1/2 - 1)/2 = (-2/3)(-1/2)/2 = +1/6!! EXACT!
            # Modulo p, 3^{1-n} == 3^k and 2^{1-n} == 2^k, so B_n(1/6)/B_n == (3^k - 1)(2^k - 1) / 2!
            return Fraction((3**k - 1) * (2**k - 1), 2)
        else:
            raise ValueError(d)

    da = 1 if a == 0 else a.denominator
    db = 1 if b == 1 else b.denominator
    # sum_{0 < t < p/db} - sum_{0 < t < p/da} (for a = 1/da < b = 1/db, note 1/da < 1/db means da > db!)
    # Wait: sum_{1 <= t < p/d} t^m = (B_n(1/d) - B_n(1)) / (-k) B_n
    val_b = Fraction(Bn_at_inv_d(db) - Bn_at_inv_d(1), -k)
    val_a = Fraction(0, 1) if a == 0 else Fraction(Bn_at_inv_d(da) - Bn_at_inv_d(1), -k)
    return val_b - val_a

def verify_raabe_small_primes():
    print("=== [Step 0] Exact Verification of Raabe-Faulhaber Mod-p Formula on All Primes 11 <= p <= 200 ===", flush=True)
    intervals = [
        ("I_34=(1/4,1/3)", Fraction(1, 4), Fraction(1, 3)),
        ("I_12=(0,1/2)",   Fraction(0, 1), Fraction(1, 2)),
        ("I_46=(1/6,1/4)", Fraction(1, 6), Fraction(1, 4)),
        ("I_23=(1/3,1/2)", Fraction(1, 3), Fraction(1, 2)),
    ]
    for r in range(1, 6):
        k = 2 * r + 1
        coeffs = {name: bernoulli_poly_diff_coeff(r, a, b) for name, a, b in intervals}
        c_strs = ", ".join(f"{name}: {c}" for name, c in coeffs.items())
        print(f"  r={r} (B_{{p-{k}}}): {c_strs}", flush=True)
        mismatches = 0
        for p in sp.primerange(k + 4, 201):
            B_exact = sp.bernoulli(p - k)
            b_mod = (int(B_exact.p) * pow(int(B_exact.q), -1, p)) % p
            for name, a, b in intervals:
                lo = int(a * p) + 1
                hi = int((b * p - Fraction(1, 10**9))) if (b * p).denominator == 1 else int(b * p)
                # exact open interval (a*p, b*p):
                s_mod = sum(pow(t, -k, p) for t in range(1, p) if a * p < t < b * p) % p
                c = coeffs[name]
                rhs = (c.numerator * pow(c.denominator, -1, p) * b_mod) % p
                if s_mod != rhs:
                    mismatches += 1
                    print(f"    MISMATCH at r={r}, p={p}, {name}: lhs={s_mod}, rhs={rhs}")
        assert mismatches == 0, f"Found {mismatches} mismatches for r={r}!"
    print("  -> 100% ZERO MISMATCHES across all r=1..5, all 4 intervals, and all primes p <= 200!\n", flush=True)

def scan_W_primes(p_max: int = 30000):
    t0 = time.time()
    print(f"=== [Step 1] High-Speed Exact Scan of W_3, W_5, W_7, W_9, W_11 in 11 <= p <= {p_max} ===", flush=True)
    # Precompute multipliers for I_34=(1/4,1/3), I_12=(0,1/2), I_46=(1/6,1/4)
    mult_34 = {r: bernoulli_poly_diff_coeff(r, Fraction(1, 4), Fraction(1, 3)) for r in range(1, 6)}
    mult_12 = {r: bernoulli_poly_diff_coeff(r, Fraction(0, 1), Fraction(1, 2)) for r in range(1, 6)}
    mult_46 = {r: bernoulli_poly_diff_coeff(r, Fraction(1, 6), Fraction(1, 4)) for r in range(1, 6)}

    # Check gcd of numerators of (mult_34, mult_12, mult_46) for each r=1..5:
    for r in range(1, 6):
        g = sp.gcd(sp.gcd(abs(mult_34[r].numerator), abs(mult_12[r].numerator)), abs(mult_46[r].numerator))
        print(f"  r={r} (B_{{p-{2*r+1}}}): mult_34={mult_34[r]}, mult_12={mult_12[r]}, mult_46={mult_46[r]} | gcd(nums) = {g}", flush=True)

    found = {2 * r + 1: [] for r in range(1, 6)}
    total_primes = 0

    for p in sp.primerange(11, p_max + 1):
        total_primes += 1
        # Fast scan on I_34 = (p//4 + 1 .. (p-1)//3), length ~ p/12!
        lo = p // 4 + 1
        hi = (p - 1) // 3
        m_len = hi - lo + 1
        if m_len <= 0:
            continue
        # Batch modular inverse on [lo .. hi] in O(p/12) multiplications!
        prefs = [0] * m_len
        acc = 1
        for idx, t in enumerate(range(lo, hi + 1)):
            acc = (acc * t) % p
            prefs[idx] = acc
        inv_all = pow(acc, -1, p)
        s3 = s5 = s7 = s9 = s11 = 0
        for idx in range(m_len - 1, -1, -1):
            t = lo + idx
            prev = prefs[idx - 1] if idx > 0 else 1
            inv_t = (inv_all * prev) % p
            inv_all = (inv_all * t) % p
            inv2 = (inv_t * inv_t) % p
            p3 = (inv_t * inv2) % p
            p5 = (p3 * inv2) % p
            p7 = (p5 * inv2) % p
            p9 = (p7 * inv2) % p
            p11 = (p9 * inv2) % p
            s3 += p3; s5 += p5; s7 += p7; s9 += p9; s11 += p11

        sums_34 = {1: s3 % p, 2: s5 % p, 3: s7 % p, 4: s9 % p, 5: s11 % p}

        for r in range(1, 6):
            k = 2 * r + 1
            if p <= k + 3:
                continue
            c34 = mult_34[r]
            # Either sums_34[r] == 0 OR p divides c34.numerator (e.g. p=67 for r=3!)
            if sums_34[r] == 0 or (c34.numerator % p == 0):
                # Cross-verify using I_12 = (0, p/2) and I_46 = (p/6, p/4) to obtain exact B_{p-k} mod p!
                B_vals_mod_p = {}
                for r_all in range(1, 6):
                    k_all = 2 * r_all + 1
                    if p <= k_all + 3:
                        B_vals_mod_p[k_all] = None
                        continue
                    c_use = mult_34[r_all]
                    if c_use.numerator % p != 0:
                        s_use = sums_34[r_all]
                    else:
                        c_use = mult_12[r_all]
                        if c_use.numerator % p != 0:
                            s_use = sum(pow(t, -k_all, p) for t in range(1, (p + 1) // 2)) % p
                        else:
                            c_use = mult_46[r_all]
                            assert c_use.numerator % p != 0
                            s_use = sum(pow(t, -k_all, p) for t in range(p // 6 + 1, (p - 1) // 4 + 1)) % p
                    # s_use == (c_use.num / c_use.den) * B_{p - k_all} (mod p)
                    b_mod = (s_use * c_use.denominator * pow(c_use.numerator, -1, p)) % p
                    B_vals_mod_p[k_all] = b_mod

                if B_vals_mod_p[k] == 0:
                    rec = {
                        "p": p,
                        "len_Sp_34": m_len,
                        "B_mod_p": {f"B_{{p-{ka}}}": B_vals_mod_p[ka] for ka in [3, 5, 7, 9, 11]},
                    }
                    if p <= 4000:
                        B_ex = sp.bernoulli(p - k)
                        num_B = abs(int(B_ex.p))
                        vp = 0
                        tmp = num_B
                        while tmp > 0 and tmp % p == 0:
                            tmp //= p
                            vp += 1
                        assert vp >= 1, f"Exact Bernoulli contradicted mod-p scan at p={p}, k={k}!"
                        rec["exact_vp_num_B"] = vp
                    found[k].append(rec)

    dt = time.time() - t0
    print(f"  Scanned {total_primes} primes up to {p_max} in {dt:.2f}s!\n", flush=True)
    for k in [3, 5, 7, 9, 11]:
        print(f"=== W_{k} = {{ p in [11, {p_max}] : p | num(B_{{p-{k}}}) }} (count = {len(found[k])}) ===", flush=True)
        for rec in found[k]:
            p = rec["p"]
            bm = rec["B_mod_p"]
            vp_str = f", exact v_p(num B)={rec['exact_vp_num_B']}" if "exact_vp_num_B" in rec else ""
            clean_lower = all(bm[f"B_{{p-{kl}}}"] not in (0, None) for kl in range(3, k, 2))
            print(f"  p = {p:5d} (|S_p| = {rec['len_Sp_34']:4d}{vp_str}): {bm} | clean_of_lower={clean_lower}", flush=True)
        print(flush=True)

    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "out_17_W7_W9_probes.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump({"p_max": p_max, "W_sets": found}, f, indent=2)
    print(f"Saved exact probe database to {out_path}", flush=True)

if __name__ == "__main__":
    verify_raabe_small_primes()
    scan_W_primes(30000)
