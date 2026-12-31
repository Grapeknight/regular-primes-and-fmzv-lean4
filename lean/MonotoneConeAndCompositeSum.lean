/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib
import IndependentTargets

/-!
# 单调伯努利乘积锥 $S_0$-整性等价准则与复合模互素半区间奇次幂和欧拉因子分解定理 (`MonotoneConeAndCompositeSum`)

本模块仅依赖纯 `Mathlib` 与 `IndependentTargets`，以**零 `sorry`、零自定义 `axiom`、零 `native_decide`**
的最高形式化标准，完整机械化证明第 23 卷（`notes/23_Direct_RegularPrimes_Cone_SmoothPrimes_and_FirstMoment.md` §1）
及复合模半区间奇次幂和的两大核心算术定理体系：

1. **单调非递增伯努利乘积锥 $\mathcal{P}(\boldsymbol{w})$ 的阿贝尔分解、局部极点/零点吸收与正则素数无穷性充要等价定理**：
   - 基于 `Bernoulli.vonStaudt_clausen` 建立有理数 `p`-局部整环 $\mathbb{Z}_{(p)}$ 的整元、可逆元、局部零点与
     一阶单极点精细代数工具，无条件证明偶伯努利数分母无平方因子 `¬ (p ^ 2 ∣ (bernoulli (2 * j)).den)`、
     `2 ∣ (bernoulli (2 * j)).den` 及 `bernoulli (2 * j) ≠ 0`（`∀ j ≥ 1`）；
   - 定义偶伯努利前缀积 `bernoulliPrefixProd` 与单调乘积锥 `monotoneBernoulliProd`，严格证明**阿贝尔分部求积恒等式**
     `monotoneBernoulliProd_eq_prefix_pow_prod`；
   - **正则素数分母暴露与第一周期无条件判别定理**：无条件证明对任意奇素数 `p ≥ 3`，
     `p ∈ bernoulliRegularPrimes ↔ p ∣ (bernoulliPrefixProd ((p - 1) / 2)).den`，并由此导出完全无需高周期
     Kummer 同余的 **100% 无条件充要等价定理** `infinite_bernoulliRegularPrimes_iff_unbounded_first_period_cone_den`；
   - **不规则素数全周期零点吸收定理与全锥 $S_0$-整性充要判据**：在全周期零点命中性质 `HasPeriodicIrregularHit`
     （及 `PeriodicIrregularZeroProperty`）下，证明每个周期块内先到达的不规则零点凭借单调权
     `w (r * m_p + a) ≥ w ((r + 1) * m_p)` 完全吸收末端 1 阶极点，使 `p.Coprime (monotoneBernoulliProd N w).den`
     恒成立；进而证明 `infinite_bernoulliRegularPrimes_iff_not_exists_finite_S0_cone` 并与类群版
     `IndependentTargets.RegularPrimeConjecture` 双向桥接。

2. **复合模互素半区间奇次幂和的欧拉因子分解定理（全新算术恒等式）**：
   - 定义整数环上的互素半区间幂和 `coprimeHalfOddSumInt` 与模 `m` 剩余环上的 `coprimeHalfOddSum`；
   - 纯初等无条件证明**一步欧拉因子乘法递推主引理** `coprimeHalfOddSumInt_mul_odd_mul_prime_mod`，并由此导出：
     * 二素数左因子同余定理 `coprimeHalfOddSum_mul_prime_mod_left`：对任意互异奇素数 `p, q` 与任意 `d : ℕ`，
       `(coprimeHalfOddSumInt (p * q) (2 * d + 1) : ZMod p) = (1 - (q : ZMod p) ^ (2 * d + 1)) * (coprimeHalfOddSumInt p (2 * d + 1) : ZMod p)`；
     * 对称右因子定理 `coprimeHalfOddSum_mul_prime_mod_right` 与 `ZMod (p * q)` 中国剩余定理合并版 `coprimeHalfOddSum_mul_prime_crt`；
     * 任意有限个互异奇素数之积 $\prod_{q \in S} q$ 的欧拉因子乘积归纳推广定理 `coprimeHalfOddSumInt_prime_mul_finset_prod_mod`
       与 `coprimeHalfOddSumInt_finset_prod_mod_of_mem`。
-/

open Finset Nat
open IndependentTargets

namespace MonotoneConeAndCompositeSum

/-! ## 1. 有理数 `p`-局部整环（整元、可逆元、局部零点与一阶单极点）精确代数工具 -/

/-- 有理数 `q` 是 `p`-局部整的（`q ∈ ℤ_{(p)}`）：`p` 与既约分母 `q.den` 互素。 -/
def IsPLocalInt (p : ℕ) (q : ℚ) : Prop :=
  p.Coprime q.den

/-- 有理数 `q` 是 `p`-局部可逆元（`q ∈ ℤ_{(p)}ˣ`）：既约分母与 `p` 互素且既约分子不被 `p` 整除。 -/
def IsPLocalUnit (p : ℕ) (q : ℚ) : Prop :=
  p.Coprime q.den ∧ ¬ (p : ℤ) ∣ q.num

/-- 有理数 `q` 在 `ℤ_{(p)}` 中模 `p` 同余于 `0`（`q ∈ p ℤ_{(p)}`）：分母与 `p` 互素且分子被 `p` 整除。 -/
def IsPLocalZero (p : ℕ) (q : ℚ) : Prop :=
  p.Coprime q.den ∧ (p : ℤ) ∣ q.num

/-- 有理数 `q` 在素数 `p` 处具有恰好一阶单极点（`v_p(q) = -1`）：`(p : ℚ) * q` 是 `p`-局部可逆元。 -/
def IsPSimplePole (p : ℕ) (q : ℚ) : Prop :=
  IsPLocalUnit p ((p : ℚ) * q)

/-- 有理数 `q` 是关于有限素数集 `S₀` 的 `$S_0$-整数`（`q ∈ ℤ_{S₀}`）：其既约分母的素因子全属于 `S₀`。 -/
def IsSInt (S₀ : Finset ℕ) (q : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q.den → p ∈ S₀

theorem isPLocalInt_iff_not_dvd_den {p : ℕ} (hp : p.Prime) (q : ℚ) :
    IsPLocalInt p q ↔ ¬ p ∣ q.den :=
  hp.coprime_iff_not_dvd

theorem IsPLocalUnit.isPLocalInt {p : ℕ} {q : ℚ} (h : IsPLocalUnit p q) :
    IsPLocalInt p q :=
  h.1

theorem IsPLocalZero.isPLocalInt {p : ℕ} {q : ℚ} (h : IsPLocalZero p q) :
    IsPLocalInt p q :=
  h.1

theorem ne_zero_of_isPLocalUnit {p : ℕ} {q : ℚ} (h : IsPLocalUnit p q) : q ≠ 0 := by
  intro h0
  apply h.2
  rw [h0]
  simp

theorem not_prime_int_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ (1 : ℤ) := by
  intro h
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)

/-- 分数表示转 `IsPLocalInt`：若素数 `p ∤ b` 且 `q = a / b`，则 `p.Coprime q.den`。 -/
theorem isPLocalInt_of_eq_div {p : ℕ} (hp : p.Prime) {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    IsPLocalInt p q := by
  rw [isPLocalInt_iff_not_dvd_den hp]
  intro hdvd
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0
    exact hb (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _)
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcross_rat : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    exact (div_eq_div_iff hden0 hb0).mp h1
  have hcross : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hcross_rat
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_rhs : (p : ℤ) ∣ a * (q.den : ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdvd) a
  rw [← hcross] at hdvd_rhs
  have hdvd_num : (p : ℤ) ∣ q.num := (hp_int.dvd_or_dvd hdvd_rhs).resolve_right hb
  have hdvd_abs : p ∣ q.num.natAbs := Int.natCast_dvd.mp hdvd_num
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hdvd_abs hdvd q.reduced

/-- 分数表示转 `IsPLocalZero`：若素数 `p ∤ b`、`p ∣ a` 且 `q = a / b`，则 `IsPLocalZero p q`。 -/
theorem isPLocalZero_of_eq_div {p : ℕ} (hp : p.Prime) {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (ha : (p : ℤ) ∣ a) (hq : q = (a : ℚ) / (b : ℚ)) :
    IsPLocalZero p q := by
  refine ⟨isPLocalInt_of_eq_div hp hb hq, ?_⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0
    exact hb (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _)
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcross_rat : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    exact (div_eq_div_iff hden0 hb0).mp h1
  have hcross : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hcross_rat
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_rhs : (p : ℤ) ∣ a * (q.den : ℤ) := dvd_mul_of_dvd_left ha (q.den : ℤ)
  rw [← hcross] at hdvd_rhs
  exact (hp_int.dvd_or_dvd hdvd_rhs).resolve_right hb

theorem isPLocalInt_intCast (p : ℕ) (z : ℤ) : IsPLocalInt p (z : ℚ) := by
  unfold IsPLocalInt
  simp

theorem isPLocalInt_natCast (p : ℕ) (n : ℕ) : IsPLocalInt p (n : ℚ) := by
  simpa using isPLocalInt_intCast p (n : ℤ)

theorem isPLocalInt_one (p : ℕ) : IsPLocalInt p 1 := by
  simpa using isPLocalInt_intCast p 1

theorem isPLocalInt_neg {p : ℕ} {x : ℚ} (hx : IsPLocalInt p x) : IsPLocalInt p (-x) := by
  unfold IsPLocalInt at hx ⊢
  simpa using hx

theorem isPLocalInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPLocalInt p x) (hy : IsPLocalInt p y) :
    IsPLocalInt p (x + y) := by
  have hbx : ¬ (p : ℤ) ∣ (x.den : ℤ) :=
    by exact_mod_cast ((isPLocalInt_iff_not_dvd_den hp x).mp hx)
  have hby : ¬ (p : ℤ) ∣ (y.den : ℤ) :=
    by exact_mod_cast ((isPLocalInt_iff_not_dvd_den hp y).mp hy)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hbxy : ¬ (p : ℤ) ∣ (x.den : ℤ) * (y.den : ℤ) :=
    fun h => (hp_int.dvd_or_dvd h).elim hbx hby
  apply isPLocalInt_of_eq_div hp hbxy
    (a := x.num * (y.den : ℤ) + y.num * (x.den : ℤ))
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  field_simp [hx0, hy0]

theorem isPLocalInt_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPLocalInt p x) (hy : IsPLocalInt p y) :
    IsPLocalInt p (x - y) := by
  rw [sub_eq_add_neg]
  exact isPLocalInt_add hp hx (isPLocalInt_neg hy)

theorem isPLocalInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPLocalInt p x) (hy : IsPLocalInt p y) :
    IsPLocalInt p (x * y) := by
  have hbx : ¬ (p : ℤ) ∣ (x.den : ℤ) :=
    by exact_mod_cast ((isPLocalInt_iff_not_dvd_den hp x).mp hx)
  have hby : ¬ (p : ℤ) ∣ (y.den : ℤ) :=
    by exact_mod_cast ((isPLocalInt_iff_not_dvd_den hp y).mp hy)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hbxy : ¬ (p : ℤ) ∣ (x.den : ℤ) * (y.den : ℤ) :=
    fun h => (hp_int.dvd_or_dvd h).elim hbx hby
  apply isPLocalInt_of_eq_div hp hbxy (a := x.num * y.num)
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  ring

theorem isPLocalInt_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPLocalInt p x) (n : ℕ) :
    IsPLocalInt p (x ^ n) := by
  induction n with
  | zero => exact isPLocalInt_one p
  | succ n ih =>
      rw [pow_succ]
      exact isPLocalInt_mul hp ih hx

theorem isPLocalInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPLocalInt p (f i)) :
    IsPLocalInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPLocalInt_intCast p 0
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isPLocalInt_add hp (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem isPLocalInt_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPLocalInt p (f i)) :
    IsPLocalInt p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPLocalInt_one p
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isPLocalInt_mul hp (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem isPLocalZero_neg {p : ℕ} {x : ℚ} (hx : IsPLocalZero p x) :
    IsPLocalZero p (-x) :=
  ⟨isPLocalInt_neg hx.1, by simpa using hx.2⟩

theorem isPLocalZero_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPLocalZero p x) (hy : IsPLocalZero p y) :
    IsPLocalZero p (x + y) := by
  have hbx : ¬ (p : ℤ) ∣ (x.den : ℤ) :=
    by exact_mod_cast ((isPLocalInt_iff_not_dvd_den hp x).mp hx.1)
  have hby : ¬ (p : ℤ) ∣ (y.den : ℤ) :=
    by exact_mod_cast ((isPLocalInt_iff_not_dvd_den hp y).mp hy.1)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hbxy : ¬ (p : ℤ) ∣ (x.den : ℤ) * (y.den : ℤ) :=
    fun h => (hp_int.dvd_or_dvd h).elim hbx hby
  have hnum : (p : ℤ) ∣ x.num * (y.den : ℤ) + y.num * (x.den : ℤ) :=
    dvd_add (dvd_mul_of_dvd_left hx.2 _) (dvd_mul_of_dvd_left hy.2 _)
  apply isPLocalZero_of_eq_div hp hbxy hnum
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  field_simp [hx0, hy0]

theorem isPLocalZero_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPLocalZero p x) (hy : IsPLocalZero p y) :
    IsPLocalZero p (x - y) := by
  rw [sub_eq_add_neg]
  exact isPLocalZero_add hp hx (isPLocalZero_neg hy)

theorem isPLocalZero_mul_right {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPLocalZero p x) (hy : IsPLocalInt p y) :
    IsPLocalZero p (x * y) := by
  have hbx : ¬ (p : ℤ) ∣ (x.den : ℤ) :=
    by exact_mod_cast ((isPLocalInt_iff_not_dvd_den hp x).mp hx.1)
  have hby : ¬ (p : ℤ) ∣ (y.den : ℤ) :=
    by exact_mod_cast ((isPLocalInt_iff_not_dvd_den hp y).mp hy)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hbxy : ¬ (p : ℤ) ∣ (x.den : ℤ) * (y.den : ℤ) :=
    fun h => (hp_int.dvd_or_dvd h).elim hbx hby
  apply isPLocalZero_of_eq_div hp hbxy (dvd_mul_of_dvd_left hx.2 y.num)
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  ring

theorem isPLocalUnit_one {p : ℕ} (hp : p.Prime) : IsPLocalUnit p 1 :=
  ⟨isPLocalInt_one p, by simpa using not_prime_int_dvd_one hp⟩

theorem isPLocalUnit_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPLocalUnit p x) (hy : IsPLocalUnit p y) :
    IsPLocalUnit p (x * y) := by
  have hloc : IsPLocalInt p (x * y) := isPLocalInt_mul hp hx.1 hy.1
  refine ⟨hloc, ?_⟩
  intro hdvd_num
  have hdx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hdy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hdxy_q : (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ) ≠ 0 := by
    push_cast
    exact mul_ne_zero hdx hdy
  have hdz : ((x * y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x * y).den_nz
  have heq_rat : ((x * y).num : ℚ) / ((x * y).den : ℚ) =
      ((x.num * y.num : ℤ) : ℚ) / (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ) := by
    rw [Rat.num_div_den]
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    ring
  have hcross_rat := (div_eq_div_iff hdz hdxy_q).mp heq_rat
  have hcross : (x * y).num * ((x.den : ℤ) * (y.den : ℤ)) =
      (x.num * y.num) * ((x * y).den : ℤ) := by
    exact_mod_cast hcross_rat
  have hdvd_rhs : (p : ℤ) ∣ (x.num * y.num) * ((x * y).den : ℤ) := by
    rw [← hcross]
    exact dvd_mul_of_dvd_left hdvd_num _
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_dz : ¬ (p : ℤ) ∣ ((x * y).den : ℤ) :=
    by exact_mod_cast ((isPLocalInt_iff_not_dvd_den hp (x * y)).mp hloc)
  have hdvd_xy : (p : ℤ) ∣ x.num * y.num :=
    (hp_int.dvd_or_dvd hdvd_rhs).resolve_right hnot_dz
  exact (hp_int.dvd_or_dvd hdvd_xy).elim hx.2 hy.2

theorem isPLocalUnit_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPLocalUnit p x) (n : ℕ) :
    IsPLocalUnit p (x ^ n) := by
  induction n with
  | zero =>
      rw [pow_zero]
      exact isPLocalUnit_one hp
  | succ n ih =>
      rw [pow_succ]
      exact isPLocalUnit_mul hp ih hx

theorem isPLocalUnit_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPLocalUnit p (f i)) :
    IsPLocalUnit p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPLocalUnit_one hp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isPLocalUnit_mul hp (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- 若 `u + 1` 在 `ℤ_{(p)}` 中模 `p` 为 `0`（即 `u ≡ -1 (mod p)`），则 `u` 必为 `p`-局部可逆元。 -/
theorem isPLocalUnit_of_add_one_isPLocalZero {p : ℕ} (hp : p.Prime) {u : ℚ}
    (h : IsPLocalZero p (u + 1)) :
    IsPLocalUnit p u := by
  have hu_int : IsPLocalInt p u := by
    have hsub : u = (u + 1) - 1 := by ring
    rw [hsub]
    exact isPLocalInt_sub hp h.1 (isPLocalInt_one p)
  refine ⟨hu_int, ?_⟩
  intro hdvd_u
  have hu_zero : IsPLocalZero p u := ⟨hu_int, hdvd_u⟩
  have h1_zero : IsPLocalZero p 1 := by
    have h1 : (1 : ℚ) = (u + 1) - u := by ring
    rw [h1]
    exact isPLocalZero_sub hp h hu_zero
  exact not_prime_int_dvd_one hp (by simpa using h1_zero.2)

/-- 一阶极点交叉乘积辅助等式：`((p : ℚ) * q).num * q.den = p * q.num * ((p : ℚ) * q).den`。 -/
theorem simplePole_cross_eq (p : ℕ) (q : ℚ) :
    ((p : ℚ) * q).num * (q.den : ℤ) = (p : ℤ) * q.num * (((p : ℚ) * q).den : ℤ) := by
  let u : ℚ := (p : ℚ) * q
  have hdu : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hdq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have heq : (u.num : ℚ) / (u.den : ℚ) = (((p : ℤ) * q.num : ℤ) : ℚ) / (q.den : ℚ) := by
    rw [Rat.num_div_den]
    dsimp [u]
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    ring
  have hcross_q := (div_eq_div_iff hdu hdq).mp heq
  have hcross : u.num * (q.den : ℤ) = ((p : ℤ) * q.num) * (u.den : ℤ) := by
    exact_mod_cast hcross_q
  simpa [u, mul_assoc] using hcross

/-- 一阶单极点性质 1：若 `IsPSimplePole p q`，则 `p` 严格整除 `q.den`。 -/
theorem dvd_den_of_isPSimplePole {p : ℕ} (hp : p.Prime) {q : ℚ}
    (hq : IsPSimplePole p q) :
    p ∣ q.den := by
  have hcross := simplePole_cross_eq p q
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_lhs : (p : ℤ) ∣ ((p : ℚ) * q).num * (q.den : ℤ) := by
    rw [hcross, mul_assoc]
    exact dvd_mul_right (p : ℤ) _
  have hdvd_den : (p : ℤ) ∣ (q.den : ℤ) :=
    (hp_int.dvd_or_dvd hdvd_lhs).resolve_left hq.2
  exact Int.natCast_dvd_natCast.mp hdvd_den

/-- 一阶单极点性质 2：若 `IsPSimplePole p q`，则 `p ^ 2` 绝不整除 `q.den`（极点阶数恰好为 `1`）。 -/
theorem not_sq_dvd_den_of_isPSimplePole {p : ℕ} (hp : p.Prime) {q : ℚ}
    (hq : IsPSimplePole p q) :
    ¬ (p ^ 2 ∣ q.den) := by
  intro hdvd2
  have hdvd1 : p ∣ q.den := dvd_den_of_isPSimplePole hp hq
  rcases hdvd2 with ⟨k, hk⟩
  have hcross := simplePole_cross_eq p q
  rw [hk] at hcross
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hcancel : ((p : ℚ) * q).num * (p : ℤ) * (k : ℤ) =
      q.num * (((p : ℚ) * q).den : ℤ) := by
    apply mul_left_cancel₀ hp0
    have hlhs : (p : ℤ) * (((p : ℚ) * q).num * (p : ℤ) * (k : ℤ)) =
        ((p : ℚ) * q).num * (((p ^ 2 * k : ℕ) : ℤ)) := by
      push_cast
      ring
    have hrhs : (p : ℤ) * (q.num * (((p : ℚ) * q).den : ℤ)) =
        (p : ℤ) * q.num * (((p : ℚ) * q).den : ℤ) := by
      ring
    rw [hlhs, hrhs]
    exact hcross
  have hdvd_rhs : (p : ℤ) ∣ q.num * (((p : ℚ) * q).den : ℤ) := by
    rw [← hcancel]
    refine ⟨((p : ℚ) * q).num * (k : ℤ), ?_⟩
    ring
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_du : ¬ (p : ℤ) ∣ (((p : ℚ) * q).den : ℤ) :=
    by exact_mod_cast ((isPLocalInt_iff_not_dvd_den hp ((p : ℚ) * q)).mp hq.1)
  have hdvd_num : (p : ℤ) ∣ q.num := (hp_int.dvd_or_dvd hdvd_rhs).resolve_right hnot_du
  have hdvd_abs : p ∣ q.num.natAbs := Int.natCast_dvd.mp hdvd_num
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hdvd_abs hdvd1 q.reduced

/-- 一阶单极点乘以 `p`-局部可逆元仍为一阶单极点。 -/
theorem isPSimplePole_mul_unit_right {p : ℕ} (hp : p.Prime) {q u : ℚ}
    (hq : IsPSimplePole p q) (hu : IsPLocalUnit p u) :
    IsPSimplePole p (q * u) := by
  unfold IsPSimplePole at hq ⊢
  have heq : (p : ℚ) * (q * u) = ((p : ℚ) * q) * u := by ring
  rw [heq]
  exact isPLocalUnit_mul hp hq hu

/-- **局部零点吸收一阶极点引理**：若 `z` 为 `p`-局部零点（`p ∣ z.num, p ∤ z.den`），
`q` 为 `p` 的一阶单极点，则乘积 `z * q` 是 `p`-局部整的！ -/
theorem isPLocalInt_mul_of_zero_and_simplePole {p : ℕ} (hp : p.Prime) {z q : ℚ}
    (hz : IsPLocalZero p z) (hq : IsPSimplePole p q) :
    IsPLocalInt p (z * q) := by
  rcases hz.2 with ⟨m, hm⟩
  have hnot_dz : ¬ (p : ℤ) ∣ (z.den : ℤ) :=
    by exact_mod_cast ((isPLocalInt_iff_not_dvd_den hp z).mp hz.1)
  have hm_int : IsPLocalInt p ((m : ℚ) / (z.den : ℚ)) :=
    isPLocalInt_of_eq_div hp hnot_dz rfl
  have hrew : z * q = ((m : ℚ) / (z.den : ℚ)) * ((p : ℚ) * q) := by
    conv_lhs => rw [← Rat.num_div_den z, hm]
    push_cast
    ring
  rw [hrew]
  exact isPLocalInt_mul hp hm_int hq.1

/-- **单调幂次零点吸收极点主引理**：若 `z` 为 `p`-局部零点、`q` 为 `p` 的一阶单极点，
且零点权重不小于极点权重（`w_pole ≤ w_zero`），则 `z ^ w_zero * q ^ w_pole` 必为 `p`-局部整的！ -/
theorem isPLocalInt_pow_mul_pow_of_zero_and_simplePole {p : ℕ} (hp : p.Prime) {z q : ℚ}
    (hz : IsPLocalZero p z) (hq : IsPSimplePole p q)
    {w_zero w_pole : ℕ} (hw : w_pole ≤ w_zero) :
    IsPLocalInt p (z ^ w_zero * q ^ w_pole) := by
  have hsplit : w_zero = w_pole + (w_zero - w_pole) := (Nat.add_sub_of_le hw).symm
  have halg : z ^ w_zero * q ^ w_pole = (z * q) ^ w_pole * z ^ (w_zero - w_pole) := by
    conv_lhs => rw [hsplit, pow_add]
    rw [mul_pow]
    ring
  rw [halg]
  exact isPLocalInt_mul hp
    (isPLocalInt_pow hp (isPLocalInt_mul_of_zero_and_simplePole hp hz hq) w_pole)
    (isPLocalInt_pow hp hz.1 (w_zero - w_pole))

/-! ## 2. `Bernoulli.vonStaudt_clausen` 局部极点/整性二分定理与偶伯努利数恒非零性 -/

/-- 由 `Bernoulli.vonStaudt_clausen` 导出：对任意素数 `p` 与 `j ≥ 1`，若 `¬ ((p - 1) ∣ 2 * j)`，
则 `bernoulli (2 * j)` 是 `p`-局部整的（`p.Coprime (bernoulli (2 * j)).den`）。 -/
theorem bernoulli_even_isPLocalInt_of_not_dvd {p j : ℕ} (hp : p.Prime) (_hj : 1 ≤ j)
    (hndvd : ¬ (p - 1) ∣ 2 * j) :
    IsPLocalInt p (bernoulli (2 * j)) := by
  rcases Bernoulli.vonStaudt_clausen j with ⟨z, hz⟩
  have heq : bernoulli (2 * j) = (z : ℚ) -
      ∑ q ∈ (Finset.range (2 * j + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * j),
        (1 : ℚ) / (q : ℚ) := by
    linarith
  rw [heq]
  apply isPLocalInt_sub hp (isPLocalInt_intCast p z)
  apply isPLocalInt_sum hp
  intro q hq
  simp only [Finset.mem_filter] at hq
  rcases hq with ⟨_, hq_prime, hqdvd⟩
  have hqp : q ≠ p := fun heq_qp => hndvd (heq_qp ▸ hqdvd)
  have hnot_q : ¬ (p : ℤ) ∣ (q : ℤ) := by
    exact_mod_cast (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq_prime).mpr hqp.symm))
  exact isPLocalInt_of_eq_div hp hnot_q (a := 1) (b := (q : ℤ)) (by simp)

/-- 由 `Bernoulli.vonStaudt_clausen` 导出极点残数同余：对任意素数 `p`（含 `p = 2`）与 `j ≥ 1`，
若 `(p - 1) ∣ 2 * j`，则 `(p : ℚ) * bernoulli (2 * j) + 1` 在 `ℤ_{(p)}` 中模 `p` 同余于 `0`
（即 `p * B_{2j}` 为 `p`-局部整且模 `p` 余 `-1`）。 -/
theorem bernoulli_even_pole_residue_mod_p {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hdvd : (p - 1) ∣ 2 * j) :
    IsPLocalZero p ((p : ℚ) * bernoulli (2 * j) + 1) := by
  rcases Bernoulli.vonStaudt_clausen j with ⟨z, hz⟩
  let S := (Finset.range (2 * j + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * j)
  have hp_le : p - 1 ≤ 2 * j := Nat.le_of_dvd (by omega) hdvd
  have hp_mem : p ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp, hdvd⟩
  have hsplit : ∑ q ∈ S, (1 : ℚ) / (q : ℚ) =
      (1 : ℚ) / (p : ℚ) + ∑ q ∈ S.erase p, (1 : ℚ) / (q : ℚ) := by
    rw [← Finset.add_sum_erase S (fun q => (1 : ℚ) / (q : ℚ)) hp_mem]
  have hres_eq : bernoulli (2 * j) + (1 : ℚ) / (p : ℚ) =
      (z : ℚ) - ∑ q ∈ S.erase p, (1 : ℚ) / (q : ℚ) := by
    have hz' : bernoulli (2 * j) + ∑ q ∈ S, (1 : ℚ) / (q : ℚ) = (z : ℚ) := hz.symm
    rw [hsplit] at hz'
    linarith
  have hres_int : IsPLocalInt p (bernoulli (2 * j) + (1 : ℚ) / (p : ℚ)) := by
    rw [hres_eq]
    apply isPLocalInt_sub hp (isPLocalInt_intCast p z)
    apply isPLocalInt_sum hp
    intro q hq
    rw [Finset.mem_erase] at hq
    rcases hq with ⟨hq_ne, hq_mem⟩
    simp only [S, Finset.mem_filter] at hq_mem
    have hq_prime : q.Prime := hq_mem.2.1
    have hnot_q : ¬ (p : ℤ) ∣ (q : ℤ) := by
      exact_mod_cast (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq_prime).mpr hq_ne.symm))
    exact isPLocalInt_of_eq_div hp hnot_q (a := 1) (b := (q : ℤ)) (by simp)
  have hp_zero : IsPLocalZero p (p : ℚ) :=
    isPLocalZero_of_eq_div hp (a := (p : ℤ)) (b := 1)
      (not_prime_int_dvd_one hp) (dvd_refl _) (by simp)
  have hprod := isPLocalZero_mul_right hp hp_zero hres_int
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have halg : (p : ℚ) * (bernoulli (2 * j) + (1 : ℚ) / (p : ℚ)) =
      (p : ℚ) * bernoulli (2 * j) + 1 := by
    field_simp [hp_ne]
  rwa [halg] at hprod

/-- 由 `Bernoulli.vonStaudt_clausen` 导出：对任意素数 `p` 与 `j ≥ 1`，若 `(p - 1) ∣ 2 * j`，
则 `bernoulli (2 * j)` 在 `p` 处具有恰好一阶单极点 `IsPSimplePole p (bernoulli (2 * j))`。 -/
theorem bernoulli_even_isPSimplePole_of_dvd {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hdvd : (p - 1) ∣ 2 * j) :
    IsPSimplePole p (bernoulli (2 * j)) :=
  isPLocalUnit_of_add_one_isPLocalZero hp (bernoulli_even_pole_residue_mod_p hp hj hdvd)

/-- von Staudt–Clausen 素因子分母判别等价式：对任意素数 `p` 与 `j ≥ 1`，
`p ∣ (bernoulli (2 * j)).den ↔ (p - 1) ∣ 2 * j`。 -/
theorem dvd_bernoulli_even_den_iff {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    p ∣ (bernoulli (2 * j)).den ↔ (p - 1) ∣ 2 * j := by
  constructor
  · intro hdvd_den
    by_contra hndvd
    have hloc := bernoulli_even_isPLocalInt_of_not_dvd hp hj hndvd
    exact ((isPLocalInt_iff_not_dvd_den hp _).mp hloc) hdvd_den
  · intro hdvd
    exact dvd_den_of_isPSimplePole hp (bernoulli_even_isPSimplePole_of_dvd hp hj hdvd)

/-- **偶伯努利数分母无平方因子定理**：对任意素数 `p` 与任意 `j : ℕ`，
恒有 `¬ (p ^ 2 ∣ (bernoulli (2 * j)).den)`。 -/
theorem not_sq_dvd_bernoulli_even_den {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ¬ (p ^ 2 ∣ (bernoulli (2 * j)).den) := by
  cases j with
  | zero =>
      simp only [Nat.mul_zero, bernoulli_zero, Rat.den_one]
      intro hdvd
      have hp1 : p ∣ 1 := dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hdvd
      exact hp.not_dvd_one hp1
  | succ d =>
      have hj : 1 ≤ d + 1 := by omega
      by_cases hdvd : (p - 1) ∣ 2 * (d + 1)
      · exact not_sq_dvd_den_of_isPSimplePole hp
          (bernoulli_even_isPSimplePole_of_dvd hp hj hdvd)
      · intro hdvd2
        have hdvd1 : p ∣ (bernoulli (2 * (d + 1))).den :=
          dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hdvd2
        exact hdvd ((dvd_bernoulli_even_den_iff hp hj).mp hdvd1)

/-- 对一切 `j ≥ 1`，`2` 恒整除 `bernoulli (2 * j)` 的既约分母（因为 `2 - 1 = 1 ∣ 2 * j`）。 -/
theorem two_dvd_bernoulli_even_den {j : ℕ} (hj : 1 ≤ j) :
    2 ∣ (bernoulli (2 * j)).den :=
  (dvd_bernoulli_even_den_iff Nat.prime_two hj).mpr (one_dvd (2 * j))

/-- **偶伯努利数恒非零定理 (`bernoulli_two_mul_ne_zero`)**：
对一切 `j ≥ 1`，由 2-进局部非整性（`2 ∣ (bernoulli (2 * j)).den`）直接导出 `bernoulli (2 * j) ≠ 0`！ -/
theorem bernoulli_two_mul_ne_zero {j : ℕ} (hj : 1 ≤ j) :
    bernoulli (2 * j) ≠ 0 := by
  intro h0
  have h2 := two_dvd_bernoulli_even_den hj
  rw [h0, Rat.den_zero] at h2
  norm_num at h2

/-! ## 3. 偶伯努利前缀积、单调非递增乘积锥 $\mathcal{P}(\boldsymbol{w})$ 与阿贝尔分部求积恒等式 -/

/-- 偶伯努利前缀积：`C_k = ∏_{j=1}^k B_{2j} ∈ ℚ`。 -/
def bernoulliPrefixProd (k : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 k, bernoulli (2 * j)

/-- 单调权偶伯努利乘积锥：`𝒫(N, w) = ∏_{j=1}^N B_{2j}^{w(j)} ∈ ℚ`。 -/
def monotoneBernoulliProd (N : ℕ) (w : ℕ → ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 N, (bernoulli (2 * j)) ^ (w j)

/-- 权函数 `w : ℕ → ℕ` 在离散区间 `[1, N]` 上单调非递增。 -/
def IsNonIncreasingOn (N : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < N → w (j + 1) ≤ w j

theorem bernoulliPrefixProd_ne_zero (k : ℕ) : bernoulliPrefixProd k ≠ 0 := by
  unfold bernoulliPrefixProd
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact bernoulli_two_mul_ne_zero hj.1

theorem monotoneBernoulliProd_ne_zero (N : ℕ) (w : ℕ → ℕ) :
    monotoneBernoulliProd N w ≠ 0 := by
  unfold monotoneBernoulliProd
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact pow_ne_zero (w j) (bernoulli_two_mul_ne_zero hj.1)

@[simp]
theorem monotoneBernoulliProd_const_one (k : ℕ) :
    monotoneBernoulliProd k (fun _ => 1) = bernoulliPrefixProd k := by
  unfold monotoneBernoulliProd bernoulliPrefixProd
  simp

theorem isNonIncreasingOn_const (N c : ℕ) : IsNonIncreasingOn N (fun _ => c) :=
  fun _ _ _ => le_rfl

/-- 单调非递增步进性质传递扩张到区间 `[1, N]` 内任意两点 `1 ≤ i ≤ j ≤ N`。 -/
theorem IsNonIncreasingOn.le_of_le {N : ℕ} {w : ℕ → ℕ} (hw : IsNonIncreasingOn N w)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
    w j ≤ w i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep : w (i + d + 1) ≤ w (i + d) := hw (i + d) (by omega) (by omega)
      exact le_trans hstep (ih (by omega) (by omega))

/-- 自然数非递增序列的望远镜求和引理：`∑_{k=j}^N (w_k - w_{k+1}) = w_j - w_{N+1}`。 -/
theorem sum_Icc_sub_succ_of_nonincreasing {w : ℕ → ℕ} {j N : ℕ}
    (hj1 : 1 ≤ j) (hjN : j ≤ N)
    (hw : ∀ k : ℕ, 1 ≤ k → k ≤ N → w (k + 1) ≤ w k) :
    (∑ k ∈ Finset.Icc j N, (w k - w (k + 1))) = w j - w (N + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjN
  induction d with
  | zero =>
      simp
  | succ d ih =>
      have hw_restrict : ∀ k : ℕ, 1 ≤ k → k ≤ j + d → w (k + 1) ≤ w k :=
        fun k hk1 hk2 => hw k hk1 (by omega)
      have hih := ih (Nat.le_add_right j d) hw_restrict
      have hsplit : Finset.Icc j (j + (d + 1)) =
          insert (j + d + 1) (Finset.Icc j (j + d)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), hih, ← Nat.add_assoc j d 1]
      have hmono_all : IsNonIncreasingOn (j + d + 1) w :=
        fun k hk1 hklt => hw k hk1 (by omega)
      have h1 : w (j + d + 1) ≤ w j :=
        hmono_all.le_of_le hj1 (by omega) (by omega)
      have h2 : w (j + d + 1 + 1) ≤ w (j + d + 1) :=
        hw (j + d + 1) (by omega) (by omega)
      omega

/-- **阿贝尔分部求积恒等式 (`monotoneBernoulliProd_eq_prefix_pow_prod`)**：
若权函数 `w` 在 `[1, N + 1]` 上非递增（`∀ j, 1 ≤ j → j ≤ N → w (j + 1) ≤ w j`）且边界 `w (N + 1) = 0`，
则单调伯努利乘积锥恒可典范分解为前缀积的非负幂次之积：
`monotoneBernoulliProd N w = ∏ k ∈ Finset.Icc 1 N, (bernoulliPrefixProd k) ^ (w k - w (k + 1))`！ -/
theorem monotoneBernoulliProd_eq_prefix_pow_prod (N : ℕ) (w : ℕ → ℕ)
    (hw : ∀ j : ℕ, 1 ≤ j → j ≤ N → w (j + 1) ≤ w j)
    (hw_end : w (N + 1) = 0) :
    monotoneBernoulliProd N w =
      ∏ k ∈ Finset.Icc 1 N, (bernoulliPrefixProd k) ^ (w k - w (k + 1)) := by
  unfold monotoneBernoulliProd bernoulliPrefixProd
  have hrhs :
      (∏ k ∈ Finset.Icc 1 N, (∏ j ∈ Finset.Icc 1 k, bernoulli (2 * j)) ^ (w k - w (k + 1))) =
        ∏ k ∈ Finset.Icc 1 N, ∏ j ∈ Finset.Icc 1 N,
          (if j ≤ k then (bernoulli (2 * j)) ^ (w k - w (k + 1)) else 1) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [← Finset.prod_pow, ← Finset.prod_filter]
    have hfilt : (Finset.Icc 1 N).filter (fun j => j ≤ k) = Finset.Icc 1 k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt]
  rw [hrhs, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [← Finset.prod_filter]
  have hfilt2 : (Finset.Icc 1 N).filter (fun k => j ≤ k) = Finset.Icc j N := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt2, Finset.prod_pow_eq_pow_sum,
    sum_Icc_sub_succ_of_nonincreasing hj.1 hj.2 hw, hw_end, Nat.sub_zero]

/-- `monotoneBernoulliProd_eq_prefix_pow_prod` 在 `IsNonIncreasingOn N w` 假设下的直接版本。 -/
theorem monotoneBernoulliProd_eq_prefix_pow_prod_of_isNonIncreasingOn
    (N : ℕ) (w : ℕ → ℕ) (hw : IsNonIncreasingOn N w) (hw_end : w (N + 1) = 0) :
    monotoneBernoulliProd N w =
      ∏ k ∈ Finset.Icc 1 N, (bernoulliPrefixProd k) ^ (w k - w (k + 1)) := by
  refine monotoneBernoulliProd_eq_prefix_pow_prod N w (fun j hj1 hjN => ?_) hw_end
  rcases lt_or_eq_of_le hjN with hlt | rfl
  · exact hw j hj1 hlt
  · rw [hw_end]
    exact Nat.zero_le _

/-! ## 4. 正则素数分母暴露定理、不规则素数周期零点吸收定理与 $S_0$-整性充要判据 -/

/-- 对任意奇素数 `p ≥ 3` 及第一周期内部指标 `1 ≤ j < (p - 1) / 2`，`bernoulli (2 * j)` 是 `p`-局部整的。 -/
theorem coprime_bernoulli_den_of_lt_half_prime {p j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hj1 : 1 ≤ j) (hj2 : j < (p - 1) / 2) :
    p.Coprime (bernoulli (2 * j)).den := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h2j_lt : 2 * j < p - 1 := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have hndvd : ¬ (p - 1) ∣ 2 * j := by
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  exact bernoulli_even_isPLocalInt_of_not_dvd hp hj1 hndvd

/-- 对任意奇素数 `p ≥ 3`，在第一周期极点 `2 * m_p = p - 1` 处：
`p ∣ (bernoulli (p - 1)).den`，`¬ (p ^ 2 ∣ (bernoulli (p - 1)).den)`，且 `p * B_{p-1} ≡ -1 (mod p)`。 -/
theorem dvd_bernoulli_pred_den_and_residue {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    p ∣ (bernoulli (p - 1)).den ∧
      ¬ (p ^ 2 ∣ (bernoulli (p - 1)).den) ∧
      IsPLocalZero p ((p : ℚ) * bernoulli (p - 1) + 1) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let m : ℕ := (p - 1) / 2
  have hm1 : 1 ≤ m := by omega
  have h2m : 2 * m = p - 1 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hdvd : (p - 1) ∣ 2 * m := by rw [h2m]
  have hpole := bernoulli_even_isPSimplePole_of_dvd hp hm1 hdvd
  have hres := bernoulli_even_pole_residue_mod_p hp hm1 hdvd
  rw [h2m] at hpole hres
  exact ⟨dvd_den_of_isPSimplePole hp hpole, not_sq_dvd_den_of_isPSimplePole hp hpole, hres⟩

/-- 若 `p ∈ bernoulliRegularPrimes`，则对一切 `1 ≤ j < (p - 1) / 2`，`bernoulli (2 * j)` 是 `ℤ_{(p)}ˣ` 中的可逆元。 -/
theorem isPLocalUnit_bernoulli_of_mem_bernoulliRegularPrimes {p j : ℕ}
    (hreg : p ∈ bernoulliRegularPrimes) (hj1 : 1 ≤ j) (hj2 : j < (p - 1) / 2) :
    IsPLocalUnit p (bernoulli (2 * j)) := by
  rcases hreg with ⟨hp, hnot_irreg⟩
  have hp5 : 5 ≤ p := by
    have : 2 ≤ (p - 1) / 2 := by omega
    omega
  refine ⟨coprime_bernoulli_den_of_lt_half_prime hp (by omega) hj1 hj2, ?_⟩
  intro hdvd_num
  apply hnot_irreg
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h2j_le : 2 * j ≤ p - 3 := by
    rcases hodd with ⟨m, rfl⟩
    omega
  exact ⟨2 * j, Finset.mem_Icc.mpr ⟨by omega, h2j_le⟩, ⟨j, by ring⟩, hdvd_num⟩

/-- **正则素数第一周期前缀积分母暴露定理 (`dvd_bernoulliPrefixProd_den_of_mem_bernoulliRegularPrimes`)**：
若奇素数 `p ≥ 3` 属于 `bernoulliRegularPrimes`，则前缀积 `bernoulliPrefixProd ((p - 1) / 2)`
在 `p` 处具有恰好一阶单极点，特别地 `p ∣ (bernoulliPrefixProd ((p - 1) / 2)).den`
且 `¬ (p ^ 2 ∣ (bernoulliPrefixProd ((p - 1) / 2)).den)`！ -/
theorem isPSimplePole_bernoulliPrefixProd_of_mem_bernoulliRegularPrimes {p : ℕ}
    (hreg : p ∈ bernoulliRegularPrimes) (hp3 : 3 ≤ p) :
    IsPSimplePole p (bernoulliPrefixProd ((p - 1) / 2)) := by
  have hp : p.Prime := hreg.1
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let m : ℕ := (p - 1) / 2
  have hm1 : 1 ≤ m := by omega
  have h2m : 2 * m = p - 1 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  unfold bernoulliPrefixProd
  have hsplit : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.prod_insert (by simp)]
  have hpole_m : IsPSimplePole p (bernoulli (2 * m)) :=
    bernoulli_even_isPSimplePole_of_dvd hp hm1 (by rw [h2m])
  have hunit_rest : IsPLocalUnit p (∏ j ∈ Finset.Ico 1 m, bernoulli (2 * j)) := by
    apply isPLocalUnit_prod hp
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact isPLocalUnit_bernoulli_of_mem_bernoulliRegularPrimes hreg hj.1 hj.2
  exact isPSimplePole_mul_unit_right hp hpole_m hunit_rest

theorem dvd_bernoulliPrefixProd_den_of_mem_bernoulliRegularPrimes {p : ℕ}
    (hreg : p ∈ bernoulliRegularPrimes) (hp3 : 3 ≤ p) :
    p ∣ (bernoulliPrefixProd ((p - 1) / 2)).den :=
  dvd_den_of_isPSimplePole hreg.1
    (isPSimplePole_bernoulliPrefixProd_of_mem_bernoulliRegularPrimes hreg hp3)

/-- **不规则素数第一周期单调锥分母完全吸收定理（零高周期假设，纯 `Bernoulli.vonStaudt_clausen` 导出）**：
若素数 `p` 满足 `IsIrregular p`，则对第一周期 `[1, (p - 1) / 2]` 上的**任意**单调非递增权 `w`，
`monotoneBernoulliProd ((p - 1) / 2) w` 恒为 `p`-局部整的！ -/
theorem coprime_first_period_cone_den_of_isIrregular {p : ℕ} (hp : p.Prime)
    (hirreg : IsIrregular p) {w : ℕ → ℕ}
    (hw : IsNonIncreasingOn ((p - 1) / 2) w) :
    p.Coprime (monotoneBernoulliProd ((p - 1) / 2) w).den := by
  have hp5 : 5 ≤ p := by
    by_contra hlt5
    exact not_isIrregular_of_lt_five (by omega) hirreg
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let m : ℕ := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by
    rcases hodd with ⟨t, rfl⟩
    omega
  rcases hirreg with ⟨k, hk_mem, ⟨a, rfl⟩, hdvd_num⟩
  rw [Finset.mem_Icc] at hk_mem
  have ha1 : 1 ≤ a := by omega
  have ha_lt : a < m := by omega
  have h2a : a + a = 2 * a := by ring
  rw [h2a] at hdvd_num
  let S : Finset ℕ := Finset.Icc 1 m
  have hm_mem : m ∈ S := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have ha_mem_erase : a ∈ S.erase m :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨ha1, by omega⟩⟩
  unfold monotoneBernoulliProd
  change IsPLocalInt p (∏ j ∈ S, (bernoulli (2 * j)) ^ (w j))
  rw [← Finset.mul_prod_erase S _ hm_mem, ← Finset.mul_prod_erase (S.erase m) _ ha_mem_erase]
  have hpair_rew :
      (bernoulli (2 * m)) ^ (w m) *
          ((bernoulli (2 * a)) ^ (w a) *
            ∏ j ∈ (S.erase m).erase a, (bernoulli (2 * j)) ^ (w j)) =
        ((bernoulli (2 * a)) ^ (w a) * (bernoulli (2 * m)) ^ (w m)) *
          ∏ j ∈ (S.erase m).erase a, (bernoulli (2 * j)) ^ (w j) := by
    ring
  rw [hpair_rew]
  have hz_a : IsPLocalZero p (bernoulli (2 * a)) :=
    ⟨coprime_bernoulli_den_of_lt_half_prime hp (by omega) ha1 ha_lt, hdvd_num⟩
  have hpole_m : IsPSimplePole p (bernoulli (2 * m)) :=
    bernoulli_even_isPSimplePole_of_dvd hp (by omega) (by rw [h2m])
  have hw_le : w m ≤ w a := hw.le_of_le ha1 (by omega) le_rfl
  apply isPLocalInt_mul hp
    (isPLocalInt_pow_mul_pow_of_zero_and_simplePole hp hz_a hpole_m hw_le)
  apply isPLocalInt_prod hp
  intro j hj
  simp only [S, Finset.mem_erase, Finset.mem_Icc] at hj
  have hj_lt : j < m := by omega
  exact isPLocalInt_pow hp
    (coprime_bernoulli_den_of_lt_half_prime hp (by omega) hj.2.2.1 hj_lt) (w j)

/-- **奇素数正则性的第一周期前缀积分母整除无条件充要定理 (`mem_bernoulliRegularPrimes_iff_dvd_prefixProd_den`)**：
对任意奇素数 `p ≥ 3`，`p ∈ bernoulliRegularPrimes ↔ p ∣ (bernoulliPrefixProd ((p - 1) / 2)).den`！ -/
theorem mem_bernoulliRegularPrimes_iff_dvd_prefixProd_den {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    p ∈ bernoulliRegularPrimes ↔ p ∣ (bernoulliPrefixProd ((p - 1) / 2)).den := by
  constructor
  · intro hreg
    exact dvd_bernoulliPrefixProd_den_of_mem_bernoulliRegularPrimes hreg hp3
  · intro hdvd
    refine ⟨hp, ?_⟩
    intro hirreg
    have hcop := coprime_first_period_cone_den_of_isIrregular hp hirreg
      (isNonIncreasingOn_const ((p - 1) / 2) 1)
    rw [monotoneBernoulliProd_const_one] at hcop
    exact (hp.coprime_iff_not_dvd.mp hcop) hdvd

/-- **定理 1.1（100% 无条件、零高周期假设的正则素数无穷性第一周期单调锥充要等价定理）**：
`bernoulliRegularPrimes` 为无穷集，当且仅当存在无穷多个奇素数 `p` 在其第一周期阶梯单调锥基
`bernoulliPrefixProd ((p - 1) / 2)` 的既约分母中暴露自身（`p ∣ (bernoulliPrefixProd ((p - 1) / 2)).den`）！ -/
theorem infinite_bernoulliRegularPrimes_iff_unbounded_first_period_cone_den :
    bernoulliRegularPrimes.Infinite ↔
      ∀ M : ℕ, ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ M ≤ p ∧
        p ∣ (bernoulliPrefixProd ((p - 1) / 2)).den := by
  constructor
  · intro hinf M
    have hsub_inf : (bernoulliRegularPrimes \ (Finset.range (max M 3) : Set ℕ)).Infinite :=
      hinf.sdiff (Finset.finite_toSet (Finset.range (max M 3)))
    rcases hsub_inf.nonempty with ⟨p, hp_reg, hp_not_range⟩
    rw [Finset.mem_coe, Finset.mem_range] at hp_not_range
    have hp3 : 3 ≤ p := by omega
    have hpM : M ≤ p := by omega
    exact ⟨p, hp_reg.1, hp3, hpM,
      dvd_bernoulliPrefixProd_den_of_mem_bernoulliRegularPrimes hp_reg hp3⟩
  · intro hunb
    rw [Set.infinite_iff_exists_gt]
    intro M
    rcases hunb (M + 1) with ⟨p, hp, hp3, hpM, hdvd⟩
    exact ⟨p, (mem_bernoulliRegularPrimes_iff_dvd_prefixProd_den hp hp3).mpr hdvd, by omega⟩

/-- 全周期 Kummer 零点命中谓词：存在第一周期内部指标 `1 ≤ a < (p - 1) / 2`，
使得对一切周期 `r ≥ 0`，素数 `p` 整除平移指标 `2 * (r * m_p + a)` 处伯努利数的分子。 -/
def HasPeriodicIrregularHit (p a : ℕ) : Prop :=
  1 ≤ a ∧ a < (p - 1) / 2 ∧
    ∀ r : ℕ, (p : ℤ) ∣ (bernoulli (2 * (r * ((p - 1) / 2) + a))).num

/-- 全局周期不规则零点性质（对应 Kummer 同余保证每个不规则素数具有周期模 `m_p` 的伯努利零点命中）。 -/
def PeriodicIrregularZeroProperty : Prop :=
  ∀ p : ℕ, p.Prime → IsIrregular p → ∃ a : ℕ, HasPeriodicIrregularHit p a

/-- 每个周期末端极点 `(r + 1) * m_p` 的分母中 `p` 的幂次恒恰好为 `1` 阶！ -/
theorem period_pole_dvd_and_not_sq_dvd_den {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (r : ℕ) :
    p ∣ (bernoulli (2 * ((r + 1) * ((p - 1) / 2)))).den ∧
      ¬ (p ^ 2 ∣ (bernoulli (2 * ((r + 1) * ((p - 1) / 2)))).den) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let m : ℕ := (p - 1) / 2
  have hm1 : 1 ≤ m := by omega
  have h2m : 2 * m = p - 1 := by
    rcases hodd with ⟨t, rfl⟩
    omega
  have hj1 : 1 ≤ (r + 1) * m := Nat.mul_pos (Nat.succ_pos r) (by omega)
  have hdvd : (p - 1) ∣ 2 * ((r + 1) * m) := by
    refine ⟨r + 1, ?_⟩
    calc
      2 * ((r + 1) * m) = (r + 1) * (2 * m) := by ring
      _ = (p - 1) * (r + 1) := by rw [h2m]; ring
  have hpole := bernoulli_even_isPSimplePole_of_dvd hp hj1 hdvd
  exact ⟨dvd_den_of_isPSimplePole hp hpole, not_sq_dvd_den_of_isPSimplePole hp hpole⟩

/-- **不规则素数全周期单调锥分母吸收核心定理 (`coprime_monotoneBernoulliProd_den_of_periodicHit`)**：
设奇素数 `p` 满足 `HasPeriodicIrregularHit p a`，则对**任意截断高度 `N : ℕ`** 与
**任意单调非递增权 `w`**（`IsNonIncreasingOn N w`），单调乘积 `monotoneBernoulliProd N w`
无例外恒为 `p`-局部整的（`p.Coprime (monotoneBernoulliProd N w).den`）！ -/
theorem coprime_monotoneBernoulliProd_den_of_periodicHit {p a : ℕ} (hp : p.Prime)
    (hhit : HasPeriodicIrregularHit p a) (N : ℕ) {w : ℕ → ℕ} (hw : IsNonIncreasingOn N w) :
    p.Coprime (monotoneBernoulliProd N w).den := by
  rcases hhit with ⟨ha1, ha_lt, hper⟩
  let m : ℕ := (p - 1) / 2
  have hm2 : 2 ≤ m := by omega
  have hp5 : 5 ≤ p := by omega
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h2m : 2 * m = p - 1 := by
    rcases hodd with ⟨t, rfl⟩
    omega
  -- 将 w 在 N 之外截断延拓为 0，在全体正整数上保持单调非递增，并补齐到整周期 N * m
  let w' : ℕ → ℕ := fun j => if j ≤ N then w j else 0
  have hw'_mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → w' j ≤ w' i := by
    intro i j hi hij
    dsimp [w']
    split_ifs with hjN hiN
    · exact hw.le_of_le hi hij hjN
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  have hNM : N ≤ N * m := Nat.le_mul_of_pos_right N (by omega)
  have hprod_ext :
      monotoneBernoulliProd N w = ∏ j ∈ Finset.Icc 1 (N * m), (bernoulli (2 * j)) ^ (w' j) := by
    unfold monotoneBernoulliProd
    have hsplit_N :
        Finset.Icc 1 (N * m) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N * m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj_N : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N * m)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_Icc] at hj1 hj2
      omega
    rw [hsplit_N, Finset.prod_union hdisj_N]
    have htail_one : (∏ j ∈ Finset.Icc (N + 1) (N * m), (bernoulli (2 * j)) ^ (w' j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hw0 : w' j = 0 := if_neg (by omega)
      rw [hw0, pow_zero]
    rw [htail_one, mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hw_eq : w' j = w j := if_pos hj.2
    rw [hw_eq]
  rw [hprod_ext]
  -- 对完整周期个数 K 归纳证明 ∏_{j=1}^{K * m} B_{2j}^{w'(j)} 是 p-局部整的
  suffices hblocks : ∀ K : ℕ,
      IsPLocalInt p (∏ j ∈ Finset.Icc 1 (K * m), (bernoulli (2 * j)) ^ (w' j)) from
    hblocks N
  intro K
  induction K with
  | zero =>
      simp [isPLocalInt_one]
  | succ r ih =>
      have hsplit_block :
          Finset.Icc 1 ((r + 1) * m) =
            Finset.Icc 1 (r * m) ∪ Finset.Icc (r * m + 1) ((r + 1) * m) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_union]
        have : (r + 1) * m = r * m + m := by ring
        omega
      have hdisj_block :
          Disjoint (Finset.Icc 1 (r * m)) (Finset.Icc (r * m + 1) ((r + 1) * m)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_Icc] at hj1 hj2
        omega
      rw [hsplit_block, Finset.prod_union hdisj_block]
      apply isPLocalInt_mul hp ih
      -- 证明第 r 个周期块 [r * m + 1, (r + 1) * m] 内零点 j₀ = r * m + a 完全吸收末端 1 阶极点 j₁ = (r + 1) * m
      let B : Finset ℕ := Finset.Icc (r * m + 1) ((r + 1) * m)
      let j₀ : ℕ := r * m + a
      let j₁ : ℕ := (r + 1) * m
      have hrm_add : (r + 1) * m = r * m + m := by ring
      have hj₁_mem : j₁ ∈ B := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hj₀_lt_j₁ : j₀ < j₁ := by dsimp [j₀, j₁]; omega
      have hj₀_mem_erase : j₀ ∈ B.erase j₁ :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by dsimp [j₀]; omega, by omega⟩⟩
      change IsPLocalInt p (∏ j ∈ B, (bernoulli (2 * j)) ^ (w' j))
      rw [← Finset.mul_prod_erase B _ hj₁_mem,
        ← Finset.mul_prod_erase (B.erase j₁) _ hj₀_mem_erase]
      have hpair_rew :
          (bernoulli (2 * j₁)) ^ (w' j₁) *
              ((bernoulli (2 * j₀)) ^ (w' j₀) *
                ∏ j ∈ (B.erase j₁).erase j₀, (bernoulli (2 * j)) ^ (w' j)) =
            ((bernoulli (2 * j₀)) ^ (w' j₀) * (bernoulli (2 * j₁)) ^ (w' j₁)) *
              ∏ j ∈ (B.erase j₁).erase j₀, (bernoulli (2 * j)) ^ (w' j) := by
        ring
      rw [hpair_rew]
      -- 块内非右端点严格夹在 r*(p-1) 与 (r+1)*(p-1) 之间，故不被 p - 1 整除
      have hnot_dvd_inner : ∀ j : ℕ, r * m + 1 ≤ j → j < (r + 1) * m → ¬ (p - 1) ∣ 2 * j := by
        intro j hj_lo hj_hi ⟨t, ht⟩
        have hlt1 : r * (2 * m) < t * (2 * m) := by
          have : 2 * j = t * (2 * m) := by rw [h2m]; linarith
          nlinarith
        have hlt2 : t * (2 * m) < (r + 1) * (2 * m) := by
          have : 2 * j = t * (2 * m) := by rw [h2m]; linarith
          nlinarith
        have hrt1 : r < t := (Nat.mul_lt_mul_right (by omega : 0 < 2 * m)).mp hlt1
        have hrt2 : t < r + 1 := (Nat.mul_lt_mul_right (by omega : 0 < 2 * m)).mp hlt2
        omega
      have hz₀ : IsPLocalZero p (bernoulli (2 * j₀)) :=
        ⟨bernoulli_even_isPLocalInt_of_not_dvd hp (by dsimp [j₀]; omega)
          (hnot_dvd_inner j₀ (by dsimp [j₀]; omega) hj₀_lt_j₁), hper r⟩
      have hpole₁ : IsPSimplePole p (bernoulli (2 * j₁)) := by
        apply bernoulli_even_isPSimplePole_of_dvd hp (by dsimp [j₁]; omega)
        refine ⟨r + 1, ?_⟩
        dsimp [j₁]
        calc
          2 * ((r + 1) * m) = (r + 1) * (2 * m) := by ring
          _ = (p - 1) * (r + 1) := by rw [h2m]; ring
      have hw_le : w' j₁ ≤ w' j₀ :=
        hw'_mono j₀ j₁ (by dsimp [j₀]; omega) (le_of_lt hj₀_lt_j₁)
      apply isPLocalInt_mul hp
        (isPLocalInt_pow_mul_pow_of_zero_and_simplePole hp hz₀ hpole₁ hw_le)
      apply isPLocalInt_prod hp
      intro j hj
      simp only [B, j₁, Finset.mem_erase, Finset.mem_Icc] at hj
      have hj_lo : r * m + 1 ≤ j := hj.2.2.1
      have hj_lt : j < (r + 1) * m := lt_of_le_of_ne hj.2.2.2 hj.2.1
      exact isPLocalInt_pow hp
        (bernoulli_even_isPLocalInt_of_not_dvd hp (by omega)
          (hnot_dvd_inner j hj_lo hj_lt)) (w' j)

/-- **无条件正向单调锥非 $S_0$-整定理**（无需任何高周期假设）：
若存在无穷多个伯努利正则素数，则不存在任何有限素数集 `S₀` 使得单调锥包含于 `ℤ_{S₀}`。 -/
theorem not_exists_finite_S0_cone_of_infinite_bernoulliRegularPrimes
    (hinf : bernoulliRegularPrimes.Infinite) :
    ¬ ∃ S₀ : Finset ℕ, ∀ (N : ℕ) (w : ℕ → ℕ),
      IsNonIncreasingOn N w → IsSInt S₀ (monotoneBernoulliProd N w) := by
  rintro ⟨S₀, hS₀⟩
  let S_avoid : Finset ℕ := insert 2 S₀
  have hdiff_inf : (bernoulliRegularPrimes \ (S_avoid : Set ℕ)).Infinite :=
    hinf.sdiff (Finset.finite_toSet S_avoid)
  rcases hdiff_inf.nonempty with ⟨p, hp_reg, hp_notMem⟩
  rw [Finset.mem_coe] at hp_notMem
  have hp : p.Prime := hp_reg.1
  have hp_ne2 : p ≠ 2 := fun h2 => hp_notMem (by simp [S_avoid, h2])
  have hp_not_S₀ : p ∉ S₀ := fun hm => hp_notMem (Finset.mem_insert_of_mem hm)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hsint := hS₀ ((p - 1) / 2) (fun _ => 1) (isNonIncreasingOn_const ((p - 1) / 2) 1)
  rw [monotoneBernoulliProd_const_one] at hsint
  have hdvd := dvd_bernoulliPrefixProd_den_of_mem_bernoulliRegularPrimes hp_reg hp3
  exact hp_not_S₀ (hsint p hp hdvd)

/-- **定理 23.1 核心充要判据 (`infinite_bernoulliRegularPrimes_iff_not_exists_finite_S0_cone`)**：
在周期零点命中性质 `PeriodicIrregularZeroProperty` 下，存在无穷多个伯努利正则素数，
当且仅当不存在有限素数集 `S₀` 使得单调伯努利乘积锥中一切元素均为 `$S_0$-整数`！ -/
theorem infinite_bernoulliRegularPrimes_iff_not_exists_finite_S0_cone
    (hper : PeriodicIrregularZeroProperty) :
    bernoulliRegularPrimes.Infinite ↔
      ¬ ∃ S₀ : Finset ℕ, ∀ (N : ℕ) (w : ℕ → ℕ),
        IsNonIncreasingOn N w → IsSInt S₀ (monotoneBernoulliProd N w) := by
  constructor
  · exact not_exists_finite_S0_cone_of_infinite_bernoulliRegularPrimes
  · intro hnot_exists
    by_contra hnot_inf
    have hfin : bernoulliRegularPrimes.Finite := Set.not_infinite.mp hnot_inf
    apply hnot_exists
    refine ⟨hfin.toFinset, ?_⟩
    intro N w hw p hp hdvd_den
    rw [Set.Finite.mem_toFinset]
    by_contra hnot_reg
    have hirreg : IsIrregular p := by
      by_contra hni
      exact hnot_reg ⟨hp, hni⟩
    rcases hper p hp hirreg with ⟨a, hhit⟩
    have hcop := coprime_monotoneBernoulliProd_den_of_periodicHit hp hhit N hw
    exact (hp.coprime_iff_not_dvd.mp hcop) hdvd_den

/-- **顶层桥接定理 1**：在 Kummer 类群判别准则下，分圆域类群版 `RegularPrimeConjecture`
与第一周期单调锥基分母无界暴露定理严格充要等价（无需高周期同余假设）。 -/
theorem regularPrimeConjecture_iff_unbounded_first_period_cone_den
    (hkummer : ∀ (p : ℕ) [Fact p.Prime],
      IsRegularPrime p ↔
        ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num) :
    RegularPrimeConjecture ↔
      ∀ M : ℕ, ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ M ≤ p ∧
        p ∣ (bernoulliPrefixProd ((p - 1) / 2)).den := by
  unfold RegularPrimeConjecture
  rw [← bernoulliRegularPrimes_eq_regularPrimes_of_kummer hkummer]
  exact infinite_bernoulliRegularPrimes_iff_unbounded_first_period_cone_den

/-- **顶层桥接定理 2**：在 Kummer 类群判别准则与周期零点命中性质下，分圆域类群版 `RegularPrimeConjecture`
与单调伯努利乘积锥非有限 `$S_0$-整` 严格充要等价！ -/
theorem regularPrimeConjecture_iff_not_exists_finite_S0_cone
    (hkummer : ∀ (p : ℕ) [Fact p.Prime],
      IsRegularPrime p ↔
        ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num)
    (hper : PeriodicIrregularZeroProperty) :
    RegularPrimeConjecture ↔
      ¬ ∃ S₀ : Finset ℕ, ∀ (N : ℕ) (w : ℕ → ℕ),
        IsNonIncreasingOn N w → IsSInt S₀ (monotoneBernoulliProd N w) := by
  unfold RegularPrimeConjecture
  rw [← bernoulliRegularPrimes_eq_regularPrimes_of_kummer hkummer]
  exact infinite_bernoulliRegularPrimes_iff_not_exists_finite_S0_cone hper

/-! ## 5. 复合模互素半区间奇次幂和的欧拉因子分解定理体系 -/

/-- 整数环上的复合模 `m` 互素半区间幂和：
`S_m(e) = ∑_{1 ≤ a ≤ ⌊(m - 1)/2⌋, gcd(a, m) = 1} a^e ∈ ℤ`。 -/
def coprimeHalfOddSumInt (m e : ℕ) : ℤ :=
  ∑ a ∈ (Finset.Icc 1 ((m - 1) / 2)).filter (fun a => Nat.Coprime a m), (a : ℤ) ^ e

/-- 模 `m` 剩余环 `ZMod m` 上的互素半区间 `(2k - 1)` 次奇幂和：
`S_m^{(2)}(k) = ∑_{1 ≤ a ≤ ⌊(m - 1)/2⌋, gcd(a, m) = 1} a^{2k - 1} ∈ ZMod m`。 -/
def coprimeHalfOddSum (m k : ℕ) : ZMod m :=
  ∑ a ∈ (Finset.Icc 1 ((m - 1) / 2)).filter (fun a => Nat.Coprime a m),
    (a : ZMod m) ^ (2 * k - 1)

/-- `coprimeHalfOddSumInt m (2 * k - 1)` 向 `ZMod m` 的自然投射与 `coprimeHalfOddSum m k` 完全一致。 -/
theorem intCast_coprimeHalfOddSumInt_eq_coprimeHalfOddSum (m k : ℕ) :
    (coprimeHalfOddSumInt m (2 * k - 1) : ZMod m) = coprimeHalfOddSum m k := by
  unfold coprimeHalfOddSumInt coprimeHalfOddSum
  push_cast
  rfl

/-- 对任意素数 `p`，半区间 `[1, (p - 1) / 2]` 内一切整数自动与 `p` 互素，故互素过滤可省略。 -/
theorem coprimeHalfOddSumInt_prime_eq_sum_Icc {p : ℕ} (hp : p.Prime) (e : ℕ) :
    coprimeHalfOddSumInt p e = ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (a : ℤ) ^ e := by
  unfold coprimeHalfOddSumInt
  have hfilt : (Finset.Icc 1 ((p - 1) / 2)).filter (fun a => Nat.Coprime a p) =
      Finset.Icc 1 ((p - 1) / 2) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro ha
    refine Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr ?_)
    intro hdvd
    have : p ≤ a := Nat.le_of_dvd ha.1 hdvd
    have : p - 1 < p := Nat.sub_lt hp.pos (by norm_num)
    omega
  rw [hfilt]

/-- 两个奇数 `N, q` 乘积的半区间长度右分解：`⌊(N * q - 1) / 2⌋ = q * ⌊(N - 1) / 2⌋ + ⌊(q - 1) / 2⌋`。 -/
theorem odd_mul_half_pred_eq_right {N q : ℕ} (hN : Odd N) (hq : Odd q) :
    (N * q - 1) / 2 = q * ((N - 1) / 2) + (q - 1) / 2 := by
  rcases hN with ⟨a, rfl⟩
  rcases hq with ⟨b, rfl⟩
  have hmul : (2 * a + 1) * (2 * b + 1) - 1 = (2 * a * b + a + b) * 2 := by
    have : (2 * a + 1) * (2 * b + 1) = (2 * a * b + a + b) * 2 + 1 := by ring
    omega
  have ha : (2 * a + 1 - 1) / 2 = a := by omega
  have hb : (2 * b + 1 - 1) / 2 = b := by omega
  rw [hmul, ha, hb, Nat.mul_div_left _ (by norm_num : 0 < 2)]
  ring

/-- 两个奇数 `N, q` 乘积的半区间长度左分解：`⌊(N * q - 1) / 2⌋ = ⌊(q - 1) / 2⌋ * N + ⌊(N - 1) / 2⌋`。 -/
theorem odd_mul_half_pred_eq_left {N q : ℕ} (hN : Odd N) (hq : Odd q) :
    (N * q - 1) / 2 = ((q - 1) / 2) * N + (N - 1) / 2 := by
  rw [mul_comm N q, odd_mul_half_pred_eq_right hq hN]
  ring

/-- 若 `M ∣ N` 且 `k ≤ N`，则 `Nat.Coprime (N - k) M ↔ Nat.Coprime k M`。 -/
theorem coprime_sub_iff_of_dvd {M N k : ℕ} (hdvd : M ∣ N) (hk : k ≤ N) :
    Nat.Coprime (N - k) M ↔ Nat.Coprime k M := by
  have haux : ∀ {u v : ℕ}, u + v = N → Nat.Coprime u M → Nat.Coprime v M := by
    intro u v huv hcop
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right v M)
    have h1 : Nat.gcd v M ∣ v := Nat.gcd_dvd_left v M
    have h2 : Nat.gcd v M ∣ u + v := by
      rw [huv]
      exact dvd_trans (Nat.gcd_dvd_right v M) hdvd
    exact (Nat.dvd_add_iff_left h1).mpr h2
  exact ⟨haux (Nat.sub_add_cancel hk), haux (by rw [add_comm]; exact Nat.sub_add_cancel hk)⟩

/-- 若 `M ∣ N`，则平移 `c * N + k` 保持与 `M` 的互素性：`Nat.Coprime (c * N + k) M ↔ Nat.Coprime k M`。 -/
theorem coprime_mul_add_iff_of_dvd {M N : ℕ} (hdvd : M ∣ N) (c k : ℕ) :
    Nat.Coprime (c * N + k) M ↔ Nat.Coprime k M := by
  rcases hdvd with ⟨t, rfl⟩
  have hrew : c * (M * t) + k = k + (c * t) * M := by ring
  rw [hrew]
  exact Nat.coprime_add_mul_right_left k M (c * t)

/-- **整环上的被减项精确提取恒等式**：
对任意奇数 `N` 与不整除 `N` 的奇素数 `q`（`Nat.Coprime q N`），在 `ℤ` 上精确成立：
`coprimeHalfOddSumInt (N * q) e =
  (∑ a ∈ (Icc 1 ((N * q - 1) / 2)).filter (·.Coprime N), (a : ℤ) ^ e) -
    (q : ℤ) ^ e * coprimeHalfOddSumInt N e`。 -/
theorem coprimeHalfOddSumInt_mul_prime_sub_eq {N q : ℕ}
    (hN_odd : Odd N) (hq : q.Prime) (hq2 : 2 < q) (hcop_qN : Nat.Coprime q N) (e : ℕ) :
    coprimeHalfOddSumInt (N * q) e =
      (∑ a ∈ (Finset.Icc 1 ((N * q - 1) / 2)).filter (fun a => Nat.Coprime a N), (a : ℤ) ^ e) -
        (q : ℤ) ^ e * coprimeHalfOddSumInt N e := by
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  let I : Finset ℕ := Finset.Icc 1 ((N * q - 1) / 2)
  let A : Finset ℕ := I.filter (fun a => Nat.Coprime a N)
  have hfilt_eq : I.filter (fun a => Nat.Coprime a (N * q)) =
      A.filter (fun a => ¬ q ∣ a) := by
    ext a
    simp only [A, Finset.mem_filter, Nat.coprime_mul_iff_right]
    have hq_cop : Nat.Coprime a q ↔ ¬ q ∣ a :=
      Nat.coprime_comm.trans hq.coprime_iff_not_dvd
    rw [hq_cop]
    tauto
  unfold coprimeHalfOddSumInt
  change (∑ a ∈ I.filter (fun a => Nat.Coprime a (N * q)), (a : ℤ) ^ e) =
    (∑ a ∈ A, (a : ℤ) ^ e) -
      (q : ℤ) ^ e * ∑ b ∈ (Finset.Icc 1 ((N - 1) / 2)).filter (fun b => Nat.Coprime b N),
        (b : ℤ) ^ e
  rw [hfilt_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun a => q ∣ a) (fun a => (a : ℤ) ^ e)
  have hsub_part :
      (∑ a ∈ A.filter (fun a => q ∣ a), (a : ℤ) ^ e) =
        (q : ℤ) ^ e * ∑ b ∈ (Finset.Icc 1 ((N - 1) / 2)).filter (fun b => Nat.Coprime b N),
          (b : ℤ) ^ e := by
    rw [Finset.mul_sum]
    have hbound := odd_mul_half_pred_eq_right hN_odd hq_odd
    have hmq_lt : (q - 1) / 2 < q := by omega
    refine Finset.sum_nbij' (fun a => a / q) (fun b => q * b) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      rcases ha with ⟨⟨⟨ha1, ha2⟩, hcop_a⟩, ⟨b, rfl⟩⟩
      have hb_div : (q * b) / q = b := Nat.mul_div_right b hq.pos
      rw [hb_div]
      have hb1 : 1 ≤ b := by
        by_contra hb0
        have : b = 0 := by omega
        subst this
        omega
      have hb2 : b ≤ (N - 1) / 2 := by
        by_contra hgt
        have hge : (N - 1) / 2 + 1 ≤ b := by omega
        have hmul_ge : q * ((N - 1) / 2) + q ≤ q * b := by
          calc
            q * ((N - 1) / 2) + q = q * ((N - 1) / 2 + 1) := by ring
            _ ≤ q * b := Nat.mul_le_mul_left q hge
        omega
      have hcop_b : Nat.Coprime b N := (Nat.coprime_mul_iff_left.mp hcop_a).2
      exact ⟨⟨hb1, hb2⟩, hcop_b⟩
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc, A, I] at hb ⊢
      rcases hb with ⟨⟨hb1, hb2⟩, hcop_b⟩
      have hqb1 : 1 ≤ q * b := by nlinarith [hq.pos]
      have hqb2 : q * b ≤ (N * q - 1) / 2 := by
        have : q * b ≤ q * ((N - 1) / 2) := Nat.mul_le_mul_left q hb2
        omega
      exact ⟨⟨⟨hqb1, hqb2⟩, Nat.coprime_mul_iff_left.mpr ⟨hcop_qN, hcop_b⟩⟩, dvd_mul_right q b⟩
    · intro a ha
      simp only [A, Finset.mem_filter] at ha
      exact Nat.mul_div_cancel' ha.2
    · intro b _
      exact Nat.mul_div_right b hq.pos
    · intro a ha
      simp only [A, Finset.mem_filter] at ha
      rcases ha.2 with ⟨b, rfl⟩
      rw [Nat.mul_div_right b hq.pos]
      push_cast
      rw [mul_pow]
  linarith

/-- 在 `ZMod p`（`p` 为素数）上，对于奇指数 `e`（`e ≠ 0`），将互素条件 `Nat.Coprime a (p * M)`
简化为 `Nat.Coprime a M` 保持幂和完全不变（因为 `p ∣ a` 的项在 `ZMod p` 中为 `0 ^ e = 0`）。 -/
theorem sum_filter_coprime_mul_prime_eq_mod {p M L e : ℕ} (hp : p.Prime) (he0 : e ≠ 0) :
    (∑ a ∈ (Finset.Icc 1 L).filter (fun a => Nat.Coprime a (p * M)), (a : ZMod p) ^ e) =
      ∑ a ∈ (Finset.Icc 1 L).filter (fun a => Nat.Coprime a M), (a : ZMod p) ^ e := by
  let B : Finset ℕ := (Finset.Icc 1 L).filter (fun a => Nat.Coprime a M)
  have hrew : (Finset.Icc 1 L).filter (fun a => Nat.Coprime a (p * M)) =
      B.filter (fun a => ¬ p ∣ a) := by
    ext a
    simp only [B, Finset.mem_filter, Nat.coprime_mul_iff_right]
    have hp_cop : Nat.Coprime a p ↔ ¬ p ∣ a :=
      Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    rw [hp_cop]
    tauto
  rw [hrew]
  have hsplit := Finset.sum_filter_add_sum_filter_not B (fun a => p ∣ a)
    (fun a => (a : ZMod p) ^ e)
  have hzero : (∑ a ∈ B.filter (fun a => p ∣ a), (a : ZMod p) ^ e) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.mem_filter] at ha
    have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr ha.2
    rw [ha0, zero_pow he0]
  rw [hzero, zero_add] at hsplit
  exact hsplit

/-- **模 `N = p * M` 完整对称周期奇次幂和恒为零引理**：
对奇素数 `p > 2`、任意正整数 `M ≥ 1`、任意奇指数 `Odd e` 与任意块号 `c : ℕ`，
完整周期块 `[c * (p * M) + 1, (c + 1) * (p * M)]` 上满足 `Nat.Coprime a M` 的奇次幂和在 `ZMod p` 中恒等于 `0`！ -/
theorem full_period_odd_pow_sum_eq_zero_mod {p M c e : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hM : 1 ≤ M) (he : Odd e) :
    (∑ a ∈ (Finset.Icc (c * (p * M) + 1) ((c + 1) * (p * M))).filter
        (fun a => Nat.Coprime a M), (a : ZMod p) ^ e) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let N : ℕ := p * M
  have hN_pos : 1 ≤ N := Nat.mul_pos hp.pos hM
  have hdvd_MN : M ∣ N := dvd_mul_left M p
  have hdvd_pN : p ∣ N := dvd_mul_right p M
  have he0 : e ≠ 0 := by rcases he with ⟨d, rfl⟩; omega
  -- 第 1 步：平移 a = c * N + k 将区间归化至 [1, N]
  have hshift :
      (∑ a ∈ (Finset.Icc (c * N + 1) ((c + 1) * N)).filter (fun a => Nat.Coprime a M),
          (a : ZMod p) ^ e) =
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.Coprime k M), (k : ZMod p) ^ e := by
    refine Finset.sum_nbij' (fun a => a - c * N) (fun k => c * N + k) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      have h1 : 1 ≤ a - c * N := by omega
      have h2 : a - c * N ≤ N := by
        have : (c + 1) * N = c * N + N := by ring
        omega
      have ha_eq : c * N + (a - c * N) = a := Nat.add_sub_of_le (by omega)
      have hcop_k : Nat.Coprime (a - c * N) M := by
        rw [← coprime_mul_add_iff_of_dvd hdvd_MN c (a - c * N), ha_eq]
        exact ha.2
      exact ⟨⟨h1, h2⟩, hcop_k⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have h2 : c * N + k ≤ (c + 1) * N := by
        have : (c + 1) * N = c * N + N := by ring
        omega
      exact ⟨⟨by omega, h2⟩, (coprime_mul_add_iff_of_dvd hdvd_MN c k).mpr hk.2⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      exact Nat.add_sub_of_le (by omega)
    · intro k _
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      have ha_eq : a = c * N + (a - c * N) := (Nat.add_sub_of_le (by omega)).symm
      conv_lhs => rw [ha_eq]
      have hcN0 : ((c * N : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_mul_of_dvd_right hdvd_pN c)
      rw [Nat.cast_add, hcN0, zero_add]
  rw [hshift]
  -- 第 2 步：剥离右端点 k = N（其在 ZMod p 中为 0^e = 0）
  have hIcc_N : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc_N, Finset.filter_insert]
  have hN0 : (N : ZMod p) ^ e = 0 := by
    have : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hdvd_pN
    rw [this, zero_pow he0]
  have hdrop_N :
      (∑ k ∈ (if Nat.Coprime N M then insert N ((Finset.Icc 1 (N - 1)).filter (·.Coprime M))
          else (Finset.Icc 1 (N - 1)).filter (·.Coprime M)), (k : ZMod p) ^ e) =
        ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k => Nat.Coprime k M), (k : ZMod p) ^ e := by
    split_ifs
    · rw [Finset.sum_insert (by simp; omega), hN0, zero_add]
    · rfl
  rw [hdrop_N]
  -- 第 3 步：利用对合 k ↦ N - k 翻转求和，奇次幂变负号导出 S = -S，在奇特征域 ZMod p 中得 S = 0
  let S_set : Finset ℕ := (Finset.Icc 1 (N - 1)).filter (fun k => Nat.Coprime k M)
  let S_val : ZMod p := ∑ k ∈ S_set, (k : ZMod p) ^ e
  change S_val = 0
  have hreflect : S_val = -S_val := by
    have hbij : S_val = ∑ k ∈ S_set, -((k : ZMod p) ^ e) := by
      refine Finset.sum_nbij' (fun k => N - k) (fun k => N - k) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [S_set, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨⟨by omega, by omega⟩, (coprime_sub_iff_of_dvd hdvd_MN (by omega)).mpr hk.2⟩
      · intro k hk
        simp only [S_set, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨⟨by omega, by omega⟩, (coprime_sub_iff_of_dvd hdvd_MN (by omega)).mpr hk.2⟩
      · intro k hk
        simp only [S_set, Finset.mem_filter, Finset.mem_Icc] at hk
        omega
      · intro k hk
        simp only [S_set, Finset.mem_filter, Finset.mem_Icc] at hk
        omega
      · intro k hk
        simp only [S_set, Finset.mem_filter, Finset.mem_Icc] at hk
        have hsub_cast : (((N - k : ℕ) : ZMod p)) = -(k : ZMod p) := by
          have hN_cast : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hdvd_pN
          rw [Nat.cast_sub (by omega), hN_cast, zero_sub]
        -- 注意 sum_nbij' 第 5 个目标是 f x = g (i x)，即 k^e = -((N - k)^e)
        have hpow_neg : (((N - k : ℕ) : ZMod p)) ^ e = -((k : ZMod p) ^ e) := by
          rw [hsub_cast, Odd.neg_pow he]
        rw [hpow_neg, neg_neg]
    calc
      S_val = ∑ k ∈ S_set, -((k : ZMod p) ^ e) := hbij
      _ = -S_val := by rw [Finset.sum_neg_distrib]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    omega
  have h2S : (2 : ZMod p) * S_val = 0 := by
    calc
      (2 : ZMod p) * S_val = S_val + S_val := two_mul S_val
      _ = S_val + (-S_val) := by conv_lhs => rhs; rw [hreflect]
      _ = 0 := add_neg_cancel S_val
  exact (mul_eq_zero.mp h2S).resolve_left h2_ne

/-- **一步欧拉因子乘法递推核心引理 (`coprimeHalfOddSumInt_mul_odd_mul_prime_mod`)**：
设 `p > 2` 为奇素数，`M` 为任意奇数，`q > 2` 为异于 `p` 且与 `M` 互素的奇素数，`e` 为任意奇数，
则在 `ZMod p` 中恒有：
`(coprimeHalfOddSumInt (p * M * q) e : ZMod p) =
  (1 - (q : ZMod p) ^ e) * (coprimeHalfOddSumInt (p * M) e : ZMod p)`！ -/
theorem coprimeHalfOddSumInt_mul_odd_mul_prime_mod {p M q e : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hM_odd : Odd M)
    (hq : q.Prime) (hq2 : 2 < q) (hpq : p ≠ q) (hcop_qM : Nat.Coprime q M) (he : Odd e) :
    (coprimeHalfOddSumInt (p * M * q) e : ZMod p) =
      (1 - (q : ZMod p) ^ e) * (coprimeHalfOddSumInt (p * M) e : ZMod p) := by
  let N : ℕ := p * M
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hN_odd : Odd N := Odd.mul hp_odd hM_odd
  have hM_pos : 1 ≤ M := by rcases hM_odd with ⟨t, rfl⟩; omega
  have hcop_qp : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hpq.symm
  have hcop_qN : Nat.Coprime q N := Nat.coprime_mul_iff_right.mpr ⟨hcop_qp, hcop_qM⟩
  have he0 : e ≠ 0 := by rcases he with ⟨d, rfl⟩; omega
  have hsub := coprimeHalfOddSumInt_mul_prime_sub_eq hN_odd hq hq2 hcop_qN e
  have hcast := congrArg (Int.cast : ℤ → ZMod p) hsub
  push_cast at hcast
  change (coprimeHalfOddSumInt (N * q) e : ZMod p) =
    (1 - (q : ZMod p) ^ e) * (coprimeHalfOddSumInt N e : ZMod p)
  rw [hcast]
  -- 计算主和：去掉 p 互素因子后按模 N 分成 ((q - 1) / 2) 个完整块（和均为 0）加最后一个半块
  have hmain_drop_p :
      (∑ a ∈ (Finset.Icc 1 ((N * q - 1) / 2)).filter (fun a => Nat.Coprime a N),
          (a : ZMod p) ^ e) =
        ∑ a ∈ (Finset.Icc 1 ((N * q - 1) / 2)).filter (fun a => Nat.Coprime a M),
          (a : ZMod p) ^ e :=
    sum_filter_coprime_mul_prime_eq_mod hp he0
  have hbound_left := odd_mul_half_pred_eq_left hN_odd hq_odd
  -- 前 K 个完整模 N 周期块的过滤奇次幂和恒为 0
  have hfull_blocks : ∀ K : ℕ,
      (∑ a ∈ (Finset.Icc 1 (K * N)).filter (fun a => Nat.Coprime a M), (a : ZMod p) ^ e) = 0 := by
    intro K
    induction K with
    | zero => simp
    | succ c ih =>
        have hsplit_Icc :
            Finset.Icc 1 ((c + 1) * N) =
              Finset.Icc 1 (c * N) ∪ Finset.Icc (c * N + 1) ((c + 1) * N) := by
          ext a
          simp only [Finset.mem_Icc, Finset.mem_union]
          have : (c + 1) * N = c * N + N := by ring
          have : 1 ≤ N := Nat.mul_pos hp.pos hM_pos
          omega
        have hdisj : Disjoint (Finset.Icc 1 (c * N)) (Finset.Icc (c * N + 1) ((c + 1) * N)) := by
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          rw [Finset.mem_Icc] at ha1 ha2
          omega
        rw [hsplit_Icc, Finset.filter_union,
          Finset.sum_union (Finset.disjoint_filter_filter hdisj), ih, zero_add]
        exact full_period_odd_pow_sum_eq_zero_mod hp hp2 hM_pos he
  -- 拆出最后一个模 N 半块 [((q - 1) / 2) * N + 1, ((q - 1) / 2) * N + (N - 1) / 2]
  let mq : ℕ := (q - 1) / 2
  have hsplit_top :
      Finset.Icc 1 (mq * N + (N - 1) / 2) =
        Finset.Icc 1 (mq * N) ∪ Finset.Icc (mq * N + 1) (mq * N + (N - 1) / 2) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj_top :
      Disjoint (Finset.Icc 1 (mq * N)) (Finset.Icc (mq * N + 1) (mq * N + (N - 1) / 2)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rw [Finset.mem_Icc] at ha1 ha2
    omega
  have hhalf_shift :
      (∑ a ∈ (Finset.Icc (mq * N + 1) (mq * N + (N - 1) / 2)).filter (fun a => Nat.Coprime a M),
          (a : ZMod p) ^ e) =
        ∑ b ∈ (Finset.Icc 1 ((N - 1) / 2)).filter (fun b => Nat.Coprime b M),
          (b : ZMod p) ^ e := by
    have hdvd_MN : M ∣ N := dvd_mul_left M p
    have hdvd_pN : p ∣ N := dvd_mul_right p M
    refine Finset.sum_nbij' (fun a => a - mq * N) (fun b => mq * N + b) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      have ha_eq : mq * N + (a - mq * N) = a := Nat.add_sub_of_le (by omega)
      have hcop_b : Nat.Coprime (a - mq * N) M := by
        rw [← coprime_mul_add_iff_of_dvd hdvd_MN mq (a - mq * N), ha_eq]
        exact ha.2
      exact ⟨⟨by omega, by omega⟩, hcop_b⟩
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      exact ⟨⟨by omega, by omega⟩, (coprime_mul_add_iff_of_dvd hdvd_MN mq b).mpr hb.2⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      exact Nat.add_sub_of_le (by omega)
    · intro b _
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      have ha_eq : a = mq * N + (a - mq * N) := (Nat.add_sub_of_le (by omega)).symm
      conv_lhs => rw [ha_eq]
      have hmqN0 : ((mq * N : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_mul_of_dvd_right hdvd_pN mq)
      rw [Nat.cast_add, hmqN0, zero_add]
  have hmain_eval :
      (∑ a ∈ (Finset.Icc 1 ((N * q - 1) / 2)).filter (fun a => Nat.Coprime a N),
          (a : ZMod p) ^ e) =
        (coprimeHalfOddSumInt N e : ZMod p) := by
    rw [hmain_drop_p, hbound_left]
    change (∑ a ∈ (Finset.Icc 1 (mq * N + (N - 1) / 2)).filter (fun a => Nat.Coprime a M),
        (a : ZMod p) ^ e) = (coprimeHalfOddSumInt N e : ZMod p)
    rw [hsplit_top, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter hdisj_top),
      hfull_blocks mq, zero_add, hhalf_shift,
      ← sum_filter_coprime_mul_prime_eq_mod hp he0]
    unfold coprimeHalfOddSumInt
    push_cast
    rfl
  rw [hmain_eval]
  unfold coprimeHalfOddSumInt
  push_cast
  ring

/-- **核心主定理 (`coprimeHalfOddSum_mul_prime_mod_left`)**：
设 `p, q` 为互异奇素数（`p.Prime`, `q.Prime`, `p ≠ q`, `2 < p`, `2 < q`），则对**一切** `d : ℕ`
（奇指数 `2 * d + 1`），在 `ZMod p` 中无条件恒有：
`(coprimeHalfOddSumInt (p * q) (2 * d + 1) : ZMod p) =
  (1 - (q : ZMod p) ^ (2 * d + 1)) * (coprimeHalfOddSumInt p (2 * d + 1) : ZMod p)`！ -/
theorem coprimeHalfOddSum_mul_prime_mod_left {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) (d : ℕ) :
    (coprimeHalfOddSumInt (p * q) (2 * d + 1) : ZMod p) =
      (1 - (q : ZMod p) ^ (2 * d + 1)) * (coprimeHalfOddSumInt p (2 * d + 1) : ZMod p) := by
  simpa using coprimeHalfOddSumInt_mul_odd_mul_prime_mod (M := 1) hp hp2 odd_one
    hq hq2 hpq (Nat.coprime_one_right q) ⟨d, rfl⟩

/-- **对称右因子定理 (`coprimeHalfOddSum_mul_prime_mod_right`)**：
对互异奇素数 `p, q` 与任意 `d : ℕ`，在 `ZMod q` 中恒有：
`(coprimeHalfOddSumInt (p * q) (2 * d + 1) : ZMod q) =
  (1 - (p : ZMod q) ^ (2 * d + 1)) * (coprimeHalfOddSumInt q (2 * d + 1) : ZMod q)`！ -/
theorem coprimeHalfOddSum_mul_prime_mod_right {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) (d : ℕ) :
    (coprimeHalfOddSumInt (p * q) (2 * d + 1) : ZMod q) =
      (1 - (p : ZMod q) ^ (2 * d + 1)) * (coprimeHalfOddSumInt q (2 * d + 1) : ZMod q) := by
  rw [mul_comm p q]
  exact coprimeHalfOddSum_mul_prime_mod_left hq hp hpq.symm hq2 hp2 d

/-- `k ≥ 1`（指数 `2 * k - 1`）在环同态 `ZMod.castHom : ZMod (p * q) →+* ZMod p` 下的左欧拉因子包装定理。 -/
theorem coprimeHalfOddSum_castHom_left {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) (hk : 1 ≤ k) :
    ZMod.castHom (dvd_mul_right p q) (ZMod p) (coprimeHalfOddSum (p * q) k) =
      (1 - (q : ZMod p) ^ (2 * k - 1)) * coprimeHalfOddSum p k := by
  rw [← intCast_coprimeHalfOddSumInt_eq_coprimeHalfOddSum (p * q) k,
    ← intCast_coprimeHalfOddSumInt_eq_coprimeHalfOddSum p k, map_intCast]
  have hk_eq : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [hk_eq]
  exact coprimeHalfOddSum_mul_prime_mod_left hp hq hpq hp2 hq2 (k - 1)

/-- `k ≥ 1`（指数 `2 * k - 1`）在环同态 `ZMod.castHom : ZMod (p * q) →+* ZMod q` 下的右欧拉因子包装定理。 -/
theorem coprimeHalfOddSum_castHom_right {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) (hk : 1 ≤ k) :
    ZMod.castHom (dvd_mul_left q p) (ZMod q) (coprimeHalfOddSum (p * q) k) =
      (1 - (p : ZMod q) ^ (2 * k - 1)) * coprimeHalfOddSum q k := by
  rw [← intCast_coprimeHalfOddSumInt_eq_coprimeHalfOddSum (p * q) k,
    ← intCast_coprimeHalfOddSumInt_eq_coprimeHalfOddSum q k, map_intCast]
  have hk_eq : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [hk_eq]
  exact coprimeHalfOddSum_mul_prime_mod_right hp hq hpq hp2 hq2 (k - 1)

/-- **中国剩余定理双通道合并主定理 (`coprimeHalfOddSum_mul_prime_crt`)**：
对互异奇素数 `p, q` 与一切 `k ≥ 1`，`ZMod (p * q)` 中的复合模互素半区间奇次幂和
`coprimeHalfOddSum (p * q) k` 在中国剩余同构 `ZMod (p * q) ≃+* ZMod p × ZMod q` 下精确分解为
左右两个欧拉因子扭转半区间和的有序对！ -/
theorem coprimeHalfOddSum_mul_prime_crt {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) (hk : 1 ≤ k) :
    ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) (coprimeHalfOddSum (p * q) k) =
      ((1 - (q : ZMod p) ^ (2 * k - 1)) * coprimeHalfOddSum p k,
        (1 - (p : ZMod q) ^ (2 * k - 1)) * coprimeHalfOddSum q k) := by
  rw [← intCast_coprimeHalfOddSumInt_eq_coprimeHalfOddSum (p * q) k,
    ← intCast_coprimeHalfOddSumInt_eq_coprimeHalfOddSum p k,
    ← intCast_coprimeHalfOddSumInt_eq_coprimeHalfOddSum q k, map_intCast]
  have hk_eq : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  ext
  · change (coprimeHalfOddSumInt (p * q) (2 * k - 1) : ZMod p) = _
    rw [hk_eq]
    exact coprimeHalfOddSum_mul_prime_mod_left hp hq hpq hp2 hq2 (k - 1)
  · change (coprimeHalfOddSumInt (p * q) (2 * k - 1) : ZMod q) = _
    rw [hk_eq]
    exact coprimeHalfOddSum_mul_prime_mod_right hp hq hpq hp2 hq2 (k - 1)

/-- 有限个奇数之积仍为奇数。 -/
theorem odd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, Odd (f i)) :
    Odd (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact Odd.mul (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **任意有限个互异奇素数之积的欧拉因子分解定理 (`coprimeHalfOddSumInt_prime_mul_finset_prod_mod`)**：
设 `p > 2` 为奇素数，`T : Finset ℕ` 为不含 `p` 的任意有限奇素数集合（`∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ≠ p`），
则对一切 `d : ℕ`，在 `ZMod p` 中无条件成立：
`(coprimeHalfOddSumInt (p * ∏ q ∈ T, q) (2 * d + 1) : ZMod p) =
  (∏ q ∈ T, (1 - (q : ZMod p) ^ (2 * d + 1))) * (coprimeHalfOddSumInt p (2 * d + 1) : ZMod p)`！ -/
theorem coprimeHalfOddSumInt_prime_mul_finset_prod_mod {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ≠ p) (d : ℕ) :
    (coprimeHalfOddSumInt (p * ∏ q ∈ T, q) (2 * d + 1) : ZMod p) =
      (∏ q ∈ T, (1 - (q : ZMod p) ^ (2 * d + 1))) *
        (coprimeHalfOddSumInt p (2 * d + 1) : ZMod p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q₀ T hq₀_notMem ih =>
      have hq₀_info := hT q₀ (Finset.mem_insert_self q₀ T)
      have hT_sub : ∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ≠ p :=
        fun q hq => hT q (Finset.mem_insert_of_mem hq)
      have hM_odd : Odd (∏ q ∈ T, q) := by
        apply odd_finset_prod
        intro q hq
        have hqp := hT_sub q hq
        exact hqp.1.odd_of_ne_two (by omega)
      have hcop_q₀ : Nat.Coprime q₀ (∏ q ∈ T, q) := by
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        have hq_ne : q₀ ≠ q := fun heq => hq₀_notMem (heq ▸ hq)
        exact (Nat.coprime_primes hq₀_info.1 (hT_sub q hq).1).mpr hq_ne
      have hmul_rew : p * (∏ q ∈ insert q₀ T, q) = p * (∏ q ∈ T, q) * q₀ := by
        rw [Finset.prod_insert hq₀_notMem]
        ring
      rw [hmul_rew,
        coprimeHalfOddSumInt_mul_odd_mul_prime_mod hp hp2 hM_odd
          hq₀_info.1 hq₀_info.2.1 hq₀_info.2.2.symm hcop_q₀ ⟨d, rfl⟩,
        ih hT_sub, Finset.prod_insert hq₀_notMem, mul_assoc]

/-- **任意无平方因子奇合数 `∏ q ∈ S, q` 模其任意素因子 `p ∈ S` 的欧拉乘积定理
(`coprimeHalfOddSumInt_finset_prod_mod_of_mem`)**：
对任意有限奇素数集合 `S : Finset ℕ`（`∀ q ∈ S, q.Prime ∧ 2 < q`）、任意 `p ∈ S` 与任意 `d : ℕ`，
在 `ZMod p` 中恒有：
`(coprimeHalfOddSumInt (∏ q ∈ S, q) (2 * d + 1) : ZMod p) =
  (∏ q ∈ S.erase p, (1 - (q : ZMod p) ^ (2 * d + 1))) * (coprimeHalfOddSumInt p (2 * d + 1) : ZMod p)`！ -/
theorem coprimeHalfOddSumInt_finset_prod_mod_of_mem (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ 2 < q) {p : ℕ} (hp_mem : p ∈ S) (d : ℕ) :
    (coprimeHalfOddSumInt (∏ q ∈ S, q) (2 * d + 1) : ZMod p) =
      (∏ q ∈ S.erase p, (1 - (q : ZMod p) ^ (2 * d + 1))) *
        (coprimeHalfOddSumInt p (2 * d + 1) : ZMod p) := by
  have hp_info := hS p hp_mem
  have hprod_split : (∏ q ∈ S, q) = p * ∏ q ∈ S.erase p, q :=
    (Finset.mul_prod_erase S id hp_mem).symm
  rw [hprod_split]
  apply coprimeHalfOddSumInt_prime_mul_finset_prod_mod hp_info.1 hp_info.2 (S.erase p)
  intro q hq
  rw [Finset.mem_erase] at hq
  exact ⟨(hS q hq.2).1, (hS q hq.2).2, hq.1⟩

end MonotoneConeAndCompositeSum

/-! ## 6. 公理依赖审计 (`#print axioms`) -/

#print axioms MonotoneConeAndCompositeSum.bernoulli_two_mul_ne_zero
#print axioms MonotoneConeAndCompositeSum.not_sq_dvd_bernoulli_even_den
#print axioms MonotoneConeAndCompositeSum.monotoneBernoulliProd_eq_prefix_pow_prod
#print axioms MonotoneConeAndCompositeSum.dvd_bernoulliPrefixProd_den_of_mem_bernoulliRegularPrimes
#print axioms MonotoneConeAndCompositeSum.mem_bernoulliRegularPrimes_iff_dvd_prefixProd_den
#print axioms MonotoneConeAndCompositeSum.infinite_bernoulliRegularPrimes_iff_unbounded_first_period_cone_den
#print axioms MonotoneConeAndCompositeSum.coprime_monotoneBernoulliProd_den_of_periodicHit
#print axioms MonotoneConeAndCompositeSum.infinite_bernoulliRegularPrimes_iff_not_exists_finite_S0_cone
#print axioms MonotoneConeAndCompositeSum.regularPrimeConjecture_iff_unbounded_first_period_cone_den
#print axioms MonotoneConeAndCompositeSum.regularPrimeConjecture_iff_not_exists_finite_S0_cone
#print axioms MonotoneConeAndCompositeSum.coprimeHalfOddSum_mul_prime_mod_left
#print axioms MonotoneConeAndCompositeSum.coprimeHalfOddSum_mul_prime_mod_right
#print axioms MonotoneConeAndCompositeSum.coprimeHalfOddSum_mul_prime_crt
#print axioms MonotoneConeAndCompositeSum.coprimeHalfOddSumInt_prime_mul_finset_prod_mod
#print axioms MonotoneConeAndCompositeSum.coprimeHalfOddSumInt_finset_prod_mod_of_mem
