/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib

/-!
# 正则素数独立研究：核心目标定义与基础桥接引理 (`IndependentTargets`)

本模块仅依赖标准 `Mathlib`（零第三方私有库依赖，支持任意环境直接 `lake build`），完成两项核心工作：
（注：与上游 `FormalConjectures.Wikipedia.RegularPrimes` 及 `OMAStatements.S_oeis_a000928`
的编译期 `rfl` 逐字对齐核验单独存放于可选伴随模块 `UpstreamAlignment.lean` 中。）

1. **核心目标精确定义（纯 Mathlib 表述）**：
   - 类群版正则素数 `IsRegularPrime`、集合 `regularPrimes` 及无穷性猜想 `RegularPrimeConjecture`；
   - 伯努利数判别版非正则谓词 `IsIrregular`、计数函数 `regularCount` 及渐近密度猜想
     `RegularPrimeDensityConjecture`（渐近比例 `Real.exp (-1 / 2)`）。

2. **无条件基础热身与桥接定理（零 `sorry`、零自定义公理）**：
   - `bernoulli_eq_bernoulli'_of_even`：偶数指标下两套伯努利数符号约定完全一致；
   - `not_isIrregular_iff_bernoulli'_criterion`：将 `¬ IsIrregular p`
     与 Kummer 判别准则中的 `bernoulli'` 条件严格等价桥接；
   - `infinite_bernoulliRegularPrimes_of_tendsto_ne_zero` 与
     `infinite_bernoulliRegularPrimes_of_density`：无条件证明若正则素数在素数中的渐近密度趋于
     非零极限（特别地 `Real.exp (-1 / 2)`），则满足伯努利正则判别的素数有无穷多个；
   - `regularPrimeConjecture_of_kummer_and_density`：在 Kummer 判别准则下，由渐近密度猜想直接推出
     无穷多正则素数猜想；
   - 小素数 `2, 3, 5` 的伯努利正则性无条件验证。
-/

open scoped NumberField
open Filter Topology

namespace IndependentTargets

/- ## 1. 核心目标定义（纯 Mathlib 表述） -/

/-- 自然数素数 `p` 称为正则素数（类群定义），若 `p` 与第 `p` 分圆域整数环的类数互素。 -/
noncomputable def IsRegularPrime (p : ℕ) [Fact p.Prime] : Prop :=
  p.Coprime <| Fintype.card <| ClassGroup (𝓞 <| CyclotomicField p ℚ)

/-- 正则素数集合（类群定义）。 -/
def regularPrimes : Set ℕ :=
  { p | ∃ (hp : Nat.Prime p), @IsRegularPrime p ⟨hp⟩ }

/-- 非正则素数集合（类群定义）。 -/
def irregularPrimes : Set ℕ :=
  { p | ∃ (hp : Nat.Prime p), ¬ @IsRegularPrime p ⟨hp⟩ }

/-- 正则素数无穷性猜想：存在无穷多个正则素数。 -/
def RegularPrimeConjecture : Prop :=
  regularPrimes.Infinite

/-- 伯努利数判别版非正则谓词：存在偶数 `k ∈ [2, p - 3]` 使得 `p` 整除 `B_k` 的分子。 -/
def IsIrregular (p : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 2 (p - 3), Even k ∧ (p : ℤ) ∣ (bernoulli k).num

/-- 伯努利数判别版正则素数集合。 -/
def bernoulliRegularPrimes : Set ℕ :=
  { p | p.Prime ∧ ¬ IsIrregular p }

open Classical in
/-- 不超过 `x` 的（伯努利判别版）正则素数个数。 -/
noncomputable def regularCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun p => p.Prime ∧ ¬ IsIrregular p).card

/-- Siegel 渐近密度猜想：正则素数在全体素数中的渐近比例趋于 `e^{-1/2}`。 -/
def RegularPrimeDensityConjecture : Prop :=
  Tendsto (fun x : ℕ => (regularCount x : ℝ) / Nat.primeCounting x) atTop
    (𝓝 (Real.exp (-1 / 2)))

/- ## 2. 伯努利符号约定桥接引理 (`bernoulli` vs `bernoulli'`) -/

/-- 对任意偶数 `k`，Mathlib 中的 `bernoulli k` 与 `bernoulli' k` 完全相等。 -/
theorem bernoulli_eq_bernoulli'_of_even {k : ℕ} (hk : Even k) :
    bernoulli k = bernoulli' k := by
  rw [bernoulli_eq_bernoulli'_of_ne_one]
  intro h1
  rw [h1] at hk
  exact Nat.not_even_one hk

/-- `¬ IsIrregular p` 与 Kummer 判别式右侧 `bernoulli'` 表述严格等价。 -/
theorem not_isIrregular_iff_bernoulli'_criterion (p : ℕ) :
    ¬ IsIrregular p ↔
      ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num := by
  unfold IsIrregular
  push Not
  constructor
  · intro h k hk heven
    rw [← bernoulli_eq_bernoulli'_of_even heven]
    exact h k hk heven
  · intro h k hk heven
    rw [bernoulli_eq_bernoulli'_of_even heven]
    exact h k hk heven

/- ## 3. 计数上界与渐近密度推出无穷多正则素数（纯 Mathlib 无条件证明） -/

/-- 若 `bernoulliRegularPrimes` 有限，则计数函数 `regularCount x` 有与 `x` 无关的常数上界。 -/
theorem regularCount_le_of_finite (hfin : bernoulliRegularPrimes.Finite) (x : ℕ) :
    regularCount x ≤ hfin.toFinset.card := by
  classical
  unfold regularCount
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp
  rw [Set.Finite.mem_toFinset]
  exact hp.2

/-- 若 `bernoulliRegularPrimes` 有限，则正则素数在全体素数中的比例趋于 `0`。 -/
theorem tendsto_regularRatio_zero_of_finite (hfin : bernoulliRegularPrimes.Finite) :
    Tendsto (fun x : ℕ => (regularCount x : ℝ) / Nat.primeCounting x) atTop (𝓝 0) := by
  have hbound : ∀ x : ℕ,
      (regularCount x : ℝ) / Nat.primeCounting x ≤
        (hfin.toFinset.card : ℝ) / Nat.primeCounting x := by
    intro x
    apply div_le_div_of_nonneg_right
    · exact Nat.cast_le.mpr (regularCount_le_of_finite hfin x)
    · exact Nat.cast_nonneg _
  have hnonneg : ∀ x : ℕ, 0 ≤ (regularCount x : ℝ) / Nat.primeCounting x := by
    intro x
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hprime_top : Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have hupper_zero :
      Tendsto (fun x : ℕ => (hfin.toFinset.card : ℝ) / Nat.primeCounting x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hprime_top
  exact squeeze_zero hnonneg hbound hupper_zero

/-- 若正则素数比例趋于任意非零实数 `c ≠ 0`，则伯努利正则素数集必为无穷集。 -/
theorem infinite_bernoulliRegularPrimes_of_tendsto_ne_zero {c : ℝ} (hc : c ≠ 0)
    (htend : Tendsto (fun x : ℕ => (regularCount x : ℝ) / Nat.primeCounting x) atTop (𝓝 c)) :
    bernoulliRegularPrimes.Infinite := by
  intro hfin
  have hzero := tendsto_regularRatio_zero_of_finite hfin
  have heq : c = 0 := tendsto_nhds_unique htend hzero
  exact hc heq

/-- 核心热身定理：渐近密度猜想（比例趋于 `e^{-1/2}`）无条件推出存在无穷多个伯努利正则素数。 -/
theorem infinite_bernoulliRegularPrimes_of_density
    (hdens : RegularPrimeDensityConjecture) :
    bernoulliRegularPrimes.Infinite :=
  infinite_bernoulliRegularPrimes_of_tendsto_ne_zero (Real.exp_ne_zero (-1 / 2)) hdens

/-- 在 Kummer 判别准则下，伯努利正则素数集合与类群正则素数集合完全一致。 -/
theorem bernoulliRegularPrimes_eq_regularPrimes_of_kummer
    (hkummer : ∀ (p : ℕ) [Fact p.Prime],
      IsRegularPrime p ↔
        ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num) :
    bernoulliRegularPrimes = regularPrimes := by
  ext p
  simp only [bernoulliRegularPrimes, regularPrimes, Set.mem_ofPred]
  constructor
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    exact (hkummer p).mpr ((not_isIrregular_iff_bernoulli'_criterion p).mp hnot)
  · rintro ⟨hp, hreg⟩
    refine ⟨hp, ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    exact (not_isIrregular_iff_bernoulli'_criterion p).mpr ((hkummer p).mp hreg)

/-- 桥接推论：在 Kummer 判别准则下，渐近密度猜想直接蕴涵无穷多正则素数猜想。 -/
theorem regularPrimeConjecture_of_kummer_and_density
    (hkummer : ∀ (p : ℕ) [Fact p.Prime],
      IsRegularPrime p ↔
        ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num)
    (hdens : RegularPrimeDensityConjecture) :
    RegularPrimeConjecture := by
  unfold RegularPrimeConjecture
  rw [← bernoulliRegularPrimes_eq_regularPrimes_of_kummer hkummer]
  exact infinite_bernoulliRegularPrimes_of_density hdens

/- ## 4. 小素数的无条件伯努利正则性验证 -/

/-- `p < 5` 时区间 `[2, p - 3]` 为空，故自动满足 `¬ IsIrregular p`。 -/
theorem not_isIrregular_of_lt_five {p : ℕ} (hp : p < 5) : ¬ IsIrregular p := by
  rintro ⟨k, hk, -, -⟩
  rw [Finset.mem_Icc] at hk
  omega

/-- 素数 `2` 是伯努利正则素数。 -/
theorem two_mem_bernoulliRegularPrimes : 2 ∈ bernoulliRegularPrimes :=
  ⟨Nat.prime_two, not_isIrregular_of_lt_five (by norm_num)⟩

/-- 素数 `3` 是伯努利正则素数。 -/
theorem three_mem_bernoulliRegularPrimes : 3 ∈ bernoulliRegularPrimes :=
  ⟨Nat.prime_three, not_isIrregular_of_lt_five (by norm_num)⟩

/-- 素数 `5` 是伯努利正则素数（`B_2 = 1/6`，分子为 `1`，不被 `5` 整除）。 -/
theorem five_mem_bernoulliRegularPrimes : 5 ∈ bernoulliRegularPrimes := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨k, hk, -, hdvd⟩
  rw [Finset.mem_Icc] at hk
  have hk2 : k = 2 := by omega
  rw [hk2, bernoulli_two] at hdvd
  norm_num at hdvd

end IndependentTargets

/- ## 5. 公理依赖审计 (`#print axioms`) -/

#print axioms IndependentTargets.bernoulli_eq_bernoulli'_of_even
#print axioms IndependentTargets.not_isIrregular_iff_bernoulli'_criterion
#print axioms IndependentTargets.infinite_bernoulliRegularPrimes_of_density
#print axioms IndependentTargets.regularPrimeConjecture_of_kummer_and_density
#print axioms IndependentTargets.two_mem_bernoulliRegularPrimes
#print axioms IndependentTargets.three_mem_bernoulliRegularPrimes
#print axioms IndependentTargets.five_mem_bernoulliRegularPrimes
