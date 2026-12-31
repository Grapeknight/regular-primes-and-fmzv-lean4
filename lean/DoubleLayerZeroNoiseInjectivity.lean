/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib
import IndependentTargets

/-!
# 双层对称子区间无权幂和的零背景碰撞单射定理与精确碰撞能量公式 (`DoubleLayerZeroNoiseInjectivity`)

本模块仅依赖纯 `Mathlib` 与 `IndependentTargets`，以**零 `sorry`、零自定义 `axiom`、零 `native_decide`**
的最高形式化标准，完整机械化证明第 22 卷
（`notes/22_ZeroNoise_SubInterval_Injectivity_and_PoleGraph.md`）建立的全部核心代数与算术定理：

1. **双层代数锁定层与模 `12` 伪零点退化反例机制（§1）**：
   - 偶底双层模型 `s2 u b = 2 * (u - 1) * b`、`s4 u b = (u - 1) * (2 * u + 1) * b`；
   - 奇底双层模型 `sigma1 l w b = (l / 2) * (w - 1) * b`、
     `sigma2 l w b = (l / 2) * (w - 1) * (l * w + l - 1) * b`；
   - **定理 A (`double_layer_even_lock` & `double_layer_odd_lock`)**：在任意特征非 `2` 的域及 `ZMod p` 上，
     双层非零碰撞唯一锁定底幂因子与伯努利分量（`u₁ = u₂ ∧ b₁ = b₂` 及 `w₁ = w₂ ∧ b₁ = b₂`）；
   - **模 `12` 退化反例机制 (`mod12_sigma6_degenerates_on_base2_pseudozero`)**：严格证明当 `u = 1` 时
     模 `6` 分量退化为 `(3 / 2) * (v - 1) * b = sigma1 3 v b`，并在 `v₁ ≠ v₂` 时构造显式非零伪碰撞，
     从代数上彻底解释为何双层平方底 `(3, 9)` 严格优于 `(3, 6)`。

2. **伯努利多项式普适 Raabe 乘法定理、特征 `0` 双层二次因式分解与模 `p` 无权子区间幂和桥接（§2）**：
   - 在 `ℚ[X]` 上纯初等无条件证明对一切 `m ≥ 1, n ≥ 0` 成立的**普适 Raabe 乘法分布定理**
     `raabe_bernoulli_polynomial` 与 `raabe_bernoulli_eval`；
   - 导出特征 `0` (`ℚ`) 上偶底 `(1/2, 1/4)` 与任意奇素数底 `(l, l^2)` 对称互素代表集 `symCoprimeReps`
     的 Raabe 二次因式分解恒等式：
     * `bernoulli_eval_half_sub_bernoulli'`
     * `bernoulli_eval_quarter_sub_bernoulli'`
     * `odd_double_layer_quadratic_factorization`
     * `bernoulli_sum_symCoprimeReps_prime` & `bernoulli_sum_symCoprimeReps_prime_sq`；
   - 结合 Faulhaber 公式、`Bernoulli.vonStaudt_clausen` 局部整性与商集对称折叠置换，无条件证明第 22 卷
     **定理 22.1 式 (1.2)–(1.4)**：将纯无权短子区间奇次幂和 `S2Mod`、`S4Mod`、`SigmaMod p l`、
     `SigmaMod p (l^2)` 精确桥接至模 `p` 除指标伯努利向量 `bMod p k`。

3. **生成集条件下的全局单射定理、零背景碰撞能量精确恒等式与具体群生成验证（§3，定理 B1–B4）**：
   - 在公理化最小分离条件 `IsSeparatingBaseFamily` 下无条件证明：
     * **定理 B1 (`psi_eq_zero_iff_bernoulli_eq_zero`)**：`Ψ k = 0 ↔ b k = 0`；
     * **定理 B2 (`psi_injective_on_regular_indices`)**：`Ψ k₁ = Ψ k₂ ∧ k₁ ≠ k₂ → b k₁ = 0 ∧ b k₂ = 0`
       （非零桶非对角偶然碰撞对数恒等于 `0`）；
     * **定理 B3 (`zero_noise_collision_energy_eq`)**：在 `ℕ` 与 `ℤ` 上严格成立无背景余项恒等式
       `E₂ = (|I| - i) + i^2 = |I| + i * (i - 1)`；
     * **定理 B4 (`regular_iff_no_zero_and_injective` & `irregularity_le_one_iff_collision_energy_eq_card`)**：
       `i = 0`、`i ≤ 1`、`i ≥ 2` 的无零点、全局单射与纯碰撞能量充要判据；
   - 在具体循环乘法群 `(ZMod p)ˣ` 上严格证明：当底平方集合生成二次剩余子群时，
     `IsSeparatingBaseFamily` 对全体候选半指标 `1 ≤ k < (p - 1) / 2` 无条件成立。

4. **与 `IndependentTargets.IsRegularPrime`、不规则指数及高维特征和的顶层算术桥接（§4–§5）**：
   - 将纯无权短子区间幂和映射 `unweightedSubintervalPsi` 直接桥接至 `irregIndex p`、
     `IndependentTargets.IsIrregular p`、`IndependentTargets.bernoulliRegularPrimes`
     以及类群定义 `IndependentTargets.IsRegularPrime p`；
   - 证明 `𝔽_p^D` 上的高维加性特征和 Parseval–Plancherel 恒等式（第 22 卷式 2.4）。
-/

open Finset Polynomial
open IndependentTargets

namespace DoubleLayerZeroNoiseInjectivity

/-! ## 1. 双层代数锁定层与模 `12` 伪零点退化反例机制 -/

/-- 偶底 `(2, 4)` 第一层（半区间）代数模型：`s₂(u, b) = 2(u - 1)b`。 -/
def s2 {R : Type*} [CommRing R] (u b : R) : R :=
  2 * (u - 1) * b

/-- 偶底 `(2, 4)` 第二层（四分之一区间）代数模型：`s₄(u, b) = (u - 1)(2u + 1)b`。 -/
def s4 {R : Type*} [CommRing R] (u b : R) : R :=
  (u - 1) * (2 * u + 1) * b

/-- 奇素数底 `l` 第一层代数模型：`σ₁(l, w, b) = (l / 2)(w - 1)b`。 -/
def sigma1 {F : Type*} [Field F] (l w b : F) : F :=
  (l / 2) * (w - 1) * b

/-- 奇素数底 `(l, l^2)` 第二层代数模型：`σ₂(l, w, b) = (l / 2)(w - 1)(lw + l - 1)b`。 -/
def sigma2 {F : Type*} [Field F] (l w b : F) : F :=
  (l / 2) * (w - 1) * (l * w + l - 1) * b

/-- 模 `12` 分划中的模 `6` 子区间代数分量：`σ₆(u, v, b) = ((6uv - 2u - 3v - 1) / 2) b`。 -/
def sigma6 {F : Type*} [Field F] (u v b : F) : F :=
  ((6 * u * v - 2 * u - 3 * v - 1) / 2) * b

/-- 偶底双层商结构恒等式：`2 * s4 u b = (2 * u + 1) * s2 u b`。 -/
theorem two_mul_s4_eq_mul_s2 {R : Type*} [CommRing R] (u b : R) :
    2 * s4 u b = (2 * u + 1) * s2 u b := by
  unfold s2 s4
  ring

/-- 奇底双层商结构恒等式：`sigma2 l w b = (l * w + l - 1) * sigma1 l w b`。 -/
theorem sigma2_eq_mul_sigma1 {F : Type*} [Field F] (l w b : F) :
    sigma2 l w b = (l * w + l - 1) * sigma1 l w b := by
  unfold sigma1 sigma2
  ring

@[simp]
theorem s2_zero_right {R : Type*} [CommRing R] (u : R) : s2 u 0 = 0 := by
  simp [s2]

@[simp]
theorem s4_zero_right {R : Type*} [CommRing R] (u : R) : s4 u 0 = 0 := by
  simp [s4]

@[simp]
theorem s2_one_left {R : Type*} [CommRing R] (b : R) : s2 1 b = 0 := by
  simp [s2]

@[simp]
theorem s4_one_left {R : Type*} [CommRing R] (b : R) : s4 1 b = 0 := by
  simp [s4]

@[simp]
theorem sigma1_zero_right {F : Type*} [Field F] (l w : F) : sigma1 l w 0 = 0 := by
  simp [sigma1]

@[simp]
theorem sigma2_zero_right {F : Type*} [Field F] (l w : F) : sigma2 l w 0 = 0 := by
  simp [sigma2]

@[simp]
theorem sigma1_one_mid {F : Type*} [Field F] (l b : F) : sigma1 l 1 b = 0 := by
  simp [sigma1]

@[simp]
theorem sigma2_one_mid {F : Type*} [Field F] (l b : F) : sigma2 l 1 b = 0 := by
  simp [sigma2]

/-- 特征非 `2` 的域上，`s2 u b = 0 ↔ u = 1 ∨ b = 0`。 -/
theorem s2_eq_zero_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (u b : F) :
    s2 u b = 0 ↔ u = 1 ∨ b = 0 := by
  unfold s2
  rw [mul_eq_zero, mul_eq_zero, or_iff_right h2, sub_eq_zero]

/-- 特征非 `2` 且 `l ≠ 0` 的域上，`sigma1 l w b = 0 ↔ w = 1 ∨ b = 0`。 -/
theorem sigma1_eq_zero_iff {F : Type*} [Field F] {l : F} (hl : l ≠ 0) (h2 : (2 : F) ≠ 0)
    (w b : F) :
    sigma1 l w b = 0 ↔ w = 1 ∨ b = 0 := by
  unfold sigma1
  have hl2 : l / 2 ≠ 0 := div_ne_zero hl h2
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hl2, sub_eq_zero]

/-- **任意域上的偶底双层商唯一锁定引理**：
若 `(2 : F) ≠ 0`，`s2 u₁ b₁ = s2 u₂ b₂ ≠ 0` 且 `s4 u₁ b₁ = s4 u₂ b₂`，则 `u₁ = u₂ ∧ b₁ = b₂`。 -/
theorem double_layer_even_lock_field {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {u₁ b₁ u₂ b₂ : F}
    (hs2 : s2 u₁ b₁ = s2 u₂ b₂) (hne : s2 u₁ b₁ ≠ 0) (hs4 : s4 u₁ b₁ = s4 u₂ b₂) :
    u₁ = u₂ ∧ b₁ = b₂ := by
  have hrel : (2 * u₁ + 1) * s2 u₁ b₁ = (2 * u₂ + 1) * s2 u₁ b₁ := by
    calc
      (2 * u₁ + 1) * s2 u₁ b₁ = 2 * s4 u₁ b₁ := (two_mul_s4_eq_mul_s2 u₁ b₁).symm
      _ = 2 * s4 u₂ b₂ := by rw [hs4]
      _ = (2 * u₂ + 1) * s2 u₂ b₂ := two_mul_s4_eq_mul_s2 u₂ b₂
      _ = (2 * u₂ + 1) * s2 u₁ b₁ := by rw [← hs2]
  have hlin : 2 * u₁ + 1 = 2 * u₂ + 1 := mul_right_cancel₀ hne hrel
  have hu : u₁ = u₂ := mul_left_cancel₀ h2 (add_right_cancel hlin)
  subst hu
  have hprefix_ne : 2 * (u₁ - 1) ≠ 0 := fun h0 => hne (by unfold s2; rw [h0, zero_mul])
  have hb : b₁ = b₂ := mul_left_cancel₀ hprefix_ne hs2
  exact ⟨rfl, hb⟩

/-- **任意域上的奇底双层商唯一锁定引理**：
若 `l ≠ 0`，`sigma1 l w₁ b₁ = sigma1 l w₂ b₂ ≠ 0` 且 `sigma2 l w₁ b₁ = sigma2 l w₂ b₂`，
则 `w₁ = w₂ ∧ b₁ = b₂`。 -/
theorem double_layer_odd_lock_field {F : Type*} [Field F] {l w₁ b₁ w₂ b₂ : F}
    (hl : l ≠ 0)
    (h1 : sigma1 l w₁ b₁ = sigma1 l w₂ b₂) (hne : sigma1 l w₁ b₁ ≠ 0)
    (h2 : sigma2 l w₁ b₁ = sigma2 l w₂ b₂) :
    w₁ = w₂ ∧ b₁ = b₂ := by
  have hrel : (l * w₁ + l - 1) * sigma1 l w₁ b₁ = (l * w₂ + l - 1) * sigma1 l w₁ b₁ := by
    calc
      (l * w₁ + l - 1) * sigma1 l w₁ b₁ = sigma2 l w₁ b₁ := (sigma2_eq_mul_sigma1 l w₁ b₁).symm
      _ = sigma2 l w₂ b₂ := h2
      _ = (l * w₂ + l - 1) * sigma1 l w₂ b₂ := sigma2_eq_mul_sigma1 l w₂ b₂
      _ = (l * w₂ + l - 1) * sigma1 l w₁ b₁ := by rw [← h1]
  have hlin : l * w₁ + l - 1 = l * w₂ + l - 1 := mul_right_cancel₀ hne hrel
  have hlw : l * w₁ = l * w₂ := by linear_combination hlin
  have hw : w₁ = w₂ := mul_left_cancel₀ hl hlw
  subst hw
  have hprefix_ne : (l / 2) * (w₁ - 1) ≠ 0 :=
    fun h0 => hne (by unfold sigma1; rw [h0, zero_mul])
  have hb : b₁ = b₂ := mul_left_cancel₀ hprefix_ne h1
  exact ⟨rfl, hb⟩

/-- 素数 `p > 2` 时，`(2 : ZMod p) ≠ 0`。 -/
theorem two_ne_zero_zmod {p : ℕ} (_hp : p.Prime) (hp2 : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- 正自然数 `0 < l < p` 时，`(l : ZMod p) ≠ 0`。 -/
theorem natCast_ne_zero_zmod_of_lt {p l : ℕ} (hl0 : 0 < l) (hlp : l < p) :
    (l : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ l := (ZMod.natCast_eq_zero_iff l p).mp h0
  have : p ≤ l := Nat.le_of_dvd hl0 hdvd
  omega

/-- **定理 A1（`ZMod p` 偶底双层商唯一锁定定理 `double_layer_even_lock`）**：
在 `ZMod p`（`p` 为奇素数 `p > 2`）上，若 `s2 u₁ b₁ = s2 u₂ b₂ ≠ 0` 且 `s4 u₁ b₁ = s4 u₂ b₂`，
则必有 `u₁ = u₂ ∧ b₁ = b₂`！ -/
theorem double_layer_even_lock {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {u₁ b₁ u₂ b₂ : ZMod p}
    (hs2 : s2 u₁ b₁ = s2 u₂ b₂) (hne : s2 u₁ b₁ ≠ 0) (hs4 : s4 u₁ b₁ = s4 u₂ b₂) :
    u₁ = u₂ ∧ b₁ = b₂ :=
  double_layer_even_lock_field (two_ne_zero_zmod Fact.out hp2) hs2 hne hs4

/-- **定理 A2（`ZMod p` 奇底双层商唯一锁定定理 `double_layer_odd_lock`）**：
在 `ZMod p`（`Fact p.Prime`）上，若 `(l : ZMod p) ≠ 0`、`(2 : ZMod p) ≠ 0`，且
`sigma1 (l : ZMod p) w₁ b₁ = sigma1 (l : ZMod p) w₂ b₂ ≠ 0`、
`sigma2 (l : ZMod p) w₁ b₁ = sigma2 (l : ZMod p) w₂ b₂`，则必有 `w₁ = w₂ ∧ b₁ = b₂`！ -/
theorem double_layer_odd_lock {p l : ℕ} [Fact p.Prime]
    (hl : (l : ZMod p) ≠ 0) (_h2 : (2 : ZMod p) ≠ 0)
    {w₁ b₁ w₂ b₂ : ZMod p}
    (h1 : sigma1 (l : ZMod p) w₁ b₁ = sigma1 (l : ZMod p) w₂ b₂)
    (hne : sigma1 (l : ZMod p) w₁ b₁ ≠ 0)
    (h2 : sigma2 (l : ZMod p) w₁ b₁ = sigma2 (l : ZMod p) w₂ b₂) :
    w₁ = w₂ ∧ b₁ = b₂ :=
  double_layer_odd_lock_field hl h1 hne h2

/-- `double_layer_odd_lock` 的 `0 < l < p` 自然数条件直接推论。 -/
theorem double_layer_odd_lock_of_lt {p l : ℕ} [Fact p.Prime]
    (hl0 : 0 < l) (hlp : l < p) (hp2 : 2 < p)
    {w₁ b₁ w₂ b₂ : ZMod p}
    (h1 : sigma1 (l : ZMod p) w₁ b₁ = sigma1 (l : ZMod p) w₂ b₂)
    (hne : sigma1 (l : ZMod p) w₁ b₁ ≠ 0)
    (h2 : sigma2 (l : ZMod p) w₁ b₁ = sigma2 (l : ZMod p) w₂ b₂) :
    w₁ = w₂ ∧ b₁ = b₂ :=
  double_layer_odd_lock (natCast_ne_zero_zmod_of_lt hl0 hlp)
    (two_ne_zero_zmod Fact.out hp2) h1 hne h2

/-- 统一偶通道因子锁定引理（同时涵盖 `s2 = 0` 伪零点与 `s2 ≠ 0` 非零碰撞两种情形）：
只要 `b₁ ≠ 0` 且 `b₂ ≠ 0`，双层相等必推出 `u₁ = u₂`。 -/
theorem even_channel_factor_eq_of_bernoulli_ne_zero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {u₁ b₁ u₂ b₂ : F} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hs2 : s2 u₁ b₁ = s2 u₂ b₂) (hs4 : s4 u₁ b₁ = s4 u₂ b₂) :
    u₁ = u₂ := by
  by_cases h0 : s2 u₁ b₁ = 0
  · have hu₁ : u₁ = 1 := ((s2_eq_zero_iff h2 u₁ b₁).mp h0).resolve_right hb₁
    have h0' : s2 u₂ b₂ = 0 := hs2.symm.trans h0
    have hu₂ : u₂ = 1 := ((s2_eq_zero_iff h2 u₂ b₂).mp h0').resolve_right hb₂
    exact hu₁.trans hu₂.symm
  · exact (double_layer_even_lock_field h2 hs2 h0 hs4).1

/-- 统一奇通道因子锁定引理（同时涵盖 `sigma1 = 0` 伪零点与 `sigma1 ≠ 0` 非零碰撞两种情形）：
只要 `l ≠ 0`、`(2 : F) ≠ 0`、`b₁ ≠ 0` 且 `b₂ ≠ 0`，双层相等必推出 `w₁ = w₂`。 -/
theorem odd_channel_factor_eq_of_bernoulli_ne_zero {F : Type*} [Field F]
    {l w₁ b₁ w₂ b₂ : F} (hl : l ≠ 0) (h2 : (2 : F) ≠ 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h1 : sigma1 l w₁ b₁ = sigma1 l w₂ b₂) (h2_eq : sigma2 l w₁ b₁ = sigma2 l w₂ b₂) :
    w₁ = w₂ := by
  by_cases h0 : sigma1 l w₁ b₁ = 0
  · have hw₁ : w₁ = 1 := ((sigma1_eq_zero_iff hl h2 w₁ b₁).mp h0).resolve_right hb₁
    have h0' : sigma1 l w₂ b₂ = 0 := h1.symm.trans h0
    have hw₂ : w₂ = 1 := ((sigma1_eq_zero_iff hl h2 w₂ b₂).mp h0').resolve_right hb₂
    exact hw₁.trans hw₂.symm
  · exact (double_layer_odd_lock_field hl h1 h0 h2_eq).1

/-- **模 `12` 伪零点退化反例机制定理 (`mod12_sigma6_degenerates_on_base2_pseudozero`)**：
当偶底处于伪零点 `u = 1` 时，`((6 * u * v - 2 * u - 3 * v - 1) / 2) * b = (3 / 2) * (v - 1) * b`
（恰好退化为模 `3` 分量 `sigma1 3 v b`，且同时 `s2 1 b = 0, s4 1 b = 0`），彻底丧失对 `v` 的二次分离能力！ -/
theorem mod12_sigma6_degenerates_on_base2_pseudozero {F : Type*} [Field F]
    {u : F} (hu : u = 1) (v b : F) :
    ((6 * u * v - 2 * u - 3 * v - 1) / 2) * b = (3 / 2) * (v - 1) * b := by
  subst hu
  ring

/-- `sigma6` 在 `u = 1` 处与 `sigma1 3 v b` 完全重合的打包形式。 -/
theorem mod12_four_tuple_collapses_to_ray_on_pseudozero {F : Type*} [Field F]
    (v b : F) :
    (s2 (1 : F) b, s4 (1 : F) b, sigma1 (3 : F) v b, sigma6 (1 : F) v b) =
      (0, 0, (3 / 2) * (v - 1) * b, (3 / 2) * (v - 1) * b) := by
  simp only [s2_one_left, s4_one_left, sigma1, sigma6]
  ext <;> ring

/-- **显式非零伪碰撞构造引理**：在特征非 `2, 3` 的任意域上，对任意两个互异的非 `1` 因子 `v₁ ≠ v₂`，
模 `12` 四元组 `(s2, s4, sigma1 3, sigma6)` 在基底 `2` 伪零点子群 `u₁ = u₂ = 1` 上必然允许非零非平凡碰撞
（例如在 `p = 127` 上真实发生），而换成双层平方对 `(sigma1 3, sigma2 3)` 则绝对禁止此类碰撞！ -/
theorem mod12_four_tuple_noninjective_on_pseudozero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {v₁ v₂ : F} (hv₁ : v₁ ≠ 1) (hv₂ : v₂ ≠ 1) (hne_v : v₁ ≠ v₂) :
    ∃ b₁ b₂ : F, b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₁ ≠ b₂ ∧
      sigma1 (3 : F) v₁ b₁ ≠ 0 ∧
      (s2 (1 : F) b₁, s4 (1 : F) b₁, sigma1 (3 : F) v₁ b₁, sigma6 (1 : F) v₁ b₁) =
        (s2 (1 : F) b₂, s4 (1 : F) b₂, sigma1 (3 : F) v₂ b₂, sigma6 (1 : F) v₂ b₂) := by
  refine ⟨v₂ - 1, v₁ - 1, sub_ne_zero.mpr hv₂, sub_ne_zero.mpr hv₁, ?_, ?_, ?_⟩
  · intro h_eq
    apply hne_v
    linear_combination -h_eq
  · unfold sigma1
    exact mul_ne_zero (mul_ne_zero (div_ne_zero h3 h2) (sub_ne_zero.mpr hv₁))
      (sub_ne_zero.mpr hv₂)
  · rw [mod12_four_tuple_collapses_to_ray_on_pseudozero,
      mod12_four_tuple_collapses_to_ray_on_pseudozero]
    ext <;> ring

/-! ## 2. 伯努利多项式普适 Raabe 乘法定理、特征 `0` 双层恒等式与模 `p` 子区间幂和桥接 -/

/-- `ℚ[X]` 上导数为 `0` 的多项式必等于其在 `0` 处取值的常数多项式。 -/
theorem eq_C_of_derivative_eq_zero_rat {P : Polynomial ℚ}
    (hd : Polynomial.derivative P = 0) :
    P = C (P.eval 0) := by
  ext k
  cases k with
  | zero =>
      rw [coeff_C_zero, coeff_zero_eq_eval_zero]
  | succ k =>
      rw [coeff_C_succ]
      have hc : (Polynomial.derivative P).coeff k = 0 := by rw [hd, coeff_zero]
      rw [coeff_derivative] at hc
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hc).resolve_right hk1

/-- Raabe 乘法分布关系的辅助差多项式：
`R(m, n) = m^n * ∑_{s=0}^{m-1} B_n(X + s/m) - m * B_n(m X) ∈ ℚ[X]`。 -/
noncomputable def raabeDiffPoly (m n : ℕ) : Polynomial ℚ :=
  C ((m : ℚ) ^ n) *
      (∑ s ∈ Finset.range m,
        (Polynomial.bernoulli n).comp (X + C ((s : ℚ) / (m : ℚ)))) -
    C (m : ℚ) * (Polynomial.bernoulli n).comp (C (m : ℚ) * X)

theorem raabeDiffPoly_zero (m : ℕ) : raabeDiffPoly m 0 = 0 := by
  unfold raabeDiffPoly
  simp [Polynomial.bernoulli_zero, pow_zero]

/-- `raabeDiffPoly` 的形式导数递推关系：
`derivative (R(m, n + 1)) = C(m * (n + 1)) * R(m, n)`。 -/
theorem derivative_raabeDiffPoly_succ (m n : ℕ) :
    Polynomial.derivative (raabeDiffPoly m (n + 1)) =
      C ((m : ℚ) * ((n : ℚ) + 1)) * raabeDiffPoly m n := by
  unfold raabeDiffPoly
  have hderiv_bern :
      Polynomial.derivative (Polynomial.bernoulli (n + 1)) =
        C ((n : ℚ) + 1) * Polynomial.bernoulli n := by
    rw [Polynomial.derivative_bernoulli_add_one]
    simp [C_add, C_1]
  rw [derivative_sub, derivative_C_mul, derivative_C_mul, derivative_sum]
  have hsum :
      (∑ s ∈ Finset.range m,
          Polynomial.derivative
            ((Polynomial.bernoulli (n + 1)).comp (X + C ((s : ℚ) / (m : ℚ))))) =
        C ((n : ℚ) + 1) *
          ∑ s ∈ Finset.range m,
            (Polynomial.bernoulli n).comp (X + C ((s : ℚ) / (m : ℚ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [derivative_comp, hderiv_bern, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, mul_comp, C_comp]
  have hscale :
      Polynomial.derivative ((Polynomial.bernoulli (n + 1)).comp (C (m : ℚ) * X)) =
        C ((n : ℚ) + 1) * C (m : ℚ) * (Polynomial.bernoulli n).comp (C (m : ℚ) * X) := by
    rw [derivative_comp, hderiv_bern, derivative_C_mul, derivative_X, mul_one,
      mul_comp, C_comp]
    ring
  rw [hsum, hscale, pow_succ, map_mul, map_mul]
  ring

/-- `raabeDiffPoly m (n + 1)` 在 `1 / m` 与 `0` 处的伸缩求值差恒为 `0`。 -/
theorem eval_inv_sub_eval_zero_raabeDiffPoly_succ {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    (raabeDiffPoly m (n + 1)).eval ((1 : ℚ) / (m : ℚ)) -
      (raabeDiffPoly m (n + 1)).eval 0 = 0 := by
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold raabeDiffPoly
  simp only [eval_sub, eval_mul, eval_C, eval_finsetSum, eval_comp, eval_add, eval_X,
    zero_add, mul_zero]
  have hmul_inv : (m : ℚ) * ((1 : ℚ) / (m : ℚ)) = 1 := mul_one_div_cancel hmq
  rw [hmul_inv]
  have htelescope :
      (∑ s ∈ Finset.range m,
          (Polynomial.bernoulli (n + 1)).eval ((1 : ℚ) / (m : ℚ) + (s : ℚ) / (m : ℚ))) -
        (∑ s ∈ Finset.range m,
          (Polynomial.bernoulli (n + 1)).eval ((s : ℚ) / (m : ℚ))) =
      (Polynomial.bernoulli (n + 1)).eval 1 - (Polynomial.bernoulli (n + 1)).eval 0 := by
    rw [← Finset.sum_sub_distrib]
    have hcongr :
        (∑ s ∈ Finset.range m,
            ((Polynomial.bernoulli (n + 1)).eval ((1 : ℚ) / (m : ℚ) + (s : ℚ) / (m : ℚ)) -
              (Polynomial.bernoulli (n + 1)).eval ((s : ℚ) / (m : ℚ)))) =
          ∑ s ∈ Finset.range m,
            ((Polynomial.bernoulli (n + 1)).eval (((s + 1 : ℕ) : ℚ) / (m : ℚ)) -
              (Polynomial.bernoulli (n + 1)).eval ((s : ℚ) / (m : ℚ))) := by
      apply Finset.sum_congr rfl
      intro s _
      have hfrac : (1 : ℚ) / (m : ℚ) + (s : ℚ) / (m : ℚ) = ((s + 1 : ℕ) : ℚ) / (m : ℚ) := by
        push_cast
        ring
      rw [hfrac]
    rw [hcongr,
      Finset.sum_range_sub (fun s : ℕ => (Polynomial.bernoulli (n + 1)).eval ((s : ℚ) / (m : ℚ))) m,
      div_self hmq, Nat.cast_zero, zero_div]
  have hfactor :
      ((m : ℚ) ^ (n + 1) *
          (∑ s ∈ Finset.range m,
            (Polynomial.bernoulli (n + 1)).eval ((1 : ℚ) / (m : ℚ) + (s : ℚ) / (m : ℚ))) -
        (m : ℚ) * (Polynomial.bernoulli (n + 1)).eval 1) -
      ((m : ℚ) ^ (n + 1) *
          (∑ s ∈ Finset.range m,
            (Polynomial.bernoulli (n + 1)).eval ((s : ℚ) / (m : ℚ))) -
        (m : ℚ) * (Polynomial.bernoulli (n + 1)).eval 0) =
      ((m : ℚ) ^ (n + 1) - (m : ℚ)) *
        ((Polynomial.bernoulli (n + 1)).eval 1 - (Polynomial.bernoulli (n + 1)).eval 0) := by
    linear_combination ((m : ℚ) ^ (n + 1)) * htelescope
  rw [hfactor]
  cases n with
  | zero =>
      rw [pow_one, sub_self, zero_mul]
  | succ d =>
      have heval1 := Polynomial.bernoulli_eval_one_add (d + 2) 0
      have hpow0 : (0 : ℚ) ^ (d + 2 - 1) = 0 := zero_pow (by omega)
      rw [add_zero, hpow0, mul_zero, add_zero] at heval1
      have heq : (Polynomial.bernoulli (d + 1 + 1)).eval 1 =
          (Polynomial.bernoulli (d + 1 + 1)).eval 0 := heval1
      rw [heq, sub_self, mul_zero]

/-- 对一切 `m ≠ 0` 与 `n : ℕ`，`raabeDiffPoly m n = 0`。 -/
theorem raabeDiffPoly_eq_zero {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    raabeDiffPoly m n = 0 := by
  induction n with
  | zero => exact raabeDiffPoly_zero m
  | succ n ih =>
      have hd1 : Polynomial.derivative (raabeDiffPoly m (n + 1)) = 0 := by
        rw [derivative_raabeDiffPoly_succ, ih, mul_zero]
      let c : ℚ := (raabeDiffPoly m (n + 1)).eval 0
      have hc_poly : raabeDiffPoly m (n + 1) = C c := eq_C_of_derivative_eq_zero_rat hd1
      let A : ℚ := (m : ℚ) * ((n : ℚ) + 2) * c
      let Q : Polynomial ℚ := raabeDiffPoly m (n + 2) - C A * X
      have hdQ : Polynomial.derivative Q = 0 := by
        dsimp [Q, A]
        rw [derivative_sub, derivative_raabeDiffPoly_succ, hc_poly,
          derivative_C_mul, derivative_X, mul_one, ← C_mul]
        have hnum : ((n + 1 : ℕ) : ℚ) + 1 = (n : ℚ) + 2 := by push_cast; ring
        rw [hnum, sub_self]
      have hQ_const : Q = C (Q.eval 0) := eq_C_of_derivative_eq_zero_rat hdQ
      have hQ_diff : Q.eval ((1 : ℚ) / (m : ℚ)) - Q.eval 0 = 0 := by
        conv_lhs => lhs; rw [hQ_const]
        simp
      dsimp [Q] at hQ_diff
      simp only [eval_sub, eval_mul, eval_C, eval_X, mul_zero, sub_zero] at hQ_diff
      have hstep2 := eval_inv_sub_eval_zero_raabeDiffPoly_succ hm (n + 1)
      have hA_cancel : A * ((1 : ℚ) / (m : ℚ)) = ((n : ℚ) + 2) * c := by
        dsimp [A]
        have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        field_simp [hmq]
      have hc_mul : ((n : ℚ) + 2) * c = 0 := by
        linear_combination hstep2 - hQ_diff - hA_cancel
      have hn2_ne : ((n : ℚ) + 2) ≠ 0 := by positivity
      have hc0 : c = 0 := (mul_eq_zero.mp hc_mul).resolve_left hn2_ne
      rw [hc_poly, hc0, map_zero]

/-- **普适 Raabe 伯努利多项式乘法定理 (`raabe_bernoulli_polynomial`)**：
对任意正整数 `m ≠ 0` 与自然数 `n : ℕ`，在 `ℚ[X]` 中恒有：
`C(m^n) * ∑_{s=0}^{m-1} B_n(X + s/m) = C(m) * B_n(m X)`。 -/
theorem raabe_bernoulli_polynomial {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    C ((m : ℚ) ^ n) *
        (∑ s ∈ Finset.range m,
          (Polynomial.bernoulli n).comp (X + C ((s : ℚ) / (m : ℚ)))) =
      C (m : ℚ) * (Polynomial.bernoulli n).comp (C (m : ℚ) * X) :=
  sub_eq_zero.mp (raabeDiffPoly_eq_zero hm n)

/-- **普适 Raabe 伯努利多项式有理数求值恒等式 (`raabe_bernoulli_eval`)**：
对任意正整数 `m ≠ 0`、`n : ℕ` 与 `x : ℚ`，恒有：
`∑_{s=0}^{m-1} B_n(x + s/m) = m^(1 - n) * B_n(m * x)`。 -/
theorem raabe_bernoulli_eval {m : ℕ} (hm : m ≠ 0) (n : ℕ) (x : ℚ) :
    (∑ s ∈ Finset.range m, (Polynomial.bernoulli n).eval (x + (s : ℚ) / (m : ℚ))) =
      (m : ℚ) ^ (1 - (n : ℤ)) * (Polynomial.bernoulli n).eval ((m : ℚ) * x) := by
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hpoly := congrArg (Polynomial.eval x) (raabe_bernoulli_polynomial hm n)
  simp only [eval_mul, eval_C, eval_finsetSum, eval_comp, eval_add, eval_X] at hpoly
  have hmn_ne : (m : ℚ) ^ n ≠ 0 := pow_ne_zero n hmq
  apply mul_left_cancel₀ hmn_ne
  rw [hpoly]
  have hzpow : (m : ℚ) ^ n * (m : ℚ) ^ (1 - (n : ℤ)) = (m : ℚ) := by
    rw [← zpow_natCast (m : ℚ) n, ← zpow_add₀ hmq]
    have hexp : (n : ℤ) + (1 - (n : ℤ)) = 1 := by ring
    rw [hexp, zpow_one]
  calc
    (m : ℚ) * (Polynomial.bernoulli n).eval ((m : ℚ) * x)
        = ((m : ℚ) ^ n * (m : ℚ) ^ (1 - (n : ℤ))) *
            (Polynomial.bernoulli n).eval ((m : ℚ) * x) := by rw [hzpow]
    _ = (m : ℚ) ^ n *
          ((m : ℚ) ^ (1 - (n : ℤ)) * (Polynomial.bernoulli n).eval ((m : ℚ) * x)) := by ring

/-- 偶指标 `2k` 在 `x = 0` 处的 Raabe 分布公式：
`∑_{s=0}^{m-1} B_{2k}(s/m) = m * (m^2)^(-k) * bernoulli' (2k)`。 -/
theorem raabe_bernoulli_eval_zero_even {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    (∑ s ∈ Finset.range m, (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / (m : ℚ))) =
      (m : ℚ) * ((m : ℚ) ^ 2) ^ (-(k : ℤ)) * bernoulli' (2 * k) := by
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h0 := raabe_bernoulli_eval hm (2 * k) 0
  simp only [zero_add, mul_zero, Polynomial.bernoulli_eval_zero] at h0
  rw [h0, bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩]
  have hzpow : (m : ℚ) ^ (1 - ((2 * k : ℕ) : ℤ)) = (m : ℚ) * ((m : ℚ) ^ 2) ^ (-(k : ℤ)) := by
    rw [sq, ← zpow_two, ← zpow_mul, ← zpow_one_add₀ hmq]
    congr 1
    push_cast
    ring
  rw [hzpow]

/-- 偶次伯努利多项式的反射对称性：`B_{2k}(1 - x) = B_{2k}(x)`。 -/
theorem bernoulli_eval_one_sub_even (k : ℕ) (x : ℚ) :
    (Polynomial.bernoulli (2 * k)).eval (1 - x) = (Polynomial.bernoulli (2 * k)).eval x := by
  rw [Polynomial.bernoulli_eval_one_sub]
  have hev : Even (2 * k) := ⟨k, by ring⟩
  rw [Even.neg_one_pow hev, one_mul]

/-- **特征 `0` Raabe 双层公式 1（半区间 `1/2` 恒等式）**：
`(Polynomial.bernoulli (2 * k)).eval (1 / 2) - bernoulli' (2 * k) =
  (2 * (4 : ℚ) ^ (-(k : ℤ)) - 2) * bernoulli' (2 * k)`。 -/
theorem bernoulli_eval_half_sub_bernoulli' (k : ℕ) :
    (Polynomial.bernoulli (2 * k)).eval (1 / 2) - bernoulli' (2 * k) =
      (2 * (4 : ℚ) ^ (-(k : ℤ)) - 2) * bernoulli' (2 * k) := by
  have hr2 := raabe_bernoulli_eval_zero_even (m := 2) (by norm_num) k
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hr2
  simp only [Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero, Nat.cast_one,
    Nat.cast_ofNat] at hr2
  rw [bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩] at hr2
  have h2sq : ((2 : ℚ) ^ 2) = 4 := by norm_num
  rw [h2sq] at hr2
  linear_combination hr2

/-- **特征 `0` Raabe 双层公式 2（四分之一区间 `1/4` 二次因式分解恒等式）**：
`(Polynomial.bernoulli (2 * k)).eval (1 / 4) - bernoulli' (2 * k) =
  ((4 : ℚ) ^ (-(k : ℤ)) - 1) * (2 * (4 : ℚ) ^ (-(k : ℤ)) + 1) * bernoulli' (2 * k)`。 -/
theorem bernoulli_eval_quarter_sub_bernoulli' (k : ℕ) :
    (Polynomial.bernoulli (2 * k)).eval (1 / 4) - bernoulli' (2 * k) =
      ((4 : ℚ) ^ (-(k : ℤ)) - 1) * (2 * (4 : ℚ) ^ (-(k : ℤ)) + 1) * bernoulli' (2 * k) := by
  have hr4 := raabe_bernoulli_eval_zero_even (m := 4) (by norm_num) k
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hr4
  simp only [Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero] at hr4
  rw [bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩] at hr4
  have h24 : ((2 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = 1 / 2 := by norm_num
  have h14 : ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = 1 / 4 := by norm_num
  have h34 : ((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = 1 - 1 / 4 := by norm_num
  rw [h24, h14, h34, bernoulli_eval_one_sub_even k (1 / 4)] at hr4
  have hhalf : (Polynomial.bernoulli (2 * k)).eval (1 / 2) =
      (2 * (4 : ℚ) ^ (-(k : ℤ)) - 1) * bernoulli' (2 * k) := by
    linear_combination bernoulli_eval_half_sub_bernoulli' k
  have h16 : ((((4 : ℕ) : ℚ) ^ 2) ^ (-(k : ℤ))) = ((4 : ℚ) ^ (-(k : ℤ))) ^ 2 := by
    have h4sq : (((4 : ℕ) : ℚ) ^ 2) = (4 : ℚ) ^ (2 : ℤ) := by norm_num
    rw [h4sq, ← zpow_mul, mul_comm (2 : ℤ), zpow_mul, zpow_two, ← sq]
  have hcast4 : ((4 : ℕ) : ℚ) = 4 := by norm_num
  rw [hhalf, h16, hcast4] at hr4
  linear_combination (1 / 2 : ℚ) * hr4

/-- **奇底双层 Raabe 二次因式分解核心代数恒等式 (`odd_double_layer_quadratic_factorization`)**：
在任意特征非 `2` 的域 `F`（特别地 `ℚ`）上，恒有
`l * w * (l * w - 1) / 2 - l * (l - 1) / 2 = (l / 2) * (w - 1) * (l * w + l - 1)`。 -/
theorem odd_double_layer_quadratic_factorization {F : Type*} [Field F] (l w : F) :
    l * w * (l * w - 1) / 2 - l * (l - 1) / 2 = (l / 2) * (w - 1) * (l * w + l - 1) := by
  ring

/-- 满足模 `m` 与模 `m^2` Raabe 对称分布关系的任意奇底 `l` 的双层二次因式分解抽象导出引理。 -/
theorem odd_raabe_distribution_double_layer {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {l w B S₁ S₂ : F}
    (h_layer1 : B + 2 * S₁ = l * w * B)
    (h_layer2 : B + 2 * S₁ + 2 * S₂ = l ^ 2 * w ^ 2 * B) :
    S₁ - ((l - 1) / 2) * B = (l / 2) * (w - 1) * B ∧
      S₂ - (l * (l - 1) / 2) * B = (l / 2) * (w - 1) * (l * w + l - 1) * B := by
  constructor
  · apply mul_left_cancel₀ h2
    have hlhs : 2 * (S₁ - ((l - 1) / 2) * B) = 2 * S₁ - (l - 1) * B := by
      field_simp [h2]
    have hrhs : 2 * ((l / 2) * (w - 1) * B) = l * (w - 1) * B := by
      field_simp [h2]
    rw [hlhs, hrhs]
    linear_combination h_layer1
  · apply mul_left_cancel₀ h2
    have hlhs : 2 * (S₂ - (l * (l - 1) / 2) * B) = 2 * S₂ - l * (l - 1) * B := by
      field_simp [h2]
    have hrhs : 2 * ((l / 2) * (w - 1) * (l * w + l - 1) * B) =
        l * (w - 1) * (l * w + l - 1) * B := by
      field_simp [h2]
    rw [hlhs, hrhs]
    linear_combination h_layer2 - h_layer1

/-- 有限集按谓词正反过滤的基数分解引理。 -/
theorem card_filter_add_card_filter_not_eq {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s P (fun _ => (1 : ℕ))
  simpa using h

/-- 半区间互素分子代表集：`ℛ_m = {1 ≤ r < m : 2r < m ∧ gcd(r, m) = 1}`。 -/
def symCoprimeReps (m : ℕ) : Finset ℕ :=
  (Finset.Ico 1 m).filter (fun r => 2 * r < m ∧ Nat.Coprime r m)

/-- 全区间非零互素分子集合：`{1 ≤ s < m : gcd(s, m) = 1}`。 -/
def fullCoprimeReps (m : ℕ) : Finset ℕ :=
  (Finset.Ico 1 m).filter (fun s => Nat.Coprime s m)

/-- 若 `1 ≤ r ≤ m` 且 `Nat.Coprime r m`，则 `Nat.Coprime (m - r) m`。 -/
theorem coprime_sub_self_left {m r : ℕ} (hr : r ≤ m) (hcop : Nat.Coprime r m) :
    Nat.Coprime (m - r) m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  rw [← hcop.gcd_eq_one]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (m - r) m)
  have h1 : Nat.gcd (m - r) m ∣ m - r := Nat.gcd_dvd_left (m - r) m
  have h2 : Nat.gcd (m - r) m ∣ (m - r) + r := by
    rw [Nat.sub_add_cancel hr]
    exact Nat.gcd_dvd_right (m - r) m
  exact (Nat.dvd_add_right h1).mp h2

/-- 对任意奇数 `m ≥ 3`，`fullCoprimeReps m` 沿 `r ↔ m - r` 对称折叠为两倍的 `symCoprimeReps m`：
基数恒满足 `(fullCoprimeReps m).card = 2 * (symCoprimeReps m).card`，且偶次伯努利多项式求值之和等于两倍半区间和。 -/
theorem fullCoprimeReps_card_and_bernoulli_sum_of_odd {m : ℕ} (_hm3 : 3 ≤ m)
    (hodd : Odd m) (k : ℕ) :
    (fullCoprimeReps m).card = 2 * (symCoprimeReps m).card ∧
      (∑ s ∈ fullCoprimeReps m, (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / (m : ℚ))) =
        2 * ∑ r ∈ symCoprimeReps m, (Polynomial.bernoulli (2 * k)).eval ((r : ℚ) / (m : ℚ)) := by
  let L := (fullCoprimeReps m).filter (fun s => 2 * s < m)
  let R := (fullCoprimeReps m).filter (fun s => ¬ 2 * s < m)
  have hL_eq : L = symCoprimeReps m := by
    ext r
    simp only [L, fullCoprimeReps, symCoprimeReps, Finset.mem_filter]
    tauto
  have hcard_split : (fullCoprimeReps m).card = L.card + R.card :=
    (card_filter_add_card_filter_not_eq (fullCoprimeReps m) (fun s => 2 * s < m)).symm
  have hsum_split :
      (∑ s ∈ fullCoprimeReps m, (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / (m : ℚ))) =
        (∑ s ∈ L, (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / (m : ℚ))) +
          (∑ s ∈ R, (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / (m : ℚ))) :=
    (Finset.sum_filter_add_sum_filter_not (s := fullCoprimeReps m)
      (p := fun s => 2 * s < m)
      (f := fun s => (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / (m : ℚ)))).symm
  have hbij_card : L.card = R.card := by
    refine Finset.card_nbij' (fun r => m - r) (fun s => m - s) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_coe] at hr ⊢
      dsimp only [L, R, fullCoprimeReps] at hr ⊢
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hr ⊢
      exact ⟨⟨⟨by omega, by omega⟩, coprime_sub_self_left (by omega) hr.1.2⟩, by omega⟩
    · intro s hs
      rw [Finset.mem_coe] at hs ⊢
      dsimp only [L, R, fullCoprimeReps] at hs ⊢
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hs ⊢
      refine ⟨⟨⟨by omega, by omega⟩, coprime_sub_self_left (by omega) hs.1.2⟩, ?_⟩
      rcases hodd with ⟨t, rfl⟩
      omega
    · intro r hr
      rw [Finset.mem_coe] at hr
      dsimp only [L, fullCoprimeReps] at hr ⊢
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hr
      omega
    · intro s hs
      rw [Finset.mem_coe] at hs
      dsimp only [R, fullCoprimeReps] at hs ⊢
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hs
      omega
  have hbij_sum :
      (∑ r ∈ L, (Polynomial.bernoulli (2 * k)).eval ((r : ℚ) / (m : ℚ))) =
        ∑ s ∈ R, (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / (m : ℚ)) := by
    refine Finset.sum_nbij' (fun r => m - r) (fun s => m - s) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      dsimp only [L, R, fullCoprimeReps] at hr ⊢
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hr ⊢
      exact ⟨⟨⟨by omega, by omega⟩, coprime_sub_self_left (by omega) hr.1.2⟩, by omega⟩
    · intro s hs
      dsimp only [L, R, fullCoprimeReps] at hs ⊢
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hs ⊢
      refine ⟨⟨⟨by omega, by omega⟩, coprime_sub_self_left (by omega) hs.1.2⟩, ?_⟩
      rcases hodd with ⟨t, rfl⟩
      omega
    · intro r hr
      dsimp only [L, fullCoprimeReps] at hr ⊢
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hr
      omega
    · intro s hs
      dsimp only [R, fullCoprimeReps] at hs ⊢
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hs
      omega
    · intro r hr
      dsimp only [L, fullCoprimeReps] at hr
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hr
      have hmq : (m : ℚ) ≠ 0 := by positivity
      have hsub : (((m - r : ℕ) : ℚ) / (m : ℚ)) = 1 - (r : ℚ) / (m : ℚ) := by
        rw [Nat.cast_sub (by omega)]
        field_simp [hmq]
      rw [hsub, bernoulli_eval_one_sub_even]
  refine ⟨?_, ?_⟩
  · rw [hcard_split, ← hbij_card, hL_eq]; ring
  · rw [hsum_split, ← hbij_sum, hL_eq]; ring

/-- **特征 `0` 奇素数底 `l ≥ 3` 第一层对称代表集 Raabe 公式 (`bernoulli_sum_symCoprimeReps_prime`)**：
`∑_{r ∈ ℛ_l} (B_{2k}(r / l) - B'_{2k}) = (l / 2) * ((l^2)^(-k) - 1) * B'_{2k}`。 -/
theorem bernoulli_sum_symCoprimeReps_prime {l : ℕ} (hl : l.Prime) (hl3 : 3 ≤ l) (k : ℕ) :
    (∑ r ∈ symCoprimeReps l,
        ((Polynomial.bernoulli (2 * k)).eval ((r : ℚ) / (l : ℚ)) - bernoulli' (2 * k))) =
      ((l : ℚ) / 2) * (((l : ℚ) ^ 2) ^ (-(k : ℤ)) - 1) * bernoulli' (2 * k) := by
  have hodd_l : Odd l := hl.odd_of_ne_two (by omega)
  have hfull_eq : fullCoprimeReps l = Finset.Ico 1 l := by
    ext s
    simp only [fullCoprimeReps, Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
    intro hs
    exact (hl.coprime_iff_not_dvd.mpr (fun hdvd => by
      have := Nat.le_of_dvd hs.1 hdvd; omega)).symm
  obtain ⟨hcard, hsum_fold⟩ := fullCoprimeReps_card_and_bernoulli_sum_of_odd hl3 hodd_l k
  rw [hfull_eq, Nat.card_Ico] at hcard
  rw [hfull_eq] at hsum_fold
  have hr_l := raabe_bernoulli_eval_zero_even (m := l) (by omega) k
  have hrange_l : Finset.range l = insert 0 (Finset.Ico 1 l) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange_l, Finset.sum_insert (by simp), Nat.cast_zero, zero_div,
    Polynomial.bernoulli_eval_zero, bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩,
    hsum_fold] at hr_l
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard_q : ((symCoprimeReps l).card : ℚ) = ((l : ℚ) - 1) / 2 := by
    have hq : ((l - 1 : ℕ) : ℚ) = 2 * ((symCoprimeReps l).card : ℚ) := by exact_mod_cast hcard
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hq
    linarith
  rw [hcard_q]
  linear_combination (1 / 2 : ℚ) * hr_l

/-- **特征 `0` 奇素数平方底 `l^2` (`l ≥ 3`) 第二层对称代表集 Raabe 二次因式分解恒等式
(`bernoulli_sum_symCoprimeReps_prime_sq`)**：
`∑_{r ∈ ℛ_{l^2}} (B_{2k}(r / l^2) - B'_{2k}) =
  (l / 2) * ((l^2)^(-k) - 1) * (l * (l^2)^(-k) + l - 1) * B'_{2k}`。 -/
theorem bernoulli_sum_symCoprimeReps_prime_sq {l : ℕ} (hl : l.Prime) (hl3 : 3 ≤ l) (k : ℕ) :
    (∑ r ∈ symCoprimeReps (l ^ 2),
        ((Polynomial.bernoulli (2 * k)).eval ((r : ℚ) / ((l ^ 2 : ℕ) : ℚ)) -
          bernoulli' (2 * k))) =
      ((l : ℚ) / 2) * (((l : ℚ) ^ 2) ^ (-(k : ℤ)) - 1) *
        ((l : ℚ) * ((l : ℚ) ^ 2) ^ (-(k : ℤ)) + (l : ℚ) - 1) * bernoulli' (2 * k) := by
  have hodd_l : Odd l := hl.odd_of_ne_two (by omega)
  have hodd_sq : Odd (l ^ 2) := by
    rw [sq]; exact Odd.mul hodd_l hodd_l
  have hl2_ge : 3 ≤ l ^ 2 := by nlinarith
  obtain ⟨hcard2, hsum_fold2⟩ :=
    fullCoprimeReps_card_and_bernoulli_sum_of_odd hl2_ge hodd_sq k
  -- 将 range (l^2) 按 l ∣ s 与 ¬ (l ∣ s) 二分：倍数部分对应 t ↦ l * t (t ∈ range l)，非倍数部分恰好为 fullCoprimeReps (l^2)
  let multSet := (Finset.range (l ^ 2)).filter (fun s => l ∣ s)
  let nonMultSet := (Finset.range (l ^ 2)).filter (fun s => ¬ l ∣ s)
  have hnonMult_eq : nonMultSet = fullCoprimeReps (l ^ 2) := by
    ext s
    simp only [nonMultSet, fullCoprimeReps, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hlt, hndvd⟩
      have hs_pos : 1 ≤ s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        subst hs0
        exact hndvd (dvd_zero l)
      have hcop_l : Nat.Coprime s l := (hl.coprime_iff_not_dvd.mpr hndvd).symm
      exact ⟨⟨hs_pos, hlt⟩, hcop_l.pow_right 2⟩
    · rintro ⟨⟨_hs1, hlt⟩, hcop⟩
      have hcop_l : Nat.Coprime l s :=
        (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) s l).mp hcop |>.symm
      exact ⟨hlt, hl.coprime_iff_not_dvd.mp hcop_l⟩
  have hmult_card : multSet.card = l := by
    rw [← Finset.card_range l]
    refine Finset.card_nbij' (fun s => s / l) (fun t => l * t) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_coe] at hs ⊢
      dsimp only [multSet] at hs ⊢
      rw [Finset.mem_filter, Finset.mem_range] at hs
      rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (by rw [← sq]; exact hs.1)
    · intro t ht
      rw [Finset.mem_coe] at ht ⊢
      dsimp only [multSet] at ht ⊢
      rw [Finset.mem_range] at ht
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by nlinarith, dvd_mul_right l t⟩
    · intro s hs
      rw [Finset.mem_coe] at hs
      dsimp only [multSet] at hs ⊢
      rw [Finset.mem_filter] at hs
      exact Nat.mul_div_cancel' hs.2
    · intro t _
      dsimp only
      exact Nat.mul_div_right t (by omega)
  have htot_card : l ^ 2 = multSet.card + nonMultSet.card := by
    rw [← Finset.card_range (l ^ 2)]
    exact (card_filter_add_card_filter_not_eq (Finset.range (l ^ 2)) (fun s => l ∣ s)).symm
  rw [hmult_card, hnonMult_eq, hcard2] at htot_card
  have hmult_sum :
      (∑ s ∈ multSet,
          (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / ((l ^ 2 : ℕ) : ℚ))) =
        ∑ t ∈ Finset.range l, (Polynomial.bernoulli (2 * k)).eval ((t : ℚ) / (l : ℚ)) := by
    refine Finset.sum_nbij' (fun s => s / l) (fun t => l * t) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [multSet, Finset.mem_filter, Finset.mem_range] at hs ⊢
      exact Nat.div_lt_of_lt_mul (by rw [← sq]; exact hs.1)
    · intro t ht
      simp only [Finset.mem_range, multSet, Finset.mem_filter] at ht ⊢
      exact ⟨by nlinarith, dvd_mul_right l t⟩
    · intro s hs
      simp only [multSet, Finset.mem_filter] at hs
      exact Nat.mul_div_cancel' hs.2
    · intro t _
      exact Nat.mul_div_right t (by omega)
    · intro s hs
      simp only [multSet, Finset.mem_filter] at hs
      rcases hs.2 with ⟨t, rfl⟩
      have hdiv : (l * t) / l = t := Nat.mul_div_right t (by omega)
      rw [hdiv]
      have hlq : (l : ℚ) ≠ 0 := by positivity
      have hfrac : (((l * t : ℕ) : ℚ) / ((l ^ 2 : ℕ) : ℚ)) = (t : ℚ) / (l : ℚ) := by
        push_cast
        field_simp [hlq]
      rw [hfrac]
  have hr_l := raabe_bernoulli_eval_zero_even (m := l) (by omega) k
  have hr_l2 := raabe_bernoulli_eval_zero_even (m := l ^ 2) (by positivity) k
  have hsplit_sum :
      (∑ s ∈ Finset.range (l ^ 2),
          (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / ((l ^ 2 : ℕ) : ℚ))) =
        (∑ s ∈ multSet,
            (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / ((l ^ 2 : ℕ) : ℚ))) +
          (∑ s ∈ nonMultSet,
            (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / ((l ^ 2 : ℕ) : ℚ))) :=
    (Finset.sum_filter_add_sum_filter_not (s := Finset.range (l ^ 2)) (p := fun s => l ∣ s)
      (f := fun s => (Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / ((l ^ 2 : ℕ) : ℚ)))).symm
  rw [hsplit_sum, hmult_sum, hr_l, hnonMult_eq, hsum_fold2] at hr_l2
  have hw_sq : ((((l ^ 2 : ℕ) : ℚ) ^ 2) ^ (-(k : ℤ))) = (((l : ℚ) ^ 2) ^ (-(k : ℤ))) ^ 2 := by
    have hpow4 : (((l ^ 2 : ℕ) : ℚ) ^ 2) = ((l : ℚ) ^ 2) ^ (2 : ℕ) := by
      push_cast; ring
    have h2z : ((2 : ℕ) : ℤ) = 2 := rfl
    rw [hpow4, ← zpow_natCast ((l : ℚ) ^ 2) 2, ← zpow_mul, h2z, mul_comm (2 : ℤ),
      zpow_mul, zpow_two, ← sq]
  have hcast_l2 : ((l ^ 2 : ℕ) : ℚ) = (l : ℚ) ^ 2 := by push_cast; rfl
  rw [hw_sq, hcast_l2] at hr_l2
  rw [hcast_l2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard2_q : ((symCoprimeReps (l ^ 2)).card : ℚ) = (l : ℚ) * ((l : ℚ) - 1) / 2 := by
    have hq : ((l ^ 2 : ℕ) : ℚ) = (l : ℚ) + 2 * ((symCoprimeReps (l ^ 2)).card : ℚ) := by
      exact_mod_cast htot_card
    push_cast at hq
    linarith
  rw [hcard2_q]
  linear_combination (1 / 2 : ℚ) * hr_l2

/-! ### 2.1 `p`-局部整环同态 `ratModP` 与无权短子区间奇次幂和模 `p` 桥接（定理 22.1） -/

/-- 有理数 `q` 是 `p`-局部整的：既约分母不被 `p` 整除。 -/
def IsLocalInt (p : ℕ) (q : ℚ) : Prop :=
  ¬ p ∣ q.den

/-- 有理数到 `ZMod p` 的局部约化映射：`q.num * (q.den)⁻¹`。 -/
def ratModP (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

/-- 分数表示转 `IsLocalInt` 与 `ratModP` 求值引理：若素数 `p ∤ b` 且 `q = a / b`，
则 `IsLocalInt p q` 且 `ratModP p q = a * b⁻¹`。 -/
theorem isLocalInt_and_ratModP_of_eq_div {p : ℕ} (hp : p.Prime) {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    IsLocalInt p q ∧ ratModP p q = (a : ZMod p) * ((b : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0
    apply hb
    rw [Int.cast_eq_zero.mp h0]
    exact dvd_zero (p : ℤ)
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcross_rat : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    exact (div_eq_div_iff hden0 hb0).mp h1
  have hcross : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hcross_rat
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hloc : IsLocalInt p q := by
    intro hdvd
    have hdvd_rhs : (p : ℤ) ∣ a * (q.den : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdvd) a
    rw [← hcross] at hdvd_rhs
    have hdvd_num : (p : ℤ) ∣ q.num := (hp_int.dvd_or_dvd hdvd_rhs).resolve_right hb
    have hdvd_abs : p ∣ q.num.natAbs := Int.natCast_dvd.mp hdvd_num
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hdvd_abs hdvd q.reduced
  refine ⟨hloc, ?_⟩
  unfold ratModP
  have hb_ne : (b : ZMod p) ≠ 0 :=
    fun h0 => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
  have hden_ne : (q.den : ZMod p) ≠ 0 :=
    fun h0 => hloc ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  have hz := congrArg (Int.cast : ℤ → ZMod p) hcross
  push_cast at hz
  apply mul_right_cancel₀ hb_ne
  apply mul_right_cancel₀ hden_ne
  calc
    (q.num : ZMod p) * (q.den : ZMod p)⁻¹ * (b : ZMod p) * (q.den : ZMod p)
        = (q.num : ZMod p) * (b : ZMod p) * ((q.den : ZMod p)⁻¹ * (q.den : ZMod p)) := by ring
    _ = (q.num : ZMod p) * (b : ZMod p) := by rw [inv_mul_cancel₀ hden_ne, mul_one]
    _ = (a : ZMod p) * (q.den : ZMod p) := hz
    _ = (a : ZMod p) * (b : ZMod p)⁻¹ * (b : ZMod p) * (q.den : ZMod p) := by
          rw [mul_assoc (a : ZMod p), inv_mul_cancel₀ hb_ne, mul_one]

theorem isLocalInt_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) : IsLocalInt p (z : ℚ) := by
  unfold IsLocalInt; simp [hp.ne_one]

theorem isLocalInt_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : IsLocalInt p (n : ℚ) := by
  simpa using isLocalInt_intCast hp (n : ℤ)

theorem ratModP_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) :
    ratModP p (z : ℚ) = (z : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold ratModP; simp

theorem ratModP_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ratModP p (n : ℚ) = (n : ZMod p) := by
  simpa using ratModP_intCast hp (n : ℤ)

theorem isLocalInt_one {p : ℕ} (hp : p.Prime) : IsLocalInt p 1 := by
  simpa using isLocalInt_natCast hp 1

theorem ratModP_one {p : ℕ} (hp : p.Prime) : ratModP p 1 = 1 := by
  simpa using ratModP_natCast hp 1

theorem isLocalInt_two {p : ℕ} (hp : p.Prime) : IsLocalInt p 2 := by
  simpa using isLocalInt_natCast hp 2

theorem ratModP_two {p : ℕ} (hp : p.Prime) : ratModP p 2 = 2 := by
  simpa using ratModP_natCast hp 2

theorem isLocalInt_neg {p : ℕ} {x : ℚ} (hx : IsLocalInt p x) : IsLocalInt p (-x) := by
  unfold IsLocalInt at hx ⊢; simpa using hx

theorem ratModP_neg {p : ℕ} (x : ℚ) : ratModP p (-x) = - ratModP p x := by
  unfold ratModP
  simp [neg_mul]

theorem isLocalInt_and_ratModP_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) :
    IsLocalInt p (x + y) ∧ ratModP p (x + y) = ratModP p x + ratModP p y := by
  have : Fact p.Prime := ⟨hp⟩
  have hbx : ¬ (p : ℤ) ∣ (x.den : ℤ) := by exact_mod_cast hx
  have hby : ¬ (p : ℤ) ∣ (y.den : ℤ) := by exact_mod_cast hy
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hbxy : ¬ (p : ℤ) ∣ (x.den : ℤ) * (y.den : ℤ) :=
    fun h => (hp_int.dvd_or_dvd h).elim hbx hby
  have hadd_eq : x + y =
      ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
        (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ) := by
    have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hx0, hy0]
  obtain ⟨hloc, hval⟩ := isLocalInt_and_ratModP_of_eq_div hp hbxy hadd_eq
  refine ⟨hloc, ?_⟩
  rw [hval]
  unfold ratModP
  have hdx : (x.den : ZMod p) ≠ 0 := fun h0 => hx ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hdy : (y.den : ZMod p) ≠ 0 := fun h0 => hy ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  push_cast
  field_simp [hdx, hdy]

theorem isLocalInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) : IsLocalInt p (x + y) :=
  (isLocalInt_and_ratModP_add hp hx hy).1

theorem ratModP_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) :
    ratModP p (x + y) = ratModP p x + ratModP p y :=
  (isLocalInt_and_ratModP_add hp hx hy).2

theorem isLocalInt_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) : IsLocalInt p (x - y) := by
  rw [sub_eq_add_neg]; exact isLocalInt_add hp hx (isLocalInt_neg hy)

theorem ratModP_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) :
    ratModP p (x - y) = ratModP p x - ratModP p y := by
  rw [sub_eq_add_neg, ratModP_add hp hx (isLocalInt_neg hy), ratModP_neg, sub_eq_add_neg]

theorem isLocalInt_and_ratModP_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) :
    IsLocalInt p (x * y) ∧ ratModP p (x * y) = ratModP p x * ratModP p y := by
  have : Fact p.Prime := ⟨hp⟩
  have hbx : ¬ (p : ℤ) ∣ (x.den : ℤ) := by exact_mod_cast hx
  have hby : ¬ (p : ℤ) ∣ (y.den : ℤ) := by exact_mod_cast hy
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hbxy : ¬ (p : ℤ) ∣ (x.den : ℤ) * (y.den : ℤ) :=
    fun h => (hp_int.dvd_or_dvd h).elim hbx hby
  have hmul_eq : x * y =
      ((x.num * y.num : ℤ) : ℚ) / (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; ring
  obtain ⟨hloc, hval⟩ := isLocalInt_and_ratModP_of_eq_div hp hbxy hmul_eq
  refine ⟨hloc, ?_⟩
  rw [hval]
  unfold ratModP
  push_cast
  rw [mul_inv_rev]
  ring

theorem isLocalInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) : IsLocalInt p (x * y) :=
  (isLocalInt_and_ratModP_mul hp hx hy).1

theorem ratModP_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) :
    ratModP p (x * y) = ratModP p x * ratModP p y :=
  (isLocalInt_and_ratModP_mul hp hx hy).2

theorem isLocalInt_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsLocalInt p x) (n : ℕ) :
    IsLocalInt p (x ^ n) := by
  induction n with
  | zero => simpa using isLocalInt_intCast hp 1
  | succ n ih => rw [pow_succ]; exact isLocalInt_mul hp ih hx

theorem ratModP_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsLocalInt p x) (n : ℕ) :
    ratModP p (x ^ n) = (ratModP p x) ^ n := by
  induction n with
  | zero => simpa using ratModP_intCast hp 1
  | succ n ih =>
      rw [pow_succ, ratModP_mul hp (isLocalInt_pow hp hx n) hx, ih, pow_succ]

theorem isLocalInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsLocalInt p (f i)) :
    IsLocalInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocalInt_intCast hp 0
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isLocalInt_add hp (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem ratModP_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsLocalInt p (f i)) :
    ratModP p (∑ i ∈ s, f i) = ∑ i ∈ s, ratModP p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ratModP_intCast hp 0
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha,
        ratModP_add hp (hf a (Finset.mem_insert_self a s))
          (isLocalInt_sum hp s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
        Finset.sum_insert ha,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- 对与 `p` 互素的正整数 `m`（即 `¬ (p : ℤ) ∣ m`）与自然数 `k`，`((m : ℚ) ^ (-(k : ℤ)))` 是 `p`-局部整的，
且 `ratModP p ((m : ℚ) ^ (-(k : ℤ))) = ((m : ZMod p) ^ k)⁻¹`。 -/
theorem isLocalInt_and_ratModP_zpow_neg_nat {p : ℕ} (hp : p.Prime) {m : ℤ}
    (hm : ¬ (p : ℤ) ∣ m) (k : ℕ) :
    IsLocalInt p ((m : ℚ) ^ (-(k : ℤ))) ∧
      ratModP p ((m : ℚ) ^ (-(k : ℤ))) = (((m : ZMod p) ^ k))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmk : ¬ (p : ℤ) ∣ m ^ k := fun hdvd => hm (hp_int.dvd_of_dvd_pow hdvd)
  have hrew : (m : ℚ) ^ (-(k : ℤ)) = ((1 : ℤ) : ℚ) / ((m ^ k : ℤ) : ℚ) := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    push_cast; rfl
  obtain ⟨hloc, hval⟩ := isLocalInt_and_ratModP_of_eq_div hp hmk hrew
  refine ⟨hloc, ?_⟩
  rw [hval]
  push_cast
  rw [one_mul]

/-- 由 `Bernoulli.vonStaudt_clausen` 导出：对奇素数 `p ≥ 5` 及一切 `0 ≤ i < p - 1`，
`_root_.bernoulli i` 均为 `p`-局部整有理数。 -/
theorem isLocalInt_bernoulli_of_lt_pred {p i : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hi : i < p - 1) :
    IsLocalInt p (_root_.bernoulli i) := by
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | hodd
  · by_cases hj0 : j = 0
    · subst hj0; simpa using isLocalInt_intCast hp 1
    · have h2j : j + j = 2 * j := by ring
      rw [h2j] at hi ⊢
      rcases Bernoulli.vonStaudt_clausen j with ⟨z, hz⟩
      have heq : _root_.bernoulli (2 * j) = (z : ℚ) -
          ∑ q ∈ (Finset.range (2 * j + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * j),
            (1 : ℚ) / (q : ℚ) := by
        linarith
      rw [heq]
      apply isLocalInt_sub hp (isLocalInt_intCast hp z)
      apply isLocalInt_sum hp
      intro q hq
      simp only [Finset.mem_filter] at hq
      have hq_le : q - 1 ≤ 2 * j := Nat.le_of_dvd (by omega) hq.2.2
      have hqp : q < p := by omega
      have hnot_q : ¬ (p : ℤ) ∣ (q : ℤ) := by
        intro hdvd
        have := Nat.le_of_dvd hq.2.1.pos (Int.natCast_dvd_natCast.mp hdvd)
        omega
      exact (isLocalInt_and_ratModP_of_eq_div hp (a := 1) (b := (q : ℤ)) hnot_q (by simp)).1
  · by_cases hi1 : i = 1
    · subst hi1
      rw [_root_.bernoulli_one]
      have hnot2 : ¬ (p : ℤ) ∣ 2 := by
        intro hdvd
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
        omega
      exact (isLocalInt_and_ratModP_of_eq_div hp (a := -1) (b := 2) hnot2 (by norm_num)).1
    · have h1_lt : 1 < i := by rcases hodd with ⟨m, rfl⟩; omega
      rw [bernoulli_eq_zero_of_odd hodd h1_lt]
      simpa using isLocalInt_intCast hp 0

/-- 伯努利多项式 `B_n`（`n < p - 1`, `p ≥ 5`）在 `p`-局部整有理数上的求值保持 `p`-局部整性且尊重模 `p` 同余！ -/
theorem isLocalInt_and_ratModP_bernoulli_eval_congr {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : n < p - 1) {x y : ℚ} (hx : IsLocalInt p x) (hy : IsLocalInt p y)
    (hxy : ratModP p x = ratModP p y) :
    IsLocalInt p ((Polynomial.bernoulli n).eval x) ∧
      ratModP p ((Polynomial.bernoulli n).eval x) =
        ratModP p ((Polynomial.bernoulli n).eval y) := by
  simp only [Polynomial.bernoulli, eval_finsetSum, eval_monomial]
  have hterm_x : ∀ i ∈ Finset.range (n + 1),
      IsLocalInt p (_root_.bernoulli i * (Nat.choose n i : ℚ) * x ^ (n - i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact isLocalInt_mul hp
      (isLocalInt_mul hp (isLocalInt_bernoulli_of_lt_pred hp hp5 (by omega))
        (isLocalInt_natCast hp _))
      (isLocalInt_pow hp hx _)
  have hterm_y : ∀ i ∈ Finset.range (n + 1),
      IsLocalInt p (_root_.bernoulli i * (Nat.choose n i : ℚ) * y ^ (n - i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact isLocalInt_mul hp
      (isLocalInt_mul hp (isLocalInt_bernoulli_of_lt_pred hp hp5 (by omega))
        (isLocalInt_natCast hp _))
      (isLocalInt_pow hp hy _)
  refine ⟨isLocalInt_sum hp _ _ hterm_x, ?_⟩
  rw [ratModP_sum hp _ _ hterm_x, ratModP_sum hp _ _ hterm_y]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hBi : IsLocalInt p (_root_.bernoulli i) :=
    isLocalInt_bernoulli_of_lt_pred hp hp5 (by omega)
  have hCi : IsLocalInt p (Nat.choose n i : ℚ) := isLocalInt_natCast hp _
  rw [ratModP_mul hp (isLocalInt_mul hp hBi hCi) (isLocalInt_pow hp hx _),
    ratModP_mul hp (isLocalInt_mul hp hBi hCi) (isLocalInt_pow hp hy _),
    ratModP_pow hp hx, ratModP_pow hp hy, hxy]

/-- 除指标偶伯努利数 `b_k = B_{2k} / (2k) mod p`。 -/
def bMod (p k : ℕ) : ZMod p :=
  ratModP p (_root_.bernoulli (2 * k) / (2 * (k : ℚ)))

theorem bMod_eq_ratModP_bernoulli'_mul_inv {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk1 : 1 ≤ k) (hk2 : 2 * k < p - 1) :
    bMod p k = ratModP p (bernoulli' (2 * k)) * ((2 * (k : ZMod p)))⁻¹ := by
  have hB : IsLocalInt p (_root_.bernoulli (2 * k)) :=
    isLocalInt_bernoulli_of_lt_pred hp hp5 hk2
  have hnot_2k : ¬ (p : ℤ) ∣ (2 * (k : ℤ)) := by
    intro hdvd
    have : p ≤ 2 * k :=
      Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (by simpa using hdvd))
    omega
  obtain ⟨hinv_loc, hinv_val⟩ :=
    isLocalInt_and_ratModP_of_eq_div hp (q := (1 : ℚ) / (2 * (k : ℚ)))
      (a := 1) (b := 2 * (k : ℤ)) hnot_2k (by push_cast; rfl)
  unfold bMod
  rw [div_eq_mul_one_div, ratModP_mul hp hB hinv_loc, hinv_val,
    bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩]
  push_cast
  ring

/-- `bMod p k = 0` 当且仅当 `(p : ℤ) ∣ (bernoulli (2 * k)).num`。 -/
theorem bMod_eq_zero_iff_dvd_bernoulli_num {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk1 : 1 ≤ k) (hk2 : 2 * k < p - 1) :
    bMod p k = 0 ↔ (p : ℤ) ∣ (_root_.bernoulli (2 * k)).num := by
  have : Fact p.Prime := ⟨hp⟩
  rw [bMod_eq_ratModP_bernoulli'_mul_inv hp hp5 hk1 hk2,
    ← bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩]
  have h2k_ne : (2 * (k : ZMod p)) ≠ 0 := by
    have : ((2 * k : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_zmod_of_lt (by omega) (by omega)
    simpa using this
  have hB : IsLocalInt p (_root_.bernoulli (2 * k)) :=
    isLocalInt_bernoulli_of_lt_pred hp hp5 hk2
  have hden_ne : ((_root_.bernoulli (2 * k)).den : ZMod p) ≠ 0 :=
    fun h0 => hB ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  unfold ratModP
  rw [mul_assoc, mul_eq_zero]
  simp only [inv_ne_zero hden_ne, inv_ne_zero h2k_ne, mul_eq_zero, or_false]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ p

/-- 纯无权半区间奇次幂和：`S_p^{(2)}(k) = ∑_{a=1}^{⌊p/2⌋} a^{2k - 1} ∈ ZMod p`。 -/
def S2Mod (p k : ℕ) : ZMod p :=
  ∑ a ∈ Finset.Icc 1 (p / 2), (a : ZMod p) ^ (2 * k - 1)

/-- 纯无权四分之一区间奇次幂和：`S_p^{(4)}(k) = ∑_{a=1}^{⌊p/4⌋} a^{2k - 1} ∈ ZMod p`。 -/
def S4Mod (p k : ℕ) : ZMod p :=
  ∑ a ∈ Finset.Icc 1 (p / 4), (a : ZMod p) ^ (2 * k - 1)

/-- 任意分母 `m` 的对称子区间纯无权奇次幂和：
`Σ_p^{(m)}(k) = ∑_{r ∈ ℛ_m} ∑_{a=1}^{⌊rp/m⌋} a^{2k - 1} ∈ ZMod p`。 -/
def SigmaMod (p m k : ℕ) : ZMod p :=
  ∑ r ∈ symCoprimeReps m, ∑ a ∈ Finset.Icc 1 ((r * p) / m), (a : ZMod p) ^ (2 * k - 1)

/-- 单个短区间奇次幂和的模 `p` Faulhaber–Bernoulli 约化引理：
当 `Nat.Coprime p m`（`m ≠ 0`）时，
`∑_{a=1}^{⌊rp/m⌋} a^{2k-1} = ratModP p ((B_{2k}(((rp) % m) / m) - B'_{2k}) / (2k))`。 -/
theorem sum_Icc_div_pow_eq_ratModP_bernoulli {p m r k : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm0 : m ≠ 0) (hcop : Nat.Coprime p m)
    (hk1 : 1 ≤ k) (hk2 : 2 * k < p - 1) :
    (∑ a ∈ Finset.Icc 1 ((r * p) / m), (a : ZMod p) ^ (2 * k - 1)) =
      (ratModP p ((Polynomial.bernoulli (2 * k)).eval ((((r * p) % m : ℕ) : ℚ) / (m : ℚ)) -
          bernoulli' (2 * k))) * ((2 * (k : ZMod p)))⁻¹ := by
  let N := (r * p) / m
  let s := (r * p) % m
  have hfaul := Polynomial.sum_range_pow_eq_bernoulli_sub (N + 1) (2 * k - 1)
  have hsucc : (2 * k - 1).succ = 2 * k := by omega
  have hcast_2k : (((2 * k - 1 : ℕ) : ℚ) + 1) = 2 * (k : ℚ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsucc, hcast_2k] at hfaul
  have h2k1_ne : 2 * k - 1 ≠ 0 := by omega
  have hrange_split :
      (∑ a ∈ Finset.range (N + 1), (a : ℚ) ^ (2 * k - 1)) =
        ((∑ a ∈ Finset.Icc 1 N, a ^ (2 * k - 1) : ℕ) : ℚ) := by
    have hr : ∀ n : ℕ, Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := fun n => by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr N, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow h2k1_ne, zero_add]
    push_cast; rfl
  rw [hrange_split] at hfaul
  have hnot_m : ¬ (p : ℤ) ∣ (m : ℤ) := by
    intro hdvd
    exact hp.coprime_iff_not_dvd.mp hcop (Int.natCast_dvd_natCast.mp hdvd)
  have hsm_loc : IsLocalInt p ((s : ℚ) / (m : ℚ)) :=
    (isLocalInt_and_ratModP_of_eq_div hp (a := (s : ℤ)) (b := (m : ℤ)) hnot_m (by simp)).1
  have h1_sub_loc : IsLocalInt p (1 - (s : ℚ) / (m : ℚ)) :=
    isLocalInt_sub hp (isLocalInt_one hp) hsm_loc
  have hrm_loc : IsLocalInt p ((r : ℚ) / (m : ℚ)) :=
    (isLocalInt_and_ratModP_of_eq_div hp (a := (r : ℤ)) (b := (m : ℤ)) hnot_m (by simp)).1
  have hN1_eq : ((N + 1 : ℕ) : ℚ) = (1 - (s : ℚ) / (m : ℚ)) + (p : ℚ) * ((r : ℚ) / (m : ℚ)) := by
    have hdiv_mod : m * N + s = r * p := Nat.div_add_mod (r * p) m
    have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hdm_q : (m : ℚ) * (N : ℚ) + (s : ℚ) = (r : ℚ) * (p : ℚ) := by exact_mod_cast hdiv_mod
    push_cast
    field_simp [hmq]
    linarith
  have hN1_mod : ratModP p ((N + 1 : ℕ) : ℚ) = ratModP p (1 - (s : ℚ) / (m : ℚ)) := by
    rw [hN1_eq,
      ratModP_add hp h1_sub_loc (isLocalInt_mul hp (isLocalInt_natCast hp p) hrm_loc),
      ratModP_mul hp (isLocalInt_natCast hp p) hrm_loc,
      ratModP_natCast hp p, ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨hBN_loc, hBN_mod⟩ :=
    isLocalInt_and_ratModP_bernoulli_eval_congr hp hp5 hk2
      (isLocalInt_natCast hp (N + 1)) h1_sub_loc hN1_mod
  rw [bernoulli_eval_one_sub_even] at hBN_mod
  obtain ⟨hBs_loc, _⟩ :=
    isLocalInt_and_ratModP_bernoulli_eval_congr hp hp5 hk2 hsm_loc hsm_loc rfl
  have hB0_loc : IsLocalInt p (_root_.bernoulli (2 * k)) :=
    isLocalInt_bernoulli_of_lt_pred hp hp5 hk2
  have hmod_faul := congrArg (ratModP p) hfaul
  rw [ratModP_mul hp
      (isLocalInt_mul hp (isLocalInt_two hp) (isLocalInt_natCast hp k))
      (isLocalInt_natCast hp _),
    ratModP_mul hp (isLocalInt_two hp) (isLocalInt_natCast hp k),
    ratModP_two hp, ratModP_natCast hp k, ratModP_natCast hp _,
    ratModP_sub hp hBN_loc hB0_loc, hBN_mod,
    bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩] at hmod_faul
  rw [bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩] at hB0_loc
  rw [← ratModP_sub hp hBs_loc hB0_loc] at hmod_faul
  have : Fact p.Prime := ⟨hp⟩
  have h2k_ne : ((2 : ZMod p) * (k : ZMod p)) ≠ 0 := by
    have : ((2 * k : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_zmod_of_lt (by omega) (by omega)
    simpa using this
  apply mul_left_cancel₀ h2k_ne
  have hcast_sum : (((∑ a ∈ Finset.Icc 1 N, a ^ (2 * k - 1) : ℕ) : ZMod p)) =
      ∑ a ∈ Finset.Icc 1 N, (a : ZMod p) ^ (2 * k - 1) := by
    push_cast; rfl
  rw [← hcast_sum]
  calc
    ((2 : ZMod p) * (k : ZMod p)) * ((∑ a ∈ Finset.Icc 1 N, a ^ (2 * k - 1) : ℕ) : ZMod p)
        = ratModP p ((Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / (m : ℚ)) -
            bernoulli' (2 * k)) := by
          simpa using hmod_faul
    _ = ((2 : ZMod p) * (k : ZMod p)) *
          ((ratModP p ((Polynomial.bernoulli (2 * k)).eval ((s : ℚ) / (m : ℚ)) -
            bernoulli' (2 * k))) * ((2 * (k : ZMod p)))⁻¹) := by
          rw [← mul_assoc, mul_comm ((2 : ZMod p) * (k : ZMod p)),
            mul_assoc, mul_inv_cancel₀ h2k_ne, mul_one]

/-- **定理 22.1 式 (1.2a)（半区间无权奇次幂和模 `p` 公式 `S2Mod_eq_s2`）**：
对素数 `p ≥ 5` 与 `1 ≤ k`、`2 * k < p - 1`，恒有：
`S2Mod p k = s2 (((4 : ZMod p) ^ k)⁻¹) (bMod p k)`。 -/
theorem S2Mod_eq_s2 {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk1 : 1 ≤ k) (hk2 : 2 * k < p - 1) :
    S2Mod p k = s2 (((4 : ZMod p) ^ k)⁻¹) (bMod p k) := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hcop2 : Nat.Coprime p 2 :=
    hp.coprime_iff_not_dvd.mpr (fun hdvd => by have := Nat.le_of_dvd (by norm_num) hdvd; omega)
  have h1 := sum_Icc_div_pow_eq_ratModP_bernoulli (r := 1) hp hp5 (by norm_num : 2 ≠ 0) hcop2 hk1 hk2
  rw [one_mul] at h1
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hodd_p
  rw [hp_mod2] at h1
  unfold S2Mod
  rw [h1]
  have hhalf_eq : (((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) = 1 / 2 := by norm_num
  rw [hhalf_eq, bernoulli_eval_half_sub_bernoulli' k]
  have hnot_4 : ¬ (p : ℤ) ∣ 4 := by
    intro hdvd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h4 : (4 : ℤ) = 2 * 2 := by norm_num
    rw [h4] at hdvd
    have hd2 : (p : ℤ) ∣ 2 := (hp_int.dvd_or_dvd hdvd).elim id id
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd2)
    omega
  obtain ⟨hu_loc, hu_mod⟩ := isLocalInt_and_ratModP_zpow_neg_nat hp hnot_4 k
  have h4q : ((4 : ℤ) : ℚ) = 4 := by norm_num
  have h4z : ((4 : ℤ) : ZMod p) = 4 := by norm_num
  rw [h4q] at hu_loc hu_mod
  rw [h4z] at hu_mod
  have hB_loc : IsLocalInt p (bernoulli' (2 * k)) := by
    rw [← bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩]
    exact isLocalInt_bernoulli_of_lt_pred hp hp5 hk2
  have hfac_loc : IsLocalInt p (2 * (4 : ℚ) ^ (-(k : ℤ)) - 2) :=
    isLocalInt_sub hp (isLocalInt_mul hp (isLocalInt_two hp) hu_loc) (isLocalInt_two hp)
  rw [ratModP_mul hp hfac_loc hB_loc,
    ratModP_sub hp (isLocalInt_mul hp (isLocalInt_two hp) hu_loc) (isLocalInt_two hp),
    ratModP_mul hp (isLocalInt_two hp) hu_loc,
    ratModP_two hp, hu_mod, mul_assoc,
    ← bMod_eq_ratModP_bernoulli'_mul_inv hp hp5 hk1 hk2]
  unfold s2
  ring

/-- **定理 22.1 式 (1.2b)（四分之一区间无权奇次幂和模 `p` 公式 `S4Mod_eq_s4`）**：
对素数 `p ≥ 5` 与 `1 ≤ k`、`2 * k < p - 1`，恒有：
`S4Mod p k = s4 (((4 : ZMod p) ^ k)⁻¹) (bMod p k)`。 -/
theorem S4Mod_eq_s4 {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk1 : 1 ≤ k) (hk2 : 2 * k < p - 1) :
    S4Mod p k = s4 (((4 : ZMod p) ^ k)⁻¹) (bMod p k) := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hnot_4 : ¬ (p : ℤ) ∣ 4 := by
    intro hdvd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h4 : (4 : ℤ) = 2 * 2 := by norm_num
    rw [h4] at hdvd
    have hd2 : (p : ℤ) ∣ 2 := (hp_int.dvd_or_dvd hdvd).elim id id
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd2)
    omega
  have hcop4 : Nat.Coprime p 4 :=
    (hp.coprime_iff_not_dvd.mpr (fun hdvd => by
      have : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd; omega))
  have h1 := sum_Icc_div_pow_eq_ratModP_bernoulli (r := 1) hp hp5 (by norm_num : 4 ≠ 0) hcop4 hk1 hk2
  rw [one_mul] at h1
  unfold S4Mod
  rw [h1]
  have heval_mod4 :
      (Polynomial.bernoulli (2 * k)).eval (((p % 4 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) =
        (Polynomial.bernoulli (2 * k)).eval (1 / 4) := by
    have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hodd_p
    have h13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h13 with h1' | h3'
    · rw [h1']; norm_num
    · rw [h3']
      have h34 : (((3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) = 1 - 1 / 4 := by norm_num
      rw [h34, bernoulli_eval_one_sub_even]
  rw [heval_mod4, bernoulli_eval_quarter_sub_bernoulli' k]
  obtain ⟨hu_loc, hu_mod⟩ := isLocalInt_and_ratModP_zpow_neg_nat hp hnot_4 k
  have h4q : ((4 : ℤ) : ℚ) = 4 := by norm_num
  have h4z : ((4 : ℤ) : ZMod p) = 4 := by norm_num
  rw [h4q] at hu_loc hu_mod
  rw [h4z] at hu_mod
  have hB_loc : IsLocalInt p (bernoulli' (2 * k)) := by
    rw [← bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩]
    exact isLocalInt_bernoulli_of_lt_pred hp hp5 hk2
  have hf1_loc : IsLocalInt p ((4 : ℚ) ^ (-(k : ℤ)) - 1) :=
    isLocalInt_sub hp hu_loc (isLocalInt_one hp)
  have hf2_loc : IsLocalInt p (2 * (4 : ℚ) ^ (-(k : ℤ)) + 1) :=
    isLocalInt_add hp (isLocalInt_mul hp (isLocalInt_two hp) hu_loc) (isLocalInt_one hp)
  rw [ratModP_mul hp (isLocalInt_mul hp hf1_loc hf2_loc) hB_loc,
    ratModP_mul hp hf1_loc hf2_loc,
    ratModP_sub hp hu_loc (isLocalInt_one hp),
    ratModP_add hp (isLocalInt_mul hp (isLocalInt_two hp) hu_loc) (isLocalInt_one hp),
    ratModP_mul hp (isLocalInt_two hp) hu_loc,
    ratModP_one hp, ratModP_two hp, hu_mod, mul_assoc,
    ← bMod_eq_ratModP_bernoulli'_mul_inv hp hp5 hk1 hk2]
  unfold s4
  ring

/-- **定理 22.1 式 (1.4)（一般分母 `m ≥ 3` 对称子区间无权幂和的折叠双射置换归约定理）**：
对素数 `p ≥ 5`、任意 `m ≥ 3`（满足 `Nat.Coprime p m`）及 `1 ≤ k`、`2 * k < p - 1`，
乘以 `p` 在半区间互素代表集 `symCoprimeReps m` 上诱导折叠双射置换，故恒有：
`SigmaMod p m k = (ratModP p (∑_{r ∈ ℛ_m} (B_{2k}(r/m) - B'_{2k}))) * (2k)⁻¹`！ -/
theorem SigmaMod_eq_ratModP_bernoulli_sum {p m k : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm3 : 3 ≤ m) (hcop : Nat.Coprime p m)
    (hk1 : 1 ≤ k) (hk2 : 2 * k < p - 1) :
    SigmaMod p m k =
      (ratModP p (∑ r ∈ symCoprimeReps m,
          ((Polynomial.bernoulli (2 * k)).eval ((r : ℚ) / (m : ℚ)) - bernoulli' (2 * k)))) *
        ((2 * (k : ZMod p)))⁻¹ := by
  unfold SigmaMod
  let fold : ℕ → ℕ := fun r => min ((r * p) % m) (m - (r * p) % m)
  -- 1. 证明 fold 将 symCoprimeReps m 映入 symCoprimeReps m
  have hfold_mem : ∀ r ∈ symCoprimeReps m, fold r ∈ symCoprimeReps m := by
    intro r hr
    simp only [symCoprimeReps, Finset.mem_filter, Finset.mem_Ico] at hr ⊢
    let s := (r * p) % m
    have hs_lt : s < m := Nat.mod_lt (r * p) (by omega)
    have hcop_rp : Nat.Coprime (r * p) m := hr.2.2.mul_left hcop
    have hcop_s : Nat.Coprime s m := by
      dsimp only [s]
      rw [Nat.Coprime, ← Nat.gcd_rec m (r * p)]
      exact hcop_rp.symm.gcd_eq_one
    have hs_pos : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0, Nat.coprime_zero_left] at hcop_s
      omega
    have h2s_ne : 2 * s ≠ m := by
      intro heq
      have hdvd_m : s ∣ m := ⟨2, by omega⟩
      have hs1 : s = 1 := Nat.eq_one_of_dvd_one (by
        rw [← hcop_s.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl s) hdvd_m)
      omega
    by_cases hle : s ≤ m - s
    · have hf : fold r = s := Nat.min_eq_left hle
      rw [hf]
      exact ⟨⟨hs_pos, hs_lt⟩, by omega, hcop_s⟩
    · have hf : fold r = m - s := Nat.min_eq_right (by omega)
      rw [hf]
      exact ⟨⟨by omega, by omega⟩, by omega, coprime_sub_self_left (by omega) hcop_s⟩
  -- 2. 证明 fold 在 symCoprimeReps m 上单射
  have hfold_inj : Set.InjOn fold (symCoprimeReps m : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ hfeq
    simp only [Finset.mem_coe, symCoprimeReps, Finset.mem_filter, Finset.mem_Ico] at hr₁ hr₂
    let s₁ := (r₁ * p) % m
    let s₂ := (r₂ * p) % m
    have hs₁_lt : s₁ < m := Nat.mod_lt _ (by omega)
    have hs₂_lt : s₂ < m := Nat.mod_lt _ (by omega)
    have hcases : s₁ = s₂ ∨ s₁ + s₂ = m := by
      dsimp [fold] at hfeq
      by_cases h1 : s₁ ≤ m - s₁ <;> by_cases h2 : s₂ ≤ m - s₂
      · rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at hfeq; left; exact hfeq
      · rw [Nat.min_eq_left h1, Nat.min_eq_right (by omega)] at hfeq; right; omega
      · rw [Nat.min_eq_right (by omega), Nat.min_eq_left h2] at hfeq; right; omega
      · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)] at hfeq; left; omega
    rcases hcases with hsame | hsum_m
    · -- s₁ = s₂ ⟹ m ∣ (r₁ - r₂) * p ⟹ m ∣ (r₁ - r₂) ⟹ r₁ = r₂
      have h_le_eq : ∀ a b : ℕ, a < m → b < m → b ≤ a →
          (a * p) % m = (b * p) % m → a = b := by
        intro a b ha hb hle hmod_eq
        have hdvd_diff : m ∣ a * p - b * p := by
          have hd1 := Nat.div_add_mod (a * p) m
          have hd2 := Nat.div_add_mod (b * p) m
          have hle_mul : b * p ≤ a * p := Nat.mul_le_mul_right p hle
          have hdiv_le : (b * p) / m ≤ (a * p) / m := Nat.div_le_div_right hle_mul
          refine ⟨(a * p) / m - (b * p) / m, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        rw [← Nat.sub_mul] at hdvd_diff
        have hdvd_r : m ∣ a - b := hcop.symm.dvd_of_dvd_mul_right hdvd_diff
        by_cases hdiff0 : a - b = 0
        · omega
        · have := Nat.le_of_dvd (by omega) hdvd_r
          omega
      rcases le_total r₂ r₁ with hle | hle
      · exact h_le_eq r₁ r₂ hr₁.1.2 hr₂.1.2 hle hsame
      · exact (h_le_eq r₂ r₁ hr₂.1.2 hr₁.1.2 hle hsame.symm).symm
    · -- s₁ + s₂ = m ⟹ m ∣ (r₁ + r₂) * p ⟹ m ∣ (r₁ + r₂)，与 2 ≤ r₁ + r₂ < m 矛盾！
      have hdvd_sum : m ∣ (r₁ + r₂) * p := by
        rw [Nat.add_mul]
        have hd1 := Nat.div_add_mod (r₁ * p) m
        have hd2 := Nat.div_add_mod (r₂ * p) m
        refine ⟨(r₁ * p) / m + (r₂ * p) / m + 1, ?_⟩
        dsimp [s₁, s₂] at hsum_m
        linarith
      have hdvd_r : m ∣ r₁ + r₂ := hcop.symm.dvd_of_dvd_mul_right hdvd_sum
      have := Nat.le_of_dvd (by omega) hdvd_r
      omega
  -- 3. 逐项化为 fold r，并在有限集 symCoprimeReps m 上做单射自映射重排
  have hterm_eq : ∀ r ∈ symCoprimeReps m,
      (∑ a ∈ Finset.Icc 1 ((r * p) / m), (a : ZMod p) ^ (2 * k - 1)) =
        (ratModP p ((Polynomial.bernoulli (2 * k)).eval (((fold r : ℕ) : ℚ) / (m : ℚ)) -
          bernoulli' (2 * k))) * ((2 * (k : ZMod p)))⁻¹ := by
    intro r _
    rw [sum_Icc_div_pow_eq_ratModP_bernoulli hp hp5 (by omega) hcop hk1 hk2]
    congr 2
    let s := (r * p) % m
    have hs_lt : s < m := Nat.mod_lt _ (by omega)
    dsimp [fold]
    by_cases hle : s ≤ m - s
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega)]
      have hmq : (m : ℚ) ≠ 0 := by positivity
      have hsub : (((m - s : ℕ) : ℚ) / (m : ℚ)) = 1 - (s : ℚ) / (m : ℚ) := by
        rw [Nat.cast_sub (by omega)]; field_simp [hmq]
      rw [hsub, bernoulli_eval_one_sub_even]
  rw [Finset.sum_congr rfl hterm_eq]
  have himg_eq : (symCoprimeReps m).image fold = symCoprimeReps m := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
      exact hfold_mem r hr
    · rw [Finset.card_image_of_injOn hfold_inj]
  have hperm :
      (∑ r ∈ symCoprimeReps m,
          (ratModP p ((Polynomial.bernoulli (2 * k)).eval (((fold r : ℕ) : ℚ) / (m : ℚ)) -
            bernoulli' (2 * k))) * ((2 * (k : ZMod p)))⁻¹) =
        ∑ u ∈ symCoprimeReps m,
          (ratModP p ((Polynomial.bernoulli (2 * k)).eval ((u : ℚ) / (m : ℚ)) -
            bernoulli' (2 * k))) * ((2 * (k : ZMod p)))⁻¹ := by
    conv_rhs => rw [← himg_eq]
    rw [Finset.sum_image hfold_inj]
  rw [hperm, ← Finset.sum_mul]
  have hnot_m : ¬ (p : ℤ) ∣ (m : ℤ) := by
    intro hdvd
    exact hp.coprime_iff_not_dvd.mp hcop (Int.natCast_dvd_natCast.mp hdvd)
  have hB0_loc : IsLocalInt p (bernoulli' (2 * k)) := by
    rw [← bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩]
    exact isLocalInt_bernoulli_of_lt_pred hp hp5 hk2
  have hterm_loc : ∀ u ∈ symCoprimeReps m,
      IsLocalInt p ((Polynomial.bernoulli (2 * k)).eval ((u : ℚ) / (m : ℚ)) -
        bernoulli' (2 * k)) := by
    intro u _
    have hum_loc : IsLocalInt p ((u : ℚ) / (m : ℚ)) :=
      (isLocalInt_and_ratModP_of_eq_div hp (a := (u : ℤ)) (b := (m : ℤ)) hnot_m (by simp)).1
    exact isLocalInt_sub hp
      (isLocalInt_and_ratModP_bernoulli_eval_congr hp hp5 hk2 hum_loc hum_loc rfl).1 hB0_loc
  rw [ratModP_sum hp _ _ hterm_loc]

/-- **定理 22.1 式 (1.3a)（奇素数底 `l ≥ 3` 第一层无权奇次幂和模 `p` 公式 `SigmaMod_prime_eq_sigma1`）**：
对素数 `p ≥ 5`、异于 `p` 的奇素数 `l ≥ 3`（特别地 `l < p`）及 `1 ≤ k`、`2 * k < p - 1`，恒有：
`SigmaMod p l k = sigma1 (l : ZMod p) ((((l : ZMod p) ^ 2) ^ k)⁻¹) (bMod p k)`。 -/
theorem SigmaMod_prime_eq_sigma1 {p l k : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hl : l.Prime) (hl3 : 3 ≤ l) (hlp : l ≠ p)
    (hk1 : 1 ≤ k) (hk2 : 2 * k < p - 1) :
    SigmaMod p l k = sigma1 (l : ZMod p) ((((l : ZMod p) ^ 2) ^ k)⁻¹) (bMod p k) := by
  have hp : p.Prime := Fact.out
  have hcop_l : Nat.Coprime p l :=
    hp.coprime_iff_not_dvd.mpr (fun hdvd => hlp ((hl.dvd_iff_eq hp.ne_one).mp hdvd))
  rw [SigmaMod_eq_ratModP_bernoulli_sum hp hp5 hl3 hcop_l hk1 hk2,
    bernoulli_sum_symCoprimeReps_prime hl hl3 k]
  have hnot_2 : ¬ (p : ℤ) ∣ 2 := by
    intro hdvd
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
    omega
  have hnot_l2 : ¬ (p : ℤ) ∣ ((l : ℤ) ^ 2) := by
    intro hdvd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdl : p ∣ l := Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow hdvd)
    exact hp.coprime_iff_not_dvd.mp hcop_l hdl
  obtain ⟨hl_half_loc, hl_half_mod⟩ :=
    isLocalInt_and_ratModP_of_eq_div hp (q := (l : ℚ) / 2) (a := (l : ℤ)) (b := 2) hnot_2
      (by push_cast; rfl)
  obtain ⟨hw_loc, hw_mod⟩ := isLocalInt_and_ratModP_zpow_neg_nat hp hnot_l2 k
  have hcast_l2q : (((l : ℤ) ^ 2 : ℤ) : ℚ) = (l : ℚ) ^ 2 := by push_cast; rfl
  rw [hcast_l2q] at hw_loc hw_mod
  have hB_loc : IsLocalInt p (bernoulli' (2 * k)) := by
    rw [← bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩]
    exact isLocalInt_bernoulli_of_lt_pred hp hp5 hk2
  have hw1_loc : IsLocalInt p (((l : ℚ) ^ 2) ^ (-(k : ℤ)) - 1) :=
    isLocalInt_sub hp hw_loc (isLocalInt_one hp)
  rw [ratModP_mul hp (isLocalInt_mul hp hl_half_loc hw1_loc) hB_loc,
    ratModP_mul hp hl_half_loc hw1_loc,
    ratModP_sub hp hw_loc (isLocalInt_one hp),
    hl_half_mod, hw_mod, ratModP_one hp, mul_assoc,
    ← bMod_eq_ratModP_bernoulli'_mul_inv hp hp5 hk1 hk2]
  unfold sigma1
  push_cast
  rw [div_eq_mul_inv]

/-- **定理 22.1 式 (1.3b)（奇素数平方底 `l^2` (`l ≥ 3`) 第二层无权奇次幂和模 `p` 公式 `SigmaMod_prime_sq_eq_sigma2`）**：
对素数 `p ≥ 5`、异于 `p` 的奇素数 `l ≥ 3`（特别地 `l^2 < p`）及 `1 ≤ k`、`2 * k < p - 1`，恒有：
`SigmaMod p (l ^ 2) k = sigma2 (l : ZMod p) ((((l : ZMod p) ^ 2) ^ k)⁻¹) (bMod p k)`。 -/
theorem SigmaMod_prime_sq_eq_sigma2 {p l k : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hl : l.Prime) (hl3 : 3 ≤ l) (hlp : l ≠ p)
    (hk1 : 1 ≤ k) (hk2 : 2 * k < p - 1) :
    SigmaMod p (l ^ 2) k = sigma2 (l : ZMod p) ((((l : ZMod p) ^ 2) ^ k)⁻¹) (bMod p k) := by
  have hp : p.Prime := Fact.out
  have hcop_l : Nat.Coprime p l :=
    hp.coprime_iff_not_dvd.mpr (fun hdvd => hlp ((hl.dvd_iff_eq hp.ne_one).mp hdvd))
  have hcop_l2 : Nat.Coprime p (l ^ 2) := hcop_l.pow_right 2
  rw [SigmaMod_eq_ratModP_bernoulli_sum hp hp5 (by nlinarith : 3 ≤ l ^ 2) hcop_l2 hk1 hk2,
    bernoulli_sum_symCoprimeReps_prime_sq hl hl3 k]
  have hnot_2 : ¬ (p : ℤ) ∣ 2 := by
    intro hdvd
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
    omega
  have hnot_l2 : ¬ (p : ℤ) ∣ ((l : ℤ) ^ 2) := by
    intro hdvd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdl : p ∣ l := Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow hdvd)
    exact hp.coprime_iff_not_dvd.mp hcop_l hdl
  obtain ⟨hl_half_loc, hl_half_mod⟩ :=
    isLocalInt_and_ratModP_of_eq_div hp (q := (l : ℚ) / 2) (a := (l : ℤ)) (b := 2) hnot_2
      (by push_cast; rfl)
  obtain ⟨hw_loc, hw_mod⟩ := isLocalInt_and_ratModP_zpow_neg_nat hp hnot_l2 k
  have hcast_l2q : (((l : ℤ) ^ 2 : ℤ) : ℚ) = (l : ℚ) ^ 2 := by push_cast; rfl
  rw [hcast_l2q] at hw_loc hw_mod
  have hB_loc : IsLocalInt p (bernoulli' (2 * k)) := by
    rw [← bernoulli_eq_bernoulli'_of_even ⟨k, by ring⟩]
    exact isLocalInt_bernoulli_of_lt_pred hp hp5 hk2
  have hw1_loc : IsLocalInt p (((l : ℚ) ^ 2) ^ (-(k : ℤ)) - 1) :=
    isLocalInt_sub hp hw_loc (isLocalInt_one hp)
  have hw2_loc : IsLocalInt p ((l : ℚ) * ((l : ℚ) ^ 2) ^ (-(k : ℤ)) + (l : ℚ) - 1) :=
    isLocalInt_sub hp
      (isLocalInt_add hp (isLocalInt_mul hp (isLocalInt_natCast hp l) hw_loc)
        (isLocalInt_natCast hp l))
      (isLocalInt_one hp)
  rw [ratModP_mul hp (isLocalInt_mul hp (isLocalInt_mul hp hl_half_loc hw1_loc) hw2_loc) hB_loc,
    ratModP_mul hp (isLocalInt_mul hp hl_half_loc hw1_loc) hw2_loc,
    ratModP_mul hp hl_half_loc hw1_loc,
    ratModP_sub hp hw_loc (isLocalInt_one hp),
    ratModP_sub hp
      (isLocalInt_add hp (isLocalInt_mul hp (isLocalInt_natCast hp l) hw_loc)
        (isLocalInt_natCast hp l))
      (isLocalInt_one hp),
    ratModP_add hp (isLocalInt_mul hp (isLocalInt_natCast hp l) hw_loc) (isLocalInt_natCast hp l),
    ratModP_mul hp (isLocalInt_natCast hp l) hw_loc,
    hl_half_mod, hw_mod, ratModP_natCast hp l, ratModP_one hp, mul_assoc,
    ← bMod_eq_ratModP_bernoulli'_mul_inv hp hp5 hk1 hk2]
  unfold sigma2
  push_cast
  rw [div_eq_mul_inv]

/-! ## 3. 生成集条件下的全局单射定理、零背景碰撞能量精确恒等式与正则判据（定理 B1–B4） -/

/-- 双层向量映射 `Ψ : ι → (ZMod p × ZMod p) × (L → ZMod p × ZMod p)`。 -/
def doubleLayerPsi {p : ℕ} [Fact p.Prime] {ι L : Type*}
    (oddBase : L → ZMod p) (u : ι → ZMod p) (w : L → ι → ZMod p) (b : ι → ZMod p)
    (k : ι) : (ZMod p × ZMod p) × (L → ZMod p × ZMod p) :=
  ((s2 (u k) (b k), s4 (u k) (b k)),
   fun j => (sigma1 (oddBase j) (w j k) (b k), sigma2 (oddBase j) (w j k) (b k)))

/-- 有限指标集 `I` 上的底数族最小分离条件。 -/
structure IsSeparatingBaseFamily {p : ℕ} {ι L : Type*}
    (I : Finset ι) (oddBase : L → ZMod p) (u : ι → ZMod p) (w : L → ι → ZMod p) : Prop where
  /-- 特征非 `2` 条件 -/
  two_ne_zero : (2 : ZMod p) ≠ 0
  /-- 每个奇底在 `ZMod p` 中非零 -/
  oddBase_ne_zero : ∀ j : L, oddBase j ≠ 0
  /-- 无全平凡指标：对任意 `k ∈ I`，存在某个偶底或奇底使偶幂因子 `≠ 1` -/
  nontrivial_on : ∀ k ∈ I, u k ≠ 1 ∨ ∃ j : L, w j k ≠ 1
  /-- 偶幂因子联合分离性：若所有底的偶幂因子在 `k₁, k₂ ∈ I` 处皆相等，则 `k₁ = k₂` -/
  separates_on : ∀ k₁ ∈ I, ∀ k₂ ∈ I,
    u k₁ = u k₂ → (∀ j : L, w j k₁ = w j k₂) → k₁ = k₂

open Classical in
/-- 映射 `Ψ` 在有限指标域 `I` 上的二阶有序碰撞对数（碰撞能量）：
`E₂ = #{(k₁, k₂) ∈ I × I : Ψ(k₁) = Ψ(k₂)}`。 -/
noncomputable def collisionEnergy {ι α : Type*} (I : Finset ι) (Ψ : ι → α) : ℕ :=
  ((I ×ˢ I).filter (fun pair => Ψ pair.1 = Ψ pair.2)).card

/-- 序列 `b` 在有限指标域 `I` 上的零点个数（不规则指数）：`i = #{k ∈ I : b(k) = 0}`。 -/
def irregCountOn {ι β : Type*} [Zero β] [DecidableEq β] (I : Finset ι) (b : ι → β) : ℕ :=
  (I.filter (fun k => b k = 0)).card

/-- **具体乘法群 `(ZMod p)ˣ` 上的二次剩余生成集分离定理 (`isSeparatingBaseFamily_of_squares_generate`)**：
设素数 `p ≥ 5`，偶底 `2` 的平方 `4` 与非零奇底族 `oddBase : L → ZMod p` 的平方集合在 `(ZMod p)ˣ` 中生成全体平方元
（二次剩余子群 `(powMonoidHom 2).range`），则最小分离条件 `IsSeparatingBaseFamily` 在
`I = Finset.Ico 1 ((p - 1) / 2)` 上对 `u k = (4^k)⁻¹` 与 `w j k = ((oddBase j)^2)^(-k)` **严格无条件成立**！ -/
theorem isSeparatingBaseFamily_of_squares_generate {p : ℕ} [Fact p.Prime] {L : Type*}
    (hp5 : 5 ≤ p) (oddBase : L → ZMod p) (hodd_ne : ∀ j : L, oddBase j ≠ 0)
    (hgen : ∀ x : (ZMod p)ˣ,
      x ^ 2 ∈ Subgroup.closure
        (insert ((Units.mk0 (2 : ZMod p) (two_ne_zero_zmod Fact.out (by omega))) ^ 2)
          (Set.range (fun j : L => (Units.mk0 (oddBase j) (hodd_ne j)) ^ 2)))) :
    IsSeparatingBaseFamily (Finset.Ico 1 ((p - 1) / 2)) oddBase
      (fun k : ℕ => ((4 : ZMod p) ^ k)⁻¹)
      (fun (j : L) (k : ℕ) => (((oddBase j) ^ 2) ^ k)⁻¹) := by
  have hp : p.Prime := Fact.out
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp (by omega)
  let u₂ : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2_ne
  let uOdd : L → (ZMod p)ˣ := fun j => Units.mk0 (oddBase j) (hodd_ne j)
  let S_sq : Set (ZMod p)ˣ := insert (u₂ ^ 2) (Set.range (fun j : L => (uOdd j) ^ 2))
  -- 核心指数消灭引理：若 d < (p - 1) / 2 且 S_sq 中所有元素的 d 次幂皆为 1，则 d = 0
  have hexp_zero : ∀ d : ℕ, d < (p - 1) / 2 →
      (u₂ ^ 2) ^ d = 1 → (∀ j : L, ((uOdd j) ^ 2) ^ d = 1) → d = 0 := by
    intro d hd_lt hu2_d huOdd_d
    let φ : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom d
    have hS_le_ker : S_sq ⊆ (φ.ker : Set (ZMod p)ˣ) := by
      intro s hs
      dsimp only [S_sq] at hs
      rw [Set.mem_insert_iff, Set.mem_range] at hs
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      rcases hs with rfl | ⟨j, rfl⟩
      · exact hu2_d
      · exact huOdd_d j
    have hclosure_le : Subgroup.closure S_sq ≤ φ.ker := by
      rw [Subgroup.closure_le]
      exact hS_le_ker
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hg2_ker : g ^ 2 ∈ φ.ker := hclosure_le (hgen g)
    rw [MonoidHom.mem_ker] at hg2_ker
    change (g ^ 2) ^ d = 1 at hg2_ker
    rw [← pow_mul] at hg2_ker
    have hdvd : p - 1 ∣ 2 * d := by
      rw [← hord_g]
      exact orderOf_dvd_iff_pow_eq_one.mpr hg2_ker
    by_contra hd0
    have h2d_pos : 0 < 2 * d := by omega
    have hle : p - 1 ≤ 2 * d := Nat.le_of_dvd h2d_pos hdvd
    omega
  refine ⟨h2_ne, hodd_ne, ?_, ?_⟩
  · -- nontrivial_on
    intro k hk
    rw [Finset.mem_Ico] at hk
    by_contra h_all
    push Not at h_all
    rcases h_all with ⟨hu_eq, hw_eq⟩
    have hu2_k : (u₂ ^ 2) ^ k = 1 := by
      ext
      simp only [u₂, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      have h4 : (2 : ZMod p) ^ 2 = 4 := by norm_num
      rw [h4]
      exact inv_eq_one.mp hu_eq
    have huOdd_k : ∀ j : L, ((uOdd j) ^ 2) ^ k = 1 := by
      intro j
      ext
      simp only [uOdd, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      exact inv_eq_one.mp (hw_eq j)
    have hk0 : k = 0 := hexp_zero k hk.2 hu2_k huOdd_k
    omega
  · -- separates_on
    have hle_case : ∀ a b : ℕ, a < (p - 1) / 2 → b < (p - 1) / 2 → a ≤ b →
        ((4 : ZMod p) ^ a)⁻¹ = ((4 : ZMod p) ^ b)⁻¹ →
        (∀ j : L, (((oddBase j) ^ 2) ^ a)⁻¹ = (((oddBase j) ^ 2) ^ b)⁻¹) →
        a = b := by
      intro a b _ha hb hle hu_eq hw_eq
      let d := b - a
      have hd_lt : d < (p - 1) / 2 := by omega
      have hu2_d : (u₂ ^ 2) ^ d = 1 := by
        have hpow_eq : (u₂ ^ 2) ^ a = (u₂ ^ 2) ^ b := by
          ext
          simp only [u₂, Units.val_pow_eq_pow_val, Units.val_mk0]
          have h4 : (2 : ZMod p) ^ 2 = 4 := by norm_num
          rw [h4]
          exact inv_injective hu_eq
        have hsplit : (u₂ ^ 2) ^ b = (u₂ ^ 2) ^ a * (u₂ ^ 2) ^ d := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        exact mul_left_cancel (a := (u₂ ^ 2) ^ a) (by rw [mul_one, ← hsplit, hpow_eq])
      have huOdd_d : ∀ j : L, ((uOdd j) ^ 2) ^ d = 1 := by
        intro j
        have hpow_eq : ((uOdd j) ^ 2) ^ a = ((uOdd j) ^ 2) ^ b := by
          ext
          simp only [uOdd, Units.val_pow_eq_pow_val, Units.val_mk0]
          exact inv_injective (hw_eq j)
        have hsplit : ((uOdd j) ^ 2) ^ b = ((uOdd j) ^ 2) ^ a * ((uOdd j) ^ 2) ^ d := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        exact mul_left_cancel (a := ((uOdd j) ^ 2) ^ a) (by rw [mul_one, ← hsplit, hpow_eq])
      have hd0 : d = 0 := hexp_zero d hd_lt hu2_d huOdd_d
      omega
    intro k₁ hk₁ k₂ hk₂ hu_eq hw_eq
    rw [Finset.mem_Ico] at hk₁ hk₂
    rcases le_total k₁ k₂ with hle | hle
    · exact hle_case k₁ k₂ hk₁.2 hk₂.2 hle hu_eq hw_eq
    · exact (hle_case k₂ k₁ hk₂.2 hk₁.2 hle hu_eq.symm (fun j => (hw_eq j).symm)).symm

/-- 与 `Subgroup.closure S_sq = (powMonoidHom 2).range` 子群等式形式的等价转换引理。 -/
theorem squares_generate_iff_closure_eq_range {p : ℕ} [Fact p.Prime] {L : Type*}
    (h2 : (2 : ZMod p) ≠ 0) (oddBase : L → ZMod p) (hodd_ne : ∀ j : L, oddBase j ≠ 0) :
    (∀ x : (ZMod p)ˣ,
      x ^ 2 ∈ Subgroup.closure
        (insert ((Units.mk0 (2 : ZMod p) h2) ^ 2)
          (Set.range (fun j : L => (Units.mk0 (oddBase j) (hodd_ne j)) ^ 2)))) ↔
      Subgroup.closure
        (insert ((Units.mk0 (2 : ZMod p) h2) ^ 2)
          (Set.range (fun j : L => (Units.mk0 (oddBase j) (hodd_ne j)) ^ 2))) =
        (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range := by
  constructor
  · intro hgen
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_range] at hs
      rw [SetLike.mem_coe, MonoidHom.mem_range]
      rcases hs with rfl | ⟨j, rfl⟩
      · exact ⟨Units.mk0 (2 : ZMod p) h2, rfl⟩
      · exact ⟨Units.mk0 (oddBase j) (hodd_ne j), rfl⟩
    · rintro y ⟨x, rfl⟩
      exact hgen x
  · intro heq x
    rw [heq, MonoidHom.mem_range]
    exact ⟨x, rfl⟩

/-- **定理 B1（零纤维精确不规则刻画 `psi_eq_zero_iff_bernoulli_eq_zero`）**：
在最小分离条件 `IsSeparatingBaseFamily` 下，对任意 `k ∈ I`，
`doubleLayerPsi oddBase u w b k = 0 ↔ b k = 0`！ -/
theorem psi_eq_zero_iff_bernoulli_eq_zero {p : ℕ} [Fact p.Prime] {ι L : Type*}
    {I : Finset ι} {oddBase : L → ZMod p} {u : ι → ZMod p} {w : L → ι → ZMod p}
    (hsep : IsSeparatingBaseFamily I oddBase u w) (b : ι → ZMod p)
    {k : ι} (hk : k ∈ I) :
    doubleLayerPsi oddBase u w b k = 0 ↔ b k = 0 := by
  constructor
  · intro hzero
    by_contra hbk
    have hs2_0 : s2 (u k) (b k) = 0 := by
      have := congrArg (fun z => z.1.1) hzero
      simpa [doubleLayerPsi] using this
    have hu1 : u k = 1 :=
      ((s2_eq_zero_iff hsep.two_ne_zero (u k) (b k)).mp hs2_0).resolve_right hbk
    have hw1 : ∀ j : L, w j k = 1 := by
      intro j
      have hsig1_0 : sigma1 (oddBase j) (w j k) (b k) = 0 := by
        have := congrArg (fun z => (z.2 j).1) hzero
        simpa [doubleLayerPsi] using this
      exact ((sigma1_eq_zero_iff (hsep.oddBase_ne_zero j) hsep.two_ne_zero
        (w j k) (b k)).mp hsig1_0).resolve_right hbk
    rcases hsep.nontrivial_on k hk with hu_ne | ⟨j, hw_ne⟩
    · exact hu_ne hu1
    · exact hw_ne (hw1 j)
  · intro hbk
    ext
    · simp [doubleLayerPsi, hbk]
    · simp [doubleLayerPsi, hbk]
    · simp [doubleLayerPsi, hbk]
    · simp [doubleLayerPsi, hbk]

/-- **定理 B2（正则指标集严格单射定理 `psi_injective_on_regular_indices`）**：
在最小分离条件 `IsSeparatingBaseFamily` 下，若 `k₁, k₂ ∈ I` 满足 `Ψ(k₁) = Ψ(k₂)` 且 `k₁ ≠ k₂`，
则必有 `b k₁ = 0 ∧ b k₂ = 0`（即非零桶绝无任何不同指标间的偶然碰撞）！ -/
theorem psi_injective_on_regular_indices {p : ℕ} [Fact p.Prime] {ι L : Type*}
    {I : Finset ι} {oddBase : L → ZMod p} {u : ι → ZMod p} {w : L → ι → ZMod p}
    (hsep : IsSeparatingBaseFamily I oddBase u w) (b : ι → ZMod p)
    {k₁ k₂ : ι} (hk₁ : k₁ ∈ I) (hk₂ : k₂ ∈ I)
    (heq : doubleLayerPsi oddBase u w b k₁ = doubleLayerPsi oddBase u w b k₂)
    (hne : k₁ ≠ k₂) :
    b k₁ = 0 ∧ b k₂ = 0 := by
  by_cases hb₁ : b k₁ = 0
  · have hpsi₁ : doubleLayerPsi oddBase u w b k₁ = 0 :=
      (psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₁).mpr hb₁
    have hpsi₂ : doubleLayerPsi oddBase u w b k₂ = 0 := heq.symm.trans hpsi₁
    exact ⟨hb₁, (psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₂).mp hpsi₂⟩
  · by_cases hb₂ : b k₂ = 0
    · have hpsi₂ : doubleLayerPsi oddBase u w b k₂ = 0 :=
        (psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₂).mpr hb₂
      have hpsi₁ : doubleLayerPsi oddBase u w b k₁ = 0 := heq.trans hpsi₂
      exact ⟨(psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₁).mp hpsi₁, hb₂⟩
    · -- 若 b k₁ ≠ 0 且 b k₂ ≠ 0，则双层锁定迫使一切偶幂因子相等，从而 k₁ = k₂，矛盾！
      have hs2 : s2 (u k₁) (b k₁) = s2 (u k₂) (b k₂) := congrArg (fun z => z.1.1) heq
      have hs4 : s4 (u k₁) (b k₁) = s4 (u k₂) (b k₂) := congrArg (fun z => z.1.2) heq
      have hu : u k₁ = u k₂ :=
        even_channel_factor_eq_of_bernoulli_ne_zero hsep.two_ne_zero hb₁ hb₂ hs2 hs4
      have hw : ∀ j : L, w j k₁ = w j k₂ := by
        intro j
        have h1 : sigma1 (oddBase j) (w j k₁) (b k₁) = sigma1 (oddBase j) (w j k₂) (b k₂) :=
          congrArg (fun z => (z.2 j).1) heq
        have h2 : sigma2 (oddBase j) (w j k₁) (b k₁) = sigma2 (oddBase j) (w j k₂) (b k₂) :=
          congrArg (fun z => (z.2 j).2) heq
        exact odd_channel_factor_eq_of_bernoulli_ne_zero
          (hsep.oddBase_ne_zero j) hsep.two_ne_zero hb₁ hb₂ h1 h2
      exact absurd (hsep.separates_on k₁ hk₁ k₂ hk₂ hu hw) hne

/-- 定理 B2 的 `Set.InjOn` 表述：`doubleLayerPsi` 在全体正则指标子集 `{k ∈ I | b k ≠ 0}` 上 `100%` 严格单射。 -/
theorem psi_injOn_regular_indices {p : ℕ} [Fact p.Prime] {ι L : Type*}
    {I : Finset ι} {oddBase : L → ZMod p} {u : ι → ZMod p} {w : L → ι → ZMod p}
    (hsep : IsSeparatingBaseFamily I oddBase u w) (b : ι → ZMod p) :
    Set.InjOn (doubleLayerPsi oddBase u w b) {k : ι | k ∈ I ∧ b k ≠ 0} := by
  intro k₁ hk₁ k₂ hk₂ heq
  by_contra hne
  have hzero := psi_injective_on_regular_indices hsep b hk₁.1 hk₂.1 heq hne
  exact hk₁.2 hzero.1

open Classical in
/-- 定理 B2 的非零桶非对角碰撞计数清零推论：非零偶然碰撞对数严格等于 `0`。 -/
theorem nonzero_offDiag_collisions_eq_zero {p : ℕ} [Fact p.Prime] {ι L : Type*}
    {I : Finset ι} {oddBase : L → ZMod p} {u : ι → ZMod p} {w : L → ι → ZMod p}
    (hsep : IsSeparatingBaseFamily I oddBase u w) (b : ι → ZMod p) :
    ((I ×ˢ I).filter (fun pair =>
      pair.1 ≠ pair.2 ∧
        doubleLayerPsi oddBase u w b pair.1 = doubleLayerPsi oddBase u w b pair.2 ∧
        doubleLayerPsi oddBase u w b pair.1 ≠ 0)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro pair hmem
  rw [Finset.mem_product] at hmem
  rintro ⟨hne, heq, hnz⟩
  have hb0 := psi_injective_on_regular_indices hsep b hmem.1 hmem.2 heq hne
  exact hnz ((psi_eq_zero_iff_bernoulli_eq_zero hsep b hmem.1).mpr hb0.1)

/-- **定理 B3（零背景碰撞能量精确恒等式 `zero_noise_collision_energy_eq`，`ℕ` 多等价形式打包定理）**：
记 `E₂ = collisionEnergy I Ψ`、`i = irregCountOn I b`，在最小分离条件 `IsSeparatingBaseFamily` 下，
在 `ℕ` 上对一切 `i ≥ 0` 无任何背景余项地同时成立：
1. `E₂ = (I.card - i) + i ^ 2`；
2. `E₂ + i = I.card + i ^ 2`；
3. `E₂ = I.card + i * (i - 1)`！ -/
theorem zero_noise_collision_energy_eq {p : ℕ} [Fact p.Prime] {ι L : Type*}
    {I : Finset ι} {oddBase : L → ZMod p} {u : ι → ZMod p} {w : L → ι → ZMod p}
    (hsep : IsSeparatingBaseFamily I oddBase u w) (b : ι → ZMod p) :
    let Ψ := doubleLayerPsi oddBase u w b
    let E₂ := collisionEnergy I Ψ
    let i := irregCountOn I b
    E₂ = (I.card - i) + i ^ 2 ∧
      E₂ + i = I.card + i ^ 2 ∧
      E₂ = I.card + i * (i - 1) := by
  dsimp only
  classical
  let Ψ := doubleLayerPsi oddBase u w b
  let E₂ := collisionEnergy I Ψ
  let i := irregCountOn I b
  let Z := I.filter (fun k => b k = 0)
  let R := I.filter (fun k => ¬ b k = 0)
  let diagR := R.image (fun k => (k, k))
  have hZ_card : Z.card = i := rfl
  have hZR_sum : Z.card + R.card = I.card :=
    card_filter_add_card_filter_not_eq I (fun k => b k = 0)
  have hi_le : i ≤ I.card := by omega
  have hR_card : R.card = I.card - i := by omega
  have hdisj : Disjoint (Z ×ˢ Z) diagR := by
    rw [Finset.disjoint_left]
    intro pair hZZ hdiag
    rcases Finset.mem_image.mp hdiag with ⟨k, hkR, rfl⟩
    simp only [Z, R, Finset.mem_product, Finset.mem_filter] at hZZ hkR
    exact hkR.2 hZZ.1.2
  have hdiag_card : diagR.card = R.card := by
    refine Finset.card_image_of_injective R (fun _ _ h => (Prod.mk.inj h).1)
  have hE2_raw : E₂ = (I.card - i) + i ^ 2 := by
    dsimp only [E₂]
    unfold collisionEnergy
    have hdecomp :
        @Finset.filter (ι × ι) (fun pair => Ψ pair.1 = Ψ pair.2)
            (fun a => Classical.propDecidable (Ψ a.1 = Ψ a.2)) (I ×ˢ I) =
          (Z ×ˢ Z) ∪ diagR := by
      ext ⟨k₁, k₂⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, diagR,
        Finset.mem_image, Prod.mk.injEq, Z, R]
      constructor
      · rintro ⟨⟨hk₁, hk₂⟩, heq⟩
        by_cases hb₁ : b k₁ = 0
        · left
          have hpsi₁ : Ψ k₁ = 0 := (psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₁).mpr hb₁
          have hpsi₂ : Ψ k₂ = 0 := heq.symm.trans hpsi₁
          have hb₂ : b k₂ = 0 := (psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₂).mp hpsi₂
          exact ⟨⟨hk₁, hb₁⟩, ⟨hk₂, hb₂⟩⟩
        · right
          have hk_eq : k₁ = k₂ := by
            by_contra hne
            exact hb₁ (psi_injective_on_regular_indices hsep b hk₁ hk₂ heq hne).1
          subst hk_eq
          exact ⟨k₁, ⟨hk₁, hb₁⟩, rfl, rfl⟩
      · rintro (⟨⟨hk₁, hb₁⟩, ⟨hk₂, hb₂⟩⟩ | ⟨k, ⟨hk, _⟩, rfl, rfl⟩)
        · refine ⟨⟨hk₁, hk₂⟩, ?_⟩
          dsimp only [Ψ]
          rw [(psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₁).mpr hb₁,
            (psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₂).mpr hb₂]
        · exact ⟨⟨hk, hk⟩, rfl⟩
    rw [hdecomp, Finset.card_union_of_disjoint hdisj, Finset.card_product,
      hdiag_card, hZ_card, hR_card, sq]
    ring
  have hE2_add : E₂ + i = I.card + i ^ 2 := by
    rw [hE2_raw]
    omega
  have hE2_clean : E₂ = I.card + i * (i - 1) := by
    rw [hE2_raw]
    cases h_i : i with
    | zero => simp
    | succ m =>
        rw [h_i] at hi_le
        have hm_sub : m + 1 - 1 = m := by omega
        rw [hm_sub]
        have hsq : (m + 1) ^ 2 = (m + 1) * m + (m + 1) := by ring
        rw [hsq]
        omega
  exact ⟨hE2_raw, hE2_add, hE2_clean⟩

/-- **定理 B3 整数版 (`zero_noise_collision_energy_int_eq`)**：
在 `ℤ` 上对一切 `i ≥ 0` 恒有 `(E₂ : ℤ) = (I.card : ℤ) + (i : ℤ) * ((i : ℤ) - 1)`。 -/
theorem zero_noise_collision_energy_int_eq {p : ℕ} [Fact p.Prime] {ι L : Type*}
    {I : Finset ι} {oddBase : L → ZMod p} {u : ι → ZMod p} {w : L → ι → ZMod p}
    (hsep : IsSeparatingBaseFamily I oddBase u w) (b : ι → ZMod p) :
    (collisionEnergy I (doubleLayerPsi oddBase u w b) : ℤ) =
      (I.card : ℤ) + (irregCountOn I b : ℤ) * ((irregCountOn I b : ℤ) - 1) := by
  have h := (zero_noise_collision_energy_eq hsep b).2.1
  have hz : ((collisionEnergy I (doubleLayerPsi oddBase u w b) + irregCountOn I b : ℕ) : ℤ) =
      ((I.card + (irregCountOn I b) ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at hz
  linarith

/-- **定理 B4a（至多单重不规则与全局单射的纯碰撞能量充要刻画
`irregularity_le_one_iff_collision_energy_eq_card`）**：
在最小分离条件 `IsSeparatingBaseFamily` 下：
1. `irregCountOn I b ≤ 1 ↔ collisionEnergy I Ψ = I.card`；
2. `collisionEnergy I Ψ = I.card ↔ Set.InjOn Ψ (I : Set ι)`；
3. `2 ≤ irregCountOn I b ↔ I.card < collisionEnergy I Ψ`！ -/
theorem irregularity_le_one_iff_collision_energy_eq_card {p : ℕ} [Fact p.Prime] {ι L : Type*}
    {I : Finset ι} {oddBase : L → ZMod p} {u : ι → ZMod p} {w : L → ι → ZMod p}
    (hsep : IsSeparatingBaseFamily I oddBase u w) (b : ι → ZMod p) :
    let Ψ := doubleLayerPsi oddBase u w b
    let E₂ := collisionEnergy I Ψ
    let i := irregCountOn I b
    (i ≤ 1 ↔ E₂ = I.card) ∧
      (E₂ = I.card ↔ Set.InjOn Ψ (I : Set ι)) ∧
      (2 ≤ i ↔ I.card < E₂) := by
  dsimp only
  classical
  let Ψ := doubleLayerPsi oddBase u w b
  let E₂ := collisionEnergy I Ψ
  let i := irregCountOn I b
  have hE2 : E₂ = I.card + i * (i - 1) := (zero_noise_collision_energy_eq hsep b).2.2
  have h1 : i ≤ 1 ↔ E₂ = I.card := by
    rw [hE2]
    constructor
    · intro hle
      have hmul0 : i * (i - 1) = 0 := by
        have : i - 1 = 0 := by omega
        rw [this, mul_zero]
      rw [hmul0, add_zero]
    · intro heq
      have hmul0 : i * (i - 1) = 0 := by omega
      rcases mul_eq_zero.mp hmul0 with hi0 | hi1
      · omega
      · omega
  have h2 : E₂ = I.card ↔ Set.InjOn Ψ (I : Set ι) := by
    rw [← h1]
    constructor
    · intro hle k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe] at hk₁ hk₂
      by_contra hne
      have hb0 := psi_injective_on_regular_indices hsep b hk₁ hk₂ heq hne
      have hsub : ({k₁, k₂} : Finset ι) ⊆ I.filter (fun k => b k = 0) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        rcases hx with rfl | rfl
        · exact ⟨hk₁, hb0.1⟩
        · exact ⟨hk₂, hb0.2⟩
      have hcard2 : 2 ≤ i := by
        calc
          2 = ({k₁, k₂} : Finset ι).card := (Finset.card_pair hne).symm
          _ ≤ (I.filter (fun k => b k = 0)).card := Finset.card_le_card hsub
          _ = i := rfl
      omega
    · intro hinj
      have hsub_le : (I.filter (fun k => b k = 0)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro k₁ hk₁ k₂ hk₂
        rw [Finset.mem_filter] at hk₁ hk₂
        apply hinj hk₁.1 hk₂.1
        dsimp only [Ψ]
        rw [(psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₁.1).mpr hk₁.2,
          (psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₂.1).mpr hk₂.2]
      exact hsub_le
  have h3 : 2 ≤ i ↔ I.card < E₂ := by
    rw [← not_lt, Nat.lt_succ_iff, h1, hE2]
    omega
  exact ⟨h1, h2, h3⟩

/-- **定理 B4b（正则指标集无零点与全局单射充要判据 `regular_iff_no_zero_and_injective`）**：
在最小分离条件 `IsSeparatingBaseFamily` 下：
1. `irregCountOn I b = 0 ↔ ∀ k ∈ I, Ψ k ≠ 0`；
2. 若 `irregCountOn I b = 0`，则自动有 `collisionEnergy I Ψ = I.card ∧ Set.InjOn Ψ (I : Set ι)`！ -/
theorem regular_iff_no_zero_and_injective {p : ℕ} [Fact p.Prime] {ι L : Type*}
    {I : Finset ι} {oddBase : L → ZMod p} {u : ι → ZMod p} {w : L → ι → ZMod p}
    (hsep : IsSeparatingBaseFamily I oddBase u w) (b : ι → ZMod p) :
    let Ψ := doubleLayerPsi oddBase u w b
    (irregCountOn I b = 0 ↔ ∀ k ∈ I, Ψ k ≠ 0) ∧
      (irregCountOn I b = 0 →
        collisionEnergy I Ψ = I.card ∧ Set.InjOn Ψ (I : Set ι)) := by
  dsimp only
  let Ψ := doubleLayerPsi oddBase u w b
  have hiff : irregCountOn I b = 0 ↔ ∀ k ∈ I, Ψ k ≠ 0 := by
    unfold irregCountOn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h k hk hzero
      exact h hk ((psi_eq_zero_iff_bernoulli_eq_zero hsep b hk).mp hzero)
    · intro h k hk hbk
      exact h k hk ((psi_eq_zero_iff_bernoulli_eq_zero hsep b hk).mpr hbk)
  refine ⟨hiff, ?_⟩
  intro hi0
  have hB4 := irregularity_le_one_iff_collision_energy_eq_card hsep b
  have hE2 : collisionEnergy I Ψ = I.card := hB4.1.mp (by omega)
  exact ⟨hE2, hB4.2.1.mp hE2⟩

/-! ## 4. 纯无权子区间幂和映射与 `IndependentTargets.IsRegularPrime` 顶层算术桥接 -/

/-- 素数 `p` 的不规则偶指标有限集：`k ∈ [2, p - 3]`、`Even k` 且 `p ∣ num(B_k)`。 -/
def irregularIndices (p : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (p - 3)).filter (fun k => Even k ∧ (p : ℤ) ∣ (_root_.bernoulli k).num)

/-- 素数 `p` 的不规则指数（irregularity index `i(p)`）。 -/
def irregIndex (p : ℕ) : ℕ :=
  (irregularIndices p).card

/-- `¬ IndependentTargets.IsIrregular p ↔ irregIndex p = 0`。 -/
theorem not_isIrregular_iff_irregIndex_eq_zero (p : ℕ) :
    ¬ IsIrregular p ↔ irregIndex p = 0 := by
  unfold IsIrregular irregIndex irregularIndices
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  push Not
  rfl

/-- `p ∈ IndependentTargets.bernoulliRegularPrimes ↔ p.Prime ∧ irregIndex p = 0`。 -/
theorem mem_bernoulliRegularPrimes_iff_irregIndex_eq_zero (p : ℕ) :
    p ∈ bernoulliRegularPrimes ↔ p.Prime ∧ irregIndex p = 0 := by
  simp only [bernoulliRegularPrimes, Set.mem_ofPred, not_isIrregular_iff_irregIndex_eq_zero]

/-- 对奇素数 `p ≥ 5`，半指标集 `I = Finset.Ico 1 ((p - 1) / 2)` 上 `bMod p` 的零点计数 `irregCountOn`
与全偶指标区间 `[2, p - 3]` 上的不规则指数 `irregIndex p` 精确相等！ -/
theorem irregCountOn_bMod_eq_irregIndex {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    irregCountOn (Finset.Ico 1 ((p - 1) / 2)) (bMod p) = irregIndex p := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  unfold irregCountOn irregIndex irregularIndices
  refine Finset.card_nbij' (fun k => 2 * k) (fun m => m / 2) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_coe] at hk ⊢
    dsimp only
    rcases Finset.mem_filter.mp hk with ⟨hk_ico, hbk0⟩
    rcases Finset.mem_Ico.mp hk_ico with ⟨hk1, hk_lt⟩
    have h2k_lt : 2 * k < p - 1 := by rcases hodd_p with ⟨s, hs⟩; omega
    have h2k_le : 2 * k ≤ p - 3 := by rcases hodd_p with ⟨s, hs⟩; omega
    have hdvd := (bMod_eq_zero_iff_dvd_bernoulli_num hp hp5 hk1 h2k_lt).mp hbk0
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, h2k_le⟩, ⟨k, by ring⟩, hdvd⟩
  · intro m hm
    rw [Finset.mem_coe] at hm ⊢
    dsimp only
    rcases Finset.mem_filter.mp hm with ⟨hm_icc, ⟨k, rfl⟩, hdvd⟩
    rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, hm2⟩
    have hdiv : (k + k) / 2 = k := by omega
    rw [Finset.mem_filter, Finset.mem_Ico, hdiv]
    have h2k_eq : k + k = 2 * k := by ring
    rw [h2k_eq] at hm1 hm2 hdvd
    have hkl : k < (p - 1) / 2 := by rcases hodd_p with ⟨s, hs⟩; omega
    exact ⟨⟨by omega, hkl⟩,
      (bMod_eq_zero_iff_dvd_bernoulli_num hp hp5 (by omega) (by omega)).mpr hdvd⟩
  · intro k _
    dsimp only
    omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter] at hm
    rcases hm.2.1 with ⟨k, rfl⟩
    dsimp only
    omega

/-- **纯无权短子区间奇次幂和向量映射 `unweightedSubintervalPsi`**（第 22 卷式 2.1）：
直接由 `S_p^{(2)}(k)`、`S_p^{(4)}(k)` 与各奇素数底 `(Σ_p^{(l)}(k), Σ_p^{(l^2)}(k))` 组成，
其定义中**完全不含任何伯努利数或 Fermat 商**！ -/
def unweightedSubintervalPsi (p : ℕ) (oddPrimes : Finset ℕ) (k : ℕ) :
    (ZMod p × ZMod p) × ({l : ℕ // l ∈ oddPrimes} → ZMod p × ZMod p) :=
  ((S2Mod p k, S4Mod p k),
   fun l => (SigmaMod p l.1 k, SigmaMod p (l.1 ^ 2) k))

/-- **端到端桥接定理 (`unweightedSubintervalPsi_eq_doubleLayerPsi`)**：
对素数 `p ≥ 5`、任意异于 `p` 的奇素数底有限集 `oddPrimes`（满足 `∀ l ∈ oddPrimes, l.Prime ∧ 3 ≤ l ∧ l ≠ p`）
及任意 `k ∈ Finset.Ico 1 ((p - 1) / 2)`，纯无权短子区间奇次幂和向量 `unweightedSubintervalPsi`
严格等于代数双层映射 `doubleLayerPsi`！ -/
theorem unweightedSubintervalPsi_eq_doubleLayerPsi {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (oddPrimes : Finset ℕ)
    (hodd : ∀ l ∈ oddPrimes, l.Prime ∧ 3 ≤ l ∧ l ≠ p)
    {k : ℕ} (hk : k ∈ Finset.Ico 1 ((p - 1) / 2)) :
    unweightedSubintervalPsi p oddPrimes k =
      doubleLayerPsi
        (fun l : {l : ℕ // l ∈ oddPrimes} => (l.1 : ZMod p))
        (fun j : ℕ => ((4 : ZMod p) ^ j)⁻¹)
        (fun (l : {l : ℕ // l ∈ oddPrimes}) (j : ℕ) => (((l.1 : ZMod p) ^ 2) ^ j)⁻¹)
        (bMod p) k := by
  have hp : p.Prime := Fact.out
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  rw [Finset.mem_Ico] at hk
  have hk2 : 2 * k < p - 1 := by rcases hodd_p with ⟨s, hs⟩; omega
  unfold unweightedSubintervalPsi doubleLayerPsi
  ext
  · exact S2Mod_eq_s2 hp hp5 hk.1 hk2
  · exact S4Mod_eq_s4 hp hp5 hk.1 hk2
  · next l =>
      rcases hodd l.1 l.2 with ⟨hl_p, hl3, hlp⟩
      exact SigmaMod_prime_eq_sigma1 hp5 hl_p hl3 hlp hk.1 hk2
  · next l =>
      rcases hodd l.1 l.2 with ⟨hl_p, hl3, hlp⟩
      exact SigmaMod_prime_sq_eq_sigma2 hp5 hl_p hl3 hlp hk.1 hk2

/-- 在有限集 `I` 上逐点相等的两个映射具有完全相同的 `collisionEnergy` 与 `Set.InjOn`。 -/
theorem collisionEnergy_congr {ι α : Type*} {I : Finset ι} {f g : ι → α}
    (hfg : ∀ k ∈ I, f k = g k) :
    collisionEnergy I f = collisionEnergy I g := by
  classical
  unfold collisionEnergy
  congr 1
  apply Finset.filter_congr
  intro pair hmem
  rw [Finset.mem_product] at hmem
  rw [hfg pair.1 hmem.1, hfg pair.2 hmem.2]

/-- **第 22 卷定理 22.2 端到端算术主定理 (`unweightedSubintervalPsi_zero_noise_main`)**：
设素数 `p ≥ 5`，奇素数底集 `oddPrimes` 满足 `∀ l ∈ oddPrimes, l.Prime ∧ 3 ≤ l ∧ l ≠ p`，
且 `{2^2} ∪ {l^2 : l ∈ oddPrimes}` 在 `(ZMod p)ˣ` 中生成二次剩余子群。
记 `I_p = Finset.Ico 1 ((p - 1) / 2)`（基数为 `(p - 1) / 2 - 1`）与纯无权幂和映射
`Ψ_p = unweightedSubintervalPsi p oddPrimes`，则无条件成立：
1. **零纤维不规则刻画**：对一切 `k ∈ I_p`，`Ψ_p k = 0 ↔ (p : ℤ) ∣ (bernoulli (2 * k)).num`；
2. **正则指标全局单射**：`Ψ_p` 在 `{k ∈ I_p | ¬ (p : ℤ) ∣ (bernoulli (2 * k)).num}` 上严格单射；
3. **零背景碰撞能量恒等式**：`collisionEnergy I_p Ψ_p = ((p - 1) / 2 - 1) + irregIndex p * (irregIndex p - 1)`；
4. **伯努利正则素数纯幂和充要判据**：`p ∈ bernoulliRegularPrimes ↔ ∀ k ∈ I_p, Ψ_p k ≠ 0`！ -/
theorem unweightedSubintervalPsi_zero_noise_main {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (oddPrimes : Finset ℕ)
    (hodd : ∀ l ∈ oddPrimes, l.Prime ∧ 3 ≤ l ∧ l ≠ p)
    (hodd_ne : ∀ l : {l : ℕ // l ∈ oddPrimes}, (l.1 : ZMod p) ≠ 0 := fun l => by
      have hp : p.Prime := Fact.out
      rcases hodd l.1 l.2 with ⟨hl_p, _, hlp⟩
      intro h0
      have hdvd : p ∣ l.1 := (ZMod.natCast_eq_zero_iff l.1 p).mp h0
      exact hlp ((hl_p.dvd_iff_eq hp.ne_one).mp hdvd))
    (hgen : ∀ x : (ZMod p)ˣ,
      x ^ 2 ∈ Subgroup.closure
        (insert ((Units.mk0 (2 : ZMod p) (two_ne_zero_zmod Fact.out (by omega))) ^ 2)
          (Set.range (fun l : {l : ℕ // l ∈ oddPrimes} =>
            (Units.mk0 (l.1 : ZMod p) (hodd_ne l)) ^ 2)))) :
    let I_p := Finset.Ico 1 ((p - 1) / 2)
    let Ψ_p := unweightedSubintervalPsi p oddPrimes
    (∀ k ∈ I_p, Ψ_p k = 0 ↔ (p : ℤ) ∣ (_root_.bernoulli (2 * k)).num) ∧
      Set.InjOn Ψ_p {k : ℕ | k ∈ I_p ∧ ¬ (p : ℤ) ∣ (_root_.bernoulli (2 * k)).num} ∧
      collisionEnergy I_p Ψ_p = ((p - 1) / 2 - 1) + irregIndex p * (irregIndex p - 1) ∧
      (p ∈ bernoulliRegularPrimes ↔ ∀ k ∈ I_p, Ψ_p k ≠ 0) := by
  dsimp only
  have hp : p.Prime := Fact.out
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  let I_p := Finset.Ico 1 ((p - 1) / 2)
  let Ψ_p := unweightedSubintervalPsi p oddPrimes
  let Ψ_alg := doubleLayerPsi
    (fun l : {l : ℕ // l ∈ oddPrimes} => (l.1 : ZMod p))
    (fun j : ℕ => ((4 : ZMod p) ^ j)⁻¹)
    (fun (l : {l : ℕ // l ∈ oddPrimes}) (j : ℕ) => (((l.1 : ZMod p) ^ 2) ^ j)⁻¹)
    (bMod p)
  have hsep := isSeparatingBaseFamily_of_squares_generate hp5
    (fun l : {l : ℕ // l ∈ oddPrimes} => (l.1 : ZMod p)) hodd_ne hgen
  have hcongr : ∀ k ∈ I_p, Ψ_p k = Ψ_alg k :=
    fun k hk => unweightedSubintervalPsi_eq_doubleLayerPsi hp5 oddPrimes hodd hk
  have hirreg : irregCountOn I_p (bMod p) = irregIndex p :=
    irregCountOn_bMod_eq_irregIndex hp hp5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk_bounds : 1 ≤ k ∧ k < (p - 1) / 2 := Finset.mem_Ico.mp hk
    have hk2 : 2 * k < p - 1 := by rcases hodd_p with ⟨s, hs⟩; omega
    change Ψ_p k = 0 ↔ (p : ℤ) ∣ (_root_.bernoulli (2 * k)).num
    rw [hcongr k hk, psi_eq_zero_iff_bernoulli_eq_zero hsep (bMod p) hk,
      bMod_eq_zero_iff_dvd_bernoulli_num hp hp5 hk_bounds.1 hk2]
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk1_b : 1 ≤ k₁ ∧ 2 * k₁ < p - 1 := by
      have := Finset.mem_Ico.mp hk₁.1; rcases hodd_p with ⟨s, hs⟩; omega
    have hk2_b : 1 ≤ k₂ ∧ 2 * k₂ < p - 1 := by
      have := Finset.mem_Ico.mp hk₂.1; rcases hodd_p with ⟨s, hs⟩; omega
    have hb₁ : bMod p k₁ ≠ 0 := fun h0 =>
      hk₁.2 ((bMod_eq_zero_iff_dvd_bernoulli_num hp hp5 hk1_b.1 hk1_b.2).mp h0)
    have hb₂ : bMod p k₂ ≠ 0 := fun h0 =>
      hk₂.2 ((bMod_eq_zero_iff_dvd_bernoulli_num hp hp5 hk2_b.1 hk2_b.2).mp h0)
    change Ψ_p k₁ = Ψ_p k₂ at heq
    rw [hcongr k₁ hk₁.1, hcongr k₂ hk₂.1] at heq
    exact psi_injOn_regular_indices hsep (bMod p) ⟨hk₁.1, hb₁⟩ ⟨hk₂.1, hb₂⟩ heq
  · change collisionEnergy I_p Ψ_p = ((p - 1) / 2 - 1) + irregIndex p * (irregIndex p - 1)
    rw [collisionEnergy_congr hcongr,
      (zero_noise_collision_energy_eq hsep (bMod p)).2.2, hirreg, Nat.card_Ico]
  · rw [mem_bernoulliRegularPrimes_iff_irregIndex_eq_zero]
    simp only [hp, true_and, ← hirreg]
    rw [(regular_iff_no_zero_and_injective hsep (bMod p)).1]
    constructor
    · intro h k hk
      change Ψ_p k ≠ 0
      rw [hcongr k hk]
      exact h k hk
    · intro h k hk
      change Ψ_alg k ≠ 0
      rw [← hcongr k hk]
      exact h k hk

/-- **与 `IndependentTargets.IsRegularPrime`（分圆类群版正则素数）的顶层桥接定理
(`isRegularPrime_iff_unweightedPsi_no_zero`)**：
在 Kummer 判别准则下，奇素数 `p ≥ 5` 满足类群正则性 `IndependentTargets.IsRegularPrime p`
**当且仅当** 纯无权短子区间奇次幂和向量 `unweightedSubintervalPsi p oddPrimes` 在全体
`k ∈ Finset.Ico 1 ((p - 1) / 2)` 上处处非零；且此时其二阶碰撞能量精确等于 `(p - 1) / 2 - 1`
并在全区间上严格单射！ -/
theorem isRegularPrime_iff_unweightedPsi_no_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hkummer : IsRegularPrime p ↔
      ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num)
    (oddPrimes : Finset ℕ)
    (hodd : ∀ l ∈ oddPrimes, l.Prime ∧ 3 ≤ l ∧ l ≠ p)
    (hodd_ne : ∀ l : {l : ℕ // l ∈ oddPrimes}, (l.1 : ZMod p) ≠ 0 := fun l => by
      have hp : p.Prime := Fact.out
      rcases hodd l.1 l.2 with ⟨hl_p, _, hlp⟩
      intro h0
      have hdvd : p ∣ l.1 := (ZMod.natCast_eq_zero_iff l.1 p).mp h0
      exact hlp ((hl_p.dvd_iff_eq hp.ne_one).mp hdvd))
    (hgen : ∀ x : (ZMod p)ˣ,
      x ^ 2 ∈ Subgroup.closure
        (insert ((Units.mk0 (2 : ZMod p) (two_ne_zero_zmod Fact.out (by omega))) ^ 2)
          (Set.range (fun l : {l : ℕ // l ∈ oddPrimes} =>
            (Units.mk0 (l.1 : ZMod p) (hodd_ne l)) ^ 2)))) :
    let I_p := Finset.Ico 1 ((p - 1) / 2)
    let Ψ_p := unweightedSubintervalPsi p oddPrimes
    (IsRegularPrime p ↔ ∀ k ∈ I_p, Ψ_p k ≠ 0) ∧
      (IsRegularPrime p →
        collisionEnergy I_p Ψ_p = (p - 1) / 2 - 1 ∧ Set.InjOn Ψ_p (I_p : Set ℕ)) := by
  dsimp only
  have hp : p.Prime := Fact.out
  let I_p := Finset.Ico 1 ((p - 1) / 2)
  let Ψ_p := unweightedSubintervalPsi p oddPrimes
  have hmain := unweightedSubintervalPsi_zero_noise_main hp5 oddPrimes hodd hodd_ne hgen
  have hreg_bernoulli : IsRegularPrime p ↔ p ∈ bernoulliRegularPrimes := by
    rw [hkummer, ← not_isIrregular_iff_bernoulli'_criterion p]
    simp [bernoulliRegularPrimes, hp]
  have hiff : IsRegularPrime p ↔ ∀ k ∈ I_p, Ψ_p k ≠ 0 :=
    hreg_bernoulli.trans hmain.2.2.2
  refine ⟨hiff, ?_⟩
  intro hreg
  have hi0 : irregIndex p = 0 :=
    (mem_bernoulliRegularPrimes_iff_irregIndex_eq_zero p).mp (hreg_bernoulli.mp hreg) |>.2
  have hE2 : collisionEnergy I_p Ψ_p = (p - 1) / 2 - 1 := by
    rw [hmain.2.2.1, hi0]
    simp
  have hinj : Set.InjOn Ψ_p (I_p : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe] at hk₁ hk₂
    have hnz₁ : ¬ (p : ℤ) ∣ (_root_.bernoulli (2 * k₁)).num :=
      fun hdvd => (hiff.mp hreg) k₁ hk₁ ((hmain.1 k₁ hk₁).mpr hdvd)
    have hnz₂ : ¬ (p : ℤ) ∣ (_root_.bernoulli (2 * k₂)).num :=
      fun hdvd => (hiff.mp hreg) k₂ hk₂ ((hmain.1 k₂ hk₂).mpr hdvd)
    exact hmain.2.1 ⟨hk₁, hnz₁⟩ ⟨hk₂, hnz₂⟩ heq
  exact ⟨hE2, hinj⟩

/-! ## 5. 高维加性特征和 Parseval–Plancherel 精确公式（第 22 卷定理 22.2 式 2.4） -/

/-- `ZMod p` 上的标准加性特征 `e_p(x) = exp(2πi x / p) ∈ ℂ`。 -/
noncomputable def eModP (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ))

theorem eModP_zero (p : ℕ) [NeZero p] : eModP p 0 = 1 := by
  unfold eModP
  rw [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]

/-- `eModP p` 将 `ZMod p` 上的加法映为 `ℂ` 上的乘法。 -/
theorem eModP_add {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    eModP p (x + y) = eModP p x * eModP p y := by
  have hp : p.Prime := Fact.out
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold eModP
  rw [← Complex.exp_add]
  have hval : (x + y).val + p * ((x.val + y.val) / p) = x.val + y.val := by
    rw [ZMod.val_add, add_comm]
    exact Nat.div_add_mod (x.val + y.val) p
  let q : ℕ := (x.val + y.val) / p
  have hval_c : (((x + y).val : ℂ)) = (x.val : ℂ) + (y.val : ℂ) - (p : ℂ) * (q : ℂ) := by
    have hc : (((x + y).val : ℂ)) + (p : ℂ) * (q : ℂ) = (x.val : ℂ) + (y.val : ℂ) := by
      exact_mod_cast hval
    linear_combination hc
  have hexp_split :
      2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (p : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (p : ℂ)) +
        (-(q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    rw [hval_c]
    field_simp [hp_c]
    ring
  rw [hexp_split, Complex.exp_add]
  have hperiod : Complex.exp (-(q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨-(q : ℤ), by push_cast; ring⟩
  rw [hperiod, mul_one]

/-- `eModP p` 将有限和映为有限积。 -/
theorem eModP_sum {α : Type*} {p : ℕ} [Fact p.Prime] (s : Finset α) (f : α → ZMod p) :
    eModP p (∑ a ∈ s, f a) = ∏ a ∈ s, eModP p (f a) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp [eModP_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, eModP_add, Finset.prod_insert ha, ih]

/-- `eModP p x` 的复共轭等于 `eModP p (-x)`。 -/
theorem conj_eModP {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    starRingEnd ℂ (eModP p x) = eModP p (-x) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hconj_exp :
      starRingEnd ℂ (eModP p x) =
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ))) := by
    unfold eModP
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast]
    ring
  have hmul1 : eModP p x * starRingEnd ℂ (eModP p x) = 1 := by
    rw [hconj_exp]
    unfold eModP
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hmul2 : eModP p x * eModP p (-x) = 1 := by
    rw [← eModP_add, add_neg_cancel, eModP_zero]
  have hne : eModP p x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)

/-- 非平凡加性特征在 `ZMod p` 全集上的和恒等于 `0`。 -/
theorem sum_eModP_univ_eq_zero {p : ℕ} [Fact p.Prime] :
    (∑ x : ZMod p, eModP p x) = 0 := by
  have hp : p.Prime := Fact.out
  have hshift : (∑ x : ZMod p, eModP p (x + 1)) = ∑ x : ZMod p, eModP p x := by
    refine Finset.sum_nbij' (fun x => x + 1) (fun y => y - 1) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; exact Finset.mem_univ _
    · intro x _; ring
    · intro y _; ring
    · intro _ _; rfl
  have hmul : (∑ x : ZMod p, eModP p (x + 1)) =
      (∑ x : ZMod p, eModP p x) * eModP p 1 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    exact eModP_add x 1
  rw [hmul] at hshift
  have he1_ne : eModP p 1 ≠ 1 := by
    intro h1
    unfold eModP at h1
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    rw [ZMod.val_one p, Nat.cast_one] at h1
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨m, hm⟩
    have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hdiv_eq : (2 * (Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / (p : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
      calc
        (2 * (Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / (p : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * 1 / (p : ℂ) := by ring
        _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by ring
    have hinv_m : (1 : ℂ) / (p : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI_ne hdiv_eq
    have hpm_c : (p : ℂ) * (m : ℂ) = 1 := by
      rw [← hinv_m]; field_simp [hp_c]
    have hpm_z : (p : ℤ) * m = 1 := by exact_mod_cast hpm_c
    have hdvd1 : (p : ℤ) ∣ 1 := ⟨m, hpm_z.symm⟩
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd1)
  have hzero : (eModP p 1 - 1) * (∑ x : ZMod p, eModP p x) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr he1_ne)

/-- `𝔽_p^D`（`κ → ZMod p`）上的高维加性特征正交关系：
`∑_{ξ} e_p(ξ · v) = if v = 0 then p^|κ| else 0`。 -/
theorem sum_eModP_dot_eq {p : ℕ} [Fact p.Prime] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : κ → ZMod p) :
    (∑ ξ : κ → ZMod p, eModP p (∑ c : κ, ξ c * v c)) =
      if v = 0 then (p : ℂ) ^ (Fintype.card κ) else 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfact :
      (∑ ξ : κ → ZMod p, eModP p (∑ c : κ, ξ c * v c)) =
        ∏ c : κ, ∑ t : ZMod p, eModP p (t * v c) := by
    trans (∑ ξ ∈ Fintype.piFinset (fun _ : κ => (Finset.univ : Finset (ZMod p))),
        ∏ c : κ, eModP p (ξ c * v c))
    · rw [Fintype.piFinset_univ]
      apply Finset.sum_congr rfl
      intro ξ _
      exact eModP_sum Finset.univ (fun c => ξ c * v c)
    · exact Finset.sum_prod_piFinset (Finset.univ : Finset (ZMod p))
        (fun (c : κ) (t : ZMod p) => eModP p (t * v c))
  rw [hfact]
  by_cases hv : v = 0
  · rw [if_pos hv, hv]
    have hconst : (∏ c : κ, ∑ t : ZMod p, eModP p (t * (0 : κ → ZMod p) c)) =
        ∏ _c : κ, (p : ℂ) := by
      apply Finset.prod_congr rfl
      intro c _
      simp [eModP_zero, ZMod.card]
    rw [hconst, Finset.prod_const, Finset.card_univ]
  · rw [if_neg hv]
    have hex : ∃ c₀ : κ, v c₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨c₀, hvc₀⟩
    apply Finset.prod_eq_zero (Finset.mem_univ c₀)
    have hbij : (∑ t : ZMod p, eModP p (t * v c₀)) = ∑ u : ZMod p, eModP p u := by
      refine Finset.sum_nbij' (fun t => t * v c₀) (fun u => u * (v c₀)⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _; exact Finset.mem_univ _
      · intro t _; exact mul_inv_cancel_right₀ hvc₀ t
      · intro u _; exact inv_mul_cancel_right₀ hvc₀ u
      · intro _ _; rfl
    rw [hbij, sum_eModP_univ_eq_zero]

/-- 任意映射 `Φ : ι → (κ → ZMod p)` 的全频谱 Parseval–Plancherel 碰撞能量恒等式（实数形式）：
`∑_{ξ ∈ 𝔽_p^κ} ‖∑_{k ∈ I} e_p(ξ · Φ(k))‖^2 = p^|κ| * E₂(Φ)`。 -/
theorem parseval_collisionEnergy_real {p : ℕ} [Fact p.Prime] {ι κ : Type*}
    [Fintype κ] [DecidableEq κ] (I : Finset ι) (Φ : ι → (κ → ZMod p)) :
    (∑ ξ : κ → ZMod p,
        ‖∑ k ∈ I, eModP p (∑ c : κ, ξ c * Φ k c)‖ ^ 2) =
      (p : ℝ) ^ (Fintype.card κ) * (collisionEnergy I Φ : ℝ) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hnorm :
      (∑ x : κ → ZMod p, ((‖∑ k ∈ I, eModP p (∑ c : κ, x c * Φ k c)‖ : ℂ) ^ 2)) =
        ∑ k₁ ∈ I, ∑ k₂ ∈ I,
          ∑ ξ : κ → ZMod p, eModP p (∑ c : κ, ξ c * (Φ k₁ c - Φ k₂ c)) := by
    trans (∑ ξ : κ → ZMod p, ∑ k₁ ∈ I, ∑ k₂ ∈ I,
        eModP p (∑ c : κ, ξ c * (Φ k₁ c - Φ k₂ c)))
    · apply Finset.sum_congr rfl
      intro ξ _
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k₂ _
      rw [conj_eModP, ← eModP_add]
      congr 1
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k₁ _
      rw [Finset.sum_comm]
  rw [hnorm]
  have hinner :
      (∑ k₁ ∈ I, ∑ k₂ ∈ I,
          ∑ ξ : κ → ZMod p, eModP p (∑ c : κ, ξ c * (Φ k₁ c - Φ k₂ c))) =
        ∑ pair ∈ I ×ˢ I,
          if Φ pair.1 = Φ pair.2 then (p : ℂ) ^ (Fintype.card κ) else 0 := by
    rw [← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro pair _
    have horth := sum_eModP_dot_eq (p := p) (fun c : κ => Φ pair.1 c - Φ pair.2 c)
    rw [horth]
    have heq_iff : (fun c : κ => Φ pair.1 c - Φ pair.2 c) = 0 ↔ Φ pair.1 = Φ pair.2 := by
      simp only [funext_iff, Pi.zero_apply, sub_eq_zero]
    by_cases h : Φ pair.1 = Φ pair.2
    · rw [if_pos (heq_iff.mpr h), if_pos h]
    · rw [if_neg (mt heq_iff.mp h), if_neg h]
  rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  unfold collisionEnergy
  congr 2
  congr 1
  ext pair
  simp only [Finset.mem_filter]

/-- 将双层积空间 `(ZMod p × ZMod p) × (L → ZMod p × ZMod p)` 展平为有限维坐标空间
`Option L × Bool → ZMod p`（维数 `D = 2 * (|L| + 1)`）的典范双射。 -/
def flattenDoubleLayer {p : ℕ} {L : Type*}
    (x : (ZMod p × ZMod p) × (L → ZMod p × ZMod p)) : Option L × Bool → ZMod p
  | (none, false) => x.1.1
  | (none, true) => x.1.2
  | (some j, false) => (x.2 j).1
  | (some j, true) => (x.2 j).2

theorem flattenDoubleLayer_injective {p : ℕ} {L : Type*} :
    Function.Injective (@flattenDoubleLayer p L) := by
  intro x y hxy
  ext
  · exact congrFun hxy (none, false)
  · exact congrFun hxy (none, true)
  · next j => exact congrFun hxy (some j, false)
  · next j => exact congrFun hxy (some j, true)

theorem collisionEnergy_flattenDoubleLayer {p : ℕ} {ι L : Type*}
    (I : Finset ι) (Ψ : ι → (ZMod p × ZMod p) × (L → ZMod p × ZMod p)) :
    collisionEnergy I (fun k => flattenDoubleLayer (Ψ k)) = collisionEnergy I Ψ := by
  unfold collisionEnergy
  congr 1
  ext pair
  simp only [Finset.mem_filter, flattenDoubleLayer_injective.eq_iff]

/-- **第 22 卷定理 22.2 式 (2.4)（零背景碰撞的高维加性特征和精确公式 `zero_noise_character_sum_formula`）**：
在最小分离条件 `IsSeparatingBaseFamily` 下，设奇底索引集 `L` 有限（总维数 `D = Fintype.card (Option L × Bool)`），
记 `Φ k = flattenDoubleLayer (doubleLayerPsi oddBase u w b k)` 与 `i = irregCountOn I b`，
则不规则对数 `i(i - 1)` 由非零频率加性特征和精确给出（无任何背景偶然碰撞误差项）：
`i * (i - 1) = (1 / p^D) * ∑_{ξ ≠ 0} ‖∑_{k ∈ I} e_p(ξ · Φ(k))‖^2 - |I| * (1 - |I| / p^D)`！ -/
theorem zero_noise_character_sum_formula {p : ℕ} [Fact p.Prime] {ι L : Type*}
    [Fintype L] [DecidableEq L]
    {I : Finset ι} {oddBase : L → ZMod p} {u : ι → ZMod p} {w : L → ι → ZMod p}
    (hsep : IsSeparatingBaseFamily I oddBase u w) (b : ι → ZMod p) :
    let κ := Option L × Bool
    let D := Fintype.card κ
    let Φ : ι → (κ → ZMod p) := fun k => flattenDoubleLayer (doubleLayerPsi oddBase u w b k)
    let i := irregCountOn I b
    (i : ℝ) * ((i : ℝ) - 1) =
      ((1 : ℝ) / ((p : ℝ) ^ D)) *
          (∑ ξ ∈ (Finset.univ.erase (0 : κ → ZMod p)),
            ‖∑ k ∈ I, eModP p (∑ c : κ, ξ c * Φ k c)‖ ^ 2) -
        (I.card : ℝ) * (1 - (I.card : ℝ) / ((p : ℝ) ^ D)) := by
  dsimp only
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let κ := Option L × Bool
  let D := Fintype.card κ
  let Φ : ι → (κ → ZMod p) := fun k => flattenDoubleLayer (doubleLayerPsi oddBase u w b k)
  let i := irregCountOn I b
  have hpD_ne : ((p : ℝ) ^ D) ≠ 0 := pow_ne_zero D (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hparseval := parseval_collisionEnergy_real I Φ
  rw [collisionEnergy_flattenDoubleLayer] at hparseval
  -- 剥离全频谱和中的零频率 ξ = 0 项 ‖(I.card : ℂ)‖^2 = (I.card : ℝ)^2
  have hsplit_zero :
      (∑ ξ : κ → ZMod p, ‖∑ k ∈ I, eModP p (∑ c : κ, ξ c * Φ k c)‖ ^ 2) =
        (I.card : ℝ) ^ 2 +
          ∑ ξ ∈ (Finset.univ.erase (0 : κ → ZMod p)),
            ‖∑ k ∈ I, eModP p (∑ c : κ, ξ c * Φ k c)‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun ξ : κ → ZMod p => ‖∑ k ∈ I, eModP p (∑ c : κ, ξ c * Φ k c)‖ ^ 2)
      (Finset.mem_univ 0)]
    congr 1
    have h0 : (∑ k ∈ I, eModP p (∑ c : κ, (0 : κ → ZMod p) c * Φ k c)) = (I.card : ℂ) := by
      simp [eModP_zero]
    rw [h0, Complex.norm_natCast]
  have hE2_int := zero_noise_collision_energy_int_eq hsep b
  have hE2_real :
      (collisionEnergy I (doubleLayerPsi oddBase u w b) : ℝ) =
        (I.card : ℝ) + (i : ℝ) * ((i : ℝ) - 1) := by
    have hr := congrArg (Int.cast : ℤ → ℝ) hE2_int
    push_cast at hr
    exact hr
  rw [hsplit_zero, hE2_real] at hparseval
  apply mul_left_cancel₀ hpD_ne
  have hrhs :
      ((p : ℝ) ^ D) *
          (((1 : ℝ) / ((p : ℝ) ^ D)) *
              (∑ ξ ∈ (Finset.univ.erase (0 : κ → ZMod p)),
                ‖∑ k ∈ I, eModP p (∑ c : κ, ξ c * Φ k c)‖ ^ 2) -
            (I.card : ℝ) * (1 - (I.card : ℝ) / ((p : ℝ) ^ D))) =
        (∑ ξ ∈ (Finset.univ.erase (0 : κ → ZMod p)),
            ‖∑ k ∈ I, eModP p (∑ c : κ, ξ c * Φ k c)‖ ^ 2) +
          (I.card : ℝ) ^ 2 - ((p : ℝ) ^ D) * (I.card : ℝ) := by
    field_simp [hpD_ne]
    ring
  rw [hrhs]
  linear_combination -hparseval

/-- **第 22 卷定理 22.2 式 (2.4) 算术顶层实例 (`unweightedPsi_character_sum_formula`)**：
将高维特征和公式直接实例化于纯无权短子区间奇次幂和向量 `unweightedSubintervalPsi p oddPrimes`
与素数不规则指数 `irregIndex p`！ -/
theorem unweightedPsi_character_sum_formula {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (oddPrimes : Finset ℕ)
    (hodd : ∀ l ∈ oddPrimes, l.Prime ∧ 3 ≤ l ∧ l ≠ p)
    (hodd_ne : ∀ l : {l : ℕ // l ∈ oddPrimes}, (l.1 : ZMod p) ≠ 0 := fun l => by
      have hp : p.Prime := Fact.out
      rcases hodd l.1 l.2 with ⟨hl_p, _, hlp⟩
      intro h0
      have hdvd : p ∣ l.1 := (ZMod.natCast_eq_zero_iff l.1 p).mp h0
      exact hlp ((hl_p.dvd_iff_eq hp.ne_one).mp hdvd))
    (hgen : ∀ x : (ZMod p)ˣ,
      x ^ 2 ∈ Subgroup.closure
        (insert ((Units.mk0 (2 : ZMod p) (two_ne_zero_zmod Fact.out (by omega))) ^ 2)
          (Set.range (fun l : {l : ℕ // l ∈ oddPrimes} =>
            (Units.mk0 (l.1 : ZMod p) (hodd_ne l)) ^ 2)))) :
    let L := {l : ℕ // l ∈ oddPrimes}
    let κ := Option L × Bool
    let D := Fintype.card κ
    let I_p := Finset.Ico 1 ((p - 1) / 2)
    let Φ_p : ℕ → (κ → ZMod p) := fun k => flattenDoubleLayer (unweightedSubintervalPsi p oddPrimes k)
    (irregIndex p : ℝ) * ((irregIndex p : ℝ) - 1) =
      ((1 : ℝ) / ((p : ℝ) ^ D)) *
          (∑ ξ ∈ (Finset.univ.erase (0 : κ → ZMod p)),
            ‖∑ k ∈ I_p, eModP p (∑ c : κ, ξ c * Φ_p k c)‖ ^ 2) -
        (((p - 1) / 2 - 1 : ℕ) : ℝ) *
          (1 - (((p - 1) / 2 - 1 : ℕ) : ℝ) / ((p : ℝ) ^ D)) := by
  dsimp only
  have hp : p.Prime := Fact.out
  let L := {l : ℕ // l ∈ oddPrimes}
  let κ := Option L × Bool
  let I_p := Finset.Ico 1 ((p - 1) / 2)
  have hsep := isSeparatingBaseFamily_of_squares_generate hp5
    (fun l : L => (l.1 : ZMod p)) hodd_ne hgen
  have hchar := zero_noise_character_sum_formula hsep (bMod p)
  dsimp only at hchar
  rw [irregCountOn_bMod_eq_irregIndex hp hp5, Nat.card_Ico] at hchar
  rw [hchar]
  congr 2
  apply Finset.sum_congr rfl
  intro ξ _
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  rw [unweightedSubintervalPsi_eq_doubleLayerPsi hp5 oddPrimes hodd hk]

end DoubleLayerZeroNoiseInjectivity

/-! ## 6. 公理依赖审计 (`#print axioms`) -/

#print axioms DoubleLayerZeroNoiseInjectivity.double_layer_even_lock
#print axioms DoubleLayerZeroNoiseInjectivity.double_layer_odd_lock
#print axioms DoubleLayerZeroNoiseInjectivity.mod12_sigma6_degenerates_on_base2_pseudozero
#print axioms DoubleLayerZeroNoiseInjectivity.mod12_four_tuple_noninjective_on_pseudozero
#print axioms DoubleLayerZeroNoiseInjectivity.raabe_bernoulli_polynomial
#print axioms DoubleLayerZeroNoiseInjectivity.raabe_bernoulli_eval
#print axioms DoubleLayerZeroNoiseInjectivity.bernoulli_eval_half_sub_bernoulli'
#print axioms DoubleLayerZeroNoiseInjectivity.bernoulli_eval_quarter_sub_bernoulli'
#print axioms DoubleLayerZeroNoiseInjectivity.odd_double_layer_quadratic_factorization
#print axioms DoubleLayerZeroNoiseInjectivity.bernoulli_sum_symCoprimeReps_prime
#print axioms DoubleLayerZeroNoiseInjectivity.bernoulli_sum_symCoprimeReps_prime_sq
#print axioms DoubleLayerZeroNoiseInjectivity.S2Mod_eq_s2
#print axioms DoubleLayerZeroNoiseInjectivity.S4Mod_eq_s4
#print axioms DoubleLayerZeroNoiseInjectivity.SigmaMod_prime_eq_sigma1
#print axioms DoubleLayerZeroNoiseInjectivity.SigmaMod_prime_sq_eq_sigma2
#print axioms DoubleLayerZeroNoiseInjectivity.isSeparatingBaseFamily_of_squares_generate
#print axioms DoubleLayerZeroNoiseInjectivity.psi_eq_zero_iff_bernoulli_eq_zero
#print axioms DoubleLayerZeroNoiseInjectivity.psi_injective_on_regular_indices
#print axioms DoubleLayerZeroNoiseInjectivity.zero_noise_collision_energy_eq
#print axioms DoubleLayerZeroNoiseInjectivity.zero_noise_collision_energy_int_eq
#print axioms DoubleLayerZeroNoiseInjectivity.irregularity_le_one_iff_collision_energy_eq_card
#print axioms DoubleLayerZeroNoiseInjectivity.regular_iff_no_zero_and_injective
#print axioms DoubleLayerZeroNoiseInjectivity.unweightedSubintervalPsi_eq_doubleLayerPsi
#print axioms DoubleLayerZeroNoiseInjectivity.unweightedSubintervalPsi_zero_noise_main
#print axioms DoubleLayerZeroNoiseInjectivity.isRegularPrime_iff_unweightedPsi_no_zero
#print axioms DoubleLayerZeroNoiseInjectivity.parseval_collisionEnergy_real
#print axioms DoubleLayerZeroNoiseInjectivity.zero_noise_character_sum_formula
#print axioms DoubleLayerZeroNoiseInjectivity.unweightedPsi_character_sum_formula
