/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib
import IndependentTargets
import DoubleLayerZeroNoiseInjectivity

/-!
# 全阶零背景碰撞能量、第一类 Stirling 数二项矩重构与 Siegel 密度归约定理 (`HigherMomentsAndSiegelReduction`)

本模块仅依赖纯 `Mathlib`、`IndependentTargets` 与 `DoubleLayerZeroNoiseInjectivity`，
以**零 `sorry`、零自定义 `axiom`、零 `native_decide`** 的严格标准，完整形式化第 26 卷
（`notes/26_Composite_Voronoi_Dispersion_and_Higher_Moments.md`）定理 26.5 的全阶零背景碰撞二项矩理论，
并将其与 `IndependentTargets.RegularPrimeDensityConjecture`（Siegel 渐近密度 `e^{-1/2}`）无条件打通：

1. **任意阶零背景碰撞能量精确主公式（§1，推广第 13 模块的 `E₂` 至一切 `r ≥ 1`）**：
   - 定义有限指标集 `I : Finset α` 上映射 `f : α → β` 的 `r` 阶碰撞能量 `higherCollisionEnergy I f r`
     （纤维重数 `r` 次幂和），严格证明其对 `r = 2` 精确还原 `DoubleLayerZeroNoiseInjectivity.collisionEnergy`，
     且对一切 `r ≥ 1` 与 `r` 重同值碰撞元组计数
     `#{t : Fin r → α | (∀ j, t j ∈ I) ∧ (∀ j, f (t j) = f (t ⟨0, ...⟩))}` 严格恒等；
   - **抽象零背景单射高阶能量主定理 (`collisionEnergy_eq_of_injOn_nonZero`)**：
     若 `f` 在 `{x ∈ (I : Set α) | f x ≠ 0}` 上单射，记零点个数 `i = (I.filter (fun x => f x = 0)).card`，
     则对一切 `r ≥ 1` 在 `ℕ` 与 `ℤ` 上零误差成立 `(E_r : ℤ) = (I.card : ℤ) + ((i : ℤ) ^ r - (i : ℤ))`；
   - **双层无权子区间奇幂和映射实例化 (`unweightedSubintervalPsi_higherCollisionEnergy_int_eq`)**：
     在二次剩余子群生成条件下，对一切 `r ≥ 1`，纯无权短子区间奇幂和映射 `unweightedSubintervalPsi`
     的 `r` 阶碰撞能量精确等于 `(m_p - 1) + (i(p) ^ r - i(p))`。

2. **有符号第一类 Stirling 数 `s(R, r)` 与全阶纯碰撞二项矩精确重构定理（§2，定理 26.5(2)）**：
   - 在 `ℤ` 上递归定义有符号第一类 Stirling 数 `signedStirling1 : ℕ → ℕ → ℤ`；
   - 严格证明下降阶乘展开恒等式 `fallingFactorial_eq_sum_signedStirling1`、
     `x = 1` 湮灭恒等式 `sum_signedStirling1_eq_zero`（`∀ R ≥ 2`）以及二项式下降阶乘桥接恒等式
     `factorial_mul_choose_eq_fallingFactorial`；
   - **全阶纯碰撞二项矩主恒等式 (`factorial_mul_choose_eq_sum_signedStirling1_collisionSurplus`)**：
     在零背景单射下，对一切 `R ≥ 2`（完全消去一阶项 `i`）：
     `(R! : ℤ) * (Nat.choose i R : ℤ) = ∑ r ∈ Finset.Icc 2 R, s(R, r) * ((E_r : ℤ) - (I.card : ℤ))`；
   - 给出 `R = 2, 3, 4, 5` 的显式展开推论并实例化至双层无权子区间奇幂和映射；
   - **高维零和超平面加性特征卷积公式 (§2.5，定理 26.5(3) 式 3.6)**：
     证明 `zeroSumHyperplane_character_convolution_higherCollisionEnergy` 与剥离零频主项后的
     `higherCollisionEnergy_eq_zeroSumHyperplane_nonZero_convolution`。

3. **Bonferroni 交错夹逼不等式与 `RegularPrimeDensityConjecture` (`e^{-1/2}`) 无条件泊松矩归约大定理（§3）**：
   - 证明逐点帕斯卡交错伸缩恒等式 `∑_{R=0}^M (-1)^R C(m, R) = (-1)^M C(m - 1, M)`（`m ≥ 1`），
     导出奇偶截断逐点 Bonferroni 双向不等式；
   - 建立素数样本二项矩 `primeBinomialMoment R x` 对 `regularCount x / primeCounting x`（`x ≥ 2`）
     的全阶 Bonferroni 双向严格夹逼定理 `bonferroni_sandwich_regularRatio`；
   - **一阶矩 `< 1` 正下密度与无穷性定理 (`infinite_bernoulliRegularPrimes_of_firstMoment_lt_one`)**：
     若存在 `c < 1` 使最终 `primeBinomialMoment 1 x ≤ c`，则正则素数具有正下密度 `≥ 1 - c > 0`，
     无条件推出 `IndependentTargets.bernoulliRegularPrimes.Infinite`；
   - **通往 Siegel 密度猜想的无条件泊松二项矩归约主定理
     (`regularPrimeDensityConjecture_of_poissonBinomialMoments`)**：
     若对一切 `R ≥ 1` 有 `primeBinomialMoment R x → (1 / 2)^R / R!`，
     则 `IndependentTargets.RegularPrimeDensityConjecture` 无条件成立。
-/

open Finset Filter Topology
open IndependentTargets DoubleLayerZeroNoiseInjectivity

namespace HigherMomentsAndSiegelReduction

/-! ## 1. 任意阶碰撞能量、元组计数恒等式与零背景单射高阶能量主公式 -/

/-- 映射 `f` 在有限指标集 `I` 上落入目标值 `v` 的纤维：`{x ∈ I | f x = v}`。 -/
def fiberOn {α β : Type*} [DecidableEq β] (I : Finset α) (f : α → β) (v : β) : Finset α :=
  I.filter (fun x => f x = v)

/-- 映射 `f` 在有限指标集 `I` 上的 `r` 阶碰撞能量（纤维重数 `r` 次幂和）：
`E_r(I, f) = ∑_{v ∈ I.image f} #{x ∈ I : f x = v} ^ r`。 -/
def higherCollisionEnergy {α β : Type*} [DecidableEq β]
    (I : Finset α) (f : α → β) (r : ℕ) : ℕ :=
  ∑ v ∈ I.image f, ((I.filter (fun x => f x = v)).card) ^ r

/-- 在有限集 `I` 上逐点相等的两个映射具有完全相同的 `r` 阶碰撞能量。 -/
theorem higherCollisionEnergy_congr {α β : Type*} [DecidableEq β]
    {I : Finset α} {f g : α → β} (hfg : ∀ x ∈ I, f x = g x) (r : ℕ) :
    higherCollisionEnergy I f r = higherCollisionEnergy I g r := by
  unfold higherCollisionEnergy
  have himg : I.image f = I.image g := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hfg x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hfg x hx⟩
  rw [himg]
  apply Finset.sum_congr rfl
  intro v _
  congr 2
  apply Finset.filter_congr
  intro x hx
  rw [hfg x hx]

/-- 值域单射置换不变性（第 26 卷定理 26.5(3) 群对称性原理）：
对值域上的任意单射 `σ : β → γ`，复合 `σ ∘ f` 保持一切阶碰撞能量 `E_r` 不变。 -/
theorem higherCollisionEnergy_comp_of_injective {α β γ : Type*}
    [DecidableEq β] [DecidableEq γ]
    (I : Finset α) (f : α → β) {σ : β → γ} (hσ : Function.Injective σ) (r : ℕ) :
    higherCollisionEnergy I (σ ∘ f) r = higherCollisionEnergy I f r := by
  unfold higherCollisionEnergy
  rw [← Finset.image_image, Finset.sum_image (fun _ _ _ _ h => hσ h)]
  apply Finset.sum_congr rfl
  intro v _
  congr 2
  ext x
  simp only [Finset.mem_filter, Function.comp_apply, hσ.eq_iff]

/-- 一阶碰撞能量 `E₁(I, f)` 恒等于指标集基数 `I.card`。 -/
theorem higherCollisionEnergy_one {α β : Type*} [DecidableEq β]
    (I : Finset α) (f : α → β) :
    higherCollisionEnergy I f 1 = I.card := by
  unfold higherCollisionEnergy
  simp only [pow_one]
  exact (Finset.card_eq_sum_card_image f I).symm

/-- 二阶碰撞能量 `higherCollisionEnergy I f 2` 与第 13 模块的有序碰撞对计数
`DoubleLayerZeroNoiseInjectivity.collisionEnergy I f` 严格恒等。 -/
theorem higherCollisionEnergy_two_eq_collisionEnergy {α β : Type*} [DecidableEq β]
    (I : Finset α) (f : α → β) :
    higherCollisionEnergy I f 2 = DoubleLayerZeroNoiseInjectivity.collisionEnergy I f := by
  let _ : DecidableEq α := Classical.decEq α
  trans ((I ×ˢ I).filter (fun pair => f pair.1 = f pair.2)).card
  · unfold higherCollisionEnergy
    have hpart :
        (I ×ˢ I).filter (fun pair => f pair.1 = f pair.2) =
          (I.image f).biUnion (fun v =>
            (I.filter (fun x => f x = v)) ×ˢ (I.filter (fun x => f x = v))) := by
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx₁, hx₂⟩, heq⟩
        exact ⟨f x₁, ⟨x₁, hx₁, rfl⟩, ⟨hx₁, rfl⟩, ⟨hx₂, heq.symm⟩⟩
      · rintro ⟨v, _, ⟨hx₁, hfx₁⟩, ⟨hx₂, hfx₂⟩⟩
        exact ⟨⟨hx₁, hx₂⟩, hfx₁.trans hfx₂.symm⟩
    rw [hpart, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_product, sq]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pair hp₁ hp₂
      simp only [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.1.2.symm.trans hp₂.1.2)
  · unfold DoubleLayerZeroNoiseInjectivity.collisionEnergy
    congr 1
    ext pair
    simp only [Finset.mem_filter]

/-- 当 `r ≥ 1` 时，`r` 阶纤维重数幂和 `higherCollisionEnergy I f r` 与 `I^r`（`Fintype.piFinset`）中
所有分量函数值相等的 `r` 元组计数严格恒等。 -/
theorem higherCollisionEnergy_eq_card_piFinset_tuples {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (I : Finset α) (f : α → β) {r : ℕ} (hr : 1 ≤ r) :
    higherCollisionEnergy I f r =
      ((Fintype.piFinset (fun _ : Fin r => I)).filter
        (fun t : Fin r → α => ∀ j : Fin r, f (t j) = f (t ⟨0, hr⟩))).card := by
  unfold higherCollisionEnergy
  let j₀ : Fin r := ⟨0, hr⟩
  have hpart :
      (Fintype.piFinset (fun _ : Fin r => I)).filter
          (fun t : Fin r → α => ∀ j : Fin r, f (t j) = f (t j₀)) =
        (I.image f).biUnion (fun v =>
          Fintype.piFinset (fun _ : Fin r => I.filter (fun x => f x = v))) := by
    ext t
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨htI, hteq⟩
      exact ⟨f (t j₀), ⟨t j₀, htI j₀, rfl⟩, fun j => ⟨htI j, hteq j⟩⟩
    · rintro ⟨v, _, htv⟩
      exact ⟨fun j => (htv j).1, fun j => (htv j).2.trans (htv j₀).2.symm⟩
  rw [hpart, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro v _
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Fintype.mem_piFinset] at ht₁ ht₂
    have hv₁ : f (t j₀) = v₁ := (Finset.mem_filter.mp (ht₁ j₀)).2
    have hv₂ : f (t j₀) = v₂ := (Finset.mem_filter.mp (ht₂ j₀)).2
    exact hne (hv₁.symm.trans hv₂)

/-- 当 `α` 为 `Fintype` 且 `r ≥ 1` 时，`higherCollisionEnergy I f r` 与全空间元组计数
`#{t : Fin r → α | (∀ j, t j ∈ I) ∧ (∀ j, f (t j) = f (t ⟨0, hr⟩))}` 严格恒等。 -/
theorem higherCollisionEnergy_eq_card_univ_tuples {α β : Type*}
    [Fintype α] [DecidableEq α] [DecidableEq β]
    (I : Finset α) (f : α → β) {r : ℕ} (hr : 1 ≤ r) :
    higherCollisionEnergy I f r =
      ((Finset.univ : Finset (Fin r → α)).filter
        (fun t : Fin r → α =>
          (∀ j : Fin r, t j ∈ I) ∧ (∀ j : Fin r, f (t j) = f (t ⟨0, hr⟩)))).card := by
  rw [higherCollisionEnergy_eq_card_piFinset_tuples I f hr]
  congr 1
  ext t
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and]

/-- **抽象零背景单射高阶碰撞能量主定理（`ℕ` 多等价形式打包版）**：
若 `f : α → β` 在非零支撑 `{x ∈ (I : Set α) | f x ≠ 0}` 上单射，记零点个数
`i = (I.filter (fun x => f x = 0)).card`，则对一切 `r ≥ 1` 在 `ℕ` 上零误差同时成立：
1. `E_r = (I.card - i) + i ^ r`；
2. `E_r + i = I.card + i ^ r`；
3. `E_r = I.card + (i ^ r - i)`。 -/
theorem higherCollisionEnergy_eq_of_injOn_nonZero_nat {α β : Type*}
    [DecidableEq β] [Zero β]
    (I : Finset α) (f : α → β)
    (hinj : Set.InjOn f {x ∈ (I : Set α) | f x ≠ 0})
    {r : ℕ} (hr : 1 ≤ r) :
    let i := (I.filter (fun x => f x = 0)).card
    higherCollisionEnergy I f r = (I.card - i) + i ^ r ∧
      higherCollisionEnergy I f r + i = I.card + i ^ r ∧
      higherCollisionEnergy I f r = I.card + (i ^ r - i) := by
  dsimp only
  let i := (I.filter (fun x => f x = 0)).card
  have hi_le_card : i ≤ I.card := Finset.card_filter_le I (fun x => f x = 0)
  have hcard_one_of_ne_zero :
      ∀ v ∈ I.image f, v ≠ 0 → (I.filter (fun x => f x = v)).card = 1 := by
    intro v hv hv0
    rcases Finset.mem_image.mp hv with ⟨x₀, hx₀, rfl⟩
    rw [Finset.card_eq_one]
    refine ⟨x₀, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hfx⟩
      have hx_mem : x ∈ {y ∈ (I : Set α) | f y ≠ 0} := ⟨hx, by rw [hfx]; exact hv0⟩
      have hx₀_mem : x₀ ∈ {y ∈ (I : Set α) | f y ≠ 0} := ⟨hx₀, hv0⟩
      exact hinj hx_mem hx₀_mem hfx
    · rintro rfl
      exact ⟨hx₀, rfl⟩
  have hsplit_r :
      higherCollisionEnergy I f r =
        (∑ v ∈ (I.image f).filter (fun v => v = 0),
          ((I.filter (fun x => f x = v)).card) ^ r) +
        (∑ v ∈ (I.image f).filter (fun v => ¬ v = 0),
          ((I.filter (fun x => f x = v)).card) ^ r) := by
    unfold higherCollisionEnergy
    exact (Finset.sum_filter_add_sum_filter_not (I.image f) (fun v => v = 0)
      (fun v => ((I.filter (fun x => f x = v)).card) ^ r)).symm
  have hsplit_1 :
      I.card =
        (∑ v ∈ (I.image f).filter (fun v => v = 0),
          (I.filter (fun x => f x = v)).card) +
        (∑ v ∈ (I.image f).filter (fun v => ¬ v = 0),
          (I.filter (fun x => f x = v)).card) := by
    rw [← higherCollisionEnergy_one I f]
    unfold higherCollisionEnergy
    simp only [pow_one]
    exact (Finset.sum_filter_add_sum_filter_not (I.image f) (fun v => v = 0)
      (fun v => (I.filter (fun x => f x = v)).card)).symm
  have hnonZero_eq :
      (∑ v ∈ (I.image f).filter (fun v => ¬ v = 0),
        ((I.filter (fun x => f x = v)).card) ^ r) =
      (∑ v ∈ (I.image f).filter (fun v => ¬ v = 0),
        (I.filter (fun x => f x = v)).card) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_filter] at hv
    have hc1 := hcard_one_of_ne_zero v hv.1 hv.2
    rw [hc1, one_pow]
  have hzero_sums :
      (∑ v ∈ (I.image f).filter (fun v => v = 0),
        ((I.filter (fun x => f x = v)).card) ^ r) = i ^ r ∧
      (∑ v ∈ (I.image f).filter (fun v => v = 0),
        (I.filter (fun x => f x = v)).card) = i := by
    by_cases h0 : (0 : β) ∈ I.image f
    · have hfilt_eq : (I.image f).filter (fun v => v = 0) = {0} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ h0, h⟩⟩
      rw [hfilt_eq, Finset.sum_singleton, Finset.sum_singleton]
      exact ⟨rfl, rfl⟩
    · have hfilt_empty : (I.image f).filter (fun v => v = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hv0
        exact h0 (hv0 ▸ hv)
      have hi_zero : i = 0 := by
        dsimp only [i]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hfx0
        exact h0 (Finset.mem_image.mpr ⟨x, hx, hfx0⟩)
      rw [hfilt_empty, Finset.sum_empty, Finset.sum_empty, hi_zero,
        zero_pow (by omega : r ≠ 0)]
      exact ⟨rfl, rfl⟩
  have hEr_first : higherCollisionEnergy I f r = (I.card - i) + i ^ r := by
    rw [hsplit_r, hnonZero_eq, hzero_sums.1]
    rw [hzero_sums.2] at hsplit_1
    omega
  have hi_le_pow : i ≤ i ^ r := by
    cases i with
    | zero => simp
    | succ m =>
        calc
          m + 1 = (m + 1) ^ 1 := (pow_one (m + 1)).symm
          _ ≤ (m + 1) ^ r := Nat.pow_le_pow_right (by omega) hr
  dsimp only [i] at hi_le_card hEr_first hi_le_pow
  refine ⟨hEr_first, ?_, ?_⟩
  · omega
  · omega

/-- **抽象零背景单射高阶碰撞能量主定理（`ℤ` 形式 `collisionEnergy_eq_of_injOn_nonZero`）**：
若 `f` 在 `{x ∈ (I : Set α) | f x ≠ 0}` 上单射，记 `i = (I.filter (fun x => f x = 0)).card`，
则对一切 `r ≥ 1` 恒成立：
`(higherCollisionEnergy I f r : ℤ) = (I.card : ℤ) + ((i : ℤ) ^ r - (i : ℤ))`。 -/
theorem collisionEnergy_eq_of_injOn_nonZero {α β : Type*}
    [DecidableEq β] [Zero β]
    (I : Finset α) (f : α → β)
    (hinj : Set.InjOn f {x ∈ (I : Set α) | f x ≠ 0})
    {r : ℕ} (hr : 1 ≤ r) :
    let i := (I.filter (fun x => f x = 0)).card
    (higherCollisionEnergy I f r : ℤ) = (I.card : ℤ) + ((i : ℤ) ^ r - (i : ℤ)) := by
  dsimp only
  have h := (higherCollisionEnergy_eq_of_injOn_nonZero_nat I f hinj hr).2.1
  have hz :
      ((higherCollisionEnergy I f r + (I.filter (fun x => f x = 0)).card : ℕ) : ℤ) =
        ((I.card + ((I.filter (fun x => f x = 0)).card) ^ r : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at hz
  linarith

/-- 当零点个数 `i ≤ 1`（对应 `i = 0` 正则与 `i = 1` 单重不规则）时，一切 `r ≥ 1` 阶碰撞能量恒等于 `I.card`，
严格证明无标架碰撞序列 `{E_r}_{r ≥ 1}` 无法区分 `i = 0` 与 `i = 1`（定理 26.5(3)）。 -/
theorem higherCollisionEnergy_eq_card_of_zeroCount_le_one {α β : Type*}
    [DecidableEq β] [Zero β]
    (I : Finset α) (f : α → β)
    (hinj : Set.InjOn f {x ∈ (I : Set α) | f x ≠ 0})
    (hle : (I.filter (fun x => f x = 0)).card ≤ 1)
    {r : ℕ} (hr : 1 ≤ r) :
    higherCollisionEnergy I f r = I.card := by
  have h := (higherCollisionEnergy_eq_of_injOn_nonZero_nat I f hinj hr).2.2
  have hpow : ((I.filter (fun x => f x = 0)).card) ^ r = (I.filter (fun x => f x = 0)).card := by
    interval_cases (I.filter (fun x => f x = 0)).card
    · exact zero_pow (by omega)
    · exact one_pow r
  rw [h, hpow, Nat.sub_self, add_zero]

open Classical in
/-- 实例化至第 13 模块抽象双层映射 `doubleLayerPsi`：在最小分离条件 `IsSeparatingBaseFamily` 下，
对一切 `r ≥ 1`，`doubleLayerPsi` 的 `r` 阶碰撞能量精确等于 `I.card + (i ^ r - i)`（`ℕ` 与 `ℤ` 双版本）。 -/
theorem doubleLayerPsi_higherCollisionEnergy_eq {p : ℕ} [Fact p.Prime] {ι L : Type*}
    {I : Finset ι} {oddBase : L → ZMod p} {u : ι → ZMod p} {w : L → ι → ZMod p}
    (hsep : IsSeparatingBaseFamily I oddBase u w) (b : ι → ZMod p)
    {r : ℕ} (hr : 1 ≤ r) :
    let Ψ := doubleLayerPsi oddBase u w b
    let i := irregCountOn I b
    higherCollisionEnergy I Ψ r = I.card + (i ^ r - i) ∧
      (higherCollisionEnergy I Ψ r : ℤ) = (I.card : ℤ) + ((i : ℤ) ^ r - (i : ℤ)) := by
  dsimp only
  let Ψ := doubleLayerPsi oddBase u w b
  have hinj : Set.InjOn Ψ {k ∈ (I : Set ι) | Ψ k ≠ 0} := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hb₁ : b k₁ ≠ 0 :=
      fun hb0 => hk₁.2 ((psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₁.1).mpr hb0)
    have hb₂ : b k₂ ≠ 0 :=
      fun hb0 => hk₂.2 ((psi_eq_zero_iff_bernoulli_eq_zero hsep b hk₂.1).mpr hb0)
    exact psi_injOn_regular_indices hsep b ⟨hk₁.1, hb₁⟩ ⟨hk₂.1, hb₂⟩ heq
  have hzero_card : (I.filter (fun k => Ψ k = 0)).card = irregCountOn I b := by
    unfold irregCountOn
    congr 1
    apply Finset.filter_congr
    intro k hk
    exact psi_eq_zero_iff_bernoulli_eq_zero hsep b hk
  have hnat := (higherCollisionEnergy_eq_of_injOn_nonZero_nat I Ψ hinj hr).2.2
  have hint := collisionEnergy_eq_of_injOn_nonZero I Ψ hinj hr
  dsimp only at hint
  rw [hzero_card] at hnat hint
  exact ⟨hnat, hint⟩

open Classical in
/-- 双层无权短子区间奇幂和映射 `unweightedSubintervalPsi` 的非零支撑单射性与零点计数桥接引理。 -/
theorem unweightedSubintervalPsi_injOn_and_zeroCard {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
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
    Set.InjOn (unweightedSubintervalPsi p oddPrimes)
      {k ∈ (Finset.Ico 1 ((p - 1) / 2) : Set ℕ) |
        unweightedSubintervalPsi p oddPrimes k ≠ 0} ∧
    ((Finset.Ico 1 ((p - 1) / 2)).filter
      (fun k => unweightedSubintervalPsi p oddPrimes k = 0)).card = irregIndex p := by
  have hp : p.Prime := Fact.out
  have hmain := unweightedSubintervalPsi_zero_noise_main hp5 oddPrimes hodd hodd_ne hgen
  refine ⟨?_, ?_⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hnd₁ : ¬ (p : ℤ) ∣ (_root_.bernoulli (2 * k₁)).num :=
      fun hd => hk₁.2 ((hmain.1 k₁ hk₁.1).mpr hd)
    have hnd₂ : ¬ (p : ℤ) ∣ (_root_.bernoulli (2 * k₂)).num :=
      fun hd => hk₂.2 ((hmain.1 k₂ hk₂.1).mpr hd)
    exact hmain.2.1 ⟨hk₁.1, hnd₁⟩ ⟨hk₂.1, hnd₂⟩ heq
  · have hsep := isSeparatingBaseFamily_of_squares_generate hp5
      (fun l : {l : ℕ // l ∈ oddPrimes} => (l.1 : ZMod p)) hodd_ne hgen
    rw [← irregCountOn_bMod_eq_irregIndex hp hp5]
    unfold irregCountOn
    congr 1
    apply Finset.filter_congr
    intro k hk
    rw [unweightedSubintervalPsi_eq_doubleLayerPsi hp5 oddPrimes hodd hk]
    exact psi_eq_zero_iff_bernoulli_eq_zero hsep (bMod p) hk

open Classical in
/-- **定理 26.5(1)（双层无权子区间奇幂和映射的全阶零背景碰撞能量精确恒等式 `ℕ` 版）**：
设素数 `p ≥ 5`，奇素数底集 `oddPrimes` 满足 `∀ l ∈ oddPrimes, l.Prime ∧ 3 ≤ l ∧ l ≠ p`，
且 `{2^2} ∪ {l^2 : l ∈ oddPrimes}` 在 `(ZMod p)ˣ` 中生成二次剩余子群。
记 `I_p = Finset.Ico 1 ((p - 1) / 2)`（基数 `m_p - 1 = (p - 1) / 2 - 1`）与
`Ψ_p = unweightedSubintervalPsi p oddPrimes`，则对一切 `r ≥ 1` 零误差成立：
`higherCollisionEnergy I_p Ψ_p r = ((p - 1) / 2 - 1) + ((irregIndex p) ^ r - irregIndex p)`。 -/
theorem unweightedSubintervalPsi_higherCollisionEnergy_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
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
            (Units.mk0 (l.1 : ZMod p) (hodd_ne l)) ^ 2))))
    {r : ℕ} (hr : 1 ≤ r) :
    let I_p := Finset.Ico 1 ((p - 1) / 2)
    let Ψ_p := unweightedSubintervalPsi p oddPrimes
    higherCollisionEnergy I_p Ψ_p r =
      ((p - 1) / 2 - 1) + ((irregIndex p) ^ r - irregIndex p) := by
  dsimp only
  obtain ⟨hinj, hirreg⟩ :=
    unweightedSubintervalPsi_injOn_and_zeroCard hp5 oddPrimes hodd hodd_ne hgen
  have hnat := (higherCollisionEnergy_eq_of_injOn_nonZero_nat
    (Finset.Ico 1 ((p - 1) / 2)) (unweightedSubintervalPsi p oddPrimes) hinj hr).2.2
  rw [hirreg, Nat.card_Ico] at hnat
  exact hnat

open Classical in
/-- **定理 26.5(1)（双层无权子区间奇幂和映射的全阶零背景碰撞能量精确恒等式 `ℤ` 版）**：
在二次剩余子群生成条件下，对一切 `r ≥ 1`，在 `ℤ` 上精确成立：
`(E_r(Ψ_p) : ℤ) = (((p - 1) / 2 : ℕ) : ℤ) - 1 + ((irregIndex p : ℤ) ^ r - (irregIndex p : ℤ))`。 -/
theorem unweightedSubintervalPsi_higherCollisionEnergy_int_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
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
            (Units.mk0 (l.1 : ZMod p) (hodd_ne l)) ^ 2))))
    {r : ℕ} (hr : 1 ≤ r) :
    let I_p := Finset.Ico 1 ((p - 1) / 2)
    let Ψ_p := unweightedSubintervalPsi p oddPrimes
    (higherCollisionEnergy I_p Ψ_p r : ℤ) =
      (((p - 1) / 2 : ℕ) : ℤ) - 1 + ((irregIndex p : ℤ) ^ r - (irregIndex p : ℤ)) := by
  dsimp only
  obtain ⟨hinj, hirreg⟩ :=
    unweightedSubintervalPsi_injOn_and_zeroCard hp5 oddPrimes hodd hodd_ne hgen
  have hint := collisionEnergy_eq_of_injOn_nonZero
    (Finset.Ico 1 ((p - 1) / 2)) (unweightedSubintervalPsi p oddPrimes) hinj hr
  dsimp only at hint
  rw [hirreg, Nat.card_Ico] at hint
  have hmp : 1 ≤ (p - 1) / 2 := by omega
  rw [Nat.cast_sub hmp, Nat.cast_one] at hint
  exact hint

/-! ## 2. 有符号第一类 Stirling 数 `s(R, r)` 与全阶纯碰撞二项矩精确重构定理（定理 26.5(2)） -/

/-- 有符号第一类 Stirling 数 `s(R, r) ∈ ℤ`，由下降阶乘递推关系
`(x - R) * (x)_R = (x)_{R+1}` 递归定义：
- `s(0, 0) = 1`，`s(0, r + 1) = 0`，`s(R + 1, 0) = 0`；
- `s(R + 1, r + 1) = s(R, r) - R * s(R, r + 1)`。 -/
def signedStirling1 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | R + 1, r + 1 => signedStirling1 R r - (R : ℤ) * signedStirling1 R (r + 1)

@[simp]
theorem signedStirling1_zero_zero : signedStirling1 0 0 = 1 := rfl

@[simp]
theorem signedStirling1_zero_succ (r : ℕ) : signedStirling1 0 (r + 1) = 0 := rfl

@[simp]
theorem signedStirling1_succ_zero (R : ℕ) : signedStirling1 (R + 1) 0 = 0 := rfl

@[simp]
theorem signedStirling1_succ_succ (R r : ℕ) :
    signedStirling1 (R + 1) (r + 1) =
      signedStirling1 R r - (R : ℤ) * signedStirling1 R (r + 1) := rfl

theorem signedStirling1_zero_right_of_pos {R : ℕ} (hR : 1 ≤ R) :
    signedStirling1 R 0 = 0 := by
  cases R with
  | zero => omega
  | succ R => rfl

theorem mul_signedStirling1_zero (R : ℕ) :
    (R : ℤ) * signedStirling1 R 0 = 0 := by
  cases R with
  | zero => simp
  | succ R => simp

/-- 当 `r > R` 时，`signedStirling1 R r = 0`。 -/
theorem signedStirling1_eq_zero_of_gt {R r : ℕ} (h : R < r) :
    signedStirling1 R r = 0 := by
  induction R generalizing r with
  | zero =>
      cases r with
      | zero => omega
      | succ r => rfl
  | succ R ih =>
      cases r with
      | zero => rfl
      | succ r =>
          rw [signedStirling1_succ_succ, ih (by omega), ih (by omega)]
          ring

/-- 对角线恒为 `1`：`signedStirling1 R R = 1`。 -/
@[simp]
theorem signedStirling1_self (R : ℕ) : signedStirling1 R R = 1 := by
  induction R with
  | zero => rfl
  | succ R ih =>
      rw [signedStirling1_succ_succ, ih, signedStirling1_eq_zero_of_gt (Nat.lt_succ_self R)]
      ring

/-- **下降阶乘展开恒等式 (`fallingFactorial_eq_sum_signedStirling1`)**：
对一切 `R : ℕ` 与 `x : ℤ`，
`∏_{j=0}^{R-1} (x - j) = ∑_{r=0}^R signedStirling1 R r * x ^ r`。 -/
theorem fallingFactorial_eq_sum_signedStirling1 (R : ℕ) (x : ℤ) :
    (∏ j ∈ Finset.range R, (x - (j : ℤ))) =
      ∑ r ∈ Finset.range (R + 1), signedStirling1 R r * x ^ r := by
  induction R with
  | zero =>
      simp
  | succ R ih =>
      rw [Finset.prod_range_succ, ih, sub_eq_add_neg, mul_add,
        Finset.sum_mul, Finset.sum_mul]
      have hterm1 :
          (∑ r ∈ Finset.range (R + 1), signedStirling1 R r * x ^ r * x) =
            ∑ r ∈ Finset.range (R + 1), signedStirling1 R r * x ^ (r + 1) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [mul_assoc, ← pow_succ]
      have hterm2 :
          (∑ r ∈ Finset.range (R + 1), signedStirling1 R r * x ^ r * (-(R : ℤ))) =
            ∑ r ∈ Finset.range (R + 1),
              (-((R : ℤ) * signedStirling1 R (r + 1))) * x ^ (r + 1) := by
        have htop :
            (∑ r ∈ Finset.range (R + 2),
                (-((R : ℤ) * signedStirling1 R r)) * x ^ r) =
              ∑ r ∈ Finset.range (R + 1),
                signedStirling1 R r * x ^ r * (-(R : ℤ)) := by
          rw [Finset.sum_range_succ,
            signedStirling1_eq_zero_of_gt (Nat.lt_succ_self R)]
          simp only [mul_zero, neg_zero, zero_mul, add_zero]
          apply Finset.sum_congr rfl
          intro r _
          ring
        have hbot :
            (∑ r ∈ Finset.range (R + 2),
                (-((R : ℤ) * signedStirling1 R r)) * x ^ r) =
              ∑ r ∈ Finset.range (R + 1),
                (-((R : ℤ) * signedStirling1 R (r + 1))) * x ^ (r + 1) := by
          rw [Finset.sum_range_succ']
          rw [mul_signedStirling1_zero R]
          simp
        exact htop.symm.trans hbot
      rw [hterm1, hterm2, ← Finset.sum_add_distrib]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [signedStirling1_succ_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro r _
      rw [signedStirling1_succ_succ]
      ring

/-- **`x = 1` 湮灭恒等式 (`sum_signedStirling1_eq_zero`)**：
对一切 `R ≥ 2`，`∑_{r=1}^R signedStirling1 R r = 0`。 -/
theorem sum_signedStirling1_eq_zero {R : ℕ} (hR : 2 ≤ R) :
    (∑ r ∈ Finset.Icc 1 R, signedStirling1 R r) = 0 := by
  have h1 := fallingFactorial_eq_sum_signedStirling1 R 1
  have hprod0 : (∏ j ∈ Finset.range R, ((1 : ℤ) - (j : ℤ))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < R)) ?_
    norm_num
  rw [hprod0] at h1
  have hrange_split : Finset.range (R + 1) = insert 0 (Finset.Icc 1 R) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 R := by
    simp
  rw [hrange_split, Finset.sum_insert h0_not_mem,
    signedStirling1_zero_right_of_pos (by omega), zero_mul, zero_add] at h1
  simpa using h1.symm

/-- 由 `x = 1` 湮灭恒等式直接导出一阶系数消除公式：
对一切 `R ≥ 2`，`signedStirling1 R 1 = - ∑_{r=2}^R signedStirling1 R r`。 -/
theorem signedStirling1_one_eq_neg_sum_Icc_two {R : ℕ} (hR : 2 ≤ R) :
    signedStirling1 R 1 = - ∑ r ∈ Finset.Icc 2 R, signedStirling1 R r := by
  have hsum := sum_signedStirling1_eq_zero hR
  have hsplit : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 R := by
    simp
  rw [hsplit, Finset.sum_insert h1_not_mem] at hsum
  linarith

/-- 消去一阶线性项 `x` 的下降阶乘展开恒等式：
对一切 `R ≥ 2` 与 `x : ℤ`，
`∏_{j=0}^{R-1} (x - j) = ∑_{r=2}^R signedStirling1 R r * (x ^ r - x)`。 -/
theorem fallingFactorial_eq_sum_signedStirling1_pow_sub {R : ℕ} (hR : 2 ≤ R) (x : ℤ) :
    (∏ j ∈ Finset.range R, (x - (j : ℤ))) =
      ∑ r ∈ Finset.Icc 2 R, signedStirling1 R r * (x ^ r - x) := by
  rw [fallingFactorial_eq_sum_signedStirling1 R x]
  have hrange : Finset.range (R + 1) = insert 0 (insert 1 (Finset.Icc 2 R)) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 R) := by simp
  have h1 : (1 : ℕ) ∉ Finset.Icc 2 R := by simp
  rw [hrange, Finset.sum_insert h0, Finset.sum_insert h1,
    signedStirling1_zero_right_of_pos (by omega), zero_mul, zero_add, pow_one,
    signedStirling1_one_eq_neg_sum_Icc_two hR, neg_mul, Finset.sum_mul,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- 二项式系数吸收恒等式：`(R + 1) * Nat.choose (m + 1) (R + 1) = (m + 1) * Nat.choose m R`。 -/
theorem succ_mul_choose_succ_eq (m R : ℕ) :
    (R + 1) * Nat.choose (m + 1) (R + 1) = (m + 1) * Nat.choose m R := by
  induction m generalizing R with
  | zero =>
      cases R with
      | zero => simp
      | succ k =>
          rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1),
            Nat.choose_zero_succ, mul_zero, mul_zero]
  | succ m ih =>
      cases R with
      | zero =>
          simp [Nat.choose_one_right]
      | succ k =>
          rw [Nat.choose_succ_succ (m + 1) (k + 1)]
          have h1 := ih k
          have h2 := ih (k + 1)
          have hpas := Nat.choose_succ_succ m k
          calc
            (k + 2) * (Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 2))
                = (k + 1) * Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 1) +
                    (k + 2) * Nat.choose (m + 1) (k + 2) := by ring
            _ = (m + 1) * Nat.choose m k + Nat.choose (m + 1) (k + 1) +
                  (m + 1) * Nat.choose m (k + 1) := by rw [h1, h2]
            _ = (m + 1) * (Nat.choose m k + Nat.choose m (k + 1)) +
                  Nat.choose (m + 1) (k + 1) := by ring
            _ = (m + 1) * Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 1) := by
                  rw [← hpas]
            _ = (m + 2) * Nat.choose (m + 1) (k + 1) := by ring

/-- **自然数二项式系数与整数下降阶乘的连接恒等式
(`factorial_mul_choose_eq_fallingFactorial`)**：
对一切 `i R : ℕ`，`(R.factorial : ℤ) * (Nat.choose i R : ℤ) = ∏_{j=0}^{R-1} ((i : ℤ) - j)`。 -/
theorem factorial_mul_choose_eq_fallingFactorial (i R : ℕ) :
    (R.factorial : ℤ) * (Nat.choose i R : ℤ) =
      ∏ j ∈ Finset.range R, ((i : ℤ) - (j : ℤ)) := by
  induction R generalizing i with
  | zero =>
      simp
  | succ R ih =>
      cases i with
      | zero =>
          simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
          symm
          refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ R)) ?_
          simp
      | succ m =>
          have habs :
              (((R + 1) * Nat.choose (m + 1) (R + 1) : ℕ) : ℤ) =
                (((m + 1) * Nat.choose m R : ℕ) : ℤ) := by
            exact_mod_cast succ_mul_choose_succ_eq m R
          push_cast at habs
          calc
            ((R + 1).factorial : ℤ) * (Nat.choose (m + 1) (R + 1) : ℤ)
                = (R.factorial : ℤ) * (((R + 1 : ℕ) : ℤ) * (Nat.choose (m + 1) (R + 1) : ℤ)) := by
                    rw [Nat.factorial_succ]
                    push_cast
                    ring
            _ = ((m + 1 : ℕ) : ℤ) * ((R.factorial : ℤ) * (Nat.choose m R : ℤ)) := by
                  push_cast
                  linear_combination (R.factorial : ℤ) * habs
            _ = ((m + 1 : ℕ) : ℤ) * ∏ j ∈ Finset.range R, ((m : ℤ) - (j : ℤ)) := by
                  rw [ih m]
            _ = ∏ j ∈ Finset.range (R + 1), (((m + 1 : ℕ) : ℤ) - (j : ℤ)) := by
                  rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
                  congr 1
                  apply Finset.prod_congr rfl
                  intro j _
                  push_cast
                  ring

/-- **全阶纯碰撞二项矩精确重构主恒等式
(`factorial_mul_choose_eq_sum_signedStirling1_collisionSurplus`)**：
在零背景单射 `Set.InjOn f {x ∈ (I : Set α) | f x ≠ 0}` 下，记零点个数
`i = (I.filter (fun x => f x = 0)).card`，则对**一切 `R ≥ 2`**（完全不含一阶项 `i`）：
`(R! : ℤ) * (Nat.choose i R : ℤ) =
  ∑_{r=2}^R signedStirling1 R r * ((higherCollisionEnergy I f r : ℤ) - (I.card : ℤ))`！ -/
theorem factorial_mul_choose_eq_sum_signedStirling1_collisionSurplus
    {α β : Type*} [DecidableEq β] [Zero β]
    (I : Finset α) (f : α → β)
    (hinj : Set.InjOn f {x ∈ (I : Set α) | f x ≠ 0})
    {R : ℕ} (hR : 2 ≤ R) :
    let i := (I.filter (fun x => f x = 0)).card
    (R.factorial : ℤ) * (Nat.choose i R : ℤ) =
      ∑ r ∈ Finset.Icc 2 R,
        signedStirling1 R r *
          ((higherCollisionEnergy I f r : ℤ) - (I.card : ℤ)) := by
  dsimp only
  let i := (I.filter (fun x => f x = 0)).card
  rw [factorial_mul_choose_eq_fallingFactorial i R,
    fallingFactorial_eq_sum_signedStirling1_pow_sub hR (i : ℤ)]
  apply Finset.sum_congr rfl
  intro r hr_mem
  have hr1 : 1 ≤ r := by
    have := (Finset.mem_Icc.mp hr_mem).1
    omega
  have hEr := collisionEnergy_eq_of_injOn_nonZero I f hinj hr1
  dsimp only at hEr
  have hsurplus : (i : ℤ) ^ r - (i : ℤ) = (higherCollisionEnergy I f r : ℤ) - (I.card : ℤ) := by
    linarith
  rw [hsurplus]

/-- 全阶纯碰撞二项矩主恒等式的 `ℝ` 归一化形式（第 26 卷式 3.4）：
`(Nat.choose i R : ℝ) = (1 / R!) * ∑_{r=2}^R s(R, r) * (E_r - |I|)`。 -/
theorem choose_eq_inv_factorial_mul_sum_signedStirling1_collisionSurplus_real
    {α β : Type*} [DecidableEq β] [Zero β]
    (I : Finset α) (f : α → β)
    (hinj : Set.InjOn f {x ∈ (I : Set α) | f x ≠ 0})
    {R : ℕ} (hR : 2 ≤ R) :
    let i := (I.filter (fun x => f x = 0)).card
    (Nat.choose i R : ℝ) =
      (1 / (R.factorial : ℝ)) *
        ∑ r ∈ Finset.Icc 2 R,
          (signedStirling1 R r : ℝ) *
            ((higherCollisionEnergy I f r : ℝ) - (I.card : ℝ)) := by
  dsimp only
  have hz := congrArg (Int.cast : ℤ → ℝ)
    (factorial_mul_choose_eq_sum_signedStirling1_collisionSurplus I f hinj hR)
  push_cast at hz
  have hfac_ne : (R.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R)
  apply mul_left_cancel₀ hfac_ne
  rw [hz]
  field_simp [hfac_ne]

/-- `R = 2` 显式二项矩展开推论（系数 `-1, 1`）：
`2 * C(i, 2) = -|I| + E₂ = E₂ - |I|`。 -/
theorem two_mul_choose_two_eq_collisionSurplus
    {α β : Type*} [DecidableEq β] [Zero β]
    (I : Finset α) (f : α → β)
    (hinj : Set.InjOn f {x ∈ (I : Set α) | f x ≠ 0}) :
    let i := (I.filter (fun x => f x = 0)).card
    2 * (Nat.choose i 2 : ℤ) =
      -(I.card : ℤ) + (higherCollisionEnergy I f 2 : ℤ) := by
  dsimp only
  have h := factorial_mul_choose_eq_sum_signedStirling1_collisionSurplus I f hinj
    (by decide : 2 ≤ 2)
  dsimp only at h
  have hIcc : Finset.Icc 2 2 = {2} := by decide
  rw [hIcc, Finset.sum_singleton] at h
  have hs2 : signedStirling1 2 2 = 1 := rfl
  have hf2 : (Nat.factorial 2 : ℤ) = 2 := rfl
  rw [hs2, hf2] at h
  linarith

/-- `R = 3` 显式二项矩展开推论（系数 `2, -3, 1`）：
`6 * C(i, 3) = 2 * |I| - 3 * E₂ + E₃`。 -/
theorem six_mul_choose_three_eq_collisionSurplus
    {α β : Type*} [DecidableEq β] [Zero β]
    (I : Finset α) (f : α → β)
    (hinj : Set.InjOn f {x ∈ (I : Set α) | f x ≠ 0}) :
    let i := (I.filter (fun x => f x = 0)).card
    6 * (Nat.choose i 3 : ℤ) =
      2 * (I.card : ℤ) - 3 * (higherCollisionEnergy I f 2 : ℤ) +
        (higherCollisionEnergy I f 3 : ℤ) := by
  dsimp only
  have h := factorial_mul_choose_eq_sum_signedStirling1_collisionSurplus I f hinj
    (by decide : 2 ≤ 3)
  dsimp only at h
  have hIcc : Finset.Icc 2 3 = insert 2 {3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have hs32 : signedStirling1 3 2 = -3 := rfl
  have hs33 : signedStirling1 3 3 = 1 := rfl
  have hf3 : (Nat.factorial 3 : ℤ) = 6 := rfl
  rw [hs32, hs33, hf3] at h
  linarith

/-- `R = 4` 显式二项矩展开推论（系数 `-6, 11, -6, 1`）：
`24 * C(i, 4) = -6 * |I| + 11 * E₂ - 6 * E₃ + E₄`。 -/
theorem twentyFour_mul_choose_four_eq_collisionSurplus
    {α β : Type*} [DecidableEq β] [Zero β]
    (I : Finset α) (f : α → β)
    (hinj : Set.InjOn f {x ∈ (I : Set α) | f x ≠ 0}) :
    let i := (I.filter (fun x => f x = 0)).card
    24 * (Nat.choose i 4 : ℤ) =
      -6 * (I.card : ℤ) + 11 * (higherCollisionEnergy I f 2 : ℤ) -
        6 * (higherCollisionEnergy I f 3 : ℤ) + (higherCollisionEnergy I f 4 : ℤ) := by
  dsimp only
  have h := factorial_mul_choose_eq_sum_signedStirling1_collisionSurplus I f hinj
    (by decide : 2 ≤ 4)
  dsimp only at h
  have hIcc : Finset.Icc 2 4 = insert 2 (insert 3 {4}) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  have hs42 : signedStirling1 4 2 = 11 := rfl
  have hs43 : signedStirling1 4 3 = -6 := rfl
  have hs44 : signedStirling1 4 4 = 1 := rfl
  have hf4 : (Nat.factorial 4 : ℤ) = 24 := rfl
  rw [hs42, hs43, hs44, hf4] at h
  linarith

/-- `R = 5` 显式二项矩展开推论（系数 `24, -50, 35, -10, 1`）：
`120 * C(i, 5) = 24 * |I| - 50 * E₂ + 35 * E₃ - 10 * E₄ + E₅`。 -/
theorem oneHundredTwenty_mul_choose_five_eq_collisionSurplus
    {α β : Type*} [DecidableEq β] [Zero β]
    (I : Finset α) (f : α → β)
    (hinj : Set.InjOn f {x ∈ (I : Set α) | f x ≠ 0}) :
    let i := (I.filter (fun x => f x = 0)).card
    120 * (Nat.choose i 5 : ℤ) =
      24 * (I.card : ℤ) - 50 * (higherCollisionEnergy I f 2 : ℤ) +
        35 * (higherCollisionEnergy I f 3 : ℤ) -
        10 * (higherCollisionEnergy I f 4 : ℤ) + (higherCollisionEnergy I f 5 : ℤ) := by
  dsimp only
  have h := factorial_mul_choose_eq_sum_signedStirling1_collisionSurplus I f hinj
    (by decide : 2 ≤ 5)
  dsimp only at h
  have hIcc : Finset.Icc 2 5 = insert 2 (insert 3 (insert 4 {5})) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have hs52 : signedStirling1 5 2 = -50 := rfl
  have hs53 : signedStirling1 5 3 = 35 := rfl
  have hs54 : signedStirling1 5 4 = -10 := rfl
  have hs55 : signedStirling1 5 5 = 1 := rfl
  have hf5 : (Nat.factorial 5 : ℤ) = 120 := rfl
  rw [hs52, hs53, hs54, hs55, hf5] at h
  linarith

open Classical in
/-- **定理 26.5(2) 算术主定理 (`unweightedSubintervalPsi_factorial_mul_choose_irregIndex`)**：
在二次剩余子群生成条件下，对一切 `R ≥ 2`，素数 `p ≥ 5` 的不规则指数二项矩 `C(i(p), R)`
由纯无权双层短子区间奇幂和映射 `Ψ_p = unweightedSubintervalPsi p oddPrimes` 的 `2 ≤ r ≤ R` 阶碰撞能量
唯一零误差重构（完全不含一阶项 `i(p)`）：
`(R! : ℤ) * (C(i(p), R) : ℤ) = ∑_{r=2}^R s(R, r) * ((E_r(Ψ_p) : ℤ) - (m_p - 1))`！ -/
theorem unweightedSubintervalPsi_factorial_mul_choose_irregIndex
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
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
            (Units.mk0 (l.1 : ZMod p) (hodd_ne l)) ^ 2))))
    {R : ℕ} (hR : 2 ≤ R) :
    let I_p := Finset.Ico 1 ((p - 1) / 2)
    let Ψ_p := unweightedSubintervalPsi p oddPrimes
    (R.factorial : ℤ) * (Nat.choose (irregIndex p) R : ℤ) =
      ∑ r ∈ Finset.Icc 2 R,
        signedStirling1 R r *
          ((higherCollisionEnergy I_p Ψ_p r : ℤ) - (((p - 1) / 2 - 1 : ℕ) : ℤ)) := by
  dsimp only
  rw [factorial_mul_choose_eq_fallingFactorial (irregIndex p) R,
    fallingFactorial_eq_sum_signedStirling1_pow_sub hR (irregIndex p : ℤ)]
  apply Finset.sum_congr rfl
  intro r hr_mem
  have hr1 : 1 ≤ r := by
    have := (Finset.mem_Icc.mp hr_mem).1
    omega
  have hEr := unweightedSubintervalPsi_higherCollisionEnergy_int_eq
    hp5 oddPrimes hodd hodd_ne hgen hr1
  dsimp only at hEr
  have hmp : 1 ≤ (p - 1) / 2 := by omega
  rw [Nat.cast_sub hmp, Nat.cast_one]
  have hsurplus :
      (irregIndex p : ℤ) ^ r - (irregIndex p : ℤ) =
        (higherCollisionEnergy (Finset.Ico 1 ((p - 1) / 2))
          (unweightedSubintervalPsi p oddPrimes) r : ℤ) -
          ((((p - 1) / 2 : ℕ) : ℤ) - 1) := by
    linarith
  rw [hsurplus]

open Classical in
/-- **定理 26.5 式 (3.5)（双层无权子区间奇幂和映射的 `R = 2, 3, 4, 5` 二项矩显式重构定理）**：
在二次剩余子群生成条件下，记 `N_p = ((p - 1) / 2 - 1 : ℕ)` 与 `E_r = higherCollisionEnergy I_p Ψ_p r`，
同时零误差成立 `R = 2, 3, 4, 5` 四阶纯碰撞重构公式。 -/
theorem unweightedSubintervalPsi_binomialMoments_two_to_five
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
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
    let N_p : ℤ := (((p - 1) / 2 - 1 : ℕ) : ℤ)
    let E : ℕ → ℤ := fun r => (higherCollisionEnergy I_p Ψ_p r : ℤ)
    (2 * (Nat.choose (irregIndex p) 2 : ℤ) = -N_p + E 2) ∧
      (6 * (Nat.choose (irregIndex p) 3 : ℤ) = 2 * N_p - 3 * E 2 + E 3) ∧
      (24 * (Nat.choose (irregIndex p) 4 : ℤ) = -6 * N_p + 11 * E 2 - 6 * E 3 + E 4) ∧
      (120 * (Nat.choose (irregIndex p) 5 : ℤ) =
        24 * N_p - 50 * E 2 + 35 * E 3 - 10 * E 4 + E 5) := by
  dsimp only
  have hmain := unweightedSubintervalPsi_zero_noise_main hp5 oddPrimes hodd hodd_ne hgen
  let I_p := Finset.Ico 1 ((p - 1) / 2)
  let Ψ_p := unweightedSubintervalPsi p oddPrimes
  have hinj : Set.InjOn Ψ_p {k ∈ (I_p : Set ℕ) | Ψ_p k ≠ 0} := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hnd₁ : ¬ (p : ℤ) ∣ (_root_.bernoulli (2 * k₁)).num :=
      fun hd => hk₁.2 ((hmain.1 k₁ hk₁.1).mpr hd)
    have hnd₂ : ¬ (p : ℤ) ∣ (_root_.bernoulli (2 * k₂)).num :=
      fun hd => hk₂.2 ((hmain.1 k₂ hk₂.1).mpr hd)
    exact hmain.2.1 ⟨hk₁.1, hnd₁⟩ ⟨hk₂.1, hnd₂⟩ heq
  have hirreg : (I_p.filter (fun k => Ψ_p k = 0)).card = irregIndex p := by
    have hp : p.Prime := Fact.out
    have hsep := isSeparatingBaseFamily_of_squares_generate hp5
      (fun l : {l : ℕ // l ∈ oddPrimes} => (l.1 : ZMod p)) hodd_ne hgen
    rw [← irregCountOn_bMod_eq_irregIndex hp hp5]
    unfold irregCountOn
    congr 1
    apply Finset.filter_congr
    intro k hk
    dsimp only [Ψ_p]
    rw [unweightedSubintervalPsi_eq_doubleLayerPsi hp5 oddPrimes hodd hk]
    exact psi_eq_zero_iff_bernoulli_eq_zero hsep (bMod p) hk
  have hcard : I_p.card = (p - 1) / 2 - 1 := Nat.card_Ico 1 ((p - 1) / 2)
  have h2 := two_mul_choose_two_eq_collisionSurplus I_p Ψ_p hinj
  have h3 := six_mul_choose_three_eq_collisionSurplus I_p Ψ_p hinj
  have h4 := twentyFour_mul_choose_four_eq_collisionSurplus I_p Ψ_p hinj
  have h5 := oneHundredTwenty_mul_choose_five_eq_collisionSurplus I_p Ψ_p hinj
  dsimp only at h2 h3 h4 h5
  rw [hirreg, hcard] at h2 h3 h4 h5
  dsimp only [I_p, Ψ_p] at h2 h3 h4 h5
  exact ⟨h2, h3, h4, h5⟩

/-! ## 2.5 高维零和超平面加性特征卷积恒等式（第 26 卷定理 26.5(3) 式 3.6） -/

/-- `𝔽_p^κ` 上的 `(r + 1)` 重零和频率超平面：
`{ξ : Fin (r + 1) → (κ → ZMod p) | ∑_{j=0}^r ξ_j = 0}`。 -/
def zeroSumHyperplane (p : ℕ) [NeZero p] (κ : Type*) [Fintype κ] [DecidableEq κ] (r : ℕ) :
    Finset (Fin (r + 1) → (κ → ZMod p)) :=
  Finset.univ.filter (fun ξ => (∑ j : Fin (r + 1), ξ j) = 0)

/-- **定理 26.5(3) 高维零和超平面全频谱特征卷积恒等式
(`zeroSumHyperplane_character_convolution_higherCollisionEnergy`)**：
对任意有限维映射 `Φ : ι → (κ → ZMod p)` 与任意 `r : ℕ`（对应 `(r + 1)` 阶碰撞能量 `E_{r+1}`），
在零和频率超平面 `ξ₀ + ⋯ + ξ_r = 0` 上的特征和乘积恒等于 `p^(r * |κ|) * E_{r+1}(I, Φ)`。 -/
theorem zeroSumHyperplane_character_convolution_higherCollisionEnergy
    {p : ℕ} [Fact p.Prime] {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (I : Finset ι) (Φ : ι → (κ → ZMod p)) (r : ℕ) :
    (∑ ξ ∈ zeroSumHyperplane p κ r,
        ∏ j : Fin (r + 1), ∑ k ∈ I, eModP p (∑ c : κ, ξ j c * Φ k c)) =
      ((p : ℂ) ^ (r * Fintype.card κ)) * (higherCollisionEnergy I Φ (r + 1) : ℂ) := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hprod_expand :
      (∑ ξ ∈ zeroSumHyperplane p κ r,
          ∏ j : Fin (r + 1), ∑ k ∈ I, eModP p (∑ c : κ, ξ j c * Φ k c)) =
        ∑ t ∈ Fintype.piFinset (fun _ : Fin (r + 1) => I),
          ∑ ξ ∈ zeroSumHyperplane p κ r,
            eModP p (∑ j : Fin (r + 1), ∑ c : κ, ξ j c * Φ (t j) c) := by
    trans (∑ ξ ∈ zeroSumHyperplane p κ r,
        ∑ t ∈ Fintype.piFinset (fun _ : Fin (r + 1) => I),
          eModP p (∑ j : Fin (r + 1), ∑ c : κ, ξ j c * Φ (t j) c))
    · apply Finset.sum_congr rfl
      intro ξ _
      rw [← Finset.sum_prod_piFinset I
        (fun (j : Fin (r + 1)) (k : ι) => eModP p (∑ c : κ, ξ j c * Φ k c))]
      apply Finset.sum_congr rfl
      intro t _
      exact (eModP_sum Finset.univ
        (fun j : Fin (r + 1) => ∑ c : κ, ξ j c * Φ (t j) c)).symm
    · exact Finset.sum_comm
  rw [hprod_expand]
  have hinner :
      ∀ t : Fin (r + 1) → ι,
        (∑ ξ ∈ zeroSumHyperplane p κ r,
            eModP p (∑ j : Fin (r + 1), ∑ c : κ, ξ j c * Φ (t j) c)) =
          if (∀ j : Fin (r + 1), Φ (t j) = Φ (t ⟨0, Nat.zero_lt_succ r⟩)) then
            (p : ℂ) ^ (r * Fintype.card κ)
          else 0 := by
    intro t
    have hbij :
        (∑ ξ ∈ zeroSumHyperplane p κ r,
            eModP p (∑ j : Fin (r + 1), ∑ c : κ, ξ j c * Φ (t j) c)) =
          ∑ η : Fin r → (κ → ZMod p),
            eModP p (∑ i : Fin r,
              ∑ c : κ, η i c * (Φ (t i.castSucc) c - Φ (t (Fin.last r)) c)) := by
      refine Finset.sum_nbij'
        (fun ξ : Fin (r + 1) → (κ → ZMod p) => fun i : Fin r => ξ i.castSucc)
        (fun η : Fin r → (κ → ZMod p) => Fin.snoc η (- ∑ i : Fin r, η i))
        ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro η _
        simp only [zeroSumHyperplane, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, add_neg_cancel]
      · intro ξ hξ
        simp only [zeroSumHyperplane, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
        rw [Fin.sum_univ_castSucc] at hξ
        have hlast : ξ (Fin.last r) = - ∑ i : Fin r, ξ i.castSucc :=
          eq_neg_of_add_eq_zero_right hξ
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last, hlast]
        · intro i
          simp [Fin.snoc_castSucc]
      · intro η _
        ext i
        simp [Fin.snoc_castSucc]
      · intro ξ hξ
        simp only [zeroSumHyperplane, Finset.mem_filter, Finset.mem_univ, true_and] at hξ
        rw [Fin.sum_univ_castSucc] at hξ
        have hlast : ξ (Fin.last r) = - ∑ i : Fin r, ξ i.castSucc :=
          eq_neg_of_add_eq_zero_right hξ
        congr 1
        rw [Fin.sum_univ_castSucc, hlast]
        have hlast_sum :
            (∑ c : κ, (- ∑ i : Fin r, ξ i.castSucc) c * Φ (t (Fin.last r)) c) =
              ∑ i : Fin r, ∑ c : κ, -(ξ i.castSucc c * Φ (t (Fin.last r)) c) := by
          trans (∑ c : κ, ∑ i : Fin r, -(ξ i.castSucc c * Φ (t (Fin.last r)) c))
          · apply Finset.sum_congr rfl
            intro c _
            rw [Pi.neg_apply, Finset.sum_apply, neg_mul, Finset.sum_mul,
              ← Finset.sum_neg_distrib]
          · exact Finset.sum_comm
        rw [hlast_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro c _
        ring
    rw [hbij]
    have hfact :
        (∑ η : Fin r → (κ → ZMod p),
            eModP p (∑ i : Fin r,
              ∑ c : κ, η i c * (Φ (t i.castSucc) c - Φ (t (Fin.last r)) c))) =
          ∏ i : Fin r,
            ∑ v : κ → ZMod p,
              eModP p (∑ c : κ, v c * (Φ (t i.castSucc) c - Φ (t (Fin.last r)) c)) := by
      trans (∑ η ∈ Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset (κ → ZMod p))),
          ∏ i : Fin r,
            eModP p (∑ c : κ, η i c * (Φ (t i.castSucc) c - Φ (t (Fin.last r)) c)))
      · rw [Fintype.piFinset_univ]
        apply Finset.sum_congr rfl
        intro η _
        exact eModP_sum Finset.univ _
      · exact Finset.sum_prod_piFinset (Finset.univ : Finset (κ → ZMod p))
          (fun (i : Fin r) (v : κ → ZMod p) =>
            eModP p (∑ c : κ, v c * (Φ (t i.castSucc) c - Φ (t (Fin.last r)) c)))
    rw [hfact]
    by_cases hall : ∀ j : Fin (r + 1), Φ (t j) = Φ (t ⟨0, Nat.zero_lt_succ r⟩)
    · rw [if_pos hall]
      have hconst :
          (∏ i : Fin r,
              ∑ v : κ → ZMod p,
                eModP p (∑ c : κ, v c * (Φ (t i.castSucc) c - Φ (t (Fin.last r)) c))) =
            ∏ _i : Fin r, ((p : ℂ) ^ (Fintype.card κ)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [sum_eModP_dot_eq]
        have hdiff0 : (fun c : κ => Φ (t i.castSucc) c - Φ (t (Fin.last r)) c) = 0 := by
          ext c
          rw [Pi.zero_apply, sub_eq_zero, hall i.castSucc, hall (Fin.last r)]
        rw [if_pos hdiff0]
      rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, mul_comm]
    · rw [if_neg hall]
      have hex : ∃ i₀ : Fin r, Φ (t i₀.castSucc) ≠ Φ (t (Fin.last r)) := by
        by_contra hno
        push Not at hno
        apply hall
        have hall_last : ∀ j : Fin (r + 1), Φ (t j) = Φ (t (Fin.last r)) := by
          intro j
          refine Fin.lastCases rfl (fun i => hno i) j
        intro j
        exact (hall_last j).trans (hall_last ⟨0, Nat.zero_lt_succ r⟩).symm
      rcases hex with ⟨i₀, hi₀⟩
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      rw [sum_eModP_dot_eq]
      have hdiff_ne : (fun c : κ => Φ (t i₀.castSucc) c - Φ (t (Fin.last r)) c) ≠ 0 := by
        intro h0
        apply hi₀
        ext c
        exact sub_eq_zero.mp (congrFun h0 c)
      rw [if_neg hdiff_ne]
  have hsum_ite :
      (∑ t ∈ Fintype.piFinset (fun _ : Fin (r + 1) => I),
          ∑ ξ ∈ zeroSumHyperplane p κ r,
            eModP p (∑ j : Fin (r + 1), ∑ c : κ, ξ j c * Φ (t j) c)) =
        ∑ t ∈ Fintype.piFinset (fun _ : Fin (r + 1) => I),
          if (∀ j : Fin (r + 1), Φ (t j) = Φ (t ⟨0, Nat.zero_lt_succ r⟩)) then
            (p : ℂ) ^ (r * Fintype.card κ)
          else 0 :=
    Finset.sum_congr rfl (fun t _ => hinner t)
  rw [hsum_ite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    higherCollisionEnergy_eq_card_piFinset_tuples I Φ (Nat.succ_le_succ (Nat.zero_le r))]

/-- **定理 26.5 式 (3.6)（剥离全零频率主项的高维零和超平面非零特征卷积公式
`higherCollisionEnergy_eq_zeroSumHyperplane_nonZero_convolution`）**：
对任意 `r : ℕ`（对应阶数 `m = r + 1 ≥ 1`），`E_{r+1}(I, Φ)` 精确拆分为零频主项
`|I|^{r+1} / p^{r |κ|}` 与非零零和频率卷积余项之和。 -/
theorem higherCollisionEnergy_eq_zeroSumHyperplane_nonZero_convolution
    {p : ℕ} [Fact p.Prime] {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (I : Finset ι) (Φ : ι → (κ → ZMod p)) (r : ℕ) :
    (higherCollisionEnergy I Φ (r + 1) : ℂ) =
      ((I.card : ℂ) ^ (r + 1)) / ((p : ℂ) ^ (r * Fintype.card κ)) +
        (1 / ((p : ℂ) ^ (r * Fintype.card κ))) *
          ∑ ξ ∈ (zeroSumHyperplane p κ r).erase 0,
            ∏ j : Fin (r + 1), ∑ k ∈ I, eModP p (∑ c : κ, ξ j c * Φ k c) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pow_ne : ((p : ℂ) ^ (r * Fintype.card κ)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hconv := zeroSumHyperplane_character_convolution_higherCollisionEnergy I Φ r
  have h0_mem : (0 : Fin (r + 1) → (κ → ZMod p)) ∈ zeroSumHyperplane p κ r := by
    simp [zeroSumHyperplane]
  rw [← Finset.add_sum_erase (zeroSumHyperplane p κ r) _ h0_mem] at hconv
  have h0_val :
      (∏ j : Fin (r + 1),
          ∑ k ∈ I, eModP p (∑ c : κ, (0 : Fin (r + 1) → (κ → ZMod p)) j c * Φ k c)) =
        (I.card : ℂ) ^ (r + 1) := by
    simp [eModP_zero]
  rw [h0_val] at hconv
  apply mul_left_cancel₀ hp_pow_ne
  have hrhs :
      ((p : ℂ) ^ (r * Fintype.card κ)) *
          (((I.card : ℂ) ^ (r + 1)) / ((p : ℂ) ^ (r * Fintype.card κ)) +
            (1 / ((p : ℂ) ^ (r * Fintype.card κ))) *
              ∑ ξ ∈ (zeroSumHyperplane p κ r).erase 0,
                ∏ j : Fin (r + 1), ∑ k ∈ I, eModP p (∑ c : κ, ξ j c * Φ k c)) =
        (I.card : ℂ) ^ (r + 1) +
          ∑ ξ ∈ (zeroSumHyperplane p κ r).erase 0,
            ∏ j : Fin (r + 1), ∑ k ∈ I, eModP p (∑ c : κ, ξ j c * Φ k c) := by
    field_simp [hp_pow_ne]
  rw [hrhs]
  exact hconv.symm

/-! ## 3. Bonferroni 交错夹逼不等式与 `RegularPrimeDensityConjecture` (`e^{-1/2}`) 无条件泊松矩归约大定理 -/

/-- 素数伯努利不规则指数：`k ∈ [2, p - 3]` 中满足 `Even k` 且 `p ∣ num(B_k)` 的偶指标个数。 -/
def bernoulliIrregIndex (p : ℕ) : ℕ :=
  ((Finset.Icc 2 (p - 3)).filter (fun k => Even k ∧ (p : ℤ) ∣ (_root_.bernoulli k).num)).card

/-- `bernoulliIrregIndex` 与第 13 模块 `DoubleLayerZeroNoiseInjectivity.irregIndex` 定义逐字一致。 -/
theorem bernoulliIrregIndex_eq_irregIndex (p : ℕ) :
    bernoulliIrregIndex p = DoubleLayerZeroNoiseInjectivity.irregIndex p := rfl

/-- 对任意自然数（特别地一切素数）`p`，`¬ IndependentTargets.IsIrregular p ↔ bernoulliIrregIndex p = 0`。 -/
theorem not_isIrregular_iff_bernoulliIrregIndex_eq_zero (p : ℕ) :
    ¬ IndependentTargets.IsIrregular p ↔ bernoulliIrregIndex p = 0 := by
  unfold IndependentTargets.IsIrregular bernoulliIrregIndex
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  push Not
  rfl

/-- `IndependentTargets.regularCount x` 精确等于不超过 `x` 的素数中满足 `bernoulliIrregIndex p = 0` 的个数。 -/
theorem regularCount_eq_card_primes_bernoulliIrregIndex_zero (x : ℕ) :
    IndependentTargets.regularCount x =
      (((Finset.range (x + 1)).filter Nat.Prime).filter
        (fun p => bernoulliIrregIndex p = 0)).card := by
  classical
  unfold IndependentTargets.regularCount
  rw [Finset.filter_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, not_isIrregular_iff_bernoulliIrregIndex_eq_zero]

/-- `Nat.primeCounting x` 与 `((Finset.range (x + 1)).filter Nat.Prime).card` 的精确恒等关系。 -/
theorem primeCounting_eq_card_primes_le (x : ℕ) :
    Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- 当 `x ≥ 2` 时，`0 < Nat.primeCounting x`。 -/
theorem primeCounting_pos_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    0 < Nat.primeCounting x := by
  rw [primeCounting_eq_card_primes_le, Finset.card_pos]
  refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩

/-- **逐点帕斯卡交错伸缩恒等式（`ℤ` 版）**：
当 `m ≥ 1` 时，对一切截断阶 `M : ℕ`，
`∑_{R=0}^M (-1)^R * C(m, R) = (-1)^M * C(m - 1, M)`。 -/
theorem alternating_sum_choose_eq_int {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    (∑ R ∈ Finset.range (M + 1), (-1 : ℤ) ^ R * (Nat.choose m R : ℤ)) =
      (-1 : ℤ) ^ M * (Nat.choose (m - 1) M : ℤ) := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  induction M with
  | zero =>
      simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ k M]
      push_cast
      rw [pow_succ (-1 : ℤ) M]
      ring

/-- **逐点帕斯卡交错伸缩恒等式（`ℝ` 版）**：
当 `m ≥ 1` 时，对一切 `M : ℕ`，
`∑_{R=0}^M (-1)^R * (C(m, R) : ℝ) = (-1)^M * (C(m - 1, M) : ℝ)`。 -/
theorem alternating_sum_choose_eq_real {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    (∑ R ∈ Finset.range (M + 1), (-1 : ℝ) ^ R * (Nat.choose m R : ℝ)) =
      (-1 : ℝ) ^ M * (Nat.choose (m - 1) M : ℝ) := by
  have hz := congrArg (Int.cast : ℤ → ℝ) (alternating_sum_choose_eq_int hm M)
  push_cast at hz
  exact hz

/-- 当 `m = 0` 时，对一切 `M : ℕ`，交错二项式和恒等于 `1`。 -/
theorem alternating_sum_choose_zero_real (M : ℕ) :
    (∑ R ∈ Finset.range (M + 1), (-1 : ℝ) ^ R * (Nat.choose 0 R : ℝ)) = 1 := by
  rw [Finset.sum_range_succ']
  simp

/-- **逐点 Bonferroni 奇数截断下界 (`bonferroni_odd_lower_bound`)**：
对一切 `s : ℕ` 与 `m : ℕ`，
`∑_{R=0}^{2s+1} (-1)^R * (C(m, R) : ℝ) ≤ (if m = 0 then 1 else 0)`。 -/
theorem bonferroni_odd_lower_bound (s m : ℕ) :
    (∑ R ∈ Finset.range (2 * s + 2), (-1 : ℝ) ^ R * (Nat.choose m R : ℝ)) ≤
      (if m = 0 then (1 : ℝ) else 0) := by
  cases m with
  | zero =>
      rw [if_pos rfl]
      exact le_of_eq (alternating_sum_choose_zero_real (2 * s + 1))
  | succ k =>
      rw [if_neg (Nat.succ_ne_zero k)]
      have htele := alternating_sum_choose_eq_real (Nat.succ_le_succ (Nat.zero_le k)) (2 * s + 1)
      rw [htele]
      have hodd : Odd (2 * s + 1) := ⟨s, rfl⟩
      rw [Odd.neg_one_pow hodd, neg_one_mul, neg_nonpos]
      exact Nat.cast_nonneg _

/-- **逐点 Bonferroni 偶数截断上界 (`bonferroni_even_upper_bound`)**：
对一切 `s : ℕ` 与 `m : ℕ`，
`(if m = 0 then 1 else 0) ≤ ∑_{R=0}^{2s} (-1)^R * (C(m, R) : ℝ)`。 -/
theorem bonferroni_even_upper_bound (s m : ℕ) :
    (if m = 0 then (1 : ℝ) else 0) ≤
      (∑ R ∈ Finset.range (2 * s + 1), (-1 : ℝ) ^ R * (Nat.choose m R : ℝ)) := by
  cases m with
  | zero =>
      rw [if_pos rfl]
      exact le_of_eq (alternating_sum_choose_zero_real (2 * s)).symm
  | succ k =>
      rw [if_neg (Nat.succ_ne_zero k)]
      have htele := alternating_sum_choose_eq_real (Nat.succ_le_succ (Nat.zero_le k)) (2 * s)
      rw [htele]
      have heven : Even (2 * s) := ⟨s, by ring⟩
      rw [Even.neg_one_pow heven, one_mul]
      exact Nat.cast_nonneg _

/-- 任意有限非空样本集 `S` 与任意非负整数指标函数 `idx : α → ℕ` 的抽象 Bonferroni 双向夹逼定理。 -/
theorem bonferroni_sandwich_finset {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (idx : α → ℕ) (s : ℕ) :
    let zeroRatio : ℝ := ((S.filter (fun a => idx a = 0)).card : ℝ) / (S.card : ℝ)
    let binomMoment : ℕ → ℝ :=
      fun R => (∑ a ∈ S, (Nat.choose (idx a) R : ℝ)) / (S.card : ℝ)
    (∑ R ∈ Finset.range (2 * s + 2), (-1 : ℝ) ^ R * binomMoment R) ≤ zeroRatio ∧
      zeroRatio ≤ (∑ R ∈ Finset.range (2 * s + 1), (-1 : ℝ) ^ R * binomMoment R) := by
  dsimp only
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hzero_sum :
      ((S.filter (fun a => idx a = 0)).card : ℝ) =
        ∑ a ∈ S, (if idx a = 0 then (1 : ℝ) else 0) := by
    rw [← Finset.sum_boole]
  have hcomm :
      ∀ M : ℕ,
        (∑ R ∈ Finset.range M,
          (-1 : ℝ) ^ R * ((∑ a ∈ S, (Nat.choose (idx a) R : ℝ)) / (S.card : ℝ))) =
        (∑ a ∈ S, ∑ R ∈ Finset.range M, (-1 : ℝ) ^ R * (Nat.choose (idx a) R : ℝ)) /
          (S.card : ℝ) := by
    intro M
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro R _
    rw [← Finset.mul_sum, mul_div_assoc]
  constructor
  · rw [hcomm (2 * s + 2), hzero_sum]
    apply div_le_div_of_nonneg_right _ (le_of_lt hcard_pos)
    exact Finset.sum_le_sum (fun a _ => bonferroni_odd_lower_bound s (idx a))
  · rw [hcomm (2 * s + 1), hzero_sum]
    apply div_le_div_of_nonneg_right _ (le_of_lt hcard_pos)
    exact Finset.sum_le_sum (fun a _ => bonferroni_even_upper_bound s (idx a))

/-- 素数样本 `R` 阶伯努利不规则二项矩：
`𝓑_R(x) = (∑_{p ≤ x, p prime} C(bernoulliIrregIndex p, R)) / π(x)`。 -/
noncomputable def primeBinomialMoment (R x : ℕ) : ℝ :=
  (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
    (Nat.choose (bernoulliIrregIndex p) R : ℝ)) / (Nat.primeCounting x : ℝ)

/-- 对一切 `x ≥ 2`，零阶样本二项矩 `primeBinomialMoment 0 x` 恒等于 `1`。 -/
theorem primeBinomialMoment_zero {x : ℕ} (hx : 2 ≤ x) :
    primeBinomialMoment 0 x = 1 := by
  unfold primeBinomialMoment
  simp only [Nat.choose_zero_right, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← primeCounting_eq_card_primes_le]
  have hne : (Nat.primeCounting x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (primeCounting_pos_of_two_le hx))
  exact div_self hne

/-- **素数正则比例的全阶 Bonferroni 奇偶双向严格夹逼主定理
(`bonferroni_sandwich_regularRatio`)**：
对一切 `x ≥ 2` 与一切 `s : ℕ`，无条件成立：
`∑_{R=0}^{2s+1} (-1)^R 𝓑_R(x) ≤ regularCount x / primeCounting x ≤ ∑_{R=0}^{2s} (-1)^R 𝓑_R(x)`！ -/
theorem bonferroni_sandwich_regularRatio {x : ℕ} (hx : 2 ≤ x) (s : ℕ) :
    (∑ R ∈ Finset.range (2 * s + 2), (-1 : ℝ) ^ R * primeBinomialMoment R x) ≤
        (IndependentTargets.regularCount x : ℝ) / (Nat.primeCounting x : ℝ) ∧
      (IndependentTargets.regularCount x : ℝ) / (Nat.primeCounting x : ℝ) ≤
        (∑ R ∈ Finset.range (2 * s + 1), (-1 : ℝ) ^ R * primeBinomialMoment R x) := by
  let P := (Finset.range (x + 1)).filter Nat.Prime
  have hP_nonempty : P.Nonempty :=
    ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  have hsand := bonferroni_sandwich_finset P hP_nonempty bernoulliIrregIndex s
  dsimp only at hsand
  rw [regularCount_eq_card_primes_bernoulliIrregIndex_zero x]
  have hcardP : (P.card : ℝ) = (Nat.primeCounting x : ℝ) := by
    rw [primeCounting_eq_card_primes_le]
  unfold primeBinomialMoment
  change (∑ R ∈ Finset.range (2 * s + 2),
      (-1 : ℝ) ^ R * ((∑ p ∈ P, (Nat.choose (bernoulliIrregIndex p) R : ℝ)) /
        (Nat.primeCounting x : ℝ))) ≤
      ((P.filter (fun p => bernoulliIrregIndex p = 0)).card : ℝ) / (Nat.primeCounting x : ℝ) ∧
    ((P.filter (fun p => bernoulliIrregIndex p = 0)).card : ℝ) / (Nat.primeCounting x : ℝ) ≤
      (∑ R ∈ Finset.range (2 * s + 1),
        (-1 : ℝ) ^ R * ((∑ p ∈ P, (Nat.choose (bernoulliIrregIndex p) R : ℝ)) /
          (Nat.primeCounting x : ℝ)))
  rw [← hcardP]
  exact hsand

/-- 一阶 Bonferroni（Markov）下界：对一切 `x ≥ 2`，
`1 - primeBinomialMoment 1 x ≤ regularCount x / primeCounting x`。 -/
theorem one_sub_firstMoment_le_regularRatio {x : ℕ} (hx : 2 ≤ x) :
    1 - primeBinomialMoment 1 x ≤
      (IndependentTargets.regularCount x : ℝ) / (Nat.primeCounting x : ℝ) := by
  have hlow := (bonferroni_sandwich_regularRatio hx 0).1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hlow
  simp only [pow_zero, one_mul, primeBinomialMoment_zero hx, pow_one, neg_one_mul] at hlow
  linarith

/-- 第 26 卷定理 26.5 式 (3.7) 显式拆出一阶项 `1 - 𝓑₁(x)` 与 `R ≥ 2` 纯碰撞高阶矩的双向夹逼形式（`s ≥ 1`）。 -/
theorem bonferroni_sandwich_regularRatio_split_first {x : ℕ} (hx : 2 ≤ x)
    {s : ℕ} (hs : 1 ≤ s) :
    1 - primeBinomialMoment 1 x +
        (∑ R ∈ Finset.Icc 2 (2 * s + 1), (-1 : ℝ) ^ R * primeBinomialMoment R x) ≤
      (IndependentTargets.regularCount x : ℝ) / (Nat.primeCounting x : ℝ) ∧
    (IndependentTargets.regularCount x : ℝ) / (Nat.primeCounting x : ℝ) ≤
      1 - primeBinomialMoment 1 x +
        (∑ R ∈ Finset.Icc 2 (2 * s), (-1 : ℝ) ^ R * primeBinomialMoment R x) := by
  obtain ⟨hlow, hhigh⟩ := bonferroni_sandwich_regularRatio hx s
  have hsplit_Range :
      ∀ M : ℕ, 1 ≤ M →
        (∑ R ∈ Finset.range (M + 1), (-1 : ℝ) ^ R * primeBinomialMoment R x) =
          1 - primeBinomialMoment 1 x +
            ∑ R ∈ Finset.Icc 2 M, (-1 : ℝ) ^ R * primeBinomialMoment R x := by
    intro M hM
    have hr : Finset.range (M + 1) = insert 0 (insert 1 (Finset.Icc 2 M)) := by
      ext R
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      pow_zero, one_mul, primeBinomialMoment_zero hx, pow_one, neg_one_mul]
    ring
  rw [hsplit_Range (2 * s + 1) (by omega)] at hlow
  rw [hsplit_Range (2 * s) (by omega)] at hhigh
  exact ⟨hlow, hhigh⟩

/-- 若存在常数 `c < 1` 使得对最终充分大的 `x` 有 `primeBinomialMoment 1 x ≤ c`，
则伯努利正则素数在全体素数中的比例最终具有严格正下界 `1 - c > 0`。 -/
theorem eventually_pos_lower_density_of_firstMoment_lt_one {c : ℝ} (hc : c < 1)
    (hbound : ∀ᶠ x in atTop, primeBinomialMoment 1 x ≤ c) :
    0 < 1 - c ∧
      ∀ᶠ x in atTop,
        1 - c ≤ (IndependentTargets.regularCount x : ℝ) / (Nat.primeCounting x : ℝ) := by
  refine ⟨sub_pos.mpr hc, ?_⟩
  refine (hbound.and (eventually_ge_atTop 2)).mono ?_
  rintro x ⟨hxc, hx2⟩
  have h1 := one_sub_firstMoment_le_regularRatio hx2
  linarith

/-- **一阶矩 `< 1` 无条件推出无穷多伯努利正则素数定理
(`infinite_bernoulliRegularPrimes_of_firstMoment_lt_one`)**：
若存在常数 `c < 1` 使对最终充分大的 `x` 有 `primeBinomialMoment 1 x ≤ c`，
则 `IndependentTargets.bernoulliRegularPrimes.Infinite` 无条件成立！ -/
theorem infinite_bernoulliRegularPrimes_of_firstMoment_lt_one {c : ℝ} (hc : c < 1)
    (hbound : ∀ᶠ x in atTop, primeBinomialMoment 1 x ≤ c) :
    IndependentTargets.bernoulliRegularPrimes.Infinite := by
  intro hfin
  obtain ⟨hpos, hlow⟩ := eventually_pos_lower_density_of_firstMoment_lt_one hc hbound
  have hzero := IndependentTargets.tendsto_regularRatio_zero_of_finite hfin
  have hlt : ∀ᶠ x in atTop,
      (IndependentTargets.regularCount x : ℝ) / (Nat.primeCounting x : ℝ) < 1 - c :=
    hzero.eventually (gt_mem_nhds hpos)
  rcases (hlow.and hlt).exists with ⟨_, hx_ge, hx_lt⟩
  linarith

/-- `infinite_bernoulliRegularPrimes_of_firstMoment_lt_one` 的显式阈值推论。 -/
theorem infinite_bernoulliRegularPrimes_of_exists_firstMoment_le {c : ℝ} (hc : c < 1)
    {X₀ : ℕ} (hbound : ∀ x : ℕ, X₀ ≤ x → primeBinomialMoment 1 x ≤ c) :
    IndependentTargets.bernoulliRegularPrimes.Infinite :=
  infinite_bernoulliRegularPrimes_of_firstMoment_lt_one hc
    (eventually_atTop.mpr ⟨X₀, hbound⟩)

/-- 在 Kummer 判别准则下，一阶矩最终 `≤ c < 1` 直接推出类群版无穷多正则素数猜想 `RegularPrimeConjecture`。 -/
theorem regularPrimeConjecture_of_kummer_and_firstMoment_lt_one
    (hkummer : ∀ (p : ℕ) [Fact p.Prime],
      IndependentTargets.IsRegularPrime p ↔
        ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num)
    {c : ℝ} (hc : c < 1)
    (hbound : ∀ᶠ x in atTop, primeBinomialMoment 1 x ≤ c) :
    IndependentTargets.RegularPrimeConjecture := by
  unfold IndependentTargets.RegularPrimeConjecture
  rw [← IndependentTargets.bernoulliRegularPrimes_eq_regularPrimes_of_kummer hkummer]
  exact infinite_bernoulliRegularPrimes_of_firstMoment_lt_one hc hbound

/-- 泊松指数泰勒级数 `∑ (-1/2)^R / R!` 的绝对可和性。 -/
theorem summable_neg_half_pow_div_factorial :
    Summable (fun R : ℕ => ((-1 / 2 : ℝ) ^ R) / (R.factorial : ℝ)) := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)) ?_
  intro R
  rw [norm_div, norm_pow, Real.norm_natCast]
  have hnorm_half : ‖(-1 / 2 : ℝ)‖ = 1 / 2 := by
    rw [Real.norm_eq_abs]
    norm_num
  rw [hnorm_half]
  have hfac_ge_one : (1 : ℝ) ≤ (R.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos R)
  calc
    (1 / 2 : ℝ) ^ R / (R.factorial : ℝ)
        ≤ (1 / 2 : ℝ) ^ R / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac_ge_one
    _ = (1 / 2 : ℝ) ^ R := div_one _

/-- 级数 `∑' R : ℕ, (-1/2)^R / R!` 精确等于 `Real.exp (-1 / 2)`。 -/
theorem tsum_neg_half_pow_div_factorial :
    (∑' R : ℕ, ((-1 / 2 : ℝ) ^ R) / (R.factorial : ℝ)) = Real.exp (-1 / 2) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- 泊松指数泰勒部分和趋于 `Real.exp (-1 / 2)`。 -/
theorem tendsto_partialSum_neg_half_exp :
    Tendsto
      (fun M : ℕ => ∑ R ∈ Finset.range M, ((-1 / 2 : ℝ) ^ R) / (R.factorial : ℝ))
      atTop (𝓝 (Real.exp (-1 / 2))) := by
  have hhas :
      HasSum (fun R : ℕ => ((-1 / 2 : ℝ) ^ R) / (R.factorial : ℝ))
        (Real.exp (-1 / 2)) := by
    rw [← tsum_neg_half_pow_div_factorial]
    exact summable_neg_half_pow_div_factorial.hasSum
  exact hhas.tendsto_sum_nat

/-- **通往 Siegel 密度猜想的无条件泊松二项矩归约主定理
(`regularPrimeDensityConjecture_of_poissonBinomialMoments`)**：
若对一切 `R ≥ 1`，素数样本二项矩满足渐近 `Poisson(1/2)` 定律：
`Tendsto (primeBinomialMoment R) atTop (𝓝 ((1 / 2 : ℝ) ^ R / (R.factorial : ℝ)))`，
则 `IndependentTargets.RegularPrimeDensityConjecture`（正则素数在全体素数中的渐近密度趋于 `e^{-1/2}`）
**无条件成立**！ -/
theorem regularPrimeDensityConjecture_of_poissonBinomialMoments
    (hpoisson : ∀ R : ℕ, 1 ≤ R →
      Tendsto (primeBinomialMoment R) atTop
        (𝓝 (((1 / 2 : ℝ) ^ R) / (R.factorial : ℝ)))) :
    IndependentTargets.RegularPrimeDensityConjecture := by
  unfold IndependentTargets.RegularPrimeDensityConjecture
  -- 第一步：对一切 R : ℕ（含 R = 0），证明交错项 (-1)^R * primeBinomialMoment R x → (-1/2)^R / R!
  have hterm_tendsto :
      ∀ R : ℕ,
        Tendsto (fun x : ℕ => (-1 : ℝ) ^ R * primeBinomialMoment R x) atTop
          (𝓝 (((-1 / 2 : ℝ) ^ R) / (R.factorial : ℝ))) := by
    intro R
    cases R with
    | zero =>
        simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
        refine tendsto_const_nhds.congr' ?_
        refine (eventually_ge_atTop 2).mono ?_
        intro x hx2
        exact (primeBinomialMoment_zero hx2).symm
    | succ k =>
        have hk := hpoisson (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
        have hmul := (tendsto_const_nhds (x := (-1 : ℝ) ^ (k + 1))).mul hk
        have hlim_eq :
            (-1 : ℝ) ^ (k + 1) * (((1 / 2 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ)) =
              ((-1 / 2 : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ) := by
          rw [← mul_div_assoc, ← mul_pow]
          congr 2
          norm_num
        rw [hlim_eq] at hmul
        exact hmul
  -- 第二步：对任意有限截断长度 M，交错矩部分和收敛于泰勒部分和
  have hsum_tendsto :
      ∀ M : ℕ,
        Tendsto
          (fun x : ℕ => ∑ R ∈ Finset.range M, (-1 : ℝ) ^ R * primeBinomialMoment R x)
          atTop
          (𝓝 (∑ R ∈ Finset.range M, ((-1 / 2 : ℝ) ^ R) / (R.factorial : ℝ))) :=
    fun M => tendsto_finsetSum (Finset.range M) (fun R _ => hterm_tendsto R)
  -- 第三步：用 ε/2 泰勒逼近与 Bonferroni 奇偶双向夹逼在 Metric.tendsto_atTop 下闭合极限
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨M₀, hM₀⟩ :=
    Metric.tendsto_atTop.mp tendsto_partialSum_neg_half_exp (ε / 2) hε2
  let s : ℕ := M₀
  have h_odd_taylor := hM₀ (2 * s + 2) (by omega)
  have h_even_taylor := hM₀ (2 * s + 1) (by omega)
  rw [Real.dist_eq, abs_lt] at h_odd_taylor h_even_taylor
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp (hsum_tendsto (2 * s + 2)) (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ :=
    Metric.tendsto_atTop.mp (hsum_tendsto (2 * s + 1)) (ε / 2) hε2
  refine ⟨max 2 (max N₁ N₂), ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := le_trans (le_max_left 2 (max N₁ N₂)) hx
  have hxN₁ : N₁ ≤ x :=
    le_trans (le_max_left N₁ N₂) (le_trans (le_max_right 2 (max N₁ N₂)) hx)
  have hxN₂ : N₂ ≤ x :=
    le_trans (le_max_right N₁ N₂) (le_trans (le_max_right 2 (max N₁ N₂)) hx)
  have h_odd_sample := hN₁ x hxN₁
  have h_even_sample := hN₂ x hxN₂
  rw [Real.dist_eq, abs_lt] at h_odd_sample h_even_sample
  obtain ⟨hbonf_low, hbonf_high⟩ := bonferroni_sandwich_regularRatio hx2 s
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- 顶层推论：在 Kummer 判别准则下，素数样本二项矩满足渐近 `Poisson(1/2)` 定律直接蕴涵
类群版无穷多正则素数猜想 `IndependentTargets.RegularPrimeConjecture`。 -/
theorem regularPrimeConjecture_of_kummer_and_poissonBinomialMoments
    (hkummer : ∀ (p : ℕ) [Fact p.Prime],
      IndependentTargets.IsRegularPrime p ↔
        ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num)
    (hpoisson : ∀ R : ℕ, 1 ≤ R →
      Tendsto (primeBinomialMoment R) atTop
        (𝓝 (((1 / 2 : ℝ) ^ R) / (R.factorial : ℝ)))) :
    IndependentTargets.RegularPrimeConjecture :=
  IndependentTargets.regularPrimeConjecture_of_kummer_and_density hkummer
    (regularPrimeDensityConjecture_of_poissonBinomialMoments hpoisson)

end HigherMomentsAndSiegelReduction

/-! ## 4. 公理依赖审计 (`#print axioms`) -/

#print axioms HigherMomentsAndSiegelReduction.higherCollisionEnergy_comp_of_injective
#print axioms HigherMomentsAndSiegelReduction.higherCollisionEnergy_two_eq_collisionEnergy
#print axioms HigherMomentsAndSiegelReduction.higherCollisionEnergy_eq_card_piFinset_tuples
#print axioms HigherMomentsAndSiegelReduction.higherCollisionEnergy_eq_card_univ_tuples
#print axioms HigherMomentsAndSiegelReduction.higherCollisionEnergy_eq_of_injOn_nonZero_nat
#print axioms HigherMomentsAndSiegelReduction.collisionEnergy_eq_of_injOn_nonZero
#print axioms HigherMomentsAndSiegelReduction.higherCollisionEnergy_eq_card_of_zeroCount_le_one
#print axioms HigherMomentsAndSiegelReduction.doubleLayerPsi_higherCollisionEnergy_eq
#print axioms HigherMomentsAndSiegelReduction.unweightedSubintervalPsi_higherCollisionEnergy_eq
#print axioms HigherMomentsAndSiegelReduction.unweightedSubintervalPsi_higherCollisionEnergy_int_eq
#print axioms HigherMomentsAndSiegelReduction.fallingFactorial_eq_sum_signedStirling1
#print axioms HigherMomentsAndSiegelReduction.sum_signedStirling1_eq_zero
#print axioms HigherMomentsAndSiegelReduction.signedStirling1_one_eq_neg_sum_Icc_two
#print axioms HigherMomentsAndSiegelReduction.factorial_mul_choose_eq_fallingFactorial
#print axioms HigherMomentsAndSiegelReduction.factorial_mul_choose_eq_sum_signedStirling1_collisionSurplus
#print axioms HigherMomentsAndSiegelReduction.choose_eq_inv_factorial_mul_sum_signedStirling1_collisionSurplus_real
#print axioms HigherMomentsAndSiegelReduction.two_mul_choose_two_eq_collisionSurplus
#print axioms HigherMomentsAndSiegelReduction.six_mul_choose_three_eq_collisionSurplus
#print axioms HigherMomentsAndSiegelReduction.twentyFour_mul_choose_four_eq_collisionSurplus
#print axioms HigherMomentsAndSiegelReduction.oneHundredTwenty_mul_choose_five_eq_collisionSurplus
#print axioms HigherMomentsAndSiegelReduction.unweightedSubintervalPsi_factorial_mul_choose_irregIndex
#print axioms HigherMomentsAndSiegelReduction.unweightedSubintervalPsi_binomialMoments_two_to_five
#print axioms HigherMomentsAndSiegelReduction.zeroSumHyperplane_character_convolution_higherCollisionEnergy
#print axioms HigherMomentsAndSiegelReduction.higherCollisionEnergy_eq_zeroSumHyperplane_nonZero_convolution
#print axioms HigherMomentsAndSiegelReduction.not_isIrregular_iff_bernoulliIrregIndex_eq_zero
#print axioms HigherMomentsAndSiegelReduction.regularCount_eq_card_primes_bernoulliIrregIndex_zero
#print axioms HigherMomentsAndSiegelReduction.primeCounting_eq_card_primes_le
#print axioms HigherMomentsAndSiegelReduction.alternating_sum_choose_eq_int
#print axioms HigherMomentsAndSiegelReduction.bonferroni_odd_lower_bound
#print axioms HigherMomentsAndSiegelReduction.bonferroni_even_upper_bound
#print axioms HigherMomentsAndSiegelReduction.bonferroni_sandwich_regularRatio
#print axioms HigherMomentsAndSiegelReduction.bonferroni_sandwich_regularRatio_split_first
#print axioms HigherMomentsAndSiegelReduction.infinite_bernoulliRegularPrimes_of_firstMoment_lt_one
#print axioms HigherMomentsAndSiegelReduction.regularPrimeConjecture_of_kummer_and_firstMoment_lt_one
#print axioms HigherMomentsAndSiegelReduction.regularPrimeDensityConjecture_of_poissonBinomialMoments
#print axioms HigherMomentsAndSiegelReduction.regularPrimeConjecture_of_kummer_and_poissonBinomialMoments
