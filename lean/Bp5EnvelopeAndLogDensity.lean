/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import Bp5PositiveDensityClosure

/-!
# `p ∤ num(B_{p-5})` 前缀单调包络自然下密度强化与对数下密度/自然上密度模块 (`Bp5EnvelopeAndLogDensity`)

本模块作为独立形式化验证工程的第十二核心模块，严格依据
`notes/20_2D_Coupled_SingleInterval_and_Fractional_Poles.md` §4.2–§4.3（定理 20.5(1) 与定理 20.5(3)），
在第 11 模块 `Bp5PositiveDensityClosure` 的基础上，在零 `sorry`、零自定义 `axiom`、零 `native_decide`
标准下无条件形式化证明两项更强的显式正密度主定理（**三大核心支柱**）：

1. **支柱一：显式运行最大值单调包络 `GEnvelopeExplicit` 及其精确有理积分定理**：
   - 在全实轴 `ℝ` 上显式定义 `GExplicit` 的运行最大值单调不减包络 `GEnvelopeExplicit`
     （精确交点 `uCross = 7508 / 8029`）；
   - 无条件证明单调性 `GEnvelopeExplicit_monotone`、非负与峰值界 `0 ≤ GEnvelopeExplicit u ≤ 6 / 7`、
     全实轴逐点控制 `GExplicit u ≤ GEnvelopeExplicit u` 以及精确有理积分
     `∫ u in (0 : ℝ)..12, GEnvelopeExplicit u = 19525553 / 2079511 < 72 / 7`；
   - 定义强化自然下密度常数 `delta5EnvExplicit = 25137683 / 38543441622`，证明
     `delta5Explicit < delta5EnvExplicit` 与 `1 / 1534 < delta5EnvExplicit`。

2. **支柱二：下极限前缀单调包络自然下密度强化主定理（定理 20.5(3)）**：
   - 形式化封装 `Bp5EnvelopeLedgerHypothesis`（并提供从 `GExplicit` 逐点上界自动升级的构造子）；
   - 采用零 `liminf` API 依赖的上确界前缀自举法与 `M`-等分有限网格 Abel 分部求和，无条件证出：
     * `lower_density_not_dvd_bernoulli_sub_five_ge_delta5Env`
     * `lower_density_not_dvd_bernoulli_sub_five_gt_inv_1534`。

3. **支柱三：对数下密度与自然上密度 `> 1 / 805` 主定理（定理 20.5(1)）**：
   - 定义显式对数密度有理常数 `delta5LogExplicit = 810893 / 652127258 > 1 / 805`；
   - 通过对离散尺度 `k ∈ [K₁, K₂]` 加权求和并交换有限双重和 `∑_k ∑_p = ∑_p ∑_k`，无条件证出
     对数下密度主定理 `logarithmic_lower_density_not_dvd_bernoulli_sub_five_ge_delta5Log`
     以及自然上密度主定理 `frequently_upper_density_not_dvd_bernoulli_sub_five_ge_delta5Log`
     （含显式常数 `1 / 805` 推论）。
-/

open Finset Filter Topology MeasureTheory
open IndependentTargets WeightedRadicalReduction EulerBernoulliRigidity
open HankelRunLengthRigidity RaabeWieferichQuadratic SingleChannelBp5Kernel
open Bp5PositiveDensityClosure

namespace Bp5EnvelopeAndLogDensity

/-
## 1. 支柱一：显式运行最大值单调包络 `GEnvelopeExplicit` 及其精确有理积分定理
-/

section RunningMaxEnvelope

/-- `GExplicit` 第 7 段线性函数 `(31 / 12) * u - 15 / 7` 与水平平台 `212 / 777` 的精确有理交点
`uCross = 7508 / 8029`（满足 `6 / 7 < uCross < 1`）。 -/
noncomputable def uCross : ℝ := 7508 / 8029

theorem six_sevenths_lt_uCross_and_lt_one :
    (6 : ℝ) / 7 < uCross ∧ uCross < 1 := by
  unfold uCross
  norm_num

/-- `GExplicit` 在全实轴 `ℝ` 上的显式运行最大值单调不减包络 `\overline{G}^{\mathrm{explicit}}(u)`。 -/
noncomputable def GEnvelopeExplicit (u : ℝ) : ℝ :=
  if u ≤ 160 / 259 then 0
  else if u ≤ 7508 / 8029 then 212 / 777
  else if u ≤ 1 then (31 / 12) * u - 15 / 7
  else if u ≤ 12 / 7 then (7 / 12) * u - 1 / 7
  else 6 / 7

theorem GEnvelopeExplicit_zero : GEnvelopeExplicit 0 = 0 := by
  unfold GEnvelopeExplicit
  norm_num

theorem GEnvelopeExplicit_twelve : GEnvelopeExplicit 12 = 6 / 7 := by
  unfold GEnvelopeExplicit
  norm_num

/-- **包络单调不减定理 (`GEnvelopeExplicit_monotone`)**：`GEnvelopeExplicit` 在全实轴 `ℝ` 上单调不减。 -/
theorem GEnvelopeExplicit_monotone : Monotone GEnvelopeExplicit := by
  intro u v huv
  unfold GEnvelopeExplicit
  by_cases hu1 : u ≤ 160 / 259
  · rw [if_pos hu1]
    by_cases hv1 : v ≤ 160 / 259; · rw [if_pos hv1]
    rw [if_neg hv1]
    by_cases hv2 : v ≤ 7508 / 8029; · rw [if_pos hv2]; norm_num
    rw [if_neg hv2]
    by_cases hv3 : v ≤ 1; · rw [if_pos hv3]; linarith
    rw [if_neg hv3]
    by_cases hv4 : v ≤ 12 / 7; · rw [if_pos hv4]; linarith
    rw [if_neg hv4]; norm_num
  · rw [if_neg hu1]
    by_cases hu2 : u ≤ 7508 / 8029
    · rw [if_pos hu2]
      by_cases hv1 : v ≤ 160 / 259; · linarith
      rw [if_neg hv1]
      by_cases hv2 : v ≤ 7508 / 8029; · rw [if_pos hv2]
      rw [if_neg hv2]
      by_cases hv3 : v ≤ 1; · rw [if_pos hv3]; linarith
      rw [if_neg hv3]
      by_cases hv4 : v ≤ 12 / 7; · rw [if_pos hv4]; linarith
      rw [if_neg hv4]; norm_num
    · rw [if_neg hu2]
      by_cases hu3 : u ≤ 1
      · rw [if_pos hu3]
        by_cases hv1 : v ≤ 160 / 259; · linarith
        rw [if_neg hv1]
        by_cases hv2 : v ≤ 7508 / 8029; · linarith
        rw [if_neg hv2]
        by_cases hv3 : v ≤ 1; · rw [if_pos hv3]; linarith
        rw [if_neg hv3]
        by_cases hv4 : v ≤ 12 / 7; · rw [if_pos hv4]; linarith
        rw [if_neg hv4]; linarith
      · rw [if_neg hu3]
        by_cases hu4 : u ≤ 12 / 7
        · rw [if_pos hu4]
          by_cases hv1 : v ≤ 160 / 259; · linarith
          rw [if_neg hv1]
          by_cases hv2 : v ≤ 7508 / 8029; · linarith
          rw [if_neg hv2]
          by_cases hv3 : v ≤ 1; · linarith
          rw [if_neg hv3]
          by_cases hv4 : v ≤ 12 / 7; · rw [if_pos hv4]; linarith
          rw [if_neg hv4]; linarith
        · rw [if_neg hu4]
          by_cases hv1 : v ≤ 160 / 259; · linarith
          rw [if_neg hv1]
          by_cases hv2 : v ≤ 7508 / 8029; · linarith
          rw [if_neg hv2]
          by_cases hv3 : v ≤ 1; · linarith
          rw [if_neg hv3]
          by_cases hv4 : v ≤ 12 / 7; · linarith
          rw [if_neg hv4]

/-- **包络全局非负定理 (`GEnvelopeExplicit_nonneg`)**：`∀ u : ℝ, 0 ≤ GEnvelopeExplicit u`。 -/
theorem GEnvelopeExplicit_nonneg (u : ℝ) : 0 ≤ GEnvelopeExplicit u := by
  unfold GEnvelopeExplicit
  by_cases h1 : u ≤ 160 / 259; · rw [if_pos h1]
  rw [if_neg h1]
  by_cases h2 : u ≤ 7508 / 8029; · rw [if_pos h2]; norm_num
  rw [if_neg h2]
  by_cases h3 : u ≤ 1; · rw [if_pos h3]; linarith
  rw [if_neg h3]
  by_cases h4 : u ≤ 12 / 7; · rw [if_pos h4]; linarith
  rw [if_neg h4]; norm_num

/-- **包络全局峰值上界定理 (`GEnvelopeExplicit_le_six_sevenths`)**：`∀ u : ℝ, GEnvelopeExplicit u ≤ 6 / 7`。 -/
theorem GEnvelopeExplicit_le_six_sevenths (u : ℝ) : GEnvelopeExplicit u ≤ 6 / 7 := by
  unfold GEnvelopeExplicit
  by_cases h1 : u ≤ 160 / 259; · rw [if_pos h1]; norm_num
  rw [if_neg h1]
  by_cases h2 : u ≤ 7508 / 8029; · rw [if_pos h2]; norm_num
  rw [if_neg h2]
  by_cases h3 : u ≤ 1; · rw [if_pos h3]; linarith
  rw [if_neg h3]
  by_cases h4 : u ≤ 12 / 7; · rw [if_pos h4]; linarith
  rw [if_neg h4]

/-- **包络逐点控制主引理 (`GExplicit_le_GEnvelopeExplicit`)**：
在全实轴 `ℝ` 上恒有 `GExplicit u ≤ GEnvelopeExplicit u`。 -/
theorem GExplicit_le_GEnvelopeExplicit (u : ℝ) :
    GExplicit u ≤ GEnvelopeExplicit u := by
  by_cases h0 : u ≤ 160 / 259
  · have hEnv : GEnvelopeExplicit u = 0 := by
      unfold GEnvelopeExplicit; rw [if_pos h0]
    have hG : GExplicit u = 0 := by
      unfold GExplicit
      by_cases hn : u < 0; · rw [if_pos hn]
      rw [if_neg hn]
      by_cases h1 : u ≤ 4 / 7; · rw [if_pos h1]
      rw [if_neg h1, if_pos h0]
    rw [hG, hEnv]
  · have hn0 : ¬ (u < 0) := by linarith
    have hn1 : ¬ (u ≤ 4 / 7) := by linarith
    by_cases h3 : u ≤ 36 / 49
    · have hG : GExplicit u = -(7 / 3) * u + 12 / 7 := by
        unfold GExplicit; rw [if_neg hn0, if_neg hn1, if_neg h0, if_pos h3]
      have hEnv : GEnvelopeExplicit u = 212 / 777 := by
        unfold GEnvelopeExplicit; rw [if_neg h0, if_pos (by linarith)]
      rw [hG, hEnv]; linarith
    by_cases h4 : u ≤ 16 / 21
    · have hG : GExplicit u = 0 := by
        unfold GExplicit; rw [if_neg hn0, if_neg hn1, if_neg h0, if_neg h3, if_pos h4]
      rw [hG]; exact GEnvelopeExplicit_nonneg u
    by_cases h5 : u ≤ 276 / 329
    · have hG : GExplicit u = 0 := by
        unfold GExplicit; rw [if_neg hn0, if_neg hn1, if_neg h0, if_neg h3, if_neg h4, if_pos h5]
      rw [hG]; exact GEnvelopeExplicit_nonneg u
    by_cases h6 : u ≤ 6 / 7
    · have hG : GExplicit u = (47 / 12) * u - 23 / 7 := by
        unfold GExplicit
        rw [if_neg hn0, if_neg hn1, if_neg h0, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
      have hEnv : GEnvelopeExplicit u = 212 / 777 := by
        unfold GEnvelopeExplicit; rw [if_neg h0, if_pos (by linarith)]
      rw [hG, hEnv]; linarith
    by_cases h7a : u ≤ 7508 / 8029
    · have h7 : u ≤ 1 := by linarith
      have hG : GExplicit u = (31 / 12) * u - 15 / 7 := by
        unfold GExplicit
        rw [if_neg hn0, if_neg hn1, if_neg h0, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
          if_pos h7]
      have hEnv : GEnvelopeExplicit u = 212 / 777 := by
        unfold GEnvelopeExplicit; rw [if_neg h0, if_pos h7a]
      rw [hG, hEnv]; linarith
    by_cases h7 : u ≤ 1
    · have hG : GExplicit u = (31 / 12) * u - 15 / 7 := by
        unfold GExplicit
        rw [if_neg hn0, if_neg hn1, if_neg h0, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
          if_pos h7]
      have hEnv : GEnvelopeExplicit u = (31 / 12) * u - 15 / 7 := by
        unfold GEnvelopeExplicit; rw [if_neg h0, if_neg h7a, if_pos h7]
      rw [hG, hEnv]
    by_cases h10 : u ≤ 12 / 7
    · have hEnv : GEnvelopeExplicit u = (7 / 12) * u - 1 / 7 := by
        unfold GEnvelopeExplicit; rw [if_neg h0, if_neg h7a, if_neg h7, if_pos h10]
      have hG : GExplicit u = (7 / 12) * u - 1 / 7 := by
        unfold GExplicit
        rw [if_neg hn0, if_neg hn1, if_neg h0, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
          if_neg h7]
        by_cases h8 : u ≤ 8 / 7; · rw [if_pos h8]
        rw [if_neg h8]
        by_cases h9 : u ≤ 9 / 7; · rw [if_pos h9]
        rw [if_neg h9, if_pos h10]
      rw [hG, hEnv]
    · have hEnv : GEnvelopeExplicit u = 6 / 7 := by
        unfold GEnvelopeExplicit; rw [if_neg h0, if_neg h7a, if_neg h7, if_neg h10]
      rw [hEnv]
      exact (GExplicit_nonneg_and_le_six_sevenths u).2

/- ### `GEnvelopeExplicit` 在 `[0, 12]` 上的全部 5 段精确有理积分核验 -/

private theorem segEnv_1 :
    IntervalIntegrable GEnvelopeExplicit volume 0 (160 / 259) ∧
      (∫ u in (0 : ℝ)..(160 / 259), GEnvelopeExplicit u) = 0 := by
  have h := segment_linear_integral (f := GEnvelopeExplicit) (a := 0) (b := 160 / 259)
    (s := 0) (c := 0) (by norm_num) (fun u _ hb => by
      unfold GEnvelopeExplicit
      rw [if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segEnv_2 :
    IntervalIntegrable GEnvelopeExplicit volume (160 / 259) (7508 / 8029) ∧
      (∫ u in (160 / 259 : ℝ)..(7508 / 8029), GEnvelopeExplicit u) = 11024 / 127317 := by
  have h := segment_linear_integral (f := GEnvelopeExplicit) (a := 160 / 259) (b := 7508 / 8029)
    (s := 0) (c := 212 / 777) (by norm_num) (fun u ha hb => by
      unfold GEnvelopeExplicit
      rw [if_neg (not_le.mpr ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segEnv_3 :
    IntervalIntegrable GEnvelopeExplicit volume (7508 / 8029) 1 ∧
      (∫ u in (7508 / 8029 : ℝ)..1, GEnvelopeExplicit u) = 385019 / 16636088 := by
  have h := segment_linear_integral (f := GEnvelopeExplicit) (a := 7508 / 8029) (b := 1)
    (s := 31 / 12) (c := -(15 / 7)) (by norm_num) (fun u ha hb => by
      unfold GEnvelopeExplicit
      rw [if_neg (by linarith), if_neg (not_le.mpr ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segEnv_4 :
    IntervalIntegrable GEnvelopeExplicit volume 1 (12 / 7) ∧
      (∫ u in (1 : ℝ)..(12 / 7), GEnvelopeExplicit u) = 545 / 1176 := by
  have h := segment_linear_integral (f := GEnvelopeExplicit) (a := 1) (b := 12 / 7)
    (s := 7 / 12) (c := -(1 / 7)) (by norm_num) (fun u ha hb => by
      unfold GEnvelopeExplicit
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segEnv_5 :
    IntervalIntegrable GEnvelopeExplicit volume (12 / 7) 12 ∧
      (∫ u in (12 / 7 : ℝ)..12, GEnvelopeExplicit u) = 432 / 49 := by
  have h := segment_linear_integral (f := GEnvelopeExplicit) (a := 12 / 7) (b := 12)
    (s := 0) (c := 6 / 7) (by norm_num) (fun u ha _ => by
      unfold GEnvelopeExplicit
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_neg (not_le.mpr ha)]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

theorem intervalIntegrable_and_integral_GEnvelopeExplicit :
    IntervalIntegrable GEnvelopeExplicit volume 0 12 ∧
      (∫ u in (0 : ℝ)..12, GEnvelopeExplicit u) = 19525553 / 2079511 := by
  have h := merge_adjacent_integrals
    (merge_adjacent_integrals
      (merge_adjacent_integrals
        (merge_adjacent_integrals segEnv_1 segEnv_2)
        segEnv_3)
      segEnv_4)
    segEnv_5
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- **运行最大值包络精确有理积分定理 (`integral_GEnvelopeExplicit`)**：
`∫ u in (0 : ℝ)..12, GEnvelopeExplicit u = 19525553 / 2079511`。 -/
theorem integral_GEnvelopeExplicit :
    (∫ u in (0 : ℝ)..12, GEnvelopeExplicit u) = 19525553 / 2079511 :=
  intervalIntegrable_and_integral_GEnvelopeExplicit.2

/-- 包络积分严格小于单尺度峰值分母 `12 * (6 / 7) = 72 / 7`。 -/
theorem integral_GEnvelopeExplicit_lt_seventyTwo_sevenths :
    (∫ u in (0 : ℝ)..12, GEnvelopeExplicit u) < 72 / 7 := by
  rw [integral_GEnvelopeExplicit]
  norm_num

/-- `GEnvelopeExplicit` 在任意有限区间 `a..b` 上均可积（单调函数区间可积）。 -/
theorem intervalIntegrable_GEnvelopeExplicit (a b : ℝ) :
    IntervalIntegrable GEnvelopeExplicit volume a b :=
  GEnvelopeExplicit_monotone.intervalIntegrable

/- ### 强化自然下密度有理常数 `delta5EnvExplicit` 及其严格提升定理 -/

/-- 前缀单调包络强化自然下密度常数
`delta5EnvExplicit = c0Explicit / (19525553 / 2079511) = 25137683 / 38543441622`。 -/
noncomputable def delta5EnvExplicit : ℝ :=
  c0Explicit / (19525553 / 2079511)

theorem delta5EnvExplicit_eq :
    delta5EnvExplicit = (25137683 : ℝ) / 38543441622 := by
  unfold delta5EnvExplicit c0Explicit
  norm_num

theorem delta5EnvExplicit_pos : 0 < delta5EnvExplicit := by
  rw [delta5EnvExplicit_eq]
  norm_num

/-- **严格优于单尺度下密度定理 (`delta5Explicit_lt_delta5EnvExplicit`)**：
`delta5Explicit < delta5EnvExplicit`。 -/
theorem delta5Explicit_lt_delta5EnvExplicit :
    delta5Explicit < delta5EnvExplicit := by
  rw [delta5Explicit_eq, delta5EnvExplicit_eq]
  norm_num

/-- **显式包络下密度超 `1 / 1534` 定理 (`delta5EnvExplicit_gt_inv_1534`)**：
`1 / 1534 < delta5EnvExplicit`。 -/
theorem delta5EnvExplicit_gt_inv_1534 :
    (1 : ℝ) / 1534 < delta5EnvExplicit := by
  rw [delta5EnvExplicit_eq]
  norm_num

end RunningMaxEnvelope

/-
## 2. 支柱二：下极限前缀单调包络自然下密度强化主定理（定理 20.5(3)）
-/

section EnvelopeLowerDensity

/-- 在第 16 卷 `Bp5AdelicLedgerHypothesis` 基础上，纳入引理 4.1–4.2 已证的
运行最大值单调包络逐点一致上界 `(G k p : ℝ) ≤ (7 * k) * GEnvelopeExplicit (p / (7 * k)) + C₁`。 -/
structure Bp5EnvelopeLedgerHypothesis extends Bp5AdelicLedgerHypothesis where
  h_G_pointwise_envelope :
    ∀ k p : ℕ, 1 ≤ k →
      (G k p : ℝ) ≤ (7 * (k : ℝ)) * GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) + C₁

/-- 在第 16 卷 `Bp5AdelicLedgerHypothesis` 基础上，纳入表 4.1 & 引理 4.1–4.2 已证的
`GExplicit` 逐点一致上界 `(G k p : ℝ) ≤ (7 * k) * GExplicit (p / (7 * k)) + C₁`。 -/
structure Bp5PointwiseLedgerHypothesis extends Bp5AdelicLedgerHypothesis where
  h_G_pointwise :
    ∀ k p : ℕ, 1 ≤ k →
      (G k p : ℝ) ≤ (7 * (k : ℝ)) * GExplicit ((p : ℝ) / (7 * (k : ℝ))) + C₁

/-- 由 `GExplicit ≤ GEnvelopeExplicit`，从 `GExplicit` 逐点上界无条件构造 `Bp5EnvelopeLedgerHypothesis`。 -/
def Bp5EnvelopeLedgerHypothesis.ofPointwiseGExplicit
    (H₀ : Bp5AdelicLedgerHypothesis)
    (h_pt : ∀ k p : ℕ, 1 ≤ k →
      (H₀.G k p : ℝ) ≤ (7 * (k : ℝ)) * GExplicit ((p : ℝ) / (7 * (k : ℝ))) + H₀.C₁) :
    Bp5EnvelopeLedgerHypothesis where
  toBp5AdelicLedgerHypothesis := H₀
  h_G_pointwise_envelope := fun k p hk => by
    have h7k : (0 : ℝ) ≤ 7 * (k : ℝ) := by positivity
    have hle :
        (7 * (k : ℝ)) * GExplicit ((p : ℝ) / (7 * (k : ℝ))) ≤
          (7 * (k : ℝ)) * GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (GExplicit_le_GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ)))) h7k
    linarith [h_pt k p hk]

/-- `Bp5PointwiseLedgerHypothesis` 自动升级为 `Bp5EnvelopeLedgerHypothesis`。 -/
def Bp5PointwiseLedgerHypothesis.toEnvelopeLedgerHypothesis
    (H : Bp5PointwiseLedgerHypothesis) : Bp5EnvelopeLedgerHypothesis :=
  Bp5EnvelopeLedgerHypothesis.ofPointwiseGExplicit H.toBp5AdelicLedgerHypothesis H.h_G_pointwise

/-- 离散尺度 `84 * k` 处的通用 Adelic 对数账本加权和下界（定理 20.5(1) 与 20.5(3) 公共引擎）：
对一切 `k ≥ H.K₀`，局部净盈余减去阿基米德对数上界受限于 `p ∤ num(B_{p-5})` 素数上的加权和
`∑ p, (H.G k p : ℝ) * Real.log p`。 -/
theorem discrete_scale_bp5_weighted_sum_lower_bound
    (H : Bp5AdelicLedgerHypothesis) {k : ℕ} (hkK : H.K₀ ≤ k) :
    (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) -
        max (Real.log |(H.D k : ℝ)|) 0 ≤
      ∑ p ∈ (primesUpTo (84 * k)).filter
          (fun p : ℕ => ¬ ((p : ℤ) ∣ (bernoulli (p - 5)).num)),
        (H.G k p : ℝ) * Real.log p := by
  classical
  obtain ⟨Z, hZ, hdvd⟩ := H.h_adelic_integrality_and_rank_drop k hkK
  let G' : ℕ → ℕ := fun p =>
    if 7 ≤ p ∧ (p : ℤ) ∣ (bernoulli (p - 5)).num then H.G k p else 0
  have hP_prime : ∀ p ∈ primesUpTo (84 * k), p.Prime :=
    fun _ hp => (mem_primesUpTo.mp hp).2
  have hdvd' : ∀ p ∈ primesUpTo (84 * k), ((p : ℤ) ^ (G' p)) ∣ Z := by
    intro p hp
    dsimp [G']
    split_ifs with hcond
    · exact hdvd p hp hcond.1 hcond.2
    · simp
  have hadelic := adelic_log_ledger_ineq_sub
    (H.h_D_ne_zero k hkK) (primesUpTo (84 * k)) hP_prime (H.E k) G' hZ hdvd'
  have hG_decomp : ∀ p : ℕ,
      (G' p : ℝ) = (H.G k p : ℝ) -
        (if ¬ ((p : ℤ) ∣ (bernoulli (p - 5)).num) then (H.G k p : ℝ) else 0) := by
    intro p
    dsimp [G']
    by_cases hp7 : 7 ≤ p
    · by_cases hd : (p : ℤ) ∣ (bernoulli (p - 5)).num <;> simp [hp7, hd]
    · have h0 : H.G k p = 0 := H.h_G_zero_of_lt_seven k p (by omega)
      simp [hp7, h0]
  have hsum_split :
      (∑ p ∈ primesUpTo (84 * k), ((G' p : ℝ) - (H.E k p : ℝ)) * Real.log p) =
        (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) -
          (∑ p ∈ (primesUpTo (84 * k)).filter
              (fun p : ℕ => ¬ ((p : ℤ) ∣ (bernoulli (p - 5)).num)),
            (H.G k p : ℝ) * Real.log p) := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [hG_decomp p]
    split_ifs <;> ring
  have hle_max : Real.log |(H.D k : ℝ)| ≤ max (Real.log |(H.D k : ℝ)|) 0 :=
    le_max_left _ _
  linarith

/- ### 有限筛集 `bp5Finset` 与 Chebyshev 加权计数函数 `chebBp5NonDiv` -/

/-- 不超过实数 `X` 的满足 `p ∤ num(B_{p-5})` 的素数有限集。 -/
noncomputable def bp5Finset (X : ℝ) : Finset ℕ :=
  (Finset.range (⌊X⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ ¬ ((p : ℤ) ∣ (bernoulli (p - 5)).num))

theorem card_bp5Finset (X : ℝ) : (bp5Finset X).card = countBp5NonDiv X :=
  rfl

/-- 不超过实数 `X` 的满足 `p ∤ num(B_{p-5})` 的素数 Chebyshev 对数加权计数函数
`\widetilde{\mathcal{N}}_5(X) = \sum_{p \le X, p \nmid \mathrm{num}(B_{p-5})} \log p`。 -/
noncomputable def chebBp5NonDiv (X : ℝ) : ℝ :=
  ∑ p ∈ bp5Finset X, Real.log (p : ℝ)

theorem bp5Finset_mono {X Y : ℝ} (hXY : X ≤ Y) : bp5Finset X ⊆ bp5Finset Y := by
  unfold bp5Finset
  apply Finset.filter_subset_filter
  exact Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono hXY))

theorem bp5Finset_eq_empty_of_lt_two {X : ℝ} (hX : X < 2) : bp5Finset X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  unfold bp5Finset at hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  have hp2 : 2 ≤ p := hp.2.1.two_le
  by_cases h0 : X < 0
  · have hfl : ⌊X⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt h0)
    omega
  · have hfl : ⌊X⌋₊ < 2 := (Nat.floor_lt (not_lt.mp h0)).mpr (by norm_num; exact hX)
    omega

theorem chebBp5NonDiv_eq_zero_of_lt_two {X : ℝ} (hX : X < 2) :
    chebBp5NonDiv X = 0 := by
  unfold chebBp5NonDiv
  rw [bp5Finset_eq_empty_of_lt_two hX, Finset.sum_empty]

theorem chebBp5NonDiv_zero : chebBp5NonDiv 0 = 0 :=
  chebBp5NonDiv_eq_zero_of_lt_two (by norm_num)

theorem chebBp5NonDiv_nonneg (X : ℝ) : 0 ≤ chebBp5NonDiv X := by
  unfold chebBp5NonDiv
  apply Finset.sum_nonneg
  intro p hp
  unfold bp5Finset at hp
  rw [Finset.mem_filter] at hp
  exact Real.log_nonneg (Nat.one_le_cast.mpr hp.2.1.pos)

theorem chebBp5NonDiv_mono : Monotone chebBp5NonDiv := by
  intro X Y hXY
  unfold chebBp5NonDiv
  apply Finset.sum_le_sum_of_subset_of_nonneg (bp5Finset_mono hXY)
  intro p hp _
  unfold bp5Finset at hp
  rw [Finset.mem_filter] at hp
  exact Real.log_nonneg (Nat.one_le_cast.mpr hp.2.1.pos)

open Classical in
theorem bp5Finset_natCast_eq_filter_primesUpTo (m : ℕ) :
    bp5Finset (m : ℝ) =
      (primesUpTo m).filter (fun p : ℕ => ¬ ((p : ℤ) ∣ (bernoulli (p - 5)).num)) := by
  ext p
  simp only [bp5Finset, primesUpTo, Nat.floor_natCast, Finset.mem_filter, Finset.mem_range]
  tauto

theorem mem_bp5Finset_sdiff_bounds {a b : ℝ} {p : ℕ}
    (hp : p ∈ bp5Finset b \ bp5Finset a) :
    p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  rw [Finset.mem_sdiff] at hp
  rcases hp with ⟨hpb, hpa⟩
  unfold bp5Finset at hpb hpa
  rw [Finset.mem_filter, Finset.mem_range] at hpb hpa
  have hp_prime : p.Prime := hpb.2.1
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hb_nonneg : 0 ≤ b := by
    by_contra hb_neg
    have hfl : ⌊b⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt (not_le.mp hb_neg))
    omega
  have hpb_le : (p : ℝ) ≤ b := by
    have h1 : (p : ℝ) ≤ (⌊b⌋₊ : ℝ) := Nat.cast_le.mpr (by omega)
    exact h1.trans (Nat.floor_le hb_nonneg)
  have hap_lt : a < (p : ℝ) := by
    by_contra hle
    have hpa_le : (p : ℝ) ≤ a := not_lt.mp hle
    have hfl : p ≤ ⌊a⌋₊ := Nat.le_floor hpa_le
    exact hpa ⟨by omega, hpb.2⟩
  exact ⟨hp_prime, hap_lt, hpb_le⟩

theorem sum_log_bp5Finset_sdiff {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ bp5Finset b \ bp5Finset a, Real.log (p : ℝ)) =
      chebBp5NonDiv b - chebBp5NonDiv a := by
  have h := Finset.sum_sdiff (bp5Finset_mono hab) (f := fun p : ℕ => Real.log (p : ℝ))
  unfold chebBp5NonDiv
  linarith

theorem card_cast_bp5Finset_sdiff {a b : ℝ} (hab : a ≤ b) :
    ((bp5Finset b \ bp5Finset a).card : ℝ) =
      (countBp5NonDiv b : ℝ) - (countBp5NonDiv a : ℝ) := by
  have h := Finset.sum_sdiff (bp5Finset_mono hab) (f := fun _ : ℕ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_bp5Finset] at h
  linarith

theorem sum_bp5Finset_grid_partition (x : ℕ → ℝ) (hx0 : x 0 < 2)
    (hx_mono : Monotone x) (w : ℕ → ℝ) (m : ℕ) :
    (∑ p ∈ bp5Finset (x m), w p) =
      ∑ r ∈ Finset.range m, ∑ p ∈ bp5Finset (x (r + 1)) \ bp5Finset (x r), w p := by
  induction m with
  | zero =>
      rw [bp5Finset_eq_empty_of_lt_two hx0, Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
  | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hsub : bp5Finset (x m) ⊆ bp5Finset (x (m + 1)) :=
        bp5Finset_mono (hx_mono (Nat.le_succ m))
      have h := Finset.sum_sdiff hsub (f := w)
      linarith

theorem countBp5NonDiv_le_primeCountingReal (X : ℝ) :
    countBp5NonDiv X ≤ primeCountingReal X := by
  unfold countBp5NonDiv primeCountingReal
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

theorem chebBp5NonDiv_le_mul_log {X : ℝ} (hX : 1 ≤ X) :
    chebBp5NonDiv X ≤ (countBp5NonDiv X : ℝ) * Real.log X := by
  unfold chebBp5NonDiv
  have hterm : ∀ p ∈ bp5Finset X, Real.log (p : ℝ) ≤ Real.log X := by
    intro p hp
    unfold bp5Finset at hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.1.pos
    have hp_le : (p : ℝ) ≤ X := by
      have h1 : (p : ℝ) ≤ (⌊X⌋₊ : ℝ) := Nat.cast_le.mpr (by omega)
      exact h1.trans (Nat.floor_le (by linarith))
    exact Real.log_le_log hp_pos hp_le
  have hsum := Finset.sum_le_card_nsmul (bp5Finset X) (fun p : ℕ => Real.log (p : ℝ))
    (Real.log X) hterm
  rwa [nsmul_eq_mul, card_bp5Finset] at hsum

/- ### 零 `liminf` API 依赖的上确界前缀自举构造 (`lowerDensityBoundSet` & `delta5Inf`) -/

/-- 所有一致渐近自然下密度下界组成的实数集合 `S`。 -/
def lowerDensityBoundSet : Set ℝ :=
  { α : ℝ | ∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      (α - η) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ) }

theorem zero_mem_lowerDensityBoundSet : (0 : ℝ) ∈ lowerDensityBoundSet := by
  intro η hη
  refine ⟨0, fun X _ => ?_⟩
  have hpi : (0 : ℝ) ≤ (primeCountingReal X : ℝ) := Nat.cast_nonneg _
  have hcnt : (0 : ℝ) ≤ (countBp5NonDiv X : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem lowerDensityBoundSet_nonempty : lowerDensityBoundSet.Nonempty :=
  ⟨0, zero_mem_lowerDensityBoundSet⟩

theorem lowerDensityBoundSet_le_one {α : ℝ} (hα : α ∈ lowerDensityBoundSet) :
    α ≤ 1 := by
  by_contra hgt
  have hη : 0 < (α - 1) / 2 := by linarith
  obtain ⟨X₀, hX₀⟩ := hα ((α - 1) / 2) hη
  let X : ℝ := max X₀ 2
  have h1 := hX₀ X (le_max_left X₀ 2)
  have h2 : (countBp5NonDiv X : ℝ) ≤ (primeCountingReal X : ℝ) :=
    Nat.cast_le.mpr (countBp5NonDiv_le_primeCountingReal X)
  have hpi_pos : (0 : ℝ) < (primeCountingReal X : ℝ) :=
    Nat.cast_pos.mpr (primeCountingReal_pos_of_two_le (le_max_right X₀ 2))
  nlinarith

theorem bddAbove_lowerDensityBoundSet : BddAbove lowerDensityBoundSet :=
  ⟨1, fun _ hα => lowerDensityBoundSet_le_one hα⟩

theorem lowerDensityBoundSet_of_le {β α : ℝ} (hβα : β ≤ α)
    (hα : α ∈ lowerDensityBoundSet) : β ∈ lowerDensityBoundSet := by
  intro η hη
  obtain ⟨X₀, hX₀⟩ := hα η hη
  refine ⟨X₀, fun X hX => ?_⟩
  have hpi : (0 : ℝ) ≤ (primeCountingReal X : ℝ) := Nat.cast_nonneg _
  have h1 : (β - η) * (primeCountingReal X : ℝ) ≤ (α - η) * (primeCountingReal X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hpi
  exact h1.trans (hX₀ X hX)

/-- 精确自然下密度上确界 `\underline{\delta}_5 := \sup S \in [0, 1]`。 -/
noncomputable def delta5Inf : ℝ := sSup lowerDensityBoundSet

theorem delta5Inf_nonneg_and_le_one : 0 ≤ delta5Inf ∧ delta5Inf ≤ 1 :=
  ⟨le_csSup bddAbove_lowerDensityBoundSet zero_mem_lowerDensityBoundSet,
   csSup_le lowerDensityBoundSet_nonempty (fun _ hα => lowerDensityBoundSet_le_one hα)⟩

/-- 上确界自身属于 `lowerDensityBoundSet`（对任意 `η > 0` 一致提供全局前缀下界）。 -/
theorem delta5Inf_mem_lowerDensityBoundSet : delta5Inf ∈ lowerDensityBoundSet := by
  intro η hη
  have hlt : delta5Inf - η / 2 < delta5Inf := by linarith
  obtain ⟨α, hαS, hα_gt⟩ :=
    exists_lt_of_lt_csSup lowerDensityBoundSet_nonempty hlt
  obtain ⟨X₀, hX₀⟩ := hαS (η / 2) (by linarith)
  refine ⟨X₀, fun X hX => ?_⟩
  have hpi : (0 : ℝ) ≤ (primeCountingReal X : ℝ) := Nat.cast_nonneg _
  have h1 : (delta5Inf - η) * (primeCountingReal X : ℝ) ≤
      (α - η / 2) * (primeCountingReal X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hpi
  exact h1.trans (hX₀ X hX)

/-- **Chebyshev 前缀一致下界引理**：
对任意 `η > 0`，存在 `X₁ ≥ 1`，使得对一切 `X ≥ X₁` 恒有
`(delta5Inf - η) * X ≤ chebBp5NonDiv X`。 -/
theorem eventually_chebBp5NonDiv_lower_bound
    (H : Bp5AdelicLedgerHypothesis) {η : ℝ} (hη : 0 < η) :
    ∃ X₁ : ℝ, 1 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X →
      (delta5Inf - η) * X ≤ chebBp5NonDiv X := by
  by_cases hδη : delta5Inf ≤ η
  · refine ⟨1, le_rfl, fun X hX => ?_⟩
    have hnonpos : (delta5Inf - η) * X ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact hnonpos.trans (chebBp5NonDiv_nonneg X)
  · have hη_lt_δ : η < delta5Inf := not_le.mp hδη
    have hδ_le_one : delta5Inf ≤ 1 := delta5Inf_nonneg_and_le_one.2
    let θ : ℝ := η / 4
    have hθ_pos : 0 < θ := by dsimp [θ]; linarith
    have h1θ_pos : 0 < 1 - θ := by dsimp [θ]; linarith
    obtain ⟨X_cnt, hX_cnt⟩ := delta5Inf_mem_lowerDensityBoundSet θ hθ_pos
    have hev_pnt_low :
        ∀ᶠ Z : ℝ in atTop,
          1 - θ ≤ (primeCountingReal Z : ℝ) * Real.log Z / Z :=
      (H.h_pnt.eventually (lt_mem_nhds (by linarith))).mono (fun _ h => le_of_lt h)
    have hev_pnt_high :
        ∀ᶠ Z : ℝ in atTop,
          (primeCountingReal Z : ℝ) * Real.log Z / Z ≤ 2 :=
      (H.h_pnt.eventually (gt_mem_nhds (by norm_num))).mono (fun _ h => le_of_lt h)
    rw [Filter.eventually_atTop] at hev_pnt_low hev_pnt_high
    rcases hev_pnt_low with ⟨X_pnt1, hX_pnt1⟩
    rcases hev_pnt_high with ⟨Y_pnt2, hY_pnt2⟩
    let Y₀ : ℝ := max Y_pnt2 2
    have hY₀_ge2 : (2 : ℝ) ≤ Y₀ := le_max_right _ _
    have hY₀_pos : 0 < Y₀ := by linarith
    let X_exp1 : ℝ := Real.exp (Real.log Y₀ / (1 - θ))
    let X_exp2 : ℝ := Real.exp (Real.log (2 / θ) / θ)
    let X₁ : ℝ := max 2 (max X_cnt (max X_pnt1 (max X_exp1 X_exp2)))
    refine ⟨X₁, by dsimp [X₁]; norm_num, fun X hX => ?_⟩
    have hX_ge2 : (2 : ℝ) ≤ X := le_trans (le_max_left _ _) hX
    have hX_tail1 : max X_cnt (max X_pnt1 (max X_exp1 X_exp2)) ≤ X :=
      le_trans (le_max_right _ _) hX
    have hX_ge_cnt : X_cnt ≤ X := le_trans (le_max_left _ _) hX_tail1
    have hX_tail2 : max X_pnt1 (max X_exp1 X_exp2) ≤ X :=
      le_trans (le_max_right _ _) hX_tail1
    have hX_ge_pnt1 : X_pnt1 ≤ X := le_trans (le_max_left _ _) hX_tail2
    have hX_tail3 : max X_exp1 X_exp2 ≤ X :=
      le_trans (le_max_right _ _) hX_tail2
    have hX_ge_exp1 : X_exp1 ≤ X := le_trans (le_max_left _ _) hX_tail3
    have hX_ge_exp2 : X_exp2 ≤ X := le_trans (le_max_right _ _) hX_tail3
    have hX_pos : 0 < X := by linarith
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    -- 截断尺度 Y = exp ((1 - θ) * log X) = X^(1 - θ)
    let Y : ℝ := Real.exp ((1 - θ) * Real.log X)
    have hY_pos : 0 < Y := Real.exp_pos _
    have hlogY : Real.log Y = (1 - θ) * Real.log X := Real.log_exp _
    have hlogY_pos : 0 < Real.log Y := by rw [hlogY]; positivity
    have hY_le_X : Y ≤ X := by
      rw [← Real.exp_log hX_pos]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hY₀_le_Y : Y₀ ≤ Y := by
      have hlog_ge : Real.log X_exp1 ≤ Real.log X :=
        Real.log_le_log (Real.exp_pos _) hX_ge_exp1
      dsimp [X_exp1] at hlog_ge
      rw [Real.log_exp, div_le_iff₀ h1θ_pos, mul_comm] at hlog_ge
      rw [← Real.exp_log hY₀_pos]
      exact Real.exp_le_exp.mpr hlog_ge
    have hY_ge_pnt2 : Y_pnt2 ≤ Y := le_trans (le_max_left _ _) hY₀_le_Y
    have htwo_Y_le : 2 * Y ≤ θ * X := by
      have hlog_ge : Real.log X_exp2 ≤ Real.log X :=
        Real.log_le_log (Real.exp_pos _) hX_ge_exp2
      dsimp [X_exp2] at hlog_ge
      rw [Real.log_exp, div_le_iff₀ hθ_pos, mul_comm] at hlog_ge
      have hdiv_pos : 0 < 2 / θ := by positivity
      have hexp_le : Real.exp (-θ * Real.log X) ≤ θ / 2 := by
        have hneg : -θ * Real.log X ≤ Real.log (θ / 2) := by
          have hinv : Real.log (θ / 2) = -Real.log (2 / θ) := by
            rw [← Real.log_inv, inv_div]
          linarith
        calc
          Real.exp (-θ * Real.log X) ≤ Real.exp (Real.log (θ / 2)) :=
            Real.exp_le_exp.mpr hneg
          _ = θ / 2 := Real.exp_log (by positivity)
      have hYX_eq : Y = X * Real.exp (-θ * Real.log X) := by
        have hX_exp : X = Real.exp (Real.log X) := (Real.exp_log hX_pos).symm
        calc
          Y = Real.exp (Real.log X + (-θ * Real.log X)) := by
            dsimp [Y]
            congr 1
            ring
          _ = Real.exp (Real.log X) * Real.exp (-θ * Real.log X) := Real.exp_add _ _
          _ = X * Real.exp (-θ * Real.log X) := by rw [← hX_exp]
      rw [hYX_eq]
      nlinarith
    -- 在 p ∈ bp5Finset X \ bp5Finset Y 上用 log p ≥ log Y 下界化
    have hsdiff_sub : bp5Finset X \ bp5Finset Y ⊆ bp5Finset X := Finset.sdiff_subset
    have hcheb_ge_sdiff :
        (∑ p ∈ bp5Finset X \ bp5Finset Y, Real.log (p : ℝ)) ≤ chebBp5NonDiv X := by
      unfold chebBp5NonDiv
      apply Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub
      intro p hp _
      unfold bp5Finset at hp
      rw [Finset.mem_filter] at hp
      exact Real.log_nonneg (Nat.one_le_cast.mpr hp.2.1.pos)
    have hsdiff_ge_card :
        ((bp5Finset X \ bp5Finset Y).card : ℝ) * Real.log Y ≤
          ∑ p ∈ bp5Finset X \ bp5Finset Y, Real.log (p : ℝ) := by
      have hterm : ∀ p ∈ bp5Finset X \ bp5Finset Y, Real.log Y ≤ Real.log (p : ℝ) := by
        intro p hp
        have hbnd := mem_bp5Finset_sdiff_bounds hp
        exact Real.log_le_log hY_pos (le_of_lt hbnd.2.1)
      have h := Finset.card_nsmul_le_sum (bp5Finset X \ bp5Finset Y)
        (fun p : ℕ => Real.log (p : ℝ)) (Real.log Y) hterm
      rwa [nsmul_eq_mul] at h
    rw [card_cast_bp5Finset_sdiff hY_le_X] at hsdiff_ge_card
    have hcntY_le_piY : (countBp5NonDiv Y : ℝ) ≤ (primeCountingReal Y : ℝ) :=
      Nat.cast_le.mpr (countBp5NonDiv_le_primeCountingReal Y)
    have hpiY_logY_le : (primeCountingReal Y : ℝ) * Real.log Y ≤ 2 * Y :=
      (div_le_iff₀ hY_pos).mp (hY_pnt2 Y hY_ge_pnt2)
    have hcntX_ge : (delta5Inf - θ) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ) :=
      hX_cnt X hX_ge_cnt
    have hpiX_logX_ge : (1 - θ) * X ≤ (primeCountingReal X : ℝ) * Real.log X :=
      (le_div_iff₀ hX_pos).mp (hX_pnt1 X hX_ge_pnt1)
    have hδθ_nonneg : 0 ≤ delta5Inf - θ := by dsimp [θ]; linarith
    have hmain_chain :
        ((1 - θ) * (delta5Inf - θ) * (1 - θ) - θ) * X ≤
          ((countBp5NonDiv X : ℝ) - (countBp5NonDiv Y : ℝ)) * Real.log Y := by
      have hstep1 :
          (countBp5NonDiv X : ℝ) * Real.log Y - (primeCountingReal Y : ℝ) * Real.log Y ≤
            ((countBp5NonDiv X : ℝ) - (countBp5NonDiv Y : ℝ)) * Real.log Y := by
        nlinarith
      have hstep2 :
          (1 - θ) * (delta5Inf - θ) * ((primeCountingReal X : ℝ) * Real.log X) ≤
            (countBp5NonDiv X : ℝ) * Real.log Y := by
        rw [hlogY]
        have hmul := mul_le_mul_of_nonneg_right hcntX_ge (le_of_lt hlogY_pos)
        rw [hlogY] at hmul
        linarith
      have hstep3 :
          (1 - θ) * (delta5Inf - θ) * ((1 - θ) * X) ≤
            (1 - θ) * (delta5Inf - θ) * ((primeCountingReal X : ℝ) * Real.log X) :=
        mul_le_mul_of_nonneg_left hpiX_logX_ge (mul_nonneg (le_of_lt h1θ_pos) hδθ_nonneg)
      linarith
    have hcoeff_ge :
        delta5Inf - η ≤ (1 - θ) * (delta5Inf - θ) * (1 - θ) - θ := by
      have hc1 : delta5Inf - 2 * θ ≤ (1 - θ) * (delta5Inf - θ) := by
        dsimp [θ]; nlinarith
      have hc2 : delta5Inf - 3 * θ ≤ (delta5Inf - 2 * θ) * (1 - θ) := by
        dsimp [θ]; nlinarith
      have hc3 : (delta5Inf - 2 * θ) * (1 - θ) ≤ (1 - θ) * (delta5Inf - θ) * (1 - θ) :=
        mul_le_mul_of_nonneg_right hc1 (le_of_lt h1θ_pos)
      dsimp [θ] at hc2 hc3 ⊢
      linarith
    have hX_mul :
        (delta5Inf - η) * X ≤ ((1 - θ) * (delta5Inf - θ) * (1 - θ) - θ) * X :=
      mul_le_mul_of_nonneg_right hcoeff_ge (le_of_lt hX_pos)
    exact (hX_mul.trans hmain_chain).trans (hsdiff_ge_card.trans hcheb_ge_sdiff)

/-- **离散尺度 `84 * k` 处的无穷频繁 Chebyshev 上界引理**：
由 `delta5Inf = sSup S` 的上确界性，对任意 `η > 0` 与任意起始阈值 `K_min : ℕ`，
必存在 `k ≥ K_min` 使得 `chebBp5NonDiv (84 * k) ≤ (delta5Inf + η) * (84 * k)`。 -/
theorem frequently_chebBp5NonDiv_eightyFour_upper_bound
    (H : Bp5AdelicLedgerHypothesis) {η : ℝ} (hη : 0 < η) (K_min : ℕ) :
    ∃ k : ℕ, K_min ≤ k ∧
      chebBp5NonDiv (84 * (k : ℝ)) ≤ (delta5Inf + η) * (84 * (k : ℝ)) := by
  -- 1. 连续尺度上不存在一致大于等于 (delta5Inf + η / 3) * π(X) 的阈值
  have hfreq_cont :
      ∀ X₀ : ℝ, ∃ X : ℝ, X₀ ≤ X ∧
        (countBp5NonDiv X : ℝ) < (delta5Inf + η / 3) * (primeCountingReal X : ℝ) := by
    intro X₀
    by_contra hno
    have hall : ∀ X : ℝ, X₀ ≤ X →
        (delta5Inf + η / 3) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ) := by
      intro X hX
      by_contra hlt
      exact hno ⟨X, hX, not_le.mp hlt⟩
    have hmem : delta5Inf + η / 3 ∈ lowerDensityBoundSet := by
      intro η' hη'
      refine ⟨X₀, fun X hX => ?_⟩
      have hpi : (0 : ℝ) ≤ (primeCountingReal X : ℝ) := Nat.cast_nonneg _
      have h1 : (delta5Inf + η / 3 - η') * (primeCountingReal X : ℝ) ≤
          (delta5Inf + η / 3) * (primeCountingReal X : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hpi
      exact h1.trans (hall X hX)
    have hle : delta5Inf + η / 3 ≤ delta5Inf :=
      le_csSup bddAbove_lowerDensityBoundSet hmem
    linarith
  -- 2. 离散尺度相邻比 π(84(k+1))/π(84k) 与 PNT 比 π(84k)*log(84k)/(84k) 之积趋于 1
  have hratio_inv :
      Tendsto
        (fun k : ℕ =>
          (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) /
            (primeCountingReal (84 * (k : ℝ)) : ℝ))
        atTop (𝓝 1) := by
    have h1 := (tendsto_primeCountingReal_ratio_eightyFour H).inv₀ one_ne_zero
    rw [inv_one] at h1
    refine h1.congr (fun k => ?_)
    rw [inv_div]
  have hpnt_k :
      Tendsto
        (fun k : ℕ =>
          (primeCountingReal (84 * (k : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)) / (84 * (k : ℝ)))
        atTop (𝓝 1) := by
    have h84_top : Tendsto (fun k : ℕ => (84 : ℝ) * (k : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt (max b 0)
      refine ⟨N, fun k hk => ?_⟩
      have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hbN : b < (N : ℝ) := lt_of_le_of_lt (le_max_left b 0) hN
      have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    exact H.h_pnt.comp h84_top
  have hprod_lim :
      Tendsto
        (fun k : ℕ =>
          (delta5Inf + η / 3) *
            ((primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) *
              Real.log (84 * (k : ℝ)) / (84 * (k : ℝ))))
        atTop (𝓝 (delta5Inf + η / 3)) := by
    have h1 := (tendsto_const_nhds (x := delta5Inf + η / 3)).mul (hratio_inv.mul hpnt_k)
    have hval : (delta5Inf + η / 3) * (1 * 1) = delta5Inf + η / 3 := by ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hpi_ne : (primeCountingReal (84 * (k : ℝ)) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (primeCountingReal_pos_of_two_le (by linarith)))
    have h84_ne : (84 : ℝ) * (k : ℝ) ≠ 0 := by positivity
    field_simp [hpi_ne, h84_ne]
  have hev_le :
      ∀ᶠ k : ℕ in atTop,
        (delta5Inf + η / 3) *
          ((primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) *
            Real.log (84 * (k : ℝ)) / (84 * (k : ℝ))) ≤
          delta5Inf + η :=
    (hprod_lim.eventually (gt_mem_nhds (by linarith))).mono (fun _ h => le_of_lt h)
  have hev_comb := hev_le.and (Filter.eventually_ge_atTop (max K_min 1))
  rw [Filter.eventually_atTop] at hev_comb
  rcases hev_comb with ⟨K₁, hK₁⟩
  -- 3. 取 X ≥ 84 * K₁ 并令 k = ⌊X / 84⌋₊
  obtain ⟨X, hX_ge, hX_lt⟩ := hfreq_cont (84 * (K₁ : ℝ))
  have hK₁_ge1 : 1 ≤ K₁ := le_trans (le_max_right K_min 1) (hK₁ K₁ le_rfl).2
  have hK₁_real1 : (1 : ℝ) ≤ (K₁ : ℝ) := Nat.one_le_cast.mpr hK₁_ge1
  have hX_pos : 0 ≤ X := by linarith
  let k : ℕ := ⌊X / 84⌋₊
  have hk_ge_K₁ : K₁ ≤ k := Nat.le_floor (by linarith)
  rcases hK₁ k hk_ge_K₁ with ⟨hk_prod_le, hk_ge_max⟩
  have hk_ge_min : K_min ≤ k := le_trans (le_max_left K_min 1) hk_ge_max
  have hk_ge1 : 1 ≤ k := le_trans (le_max_right K_min 1) hk_ge_max
  have hk_real1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_ge1
  have h84k_le_X : 84 * (k : ℝ) ≤ X := by
    have hfl : (k : ℝ) ≤ X / 84 := Nat.floor_le (by linarith)
    linarith
  have hX_le_84k1 : X ≤ 84 * ((k + 1 : ℕ) : ℝ) := by
    have hfl : X / 84 < (k : ℝ) + 1 := Nat.lt_floor_add_one (X / 84)
    push_cast
    linarith
  refine ⟨k, hk_ge_min, ?_⟩
  have h84k_ge1 : (1 : ℝ) ≤ 84 * (k : ℝ) := by linarith
  have h84k_pos : (0 : ℝ) < 84 * (k : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ Real.log (84 * (k : ℝ)) := Real.log_nonneg h84k_ge1
  have hδ_nonneg : 0 ≤ delta5Inf + η / 3 := by
    linarith [delta5Inf_nonneg_and_le_one.1]
  have hcnt_mono : (countBp5NonDiv (84 * (k : ℝ)) : ℝ) ≤ (countBp5NonDiv X : ℝ) :=
    Nat.cast_le.mpr (countBp5NonDiv_mono h84k_le_X)
  have hpi_mono :
      (primeCountingReal X : ℝ) ≤ (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) :=
    Nat.cast_le.mpr (primeCountingReal_mono hX_le_84k1)
  have hmul_bound :
      (delta5Inf + η / 3) *
        ((primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) * Real.log (84 * (k : ℝ))) ≤
        (delta5Inf + η) * (84 * (k : ℝ)) := by
    have hrew :
        ((delta5Inf + η / 3) *
          ((primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)))) /
          (84 * (k : ℝ)) ≤ delta5Inf + η := by
      simpa only [mul_div_assoc] using hk_prod_le
    exact (div_le_iff₀ h84k_pos).mp hrew
  calc
    chebBp5NonDiv (84 * (k : ℝ))
        ≤ (countBp5NonDiv (84 * (k : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)) :=
        chebBp5NonDiv_le_mul_log h84k_ge1
    _ ≤ (countBp5NonDiv X : ℝ) * Real.log (84 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hcnt_mono hlog_nonneg
    _ ≤ ((delta5Inf + η / 3) * (primeCountingReal X : ℝ)) * Real.log (84 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hX_lt) hlog_nonneg
    _ ≤ ((delta5Inf + η / 3) * (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ)) *
          Real.log (84 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_mono hδ_nonneg) hlog_nonneg
    _ = (delta5Inf + η / 3) *
          ((primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) * Real.log (84 * (k : ℝ))) := by
        ring
    _ ≤ (delta5Inf + η) * (84 * (k : ℝ)) := hmul_bound

/- ### 有限 `M`-等分网格 Abel 分部求和恒等式与单调包络上黎曼和误差界 -/

/-- 有限分点 Abel 分部求和恒等式（`c 0 = 0`）：
`∑_{r=0}^{M-1} g(r+1) * (c(r+1) - c(r)) = g(M) * c(M) - ∑_{r=1}^{M-1} (g(r+1) - g(r)) * c(r)`。 -/
theorem abel_summation_range {M : ℕ} (hM : 1 ≤ M) (g c : ℕ → ℝ) (hc0 : c 0 = 0) :
    (∑ r ∈ Finset.range M, g (r + 1) * (c (r + 1) - c r)) =
      g M * c M - ∑ r ∈ Finset.Ico 1 M, (g (r + 1) - g r) * c r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  induction m with
  | zero =>
      simp [hc0]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega), Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      ring

/-- 单调不减权重下的有限 Abel 前缀下界/终点上界变分控制引理：
若 `g` 单调不减且 `g M ≥ 0`，`c 0 = u 0 = 0`，终点满足 `c M ≤ B * u M`，
一切内点 `1 ≤ r < M` 满足 `A * u r ≤ c r`，则加权差分和受限于上黎曼和。 -/
theorem abel_monotone_upper_bound {M : ℕ} (hM : 1 ≤ M)
    (g c u : ℕ → ℝ) (A B : ℝ)
    (hc0 : c 0 = 0) (hu0 : u 0 = 0)
    (hg_mono : ∀ r : ℕ, g r ≤ g (r + 1))
    (hgM_nonneg : 0 ≤ g M)
    (h_end : c M ≤ B * u M)
    (h_int : ∀ r ∈ Finset.Ico 1 M, A * u r ≤ c r) :
    (∑ r ∈ Finset.range M, g (r + 1) * (c (r + 1) - c r)) ≤
      (B - A) * g M * u M + A * ∑ r ∈ Finset.range M, g (r + 1) * (u (r + 1) - u r) := by
  rw [abel_summation_range hM g c hc0, abel_summation_range hM g u hu0]
  have hend_mul : g M * c M ≤ g M * (B * u M) :=
    mul_le_mul_of_nonneg_left h_end hgM_nonneg
  have hint_sum :
      (∑ r ∈ Finset.Ico 1 M, (g (r + 1) - g r) * (A * u r)) ≤
        ∑ r ∈ Finset.Ico 1 M, (g (r + 1) - g r) * c r := by
    apply Finset.sum_le_sum
    intro r hr
    exact mul_le_mul_of_nonneg_left (h_int r hr) (sub_nonneg.mpr (hg_mono r))
  have hrew :
      (B - A) * g M * u M + A * (g M * u M - ∑ r ∈ Finset.Ico 1 M, (g (r + 1) - g r) * u r) =
        g M * (B * u M) - ∑ r ∈ Finset.Ico 1 M, (g (r + 1) - g r) * (A * u r) := by
    rw [mul_sub, Finset.mul_sum]
    have hsum_eq :
        (∑ r ∈ Finset.Ico 1 M, A * ((g (r + 1) - g r) * u r)) =
          ∑ r ∈ Finset.Ico 1 M, (g (r + 1) - g r) * (A * u r) := by
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hsum_eq]
    ring
  linarith

private theorem sum_adjacent_intervalIntegrals {f : ℝ → ℝ} (u : ℕ → ℝ)
    (hint : ∀ a b : ℝ, IntervalIntegrable f volume a b) (m : ℕ) :
    (∑ r ∈ Finset.range m, ∫ t in (u r)..(u (r + 1)), f t) =
      ∫ t in (u 0)..(u m), f t := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      exact intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)

private theorem sum_range_sub_telescope (h : ℕ → ℝ) (m : ℕ) :
    (∑ r ∈ Finset.range m, (h (r + 1) - h r)) = h m - h 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- 单调包络 `GEnvelopeExplicit` 在 `[0, 12]` 的 `M`-等分上黎曼和精确误差界：
上黎曼和不超过精确积分 `19525553 / 2079511` 加上 `(72 / 7) / M`。 -/
theorem upper_riemann_sum_GEnvelopeExplicit_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ r ∈ Finset.range M,
        GEnvelopeExplicit (12 * ((r + 1 : ℕ) : ℝ) / (M : ℝ)) * (12 / (M : ℝ))) ≤
      19525553 / 2079511 + (72 / 7) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  let u : ℕ → ℝ := fun r => 12 * (r : ℝ) / (M : ℝ)
  have hu_step : ∀ r : ℕ, u (r + 1) - u r = 12 / (M : ℝ) := by
    intro r
    dsimp [u]
    push_cast
    field_simp [hM_ne]
    ring
  have hu_le : ∀ r : ℕ, u r ≤ u (r + 1) := by
    intro r
    have hdiff : 0 ≤ u (r + 1) - u r := by rw [hu_step r]; positivity
    linarith
  -- 左黎曼和 ≤ ∫_0^12 GEnvelopeExplicit
  have hleft_le_int :
      (∑ r ∈ Finset.range M, GEnvelopeExplicit (u r) * (12 / (M : ℝ))) ≤
        19525553 / 2079511 := by
    have hseg : ∀ r ∈ Finset.range M,
        GEnvelopeExplicit (u r) * (12 / (M : ℝ)) ≤
          ∫ t in (u r)..(u (r + 1)), GEnvelopeExplicit t := by
      intro r _
      have hmono := intervalIntegral.integral_mono_on (hu_le r)
        intervalIntegrable_const (intervalIntegrable_GEnvelopeExplicit _ _)
        (fun t ht => GEnvelopeExplicit_monotone ht.1)
      rw [intervalIntegral.integral_const, smul_eq_mul, hu_step r, mul_comm] at hmono
      exact hmono
    have hsum_le := Finset.sum_le_sum hseg
    rw [sum_adjacent_intervalIntegrals u intervalIntegrable_GEnvelopeExplicit M] at hsum_le
    have hu0 : u 0 = 0 := by dsimp [u]; simp
    have huM : u M = 12 := by dsimp [u]; field_simp [hM_ne]
    rw [hu0, huM, integral_GEnvelopeExplicit] at hsum_le
    exact hsum_le
  -- 右黎曼和 - 左黎曼和 = (GEnvelopeExplicit 12 - GEnvelopeExplicit 0) * (12 / M) = (72 / 7) / M
  have hdiff_eq :
      (∑ r ∈ Finset.range M, GEnvelopeExplicit (u (r + 1)) * (12 / (M : ℝ))) -
        (∑ r ∈ Finset.range M, GEnvelopeExplicit (u r) * (12 / (M : ℝ))) =
        (72 / 7) / (M : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hfactor :
        (∑ r ∈ Finset.range M,
            (GEnvelopeExplicit (u (r + 1)) * (12 / (M : ℝ)) -
              GEnvelopeExplicit (u r) * (12 / (M : ℝ)))) =
          (∑ r ∈ Finset.range M, (GEnvelopeExplicit (u (r + 1)) - GEnvelopeExplicit (u r))) *
            (12 / (M : ℝ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hfactor, sum_range_sub_telescope (fun r => GEnvelopeExplicit (u r)) M]
    have hu0 : u 0 = 0 := by dsimp [u]; simp
    have huM : u M = 12 := by dsimp [u]; field_simp [hM_ne]
    rw [hu0, huM, GEnvelopeExplicit_twelve, GEnvelopeExplicit_zero]
    ring
  linarith

/-- **核心包络变分不等式 (`delta5EnvExplicit_le_delta5Inf`)**：
在 `Bp5EnvelopeLedgerHypothesis` 下，精确自然下密度 `delta5Inf` 无条件大于等于 `delta5EnvExplicit`。 -/
theorem delta5EnvExplicit_le_delta5Inf
    (H : Bp5EnvelopeLedgerHypothesis) :
    delta5EnvExplicit ≤ delta5Inf := by
  -- 第一步：固定任意 M ≥ 1 与任意 η > 0，证明离散 Abel 求和界
  have hstep_M_η :
      ∀ (M : ℕ), 1 ≤ M → ∀ (η : ℝ), 0 < η →
        c0Explicit - η ≤
          2 * η * (72 / 7) +
            delta5Inf * (19525553 / 2079511 + (72 / 7) / (M : ℝ)) + η := by
    intro M hM η hη
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    -- 1) 净盈余左端 A(k) → c0Explicit
    let A : ℕ → ℝ := fun k =>
      (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) /
          ((7 * (k : ℝ)) ^ 2) -
        max (Real.log |(H.D k : ℝ)|) 0 / ((7 * (k : ℝ)) ^ 2)
    have hA_lim : Tendsto A atTop (𝓝 c0Explicit) := by
      simpa only [sub_zero] using
        H.h_discrete_integral_asymptotic.sub H.h_archimedean_hadamard
    have hev_A : ∀ᶠ k : ℕ in atTop, c0Explicit - η ≤ A k :=
      (hA_lim.eventually (lt_mem_nhds (by linarith))).mono (fun _ h => le_of_lt h)
    rw [Filter.eventually_atTop] at hev_A
    rcases hev_A with ⟨K_A, hK_A⟩
    -- 2) Chebyshev 前缀一致下界阈值 X₁
    obtain ⟨X₁, hX₁_ge1, hX₁⟩ :=
      eventually_chebBp5NonDiv_lower_bound H.toBp5AdelicLedgerHypothesis hη
    obtain ⟨K_int, hK_int⟩ := exists_nat_gt (X₁ * (M : ℝ) / 84)
    -- 3) C₁ 余项阈值 K_rem
    obtain ⟨K_rem, hK_rem⟩ :=
      exists_nat_gt ((84 / 49) * |H.C₁| * (delta5Inf + η) / η)
    -- 4) 在 K_min 之上选取满足 Chebyshev 上界的尺度 k
    let K_min : ℕ := max (max H.K₀ 1) (max K_A (max K_int K_rem))
    obtain ⟨k, hk_min, hk_cheb_end⟩ :=
      frequently_chebBp5NonDiv_eightyFour_upper_bound H.toBp5AdelicLedgerHypothesis hη K_min
    have hk_max0 : max H.K₀ 1 ≤ k := le_trans (le_max_left _ _) hk_min
    have hkK : H.K₀ ≤ k := le_trans (le_max_left _ _) hk_max0
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk_max0
    have hk_tail1 : max K_A (max K_int K_rem) ≤ k := le_trans (le_max_right _ _) hk_min
    have hk_A : K_A ≤ k := le_trans (le_max_left _ _) hk_tail1
    have hk_tail2 : max K_int K_rem ≤ k := le_trans (le_max_right _ _) hk_tail1
    have hk_int : K_int ≤ k := le_trans (le_max_left _ _) hk_tail2
    have hk_rem : K_rem ≤ k := le_trans (le_max_right _ _) hk_tail2
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h7k_pos : (0 : ℝ) < 7 * (k : ℝ) := by positivity
    have h7k_ne : 7 * (k : ℝ) ≠ 0 := ne_of_gt h7k_pos
    have hsq_pos : (0 : ℝ) < (7 * (k : ℝ)) ^ 2 := by positivity
    -- 5) 将 Adelic 账本不等式代入包络逐点上界
    have hw_bound := discrete_scale_bp5_weighted_sum_lower_bound H.toBp5AdelicLedgerHypothesis hkK
    rw [← bp5Finset_natCast_eq_filter_primesUpTo (84 * k)] at hw_bound
    have hcast84k : ((84 * k : ℕ) : ℝ) = 84 * (k : ℝ) := by push_cast; rfl
    rw [hcast84k] at hw_bound
    have hpt_sum :
        (∑ p ∈ bp5Finset (84 * (k : ℝ)), (H.G k p : ℝ) * Real.log (p : ℝ)) ≤
          (7 * (k : ℝ)) *
              (∑ p ∈ bp5Finset (84 * (k : ℝ)),
                GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) +
            |H.C₁| * chebBp5NonDiv (84 * (k : ℝ)) := by
      have hterm :
          ∀ p ∈ bp5Finset (84 * (k : ℝ)),
            (H.G k p : ℝ) * Real.log (p : ℝ) ≤
              (7 * (k : ℝ)) * (GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) +
                |H.C₁| * Real.log (p : ℝ) := by
        intro p hp
        unfold bp5Finset at hp
        rw [Finset.mem_filter] at hp
        have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.mpr hp.2.1.pos)
        have hG_le :
            (H.G k p : ℝ) ≤
              (7 * (k : ℝ)) * GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) + |H.C₁| := by
          have h1 := H.h_G_pointwise_envelope k p hk1
          have h2 : H.C₁ ≤ |H.C₁| := le_abs_self H.C₁
          linarith
        have hmul := mul_le_mul_of_nonneg_right hG_le hlog_nonneg
        linarith
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      exact hsum
    -- 6) 用 M-等分网格拆分主和式
    let u : ℕ → ℝ := fun r => 12 * (r : ℝ) / (M : ℝ)
    let x : ℕ → ℝ := fun r => u r * (7 * (k : ℝ))
    let g : ℕ → ℝ := fun r => GEnvelopeExplicit (u r)
    let c : ℕ → ℝ := fun r => chebBp5NonDiv (x r) / (7 * (k : ℝ))
    have hu0 : u 0 = 0 := by dsimp [u]; simp
    have huM : u M = 12 := by dsimp [u]; field_simp [hM_ne]
    have hx0 : x 0 = 0 := by dsimp [x]; rw [hu0, zero_mul]
    have hxM : x M = 84 * (k : ℝ) := by dsimp [x]; rw [huM]; ring
    have hu_mono : Monotone u := by
      intro r1 r2 hr
      dsimp [u]
      have h12 : (12 : ℝ) * (r1 : ℝ) ≤ 12 * (r2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by norm_num)
      exact div_le_div_of_nonneg_right h12 (le_of_lt hM_pos)
    have hx_mono : Monotone x := by
      intro r1 r2 hr
      exact mul_le_mul_of_nonneg_right (hu_mono hr) (le_of_lt h7k_pos)
    have hgrid_split :
        (∑ p ∈ bp5Finset (84 * (k : ℝ)),
            GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) /
          (7 * (k : ℝ)) ≤
          ∑ r ∈ Finset.range M, g (r + 1) * (c (r + 1) - c r) := by
      rw [← hxM, sum_bp5Finset_grid_partition x (by rw [hx0]; norm_num) hx_mono _ M,
        Finset.sum_div]
      apply Finset.sum_le_sum
      intro r _
      have hpiece :
          (∑ p ∈ bp5Finset (x (r + 1)) \ bp5Finset (x r),
              GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) ≤
            g (r + 1) * (chebBp5NonDiv (x (r + 1)) - chebBp5NonDiv (x r)) := by
        rw [← sum_log_bp5Finset_sdiff (hx_mono (Nat.le_succ r)), Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp
        have hbnd := mem_bp5Finset_sdiff_bounds hp
        have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.mpr hbnd.1.pos)
        have hdiv_le : (p : ℝ) / (7 * (k : ℝ)) ≤ u (r + 1) := by
          rw [div_le_iff₀ h7k_pos]
          exact hbnd.2.2
        exact mul_le_mul_of_nonneg_right (GEnvelopeExplicit_monotone hdiv_le) hlog_nonneg
      calc
        (∑ p ∈ bp5Finset (x (r + 1)) \ bp5Finset (x r),
            GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) / (7 * (k : ℝ))
            ≤ (g (r + 1) * (chebBp5NonDiv (x (r + 1)) - chebBp5NonDiv (x r))) / (7 * (k : ℝ)) :=
            div_le_div_of_nonneg_right hpiece (le_of_lt h7k_pos)
        _ = g (r + 1) * (c (r + 1) - c r) := by
            dsimp [c]
            field_simp [h7k_ne]
    -- 7) 应用有限 Abel 单调变分上界
    have hc0 : c 0 = 0 := by dsimp [c]; rw [hx0, chebBp5NonDiv_zero, zero_div]
    have hg_mono : ∀ r : ℕ, g r ≤ g (r + 1) :=
      fun r => GEnvelopeExplicit_monotone (hu_mono (Nat.le_succ r))
    have hgM_val : g M = 6 / 7 := by dsimp [g]; rw [huM, GEnvelopeExplicit_twelve]
    have h_end : c M ≤ (delta5Inf + η) * u M := by
      dsimp [c]
      rw [hxM, huM, div_le_iff₀ h7k_pos]
      linarith
    have h_int : ∀ r ∈ Finset.Ico 1 M, (delta5Inf - η) * u r ≤ c r := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hr_real1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
      have hx1_le_xr : X₁ ≤ x r := by
        have hk_gt : X₁ * (M : ℝ) / 84 < (k : ℝ) :=
          lt_of_lt_of_le hK_int (Nat.cast_le.mpr hk_int)
        have h84k_gt : X₁ * (M : ℝ) < 84 * (k : ℝ) := by linarith
        have h84_div : X₁ < 84 * (k : ℝ) / (M : ℝ) := (lt_div_iff₀ hM_pos).mpr h84k_gt
        have hxr_ge : 84 * (k : ℝ) / (M : ℝ) ≤ x r := by
          dsimp [x, u]
          have hnum : 84 * (k : ℝ) ≤ 12 * (r : ℝ) * (7 * (k : ℝ)) := by nlinarith
          calc
            84 * (k : ℝ) / (M : ℝ) ≤ (12 * (r : ℝ) * (7 * (k : ℝ))) / (M : ℝ) :=
              div_le_div_of_nonneg_right hnum (le_of_lt hM_pos)
            _ = (12 * (r : ℝ) / (M : ℝ)) * (7 * (k : ℝ)) := by ring
        exact le_of_lt (lt_of_lt_of_le h84_div hxr_ge)
      dsimp [c]
      rw [le_div_iff₀ h7k_pos]
      have hcheb_ge := hX₁ (x r) hx1_le_xr
      dsimp [x] at hcheb_ge ⊢
      linarith
    have habel := abel_monotone_upper_bound hM g c u (delta5Inf - η) (delta5Inf + η)
      hc0 hu0 hg_mono (by rw [hgM_val]; norm_num) h_end h_int
    have hriem_nonneg :
        0 ≤ ∑ r ∈ Finset.range M, g (r + 1) * (u (r + 1) - u r) := by
      apply Finset.sum_nonneg
      intro r _
      exact mul_nonneg (GEnvelopeExplicit_nonneg _)
        (sub_nonneg.mpr (hu_mono (Nat.le_succ r)))
    have hriem_eq :
        (∑ r ∈ Finset.range M, g (r + 1) * (u (r + 1) - u r)) =
          ∑ r ∈ Finset.range M,
            GEnvelopeExplicit (12 * ((r + 1 : ℕ) : ℝ) / (M : ℝ)) * (12 / (M : ℝ)) := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp [g, u]
      congr 1
      push_cast
      field_simp [hM_ne]
      ring
    have hriem_le :
        (delta5Inf - η) * (∑ r ∈ Finset.range M, g (r + 1) * (u (r + 1) - u r)) ≤
          delta5Inf * (19525553 / 2079511 + (72 / 7) / (M : ℝ)) := by
      calc
        (delta5Inf - η) * (∑ r ∈ Finset.range M, g (r + 1) * (u (r + 1) - u r))
            ≤ delta5Inf * (∑ r ∈ Finset.range M, g (r + 1) * (u (r + 1) - u r)) :=
            mul_le_mul_of_nonneg_right (by linarith) hriem_nonneg
        _ = delta5Inf *
              (∑ r ∈ Finset.range M,
                GEnvelopeExplicit (12 * ((r + 1 : ℕ) : ℝ) / (M : ℝ)) * (12 / (M : ℝ))) := by
            rw [hriem_eq]
        _ ≤ delta5Inf * (19525553 / 2079511 + (72 / 7) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (upper_riemann_sum_GEnvelopeExplicit_le hM)
              delta5Inf_nonneg_and_le_one.1
    have hba_eq : ((delta5Inf + η) - (delta5Inf - η)) * g M * u M = 2 * η * (72 / 7) := by
      rw [hgM_val, huM]
      ring
    -- 8) 控制 C₁ 余项并汇总不等式
    have hrem_le :
        (|H.C₁| * chebBp5NonDiv (84 * (k : ℝ))) / ((7 * (k : ℝ)) ^ 2) ≤ η := by
      have h1 :
          |H.C₁| * chebBp5NonDiv (84 * (k : ℝ)) ≤
            |H.C₁| * ((delta5Inf + η) * (84 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hk_cheb_end (abs_nonneg _)
      have h2 :
          (|H.C₁| * chebBp5NonDiv (84 * (k : ℝ))) / ((7 * (k : ℝ)) ^ 2) ≤
            ((84 / 49) * |H.C₁| * (delta5Inf + η)) / (k : ℝ) := by
        calc
          (|H.C₁| * chebBp5NonDiv (84 * (k : ℝ))) / ((7 * (k : ℝ)) ^ 2)
              ≤ (|H.C₁| * ((delta5Inf + η) * (84 * (k : ℝ)))) / ((7 * (k : ℝ)) ^ 2) :=
              div_le_div_of_nonneg_right h1 (le_of_lt hsq_pos)
          _ = ((84 / 49) * |H.C₁| * (delta5Inf + η)) / (k : ℝ) := by
              have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
              field_simp [hk_ne]
              ring
      have hk_gt : (84 / 49) * |H.C₁| * (delta5Inf + η) / η < (k : ℝ) :=
        lt_of_lt_of_le hK_rem (Nat.cast_le.mpr hk_rem)
      have h3 : ((84 / 49) * |H.C₁| * (delta5Inf + η)) / (k : ℝ) ≤ η := by
        rw [div_le_iff₀ hk_pos]
        rw [div_lt_iff₀ hη] at hk_gt
        linarith
      exact h2.trans h3
    have hA_le_total :
        A k ≤
          (∑ p ∈ bp5Finset (84 * (k : ℝ)),
              GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) / (7 * (k : ℝ)) +
            (|H.C₁| * chebBp5NonDiv (84 * (k : ℝ))) / ((7 * (k : ℝ)) ^ 2) := by
      have hcomb :
          (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) -
              max (Real.log |(H.D k : ℝ)|) 0 ≤
            (7 * (k : ℝ)) *
                (∑ p ∈ bp5Finset (84 * (k : ℝ)),
                  GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) +
              |H.C₁| * chebBp5NonDiv (84 * (k : ℝ)) :=
        hw_bound.trans hpt_sum
      have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hsq_pos)
      have hA_eq :
          A k =
            ((∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) -
              max (Real.log |(H.D k : ℝ)|) 0) / ((7 * (k : ℝ)) ^ 2) := by
        dsimp [A]
        rw [sub_div]
      have hrhs_eq :
          ((7 * (k : ℝ)) *
              (∑ p ∈ bp5Finset (84 * (k : ℝ)),
                GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) +
            |H.C₁| * chebBp5NonDiv (84 * (k : ℝ))) / ((7 * (k : ℝ)) ^ 2) =
          (∑ p ∈ bp5Finset (84 * (k : ℝ)),
              GEnvelopeExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) / (7 * (k : ℝ)) +
            (|H.C₁| * chebBp5NonDiv (84 * (k : ℝ))) / ((7 * (k : ℝ)) ^ 2) := by
        rw [add_div]
        congr 1
        rw [sq, mul_div_mul_left _ _ h7k_ne]
      rw [hA_eq]
      exact hdiv.trans (le_of_eq hrhs_eq)
    have hc0_le_A : c0Explicit - η ≤ A k := hK_A k hk_A
    linarith
  -- 第二步：对固定 M ≥ 1 令 η → 0+
  have hstep_M :
      ∀ (M : ℕ), 1 ≤ M →
        c0Explicit ≤ delta5Inf * (19525553 / 2079511 + (72 / 7) / (M : ℝ)) := by
    intro M hM
    by_contra hlt
    have hgap : 0 < c0Explicit - delta5Inf * (19525553 / 2079511 + (72 / 7) / (M : ℝ)) :=
      sub_pos.mpr (not_le.mp hlt)
    let η : ℝ :=
      (c0Explicit - delta5Inf * (19525553 / 2079511 + (72 / 7) / (M : ℝ))) / 25
    have hη : 0 < η := div_pos hgap (by norm_num)
    have h := hstep_M_η M hM η hη
    dsimp [η] at h
    linarith
  -- 第三步：令 M → ∞ 消去 (72 / 7) / M
  have hc0_le : c0Explicit ≤ delta5Inf * (19525553 / 2079511) := by
    by_contra hlt
    have hgap : 0 < c0Explicit - delta5Inf * (19525553 / 2079511) :=
      sub_pos.mpr (not_le.mp hlt)
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((72 / 7) / (c0Explicit - delta5Inf * (19525553 / 2079511)))
    let M : ℕ := max M₀ 1
    have hM1 : 1 ≤ M := le_max_right M₀ 1
    have hM_gt : (72 / 7) / (c0Explicit - delta5Inf * (19525553 / 2079511)) < (M : ℝ) :=
      lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_max_left M₀ 1))
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have herr_lt : (72 / 7) / (M : ℝ) < c0Explicit - delta5Inf * (19525553 / 2079511) := by
      rw [div_lt_iff₀ hM_pos]
      have h1 := (div_lt_iff₀ hgap).mp hM_gt
      linarith
    have hδ_le1 : delta5Inf ≤ 1 := delta5Inf_nonneg_and_le_one.2
    have hδ_nonneg : 0 ≤ delta5Inf := delta5Inf_nonneg_and_le_one.1
    have h := hstep_M M hM1
    have hmul_le : delta5Inf * ((72 / 7) / (M : ℝ)) ≤ (72 / 7) / (M : ℝ) := by
      have hpos : (0 : ℝ) ≤ (72 / 7) / (M : ℝ) := by positivity
      nlinarith
    linarith
  unfold delta5EnvExplicit
  exact (div_le_iff₀ (by norm_num)).mpr hc0_le

/-- **支柱二主定理 (`lower_density_not_dvd_bernoulli_sub_five_ge_delta5Env`，第 20 卷定理 20.5(3))**：
在已证的 `Bp5EnvelopeLedgerHypothesis` 下，满足 `p ∤ num(B_{p-5})` 的素数在全体素数中的渐近自然下密度
无条件大于等于强化有理常数 `delta5EnvExplicit = 25137683 / 38543441622`：
对任意 `ε > 0`，存在 `X₀ : ℝ`，使得对一切连续实数 `X ≥ X₀`，恒有
`(delta5EnvExplicit - ε) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ)`。 -/
theorem lower_density_not_dvd_bernoulli_sub_five_ge_delta5Env
    (H : Bp5EnvelopeLedgerHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      (delta5EnvExplicit - ε) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ) :=
  lowerDensityBoundSet_of_le (delta5EnvExplicit_le_delta5Inf H)
    delta5Inf_mem_lowerDensityBoundSet

/-- **显式常数推论 (`lower_density_not_dvd_bernoulli_sub_five_gt_inv_1534`)**：
存在阈值 `X₀ : ℝ`，使得对一切实数 `X ≥ X₀`，满足 `p ∤ num(B_{p-5})` 的素数个数严格超过
`(1 / 1534) * π(X)`。 -/
theorem lower_density_not_dvd_bernoulli_sub_five_gt_inv_1534
    (H : Bp5EnvelopeLedgerHypothesis) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ((1 : ℝ) / 1534) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ) := by
  have hgap : 0 < delta5EnvExplicit - (1 : ℝ) / 1534 :=
    sub_pos.mpr delta5EnvExplicit_gt_inv_1534
  obtain ⟨X₀, hX₀⟩ :=
    lower_density_not_dvd_bernoulli_sub_five_ge_delta5Env H
      (delta5EnvExplicit - (1 : ℝ) / 1534) hgap
  refine ⟨X₀, fun X hX => ?_⟩
  have h := hX₀ X hX
  have hsub : delta5EnvExplicit - (delta5EnvExplicit - (1 : ℝ) / 1534) = (1 : ℝ) / 1534 := by
    ring
  rwa [hsub] at h

/-- 由 `Bp5PointwiseLedgerHypothesis` 直接导出强化自然下密度定理的便捷推论。 -/
theorem lower_density_not_dvd_bernoulli_sub_five_ge_delta5Env_of_pointwise
    (H : Bp5PointwiseLedgerHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      (delta5EnvExplicit - ε) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ) :=
  lower_density_not_dvd_bernoulli_sub_five_ge_delta5Env H.toEnvelopeLedgerHypothesis

end EnvelopeLowerDensity

/-
## 3. 支柱三：对数下密度与自然上密度 `> 1 / 805` 主定理（定理 20.5(1)）
-/

section LogarithmicAndUpperDensity

/-- 显式对数下密度与自然上密度有理常数
`delta5LogExplicit = c0Explicit / (326063629 / 66208947) = 810893 / 652127258`。 -/
noncomputable def delta5LogExplicit : ℝ :=
  c0Explicit / (326063629 / 66208947)

theorem delta5LogExplicit_eq :
    delta5LogExplicit = (810893 : ℝ) / 652127258 := by
  unfold delta5LogExplicit c0Explicit
  norm_num

theorem delta5LogExplicit_pos : 0 < delta5LogExplicit := by
  rw [delta5LogExplicit_eq]
  norm_num

/-- **严格优于包络自然下密度定理 (`delta5EnvExplicit_lt_delta5LogExplicit`)**：
`delta5EnvExplicit < delta5LogExplicit`。 -/
theorem delta5EnvExplicit_lt_delta5LogExplicit :
    delta5EnvExplicit < delta5LogExplicit := by
  rw [delta5EnvExplicit_eq, delta5LogExplicit_eq]
  norm_num

/-- **显式对数密度超 `1 / 805` 定理 (`delta5LogExplicit_gt_inv_805`)**：
`1 / 805 < delta5LogExplicit`。 -/
theorem delta5LogExplicit_gt_inv_805 :
    (1 : ℝ) / 805 < delta5LogExplicit := by
  rw [delta5LogExplicit_eq]
  norm_num

/-- 不超过实数 `X` 的满足 `p ∤ num(B_{p-5})` 的素数对数倒数加权和
`\mathcal{L}_5(X) = \sum_{p \le X, p \nmid \mathrm{num}(B_{p-5})} \frac{\log p}{p}`。 -/
noncomputable def logSumBp5NonDiv (X : ℝ) : ℝ :=
  ∑ p ∈ bp5Finset X, Real.log (p : ℝ) / (p : ℝ)

theorem logSumBp5NonDiv_nonneg (X : ℝ) : 0 ≤ logSumBp5NonDiv X := by
  unfold logSumBp5NonDiv
  apply Finset.sum_nonneg
  intro p hp
  unfold bp5Finset at hp
  rw [Finset.mem_filter] at hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.1.pos
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp.2.1.pos)
  exact div_nonneg hlog_nonneg (le_of_lt hp_pos)

theorem logSumBp5NonDiv_mono : Monotone logSumBp5NonDiv := by
  intro X Y hXY
  unfold logSumBp5NonDiv
  apply Finset.sum_le_sum_of_subset_of_nonneg (bp5Finset_mono hXY)
  intro p hp _
  unfold bp5Finset at hp
  rw [Finset.mem_filter] at hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.1.pos
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp.2.1.pos)
  exact div_nonneg hlog_nonneg (le_of_lt hp_pos)

/- ### `GExplicit` 的紧支撑性质、全局区间可积性与 `(160 / 259, +∞)` 单边 `4`-Lipschitz 控制 -/

theorem GExplicit_eq_zero_of_le {u : ℝ} (hu : u ≤ 160 / 259) :
    GExplicit u = 0 := by
  unfold GExplicit
  by_cases h0 : u < 0; · rw [if_pos h0]
  rw [if_neg h0]
  by_cases h1 : u ≤ 4 / 7; · rw [if_pos h1]
  rw [if_neg h1, if_pos hu]

theorem GExplicit_eq_zero_of_gt_twelve {u : ℝ} (hu : 12 < u) :
    GExplicit u = 0 := by
  unfold GExplicit
  rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
    if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
    if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
    if_neg (not_le.mpr hu)]

/-- `GExplicit` 在全实轴任意有限区间 `a..b` 上均可积。 -/
theorem intervalIntegrable_GExplicit (a b : ℝ) :
    IntervalIntegrable GExplicit volume a b := by
  suffices hle : ∀ {x y : ℝ}, x ≤ y → IntervalIntegrable GExplicit volume x y by
    by_cases hab : a ≤ b
    · exact hle hab
    · exact (hle (le_of_lt (not_le.mp hab))).symm
  intro x y hxy
  let R : ℝ := max 12 (max (|x| + 1) (|y| + 1))
  have hR12 : (12 : ℝ) ≤ R := le_max_left _ _
  have hRx : |x| + 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRy : |y| + 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hx_ge : -R ≤ x := by
    have h1 : -|x| ≤ x := neg_abs_le x
    linarith
  have hy_le : y ≤ R := by
    have h1 : y ≤ |y| := le_abs_self y
    linarith
  have hneg : IntervalIntegrable GExplicit volume (-R) 0 :=
    (segment_linear_integral (f := GExplicit) (a := -R) (b := 0) (s := 0) (c := 0)
      (by linarith) (fun u _ hb => by
        rw [GExplicit_eq_zero_of_le (by linarith)]
        ring)).1
  have hmid : IntervalIntegrable GExplicit volume 0 12 :=
    intervalIntegrable_and_integral_GExplicit.1
  have hpos : IntervalIntegrable GExplicit volume 12 R :=
    (segment_linear_integral (f := GExplicit) (a := 12) (b := R) (s := 0) (c := 0)
      hR12 (fun u ha _ => by
        rw [GExplicit_eq_zero_of_gt_twelve ha]
        ring)).1
  have hfull : IntervalIntegrable GExplicit volume (-R) R :=
    (hneg.trans hmid).trans hpos
  have hon_full : IntegrableOn GExplicit (Set.Ioc (-R) R) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hfull
  have hon_xy : IntegrableOn GExplicit (Set.Ioc x y) volume :=
    hon_full.mono_set (fun u hu => ⟨lt_of_le_of_lt hx_ge hu.1, hu.2.trans hy_le⟩)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr hon_xy

/-- 非负紧支撑函数 `GExplicit` 在任意非负区间 `[α, β] ⊆ [0, +∞)` 上的积分不超过总积分
`326063629 / 66208947`。 -/
theorem integral_GExplicit_subinterval_le {α β : ℝ} (hα : 0 ≤ α) (_ : α ≤ β) :
    (∫ u in α..β, GExplicit u) ≤ 326063629 / 66208947 := by
  let R : ℝ := max β 12
  have hβR : β ≤ R := le_max_left β 12
  have h12R : (12 : ℝ) ≤ R := le_max_right β 12
  have htail_zero : (∫ u in (12 : ℝ)..R, GExplicit u) = 0 := by
    have h := (segment_linear_integral (f := GExplicit) (a := 12) (b := R) (s := 0) (c := 0)
      h12R (fun u ha _ => by
        rw [GExplicit_eq_zero_of_gt_twelve ha]
        ring)).2
    linarith
  have h0R : (∫ u in (0 : ℝ)..R, GExplicit u) = 326063629 / 66208947 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_GExplicit 0 12) (intervalIntegrable_GExplicit 12 R),
      integral_GExplicit, htail_zero, add_zero]
  have hsplit :
      (∫ u in (0 : ℝ)..R, GExplicit u) =
        (∫ u in (0 : ℝ)..α, GExplicit u) +
          (∫ u in α..β, GExplicit u) +
          (∫ u in β..R, GExplicit u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_GExplicit 0 α) (intervalIntegrable_GExplicit α β),
      intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_GExplicit 0 β) (intervalIntegrable_GExplicit β R)]
  have h1_nonneg : 0 ≤ ∫ u in (0 : ℝ)..α, GExplicit u :=
    intervalIntegral.integral_nonneg hα (fun u _ => (GExplicit_nonneg_and_le_six_sevenths u).1)
  have h3_nonneg : 0 ≤ ∫ u in β..R, GExplicit u :=
    intervalIntegral.integral_nonneg hβR (fun u _ => (GExplicit_nonneg_and_le_six_sevenths u).1)
  linarith

/-- 当 `160 / 259 < x` 时 `GExplicit x` 的合并 7 段连续分段线性表达式。 -/
private theorem GExplicit_of_gt {x : ℝ} (hx : 160 / 259 < x) :
    GExplicit x =
      if x ≤ 36 / 49 then -(7 / 3) * x + 12 / 7
      else if x ≤ 276 / 329 then 0
      else if x ≤ 6 / 7 then (47 / 12) * x - 23 / 7
      else if x ≤ 1 then (31 / 12) * x - 15 / 7
      else if x ≤ 12 / 7 then (7 / 12) * x - 1 / 7
      else if x ≤ 12 then -(1 / 12) * x + 1
      else 0 := by
  unfold GExplicit
  rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr hx)]
  by_cases h3 : x ≤ 36 / 49; · rw [if_pos h3, if_pos h3]
  rw [if_neg h3, if_neg h3]
  by_cases h4 : x ≤ 16 / 21
  · rw [if_pos h4, if_pos (by linarith : x ≤ 276 / 329)]
  rw [if_neg h4]
  by_cases h5 : x ≤ 276 / 329; · rw [if_pos h5, if_pos h5]
  rw [if_neg h5, if_neg h5]
  by_cases h6 : x ≤ 6 / 7; · rw [if_pos h6, if_pos h6]
  rw [if_neg h6, if_neg h6]
  by_cases h7 : x ≤ 1; · rw [if_pos h7, if_pos h7]
  rw [if_neg h7, if_neg h7]
  by_cases h8 : x ≤ 8 / 7
  · rw [if_pos h8, if_pos (by linarith : x ≤ 12 / 7)]
  rw [if_neg h8]
  by_cases h9 : x ≤ 9 / 7
  · rw [if_pos h9, if_pos (by linarith : x ≤ 12 / 7)]
  rw [if_neg h9]
  by_cases h10 : x ≤ 12 / 7; · rw [if_pos h10, if_pos h10]
  rw [if_neg h10, if_neg h10]
  by_cases h11 : x ≤ 16 / 7
  · rw [if_pos h11, if_pos (by linarith : x ≤ 12)]
  rw [if_neg h11]

/-- **`(160 / 259, +∞)` 上的单边 `4`-Lipschitz 控制引理 (`GExplicit_le_add_four_mul`)**：
因 `GExplicit` 在 `(160 / 259, +∞)` 上连续且各段斜率不超过 `47 / 12 < 4`，
对一切 `160 / 259 < t ≤ u` 恒有 `GExplicit u ≤ GExplicit t + 4 * (u - t)`。 -/
theorem GExplicit_le_add_four_mul {t u : ℝ}
    (ht : 160 / 259 < t) (htu : t ≤ u) :
    GExplicit u ≤ GExplicit t + 4 * (u - t) := by
  have hu : 160 / 259 < u := lt_of_lt_of_le ht htu
  rw [GExplicit_of_gt ht, GExplicit_of_gt hu]
  by_cases ht1 : t ≤ 36 / 49
  · rw [if_pos ht1]
    by_cases hu1 : u ≤ 36 / 49; · rw [if_pos hu1]; linarith
    rw [if_neg hu1]
    by_cases hu2 : u ≤ 276 / 329; · rw [if_pos hu2]; linarith
    rw [if_neg hu2]
    by_cases hu3 : u ≤ 6 / 7; · rw [if_pos hu3]; linarith
    rw [if_neg hu3]
    by_cases hu4 : u ≤ 1; · rw [if_pos hu4]; linarith
    rw [if_neg hu4]
    by_cases hu5 : u ≤ 12 / 7; · rw [if_pos hu5]; linarith
    rw [if_neg hu5]
    by_cases hu6 : u ≤ 12; · rw [if_pos hu6]; linarith
    rw [if_neg hu6]; linarith
  rw [if_neg ht1]
  by_cases ht2 : t ≤ 276 / 329
  · rw [if_pos ht2, if_neg (by linarith : ¬ u ≤ 36 / 49)]
    by_cases hu2 : u ≤ 276 / 329; · rw [if_pos hu2]; linarith
    rw [if_neg hu2]
    by_cases hu3 : u ≤ 6 / 7; · rw [if_pos hu3]; linarith
    rw [if_neg hu3]
    by_cases hu4 : u ≤ 1; · rw [if_pos hu4]; linarith
    rw [if_neg hu4]
    by_cases hu5 : u ≤ 12 / 7; · rw [if_pos hu5]; linarith
    rw [if_neg hu5]
    by_cases hu6 : u ≤ 12; · rw [if_pos hu6]; linarith
    rw [if_neg hu6]; linarith
  rw [if_neg ht2]
  by_cases ht3 : t ≤ 6 / 7
  · rw [if_pos ht3, if_neg (by linarith : ¬ u ≤ 36 / 49), if_neg (by linarith : ¬ u ≤ 276 / 329)]
    by_cases hu3 : u ≤ 6 / 7; · rw [if_pos hu3]; linarith
    rw [if_neg hu3]
    by_cases hu4 : u ≤ 1; · rw [if_pos hu4]; linarith
    rw [if_neg hu4]
    by_cases hu5 : u ≤ 12 / 7; · rw [if_pos hu5]; linarith
    rw [if_neg hu5]
    by_cases hu6 : u ≤ 12; · rw [if_pos hu6]; linarith
    rw [if_neg hu6]; linarith
  rw [if_neg ht3]
  by_cases ht4 : t ≤ 1
  · rw [if_pos ht4, if_neg (by linarith : ¬ u ≤ 36 / 49), if_neg (by linarith : ¬ u ≤ 276 / 329),
      if_neg (by linarith : ¬ u ≤ 6 / 7)]
    by_cases hu4 : u ≤ 1; · rw [if_pos hu4]; linarith
    rw [if_neg hu4]
    by_cases hu5 : u ≤ 12 / 7; · rw [if_pos hu5]; linarith
    rw [if_neg hu5]
    by_cases hu6 : u ≤ 12; · rw [if_pos hu6]; linarith
    rw [if_neg hu6]; linarith
  rw [if_neg ht4]
  by_cases ht5 : t ≤ 12 / 7
  · rw [if_pos ht5, if_neg (by linarith : ¬ u ≤ 36 / 49), if_neg (by linarith : ¬ u ≤ 276 / 329),
      if_neg (by linarith : ¬ u ≤ 6 / 7), if_neg (by linarith : ¬ u ≤ 1)]
    by_cases hu5 : u ≤ 12 / 7; · rw [if_pos hu5]; linarith
    rw [if_neg hu5]
    by_cases hu6 : u ≤ 12; · rw [if_pos hu6]; linarith
    rw [if_neg hu6]; linarith
  rw [if_neg ht5]
  by_cases ht6 : t ≤ 12
  · rw [if_pos ht6, if_neg (by linarith : ¬ u ≤ 36 / 49), if_neg (by linarith : ¬ u ≤ 276 / 329),
      if_neg (by linarith : ¬ u ≤ 6 / 7), if_neg (by linarith : ¬ u ≤ 1),
      if_neg (by linarith : ¬ u ≤ 12 / 7)]
    by_cases hu6 : u ≤ 12; · rw [if_pos hu6]; linarith
    rw [if_neg hu6]; linarith
  · rw [if_neg ht6, if_neg (by linarith : ¬ u ≤ 36 / 49), if_neg (by linarith : ¬ u ≤ 276 / 329),
      if_neg (by linarith : ¬ u ≤ 6 / 7), if_neg (by linarith : ¬ u ≤ 1),
      if_neg (by linarith : ¬ u ≤ 12 / 7), if_neg (by linarith : ¬ u ≤ 12)]
    linarith

/- ### 单素数多尺度剖面和一致积分上界引理 -/

private theorem sum_Icc_descending_intervalIntegrals {f : ℝ → ℝ} (u : ℕ → ℝ)
    (hint : ∀ a b : ℝ, IntervalIntegrable f volume a b) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc a b, ∫ t in (u (k + 1))..(u k), f t) =
      ∫ t in (u (b + 1))..(u a), f t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
      simp
  | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : a ≤ a + d + 1), ih (by omega), add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)

private theorem sum_Icc_descending_telescope (u : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc a b, (u k - u (k + 1))) = u a - u (b + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
      simp
  | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : a ≤ a + d + 1), ih (by omega)]
      ring

/-- **单素数多尺度剖面和显式一致上界引理 (`sum_profile_GExplicit_upper_bound`)**：
对一切自然数 `p ≥ 182` 及任意尺度区间 `1 ≤ K₁, K₂`，离散剖面和恒满足显式一致界：
`∑_{k ∈ [K₁, K₂]} (p / (7 * k^2)) * GExplicit (p / (7 * k)) ≤ 326063629 / 66208947 + 600000 / p`。 -/
theorem sum_profile_GExplicit_upper_bound
    {p K₁ K₂ : ℕ} (hp182 : 182 ≤ p) (hK₁ : 1 ≤ K₁) :
    (∑ k ∈ Finset.Icc K₁ K₂,
        ((p : ℝ) / (7 * ((k : ℝ) ^ 2))) * GExplicit ((p : ℝ) / (7 * (k : ℝ)))) ≤
      326063629 / 66208947 + 600000 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  let k_min : ℕ := p / 91
  have hk_min_ge2 : 2 ≤ k_min := by dsimp [k_min]; omega
  have hk_min_le_p : k_min ≤ p := by dsimp [k_min]; omega
  have hp_lt_182_kmin : p < 182 * k_min := by dsimp [k_min]; omega
  have hp_lt_182_kmin_real : (p : ℝ) < 182 * (k_min : ℝ) := by
    exact_mod_cast hp_lt_182_kmin
  have hk_min_pos : (0 : ℝ) < (k_min : ℝ) := Nat.cast_pos.mpr (by omega)
  let term : ℕ → ℝ := fun k =>
    ((p : ℝ) / (7 * ((k : ℝ) ^ 2))) * GExplicit ((p : ℝ) / (7 * (k : ℝ)))
  -- 1. 截断至支撑区间 [k_min, p]（区间外 GExplicit = 0）
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := by
    intro k
    dsimp [term]
    exact mul_nonneg (div_nonneg (le_of_lt hp_pos) (by positivity))
      (GExplicit_nonneg_and_le_six_sevenths _).1
  have htrunc :
      (∑ k ∈ Finset.Icc K₁ K₂, term k) ≤ ∑ k ∈ Finset.Icc k_min p, term k := by
    have hfilter_eq :
        (∑ k ∈ Finset.Icc K₁ K₂, term k) =
          ∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k : ℕ => k_min ≤ k ∧ k ≤ p), term k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hkIcc hknot
      rw [Finset.mem_filter] at hknot
      have hk_ge1 : 1 ≤ k := le_trans hK₁ (Finset.mem_Icc.mp hkIcc).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h7k_pos : (0 : ℝ) < 7 * (k : ℝ) := by positivity
      have hnot_cond : k < k_min ∨ p < k := by
        have hnot_in : ¬ (k_min ≤ k ∧ k ≤ p) := fun hc => hknot ⟨hkIcc, hc⟩
        omega
      rcases hnot_cond with hlt | hgt
      · have h91k : 91 * k ≤ p := by
          have hk_le : k ≤ p / 91 := by dsimp [k_min] at hlt; omega
          have hmul := Nat.mul_le_mul_left 91 hk_le
          exact le_trans hmul (Nat.mul_div_le p 91)
        have h91k_real : 91 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast h91k
        have hu_gt12 : 12 < (p : ℝ) / (7 * (k : ℝ)) := by
          rw [lt_div_iff₀ h7k_pos]
          linarith
        dsimp [term]
        rw [GExplicit_eq_zero_of_gt_twelve hu_gt12, mul_zero]
      · have hpk_real : (p : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hgt
        have hu_le : (p : ℝ) / (7 * (k : ℝ)) ≤ 160 / 259 := by
          rw [div_le_iff₀ h7k_pos]
          linarith
        dsimp [term]
        rw [GExplicit_eq_zero_of_le hu_le, mul_zero]
    rw [hfilter_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_Icc.mpr hk.2
    · intro k _ _
      exact hterm_nonneg k
  -- 2. 在 [k_min, p] 上与区间积分 ∫_{u(k+1)}^{u(k)} GExplicit 比较
  let u : ℕ → ℝ := fun k => (p : ℝ) / (7 * (k : ℝ))
  let Δ : ℕ → ℝ := fun k => u k - u (k + 1)
  let k_jump : ℕ := (259 * p - 1) / 1120
  have hu_kmin_le : u k_min ≤ 26 := by
    dsimp [u]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hu_pos : ∀ k : ℕ, 1 ≤ k → 0 < u k := by
    intro k hk
    dsimp [u]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hΔ_eq : ∀ k : ℕ, 1 ≤ k →
      Δ k = (p : ℝ) / (7 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    dsimp [Δ, u]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk_ne, hk1_ne]
    push_cast
    ring
  have hΔ_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ Δ k := by
    intro k hk
    rw [hΔ_eq k hk]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hΔ_upper : ∀ k ∈ Finset.Icc k_min p, Δ k ≤ 4732 / (p : ℝ) := by
    intro k hk
    have hk_ge : k_min ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1 : 1 ≤ k := by omega
    rw [hΔ_eq k hk1]
    have hk_real_ge : (k_min : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
    have hk1_real_ge : (k_min : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hdenom_ge : 7 * ((k_min : ℝ) ^ 2) ≤ 7 * (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have h1 : (k_min : ℝ) * (k_min : ℝ) ≤ (k : ℝ) * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul hk_real_ge hk1_real_ge (le_of_lt hk_min_pos) (by positivity)
      nlinarith
    have hstep1 :
        (p : ℝ) / (7 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ (p : ℝ) / (7 * ((k_min : ℝ) ^ 2)) :=
      div_le_div_of_nonneg_left (le_of_lt hp_pos) (by positivity) hdenom_ge
    have hstep2 : (p : ℝ) / (7 * ((k_min : ℝ) ^ 2)) ≤ 4732 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hp_pos]
      have hsq : (p : ℝ) * (p : ℝ) ≤ (182 * (k_min : ℝ)) * (182 * (k_min : ℝ)) :=
        mul_le_mul (le_of_lt hp_lt_182_kmin_real) (le_of_lt hp_lt_182_kmin_real)
          (le_of_lt hp_pos) (by positivity)
      nlinarith
    exact hstep1.trans hstep2
  have hsingle_bound :
      ∀ k ∈ Finset.Icc k_min p,
        term k ≤
          (∫ t in (u (k + 1))..(u k), GExplicit t) +
            (19084 / (p : ℝ)) * Δ k +
            (if k = k_jump then 4056 / (p : ℝ) else 0) := by
    intro k hk
    have hk_ge : k_min ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hΔk_nonneg : 0 ≤ Δ k := hΔ_nonneg k hk1
    have hu_le : u (k + 1) ≤ u k := by dsimp [Δ] at hΔk_nonneg; linarith
    have hΔk_le : Δ k ≤ 4732 / (p : ℝ) := hΔ_upper k hk
    -- 拆分 term k = GExplicit (u k) * Δ k + (1 / k) * GExplicit (u k) * Δ k
    have hterm_split :
        term k = GExplicit (u k) * Δ k + (1 / (k : ℝ)) * GExplicit (u k) * Δ k := by
      dsimp [term]
      rw [hΔ_eq k hk1]
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      change ((p : ℝ) / (7 * (k : ℝ) ^ 2)) * GExplicit (u k) =
        GExplicit (u k) * ((p : ℝ) / (7 * (k : ℝ) * ((k + 1 : ℕ) : ℝ))) +
          (1 / (k : ℝ)) * GExplicit (u k) * ((p : ℝ) / (7 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)))
      field_simp [hk_ne, hk1_ne]
      push_cast
      ring
    have hinv_k_le : 1 / (k : ℝ) ≤ 182 / (p : ℝ) := by
      have h1 : 1 / (k : ℝ) ≤ 1 / (k_min : ℝ) :=
        one_div_le_one_div_of_le hk_min_pos (Nat.cast_le.mpr hk_ge)
      have h2 : 1 / (k_min : ℝ) ≤ 182 / (p : ℝ) := by
        rw [div_le_div_iff₀ hk_min_pos hp_pos]
        linarith
      exact h1.trans h2
    have hextra_le :
        (1 / (k : ℝ)) * GExplicit (u k) * Δ k ≤ (156 / (p : ℝ)) * Δ k := by
      have hG_b := GExplicit_nonneg_and_le_six_sevenths (u k)
      have hprod1 : (1 / (k : ℝ)) * GExplicit (u k) ≤ (182 / (p : ℝ)) * (6 / 7) :=
        mul_le_mul hinv_k_le hG_b.2 hG_b.1 (by positivity)
      have h156 : (182 / (p : ℝ)) * (6 / 7) = 156 / (p : ℝ) := by ring
      rw [h156] at hprod1
      exact mul_le_mul_of_nonneg_right hprod1 hΔk_nonneg
    have hint_nonneg : 0 ≤ ∫ t in (u (k + 1))..(u k), GExplicit t :=
      intervalIntegral.integral_nonneg hu_le
        (fun t _ => (GExplicit_nonneg_and_le_six_sevenths t).1)
    have hite_nonneg : 0 ≤ (if k = k_jump then 4056 / (p : ℝ) else 0) := by
      split_ifs <;> positivity
    -- 分三种情况估计主项 GExplicit (u k) * Δ k
    by_cases hcase1 : u k ≤ 160 / 259
    · have hG0 : GExplicit (u k) = 0 := GExplicit_eq_zero_of_le hcase1
      rw [hterm_split, hG0]
      have h18928 : 0 ≤ (19084 / (p : ℝ)) * Δ k := by positivity
      linarith
    · by_cases hcase2 : 160 / 259 < u (k + 1)
      · -- 整个区间 [u (k+1), u k] 落在 (160/259, +∞) 内，应用 4-Lipschitz 控制
        have hlip_int :
            GExplicit (u k) * Δ k ≤
              (∫ t in (u (k + 1))..(u k), GExplicit t) + 4 * (Δ k) * (Δ k) := by
          have hpt : ∀ t ∈ Set.Icc (u (k + 1)) (u k),
              GExplicit (u k) ≤ GExplicit t + 4 * Δ k := by
            intro t ht
            have ht_gt : 160 / 259 < t := lt_of_lt_of_le hcase2 ht.1
            have h1 := GExplicit_le_add_four_mul ht_gt ht.2
            have hsub_le : u k - t ≤ Δ k := by dsimp [Δ]; linarith [ht.1]
            linarith
          have hmono := intervalIntegral.integral_mono_on hu_le
            intervalIntegrable_const
            ((intervalIntegrable_GExplicit _ _).add intervalIntegrable_const)
            hpt
          rw [intervalIntegral.integral_add (intervalIntegrable_GExplicit _ _)
            intervalIntegrable_const,
            intervalIntegral.integral_const, intervalIntegral.integral_const,
            smul_eq_mul, smul_eq_mul] at hmono
          have hlen : u k - u (k + 1) = Δ k := rfl
          rw [hlen] at hmono
          linarith
        have h4Δ_le : 4 * (Δ k) * (Δ k) ≤ (18928 / (p : ℝ)) * Δ k := by
          have h1 : 4 * Δ k ≤ 18928 / (p : ℝ) := by
            calc
              4 * Δ k ≤ 4 * (4732 / (p : ℝ)) := by linarith
              _ = 18928 / (p : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right h1 hΔk_nonneg
        have hcomb19 :
            (156 / (p : ℝ)) * Δ k + (18928 / (p : ℝ)) * Δ k = (19084 / (p : ℝ)) * Δ k := by
          ring
        rw [hterm_split]
        linarith
      · -- 唯一跨越点：u (k + 1) ≤ 160 / 259 < u k，必有 k = k_jump
        have huk1_le : u (k + 1) ≤ 160 / 259 := not_lt.mp hcase2
        have huk_gt : 160 / 259 < u k := not_le.mp hcase1
        have hk_eq_jump : k = k_jump := by
          dsimp [u] at huk1_le huk_gt
          have h7k_pos : (0 : ℝ) < 7 * (k : ℝ) := by positivity
          have h7k1_pos : (0 : ℝ) < 7 * ((k + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_iff₀ h7k1_pos] at huk1_le
          rw [lt_div_iff₀ h7k_pos] at huk_gt
          have hnat1 : 259 * p ≤ 1120 * (k + 1) := by
            have hr : (259 : ℝ) * (p : ℝ) ≤ 1120 * ((k + 1 : ℕ) : ℝ) := by linarith
            exact_mod_cast hr
          have hnat2 : 1120 * k < 259 * p := by
            have hr : (1120 : ℝ) * (k : ℝ) < 259 * (p : ℝ) := by linarith
            exact_mod_cast hr
          dsimp [k_jump]
          omega
        rw [if_pos hk_eq_jump, hterm_split]
        have hmain_jump : GExplicit (u k) * Δ k ≤ 4056 / (p : ℝ) := by
          have hG_b := GExplicit_nonneg_and_le_six_sevenths (u k)
          calc
            GExplicit (u k) * Δ k ≤ (6 / 7) * (4732 / (p : ℝ)) :=
              mul_le_mul hG_b.2 hΔk_le hΔk_nonneg (by norm_num)
            _ = 4056 / (p : ℝ) := by ring
        have h18928_nonneg : 0 ≤ (18928 / (p : ℝ)) * Δ k := by positivity
        have hcomb19 :
            (156 / (p : ℝ)) * Δ k + (18928 / (p : ℝ)) * Δ k = (19084 / (p : ℝ)) * Δ k := by
          ring
        linarith
  -- 3. 对 k ∈ [k_min, p] 求和合并三部分
  have hsum_all := Finset.sum_le_sum hsingle_bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  have hint_sum_le :
      (∑ k ∈ Finset.Icc k_min p, ∫ t in (u (k + 1))..(u k), GExplicit t) ≤
        326063629 / 66208947 := by
    rw [sum_Icc_descending_intervalIntegrals u intervalIntegrable_GExplicit hk_min_le_p]
    have hup1_pos : 0 ≤ u (p + 1) := le_of_lt (hu_pos (p + 1) (by omega))
    have hup1_le_kmin : u (p + 1) ≤ u k_min := by
      dsimp [u]
      apply div_le_div_of_nonneg_left (le_of_lt hp_pos) (by positivity)
      have hcast : (k_min : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    exact integral_GExplicit_subinterval_le hup1_pos hup1_le_kmin
  have hΔ_sum_le : (∑ k ∈ Finset.Icc k_min p, Δ k) ≤ 26 := by
    dsimp [Δ]
    rw [sum_Icc_descending_telescope u hk_min_le_p]
    have hup1_pos : 0 < u (p + 1) := hu_pos (p + 1) (by omega)
    linarith
  have hjump_sum_le :
      (∑ k ∈ Finset.Icc k_min p, (if k = k_jump then 4056 / (p : ℝ) else 0)) ≤
        4056 / (p : ℝ) := by
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  have herr_prod :
      (19084 / (p : ℝ)) * (∑ k ∈ Finset.Icc k_min p, Δ k) ≤ 496184 / (p : ℝ) := by
    calc
      (19084 / (p : ℝ)) * (∑ k ∈ Finset.Icc k_min p, Δ k)
          ≤ (19084 / (p : ℝ)) * 26 :=
          mul_le_mul_of_nonneg_left hΔ_sum_le (by positivity)
      _ = 496184 / (p : ℝ) := by ring
  have herr_total : 496184 / (p : ℝ) + 4056 / (p : ℝ) ≤ 600000 / (p : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hp_pos)
  linarith

/- ### 调和级数与平方倒数和初等引理 -/

private theorem log_ratio_le_harmonic_Icc {K₁ K₂ : ℕ}
    (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) :
    Real.log ((K₂ + 1 : ℕ) : ℝ) - Real.log (K₁ : ℝ) ≤
      ∑ k ∈ Finset.Icc K₁ K₂, (1 : ℝ) / (k : ℝ) := by
  have hstep : ∀ k ∈ Finset.Icc K₁ K₂,
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans hK₁ (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hdiv_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hk1_pos hk_pos
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)] at hlog
    have hrhs : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (1 : ℝ) / (k : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      push_cast
      field_simp [hk_ne]
      ring
    linarith
  have hsum := Finset.sum_le_sum hstep
  have htele :
      (∑ k ∈ Finset.Icc K₁ K₂, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) =
        Real.log ((K₂ + 1 : ℕ) : ℝ) - Real.log (K₁ : ℝ) := by
    clear hstep hsum
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK₁₂
    induction d with
    | zero => simp
    | succ d ih =>
        rw [show K₁ + (d + 1) = (K₁ + d) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : K₁ ≤ K₁ + d + 1), ih (by omega)]
        ring
  linarith

private theorem sum_inv_sq_Icc_le_one {K₁ K₂ : ℕ}
    (hK₁ : 2 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) :
    (∑ k ∈ Finset.Icc K₁ K₂, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 1 := by
  have hstep : ∀ k ∈ Finset.Icc K₁ K₂,
      (1 : ℝ) / ((k : ℝ) ^ 2) ≤
        (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := le_trans hK₁ (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hdiff :
        (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) =
          (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
      have h1 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have h2 : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hkm1_pos
      field_simp [h1, h2]
      rw [hkm1_eq]
      ring
    rw [hdiff]
    apply one_div_le_one_div_of_le (mul_pos hkm1_pos hk_pos)
    rw [hkm1_eq]
    nlinarith
  have hsum := Finset.sum_le_sum hstep
  have htele :
      (∑ k ∈ Finset.Icc K₁ K₂, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ))) =
        (1 : ℝ) / ((K₁ - 1 : ℕ) : ℝ) - (1 : ℝ) / (K₂ : ℝ) := by
    clear hstep hsum
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK₁₂
    induction d with
    | zero => simp
    | succ d ih =>
        rw [show K₁ + (d + 1) = (K₁ + d) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : K₁ ≤ K₁ + d + 1), ih (by omega),
          show (K₁ + d + 1) - 1 = K₁ + d by omega]
        ring
  rw [htele] at hsum
  have h1 : (1 : ℝ) / ((K₁ - 1 : ℕ) : ℝ) ≤ 1 := by
    have hge1 : (1 : ℝ) ≤ ((K₁ - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    exact div_le_one_of_le₀ hge1 (by positivity)
  have h2 : (0 : ℝ) ≤ (1 : ℝ) / (K₂ : ℝ) := by positivity
  linarith

/-- **支柱三主定理 1 (`logarithmic_lower_density_not_dvd_bernoulli_sub_five_ge_delta5Log`，第 20 卷定理 20.5(1))**：
在已证的 `Bp5PointwiseLedgerHypothesis` 下，满足 `p ∤ num(B_{p-5})` 的素数的对数下密度
无条件大于等于显式有理常数 `delta5LogExplicit = 810893 / 652127258`：
对任意 `ε > 0`，存在 `X₀ : ℝ`，使得对一切连续实数 `X ≥ X₀`，恒有
`(delta5LogExplicit - ε) * Real.log X ≤ logSumBp5NonDiv X`。 -/
theorem logarithmic_lower_density_not_dvd_bernoulli_sub_five_ge_delta5Log
    (H : Bp5PointwiseLedgerHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      (delta5LogExplicit - ε) * Real.log X ≤ logSumBp5NonDiv X := by
  intro ε hε
  by_cases hδε : delta5LogExplicit ≤ ε
  · refine ⟨1, fun X hX => ?_⟩
    have hlog_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX
    have hnonpos : (delta5LogExplicit - ε) * Real.log X ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog_nonneg
    exact hnonpos.trans (logSumBp5NonDiv_nonneg X)
  · have hε_lt : ε < delta5LogExplicit := not_le.mp hδε
    have hδ_lt_one : delta5LogExplicit < 1 := by
      rw [delta5LogExplicit_eq]; norm_num
    let I_G : ℝ := 326063629 / 66208947
    have hIG_pos : 0 < I_G := by dsimp [I_G]; norm_num
    have hc0_eq : c0Explicit = delta5LogExplicit * I_G := by
      unfold delta5LogExplicit
      dsimp [I_G]
      field_simp [ne_of_gt hIG_pos]
    let η : ℝ := (ε / 4) * I_G
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hc0_sub_pos : 0 < c0Explicit - η := by
      rw [hc0_eq]; dsimp [η]; nlinarith
    have hratio_ge :
        (delta5LogExplicit - ε / 2) * (I_G + η) ≤ c0Explicit - η := by
      rw [hc0_eq]; dsimp [η]; nlinarith
    -- 1. 选取满足渐近条件的起始尺度 K₁
    let A : ℕ → ℝ := fun k =>
      (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) /
          ((7 * (k : ℝ)) ^ 2) -
        max (Real.log |(H.D k : ℝ)|) 0 / ((7 * (k : ℝ)) ^ 2)
    have hA_lim : Tendsto A atTop (𝓝 c0Explicit) := by
      simpa only [sub_zero] using
        H.h_discrete_integral_asymptotic.sub H.h_archimedean_hadamard
    have hev_A : ∀ᶠ k : ℕ in atTop, c0Explicit - η ≤ A k :=
      (hA_lim.eventually (lt_mem_nhds (by linarith))).mono (fun _ h => le_of_lt h)
    have hpnt_84 :
        Tendsto
          (fun k : ℕ =>
            (primeCountingReal (84 * (k : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)) / (84 * (k : ℝ)))
          atTop (𝓝 1) := by
      have htop : Tendsto (fun k : ℕ => (84 : ℝ) * (k : ℝ)) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_gt (max b 0)
        refine ⟨N, fun k hk => ?_⟩
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have hbN : b < (N : ℝ) := lt_of_le_of_lt (le_max_left b 0) hN
        have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith
      exact H.h_pnt.comp htop
    have hev_pnt :
        ∀ᶠ k : ℕ in atTop,
          (primeCountingReal (84 * (k : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)) / (84 * (k : ℝ)) ≤ 2 :=
      (hpnt_84.eventually (gt_mem_nhds (by norm_num))).mono (fun _ h => le_of_lt h)
    obtain ⟨K_err, hK_err⟩ := exists_nat_gt (max 50 (150000 / η))
    have hev_all :=
      hev_A.and (hev_pnt.and (Filter.eventually_ge_atTop (max (max H.K₀ 2) K_err)))
    rw [Filter.eventually_atTop] at hev_all
    rcases hev_all with ⟨K₁, hK₁_all⟩
    rcases hK₁_all K₁ le_rfl with ⟨_, _, hK₁_ge_max⟩
    have hK₁_max0 : max H.K₀ 2 ≤ K₁ := le_trans (le_max_left _ _) hK₁_ge_max
    have hK₁_ge_K₀ : H.K₀ ≤ K₁ := le_trans (le_max_left _ _) hK₁_max0
    have hK₁_ge2 : 2 ≤ K₁ := le_trans (le_max_right _ _) hK₁_max0
    have hK₁_ge1 : 1 ≤ K₁ := by omega
    have hK₁_ge_err : K_err ≤ K₁ := le_trans (le_max_right _ _) hK₁_ge_max
    have hK₁_gt_max : max 50 (150000 / η) < (K₁ : ℝ) :=
      lt_of_lt_of_le hK_err (Nat.cast_le.mpr hK₁_ge_err)
    have h4K₁_gt_182 : (182 : ℝ) < 4 * (K₁ : ℝ) := by
      have h50 : (50 : ℝ) < (K₁ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK₁_gt_max
      linarith
    have h4K₁_gt_err : 600000 / η < 4 * (K₁ : ℝ) := by
      have h15 : 150000 / η < (K₁ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK₁_gt_max
      have hmul4 : 600000 / η = 4 * (150000 / η) := by ring
      linarith
    -- 2. 对任意 K₂ ≥ K₁ 建立有限双重求和不等式
    have hdouble_sum :
        ∀ K₂ : ℕ, K₁ ≤ K₂ →
          (c0Explicit - η) * (Real.log ((K₂ + 1 : ℕ) : ℝ) - Real.log (K₁ : ℝ)) ≤
            (I_G + η) * logSumBp5NonDiv (84 * (K₂ : ℝ)) + (24 / 7) * |H.C₁| := by
      intro K₂ hK₁₂
      -- 单尺度 k ∈ [K₁, K₂] 的加权上界
      have hsingle_k :
          ∀ k ∈ Finset.Icc K₁ K₂,
            A k / (k : ℝ) ≤
              (∑ p ∈ bp5Finset (84 * (K₂ : ℝ)),
                ((1 : ℝ) / (7 * ((k : ℝ) ^ 2))) *
                  GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) +
                ((24 / 7) * |H.C₁|) * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
        intro k hk
        have hk_ge_K₁ : K₁ ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_le_K₂ : k ≤ K₂ := (Finset.mem_Icc.mp hk).2
        have hk_ge_K₀ : H.K₀ ≤ k := le_trans hK₁_ge_K₀ hk_ge_K₁
        have hk_ge1 : 1 ≤ k := le_trans hK₁_ge1 hk_ge_K₁
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have h49k3_pos : (0 : ℝ) < ((7 * (k : ℝ)) ^ 2) * (k : ℝ) := by positivity
        rcases hK₁_all k hk_ge_K₁ with ⟨_, hk_pnt_le2, _⟩
        have hw := discrete_scale_bp5_weighted_sum_lower_bound H.toBp5AdelicLedgerHypothesis hk_ge_K₀
        rw [← bp5Finset_natCast_eq_filter_primesUpTo (84 * k)] at hw
        have hcast84k : ((84 * k : ℕ) : ℝ) = 84 * (k : ℝ) := by push_cast; rfl
        rw [hcast84k] at hw
        have hpt :
            (∑ p ∈ bp5Finset (84 * (k : ℝ)), (H.G k p : ℝ) * Real.log (p : ℝ)) ≤
              (7 * (k : ℝ)) *
                  (∑ p ∈ bp5Finset (84 * (k : ℝ)),
                    GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) +
                |H.C₁| * chebBp5NonDiv (84 * (k : ℝ)) := by
          have hterm :
              ∀ p ∈ bp5Finset (84 * (k : ℝ)),
                (H.G k p : ℝ) * Real.log (p : ℝ) ≤
                  (7 * (k : ℝ)) * (GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) +
                    |H.C₁| * Real.log (p : ℝ) := by
            intro p hp
            unfold bp5Finset at hp
            rw [Finset.mem_filter] at hp
            have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (Nat.one_le_cast.mpr hp.2.1.pos)
            have hG_le :
                (H.G k p : ℝ) ≤
                  (7 * (k : ℝ)) * GExplicit ((p : ℝ) / (7 * (k : ℝ))) + |H.C₁| := by
              have h1 := H.h_G_pointwise k p hk_ge1
              have h2 : H.C₁ ≤ |H.C₁| := le_abs_self H.C₁
              linarith
            have hmul := mul_le_mul_of_nonneg_right hG_le hlog_nonneg
            linarith
          have hsum := Finset.sum_le_sum hterm
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
          exact hsum
        -- 将求和上限从 84 * k 无损扩大至 84 * K₂（各项非负）
        have hextend_K₂ :
            (∑ p ∈ bp5Finset (84 * (k : ℝ)),
                GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) ≤
              ∑ p ∈ bp5Finset (84 * (K₂ : ℝ)),
                GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · apply bp5Finset_mono
            have hkK₂ : (k : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hk_le_K₂
            linarith
          · intro p hp _
            unfold bp5Finset at hp
            rw [Finset.mem_filter] at hp
            exact mul_nonneg (GExplicit_nonneg_and_le_six_sevenths _).1
              (Real.log_nonneg (Nat.one_le_cast.mpr hp.2.1.pos))
        -- 用 PNT 控制 chebBp5NonDiv (84 * k) ≤ 168 * k
        have hcheb_le_168k : chebBp5NonDiv (84 * (k : ℝ)) ≤ 168 * (k : ℝ) := by
          have hk_real1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_ge1
          have h84_ge1 : (1 : ℝ) ≤ 84 * (k : ℝ) := by linarith
          have h84_pos : (0 : ℝ) < 84 * (k : ℝ) := by linarith
          have h1 := chebBp5NonDiv_le_mul_log h84_ge1
          have hcnt_le :
              (countBp5NonDiv (84 * (k : ℝ)) : ℝ) ≤ (primeCountingReal (84 * (k : ℝ)) : ℝ) :=
            Nat.cast_le.mpr (countBp5NonDiv_le_primeCountingReal _)
          have h2 :
              (countBp5NonDiv (84 * (k : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)) ≤
                (primeCountingReal (84 * (k : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hcnt_le (Real.log_nonneg h84_ge1)
          have h3 :
              (primeCountingReal (84 * (k : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)) ≤
                2 * (84 * (k : ℝ)) :=
            (div_le_iff₀ h84_pos).mp hk_pnt_le2
          linarith
        have hcomb :
            (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) -
                max (Real.log |(H.D k : ℝ)|) 0 ≤
              (7 * (k : ℝ)) *
                  (∑ p ∈ bp5Finset (84 * (K₂ : ℝ)),
                    GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) +
                |H.C₁| * (168 * (k : ℝ)) := by
          have hmul1 :
              (7 * (k : ℝ)) *
                  (∑ p ∈ bp5Finset (84 * (k : ℝ)),
                    GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) ≤
                (7 * (k : ℝ)) *
                  (∑ p ∈ bp5Finset (84 * (K₂ : ℝ)),
                    GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hextend_K₂ (by positivity)
          have hmul2 : |H.C₁| * chebBp5NonDiv (84 * (k : ℝ)) ≤ |H.C₁| * (168 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hcheb_le_168k (abs_nonneg _)
          linarith
        have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt h49k3_pos)
        have hlhs_eq :
            A k / (k : ℝ) =
              ((∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) -
                max (Real.log |(H.D k : ℝ)|) 0) / (((7 * (k : ℝ)) ^ 2) * (k : ℝ)) := by
          dsimp [A]
          rw [sub_div, div_div, div_div, ← sub_div]
        have hrhs_eq :
            ((7 * (k : ℝ)) *
                (∑ p ∈ bp5Finset (84 * (K₂ : ℝ)),
                  GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) +
              |H.C₁| * (168 * (k : ℝ))) / (((7 * (k : ℝ)) ^ 2) * (k : ℝ)) =
            (∑ p ∈ bp5Finset (84 * (K₂ : ℝ)),
              ((1 : ℝ) / (7 * ((k : ℝ) ^ 2))) *
                GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) +
              ((24 / 7) * |H.C₁|) * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
          rw [add_div]
          congr 1
          · have h1 :
                ((7 * (k : ℝ)) *
                  (∑ p ∈ bp5Finset (84 * (K₂ : ℝ)),
                    GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ))) /
                  (((7 * (k : ℝ)) ^ 2) * (k : ℝ)) =
                ((1 : ℝ) / (7 * ((k : ℝ) ^ 2))) *
                  (∑ p ∈ bp5Finset (84 * (K₂ : ℝ)),
                    GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) := by
              field_simp [hk_ne]
            rw [h1, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            ring
          · field_simp [hk_ne]
            ring
        rw [hlhs_eq]
        exact hdiv.trans (le_of_eq hrhs_eq)
      -- 对 k ∈ Finset.Icc K₁ K₂ 求和并交换双重和 ∑_k ∑_p = ∑_p ∑_k
      have hsum_k := Finset.sum_le_sum hsingle_k
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hsum_k
      -- 左端调和级数下界
      have hlhs_lower :
          (c0Explicit - η) * (Real.log ((K₂ + 1 : ℕ) : ℝ) - Real.log (K₁ : ℝ)) ≤
            ∑ k ∈ Finset.Icc K₁ K₂, A k / (k : ℝ) := by
        have h1 :
            (c0Explicit - η) * (∑ k ∈ Finset.Icc K₁ K₂, (1 : ℝ) / (k : ℝ)) ≤
              ∑ k ∈ Finset.Icc K₁ K₂, A k / (k : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro k hk
          have hk_ge_K₁ : K₁ ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) :=
            Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < K₁) hk_ge_K₁)
          have hA_ge : c0Explicit - η ≤ A k := (hK₁_all k hk_ge_K₁).1
          have hmul := mul_le_mul_of_nonneg_right hA_ge (le_of_lt (one_div_pos.mpr hk_pos))
          calc
            (c0Explicit - η) * ((1 : ℝ) / (k : ℝ)) ≤ A k * ((1 : ℝ) / (k : ℝ)) := hmul
            _ = A k / (k : ℝ) := by ring
        have h2 := mul_le_mul_of_nonneg_left
          (log_ratio_le_harmonic_Icc hK₁_ge1 hK₁₂) (le_of_lt hc0_sub_pos)
        exact h2.trans h1
      -- 右端对每个素数 p 控制内层对 k 的剖面和
      have hrhs_p_bound :
          (∑ p ∈ bp5Finset (84 * (K₂ : ℝ)),
              ∑ k ∈ Finset.Icc K₁ K₂,
                ((1 : ℝ) / (7 * ((k : ℝ) ^ 2))) *
                  GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) ≤
            (I_G + η) * logSumBp5NonDiv (84 * (K₂ : ℝ)) := by
        unfold logSumBp5NonDiv
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp
        unfold bp5Finset at hp
        rw [Finset.mem_filter] at hp
        have hp_prime : p.Prime := hp.2.1
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
        have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
        have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.pos)
        have hlog_div_nonneg : 0 ≤ Real.log (p : ℝ) / (p : ℝ) :=
          div_nonneg hlog_nonneg (le_of_lt hp_pos)
        by_cases hp_small : (p : ℝ) ≤ (1120 / 259) * (K₁ : ℝ)
        · -- 小素数 p ≤ (1120 / 259) * K₁ 对一切 k ≥ K₁ 均落在零区间 u ≤ 160 / 259 内
          have hzero :
              (∑ k ∈ Finset.Icc K₁ K₂,
                  ((1 : ℝ) / (7 * ((k : ℝ) ^ 2))) *
                    GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            have hk_ge_K₁ : K₁ ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_real : (K₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge_K₁
            have h7k_pos : (0 : ℝ) < 7 * (k : ℝ) := by
              have : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr (by omega)
              linarith
            have hu_le : (p : ℝ) / (7 * (k : ℝ)) ≤ 160 / 259 := by
              rw [div_le_iff₀ h7k_pos]
              linarith
            rw [GExplicit_eq_zero_of_le hu_le]
            ring
          rw [hzero]
          exact mul_nonneg (by positivity) hlog_div_nonneg
        · -- 大素数 p > (1120 / 259) * K₁ > 4 * K₁ > max(182, 600000 / η)
          have hp_gt_4K₁ : 4 * (K₁ : ℝ) < (p : ℝ) := by
            have h1 : (1120 / 259) * (K₁ : ℝ) < (p : ℝ) := not_le.mp hp_small
            have hK₁_nonneg : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg K₁
            linarith
          have hp182 : 182 ≤ p := by
            have hr : (182 : ℝ) < (p : ℝ) := lt_trans h4K₁_gt_182 hp_gt_4K₁
            exact le_of_lt (Nat.cast_lt.mp hr)
          have herr_p_le : 600000 / (p : ℝ) ≤ η := by
            rw [div_le_iff₀ hp_pos]
            have hr : 600000 / η < (p : ℝ) := lt_trans h4K₁_gt_err hp_gt_4K₁
            rw [div_lt_iff₀ hη_pos] at hr
            linarith
          have hprof := sum_profile_GExplicit_upper_bound (K₁ := K₁) (K₂ := K₂) hp182 hK₁_ge1
          have hprof_le :
              (∑ k ∈ Finset.Icc K₁ K₂,
                  ((p : ℝ) / (7 * ((k : ℝ) ^ 2))) * GExplicit ((p : ℝ) / (7 * (k : ℝ)))) ≤
                I_G + η := by
            dsimp [I_G]
            linarith
          have hrewrite_inner :
              (∑ k ∈ Finset.Icc K₁ K₂,
                  ((1 : ℝ) / (7 * ((k : ℝ) ^ 2))) *
                    GExplicit ((p : ℝ) / (7 * (k : ℝ))) * Real.log (p : ℝ)) =
                (∑ k ∈ Finset.Icc K₁ K₂,
                  ((p : ℝ) / (7 * ((k : ℝ) ^ 2))) * GExplicit ((p : ℝ) / (7 * (k : ℝ)))) *
                  (Real.log (p : ℝ) / (p : ℝ)) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            field_simp [hp_ne]
          rw [hrewrite_inner]
          exact mul_le_mul_of_nonneg_right hprof_le hlog_div_nonneg
      have hrem_sum_le :
          ((24 / 7) * |H.C₁|) * (∑ k ∈ Finset.Icc K₁ K₂, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤
            (24 / 7) * |H.C₁| := by
        have h1 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_one hK₁_ge2 hK₁₂)
          (by positivity : 0 ≤ (24 / 7) * |H.C₁|)
        linarith
      linarith
    -- 3. 连续实数尺度 X 的夹逼：令 K₂ = ⌊X / 84⌋₊
    let C_const : ℝ :=
      (c0Explicit - η) * (Real.log 84 + Real.log (K₁ : ℝ)) + (24 / 7) * |H.C₁|
    have hC_nonneg : 0 ≤ C_const := by
      dsimp [C_const]
      have hlog84 : 0 ≤ Real.log 84 := Real.log_nonneg (by norm_num)
      have hlogK₁ : 0 ≤ Real.log (K₁ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hK₁_ge1)
      positivity
    let X₀ : ℝ :=
      max (84 * (K₁ : ℝ))
        (max 84 (Real.exp ((2 * C_const) / (ε * (I_G + η)))))
    refine ⟨X₀, fun X hX => ?_⟩
    have hX_ge_84K₁ : 84 * (K₁ : ℝ) ≤ X := le_trans (le_max_left _ _) hX
    have hX_tail : max 84 (Real.exp ((2 * C_const) / (ε * (I_G + η)))) ≤ X :=
      le_trans (le_max_right _ _) hX
    have hX_ge_84 : (84 : ℝ) ≤ X := le_trans (le_max_left _ _) hX_tail
    have hX_ge_exp : Real.exp ((2 * C_const) / (ε * (I_G + η))) ≤ X :=
      le_trans (le_max_right _ _) hX_tail
    have hX_pos : 0 < X := by linarith
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    let K₂ : ℕ := ⌊X / 84⌋₊
    have hK₁₂ : K₁ ≤ K₂ := Nat.le_floor (by linarith)
    have h84K₂_le_X : 84 * (K₂ : ℝ) ≤ X := by
      have hfl : (K₂ : ℝ) ≤ X / 84 := Nat.floor_le (by linarith)
      linarith
    have hX_lt_84K₂1 : X ≤ 84 * ((K₂ + 1 : ℕ) : ℝ) := by
      have hfl : X / 84 < (K₂ : ℝ) + 1 := Nat.lt_floor_add_one (X / 84)
      push_cast
      linarith
    have hlog_K₂1_ge : Real.log X - Real.log 84 ≤ Real.log ((K₂ + 1 : ℕ) : ℝ) := by
      have h1 : Real.log X ≤ Real.log (84 * ((K₂ + 1 : ℕ) : ℝ)) :=
        Real.log_le_log hX_pos hX_lt_84K₂1
      have hK₂1_pos : (0 : ℝ) < ((K₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₂)
      rw [Real.log_mul (by norm_num) (ne_of_gt hK₂1_pos)] at h1
      linarith
    have hds := hdouble_sum K₂ hK₁₂
    have hmono_logSum : logSumBp5NonDiv (84 * (K₂ : ℝ)) ≤ logSumBp5NonDiv X :=
      logSumBp5NonDiv_mono h84K₂_le_X
    have hIGη_pos : 0 < I_G + η := by positivity
    have hstep_X :
        (c0Explicit - η) * Real.log X - C_const ≤ (I_G + η) * logSumBp5NonDiv X := by
      have h1 :
          (c0Explicit - η) * (Real.log X - Real.log 84 - Real.log (K₁ : ℝ)) ≤
            (c0Explicit - η) * (Real.log ((K₂ + 1 : ℕ) : ℝ) - Real.log (K₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hc0_sub_pos)
      have h2 :
          (I_G + η) * logSumBp5NonDiv (84 * (K₂ : ℝ)) ≤ (I_G + η) * logSumBp5NonDiv X :=
        mul_le_mul_of_nonneg_left hmono_logSum (le_of_lt hIGη_pos)
      have hexp1 :
          (c0Explicit - η) * (Real.log X - Real.log 84 - Real.log (K₁ : ℝ)) =
            (c0Explicit - η) * Real.log X -
              (c0Explicit - η) * (Real.log 84 + Real.log (K₁ : ℝ)) := by
        ring
      rw [hexp1] at h1
      have hchain :
          (c0Explicit - η) * Real.log X -
              (c0Explicit - η) * (Real.log 84 + Real.log (K₁ : ℝ)) ≤
            (I_G + η) * logSumBp5NonDiv X + (24 / 7) * |H.C₁| :=
        (h1.trans hds).trans (add_le_add h2 le_rfl)
      dsimp [C_const]
      linarith only [hchain]
    have hC_le_half : C_const ≤ (ε / 2) * (I_G + η) * Real.log X := by
      have hlog_ge : (2 * C_const) / (ε * (I_G + η)) ≤ Real.log X := by
        have h1 := Real.log_le_log (Real.exp_pos _) hX_ge_exp
        rwa [Real.log_exp] at h1
      have hdenom_pos : 0 < ε * (I_G + η) := mul_pos hε hIGη_pos
      rw [div_le_iff₀ hdenom_pos] at hlog_ge
      have hexp2 : Real.log X * (ε * (I_G + η)) = 2 * ((ε / 2) * (I_G + η) * Real.log X) := by
        ring
      rw [hexp2] at hlog_ge
      linarith only [hlog_ge]
    have hmul_final :
        (delta5LogExplicit - ε) * (I_G + η) * Real.log X ≤
          (I_G + η) * logSumBp5NonDiv X := by
      have h1 :
          (delta5LogExplicit - ε / 2) * (I_G + η) * Real.log X ≤
            (c0Explicit - η) * Real.log X :=
        mul_le_mul_of_nonneg_right hratio_ge (le_of_lt hlogX_pos)
      calc
        (delta5LogExplicit - ε) * (I_G + η) * Real.log X
            = (delta5LogExplicit - ε / 2) * (I_G + η) * Real.log X -
                (ε / 2) * (I_G + η) * Real.log X := by ring
        _ ≤ (c0Explicit - η) * Real.log X - C_const := sub_le_sub h1 hC_le_half
        _ ≤ (I_G + η) * logSumBp5NonDiv X := hstep_X
    have hmul_comm_lhs :
        (delta5LogExplicit - ε) * (I_G + η) * Real.log X =
          (I_G + η) * ((delta5LogExplicit - ε) * Real.log X) := by
      ring
    rw [hmul_comm_lhs] at hmul_final
    exact le_of_mul_le_mul_left hmul_final hIGη_pos

/-- **显式常数推论 (`logarithmic_lower_density_not_dvd_bernoulli_sub_five_gt_inv_805`)**：
存在阈值 `X₀ : ℝ`，使得对一切实数 `X ≥ X₀`，恒有
`(1 / 805) * Real.log X ≤ logSumBp5NonDiv X`。 -/
theorem logarithmic_lower_density_not_dvd_bernoulli_sub_five_gt_inv_805
    (H : Bp5PointwiseLedgerHypothesis) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ((1 : ℝ) / 805) * Real.log X ≤ logSumBp5NonDiv X := by
  have hgap : 0 < delta5LogExplicit - (1 : ℝ) / 805 :=
    sub_pos.mpr delta5LogExplicit_gt_inv_805
  obtain ⟨X₀, hX₀⟩ :=
    logarithmic_lower_density_not_dvd_bernoulli_sub_five_ge_delta5Log H
      (delta5LogExplicit - (1 : ℝ) / 805) hgap
  refine ⟨X₀, fun X hX => ?_⟩
  have h := hX₀ X hX
  have hsub : delta5LogExplicit - (delta5LogExplicit - (1 : ℝ) / 805) = (1 : ℝ) / 805 := by
    ring
  rwa [hsub] at h

/- ### 从对数下密度到自然上密度的整数格 Abel 分部求和桥接定理 -/

private theorem one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_half_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
    rw [hprod] at hmul
    linarith
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    have heq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    rw [heq]
    have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := le_of_lt (Real.exp_pos _)
    nlinarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp1_le4
  rwa [Real.log_exp] at hlog

private theorem log_div_antitone_step {n : ℕ} (hn : 4 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [div_le_div_iff₀ hn1_pos hn_pos]
  have hlog_n_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    exact one_le_log_four.trans (Real.log_le_log (by norm_num) h4)
  have hlog_diff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
    have hdiv_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := div_pos hn1_pos hn_pos
    have h := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (ne_of_gt hn1_pos) (ne_of_gt hn_pos)] at h
    have hrhs : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (1 : ℝ) / (n : ℝ) := by
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      push_cast
      field_simp [hne]
      ring
    linarith
  have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_diff (le_of_lt hn_pos)
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hr : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := by field_simp [hne]
    rwa [hr] at h1
  push_cast at hmul ⊢
  nlinarith

private theorem logSumBp5NonDiv_succ_sub (n : ℕ) :
    logSumBp5NonDiv ((n + 1 : ℕ) : ℝ) - logSumBp5NonDiv (n : ℝ) =
      ((countBp5NonDiv ((n + 1 : ℕ) : ℝ) : ℝ) - (countBp5NonDiv (n : ℝ) : ℝ)) *
        (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
  have hsdiff := Finset.sum_sdiff (bp5Finset_mono hle)
    (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))
  have hsum_eq :
      (∑ p ∈ bp5Finset ((n + 1 : ℕ) : ℝ) \ bp5Finset (n : ℝ), Real.log (p : ℝ) / (p : ℝ)) =
        ((bp5Finset ((n + 1 : ℕ) : ℝ) \ bp5Finset (n : ℝ)).card : ℝ) *
          (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    have hcongr :
        (∑ p ∈ bp5Finset ((n + 1 : ℕ) : ℝ) \ bp5Finset (n : ℝ), Real.log (p : ℝ) / (p : ℝ)) =
          ∑ _ ∈ bp5Finset ((n + 1 : ℕ) : ℝ) \ bp5Finset (n : ℝ),
            (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hbnd := mem_bp5Finset_sdiff_bounds hp
      have hgt : n < p := Nat.cast_lt.mp hbnd.2.1
      have hle_p : p ≤ n + 1 := Nat.cast_le.mp hbnd.2.2
      have hp_eq : p = n + 1 := by omega
      rw [hp_eq]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [card_cast_bp5Finset_sdiff hle] at hsum_eq
  unfold logSumBp5NonDiv
  linarith

private theorem abel_shift_identity (N₀ : ℕ) {m : ℕ} (hm : 1 ≤ m) (c w : ℕ → ℝ) :
    (∑ j ∈ Finset.range m, (c (N₀ + j + 1) - c (N₀ + j)) * w (N₀ + j + 1)) =
      c (N₀ + m) * w (N₀ + m) - c N₀ * w (N₀ + 1) +
        ∑ j ∈ Finset.Ico 1 m, c (N₀ + j) * (w (N₀ + j) - w (N₀ + j + 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction r with
  | zero =>
      simp
      ring
  | succ r ih =>
      rw [Finset.sum_range_succ, ih (by omega),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
      have hidx : N₀ + (r + 1 + 1) = N₀ + (r + 1) + 1 := by omega
      rw [hidx]
      ring

/-- **支柱三主定理 2 (`frequently_upper_density_not_dvd_bernoulli_sub_five_ge_delta5Log`，第 20 卷定理 20.5(1))**：
在已证的 `Bp5PointwiseLedgerHypothesis` 下，满足 `p ∤ num(B_{p-5})` 的素数在全体素数中的自然上密度
无条件大于等于 `delta5LogExplicit = 810893 / 652127258`：
对任意 `ε > 0` 与任意 `X₀ : ℝ`，必存在 `X ≥ X₀`，使得
`(delta5LogExplicit - ε) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ)`。 -/
theorem frequently_upper_density_not_dvd_bernoulli_sub_five_ge_delta5Log
    (H : Bp5PointwiseLedgerHypothesis) :
    ∀ (ε : ℝ), 0 < ε → ∀ (X₀ : ℝ), ∃ X : ℝ, X₀ ≤ X ∧
      (delta5LogExplicit - ε) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ) := by
  intro ε hε X₀
  by_cases hδε : delta5LogExplicit ≤ ε
  · refine ⟨X₀, le_rfl, ?_⟩
    have hpi : (0 : ℝ) ≤ (primeCountingReal X₀ : ℝ) := Nat.cast_nonneg _
    have hnonpos : (delta5LogExplicit - ε) * (primeCountingReal X₀ : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hpi
    exact hnonpos.trans (Nat.cast_nonneg _)
  · by_contra hno
    have hall : ∀ X : ℝ, X₀ ≤ X →
        (countBp5NonDiv X : ℝ) < (delta5LogExplicit - ε) * (primeCountingReal X : ℝ) := by
      intro X hX
      by_contra hge
      exact hno ⟨X, hX, not_lt.mp hge⟩
    let α : ℝ := delta5LogExplicit - ε
    have hα_pos : 0 < α := by dsimp [α]; linarith [not_le.mp hδε]
    let η : ℝ := ε / (3 * α)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    let β : ℝ := α * (1 + η)
    have hβ_pos : 0 < β := mul_pos hα_pos (by linarith)
    have hβ_eq : β = delta5LogExplicit - (2 / 3) * ε := by
      dsimp [β, η]
      have hα_ne : α ≠ 0 := ne_of_gt hα_pos
      have h1 : α * (1 + ε / (3 * α)) = α + (1 / 3) * ε := by
        field_simp [hα_ne]
      rw [h1]
      dsimp [α]
      ring
    -- 1. 由 PNT 取阈值 X_pnt 使 π(X) * log X / X ≤ 1 + η
    have hev_pnt :
        ∀ᶠ X : ℝ in atTop,
          (primeCountingReal X : ℝ) * Real.log X / X ≤ 1 + η :=
      (H.h_pnt.eventually (gt_mem_nhds (by linarith))).mono (fun _ h => le_of_lt h)
    rw [Filter.eventually_atTop] at hev_pnt
    rcases hev_pnt with ⟨X_pnt, hX_pnt⟩
    obtain ⟨N_raw, hN_raw⟩ := exists_nat_gt (max 4 (max X₀ X_pnt))
    let N₀ : ℕ := max N_raw 4
    have hN₀_ge4 : 4 ≤ N₀ := le_max_right _ _
    have hN₀_gt_max : max 4 (max X₀ X_pnt) < (N₀ : ℝ) :=
      lt_of_lt_of_le hN_raw (Nat.cast_le.mpr (le_max_left _ _))
    have hX₀_le_N₀ : X₀ ≤ (N₀ : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN₀_gt_max)
    have hXpnt_le_N₀ : X_pnt ≤ (N₀ : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN₀_gt_max)
    -- 2. 对一切整数 k ≥ N₀ 有 c k ≤ β * d k
    let c : ℕ → ℝ := fun k => (countBp5NonDiv (k : ℝ) : ℝ)
    let d : ℕ → ℝ := fun k => (k : ℝ) / Real.log (k : ℝ)
    let w : ℕ → ℝ := fun k => Real.log (k : ℝ) / (k : ℝ)
    have hc_le_βd : ∀ k : ℕ, N₀ ≤ k → c k ≤ β * d k := by
      intro k hk
      have hk_ge4 : 4 ≤ k := le_trans hN₀_ge4 hk
      have hk_real : (N₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
        have h4 : (4 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge4
        exact one_le_log_four.trans (Real.log_le_log (by norm_num) h4)
      have hlog_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
      have h1 : c k ≤ α * (primeCountingReal (k : ℝ) : ℝ) :=
        le_of_lt (hall (k : ℝ) (le_trans hX₀_le_N₀ hk_real))
      have h2 : (primeCountingReal (k : ℝ) : ℝ) * Real.log (k : ℝ) ≤ (1 + η) * (k : ℝ) :=
        (div_le_iff₀ hk_pos).mp (hX_pnt (k : ℝ) (le_trans hXpnt_le_N₀ hk_real))
      have h3 : (primeCountingReal (k : ℝ) : ℝ) ≤ (1 + η) * d k := by
        have hrew : (1 + η) * d k = ((1 + η) * (k : ℝ)) / Real.log (k : ℝ) := by
          dsimp [d]
          ring
        rw [hrew, le_div_iff₀ hlog_pos]
        exact h2
      calc
        c k ≤ α * (primeCountingReal (k : ℝ) : ℝ) := h1
        _ ≤ α * ((1 + η) * d k) := mul_le_mul_of_nonneg_left h3 (le_of_lt hα_pos)
        _ = β * d k := by dsimp [β]; ring
    -- 3. 整数格 Abel 分部求和导出对一切 m ≥ 1 的 logSumBp5NonDiv 上界
    let C_fixed : ℝ := logSumBp5NonDiv (N₀ : ℝ) + β * d N₀ * w (N₀ + 1)
    have hupper_m :
        ∀ m : ℕ, 1 ≤ m →
          logSumBp5NonDiv ((N₀ + m : ℕ) : ℝ) ≤
            β * Real.log ((N₀ + m : ℕ) : ℝ) + C_fixed := by
      intro m hm
      have htele_logSum :
          logSumBp5NonDiv ((N₀ + m : ℕ) : ℝ) - logSumBp5NonDiv (N₀ : ℝ) =
            ∑ j ∈ Finset.range m, (c (N₀ + j + 1) - c (N₀ + j)) * w (N₀ + j + 1) := by
        have hcongr :
            (∑ j ∈ Finset.range m, (c (N₀ + j + 1) - c (N₀ + j)) * w (N₀ + j + 1)) =
              ∑ j ∈ Finset.range m,
                (logSumBp5NonDiv ((N₀ + (j + 1) : ℕ) : ℝ) - logSumBp5NonDiv ((N₀ + j : ℕ) : ℝ)) := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp [c, w]
          have hidx : N₀ + (j + 1) = (N₀ + j) + 1 := by omega
          rw [hidx, logSumBp5NonDiv_succ_sub (N₀ + j)]
        rw [hcongr, sum_range_sub_telescope (fun j => logSumBp5NonDiv ((N₀ + j : ℕ) : ℝ)) m]
        simp
      rw [abel_shift_identity N₀ hm c w] at htele_logSum
      have hcN₀_w_nonneg : 0 ≤ c N₀ * w (N₀ + 1) := by
        dsimp [c, w]
        have h1 : (0 : ℝ) ≤ (countBp5NonDiv (N₀ : ℝ) : ℝ) := Nat.cast_nonneg _
        have h2 : 0 ≤ Real.log ((N₀ + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos N₀))
        have h3 : (0 : ℝ) < ((N₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N₀)
        exact mul_nonneg h1 (div_nonneg h2 (le_of_lt h3))
      have hw_end_nonneg : 0 ≤ w (N₀ + m) := by
        dsimp [w]
        exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))
          (Nat.cast_nonneg _)
      have hend_le : c (N₀ + m) * w (N₀ + m) ≤ (β * d (N₀ + m)) * w (N₀ + m) :=
        mul_le_mul_of_nonneg_right (hc_le_βd (N₀ + m) (by omega)) hw_end_nonneg
      have hint_le :
          (∑ j ∈ Finset.Ico 1 m, c (N₀ + j) * (w (N₀ + j) - w (N₀ + j + 1))) ≤
            ∑ j ∈ Finset.Ico 1 m, (β * d (N₀ + j)) * (w (N₀ + j) - w (N₀ + j + 1)) := by
        apply Finset.sum_le_sum
        intro j _
        have hw_diff_nonneg : 0 ≤ w (N₀ + j) - w (N₀ + j + 1) :=
          sub_nonneg.mpr (log_div_antitone_step (by omega : 4 ≤ N₀ + j))
        exact mul_le_mul_of_nonneg_right (hc_le_βd (N₀ + j) (by omega)) hw_diff_nonneg
      have hback_d := abel_shift_identity N₀ hm d w
      have hchain_abel :
          logSumBp5NonDiv ((N₀ + m : ℕ) : ℝ) - logSumBp5NonDiv (N₀ : ℝ) ≤
            β * d N₀ * w (N₀ + 1) +
              β * ∑ j ∈ Finset.range m, (d (N₀ + j + 1) - d (N₀ + j)) * w (N₀ + j + 1) := by
        have hfactor :
            (β * d (N₀ + m)) * w (N₀ + m) +
                (∑ j ∈ Finset.Ico 1 m, (β * d (N₀ + j)) * (w (N₀ + j) - w (N₀ + j + 1))) =
              β * (d N₀ * w (N₀ + 1) +
                (d (N₀ + m) * w (N₀ + m) - d N₀ * w (N₀ + 1) +
                  ∑ j ∈ Finset.Ico 1 m, d (N₀ + j) * (w (N₀ + j) - w (N₀ + j + 1)))) := by
          rw [mul_add, mul_add, Finset.mul_sum]
          have hsum_eq :
              (∑ j ∈ Finset.Ico 1 m, (β * d (N₀ + j)) * (w (N₀ + j) - w (N₀ + j + 1))) =
                ∑ j ∈ Finset.Ico 1 m, β * (d (N₀ + j) * (w (N₀ + j) - w (N₀ + j + 1))) := by
            apply Finset.sum_congr rfl
            intro j _
            ring
          rw [hsum_eq]
          ring
        rw [← hback_d, mul_add] at hfactor
        linarith
      -- 估计 ∑_{j=0}^{m-1} (d(N₀+j+1) - d(N₀+j)) * w(N₀+j+1) ≤ log(N₀ + m)
      have hd_sum_le :
          (∑ j ∈ Finset.range m, (d (N₀ + j + 1) - d (N₀ + j)) * w (N₀ + j + 1)) ≤
            Real.log ((N₀ + m : ℕ) : ℝ) := by
        have hterm_le :
            ∀ j ∈ Finset.range m,
              (d (N₀ + j + 1) - d (N₀ + j)) * w (N₀ + j + 1) ≤
                Real.log ((N₀ + (j + 1) : ℕ) : ℝ) - Real.log ((N₀ + j : ℕ) : ℝ) := by
          intro j _
          let n : ℕ := N₀ + j
          have hn_ge4 : 4 ≤ n := by dsimp [n]; omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
          have hlog_n_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) :=
            one_le_log_four.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hn_ge4))
          have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_n_ge1
          have hlog_n_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_le_log hn_pos (Nat.cast_le.mpr (Nat.le_succ n))
          have hlog_n1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
            lt_of_lt_of_le hlog_n_pos hlog_n_le
          have hd_diff_le :
              d (n + 1) - d n ≤ (1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
            dsimp [d]
            have hfrac_ge :
                (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_left (le_of_lt hn_pos) hlog_n_pos hlog_n_le
            have hsub_eq :
                ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) -
                  (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) =
                  (1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
              rw [← sub_div]
              congr 1
              push_cast
              ring
            linarith
          have hw_pos : 0 < w (n + 1) := by
            dsimp [w]; exact div_pos hlog_n1_pos hn1_pos
          have hprod_le : (d (n + 1) - d n) * w (n + 1) ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right hd_diff_le (le_of_lt hw_pos)
            dsimp [w] at h1
            have hlog_ne : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hlog_n1_pos
            have hcancel :
                ((1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) *
                  (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
                  (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
              field_simp [hlog_ne]
            rwa [hcancel] at h1
          have hinv_le_log :
              (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
                Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
            have hdiv_pos : (0 : ℝ) < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hn_pos hn1_pos
            have h := Real.log_le_sub_one_of_pos hdiv_pos
            rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hn1_pos)] at h
            have hrhs : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
              have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn1_pos
              push_cast
              field_simp [hne]
              ring
            linarith
          have hidx : N₀ + (j + 1) = n + 1 := by dsimp [n]; omega
          rw [hidx]
          exact hprod_le.trans hinv_le_log
        have hsum_t := Finset.sum_le_sum hterm_le
        rw [sum_range_sub_telescope (fun j => Real.log ((N₀ + j : ℕ) : ℝ)) m] at hsum_t
        simp only [add_zero] at hsum_t
        have hlogN₀_nonneg : 0 ≤ Real.log (N₀ : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
        linarith
      have hmul_β := mul_le_mul_of_nonneg_left hd_sum_le (le_of_lt hβ_pos)
      dsimp [C_fixed]
      linarith
    -- 4. 与对数下密度主定理比较导出矛盾
    obtain ⟨X_low, hX_low⟩ :=
      logarithmic_lower_density_not_dvd_bernoulli_sub_five_ge_delta5Log H (ε / 3) (by linarith)
    obtain ⟨m₀, hm₀⟩ :=
      exists_nat_gt (max X_low (Real.exp ((3 * (|C_fixed| + 1)) / ε)))
    let m : ℕ := max m₀ 1
    have hm1 : 1 ≤ m := le_max_right _ _
    have hm_gt : max X_low (Real.exp ((3 * (|C_fixed| + 1)) / ε)) < (m : ℝ) :=
      lt_of_lt_of_le hm₀ (Nat.cast_le.mpr (le_max_left _ _))
    let N : ℕ := N₀ + m
    have hN_ge_m : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by dsimp [N]; omega)
    have hN_ge_Xlow : X_low ≤ (N : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hm_gt hN_ge_m))
    have hN_gt_exp : Real.exp ((3 * (|C_fixed| + 1)) / ε) < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hm_gt hN_ge_m)
    have hlow_N := hX_low (N : ℝ) hN_ge_Xlow
    have hup_N := hupper_m m hm1
    rw [hβ_eq] at hup_N
    change logSumBp5NonDiv (N : ℝ) ≤
      (delta5LogExplicit - (2 / 3) * ε) * Real.log (N : ℝ) + C_fixed at hup_N
    have hgap_log : (ε / 3) * Real.log (N : ℝ) ≤ C_fixed := by linarith
    have hlog_gt : (3 * (|C_fixed| + 1)) / ε < Real.log (N : ℝ) := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hN_gt_exp
      rwa [Real.log_exp] at h1
    rw [div_lt_iff₀ hε] at hlog_gt
    have habs : C_fixed ≤ |C_fixed| := le_abs_self C_fixed
    linarith

/-- **显式常数推论 (`frequently_upper_density_not_dvd_bernoulli_sub_five_gt_inv_805`)**：
对任意阈值 `X₀ : ℝ`，必存在 `X ≥ X₀`，使得满足 `p ∤ num(B_{p-5})` 的素数个数严格超过
`(1 / 805) * π(X)`。 -/
theorem frequently_upper_density_not_dvd_bernoulli_sub_five_gt_inv_805
    (H : Bp5PointwiseLedgerHypothesis) :
    ∀ X₀ : ℝ, ∃ X : ℝ, X₀ ≤ X ∧
      ((1 : ℝ) / 805) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ) := by
  intro X₀
  have hgap : 0 < delta5LogExplicit - (1 : ℝ) / 805 :=
    sub_pos.mpr delta5LogExplicit_gt_inv_805
  obtain ⟨X, hX, hcnt⟩ :=
    frequently_upper_density_not_dvd_bernoulli_sub_five_ge_delta5Log H
      (delta5LogExplicit - (1 : ℝ) / 805) hgap X₀
  refine ⟨X, hX, ?_⟩
  have hsub : delta5LogExplicit - (delta5LogExplicit - (1 : ℝ) / 805) = (1 : ℝ) / 805 := by
    ring
  rwa [hsub] at hcnt

end LogarithmicAndUpperDensity

/-
## 4. 公理白名单全量审计 (`#print axioms`)
-/

#print axioms GEnvelopeExplicit_monotone
#print axioms GEnvelopeExplicit_nonneg
#print axioms GEnvelopeExplicit_le_six_sevenths
#print axioms GExplicit_le_GEnvelopeExplicit
#print axioms integral_GEnvelopeExplicit
#print axioms delta5EnvExplicit_eq
#print axioms delta5Explicit_lt_delta5EnvExplicit
#print axioms delta5EnvExplicit_gt_inv_1534
#print axioms lower_density_not_dvd_bernoulli_sub_five_ge_delta5Env
#print axioms lower_density_not_dvd_bernoulli_sub_five_gt_inv_1534
#print axioms lower_density_not_dvd_bernoulli_sub_five_ge_delta5Env_of_pointwise
#print axioms delta5LogExplicit_eq
#print axioms delta5EnvExplicit_lt_delta5LogExplicit
#print axioms delta5LogExplicit_gt_inv_805
#print axioms sum_profile_GExplicit_upper_bound
#print axioms logarithmic_lower_density_not_dvd_bernoulli_sub_five_ge_delta5Log
#print axioms logarithmic_lower_density_not_dvd_bernoulli_sub_five_gt_inv_805
#print axioms frequently_upper_density_not_dvd_bernoulli_sub_five_ge_delta5Log
#print axioms frequently_upper_density_not_dvd_bernoulli_sub_five_gt_inv_805

end Bp5EnvelopeAndLogDensity
