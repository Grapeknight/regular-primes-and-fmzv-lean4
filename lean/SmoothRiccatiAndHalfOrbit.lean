/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import EulerBernoulliRigidity

/-!
# 平滑伯努利/正切序列的特征 0 无分母 Riccati 卷积与广义伯努利偶素理想半整性模块 (`SmoothRiccatiAndHalfOrbit`)

本模块无条件形式化证明 `notes/06_ATG_Dimension_Gap_and_FilA.md` §2.3 定理 2.2(1)
与 `notes/08_ERH_Growing_Order_and_Seki_Optimization.md` §2.1 引理 2.1(2) 中的两大纯代数支柱定理
（严格零 `sorry`、零自定义 `axiom`、零 `native_decide`、零微积分依赖）：

1. **平滑伯努利序列与正切数的特征 0 无分母二项式 Riccati 二次卷积定理（`06` 号报告定理 2.2(1)）**：
   - 定义平滑伯努利有理数
     `smoothBernoulli k := ((2 : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k) / (2 * (k : ℚ))`（初值 `smoothBernoulli 1 = 1 / 4`）
     以及正切数 `tangentNum k := (2 : ℚ) ^ (2 * k) * smoothBernoulli k`（初值 `tangentNum 1 = 1`）；
   - 在形式幂级数环 `PowerSeries ℚ` 中构造倍角缩放同态 `psScale` 与双曲正切生成级数 `F₂`
     （满足 `F₂ * (exp + 1) = exp - 1` 与精确常系数 Riccati 微分代数方程 `2 * Θ F₂ = X * (1 - F₂ ^ 2)`），
     无条件证明对一切 `k ≥ 2`：
     `smoothBernoulli k = - ∑ i ∈ Finset.Ico 1 k, (Nat.choose (2 * k - 2) (2 * i - 1) : ℚ) * smoothBernoulli i * smoothBernoulli (k - i)`
     以及 `tangentNum k = - ∑ i ∈ Finset.Ico 1 k, (Nat.choose (2 * k - 2) (2 * i - 1) : ℚ) * tangentNum i * tangentNum (k - i)`！

2. **Sylvester–Lipschitz 正切数纯整性定理与奇素数极点全局清零性质（无需调用 von Staudt–Clausen）**：
   - 仅由 `tangentNum 1 = 1` 与上述无分母整数二项式卷积递推，强归纳无条件证出：对一切 `k ≥ 1`，
     `tangentNum k` 恒为整数（分母 `(tangentNum k).den = 1`，即
     `∃ T : ℤ, (T : ℚ) = (2 : ℚ) ^ (2 * k) * ((2 : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k) / (2 * (k : ℚ))`）；
   - 进一步导出精细 `2`-进整除性：对 `k ≥ 2` 恒有 `2 ∣ T`（从而偶 Genocchi 数 `2 * tangentNum k` 恒被 `4` 整除），
     对 `k ≥ 3` 恒有 `4 ∣ T`（乃至 `8 ∣ T`）；
   - 由此一行无条件导出奇素数极点全局清零定理 `isLocalInt_smoothBernoulli`：
     对任意奇素数 `p`（`p ≠ 2`）和**任意** `k ≥ 1`（即使 `(p - 1) ∣ 2 * k` 或 `p ∣ k`！），`IsLocalInt p (smoothBernoulli k)` 恒成立！

3. **广义伯努利和 `B_{1, χ}` 偶素理想半整性核心代数配对引理（`08` 号报告引理 2.1(2) 支撑定理）**：
   - 对任意奇素数 `p ≥ 3` 与满足 `Nat.Coprime c p`（或 `Nat.Coprime c (2 * p)`）的正奇数 `c`（`Odd c`）：
     无条件证明区间反射整数商互补恒等式：对一切 `1 ≤ a < p`（特别地对 `1 ≤ a ≤ (p - 1) / 2`），
     `c * a / p + c * (p - a) / p = c - 1`（偶数！），故 `(2 : ℤ) ∣ (((c * a / p : ℕ) : ℤ) - ((c * (p - a) / p : ℕ) : ℤ))`；
   - 对任意取值于加法交换群/交换环 `R` 的奇映射 `χ : ℕ → R`（满足 `1 ≤ a < p → χ (p - a) = - χ a`），
     无条件证明 Voronoi 商和 `∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ℤ) • χ a` 恒属于 `2 • ⊤`
     （即存在显式闭合元素 `y : R` 使得该和精确等于 `(2 : ℕ) • y` / `2 * y`）。
-/

open Finset
open EulerBernoulliRigidity

namespace SmoothRiccatiAndHalfOrbit

/- ## 1. 平滑伯努利序列、正切数与形式幂级数倍角缩放算子 `psScale` -/

/-- 底数 `2` 平滑化的伯努利序列：`b̃_k = (2^(2k) - 1) * B_{2k} / (2k)`。 -/
def smoothBernoulli (k : ℕ) : ℚ :=
  ((2 : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k) / (2 * (k : ℚ))

/-- 带符号正切数（Tangent Numbers）：`T_k = 2^(2k) * b̃_k = 2^(2k) * (2^(2k) - 1) * B_{2k} / (2k)`。 -/
def tangentNum (k : ℕ) : ℚ :=
  (2 : ℚ) ^ (2 * k) * smoothBernoulli k

/-- 欧拉算子 `psTheta` 对加法的线性性。 -/
theorem psTheta_add (f g : PowerSeries ℚ) :
    psTheta (f + g) = psTheta f + psTheta g := by
  ext k
  simp only [coeff_psTheta, map_add]
  ring

/-- 形式幂级数自变量缩放算子 `(psScale c f)(X) = f(c X)`：第 `n` 项系数乘以 `c ^ n`。 -/
noncomputable def psScale (c : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => c ^ n * PowerSeries.coeff n f

@[simp]
theorem coeff_psScale (c : ℚ) (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (psScale c f) = c ^ n * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n _

theorem psScale_one (c : ℚ) : psScale c 1 = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_one]

theorem psScale_sub (c : ℚ) (f g : PowerSeries ℚ) :
    psScale c (f - g) = psScale c f - psScale c g := by
  ext n
  simp only [coeff_psScale, map_sub]
  ring

/-- `psScale c` 保持形式幂级数乘法。 -/
theorem psScale_mul (c : ℚ) (f g : PowerSeries ℚ) :
    psScale c (f * g) = psScale c f * psScale c g := by
  ext n
  simp only [coeff_psScale, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : c ^ n = c ^ i * c ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  ring

theorem psScale_two_X : psScale 2 PowerSeries.X = 2 * PowerSeries.X := by
  ext n
  rw [coeff_psScale, two_mul PowerSeries.X, map_add, PowerSeries.coeff_X]
  split_ifs with hn
  · subst hn
    ring
  · ring

/-- 指数形式幂级数的纯代数倍角恒等式：`exp(2X) = exp(X) ^ 2`。 -/
theorem psScale_two_exp :
    psScale 2 (PowerSeries.exp ℚ) = PowerSeries.exp ℚ * PowerSeries.exp ℚ := by
  ext n
  rw [coeff_psScale, PowerSeries.coeff_exp, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hfac_ne
  rw [Finset.mul_sum]
  have hlhs : (n.factorial : ℚ) * ((2 : ℚ) ^ n * (1 / (n.factorial : ℚ))) = (2 : ℚ) ^ n := by
    field_simp [hfac_ne]
  have hrhs : ∑ i ∈ Finset.range (n + 1),
      (n.factorial : ℚ) * ((1 / (i.factorial : ℚ)) * (1 / ((n - i).factorial : ℚ))) =
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℚ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hif : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hnif : ((n - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    have hchoose : (Nat.choose n i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    rw [← hchoose]
    field_simp [hif, hnif]
  rw [hlhs, hrhs]
  exact_mod_cast (Nat.sum_range_choose n).symm

/-- 形式幂级数中左乘 `X` 的消去律：`X * f = X * g → f = g`。 -/
theorem eq_of_X_mul_eq {f g : PowerSeries ℚ}
    (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h
  simpa only [PowerSeries.coeff_succ_X_mul] using hn

/- ## 2. 双曲正切级数 `tanhHalfPS` 的常系数 Riccati 微分方程与二次卷积定理 -/

/-- 未消 `X` 的平滑伯努利差级数：`G(X) = 2 * (B(2X) - B(X)) + X`。 -/
noncomputable def smoothDiffPS : PowerSeries ℚ :=
  2 * (psScale 2 (bernoulliPowerSeries ℚ) - bernoulliPowerSeries ℚ) + PowerSeries.X

/-- 双曲正切半角形式幂级数 `F₂(X) = tanh(X / 2)`（满足 `X * F₂(X) = G(X)`）。 -/
noncomputable def tanhHalfPS : PowerSeries ℚ :=
  PowerSeries.mk fun m => PowerSeries.coeff (m + 1) smoothDiffPS

theorem coeff_two_ps : ∀ n : ℕ, PowerSeries.coeff n (2 : PowerSeries ℚ) = if n = 0 then 2 else 0 := by
  intro n
  have h : (2 : PowerSeries ℚ) = 1 + 1 := one_add_one_eq_two.symm
  rw [h, map_add, PowerSeries.coeff_one]
  split_ifs <;> ring

theorem two_mul_coeff (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (2 * f) = 2 * PowerSeries.coeff n f := by
  have h : 2 * f = f + f := two_mul f
  rw [h, map_add]
  ring

theorem coeff_smoothDiffPS_zero : PowerSeries.coeff 0 smoothDiffPS = 0 := by
  unfold smoothDiffPS
  rw [map_add, two_mul_coeff, map_sub, coeff_psScale, PowerSeries.coeff_X]
  simp [bernoulliPowerSeries]

theorem coeff_smoothDiffPS_one : PowerSeries.coeff 1 smoothDiffPS = 0 := by
  unfold smoothDiffPS
  rw [map_add, two_mul_coeff, map_sub, coeff_psScale, PowerSeries.coeff_X]
  simp only [pow_one, ↓reduceIte, bernoulliPowerSeries, PowerSeries.coeff_mk,
    Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_one, Nat.cast_one, div_one,
    bernoulli_one]
  norm_num

theorem X_mul_tanhHalfPS : PowerSeries.X * tanhHalfPS = smoothDiffPS := by
  ext n
  cases n with
  | zero =>
      rw [PowerSeries.coeff_zero_X_mul, coeff_smoothDiffPS_zero]
  | succ m =>
      rw [PowerSeries.coeff_succ_X_mul]
      exact PowerSeries.coeff_mk m _

/-- `tanhHalfPS` 在偶数指标处系数恒为 `0`。 -/
theorem coeff_tanhHalfPS_even (m : ℕ) :
    PowerSeries.coeff (2 * m) tanhHalfPS = 0 := by
  unfold tanhHalfPS
  rw [PowerSeries.coeff_mk]
  cases m with
  | zero =>
      exact coeff_smoothDiffPS_one
  | succ r =>
      unfold smoothDiffPS
      rw [map_add, two_mul_coeff, map_sub, coeff_psScale, PowerSeries.coeff_X]
      have hne1 : 2 * (r + 1) + 1 ≠ 1 := by omega
      have hodd : Odd (2 * (r + 1) + 1) := ⟨r + 1, by ring⟩
      have hgt1 : 1 < 2 * (r + 1) + 1 := by omega
      simp only [hne1, ↓reduceIte, bernoulliPowerSeries, PowerSeries.coeff_mk,
        Algebra.algebraMap_self, RingHom.id_apply, bernoulli_eq_zero_of_odd hodd hgt1,
        zero_div, mul_zero, sub_self, add_zero]

/-- `tanhHalfPS` 在奇数指标 `2k - 1`（`k ≥ 1`）处的系数精确为 `2 * smoothBernoulli k / (2k - 1)!`。 -/
theorem coeff_tanhHalfPS_odd {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff (2 * k - 1) tanhHalfPS =
      2 * smoothBernoulli k / ((2 * k - 1).factorial : ℚ) := by
  have hsucc : (2 * k - 1) + 1 = 2 * k := by omega
  unfold tanhHalfPS
  rw [PowerSeries.coeff_mk, hsucc]
  unfold smoothDiffPS smoothBernoulli
  rw [map_add, two_mul_coeff, map_sub, coeff_psScale, PowerSeries.coeff_X]
  have hne1 : 2 * k ≠ 1 := by omega
  simp only [hne1, ↓reduceIte, add_zero, bernoulliPowerSeries, PowerSeries.coeff_mk,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hfac : (2 * k).factorial = (2 * k) * (2 * k - 1).factorial := by
    conv_lhs => rw [← hsucc, Nat.factorial_succ, hsucc]
  have hfac_cast : ((2 * k).factorial : ℚ) = 2 * (k : ℚ) * ((2 * k - 1).factorial : ℚ) := by
    rw [hfac]
    push_cast
    ring
  rw [hfac_cast]
  have hk_ne : (2 * (k : ℚ)) ≠ 0 := by positivity
  have hfm_ne : ((2 * k - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hk_ne, hfm_ne]

/-- 双曲正切级数的基本指数代数方程：`F₂ * (exp + 1) = exp - 1`。 -/
theorem tanhHalfPS_mul_exp_add_one :
    tanhHalfPS * (PowerSeries.exp ℚ + 1) = PowerSeries.exp ℚ - 1 := by
  let E := PowerSeries.exp ℚ
  let B := bernoulliPowerSeries ℚ
  have hB : B * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hB2 : psScale 2 B * (E * E - 1) = 2 * PowerSeries.X := by
    have h := congrArg (psScale 2) hB
    rw [psScale_mul, psScale_sub, psScale_two_exp, psScale_one, psScale_two_X] at h
    exact h
  have hG_quad : smoothDiffPS * (E * E - 1) = PowerSeries.X * (E - 1) ^ 2 := by
    unfold smoothDiffPS
    have hsplit : E * E - 1 = (E - 1) * (E + 1) := by ring
    calc
      (2 * (psScale 2 B - B) + PowerSeries.X) * (E * E - 1)
          = 2 * (psScale 2 B * (E * E - 1)) - 2 * ((B * (E - 1)) * (E + 1)) +
              PowerSeries.X * (E * E - 1) := by
            conv_lhs =>
              rw [add_mul]
              lhs
              rw [mul_assoc, sub_mul]
              rhs
              rw [hsplit, ← mul_assoc]
            ring
      _ = 2 * (2 * PowerSeries.X) - 2 * (PowerSeries.X * (E + 1)) +
            PowerSeries.X * (E * E - 1) := by rw [hB2, hB]
      _ = PowerSeries.X * (E - 1) ^ 2 := by ring
  -- 两边同乘 B，利用 B * (E - 1) = X 消去因子 (E - 1)
  have hG_lin : smoothDiffPS * (E + 1) = PowerSeries.X * (E - 1) := by
    apply eq_of_X_mul_eq
    have hmulB := congrArg (B * ·) hG_quad
    calc
      PowerSeries.X * (smoothDiffPS * (E + 1))
          = (B * (E - 1)) * (smoothDiffPS * (E + 1)) := by rw [hB]
      _ = B * (smoothDiffPS * (E * E - 1)) := by ring
      _ = B * (PowerSeries.X * (E - 1) ^ 2) := hmulB
      _ = PowerSeries.X * ((B * (E - 1)) * (E - 1)) := by ring
      _ = PowerSeries.X * (PowerSeries.X * (E - 1)) := by rw [hB]
  apply eq_of_X_mul_eq
  calc
    PowerSeries.X * (tanhHalfPS * (E + 1))
        = (PowerSeries.X * tanhHalfPS) * (E + 1) := by ring
    _ = smoothDiffPS * (E + 1) := by rw [X_mul_tanhHalfPS]
    _ = PowerSeries.X * (E - 1) := hG_lin

/-- 初值定理：`smoothBernoulli 1 = 1 / 4` 且 `tangentNum 1 = 1`（由生成级数一次项直接读出）。 -/
theorem smoothBernoulli_one : smoothBernoulli 1 = 1 / 4 := by
  have h := congrArg (PowerSeries.coeff 1) tanhHalfPS_mul_exp_add_one
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hc0 : PowerSeries.coeff 0 tanhHalfPS = 0 := coeff_tanhHalfPS_even 0
  have hc1 : PowerSeries.coeff 1 tanhHalfPS = 2 * smoothBernoulli 1 := by
    have h1 := coeff_tanhHalfPS_odd (k := 1) (by omega)
    simpa using h1
  rw [hc0, zero_mul, zero_add] at h
  simp only [Nat.sub_self, map_add, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
    ↓reduceIte, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
    Algebra.algebraMap_self, RingHom.id_apply, hc1] at h
  have hne : (1 : ℕ) ≠ 0 := by omega
  simp only [hne, ↓reduceIte, sub_zero] at h
  linarith

theorem tangentNum_one : tangentNum 1 = 1 := by
  unfold tangentNum
  rw [smoothBernoulli_one]
  norm_num

/-- **双曲正切级数的纯代数常系数 Riccati 微分方程**：
`2 * psTheta tanhHalfPS = X * (1 - tanhHalfPS ^ 2)`！ -/
theorem tanhHalfPS_riccati :
    2 * psTheta tanhHalfPS = PowerSeries.X * (1 - tanhHalfPS ^ 2) := by
  let E := PowerSeries.exp ℚ
  let F := tanhHalfPS
  have hFE : F * (E + 1) = E - 1 := tanhHalfPS_mul_exp_add_one
  -- 关键逆元恒等式：(1 - F) * E = 1 + F 且 (E + 1) * (1 - F) = 2
  have h1 : (1 - F) * E = 1 + F := by
    calc
      (1 - F) * E = E - (F * (E + 1) - F) := by ring
      _ = E - ((E - 1) - F) := by rw [hFE]
      _ = 1 + F := by ring
  have hinv : (E + 1) * (1 - F) = 2 := by
    calc
      (E + 1) * (1 - F) = (1 - F) * E + (1 - F) := by ring
      _ = (1 + F) + (1 - F) := by rw [h1]
      _ = (1 : PowerSeries ℚ) + 1 := by ring
      _ = 2 := one_add_one_eq_two
  -- 对 F * (E + 1) = E - 1 作用欧拉算子 Θ
  have hdiff := congrArg psTheta hFE
  rw [psTheta_mul, psTheta_add, psTheta_sub, psTheta_exp, psTheta_one, add_zero, sub_zero] at hdiff
  have htheta_lin : psTheta F * (E + 1) = PowerSeries.X * (1 + F) := by
    calc
      psTheta F * (E + 1)
          = (psTheta F * (E + 1) + F * (PowerSeries.X * E)) - F * (PowerSeries.X * E) := by ring
      _ = PowerSeries.X * E - F * (PowerSeries.X * E) := by rw [hdiff]
      _ = PowerSeries.X * ((1 - F) * E) := by ring
      _ = PowerSeries.X * (1 + F) := by rw [h1]
  -- 两边右乘 (1 - F) 闭合 Riccati 二次方程
  calc
    2 * psTheta F = psTheta F * 2 := by ring
    _ = psTheta F * ((E + 1) * (1 - F)) := by rw [hinv]
    _ = (psTheta F * (E + 1)) * (1 - F) := by ring
    _ = (PowerSeries.X * (1 + F)) * (1 - F) := by rw [htheta_lin]
    _ = PowerSeries.X * (1 - F ^ 2) := by ring

/-- **核心定理 1A（平滑伯努利序列的无分母整数二项式 Riccati 二次卷积恒等式，`06` 号报告定理 2.2(1)）**：
对一切自然数 `k ≥ 2`，有
`smoothBernoulli k =
  - ∑ i ∈ Finset.Ico 1 k, (Nat.choose (2 * k - 2) (2 * i - 1) : ℚ) * smoothBernoulli i * smoothBernoulli (k - i)`！ -/
theorem smoothBernoulli_riccati_convolution {k : ℕ} (hk : 2 ≤ k) :
    smoothBernoulli k =
      - ∑ i ∈ Finset.Ico 1 k,
          (Nat.choose (2 * k - 2) (2 * i - 1) : ℚ) *
            smoothBernoulli i * smoothBernoulli (k - i) := by
  let F := tanhHalfPS
  have hric := congrArg (PowerSeries.coeff (2 * k - 1)) tanhHalfPS_riccati
  have h2k1 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
  -- 1. 化简左端：coeff (2k - 1) (2 * Θ F) = 4 * smoothBernoulli k / (2k - 2)!
  have hlhs : PowerSeries.coeff (2 * k - 1) (2 * psTheta tanhHalfPS) =
      4 * smoothBernoulli k / ((2 * k - 2).factorial : ℚ) := by
    rw [two_mul_coeff, coeff_psTheta, coeff_tanhHalfPS_odd (by omega)]
    have hfac : (2 * k - 1).factorial = (2 * k - 1) * (2 * k - 2).factorial := by
      conv_lhs => rw [h2k1, Nat.factorial_succ, ← h2k1]
    have hfac_cast : ((2 * k - 1).factorial : ℚ) =
        ((2 * k - 1 : ℕ) : ℚ) * ((2 * k - 2).factorial : ℚ) := by
      rw [hfac, Nat.cast_mul]
    rw [hfac_cast]
    have h2k1_ne : ((2 * k - 1 : ℕ) : ℚ) ≠ 0 := by
      have : 0 < 2 * k - 1 := by omega
      positivity
    have hfm_ne : ((2 * k - 2).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h2k1_ne, hfm_ne]
    ring
  -- 2. 化简右端：coeff (2k - 1) (X * (1 - F^2)) = - coeff (2k - 2) (F * F)
  have hrhs_raw : PowerSeries.coeff (2 * k - 1) (PowerSeries.X * (1 - tanhHalfPS ^ 2)) =
      - ∑ m ∈ Finset.range (2 * k - 1),
          PowerSeries.coeff m F * PowerSeries.coeff (2 * k - 2 - m) F := by
    conv_lhs => rw [h2k1, PowerSeries.coeff_succ_X_mul]
    rw [map_sub, PowerSeries.coeff_one]
    have h2k2_ne : 2 * k - 2 ≠ 0 := by omega
    simp only [h2k2_ne, ↓reduceIte, zero_sub, neg_inj]
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hr_len : (2 * k - 2).succ = 2 * k - 1 := by omega
    rw [hr_len]
  -- 3. 过滤出奇数指标 m = 2 * i - 1 (1 ≤ i < k)
  have hodd_only :
      ∑ m ∈ Finset.range (2 * k - 1),
          PowerSeries.coeff m F * PowerSeries.coeff (2 * k - 2 - m) F =
        ∑ i ∈ Finset.Ico 1 k,
          (4 * smoothBernoulli i * smoothBernoulli (k - i)) /
            (((2 * i - 1).factorial : ℚ) * ((2 * (k - i) - 1).factorial : ℚ)) := by
    have hvanish : ∀ m ∈ Finset.range (2 * k - 1), ¬ Odd m →
        PowerSeries.coeff m F * PowerSeries.coeff (2 * k - 2 - m) F = 0 := by
      intro m _ hnot_odd
      obtain ⟨r, hr⟩ : Even m := Nat.not_odd_iff_even.mp hnot_odd
      have hm2r : m = 2 * r := by omega
      rw [hm2r]
      have h0 : PowerSeries.coeff (2 * r) F = 0 := coeff_tanhHalfPS_even r
      rw [h0, zero_mul]
    rw [← Finset.sum_filter_of_ne (p := Odd)
      (fun m hm hne => by by_contra hnot; exact hne (hvanish m hm hnot))]
    refine Finset.sum_nbij' (fun m => (m + 1) / 2) (fun i => 2 * i - 1) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hm ⊢
      rcases hm with ⟨hlt, ⟨r, hr⟩⟩
      omega
    · intro i hi
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨by omega, ⟨i - 1, by omega⟩⟩
    · intro m hm
      simp only [Finset.mem_filter] at hm
      rcases hm.2 with ⟨r, hr⟩
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rcases hm with ⟨hlt, ⟨r, hr⟩⟩
      let i := (m + 1) / 2
      have hi1 : 1 ≤ i := by omega
      have hki1 : 1 ≤ k - i := by omega
      have hm_eq : m = 2 * i - 1 := by omega
      have hsub_eq : 2 * k - 2 - m = 2 * (k - i) - 1 := by omega
      conv_lhs => rw [hm_eq]
      have hsub2 : 2 * k - 2 - (2 * i - 1) = 2 * (k - i) - 1 := by omega
      rw [hsub2]
      have hc1 : PowerSeries.coeff (2 * i - 1) F =
          2 * smoothBernoulli i / ((2 * i - 1).factorial : ℚ) := coeff_tanhHalfPS_odd hi1
      have hc2 : PowerSeries.coeff (2 * (k - i) - 1) F =
          2 * smoothBernoulli (k - i) / ((2 * (k - i) - 1).factorial : ℚ) :=
        coeff_tanhHalfPS_odd hki1
      rw [hc1, hc2]
      change (2 * smoothBernoulli i / ((2 * i - 1).factorial : ℚ)) *
          (2 * smoothBernoulli (k - i) / ((2 * (k - i) - 1).factorial : ℚ)) =
        (4 * smoothBernoulli i * smoothBernoulli (k - i)) /
          (((2 * i - 1).factorial : ℚ) * ((2 * (k - i) - 1).factorial : ℚ))
      ring
  rw [hlhs, hrhs_raw, hodd_only] at hric
  -- 4. 两边同乘 (2k - 2)! / 4 化为精确二项式系数
  have hfm_ne : ((2 * k - 2).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmul := congrArg ((((2 * k - 2).factorial : ℚ) / 4) * ·) hric
  have hlhs2 : (((2 * k - 2).factorial : ℚ) / 4) *
      (4 * smoothBernoulli k / ((2 * k - 2).factorial : ℚ)) = smoothBernoulli k := by
    field_simp [hfm_ne]
  have hrhs2 : (((2 * k - 2).factorial : ℚ) / 4) *
      (- ∑ i ∈ Finset.Ico 1 k,
        (4 * smoothBernoulli i * smoothBernoulli (k - i)) /
          (((2 * i - 1).factorial : ℚ) * ((2 * (k - i) - 1).factorial : ℚ))) =
      - ∑ i ∈ Finset.Ico 1 k,
          (Nat.choose (2 * k - 2) (2 * i - 1) : ℚ) *
            smoothBernoulli i * smoothBernoulli (k - i) := by
    rw [mul_neg, neg_inj, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hle : 2 * i - 1 ≤ 2 * k - 2 := by omega
    have hsub : (2 * k - 2) - (2 * i - 1) = 2 * (k - i) - 1 := by omega
    have hf1 : ((2 * i - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((2 * (k - i) - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hchoose : (Nat.choose (2 * k - 2) (2 * i - 1) : ℚ) *
        ((2 * i - 1).factorial : ℚ) * ((2 * (k - i) - 1).factorial : ℚ) =
        ((2 * k - 2).factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub] at hnat
      exact_mod_cast hnat
    rw [← hchoose]
    field_simp [hf1, hf2]
  rwa [hlhs2, hrhs2] at hmul

/-- **核心定理 1B（正切数 `tangentNum` 的无分母整数二项式卷积恒等式）**：
对一切自然数 `k ≥ 2`，有
`tangentNum k =
  - ∑ i ∈ Finset.Ico 1 k, (Nat.choose (2 * k - 2) (2 * i - 1) : ℚ) * tangentNum i * tangentNum (k - i)`！ -/
theorem tangentNum_riccati_convolution {k : ℕ} (hk : 2 ≤ k) :
    tangentNum k =
      - ∑ i ∈ Finset.Ico 1 k,
          (Nat.choose (2 * k - 2) (2 * i - 1) : ℚ) *
            tangentNum i * tangentNum (k - i) := by
  unfold tangentNum
  rw [smoothBernoulli_riccati_convolution hk, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_Ico] at hi
  have hexp : 2 * k = 2 * i + 2 * (k - i) := by omega
  rw [hexp, pow_add]
  ring

/- ## 3. Sylvester–Lipschitz 正切数纯整性定理与奇素数全局局部整性 -/

/-- **核心定理 2A（Sylvester–Lipschitz 正切数纯整性定理 — 零 von Staudt–Clausen 依赖！）**：
对一切 `k ≥ 1`，`tangentNum k` 恒为有理整数，即存在 `T : ℤ` 使得
`(T : ℚ) = tangentNum k = (2 : ℚ) ^ (2 * k) * ((2 : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k) / (2 * (k : ℚ))`
（从而 `(tangentNum k).den = 1`）！ -/
theorem exists_int_eq_tangentNum :
    ∀ {k : ℕ}, 1 ≤ k → ∃ T : ℤ, (T : ℚ) = tangentNum k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      by_cases hk1 : k = 1
      · subst hk1
        exact ⟨1, by rw [tangentNum_one]; norm_num⟩
      · have hk2 : 2 ≤ k := by omega
        rw [tangentNum_riccati_convolution hk2]
        -- 对有限集合 Ico 1 k 上每一项证明其属于 ℤ，从而负和亦属于 ℤ
        have hterm_int : ∀ i ∈ Finset.Ico 1 k,
            ∃ z : ℤ, (z : ℚ) =
              (Nat.choose (2 * k - 2) (2 * i - 1) : ℚ) *
                tangentNum i * tangentNum (k - i) := by
          intro i hi
          rw [Finset.mem_Ico] at hi
          rcases ih i hi.2 hi.1 with ⟨Ti, hTi⟩
          rcases ih (k - i) (by omega) (by omega) with ⟨Tki, hTki⟩
          refine ⟨(Nat.choose (2 * k - 2) (2 * i - 1) : ℤ) * Ti * Tki, ?_⟩
          push_cast
          rw [hTi, hTki]
        choose g hg using hterm_int
        refine ⟨- ∑ i ∈ Finset.Ico 1 k,
            if hmem : i ∈ Finset.Ico 1 k then g i hmem else 0, ?_⟩
        push_cast
        rw [neg_inj]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [hi, ↓reduceDIte]
        exact hg i hi

/-- `tangentNum k` 的显式展开式整性定理。 -/
theorem exists_int_eq_mersenne_bernoulli_scaled {k : ℕ} (hk : 1 ≤ k) :
    ∃ T : ℤ, (T : ℚ) =
      (2 : ℚ) ^ (2 * k) * ((2 : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k) / (2 * (k : ℚ)) := by
  rcases exists_int_eq_tangentNum hk with ⟨T, hT⟩
  refine ⟨T, ?_⟩
  rw [hT]
  unfold tangentNum smoothBernoulli
  ring

/-- 正切数有理表示的既约分母恒为 `1`。 -/
theorem tangentNum_den_eq_one {k : ℕ} (hk : 1 ≤ k) :
    (tangentNum k).den = 1 := by
  rcases exists_int_eq_tangentNum hk with ⟨T, hT⟩
  rw [← hT]
  exact Rat.den_intCast T

/-- 奇偶吸收辅助引理：中心奇指标二项式系数 `Nat.choose (4 * m - 2) (2 * m - 1)`（`m ≥ 1`）恒为偶数。 -/
theorem two_dvd_central_odd_choose {m : ℕ} (hm : 1 ≤ m) :
    2 ∣ Nat.choose (4 * m - 2) (2 * m - 1) := by
  have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * m - 1 ≤ 4 * m - 2)
  have hsub1 : (4 * m - 2) - (2 * m - 1) = 2 * m - 1 := by omega
  rw [hsub1] at hc1
  have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * m - 2 ≤ 4 * m - 3)
  have hsub2 : (4 * m - 3) - (2 * m - 2) = 2 * m - 1 := by omega
  rw [hsub2] at hc2
  have hfac_top : (4 * m - 2).factorial = 2 * (2 * m - 1) * (4 * m - 3).factorial := by
    have h1 : 4 * m - 2 = (4 * m - 3) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    have h2 : (4 * m - 3) + 1 = 2 * (2 * m - 1) := by omega
    rw [h2]
  have hfac_mid : (2 * m - 1).factorial = (2 * m - 1) * (2 * m - 2).factorial := by
    have h1 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
  have hcancel_pos : 0 < (2 * m - 1).factorial * (2 * m - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have heq : Nat.choose (4 * m - 2) (2 * m - 1) = 2 * Nat.choose (4 * m - 3) (2 * m - 2) := by
    apply Nat.eq_of_mul_eq_mul_right hcancel_pos
    calc
      Nat.choose (4 * m - 2) (2 * m - 1) * ((2 * m - 1).factorial * (2 * m - 1).factorial)
          = Nat.choose (4 * m - 2) (2 * m - 1) * (2 * m - 1).factorial * (2 * m - 1).factorial := by
            ring
      _ = (4 * m - 2).factorial := hc1
      _ = 2 * (2 * m - 1) * (4 * m - 3).factorial := hfac_top
      _ = 2 * (2 * m - 1) *
            (Nat.choose (4 * m - 3) (2 * m - 2) * (2 * m - 2).factorial * (2 * m - 1).factorial) := by
            rw [← hc2]
      _ = 2 * Nat.choose (4 * m - 3) (2 * m - 2) *
            (((2 * m - 1) * (2 * m - 2).factorial) * (2 * m - 1).factorial) := by ring
      _ = 2 * Nat.choose (4 * m - 3) (2 * m - 2) *
            ((2 * m - 1).factorial * (2 * m - 1).factorial) := by rw [← hfac_mid]
  exact ⟨Nat.choose (4 * m - 3) (2 * m - 2), heq⟩

/-- 对称区间求和偶整除辅助引理：若整数函数 `f : ℕ → ℤ` 在 `Ico 1 k`（`k ≥ 2`）上满足反射对称 `f (k - i) = f i`，
且在 `k = 2m` 中心点处 `2 ∣ f m`，则 `2 ∣ ∑ i ∈ Ico 1 k, f i`。 -/
theorem two_dvd_symmetric_sum_Ico {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℤ)
    (hsym : ∀ i ∈ Finset.Ico 1 k, f (k - i) = f i)
    (hmid : ∀ m : ℕ, k = 2 * m → 2 ∣ f m) :
    (2 : ℤ) ∣ ∑ i ∈ Finset.Ico 1 k, f i := by
  let S : ℤ := ∑ i ∈ Finset.Ico 1 k, f i
  -- 按 i < k - i、i = k - i、i > k - i 三分拆开
  let A_lt := (Finset.Ico 1 k).filter (fun i => 2 * i < k)
  let A_eq := (Finset.Ico 1 k).filter (fun i => 2 * i = k)
  let A_gt := (Finset.Ico 1 k).filter (fun i => k < 2 * i)
  have hbij : ∑ i ∈ A_gt, f i = ∑ i ∈ A_lt, f i := by
    refine Finset.sum_nbij' (fun i => k - i) (fun j => k - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [A_gt, A_lt, Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      omega
    · intro j hj
      simp only [A_lt, A_gt, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      omega
    · intro i hi
      simp only [A_gt, Finset.mem_filter, Finset.mem_Ico] at hi
      omega
    · intro j hj
      simp only [A_lt, Finset.mem_filter, Finset.mem_Ico] at hj
      omega
    · intro i hi
      simp only [A_gt, Finset.mem_filter] at hi
      exact (hsym i hi.1).symm
  have hpart : S = (∑ i ∈ A_lt, f i) + (∑ i ∈ A_eq, f i) + (∑ i ∈ A_gt, f i) := by
    dsimp [S]
    have hunion1 : (Finset.Ico 1 k).filter (fun i => 2 * i ≤ k) = A_lt ∪ A_eq := by
      ext i
      simp only [A_lt, A_eq, Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj1 : Disjoint A_lt A_eq := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; omega
    have hunion2 : Finset.Ico 1 k =
        ((Finset.Ico 1 k).filter (fun i => 2 * i ≤ k)) ∪ A_gt := by
      ext i
      simp only [A_gt, Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj2 : Disjoint ((Finset.Ico 1 k).filter (fun i => 2 * i ≤ k)) A_gt := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; omega
    conv_lhs => rw [hunion2]
    rw [Finset.sum_union hdisj2, hunion1, Finset.sum_union hdisj1]
  rw [hbij] at hpart
  have h2_lt : (2 : ℤ) ∣ ((∑ i ∈ A_lt, f i) + (∑ i ∈ A_lt, f i)) :=
    ⟨∑ i ∈ A_lt, f i, by ring⟩
  have h2_eq : (2 : ℤ) ∣ ∑ i ∈ A_eq, f i := by
    apply Finset.dvd_sum
    intro m hm
    simp only [A_eq, Finset.mem_filter] at hm
    exact hmid m hm.2.symm
  have hrew : S = ((∑ i ∈ A_lt, f i) + (∑ i ∈ A_lt, f i)) + ∑ i ∈ A_eq, f i := by
    linarith
  change (2 : ℤ) ∣ S
  rw [hrew]
  exact dvd_add h2_lt h2_eq

/-- 正切数精细偶整除性：
- 对一切 `k ≥ 2`，`tangentNum k` 为偶整数（`2 ∣ T`），从而偶 Genocchi 数 `2 * tangentNum k` 恒被 `4` 整除；
- 对一切 `k ≥ 3`，`tangentNum k` 本身恒被 `4` 整除（`4 ∣ T`）！ -/
theorem exists_even_int_eq_tangentNum {k : ℕ} (hk : 2 ≤ k) :
    ∃ T : ℤ, (2 : ℤ) ∣ T ∧ (T : ℚ) = tangentNum k := by
  rcases exists_int_eq_tangentNum (by omega : 1 ≤ k) with ⟨T, hT⟩
  refine ⟨T, ?_, hT⟩
  -- 定义 Ico 1 k 上的整数序列 t
  let t : ℕ → ℤ := fun i => (tangentNum i).num
  have ht_eq : ∀ i ∈ Finset.Ico 1 k, (t i : ℚ) = tangentNum i := by
    intro i hi
    have hden1 : (tangentNum i).den = 1 := tangentNum_den_eq_one (Finset.mem_Ico.mp hi).1
    have hrat := Rat.num_div_den (tangentNum i)
    rw [hden1, Nat.cast_one, div_one] at hrat
    exact hrat
  let f : ℕ → ℤ := fun i => (Nat.choose (2 * k - 2) (2 * i - 1) : ℤ) * t i * t (k - i)
  have hT_sum : T = - ∑ i ∈ Finset.Ico 1 k, f i := by
    apply Int.cast_injective (α := ℚ)
    rw [hT, tangentNum_riccati_convolution hk]
    push_cast
    rw [neg_inj]
    apply Finset.sum_congr rfl
    intro i hi
    have hki : k - i ∈ Finset.Ico 1 k := by
      rw [Finset.mem_Ico] at hi ⊢; omega
    dsimp [f]
    push_cast
    rw [ht_eq i hi, ht_eq (k - i) hki]
  rw [hT_sum, dvd_neg]
  apply two_dvd_symmetric_sum_Ico hk f
  · intro i hi
    rw [Finset.mem_Ico] at hi
    dsimp [f]
    have hkk : k - (k - i) = i := by omega
    have hsym_c : Nat.choose (2 * k - 2) (2 * (k - i) - 1) =
        Nat.choose (2 * k - 2) (2 * i - 1) := by
      have hsub : (2 * k - 2) - (2 * i - 1) = 2 * (k - i) - 1 := by omega
      rw [← hsub]
      exact Nat.choose_symm (by omega)
    rw [hkk, hsym_c]
    ring
  · intro m hm
    dsimp [f]
    have hm1 : 1 ≤ m := by omega
    have h2m : 2 * k - 2 = 4 * m - 2 := by omega
    rw [h2m]
    have hdvd_c : (2 : ℤ) ∣ (Nat.choose (4 * m - 2) (2 * m - 1) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (two_dvd_central_odd_choose hm1)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_c _) _

theorem exists_four_dvd_int_eq_two_mul_tangentNum {k : ℕ} (hk : 2 ≤ k) :
    ∃ G : ℤ, (4 : ℤ) ∣ G ∧ (G : ℚ) = 2 * tangentNum k := by
  rcases exists_even_int_eq_tangentNum hk with ⟨T, ⟨u, rfl⟩, hT⟩
  refine ⟨4 * u, ⟨u, rfl⟩, ?_⟩
  rw [← hT]
  push_cast
  ring

theorem exists_four_dvd_int_eq_tangentNum {k : ℕ} (hk : 3 ≤ k) :
    ∃ T : ℤ, (4 : ℤ) ∣ T ∧ (T : ℚ) = tangentNum k := by
  rcases exists_int_eq_tangentNum (by omega : 1 ≤ k) with ⟨T, hT⟩
  refine ⟨T, ?_, hT⟩
  let t : ℕ → ℤ := fun i => (tangentNum i).num
  have ht_eq : ∀ i ∈ Finset.Ico 1 k, (t i : ℚ) = tangentNum i := by
    intro i hi
    have hden1 : (tangentNum i).den = 1 := tangentNum_den_eq_one (Finset.mem_Ico.mp hi).1
    have hrat := Rat.num_div_den (tangentNum i)
    rw [hden1, Nat.cast_one, div_one] at hrat
    exact hrat
  have ht_even : ∀ i : ℕ, 2 ≤ i → i < k → (2 : ℤ) ∣ t i := by
    intro i hi2 hik
    rcases exists_even_int_eq_tangentNum hi2 with ⟨Ti, hdvd2, hTi⟩
    have hmem : i ∈ Finset.Ico 1 k := by rw [Finset.mem_Ico]; omega
    have heq : Ti = t i := Int.cast_injective (α := ℚ) (hTi.trans (ht_eq i hmem).symm)
    rwa [← heq]
  let f : ℕ → ℤ := fun i => (Nat.choose (2 * k - 2) (2 * i - 1) : ℤ) * t i * t (k - i)
  have hT_sum : T = - ∑ i ∈ Finset.Ico 1 k, f i := by
    apply Int.cast_injective (α := ℚ)
    rw [hT, tangentNum_riccati_convolution (by omega)]
    push_cast
    rw [neg_inj]
    apply Finset.sum_congr rfl
    intro i hi
    have hki : k - i ∈ Finset.Ico 1 k := by rw [Finset.mem_Ico] at hi ⊢; omega
    dsimp [f]; push_cast
    rw [ht_eq i hi, ht_eq (k - i) hki]
  rw [hT_sum, dvd_neg]
  -- 剥离两端 i = 1 与 i = k - 1（因 k ≥ 3，1 ≠ k - 1），中间项 2 ≤ i ≤ k - 2 均含两个偶数因子 t_i, t_{k-i}
  have hsplit : Finset.Ico 1 k = insert 1 (insert (k - 1) (Finset.Ico 2 (k - 1))) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hn1 : (1 : ℕ) ∉ insert (k - 1) (Finset.Ico 2 (k - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hnk1 : k - 1 ∉ Finset.Ico 2 (k - 1) := by simp
  rw [hsplit, Finset.sum_insert hn1, Finset.sum_insert hnk1, ← add_assoc]
  apply dvd_add
  · -- 两端之和 f 1 + f (k - 1) = 2 * (2k - 2) * t 1 * t (k - 1) = 4 * (k - 1) * t 1 * t (k - 1)
    have hc1 : Nat.choose (2 * k - 2) (2 * 1 - 1) = 2 * k - 2 := by
      simp
    have hck1 : Nat.choose (2 * k - 2) (2 * (k - 1) - 1) = 2 * k - 2 := by
      have hsub : (2 * k - 2) - 1 = 2 * (k - 1) - 1 := by omega
      rw [← hsub, Nat.choose_symm (by omega : 1 ≤ 2 * k - 2)]
      exact Nat.choose_one_right (2 * k - 2)
    have hksub : k - (k - 1) = 1 := by omega
    dsimp [f]
    rw [hc1, hck1, hksub]
    have h2k2 : ((2 * k - 2 : ℕ) : ℤ) = 2 * ((k - 1 : ℕ) : ℤ) := by omega
    rw [h2k2]
    refine ⟨((k - 1 : ℕ) : ℤ) * t 1 * t (k - 1), ?_⟩
    ring
  · apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    rcases ht_even i hi.1 (by omega) with ⟨u, hu⟩
    rcases ht_even (k - i) (by omega) (by omega) with ⟨v, hv⟩
    dsimp [f]
    rw [hu, hv]
    refine ⟨(Nat.choose (2 * k - 2) (2 * i - 1) : ℤ) * u * v, ?_⟩
    ring

/-- **核心定理 2B（奇素数极点全局清零定理 — 无需调用 von Staudt–Clausen！）**：
对任意奇素数 `p`（`p.Prime` 且 `p ≠ 2`）及**任意**正整数 `k ≥ 1`（即使 `(p - 1) ∣ 2 * k` 或 `p ∣ k`！），
平滑伯努利数 `smoothBernoulli k = (2^(2k) - 1) * B_{2k} / (2k)` 恒为 `p`-局部整（`IsLocalInt p (smoothBernoulli k)`）！ -/
theorem isLocalInt_smoothBernoulli {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    IsLocalInt p (smoothBernoulli k) := by
  rcases exists_int_eq_tangentNum hk with ⟨T, hT⟩
  have hnot_dvd : ¬ (p : ℤ) ∣ ((2 : ℤ) ^ (2 * k)) := by
    intro hdvd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd2 : p ∣ 2 := Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow hdvd)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd2)
  apply isLocalInt_of_eq_div hp (a := T) (b := (2 : ℤ) ^ (2 * k)) hnot_dvd
  have hpow_ne : ((2 : ℚ) ^ (2 * k)) ≠ 0 := by positivity
  unfold tangentNum at hT
  have hdiv : smoothBernoulli k = (T : ℚ) / ((2 : ℚ) ^ (2 * k)) := by
    rw [hT]
    field_simp [hpow_ne]
  push_cast
  exact hdiv

/- ## 4. 广义伯努利和 `B_{1, χ}` 偶素理想半整性核心代数配对定理 -/

/-- **核心定理 3A（区间反射整数整除互补恒等式）**：
对任意 `p ≥ 2`、满足 `¬ (p ∣ c * a)` 的自然数 `c, a`（其中 `1 ≤ a < p`），
恒有 `c * a / p + c * (p - a) / p = c - 1`！ -/
theorem div_add_div_reflect_eq_pred {p c a : ℕ}
    (ha_pos : 1 ≤ a) (ha_lt : a < p) (hnot_dvd : ¬ p ∣ c * a) :
    c * a / p + c * (p - a) / p = c - 1 := by
  have hp_pos : 0 < p := by omega
  have hc_pos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · exfalso; exact hnot_dvd (by simp)
    · exact hpos
  have hdiv1 : p * (c * a / p) + (c * a) % p = c * a := Nat.div_add_mod (c * a) p
  have hdiv2 : p * (c * (p - a) / p) + (c * (p - a)) % p = c * (p - a) :=
    Nat.div_add_mod (c * (p - a)) p
  have hsum_ca : c * a + c * (p - a) = p * c := by
    calc
      c * a + c * (p - a) = c * (a + (p - a)) := (Nat.mul_add c a (p - a)).symm
      _ = c * p := by rw [Nat.add_sub_of_le (by omega)]
      _ = p * c := Nat.mul_comm c p
  let R := (c * a) % p + (c * (p - a)) % p
  have htot : p * (c * a / p + c * (p - a) / p) + R = p * c := by
    dsimp [R]
    linarith
  have hR_pos : 0 < R := by
    have hmod_ne : (c * a) % p ≠ 0 := fun hm0 => hnot_dvd (Nat.dvd_of_mod_eq_zero hm0)
    dsimp [R]; omega
  have hR_lt : R < 2 * p := by
    have h1 : (c * a) % p < p := Nat.mod_lt _ hp_pos
    have h2 : (c * (p - a)) % p < p := Nat.mod_lt _ hp_pos
    dsimp [R]; omega
  have hdvd_R : p ∣ R := by
    refine ⟨c - (c * a / p + c * (p - a) / p), ?_⟩
    have hle_q : c * a / p + c * (p - a) / p ≤ c := by
      by_contra hgt
      have : p * c < p * (c * a / p + c * (p - a) / p) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
      omega
    rw [Nat.mul_sub_left_distrib]
    omega
  rcases hdvd_R with ⟨r, hr⟩
  have hr1 : r = 1 := by
    have hr_ne0 : r ≠ 0 := by rintro rfl; simp at hr; omega
    have hr_lt2 : r < 2 := by
      by_contra hge2
      have : p * 2 ≤ p * r := Nat.mul_le_mul_left p (by omega)
      omega
    omega
  rw [hr1, mul_one] at hr
  rw [hr] at htot
  have hmul_eq : p * (c * a / p + c * (p - a) / p + 1) = p * c := by linarith
  have hq_succ : c * a / p + c * (p - a) / p + 1 = c :=
    Nat.eq_of_mul_eq_mul_left hp_pos hmul_eq
  omega

/-- **素数特化版反射商和恒等式**：对任意奇素数 `p ≥ 3`、与 `p`（或 `2 * p`）互素的自然数 `c` 及 `1 ≤ a < p`
（特别地对一切 `1 ≤ a ≤ (p - 1) / 2`），恒有 `c * a / p + c * (p - a) / p = c - 1`。 -/
theorem prime_div_add_div_reflect_eq_pred {p c a : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime c p) (ha_pos : 1 ≤ a) (ha_lt : a < p) :
    c * a / p + c * (p - a) / p = c - 1 := by
  apply div_add_div_reflect_eq_pred ha_pos ha_lt
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with hpc | hpa
  · exact hp.coprime_iff_not_dvd.mp hcop.symm hpc
  · have : p ≤ a := Nat.le_of_dvd ha_pos hpa
    omega

/-- **核心定理 3B（反射商差的偶整除性）**：
对任意奇素数 `p ≥ 3`、满足 `Odd c` 且 `Nat.Coprime c (2 * p)`（或 `Nat.Coprime c p`）的正奇数 `c`，
以及任意 `1 ≤ a ≤ (p - 1) / 2`（乃至任意 `1 ≤ a < p`），恒有
`(2 : ℤ) ∣ (((c * a / p : ℕ) : ℤ) - ((c * (p - a) / p : ℕ) : ℤ))`！ -/
theorem two_dvd_div_sub_div_reflect {p c a : ℕ}
    (hp : p.Prime) (hodd_c : Odd c) (hcop : Nat.Coprime c p)
    (ha_pos : 1 ≤ a) (ha_lt : a < p) :
    (2 : ℤ) ∣ (((c * a / p : ℕ) : ℤ) - ((c * (p - a) / p : ℕ) : ℤ)) := by
  have hsum := prime_div_add_div_reflect_eq_pred hp hcop ha_pos ha_lt
  rcases hodd_c with ⟨m, rfl⟩
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub] at hsum
  have hsum_int : ((( (2 * m + 1) * a / p : ℕ) : ℤ) +
      ((((2 * m + 1) * (p - a) / p : ℕ) : ℤ))) = 2 * (m : ℤ) := by
    exact_mod_cast hsum
  refine ⟨(m : ℤ) - (((2 * m + 1) * (p - a) / p : ℕ) : ℤ), ?_⟩
  linarith

theorem two_dvd_div_sub_div_reflect_of_coprime_two_mul {p c a : ℕ}
    (hp : p.Prime) (_hp3 : 3 ≤ p) (hcop2p : Nat.Coprime c (2 * p))
    (ha_pos : 1 ≤ a) (ha_half : a ≤ (p - 1) / 2) :
    c * a / p + c * (p - a) / p = c - 1 ∧
      (2 : ℤ) ∣ (((c * a / p : ℕ) : ℤ) - ((c * (p - a) / p : ℕ) : ℤ)) := by
  have hcop_2 : Nat.Coprime c 2 := hcop2p.coprime_dvd_right (dvd_mul_right 2 p)
  have hcop_p : Nat.Coprime c p := hcop2p.coprime_dvd_right (dvd_mul_left p 2)
  have hodd_c : Odd c := Nat.odd_iff.mpr (by
    have hne0 : c % 2 ≠ 0 := fun hm0 => by
      have hdvd2 : 2 ∣ c := Nat.dvd_of_mod_eq_zero hm0
      have : 2 ∣ Nat.gcd c 2 := Nat.dvd_gcd hdvd2 (dvd_refl 2)
      rw [hcop_2] at this
      omega
    omega)
  have ha_lt : a < p := by omega
  exact ⟨prime_div_add_div_reflect_eq_pred hp hcop_p ha_pos ha_lt,
    two_dvd_div_sub_div_reflect hp hodd_c hcop_p ha_pos ha_lt⟩

/-- **核心定理 3C（奇映射 Voronoi 商和的精确半区间折叠与 `2`-倍结构定理）**：
设 `p ≥ 3` 为奇素数，`c` 为满足 `Odd c` 且 `Nat.Coprime c p`（例如 `Nat.Coprime c (2 * p)`）的正奇数，
`R` 为任意加法交换群，`χ : ℕ → R` 为模 `p` 奇映射（`∀ a, 1 ≤ a → a < p → χ (p - a) = - χ a`）。
则 Voronoi 商和具有精确显式 `2`-倍折叠公式：
`∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ℤ) • χ a =
  (2 : ℕ) • ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), (((c / 2 : ℕ) : ℤ) - ((c * (p - a) / p : ℕ) : ℤ)) • χ a`！ -/
theorem voronoi_quotient_sum_eq_two_nsmul {R : Type*} [AddCommGroup R]
    {p c : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hodd_c : Odd c) (hcop : Nat.Coprime c p)
    (χ : ℕ → R) (hχ_odd : ∀ a : ℕ, 1 ≤ a → a < p → χ (p - a) = - χ a) :
    (∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ℤ) • χ a) =
      (2 : ℕ) • ∑ a ∈ Finset.Icc 1 ((p - 1) / 2),
        (((c / 2 : ℕ) : ℤ) - ((c * (p - a) / p : ℕ) : ℤ)) • χ a := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  let h := (p - 1) / 2
  have hp_eq : p = 2 * h + 1 := by
    rcases hodd_p with ⟨m, hm⟩; omega
  -- 1. 将 Ico 1 p 拆分为左半区间 Ico 1 (h + 1) 与右半区间 Ico (h + 1) p
  have hsplit := (Finset.sum_Ico_consecutive
    (f := fun a => ((c * a / p : ℕ) : ℤ) • χ a) (by omega : 1 ≤ h + 1) (by omega : h + 1 ≤ p)).symm
  rw [hsplit]
  -- 2. 右半区间经反射 a ↦ p - a 化回左半区间 Ico 1 (h + 1)
  have hreflect :
      (∑ b ∈ Finset.Ico (h + 1) p, ((c * b / p : ℕ) : ℤ) • χ b) =
        ∑ a ∈ Finset.Ico 1 (h + 1), ((c * (p - a) / p : ℕ) : ℤ) • χ (p - a) := by
    refine Finset.sum_nbij' (fun b => p - b) (fun a => p - a) ?_ ?_ ?_ ?_ ?_
    · intro b hb; rw [Finset.mem_Ico] at hb ⊢; omega
    · intro a ha; rw [Finset.mem_Ico] at ha ⊢; omega
    · intro b hb; rw [Finset.mem_Ico] at hb; omega
    · intro a ha; rw [Finset.mem_Ico] at ha; omega
    · intro b hb
      rw [Finset.mem_Ico] at hb
      have hpb : p - (p - b) = b := by omega
      rw [hpb]
  rw [hreflect, ← Finset.sum_add_distrib]
  -- 3. 对齐 Ico 1 (h + 1) = Icc 1 h，代入奇映射与商互补恒等式提取公因子 2
  have hIco_eq : Finset.Ico 1 (h + 1) = Finset.Icc 1 h := by
    ext a; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco_eq, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_Icc] at ha
  have ha_lt : a < p := by omega
  rw [hχ_odd a ha.1 ha_lt, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  have hsum_q := prime_div_add_div_reflect_eq_pred hp hcop ha.1 ha_lt
  have hc_div : c - 1 = 2 * (c / 2) := by
    rcases hodd_c with ⟨m, rfl⟩; omega
  rw [hc_div] at hsum_q
  have hsum_int : ((c * a / p : ℕ) : ℤ) + ((c * (p - a) / p : ℕ) : ℤ) =
      2 * ((c / 2 : ℕ) : ℤ) := by
    exact_mod_cast hsum_q
  have hdiff_int : ((c * a / p : ℕ) : ℤ) - ((c * (p - a) / p : ℕ) : ℤ) =
      (2 : ℤ) * (((c / 2 : ℕ) : ℤ) - ((c * (p - a) / p : ℕ) : ℤ)) := by
    linarith
  rw [hdiff_int, mul_smul]
  exact natCast_zsmul _ 2

/-- **推论 3D（交换环 `R` 上 Voronoi 商和恒属于主偶理想 `Ideal.span {2} = 2 • ⊤` / `∃ y : R, sum = 2 * y`）**：
对任意交换环 `R`、奇素数 `p ≥ 3`、满足 `Nat.Coprime c (2 * p)` 的自然数 `c`
及奇映射 `χ : ℕ → R`（`1 ≤ a < p → χ (p - a) = - χ a`），Voronoi 商和恒属于主偶子模 `Ideal.span {(2 : R)}`！ -/
theorem voronoi_quotient_sum_mem_two_smul_top {R : Type*} [CommRing R]
    {p c : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hcop2p : Nat.Coprime c (2 * p))
    (χ : ℕ → R) (hχ_odd : ∀ a : ℕ, 1 ≤ a → a < p → χ (p - a) = - χ a) :
    (∃ y : R, (∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ℤ) • χ a) = (2 : ℕ) • y ∧
        (∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ℤ) • χ a) = 2 * y) ∧
      (∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ℤ) • χ a) ∈
        (Ideal.span {(2 : R)} : Submodule R R) := by
  have hcop_2 : Nat.Coprime c 2 := hcop2p.coprime_dvd_right (dvd_mul_right 2 p)
  have hcop_p : Nat.Coprime c p := hcop2p.coprime_dvd_right (dvd_mul_left p 2)
  have hodd_c : Odd c := Nat.odd_iff.mpr (by
    have hne0 : c % 2 ≠ 0 := fun hm0 => by
      have : 2 ∣ Nat.gcd c 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm0) (dvd_refl 2)
      rw [hcop_2] at this; omega
    omega)
  let y : R := ∑ a ∈ Finset.Icc 1 ((p - 1) / 2),
    (((c / 2 : ℕ) : ℤ) - ((c * (p - a) / p : ℕ) : ℤ)) • χ a
  have heq_nsmul : (∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ℤ) • χ a) = (2 : ℕ) • y :=
    voronoi_quotient_sum_eq_two_nsmul hp hp3 hodd_c hcop_p χ hχ_odd
  have heq_mul : (∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ℤ) • χ a) = 2 * y := by
    rw [heq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  refine ⟨⟨y, heq_nsmul, heq_mul⟩, ?_⟩
  rw [heq_mul, Ideal.mem_span_singleton]
  exact ⟨y, rfl⟩

/-- **推论 3E（Voronoi 一阶广义伯努利和恒等式与半整性桥接）**：
对任意交换环 `R`、素数 `p ≥ 3`、满足 `Nat.Coprime c (2 * p)` 的自然数 `c` 及模 `p` 乘法奇特征 `χ : ℕ → R`
（满足 `χ (c * a) = χ c * χ a`、`χ (n % p) = χ n` 及 `1 ≤ a < p → χ (p - a) = - χ a`），
存在 `y : R` 使得广义伯努利分子和满足：
`((c : R) * χ c - 1) * (∑ a ∈ Finset.Ico 1 p, (a : R) * χ a) = 2 * ((p : R) * χ c * y)`！ -/
theorem voronoi_bernoulli_first_sum_eq_two_mul {R : Type*} [CommRing R]
    {p c : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hcop2p : Nat.Coprime c (2 * p))
    (χ : ℕ → R)
    (hχ_mul : ∀ a : ℕ, χ (c * a) = χ c * χ a)
    (hχ_per : ∀ n : ℕ, χ (n % p) = χ n)
    (hχ_odd : ∀ a : ℕ, 1 ≤ a → a < p → χ (p - a) = - χ a) :
    ∃ y : R,
      ((c : R) * χ c - 1) * (∑ a ∈ Finset.Ico 1 p, (a : R) * χ a) =
        2 * ((p : R) * χ c * y) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop_p : Nat.Coprime c p := hcop2p.coprime_dvd_right (dvd_mul_left p 2)
  have hc_zmod_ne : (c : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hcop_p.symm
  -- 1. 剩余重排双射：∑_{a=1}^{p-1} ((c * a) % p : R) * χ ((c * a) % p) = ∑_{b=1}^{p-1} (b : R) * χ b
  have hperm :
      (∑ a ∈ Finset.Ico 1 p, (((c * a) % p : ℕ) : R) * χ ((c * a) % p)) =
        ∑ b ∈ Finset.Ico 1 p, (b : R) * χ b := by
    refine Finset.sum_nbij'
      (fun a => (c * a) % p)
      (fun b => ((c : ZMod p)⁻¹ * (b : ZMod p)).val)
      ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_Ico] at ha ⊢
      refine ⟨?_, Nat.mod_lt _ hp.pos⟩
      have ha_ne : (a : ZMod p) ≠ 0 := fun h0 => by
        have := Nat.le_of_dvd ha.1 ((ZMod.natCast_eq_zero_iff a p).mp h0); omega
      have hmod_ne : (c * a) % p ≠ 0 := fun hm0 =>
        (mul_ne_zero hc_zmod_ne ha_ne) (by
          have : ((c * a : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hm0)
          simpa [Nat.cast_mul] using this)
      omega
    · intro b hb
      rw [Finset.mem_Ico] at hb ⊢
      refine ⟨?_, ZMod.val_lt _⟩
      have hb_ne : (b : ZMod p) ≠ 0 := fun h0 => by
        have := Nat.le_of_dvd hb.1 ((ZMod.natCast_eq_zero_iff b p).mp h0); omega
      have hval_ne : ((c : ZMod p)⁻¹ * (b : ZMod p)).val ≠ 0 :=
        (ZMod.val_ne_zero _).mpr (mul_ne_zero (inv_ne_zero hc_zmod_ne) hb_ne)
      omega
    · intro a ha
      rw [Finset.mem_Ico] at ha
      have hcast : (((c * a) % p : ℕ) : ZMod p) = (c : ZMod p) * (a : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul]
      rw [hcast, inv_mul_cancel_left₀ hc_zmod_ne]
      exact ZMod.val_cast_of_lt ha.2
    · intro b hb
      rw [Finset.mem_Ico] at hb
      have h1 : (c * ((c : ZMod p)⁻¹ * (b : ZMod p)).val) % p =
          ((c : ZMod p) * (((c : ZMod p)⁻¹ * (b : ZMod p)).val : ZMod p)).val := by
        rw [← Nat.cast_mul, ZMod.val_natCast]
      rw [h1, ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hc_zmod_ne]
      exact ZMod.val_cast_of_lt hb.2
    · intro _ _; rfl
  -- 2. 由带余除法 c * a = p * (c * a / p) + (c * a) % p 建立 Voronoi 线性恒等式
  have hdiv_sum :
      (c : R) * χ c * (∑ a ∈ Finset.Ico 1 p, (a : R) * χ a) =
        (p : R) * χ c * (∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ℤ) • χ a) +
          ∑ b ∈ Finset.Ico 1 p, (b : R) * χ b := by
    conv_rhs => rhs; rw [← hperm]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [hχ_per (c * a), hχ_mul a]
    have hdiv_nat : (c * a : ℕ) = p * (c * a / p) + (c * a) % p := (Nat.div_add_mod _ _).symm
    have hdiv_R : (c : R) * (a : R) =
        (p : R) * ((c * a / p : ℕ) : R) + (((c * a) % p : ℕ) : R) := by
      have h0 : ((c * a : ℕ) : R) =
          ((p * (c * a / p) + (c * a) % p : ℕ) : R) := by rw [← hdiv_nat]
      push_cast at h0
      exact h0
    have hsmul : (((c * a / p : ℕ) : ℤ) • χ a) = ((c * a / p : ℕ) : R) * χ a := by
      rw [zsmul_eq_mul, Int.cast_natCast]
    rw [hsmul]
    calc
      (c : R) * χ c * ((a : R) * χ a)
          = ((c : R) * (a : R)) * (χ c * χ a) := by ring
      _ = ((p : R) * ((c * a / p : ℕ) : R) + (((c * a) % p : ℕ) : R)) * (χ c * χ a) := by
            rw [hdiv_R]
      _ = (p : R) * χ c * (((c * a / p : ℕ) : R) * χ a) +
            (((c * a) % p : ℕ) : R) * (χ c * χ a) := by ring
  -- 3. 代入推论 3D 的 Voronoi 商和 = 2 * y
  rcases (voronoi_quotient_sum_mem_two_smul_top hp hp3 hcop2p χ hχ_odd).1 with ⟨y, _, hy_mul⟩
  refine ⟨y, ?_⟩
  rw [hy_mul] at hdiv_sum
  calc
    ((c : R) * χ c - 1) * (∑ a ∈ Finset.Ico 1 p, (a : R) * χ a)
        = (c : R) * χ c * (∑ a ∈ Finset.Ico 1 p, (a : R) * χ a) -
            (∑ a ∈ Finset.Ico 1 p, (a : R) * χ a) := by ring
    _ = ((p : R) * χ c * (2 * y) + ∑ b ∈ Finset.Ico 1 p, (b : R) * χ b) -
          (∑ a ∈ Finset.Ico 1 p, (a : R) * χ a) := by rw [hdiv_sum]
    _ = 2 * ((p : R) * χ c * y) := by ring

end SmoothRiccatiAndHalfOrbit

/- ## 5. 公理依赖审计 (`#print axioms`) -/

#print axioms SmoothRiccatiAndHalfOrbit.smoothBernoulli_one
#print axioms SmoothRiccatiAndHalfOrbit.tangentNum_one
#print axioms SmoothRiccatiAndHalfOrbit.tanhHalfPS_riccati
#print axioms SmoothRiccatiAndHalfOrbit.smoothBernoulli_riccati_convolution
#print axioms SmoothRiccatiAndHalfOrbit.tangentNum_riccati_convolution
#print axioms SmoothRiccatiAndHalfOrbit.exists_int_eq_tangentNum
#print axioms SmoothRiccatiAndHalfOrbit.exists_int_eq_mersenne_bernoulli_scaled
#print axioms SmoothRiccatiAndHalfOrbit.tangentNum_den_eq_one
#print axioms SmoothRiccatiAndHalfOrbit.exists_even_int_eq_tangentNum
#print axioms SmoothRiccatiAndHalfOrbit.exists_four_dvd_int_eq_two_mul_tangentNum
#print axioms SmoothRiccatiAndHalfOrbit.exists_four_dvd_int_eq_tangentNum
#print axioms SmoothRiccatiAndHalfOrbit.isLocalInt_smoothBernoulli
#print axioms SmoothRiccatiAndHalfOrbit.prime_div_add_div_reflect_eq_pred
#print axioms SmoothRiccatiAndHalfOrbit.two_dvd_div_sub_div_reflect_of_coprime_two_mul
#print axioms SmoothRiccatiAndHalfOrbit.voronoi_quotient_sum_eq_two_nsmul
#print axioms SmoothRiccatiAndHalfOrbit.voronoi_quotient_sum_mem_two_smul_top
#print axioms SmoothRiccatiAndHalfOrbit.voronoi_bernoulli_first_sum_eq_two_mul
