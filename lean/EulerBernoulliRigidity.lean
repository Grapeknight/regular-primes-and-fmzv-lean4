/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import WeightedRadicalReduction

/-!
# Euler 伯努利二次卷积非线性刚性与模 `p` 对称非零配对定理 (`EulerBernoulliRigidity`)

本模块无条件形式化证明真实伯努利数区别于一切线性伪周期反例模型的核心非线性代数刚性定理体系：

1. **Euler 偶伯努利二次卷积恒等式（有理数精确恒等式）**：
   通过形式幂级数 `bernoulliPowerSeries ℚ` 满足的微分代数 Riccati 方程
   `X * (Θ B - B + X * B + B ^ 2) = 0`，无条件证明对一切自然数 `n ≥ 2`：
   `-(2 * n + 1 : ℚ) * bernoulli (2 * n) =
     ∑ j ∈ Finset.Ico 1 n, (Nat.choose (2 * n) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (2 * (n - j))`。

2. **模素数 `p` 极点边界二次闭合同余定理**：
   结合 `Bernoulli.vonStaudt_clausen` 导出的内部指标 `p`-局部整性、边界极点残数
   `-(p : ℚ) * bernoulli (p - 1) ≡ 1 (mod p)` 以及二项式系数同余
   `Nat.choose (p - 1) (2 * j) ≡ 1 [ZMOD p]`，无条件证明对一切素数 `p ≥ 5`（令 `m = (p - 1) / 2`）：
   有理数 `∑ j ∈ Finset.Ico 1 m, bernoulli (2 * j) * bernoulli (p - 1 - 2 * j) - 1`
   的分母与 `p` 互素，且其既约分子被 `(p : ℤ)` 整除！

3. **对称非零配对存在定理与 `p ≡ 3 [MOD 4]` 不规则度刚性上界**：
   - 对任意素数 `p ≥ 5`，必存在 `j ∈ Finset.Ico 1 ((p - 1) / 2)`，使得
     `¬ ((p : ℤ) ∣ (bernoulli (2 * j)).num)` 且 `¬ ((p : ℤ) ∣ (bernoulli (p - 1 - 2 * j)).num)`；
   - 对一切素数 `p ≥ 5` 无条件有 `irregIndex p + 1 ≤ (p - 3) / 2`；
   - 当 `p ≡ 3 [MOD 4]` 且 `p ≥ 7` 时，因对称偶指标对互不重合（`2 * j ≠ p - 1 - 2 * j`），
     无条件成立非退化刚性上界 `irregIndex p + 2 ≤ (p - 3) / 2` 及 `irregIndex p ≤ (p - 3) / 2 - 2`。
-/

open Finset Nat
open IndependentTargets WeightedRadicalReduction

namespace EulerBernoulliRigidity

/- ## 1. 形式幂级数欧拉算子 `psTheta` 与 `bernoulliPowerSeries` 的 Riccati 方程 -/

/-- 形式幂级数上的欧拉齐次微分算子 `Θ = X d/dX`：第 `k` 项系数乘以 `k`。 -/
noncomputable def psTheta (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (k : ℚ) * PowerSeries.coeff k f

@[simp]
theorem coeff_psTheta (k : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff k (psTheta f) = (k : ℚ) * PowerSeries.coeff k f :=
  PowerSeries.coeff_mk k _

theorem psTheta_sub (f g : PowerSeries ℚ) :
    psTheta (f - g) = psTheta f - psTheta g := by
  ext k
  simp only [coeff_psTheta, map_sub]
  ring

theorem psTheta_one : psTheta 1 = 0 := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [PowerSeries.coeff_one]

theorem psTheta_X : psTheta PowerSeries.X = PowerSeries.X := by
  ext k
  rw [coeff_psTheta, PowerSeries.coeff_X]
  split_ifs with h
  · subst h
    ring
  · ring

/-- 欧拉算子 `psTheta` 满足 Leibniz 乘法法则。 -/
theorem psTheta_mul (f g : PowerSeries ℚ) :
    psTheta (f * g) = psTheta f * g + f * psTheta g := by
  ext k
  simp only [coeff_psTheta, map_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hk_eq : (k : ℚ) = (i : ℚ) + ((k - i : ℕ) : ℚ) := by
    exact_mod_cast (Nat.add_sub_of_le hle).symm
  rw [hk_eq]
  ring

/-- 欧拉算子在指数形式幂级数上的作用：`Θ(exp) = X * exp`。 -/
theorem psTheta_exp : psTheta (PowerSeries.exp ℚ) = PowerSeries.X * PowerSeries.exp ℚ := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
      rw [coeff_psTheta, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hk1]

theorem psTheta_exp_sub_one :
    psTheta (PowerSeries.exp ℚ - 1) = PowerSeries.X * PowerSeries.exp ℚ := by
  rw [psTheta_sub, psTheta_exp, psTheta_one, sub_zero]

/-- `bernoulliPowerSeries ℚ` 满足的形式幂级数二次 Riccati 恒等式：
`X * (Θ B - B + X * B + B ^ 2) = 0`。 -/
theorem bernoulliPowerSeries_riccati :
    let B := bernoulliPowerSeries ℚ
    PowerSeries.X * (psTheta B - B + PowerSeries.X * B + B ^ 2) = 0 := by
  intro B
  have hB : B * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
    bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hBE : B * PowerSeries.exp ℚ = B + PowerSeries.X := by
    have h1 : B * PowerSeries.exp ℚ - B = PowerSeries.X := by
      simpa [mul_sub] using hB
    calc
      B * PowerSeries.exp ℚ = (B * PowerSeries.exp ℚ - B) + B := by ring
      _ = B + PowerSeries.X := by rw [h1]; ring
  have hdiff : psTheta (B * (PowerSeries.exp ℚ - 1)) = psTheta PowerSeries.X :=
    congrArg psTheta hB
  rw [psTheta_mul, psTheta_exp_sub_one, psTheta_X] at hdiff
  have hdiff2 : psTheta B * (PowerSeries.exp ℚ - 1) + PowerSeries.X * (B + PowerSeries.X) =
      PowerSeries.X := by
    have hrew : B * (PowerSeries.X * PowerSeries.exp ℚ) =
        PowerSeries.X * (B * PowerSeries.exp ℚ) := by ring
    rw [hrew, hBE] at hdiff
    exact hdiff
  have hmulB : B * (psTheta B * (PowerSeries.exp ℚ - 1) + PowerSeries.X * (B + PowerSeries.X)) =
      B * PowerSeries.X := congrArg (B * ·) hdiff2
  have hcalc : PowerSeries.X * (psTheta B - B + PowerSeries.X * B + B ^ 2) =
      psTheta B * (B * (PowerSeries.exp ℚ - 1)) + B * (PowerSeries.X * (B + PowerSeries.X)) -
        B * PowerSeries.X - psTheta B * (B * (PowerSeries.exp ℚ - 1) - PowerSeries.X) := by
    ring
  rw [hcalc, hB]
  have hsub : psTheta B * PowerSeries.X + B * (PowerSeries.X * (B + PowerSeries.X)) =
      B * PowerSeries.X := by
    have hrew : B * (psTheta B * (PowerSeries.exp ℚ - 1) + PowerSeries.X * (B + PowerSeries.X)) =
        psTheta B * (B * (PowerSeries.exp ℚ - 1)) + B * (PowerSeries.X * (B + PowerSeries.X)) := by
      ring
    rw [hrew, hB] at hmulB
    exact hmulB
  rw [hsub]
  ring

/- ## 2. Euler 偶伯努利二次卷积有理数精确恒等式 -/

/-- 对任意 `m ≥ 0`，由 Riccati 方程提取第 `m + 1` 项系数得到全指标卷积恒等式。 -/
theorem bernoulli_full_quadratic_identity (m : ℕ) :
    ((m : ℚ) - 1) * (bernoulli m / (m.factorial : ℚ)) +
      PowerSeries.coeff m (PowerSeries.X * bernoulliPowerSeries ℚ) +
      ∑ k ∈ Finset.range (m + 1),
        (bernoulli k / (k.factorial : ℚ)) * (bernoulli (m - k) / ((m - k).factorial : ℚ)) = 0 := by
  let B := bernoulliPowerSeries ℚ
  have hric := bernoulliPowerSeries_riccati
  have hcoeff : PowerSeries.coeff (m + 1)
      (PowerSeries.X * (psTheta B - B + PowerSeries.X * B + B ^ 2)) = 0 := by
    rw [hric, map_zero]
  rw [PowerSeries.coeff_succ_X_mul] at hcoeff
  rw [map_add, map_add, map_sub, coeff_psTheta, sq,
    PowerSeries.coeff_mul m B B, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hBcoeff : ∀ r : ℕ, PowerSeries.coeff r B = bernoulli r / (r.factorial : ℚ) := by
    intro r
    simp [B, bernoulliPowerSeries]
  rw [hBcoeff m] at hcoeff
  have hsum_eq :
      ∑ x ∈ Finset.range (m + 1), PowerSeries.coeff x B * PowerSeries.coeff (m - x) B =
        ∑ k ∈ Finset.range (m + 1),
          (bernoulli k / (k.factorial : ℚ)) *
            (bernoulli (m - k) / ((m - k).factorial : ℚ)) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hBcoeff k, hBcoeff (m - k)]
  rw [hsum_eq] at hcoeff
  change (m : ℚ) * (bernoulli m / (m.factorial : ℚ)) - bernoulli m / (m.factorial : ℚ) +
      PowerSeries.coeff m (PowerSeries.X * bernoulliPowerSeries ℚ) +
      ∑ k ∈ Finset.range (m + 1),
        (bernoulli k / (k.factorial : ℚ)) * (bernoulli (m - k) / ((m - k).factorial : ℚ)) = 0
    at hcoeff
  linarith

/-- **核心定理 1（Euler 偶伯努利二次卷积恒等式）**：
对一切自然数 `n ≥ 2`，有
`-(2 * n + 1 : ℚ) * bernoulli (2 * n) =
  ∑ j ∈ Finset.Ico 1 n, (Nat.choose (2 * n) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (2 * (n - j))`。 -/
theorem euler_bernoulli_quadratic_convolution {n : ℕ} (hn : 2 ≤ n) :
    -(2 * (n : ℚ) + 1) * bernoulli (2 * n) =
      ∑ j ∈ Finset.Ico 1 n,
        (Nat.choose (2 * n) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (2 * (n - j)) := by
  have hfull := bernoulli_full_quadratic_identity (2 * n)
  -- 第 1 步：消去 X * B 在偶数指标 2n ≥ 4 处的奇伯努利项 B_{2n-1} = 0
  have hXB_zero : PowerSeries.coeff (2 * n) (PowerSeries.X * bernoulliPowerSeries ℚ) = 0 := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    rw [h2n, PowerSeries.coeff_succ_X_mul]
    simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply]
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    have hgt1 : 1 < 2 * n - 1 := by omega
    rw [bernoulli_eq_zero_of_odd hodd hgt1, zero_div]
  rw [hXB_zero, add_zero] at hfull
  -- 第 2 步：两边同乘 (2n)! 转化为二项式系数卷积
  have hfac_ne : ((2 * n).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have hmul := congrArg (((2 * n).factorial : ℚ) * ·) hfull
  simp only [mul_zero] at hmul
  rw [mul_add] at hmul
  have hfirst : ((2 * n).factorial : ℚ) *
      ((((2 * n : ℕ) : ℚ) - 1) * (bernoulli (2 * n) / ((2 * n).factorial : ℚ))) =
      (2 * (n : ℚ) - 1) * bernoulli (2 * n) := by
    push_cast
    field_simp [hfac_ne]
  have hsecond : ((2 * n).factorial : ℚ) *
      (∑ k ∈ Finset.range (2 * n + 1),
        (bernoulli k / (k.factorial : ℚ)) *
          (bernoulli (2 * n - k) / ((2 * n - k).factorial : ℚ))) =
      ∑ k ∈ Finset.range (2 * n + 1),
        (Nat.choose (2 * n) k : ℚ) * bernoulli k * bernoulli (2 * n - k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkle : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkf : ((2 * n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n - k))
    have hchoose : (Nat.choose (2 * n) k : ℚ) * (k.factorial : ℚ) *
        ((2 * n - k).factorial : ℚ) = ((2 * n).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
    rw [← hchoose]
    field_simp [hkf, hnkf]
  rw [hfirst, hsecond] at hmul
  -- 第 3 步：剥离 k = 0 与 k = 2n 两端，并消去所有奇数指标项
  have hsplit_top :
      ∑ k ∈ Finset.range (2 * n + 1),
          (Nat.choose (2 * n) k : ℚ) * bernoulli k * bernoulli (2 * n - k) =
        (∑ k ∈ Finset.range (2 * n),
          (Nat.choose (2 * n) k : ℚ) * bernoulli k * bernoulli (2 * n - k)) +
        bernoulli (2 * n) := by
    rw [Finset.sum_range_succ]
    simp
  have hpos : 0 < 2 * n := by omega
  have hsplit_bot :
      ∑ k ∈ Finset.range (2 * n),
          (Nat.choose (2 * n) k : ℚ) * bernoulli k * bernoulli (2 * n - k) =
        bernoulli (2 * n) +
        ∑ k ∈ Finset.Ico 1 (2 * n),
          (Nat.choose (2 * n) k : ℚ) * bernoulli k * bernoulli (2 * n - k) := by
    have hrange : Finset.range (2 * n) = insert 0 (Finset.Ico 1 (2 * n)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  -- 第 4 步：在 Ico 1 (2n) 中仅偶指标 k = 2j (1 ≤ j < n) 非零
  have heven_only :
      ∑ k ∈ Finset.Ico 1 (2 * n),
          (Nat.choose (2 * n) k : ℚ) * bernoulli k * bernoulli (2 * n - k) =
        ∑ j ∈ Finset.Ico 1 n,
          (Nat.choose (2 * n) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (2 * (n - j)) := by
    have hvanish : ∀ k ∈ Finset.Ico 1 (2 * n), ¬ Even k →
        (Nat.choose (2 * n) k : ℚ) * bernoulli k * bernoulli (2 * n - k) = 0 := by
      intro k hk hnot_even
      rw [Finset.mem_Ico] at hk
      have hodd : Odd k := Nat.not_even_iff_odd.mp hnot_even
      by_cases hk1 : k = 1
      · subst hk1
        have hodd_other : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
        have hgt1 : 1 < 2 * n - 1 := by omega
        rw [bernoulli_eq_zero_of_odd hodd_other hgt1, mul_zero]
      · have hgt1 : 1 < k := by omega
        rw [bernoulli_eq_zero_of_odd hodd hgt1, mul_zero, zero_mul]
    rw [← Finset.sum_filter_of_ne (p := Even)
      (fun k hk hne => by by_contra hnot; exact hne (hvanish k hk hnot))]
    refine Finset.sum_nbij' (fun k => k / 2) (fun j => 2 * j) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      rcases hk with ⟨⟨hk1, hk2⟩, ⟨r, hr⟩⟩
      omega
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_filter] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      rcases hk.2 with ⟨r, hr⟩
      omega
    · intro j _
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      rcases hk with ⟨⟨_, hk2⟩, ⟨r, hr⟩⟩
      have hk_eq : 2 * (k / 2) = k := by omega
      have hsub_eq : 2 * n - k = 2 * (n - k / 2) := by omega
      rw [hk_eq, hsub_eq]
  rw [hsplit_top, hsplit_bot, heven_only] at hmul
  linarith

/- ## 3. 有理数 `p`-局部整性环工具与 von Staudt–Clausen 局部残数 -/

/-- 有理数 `q` 是 `p`-局部整的（分母不被 `p` 整除）。 -/
def IsLocalInt (p : ℕ) (q : ℚ) : Prop :=
  ¬ p ∣ q.den

/-- 有理数 `q` 在 `p`-局部整环中模 `p` 同余于 `0`（分母不被 `p` 整除且既约分子被 `p` 整除）。 -/
def IsLocalZeroMod (p : ℕ) (q : ℚ) : Prop :=
  ¬ p ∣ q.den ∧ (p : ℤ) ∣ q.num

/-- 分数表示转 `IsLocalInt`：若素数 `p ∤ b` 且 `q = a / b`，则 `p ∤ q.den`。 -/
theorem isLocalInt_of_eq_div {p : ℕ} (hp : p.Prime) {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    IsLocalInt p q := by
  unfold IsLocalInt
  intro hdvd
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0
    apply hb
    have : b = 0 := Int.cast_eq_zero.mp h0
    rw [this]
    exact dvd_zero (p : ℤ)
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
  have hcop : Nat.Coprime p q.den := hp.coprime_iff_not_dvd.mpr
    (fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hdvd_abs h q.reduced)
  exact hp.coprime_iff_not_dvd.mp hcop hdvd

/-- 分数表示转 `IsLocalZeroMod`：若素数 `p ∤ b`、`p ∣ a` 且 `q = a / b`，则 `IsLocalZeroMod p q`。 -/
theorem isLocalZeroMod_of_eq_div {p : ℕ} (hp : p.Prime) {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (ha : (p : ℤ) ∣ a) (hq : q = (a : ℚ) / (b : ℚ)) :
    IsLocalZeroMod p q := by
  refine ⟨isLocalInt_of_eq_div hp hb hq, ?_⟩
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

theorem isLocalInt_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) :
    IsLocalInt p (z : ℚ) := by
  unfold IsLocalInt
  simp [hp.ne_one]

theorem isLocalInt_neg {p : ℕ} {x : ℚ} (hx : IsLocalInt p x) :
    IsLocalInt p (-x) := by
  unfold IsLocalInt at hx ⊢
  simpa using hx

theorem isLocalInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) :
    IsLocalInt p (x + y) := by
  have hbx : ¬ (p : ℤ) ∣ (x.den : ℤ) := by exact_mod_cast hx
  have hby : ¬ (p : ℤ) ∣ (y.den : ℤ) := by exact_mod_cast hy
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hbxy : ¬ (p : ℤ) ∣ (x.den : ℤ) * (y.den : ℤ) :=
    fun h => (hp_int.dvd_or_dvd h).elim hbx hby
  apply isLocalInt_of_eq_div hp hbxy
    (a := x.num * (y.den : ℤ) + y.num * (x.den : ℤ))
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  field_simp [hx0, hy0]

theorem isLocalInt_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) :
    IsLocalInt p (x - y) := by
  rw [sub_eq_add_neg]
  exact isLocalInt_add hp hx (isLocalInt_neg hy)

theorem isLocalInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) :
    IsLocalInt p (x * y) := by
  have hbx : ¬ (p : ℤ) ∣ (x.den : ℤ) := by exact_mod_cast hx
  have hby : ¬ (p : ℤ) ∣ (y.den : ℤ) := by exact_mod_cast hy
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hbxy : ¬ (p : ℤ) ∣ (x.den : ℤ) * (y.den : ℤ) :=
    fun h => (hp_int.dvd_or_dvd h).elim hbx hby
  apply isLocalInt_of_eq_div hp hbxy (a := x.num * y.num)
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  ring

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

theorem not_prime_int_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ (1 : ℤ) := by
  intro h
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)

theorem isLocalZeroMod_zero {p : ℕ} (hp : p.Prime) :
    IsLocalZeroMod p 0 :=
  ⟨by simp [hp.ne_one], by simp⟩

theorem isLocalZeroMod_neg {p : ℕ} {x : ℚ} (hx : IsLocalZeroMod p x) :
    IsLocalZeroMod p (-x) :=
  ⟨isLocalInt_neg hx.1, by simpa using hx.2⟩

theorem isLocalZeroMod_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalZeroMod p x) (hy : IsLocalZeroMod p y) :
    IsLocalZeroMod p (x + y) := by
  have hbx : ¬ (p : ℤ) ∣ (x.den : ℤ) := by exact_mod_cast hx.1
  have hby : ¬ (p : ℤ) ∣ (y.den : ℤ) := by exact_mod_cast hy.1
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hbxy : ¬ (p : ℤ) ∣ (x.den : ℤ) * (y.den : ℤ) :=
    fun h => (hp_int.dvd_or_dvd h).elim hbx hby
  have hnum : (p : ℤ) ∣ x.num * (y.den : ℤ) + y.num * (x.den : ℤ) :=
    dvd_add (dvd_mul_of_dvd_left hx.2 _) (dvd_mul_of_dvd_left hy.2 _)
  apply isLocalZeroMod_of_eq_div hp hbxy hnum
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  field_simp [hx0, hy0]

theorem isLocalZeroMod_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalZeroMod p x) (hy : IsLocalZeroMod p y) :
    IsLocalZeroMod p (x - y) := by
  rw [sub_eq_add_neg]
  exact isLocalZeroMod_add hp hx (isLocalZeroMod_neg hy)

theorem isLocalZeroMod_mul_right {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalZeroMod p x) (hy : IsLocalInt p y) :
    IsLocalZeroMod p (x * y) := by
  have hbx : ¬ (p : ℤ) ∣ (x.den : ℤ) := by exact_mod_cast hx.1
  have hby : ¬ (p : ℤ) ∣ (y.den : ℤ) := by exact_mod_cast hy
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hbxy : ¬ (p : ℤ) ∣ (x.den : ℤ) * (y.den : ℤ) :=
    fun h => (hp_int.dvd_or_dvd h).elim hbx hby
  apply isLocalZeroMod_of_eq_div hp hbxy (dvd_mul_of_dvd_left hx.2 y.num)
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  ring

theorem isLocalZeroMod_mul_left {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalZeroMod p y) :
    IsLocalZeroMod p (x * y) := by
  rw [mul_comm]
  exact isLocalZeroMod_mul_right hp hy hx

theorem isLocalZeroMod_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsLocalZeroMod p (f i)) :
    IsLocalZeroMod p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isLocalZeroMod_zero hp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isLocalZeroMod_add hp (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- 由 `Bernoulli.vonStaudt_clausen` 导出：对任意素数 `p` 及 `1 ≤ j`、`2 * j < p - 1`，`B_{2j}` 是 `p`-局部整的。 -/
theorem isLocalInt_bernoulli_of_lt {p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j)
    (hj2 : 2 * j < p - 1) :
    IsLocalInt p (bernoulli (2 * j)) := by
  rcases Bernoulli.vonStaudt_clausen j with ⟨z, hz⟩
  have heq : bernoulli (2 * j) = (z : ℚ) -
      ∑ q ∈ (Finset.range (2 * j + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * j),
        (1 : ℚ) / (q : ℚ) := by
    linarith
  rw [heq]
  apply isLocalInt_sub hp (isLocalInt_intCast hp z)
  apply isLocalInt_sum hp
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_range] at hq
  rcases hq with ⟨_, hq_prime, hdvd⟩
  have hle : q - 1 ≤ 2 * j := Nat.le_of_dvd (by omega) hdvd
  have hqp : q ≠ p := by omega
  have hnot_dvd : ¬ (p : ℤ) ∣ (q : ℤ) := by
    exact_mod_cast (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq_prime).mpr hqp.symm))
  exact isLocalInt_of_eq_div hp hnot_dvd (a := 1) (b := (q : ℤ)) (by simp)

/-- 由 `Bernoulli.vonStaudt_clausen` 导出极点边界同余：对奇素数 `p ≥ 3`，
`IsLocalZeroMod p (-(p : ℚ) * bernoulli (p - 1) - 1)`。 -/
theorem isLocalZeroMod_neg_mul_bernoulli_sub_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    IsLocalZeroMod p (-(p : ℚ) * bernoulli (p - 1) - 1) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let m : ℕ := (p - 1) / 2
  have hm_pos : 1 ≤ m := by omega
  have h2m : 2 * m = p - 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  rcases Bernoulli.vonStaudt_clausen m with ⟨z, hz⟩
  let S := (Finset.range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m)
  have hp_mem : p ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, ?_⟩
    rw [h2m]
  have hsplit : ∑ q ∈ S, (1 : ℚ) / (q : ℚ) =
      (1 : ℚ) / (p : ℚ) + ∑ q ∈ S.erase p, (1 : ℚ) / (q : ℚ) := by
    rw [← Finset.add_sum_erase S (fun q => (1 : ℚ) / (q : ℚ)) hp_mem]
  have hres_eq : bernoulli (p - 1) + (1 : ℚ) / (p : ℚ) =
      (z : ℚ) - ∑ q ∈ S.erase p, (1 : ℚ) / (q : ℚ) := by
    have hz' : bernoulli (2 * m) + ∑ q ∈ S, (1 : ℚ) / (q : ℚ) = (z : ℚ) := hz.symm
    rw [h2m, hsplit] at hz'
    linarith
  have hres_int : IsLocalInt p (bernoulli (p - 1) + (1 : ℚ) / (p : ℚ)) := by
    rw [hres_eq]
    apply isLocalInt_sub hp (isLocalInt_intCast hp z)
    apply isLocalInt_sum hp
    intro q hq
    rw [Finset.mem_erase] at hq
    rcases hq with ⟨hq_ne, hq_mem⟩
    simp only [S, Finset.mem_filter] at hq_mem
    have hq_prime : q.Prime := hq_mem.2.1
    have hnot_dvd : ¬ (p : ℤ) ∣ (q : ℤ) := by
      exact_mod_cast (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq_prime).mpr hq_ne.symm))
    exact isLocalInt_of_eq_div hp hnot_dvd (a := 1) (b := (q : ℤ)) (by simp)
  have hp_zero : IsLocalZeroMod p (-(p : ℚ)) :=
    isLocalZeroMod_of_eq_div hp (a := -(p : ℤ)) (b := 1)
      (not_prime_int_dvd_one hp) (by simp) (by simp)
  have hprod := isLocalZeroMod_mul_right hp hp_zero hres_int
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have halg : -(p : ℚ) * (bernoulli (p - 1) + (1 : ℚ) / (p : ℚ)) =
      -(p : ℚ) * bernoulli (p - 1) - 1 := by
    field_simp [hp_ne]
    ring
  rwa [halg] at hprod

/- ## 4. 二项式系数模 `p` 同余与模 `p` 极点边界二次闭合定理 -/

/-- 对任意素数 `p` 和 `k ≤ p - 1`，有 `(p : ℤ) ∣ (Nat.choose (p - 1) k - (-1) ^ k)`。 -/
theorem dvd_choose_pred_sub_neg_one_pow {p : ℕ} (hp : p.Prime) :
    ∀ {k : ℕ}, k ≤ p - 1 → (p : ℤ) ∣ ((Nat.choose (p - 1) k : ℤ) - (-1) ^ k)
  | 0, _ => by simp
  | k + 1, hk => by
      have hk_le : k ≤ p - 1 := by omega
      have ih := dvd_choose_pred_sub_neg_one_pow hp hk_le
      have hpascal_nat : Nat.choose p (k + 1) =
          Nat.choose (p - 1) k + Nat.choose (p - 1) (k + 1) := by
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
        simpa [hp1] using (Nat.choose_succ_succ (p - 1) k)
      have hdvd_p : p ∣ Nat.choose p (k + 1) :=
        hp.dvd_choose_self (by omega) (by omega)
      have hdvd_sum : (p : ℤ) ∣
          ((Nat.choose (p - 1) k : ℤ) + (Nat.choose (p - 1) (k + 1) : ℤ)) := by
        have hcast : ((Nat.choose p (k + 1) : ℕ) : ℤ) =
            (Nat.choose (p - 1) k : ℤ) + (Nat.choose (p - 1) (k + 1) : ℤ) := by
          exact_mod_cast hpascal_nat
        rw [← hcast]
        exact Int.natCast_dvd_natCast.mpr hdvd_p
      have hdiff := dvd_sub hdvd_sum ih
      have hrew : ((Nat.choose (p - 1) k : ℤ) + (Nat.choose (p - 1) (k + 1) : ℤ)) -
          ((Nat.choose (p - 1) k : ℤ) - (-1) ^ k) =
          (Nat.choose (p - 1) (k + 1) : ℤ) - (-1) ^ (k + 1) := by
        rw [pow_succ]
        ring
      rwa [hrew] at hdiff

/-- 偶指标二项式系数模 `p` 同余于 `1`：对 `2 * j ≤ p - 1`，`(p : ℤ) ∣ (Nat.choose (p - 1) (2 * j) - 1)`。 -/
theorem dvd_choose_pred_even_sub_one {p j : ℕ} (hp : p.Prime) (hj : 2 * j ≤ p - 1) :
    (p : ℤ) ∣ ((Nat.choose (p - 1) (2 * j) : ℤ) - 1) := by
  have h := dvd_choose_pred_sub_neg_one_pow hp hj
  have hpow : (-1 : ℤ) ^ (2 * j) = 1 := by
    rw [pow_mul]
    norm_num
  rwa [hpow] at h

/-- **核心定理 2a（模素数 `p` 极点边界二次闭合同余 — 完整局部整与分子整除形式）**：
对任意素数 `p ≥ 5`（令 `m = (p - 1) / 2`），
`∑ j ∈ Finset.Ico 1 m, bernoulli (2 * j) * bernoulli (p - 1 - 2 * j) - 1`
的分母不被 `p` 整除，且其既约分子被 `(p : ℤ)` 整除。 -/
theorem isLocalZeroMod_boundary_quadratic_closure {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsLocalZeroMod p
      ((∑ j ∈ Finset.Ico 1 ((p - 1) / 2),
        bernoulli (2 * j) * bernoulli (p - 1 - 2 * j)) - 1) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let m : ℕ := (p - 1) / 2
  have hm2 : 2 ≤ m := by
    rcases hodd with ⟨k, hk⟩
    omega
  have h2m : 2 * m = p - 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  -- 1. 在 n = m ≥ 2 处应用 Euler 偶伯努利二次卷积恒等式
  have heuler : -(p : ℚ) * bernoulli (p - 1) =
      ∑ j ∈ Finset.Ico 1 m,
        (Nat.choose (p - 1) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (p - 1 - 2 * j) := by
    have hraw := euler_bernoulli_quadratic_convolution hm2
    have hp_eq : 2 * (m : ℚ) + 1 = (p : ℚ) := by
      have : 2 * m + 1 = p := by omega
      exact_mod_cast this
    rw [hp_eq, h2m] at hraw
    rw [hraw]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hsub : 2 * (m - j) = p - 1 - 2 * j := by omega
    rw [hsub]
  -- 2. 将二项式系数 Nat.choose (p - 1) (2 * j) 模 p 替换为 1
  have hdiff_sum : IsLocalZeroMod p
      ((∑ j ∈ Finset.Ico 1 m,
          (Nat.choose (p - 1) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (p - 1 - 2 * j)) -
        (∑ j ∈ Finset.Ico 1 m,
          bernoulli (2 * j) * bernoulli (p - 1 - 2 * j))) := by
    rw [← Finset.sum_sub_distrib]
    apply isLocalZeroMod_sum hp
    intro j hj
    rw [Finset.mem_Ico] at hj
    rcases hj with ⟨hj1, hjm⟩
    have h2j_lt : 2 * j < p - 1 := by omega
    have hsym_eq : p - 1 - 2 * j = 2 * (m - j) := by omega
    have hmj1 : 1 ≤ m - j := by omega
    have h2mj_lt : 2 * (m - j) < p - 1 := by omega
    have hint1 : IsLocalInt p (bernoulli (2 * j)) :=
      isLocalInt_bernoulli_of_lt hp hj1 h2j_lt
    have hint2 : IsLocalInt p (bernoulli (p - 1 - 2 * j)) := by
      rw [hsym_eq]
      exact isLocalInt_bernoulli_of_lt hp hmj1 h2mj_lt
    have hchoose_zero : IsLocalZeroMod p ((Nat.choose (p - 1) (2 * j) : ℚ) - 1) := by
      apply isLocalZeroMod_of_eq_div hp (a := (Nat.choose (p - 1) (2 * j) : ℤ) - 1) (b := 1)
      · exact not_prime_int_dvd_one hp
      · exact dvd_choose_pred_even_sub_one hp (le_of_lt h2j_lt)
      · push_cast
        ring
    have hrew : (Nat.choose (p - 1) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (p - 1 - 2 * j) -
        bernoulli (2 * j) * bernoulli (p - 1 - 2 * j) =
        ((Nat.choose (p - 1) (2 * j) : ℚ) - 1) *
          (bernoulli (2 * j) * bernoulli (p - 1 - 2 * j)) := by
      ring
    rw [hrew]
    exact isLocalZeroMod_mul_right hp hchoose_zero (isLocalInt_mul hp hint1 hint2)
  -- 3. 结合 von Staudt 边界残数 -(p : ℚ) * B_{p - 1} - 1 ≡ 0 (mod p)
  have hpole : IsLocalZeroMod p (-(p : ℚ) * bernoulli (p - 1) - 1) :=
    isLocalZeroMod_neg_mul_bernoulli_sub_one hp (by omega)
  rw [heuler] at hpole
  have hfinal := isLocalZeroMod_sub hp hpole hdiff_sum
  have halg : ((∑ j ∈ Finset.Ico 1 m,
        (Nat.choose (p - 1) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (p - 1 - 2 * j)) - 1) -
      ((∑ j ∈ Finset.Ico 1 m,
        (Nat.choose (p - 1) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (p - 1 - 2 * j)) -
        (∑ j ∈ Finset.Ico 1 m, bernoulli (2 * j) * bernoulli (p - 1 - 2 * j))) =
      (∑ j ∈ Finset.Ico 1 m, bernoulli (2 * j) * bernoulli (p - 1 - 2 * j)) - 1 := by
    ring
  rwa [halg] at hfinal

/-- 边界二次闭合同余的既约分子整除形式。 -/
theorem dvd_num_boundary_quadratic_closure {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ) ∣
      ((∑ j ∈ Finset.Ico 1 ((p - 1) / 2),
        bernoulli (2 * j) * bernoulli (p - 1 - 2 * j)) - 1).num :=
  (isLocalZeroMod_boundary_quadratic_closure hp hp5).2

/-- 边界二次闭合同余的分母 `p`-互素形式。 -/
theorem coprime_den_boundary_quadratic_closure {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p.Coprime
      ((∑ j ∈ Finset.Ico 1 ((p - 1) / 2),
        bernoulli (2 * j) * bernoulli (p - 1 - 2 * j)) - 1).den :=
  hp.coprime_iff_not_dvd.mpr (isLocalZeroMod_boundary_quadratic_closure hp hp5).1

/- ## 5. 对称非零配对存在定理与不规则度刚性上界 -/

/-- **核心定理 2b（对称非零配对存在定理）**：
对任意素数 `p ≥ 5`，必存在 `j ∈ Finset.Ico 1 ((p - 1) / 2)`，使得
`¬ ((p : ℤ) ∣ (bernoulli (2 * j)).num)` 且 `¬ ((p : ℤ) ∣ (bernoulli (p - 1 - 2 * j)).num)`。 -/
theorem exists_symmetric_nondivisible_bernoulli_pair {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ j ∈ Finset.Ico 1 ((p - 1) / 2),
      ¬ ((p : ℤ) ∣ (bernoulli (2 * j)).num) ∧
      ¬ ((p : ℤ) ∣ (bernoulli (p - 1 - 2 * j)).num) := by
  by_contra hnone
  push Not at hnone
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let m : ℕ := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hsum_zero : IsLocalZeroMod p
      (∑ j ∈ Finset.Ico 1 m, bernoulli (2 * j) * bernoulli (p - 1 - 2 * j)) := by
    apply isLocalZeroMod_sum hp
    intro j hj
    have hj' := hj
    rw [Finset.mem_Ico] at hj'
    rcases hj' with ⟨hj1, hjm⟩
    have h2j_lt : 2 * j < p - 1 := by omega
    have hsym_eq : p - 1 - 2 * j = 2 * (m - j) := by omega
    have hmj1 : 1 ≤ m - j := by omega
    have h2mj_lt : 2 * (m - j) < p - 1 := by omega
    have hint1 : IsLocalInt p (bernoulli (2 * j)) :=
      isLocalInt_bernoulli_of_lt hp hj1 h2j_lt
    have hint2 : IsLocalInt p (bernoulli (p - 1 - 2 * j)) := by
      rw [hsym_eq]
      exact isLocalInt_bernoulli_of_lt hp hmj1 h2mj_lt
    by_cases hd1 : (p : ℤ) ∣ (bernoulli (2 * j)).num
    · exact isLocalZeroMod_mul_right hp ⟨hint1, hd1⟩ hint2
    · have hd2 : (p : ℤ) ∣ (bernoulli (p - 1 - 2 * j)).num := hnone j hj hd1
      exact isLocalZeroMod_mul_left hp hint1 ⟨hint2, hd2⟩
  have hclosure := isLocalZeroMod_boundary_quadratic_closure hp hp5
  have hone : IsLocalZeroMod p 1 := by
    have hdiff := isLocalZeroMod_sub hp hsum_zero hclosure
    have halg : (∑ j ∈ Finset.Ico 1 m, bernoulli (2 * j) * bernoulli (p - 1 - 2 * j)) -
        ((∑ j ∈ Finset.Ico 1 m, bernoulli (2 * j) * bernoulli (p - 1 - 2 * j)) - 1) =
        (1 : ℚ) := by
      ring
    rwa [halg] at hdiff
  have hdvd1 : (p : ℤ) ∣ 1 := by simpa using hone.2
  have hp_le1 : p ≤ 1 := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp hdvd1)
  omega

/-- 候选偶指标全集 `[2, p - 3]` 中偶数的个数等于 `(p - 3) / 2`（对奇素数 `p ≥ 3`）。 -/
theorem card_even_Icc_two_sub_three {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((Finset.Icc 2 (p - 3)).filter Even).card = (p - 3) / 2 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hbij : ((Finset.Icc 2 (p - 3)).filter Even).card =
      (Finset.Icc 1 ((p - 3) / 2)).card := by
    refine Finset.card_bij' (fun k _ => k / 2) (fun j _ => 2 * j) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      rcases hk with ⟨⟨hk1, hk2⟩, ⟨r, hr⟩⟩
      omega
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
      rcases hodd with ⟨s, hs⟩
      exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      rcases hk.2 with ⟨r, hr⟩
      omega
    · intro j _
      omega
  rw [hbij, Nat.card_Icc]
  omega

/-- 一般奇素数 `p ≥ 5` 的不规则度无条件严格小于候选偶指标总数：`irregIndex p + 1 ≤ (p - 3) / 2`。 -/
theorem irregIndex_add_one_le_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    irregIndex p + 1 ≤ (p - 3) / 2 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨j, hj, hnot1, _⟩ := exists_symmetric_nondivisible_bernoulli_pair hp hp5
  rw [Finset.mem_Ico] at hj
  let E := (Finset.Icc 2 (p - 3)).filter Even
  have h2j_mem : 2 * j ∈ E := by
    simp only [E, Finset.mem_filter, Finset.mem_Icc]
    rcases hodd with ⟨s, hs⟩
    exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
  have h2j_not_irreg : 2 * j ∉ irregularIndices p := by
    rw [mem_irregularIndices]
    intro h
    exact hnot1 h.2.2
  have hsub : irregularIndices p ⊆ E.erase (2 * j) := by
    intro k hk
    rw [Finset.mem_erase]
    refine ⟨fun heq => h2j_not_irreg (heq ▸ hk), ?_⟩
    rw [mem_irregularIndices] at hk
    simp only [E, Finset.mem_filter]
    exact ⟨hk.1, hk.2.1⟩
  have hcard_le : irregIndex p ≤ (E.erase (2 * j)).card :=
    Finset.card_le_card hsub
  have herase : (E.erase (2 * j)).card + 1 = E.card :=
    Finset.card_erase_add_one h2j_mem
  have hEcard : E.card = (p - 3) / 2 := card_even_Icc_two_sub_three hp (by omega)
  omega

/-- **核心定理 2c（`p ≡ 3 [MOD 4]` 非退化刚性上界 — 加法形式）**：
对任意素数 `p ≥ 7` 且 `p ≡ 3 [MOD 4]`，对称偶指标对互不重合，故无条件有
`irregIndex p + 2 ≤ (p - 3) / 2`。 -/
theorem irregIndex_add_two_le_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp7 : 7 ≤ p) (hmod : p ≡ 3 [MOD 4]) :
    irregIndex p + 2 ≤ (p - 3) / 2 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨j, hj, hnot1, hnot2⟩ := exists_symmetric_nondivisible_bernoulli_pair hp (by omega)
  rw [Finset.mem_Ico] at hj
  let E := (Finset.Icc 2 (p - 3)).filter Even
  let k1 := 2 * j
  let k2 := p - 1 - 2 * j
  have hk_ne : k1 ≠ k2 := by
    intro heq
    have h4 : (p - 1) % 4 = 0 := by omega
    have hmod_def : p % 4 = 3 := hmod
    omega
  have hk1_mem : k1 ∈ E := by
    simp only [E, k1, Finset.mem_filter, Finset.mem_Icc]
    rcases hodd with ⟨s, hs⟩
    exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
  have hk2_mem : k2 ∈ E := by
    simp only [E, k2, Finset.mem_filter, Finset.mem_Icc]
    rcases hodd with ⟨s, hs⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact ⟨s - j, by omega⟩
  have hk1_not : k1 ∉ irregularIndices p := by
    rw [mem_irregularIndices]
    exact fun h => hnot1 h.2.2
  have hk2_not : k2 ∉ irregularIndices p := by
    rw [mem_irregularIndices]
    exact fun h => hnot2 h.2.2
  have hsub : irregularIndices p ⊆ (E.erase k1).erase k2 := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨fun h2 => hk2_not (h2 ▸ hk), fun h1 => hk1_not (h1 ▸ hk), ?_⟩
    rw [mem_irregularIndices] at hk
    simp only [E, Finset.mem_filter]
    exact ⟨hk.1, hk.2.1⟩
  have hcard_le : irregIndex p ≤ ((E.erase k1).erase k2).card :=
    Finset.card_le_card hsub
  have hk2_in_erase1 : k2 ∈ E.erase k1 :=
    Finset.mem_erase.mpr ⟨hk_ne.symm, hk2_mem⟩
  have herase2 : ((E.erase k1).erase k2).card + 1 = (E.erase k1).card :=
    Finset.card_erase_add_one hk2_in_erase1
  have herase1 : (E.erase k1).card + 1 = E.card :=
    Finset.card_erase_add_one hk1_mem
  have hEcard : E.card = (p - 3) / 2 := card_even_Icc_two_sub_three hp (by omega)
  omega

/-- **核心定理 2c'（`p ≡ 3 [MOD 4]` 不规则度上界 — 减法形式）**：
当 `p` 为素数、`p ≥ 7` 且 `p ≡ 3 [MOD 4]` 时，无条件有 `irregIndex p ≤ (p - 3) / 2 - 2`。 -/
theorem irregIndex_le_sub_two_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp7 : 7 ≤ p) (hmod : p ≡ 3 [MOD 4]) :
    irregIndex p ≤ (p - 3) / 2 - 2 := by
  have h := irregIndex_add_two_le_of_mod_four_eq_three hp hp7 hmod
  omega

end EulerBernoulliRigidity

/- ## 6. 公理依赖审计 (`#print axioms`) -/

#print axioms EulerBernoulliRigidity.bernoulliPowerSeries_riccati
#print axioms EulerBernoulliRigidity.euler_bernoulli_quadratic_convolution
#print axioms EulerBernoulliRigidity.isLocalZeroMod_boundary_quadratic_closure
#print axioms EulerBernoulliRigidity.dvd_num_boundary_quadratic_closure
#print axioms EulerBernoulliRigidity.exists_symmetric_nondivisible_bernoulli_pair
#print axioms EulerBernoulliRigidity.irregIndex_add_two_le_of_mod_four_eq_three
#print axioms EulerBernoulliRigidity.irregIndex_le_sub_two_of_mod_four_eq_three
