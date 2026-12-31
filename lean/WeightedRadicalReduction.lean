/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import IndependentTargets

/-!
# 对数加权不规则度归约与一阶算术射流代数引理 (`WeightedRadicalReduction`)

本模块服务于 ATG / 算术射流（Arithmetic Jet）主攻路线，无条件建立从“对数加权不规则度渐近上界”到
“无穷多伯努利正则素数”的完整归约体系，以及算术射流模 `p^2` 一阶二项展开同余引理：

1. **局部命中计数与正则素数刻画**：
   - 定义 `primesUpTo y`、不规则偶指标集合 `irregularIndices p` 与不规则度 `irregIndex p`；
   - 证明 `p ∈ bernoulliRegularPrimes ↔ p.Prime ∧ irregIndex p = 0`。

2. **对数权重分解与素数对数倒数和发散性**：
   - 逐点下界：`(if irregIndex p = 0 then (1 : ℝ) else 0) ≥ 1 - (irregIndex p : ℝ)`；
   - 截断对数权重下界：对 `Real.log p / p` 与 `Real.log p / (p - 1)` 两种标准口径给出正则素数加权和下界；
   - 通过阶乘素因数分解与 Legendre 赋值递推上界 `(p - 1) * v_p(y!) ≤ y`，**纯初等自包含无条件证明**
     `∑ p ∈ primesUpTo y, Real.log p / p → +∞` 及 `∑ p ∈ primesUpTo y, Real.log p / (p - 1) → +∞`；
   - **核心无穷性判据**：无条件证明只要差值无上界，或存在常数 `c < 1`（对应 `2 * irregIndex p / (p - 1)`
     口径下的 `< 2`）使得沿无穷多个截断 `y` 有加权不规则度和 `≤ c * ∑_{p ≤ y} log p / p`（或 `log p / (p - 1)`），
     则正则素数对数倒数和无界，从而 `bernoulliRegularPrimes.Infinite` 无条件成立！

3. **一阶算术射流模 `p^2` 二项展开代数引理**：
   - 对任意整数分解 `a = w + p * u` 与正整数 `n ≥ 1`（特别地偶次幂 `n = 2 * m, m ≥ 1`），无条件证明：
     `(p : ℤ) ^ 2 ∣ (a ^ (2 * m) - w ^ (2 * m) - 2 * m * p * w ^ (2 * m - 1) * u)`，
     并给出加权线性组合的模 `p^2` 射流展开引理。
-/

open Filter Topology
open IndependentTargets

namespace WeightedRadicalReduction

/- ## 1. 局部命中计数 (`irregularIndices` 与 `irregIndex`) -/

/-- 不超过 `y` 的全体素数有限集。 -/
def primesUpTo (y : ℕ) : Finset ℕ :=
  (Finset.range (y + 1)).filter Nat.Prime

theorem mem_primesUpTo {y p : ℕ} :
    p ∈ primesUpTo y ↔ p ≤ y ∧ p.Prime := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- 素数 `p` 的不规则偶指标有限集：`k ∈ [2, p - 3]`、`k` 为偶数且 `p ∣ num(B_k)`。 -/
def irregularIndices (p : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (p - 3)).filter (fun k => Even k ∧ (p : ℤ) ∣ (bernoulli k).num)

/-- 素数 `p` 的不规则度（irregularity index）：命中整除的偶指标个数。 -/
def irregIndex (p : ℕ) : ℕ :=
  (irregularIndices p).card

theorem mem_irregularIndices {p k : ℕ} :
    k ∈ irregularIndices p ↔
      k ∈ Finset.Icc 2 (p - 3) ∧ Even k ∧ (p : ℤ) ∣ (bernoulli k).num := by
  simp [irregularIndices]

/-- `IsIrregular p` 当且仅当 `irregularIndices p` 非空。 -/
theorem isIrregular_iff_irregularIndices_nonempty (p : ℕ) :
    IsIrregular p ↔ (irregularIndices p).Nonempty := by
  unfold IsIrregular
  simp only [Finset.Nonempty, mem_irregularIndices]

/-- `¬ IsIrregular p` 当且仅当不规则度 `irregIndex p = 0`。 -/
theorem not_isIrregular_iff_irregIndex_eq_zero (p : ℕ) :
    ¬ IsIrregular p ↔ irregIndex p = 0 := by
  rw [isIrregular_iff_irregularIndices_nonempty, Finset.not_nonempty_iff_eq_empty]
  unfold irregIndex
  exact Finset.card_eq_zero.symm

/-- `IsIrregular p` 当且仅当 `0 < irregIndex p`。 -/
theorem isIrregular_iff_irregIndex_pos (p : ℕ) :
    IsIrregular p ↔ 0 < irregIndex p := by
  rw [← not_iff_not, not_isIrregular_iff_irregIndex_eq_zero]
  omega

/-- **核心刻画 1**：`p ∈ bernoulliRegularPrimes` 当且仅当 `p` 为素数且 `irregIndex p = 0`。 -/
theorem mem_bernoulliRegularPrimes_iff_irregIndex_eq_zero (p : ℕ) :
    p ∈ bernoulliRegularPrimes ↔ p.Prime ∧ irregIndex p = 0 := by
  simp only [bernoulliRegularPrimes, Set.mem_ofPred, not_isIrregular_iff_irregIndex_eq_zero]

/- ## 2. 逐点指示函数不等式与截断对数权重分解 -/

/-- 逐点不等式：对任意 `p`（特别地对任意素数 `p.Prime`），`irregIndex p = 0` 的指示函数 `≥ 1 - irregIndex p`。 -/
theorem indicator_irregIndex_zero_ge (p : ℕ) :
    (if irregIndex p = 0 then (1 : ℝ) else 0) ≥ 1 - (irregIndex p : ℝ) := by
  split_ifs with h
  · simp [h]
  · have hpos : 1 ≤ irregIndex p := Nat.one_le_iff_ne_zero.mpr h
    have hcast : (1 : ℝ) ≤ (irregIndex p : ℝ) := Nat.one_le_cast.mpr hpos
    linarith

open Classical in
/-- 在 `primesUpTo y` 中按 `bernoulliRegularPrimes` 过滤与按 `irregIndex p = 0` 过滤完全一致。 -/
theorem filter_bernoulliRegularPrimes_eq_filter_irregIndex_zero (y : ℕ) :
    (primesUpTo y).filter (· ∈ bernoulliRegularPrimes) =
      (primesUpTo y).filter (fun p => irregIndex p = 0) := by
  ext p
  simp only [Finset.mem_filter, mem_primesUpTo, mem_bernoulliRegularPrimes_iff_irregIndex_eq_zero]
  tauto

open Classical in
/-- 通用非负权重截断下界：对任意在 `primesUpTo y` 上非负的权重 `w`，正则素数加权和至少为总加权和减去不规则度加权和。 -/
theorem weighted_regular_sum_ge_sub (y : ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ primesUpTo y, 0 ≤ w p) :
    ∑ p ∈ (primesUpTo y).filter (· ∈ bernoulliRegularPrimes), w p ≥
      (∑ p ∈ primesUpTo y, w p) - (∑ p ∈ primesUpTo y, (irregIndex p : ℝ) * w p) := by
  rw [filter_bernoulliRegularPrimes_eq_filter_irregIndex_zero, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hpt : (1 : ℝ) - (irregIndex p : ℝ) ≤ (if irregIndex p = 0 then (1 : ℝ) else 0) :=
    indicator_irregIndex_zero_ge p
  have hmul : ((1 : ℝ) - (irregIndex p : ℝ)) * w p ≤
      (if irregIndex p = 0 then (1 : ℝ) else 0) * w p :=
    mul_le_mul_of_nonneg_right hpt (hw p hp)
  have hrew : (if irregIndex p = 0 then (1 : ℝ) else 0) * w p =
      (if irregIndex p = 0 then w p else 0) := by
    split_ifs <;> ring
  linarith

theorem log_div_self_nonneg_of_mem_primesUpTo {y p : ℕ} (hp : p ∈ primesUpTo y) :
    0 ≤ Real.log p / p := by
  have hprime : p.Prime := (mem_primesUpTo.mp hp).2
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hprime.pos
  exact div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg p)

theorem log_div_pred_nonneg_of_mem_primesUpTo {y p : ℕ} (hp : p ∈ primesUpTo y) :
    0 ≤ Real.log p / ((p : ℝ) - 1) := by
  have hprime : p.Prime := (mem_primesUpTo.mp hp).2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hprime.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  exact div_nonneg (Real.log_nonneg hp1) (by linarith)

open Classical in
/-- **`Real.log p / p` 口径下界**：截断 `y` 内伯努利正则素数的 `log p / p` 之和的下界。 -/
theorem regular_log_div_p_sum_ge (y : ℕ) :
    ∑ p ∈ (primesUpTo y).filter (· ∈ bernoulliRegularPrimes), Real.log p / p ≥
      (∑ p ∈ primesUpTo y, Real.log p / p) -
        (∑ p ∈ primesUpTo y, (irregIndex p : ℝ) * Real.log p / p) := by
  have h := weighted_regular_sum_ge_sub y (fun p => Real.log p / p)
    (fun _ hp => log_div_self_nonneg_of_mem_primesUpTo hp)
  simpa only [mul_div_assoc] using h

open Classical in
/-- **`Real.log p / (p - 1)` 口径下界**：截断 `y` 内伯努利正则素数的 `log p / (p - 1)` 之和的下界。 -/
theorem regular_log_div_pred_sum_ge (y : ℕ) :
    ∑ p ∈ (primesUpTo y).filter (· ∈ bernoulliRegularPrimes), Real.log p / ((p : ℝ) - 1) ≥
      (∑ p ∈ primesUpTo y, Real.log p / ((p : ℝ) - 1)) -
        (∑ p ∈ primesUpTo y, (irregIndex p : ℝ) * Real.log p / ((p : ℝ) - 1)) := by
  have h := weighted_regular_sum_ge_sub y (fun p => Real.log p / ((p : ℝ) - 1))
    (fun _ hp => log_div_pred_nonneg_of_mem_primesUpTo hp)
  simpa only [mul_div_assoc] using h

/- ## 3. 初等自包含证明素数对数加权倒数和 `∑_{p ≤ y} log p / p → +∞` -/

/-- 初等阶乘幂次下界：对任意自然数 `M, n`，有 `M ^ n ≤ (M + n)!`。 -/
theorem pow_le_factorial_add (M : ℕ) : ∀ n : ℕ, M ^ n ≤ (M + n).factorial
  | 0 => by
      simpa using Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero M)
  | n + 1 => by
      calc
        M ^ (n + 1) = M ^ n * M := pow_succ M n
        _ ≤ (M + n).factorial * (M + n + 1) :=
            Nat.mul_le_mul (pow_le_factorial_add M n) (by omega)
        _ = (M + n + 1).factorial := by
            rw [Nat.mul_comm, ← Nat.factorial_succ]
        _ = (M + (n + 1)).factorial := by
            rw [Nat.add_assoc]

/-- Legendre 阶乘素因数赋值递推：对任意素数 `p` 和自然数 `y`，`v_p(y!) = y / p + v_p((y / p)!)`。 -/
theorem factorization_factorial_rec {p : ℕ} (hp : p.Prime) :
    ∀ y : ℕ, y.factorial.factorization p = y / p + (y / p).factorial.factorization p
  | 0 => by
      simp
  | y + 1 => by
      have hfac_succ : (y + 1).factorial.factorization p =
          (y + 1).factorization p + y.factorial.factorization p := by
        rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero y)]
        simp
      rw [hfac_succ, factorization_factorial_rec hp y]
      by_cases hdvd : p ∣ (y + 1)
      · rcases hdvd with ⟨k, hk⟩
        have hk_pos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp at hk
          · exact hpos
        have hdiv1 : (y + 1) / p = k := by
          rw [hk, Nat.mul_div_right k hp.pos]
        have hdiv0 : y / p = k - 1 := by
          have hy : y = p * (k - 1) + (p - 1) := by
            have hp1 : 1 ≤ p := hp.pos
            zify [hp1, hk_pos] at hk ⊢
            linarith
          rw [hy, Nat.mul_add_div hp.pos]
          have hlt : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
          rw [Nat.div_eq_zero_iff.mpr (Or.inr hlt)]
          omega
        have hkp : k = y / p + 1 := by omega
        have hfac_pk : (y + 1).factorization p = 1 + k.factorization p := by
          rw [hk, Nat.factorization_mul hp.ne_zero (by omega)]
          simp [hp.factorization_self]
        have hfac_k : k.factorial.factorization p =
            k.factorization p + (y / p).factorial.factorization p := by
          rw [hkp, Nat.factorial_succ,
            Nat.factorization_mul (by omega) (Nat.factorial_ne_zero (y / p))]
          simp
        rw [hdiv1, hfac_pk, hfac_k, hkp]
        omega
      · have hfac_zero : (y + 1).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hdvd
        have hdiv_eq : (y + 1) / p = y / p := by
          have hmod_ne : (y + 1) % p ≠ 0 := mt Nat.dvd_of_mod_eq_zero hdvd
          have hdecomp : y = p * (y / p) + y % p := (Nat.div_add_mod y p).symm
          have hrem_lt : y % p + 1 < p := by
            have hlt : y % p < p := Nat.mod_lt y hp.pos
            by_contra hge
            have heq : y % p + 1 = p := by omega
            have hdvd' : p ∣ (y + 1) := ⟨y / p + 1, by
              calc
                y + 1 = (p * (y / p) + y % p) + 1 := by rw [← hdecomp]
                _ = p * (y / p) + (y % p + 1) := by omega
                _ = p * (y / p) + p := by rw [heq]
                _ = p * (y / p + 1) := by ring⟩
            exact hdvd hdvd'
          calc
            (y + 1) / p = (p * (y / p) + (y % p + 1)) / p := by
                have : y + 1 = p * (y / p) + (y % p + 1) := by omega
                rw [this]
            _ = y / p + (y % p + 1) / p := Nat.mul_add_div hp.pos (y / p) (y % p + 1)
            _ = y / p := by
                rw [Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt)]
                omega
        rw [hfac_zero, hdiv_eq]
        omega

/-- Legendre 阶乘赋值线性上界：对任意素数 `p` 和自然数 `y`，有 `(p - 1) * v_p(y!) ≤ y`。 -/
theorem pred_mul_factorization_factorial_le {p : ℕ} (hp : p.Prime) :
    ∀ y : ℕ, (p - 1) * (y.factorial.factorization p) ≤ y := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · simp
      · have hlt : y / p < y := Nat.div_lt_self hy hp.one_lt
        have hrec := ih (y / p) hlt
        rw [factorization_factorial_rec hp y, Nat.mul_add]
        calc
          (p - 1) * (y / p) + (p - 1) * ((y / p).factorial.factorization p)
              ≤ (p - 1) * (y / p) + (y / p) := Nat.add_le_add_left hrec _
          _ = ((p - 1) + 1) * (y / p) := by ring
          _ = p * (y / p) := by
              have hp1 : 1 ≤ p := hp.pos
              congr 1
              omega
          _ ≤ y := Nat.mul_div_le y p

/-- 实数形式的阶乘素因子赋值上界：`v_p(y!) ≤ y / (p - 1)`。 -/
theorem factorization_factorial_le_div_pred {p : ℕ} (hp : p.Prime) (y : ℕ) :
    (y.factorial.factorization p : ℝ) ≤ (y : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.two_le
  have hpred_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [le_div_iff₀' hpred_pos]
  have hnat := pred_mul_factorization_factorial_le hp y
  have hcast : (((p - 1) * y.factorial.factorization p : ℕ) : ℝ) ≤ (y : ℝ) :=
    Nat.cast_le.mpr hnat
  have hp1 : 1 ≤ p := hp.pos
  push_cast [hp1] at hcast
  exact hcast

/-- `y!` 的素因子集合包含于 `primesUpTo y`。 -/
theorem primeFactors_factorial_subset_primesUpTo (y : ℕ) :
    y.factorial.primeFactors ⊆ primesUpTo y := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  rcases hp with ⟨hprime, hdvd, -⟩
  rw [mem_primesUpTo]
  exact ⟨(hprime.dvd_factorial.mp hdvd), hprime⟩

/-- 阶乘对数分解不等式：`Real.log (y!) ≤ y * ∑_{p ≤ y} log p / (p - 1)`。 -/
theorem log_factorial_le_mul_sum_log_div_pred (y : ℕ) :
    Real.log (y.factorial : ℝ) ≤
      (y : ℝ) * ∑ p ∈ primesUpTo y, Real.log p / ((p : ℝ) - 1) := by
  have hne : y.factorial ≠ 0 := Nat.factorial_ne_zero y
  have hprod_nat : ∏ p ∈ y.factorial.primeFactors, p ^ (y.factorial.factorization p) =
      y.factorial := Nat.prod_factorization_pow_eq_self hne
  have hprod_real :
      (∏ p ∈ y.factorial.primeFactors, (p : ℝ) ^ (y.factorial.factorization p)) =
        (y.factorial : ℝ) := by
    exact_mod_cast hprod_nat
  rw [← hprod_real, Real.log_prod (fun p hp => by
    have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hprime.ne_zero))]
  have hsum_eq :
      ∑ p ∈ y.factorial.primeFactors,
          Real.log ((p : ℝ) ^ (y.factorial.factorization p)) =
        ∑ p ∈ y.factorial.primeFactors,
          (y.factorial.factorization p : ℝ) * Real.log p := by
    apply Finset.sum_congr rfl
    intro p _
    exact Real.log_pow (p : ℝ) (y.factorial.factorization p)
  rw [hsum_eq]
  have hsub :
      ∑ p ∈ y.factorial.primeFactors, (y.factorial.factorization p : ℝ) * Real.log p ≤
        ∑ p ∈ primesUpTo y, (y.factorial.factorization p : ℝ) * Real.log p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (primeFactors_factorial_subset_primesUpTo y)
    intro p hp _
    have hprime : p.Prime := (mem_primesUpTo.mp hp).2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hprime.pos
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1)
  refine hsub.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hprime : p.Prime := (mem_primesUpTo.mp hp).2
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hprime.pos
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hfac := factorization_factorial_le_div_pred hprime y
  calc
    (y.factorial.factorization p : ℝ) * Real.log p
        ≤ ((y : ℝ) / ((p : ℝ) - 1)) * Real.log p :=
        mul_le_mul_of_nonneg_right hfac hlog
    _ = (y : ℝ) * (Real.log p / ((p : ℝ) - 1)) := by ring

/-- 对任意素数 `p ≥ 2`，有 `1 / (p - 1) ≤ 2 / p`，故 `log p / (p - 1) ≤ 2 * (log p / p)`。 -/
theorem sum_log_div_pred_le_two_mul_sum_log_div_p (y : ℕ) :
    ∑ p ∈ primesUpTo y, Real.log p / ((p : ℝ) - 1) ≤
      2 * ∑ p ∈ primesUpTo y, Real.log p / p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hprime : p.Prime := (mem_primesUpTo.mp hp).2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hprime.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hpred_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hfrac : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
    rw [div_le_div_iff₀ hpred_pos hp_pos]
    linarith
  calc
    Real.log p / ((p : ℝ) - 1) = Real.log p * (1 / ((p : ℝ) - 1)) := by ring
    _ ≤ Real.log p * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_left hfrac hlog
    _ = 2 * (Real.log p / p) := by ring

/-- 定量对数下界：对任意 `M ≥ 1` 和 `y ≥ 2 * M`，有 `Real.log M / 2 ≤ ∑_{p ≤ y} log p / (p - 1)`。 -/
theorem half_log_le_sum_log_div_pred {M y : ℕ} (hM : 1 ≤ M) (hy : 2 * M ≤ y) :
    Real.log M / 2 ≤ ∑ p ∈ primesUpTo y, Real.log p / ((p : ℝ) - 1) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by
    have : 0 < y := by omega
    exact Nat.cast_pos.mpr this
  have hpow : M ^ (y - M) ≤ y.factorial := by
    have hadd : M + (y - M) = y := by omega
    simpa [hadd] using pow_le_factorial_add M (y - M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpow_pos : (0 : ℝ) < ((M ^ (y - M) : ℕ) : ℝ) := by
    positivity
  have hlog_le : ((y - M : ℕ) : ℝ) * Real.log M ≤ Real.log (y.factorial : ℝ) := by
    have hcast : ((M ^ (y - M) : ℕ) : ℝ) ≤ (y.factorial : ℝ) := Nat.cast_le.mpr hpow
    have h1 := Real.log_le_log hpow_pos hcast
    push_cast at h1
    rwa [Real.log_pow] at h1
  have hhalf : (y : ℝ) / 2 ≤ ((y - M : ℕ) : ℝ) := by
    have hle : M ≤ y := by omega
    rw [Nat.cast_sub hle]
    have h2M : (2 : ℝ) * (M : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    linarith
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  have hchain : ((y : ℝ) / 2) * Real.log M ≤
      (y : ℝ) * ∑ p ∈ primesUpTo y, Real.log p / ((p : ℝ) - 1) := by
    calc
      ((y : ℝ) / 2) * Real.log M ≤ ((y - M : ℕ) : ℝ) * Real.log M :=
          mul_le_mul_of_nonneg_right hhalf hlogM_nonneg
      _ ≤ Real.log (y.factorial : ℝ) := hlog_le
      _ ≤ (y : ℝ) * ∑ p ∈ primesUpTo y, Real.log p / ((p : ℝ) - 1) :=
          log_factorial_le_mul_sum_log_div_pred y
  have hrew : ((y : ℝ) / 2) * Real.log M = (y : ℝ) * (Real.log M / 2) := by ring
  rw [hrew] at hchain
  exact le_of_mul_le_mul_left hchain hy_pos

/-- 定量对数下界：对任意 `M ≥ 1` 和 `y ≥ 2 * M`，有 `Real.log M / 4 ≤ ∑_{p ≤ y} log p / p`。 -/
theorem quarter_log_le_sum_log_div_p {M y : ℕ} (hM : 1 ≤ M) (hy : 2 * M ≤ y) :
    Real.log M / 4 ≤ ∑ p ∈ primesUpTo y, Real.log p / p := by
  have h1 := half_log_le_sum_log_div_pred hM hy
  have h2 := sum_log_div_pred_le_two_mul_sum_log_div_p y
  linarith

/-- **无条件发散定理（`log p / (p - 1)` 口径）**：素数对数加权和 `∑_{p ≤ y} log p / (p - 1) → +∞`。 -/
theorem tendsto_sum_log_div_pred_atTop :
    Tendsto (fun y : ℕ => ∑ p ∈ primesUpTo y, Real.log p / ((p : ℝ) - 1)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hMB⟩ := exists_nat_gt (Real.exp (2 * B))
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := lt_trans (Real.exp_pos (2 * B)) hMB
  have hM1 : 1 ≤ M := by
    have : 0 < M := Nat.cast_pos.mp hM_pos_real
    omega
  refine ⟨2 * M, fun y hy => ?_⟩
  have hlog : 2 * B < Real.log M := by
    rw [← Real.log_exp (2 * B)]
    exact Real.log_lt_log (Real.exp_pos (2 * B)) hMB
  have hbound := half_log_le_sum_log_div_pred hM1 hy
  linarith

/-- **无条件发散定理（`log p / p` 口径）**：素数对数加权倒数和 `∑_{p ≤ y} log p / p → +∞`。 -/
theorem tendsto_sum_log_div_p_atTop :
    Tendsto (fun y : ℕ => ∑ p ∈ primesUpTo y, Real.log p / p) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hMB⟩ := exists_nat_gt (Real.exp (4 * B))
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := lt_trans (Real.exp_pos (4 * B)) hMB
  have hM1 : 1 ≤ M := by
    have : 0 < M := Nat.cast_pos.mp hM_pos_real
    omega
  refine ⟨2 * M, fun y hy => ?_⟩
  have hlog : 4 * B < Real.log M := by
    rw [← Real.log_exp (4 * B)]
    exact Real.log_lt_log (Real.exp_pos (4 * B)) hMB
  have hbound := quarter_log_le_sum_log_div_p hM1 hy
  linarith

/- ## 4. 对数加权不规则度上界推出无穷多伯努利正则素数（核心判据） -/

open Classical in
/-- 若 `bernoulliRegularPrimes` 有限，则对任意非负权重 `w`，截断正则素数和有一致常数上界。 -/
theorem regular_weighted_sum_le_of_finite (hfin : bernoulliRegularPrimes.Finite)
    (w : ℕ → ℝ) (hw : ∀ p ∈ bernoulliRegularPrimes, 0 ≤ w p) (y : ℕ) :
    ∑ p ∈ (primesUpTo y).filter (· ∈ bernoulliRegularPrimes), w p ≤
      ∑ p ∈ hfin.toFinset, w p := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact hfin.mem_toFinset.mpr hp.2
  · intro p hp _
    exact hw p (hfin.mem_toFinset.mp hp)

open Classical in
/-- **判据 1（正则素数对数倒数和无界判据）**：若截断正则素数和 `∑_{p ≤ y, p ∈ reg} log p / p` 无上界，
则 `bernoulliRegularPrimes` 必为无穷集。 -/
theorem infinite_bernoulliRegularPrimes_of_unbounded_regular_sum
    (hunb : ∀ M : ℝ, ∃ y : ℕ,
      M < ∑ p ∈ (primesUpTo y).filter (· ∈ bernoulliRegularPrimes), Real.log p / p) :
    bernoulliRegularPrimes.Infinite := by
  intro hfin
  have hw : ∀ p ∈ bernoulliRegularPrimes, 0 ≤ Real.log p / p := by
    intro p hp
    have hprime : p.Prime := hp.1
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hprime.pos)) (Nat.cast_nonneg p)
  obtain ⟨y, hy⟩ := hunb (∑ p ∈ hfin.toFinset, Real.log p / p)
  have hle := regular_weighted_sum_le_of_finite hfin (fun p => Real.log p / p) hw y
  linarith

/-- **判据 2（无界差值判据，`log p / p` 口径）**：若总对数倒数和与加权不规则度和的差值无上界
（例如沿某序列 `y_k` 趋于 `+∞`），则 `bernoulliRegularPrimes.Infinite` 无条件成立。 -/
theorem infinite_bernoulliRegularPrimes_of_unbounded_diff
    (hdiff : ∀ M : ℝ, ∃ y : ℕ,
      M < (∑ p ∈ primesUpTo y, Real.log p / p) -
        (∑ p ∈ primesUpTo y, (irregIndex p : ℝ) * Real.log p / p)) :
    bernoulliRegularPrimes.Infinite := by
  classical
  apply infinite_bernoulliRegularPrimes_of_unbounded_regular_sum
  intro M
  obtain ⟨y, hy⟩ := hdiff M
  refine ⟨y, lt_of_lt_of_le hy (regular_log_div_p_sum_ge y)⟩

open Classical in
/-- **判据 3（常数斜率 `c < 1` 频繁成立判据，`log p / p` 口径）**：
若存在常数 `c < 1`，使得对无穷多个任意大的 `y`（`∃ᶠ y in atTop`），有
`∑_{p ≤ y} irregIndex p * log p / p ≤ c * ∑_{p ≤ y} log p / p`，
则正则素数对数倒数和无上界，从而 `bernoulliRegularPrimes.Infinite` 无条件成立！ -/
theorem unbounded_regular_sum_of_frequently_irreg_le_mul {c : ℝ} (hc : c < 1)
    (hfreq : ∃ᶠ y : ℕ in atTop,
      (∑ p ∈ primesUpTo y, (irregIndex p : ℝ) * Real.log p / p) ≤
        c * (∑ p ∈ primesUpTo y, Real.log p / p)) :
    ∀ M : ℝ, ∃ y : ℕ,
      M < ∑ p ∈ (primesUpTo y).filter (· ∈ bernoulliRegularPrimes), Real.log p / p := by
  intro M
  have h1c : 0 < 1 - c := by linarith
  have hdiv : Tendsto (fun y : ℕ => ∑ p ∈ primesUpTo y, Real.log p / p) atTop atTop :=
    tendsto_sum_log_div_p_atTop
  rw [tendsto_atTop_atTop] at hdiv
  obtain ⟨Y, hY⟩ := hdiv ((max M 0 + 1) / (1 - c))
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨y, hyY, hcy⟩ := hfreq Y
  refine ⟨y, ?_⟩
  have hSy : (max M 0 + 1) / (1 - c) ≤ ∑ p ∈ primesUpTo y, Real.log p / p := hY y hyY
  have hmul : max M 0 + 1 ≤ (1 - c) * (∑ p ∈ primesUpTo y, Real.log p / p) := by
    rwa [div_le_iff₀' h1c] at hSy
  have hexp : (1 - c) * (∑ p ∈ primesUpTo y, Real.log p / p) =
      (∑ p ∈ primesUpTo y, Real.log p / p) - c * (∑ p ∈ primesUpTo y, Real.log p / p) := by
    ring
  have hreg := regular_log_div_p_sum_ge y
  have hM : M ≤ max M 0 := le_max_left M 0
  linarith

theorem infinite_bernoulliRegularPrimes_of_frequently_irreg_le_mul {c : ℝ} (hc : c < 1)
    (hfreq : ∃ᶠ y : ℕ in atTop,
      (∑ p ∈ primesUpTo y, (irregIndex p : ℝ) * Real.log p / p) ≤
        c * (∑ p ∈ primesUpTo y, Real.log p / p)) :
    bernoulliRegularPrimes.Infinite := by
  classical
  exact infinite_bernoulliRegularPrimes_of_unbounded_regular_sum
    (unbounded_regular_sum_of_frequently_irreg_le_mul hc hfreq)

/-- **判据 4（归一化不规则度 `2 * irregIndex p / (p - 1)` 口径斜率 `C < 2` 判据）**：
若存在常数 `C < 2`，使得对无穷多个任意大的 `y`（`∃ᶠ y in atTop`），有
`∑_{p ≤ y} 2 * irregIndex p * log p / (p - 1) ≤ C * ∑_{p ≤ y} log p / (p - 1)`，
则 `bernoulliRegularPrimes.Infinite` 无条件成立！ -/
theorem infinite_bernoulliRegularPrimes_of_frequently_two_irreg_div_pred_le_mul
    {C : ℝ} (hC : C < 2)
    (hfreq : ∃ᶠ y : ℕ in atTop,
      (∑ p ∈ primesUpTo y, 2 * (irregIndex p : ℝ) * Real.log p / ((p : ℝ) - 1)) ≤
        C * (∑ p ∈ primesUpTo y, Real.log p / ((p : ℝ) - 1))) :
    bernoulliRegularPrimes.Infinite := by
  classical
  intro hfin
  have hw : ∀ p ∈ bernoulliRegularPrimes, 0 ≤ Real.log p / ((p : ℝ) - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.1.two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  let B : ℝ := ∑ p ∈ hfin.toFinset, Real.log p / ((p : ℝ) - 1)
  have h1c : 0 < 1 - C / 2 := by linarith
  have hdiv := tendsto_sum_log_div_pred_atTop
  rw [tendsto_atTop_atTop] at hdiv
  obtain ⟨Y, hY⟩ := hdiv ((max B 0 + 1) / (1 - C / 2))
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨y, hyY, hCy⟩ := hfreq Y
  have hSy : (max B 0 + 1) / (1 - C / 2) ≤
      ∑ p ∈ primesUpTo y, Real.log p / ((p : ℝ) - 1) := hY y hyY
  have hmul : max B 0 + 1 ≤
      (1 - C / 2) * (∑ p ∈ primesUpTo y, Real.log p / ((p : ℝ) - 1)) := by
    rwa [div_le_iff₀' h1c] at hSy
  have hsum2 :
      2 * (∑ p ∈ primesUpTo y, (irregIndex p : ℝ) * Real.log p / ((p : ℝ) - 1)) =
        ∑ p ∈ primesUpTo y, 2 * (irregIndex p : ℝ) * Real.log p / ((p : ℝ) - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hhalf :
      (∑ p ∈ primesUpTo y, (irregIndex p : ℝ) * Real.log p / ((p : ℝ) - 1)) ≤
        (C / 2) * (∑ p ∈ primesUpTo y, Real.log p / ((p : ℝ) - 1)) := by
    linarith
  have hlow := regular_log_div_pred_sum_ge y
  have hup := regular_weighted_sum_le_of_finite hfin
    (fun p => Real.log p / ((p : ℝ) - 1)) hw y
  have hB : B ≤ max B 0 := le_max_left B 0
  linarith

/- ## 5. 一阶算术射流模 `p^2` 二项展开代数引理 -/

/-- 一般幂次一阶射流模 `q^2` 展开引理：对任意整数 `q, a, w, u` 满足 `a = w + q * u` 及正整数 `n ≥ 1`，有
`q ^ 2 ∣ (a ^ n - w ^ n - n * q * w ^ (n - 1) * u)`。 -/
theorem sq_dvd_pow_sub_first_jet_gen {q a w u : ℤ} (ha : a = w + q * u) :
    ∀ {n : ℕ}, 1 ≤ n → q ^ 2 ∣ (a ^ n - w ^ n - (n : ℤ) * q * w ^ (n - 1) * u) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
      simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, Nat.cast_one]
      have hzero : a - w - 1 * q * 1 * u = 0 := by
        rw [ha]
        ring
      rw [hzero]
      exact dvd_zero (q ^ 2)
  | succ k ih =>
      rcases ih (Nat.le_add_left 1 k) with ⟨r, hr⟩
      have han : a ^ (k + 1) =
          w ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * q * w ^ k * u + q ^ 2 * r := by
        simp only [Nat.add_sub_cancel] at hr
        linarith
      refine ⟨((k + 1 : ℕ) : ℤ) * w ^ k * u ^ 2 + r * (w + q * u), ?_⟩
      have hstep : a ^ (k + 1 + 1) = a ^ (k + 1) * (w + q * u) := by
        rw [pow_succ, ha]
      simp only [Nat.add_sub_cancel]
      rw [hstep, han]
      push_cast
      ring

/-- **核心射流同余引理**：对任意（素）数 `p`、整数 `a, w, u` 满足 `a = w + p * u` 及正整数 `m ≥ 1`，有
`(p : ℤ) ^ 2 ∣ (a ^ (2 * m) - w ^ (2 * m) - 2 * m * p * w ^ (2 * m - 1) * u)`。 -/
theorem sq_dvd_even_pow_sub_first_jet (p : ℕ) {a w u : ℤ} (ha : a = w + (p : ℤ) * u)
    {m : ℕ} (hm : 1 ≤ m) :
    (p : ℤ) ^ 2 ∣
      (a ^ (2 * m) - w ^ (2 * m) - 2 * (m : ℤ) * (p : ℤ) * w ^ (2 * m - 1) * u) := by
  have h2m : 1 ≤ 2 * m := by omega
  have h := sq_dvd_pow_sub_first_jet_gen (q := (p : ℤ)) ha h2m
  have hcast : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
  rwa [hcast] at h

/-- 素数签名特化版一阶射流模 `p^2` 引理。 -/
theorem prime_sq_dvd_even_pow_sub_first_jet {p : ℕ} (_hp : p.Prime)
    {a w u : ℤ} (ha : a = w + (p : ℤ) * u) {m : ℕ} (hm : 1 ≤ m) :
    (p : ℤ) ^ 2 ∣
      (a ^ (2 * m) - w ^ (2 * m) - 2 * (m : ℤ) * (p : ℤ) * w ^ (2 * m - 1) * u) :=
  sq_dvd_even_pow_sub_first_jet p ha hm

/-- 加权线性组合的模 `p^2` 一阶射流展开引理（供 Voronoi / Kummer 射流求和直接调用）。 -/
theorem sq_dvd_weighted_sum_even_pow_sub_first_jet {ι : Type*} (s : Finset ι)
    (p : ℕ) (c a w u : ι → ℤ) (ha : ∀ i ∈ s, a i = w i + (p : ℤ) * u i)
    {m : ℕ} (hm : 1 ≤ m) :
    (p : ℤ) ^ 2 ∣
      ((∑ i ∈ s, c i * (a i) ^ (2 * m)) -
        (∑ i ∈ s, c i * (w i) ^ (2 * m)) -
        2 * (m : ℤ) * (p : ℤ) * ∑ i ∈ s, c i * (w i) ^ (2 * m - 1) * u i) := by
  have hrew :
      (∑ i ∈ s, c i * (a i) ^ (2 * m)) -
          (∑ i ∈ s, c i * (w i) ^ (2 * m)) -
          2 * (m : ℤ) * (p : ℤ) * ∑ i ∈ s, c i * (w i) ^ (2 * m - 1) * u i =
        ∑ i ∈ s, c i * ((a i) ^ (2 * m) - (w i) ^ (2 * m) -
          2 * (m : ℤ) * (p : ℤ) * (w i) ^ (2 * m - 1) * u i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hrew]
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_right (sq_dvd_even_pow_sub_first_jet p (ha i hi) hm) (c i)

end WeightedRadicalReduction

/- ## 6. 公理依赖审计 (`#print axioms`) -/

#print axioms WeightedRadicalReduction.mem_bernoulliRegularPrimes_iff_irregIndex_eq_zero
#print axioms WeightedRadicalReduction.indicator_irregIndex_zero_ge
#print axioms WeightedRadicalReduction.regular_log_div_p_sum_ge
#print axioms WeightedRadicalReduction.tendsto_sum_log_div_p_atTop
#print axioms WeightedRadicalReduction.infinite_bernoulliRegularPrimes_of_unbounded_diff
#print axioms WeightedRadicalReduction.infinite_bernoulliRegularPrimes_of_frequently_irreg_le_mul
#print axioms WeightedRadicalReduction.infinite_bernoulliRegularPrimes_of_frequently_two_irreg_div_pred_le_mul
#print axioms WeightedRadicalReduction.sq_dvd_even_pow_sub_first_jet
#print axioms WeightedRadicalReduction.sq_dvd_weighted_sum_even_pow_sub_first_jet
