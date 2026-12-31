/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import HankelRunLengthRigidity

/-!
# 双素数粘合指标 `2n = p + q - 2` 的 Euler 极点互反耦合定理 (`DoublePrimePoleReciprocity`)

本模块无条件形式化证明 `notes/09_Nonlinear_Product_and_RunLength.md` §3.2 定理 3.1：
对移动区间 `(N + 2, 2N + 1]` 内的任意互异奇素数对（满足无倍极点条件 `5 ≤ p`、`p < q`、`q < 2 * p - 1`），
在粘合偶指标 `2n = (p - 1) + (q - 1) = p + q - 2` 处建立精确跨素数极点互反耦合定律：

1. **二项式系数精确一阶双整除**：
   - `mul_primes_dvd_choose_glue`：`p * q ∣ Nat.choose (p + q - 2) (p - 1)`；
   - `not_prime_sq_left_dvd_choose_glue`：`¬ (p ^ 2 ∣ Nat.choose (p + q - 2) (p - 1))`；
   - `not_prime_sq_right_dvd_choose_glue`：`¬ (q ^ 2 ∣ Nat.choose (p + q - 2) (p - 1))`。

2. **核心互素整数商 `poleKernel p q` 的双模闭合残数定理（式 3.1）**：
   令 `poleKernel p q := Nat.choose (p + q - 2) (p - 1) / (p * q)`，无条件证明：
   - `dvd_poleKernel_mod_left`：`(p : ℤ) ∣ (((q : ℤ) - p) * ((q : ℤ) - p - 1) * (poleKernel p q : ℤ) - 2)`；
   - `dvd_poleKernel_mod_right`：`(q : ℤ) ∣ ((p : ℤ) * ((p : ℤ) - 1) * (poleKernel p q : ℤ) - 1)`。

3. **Euler 二次卷积中的唯一极点耦合项局部整性与双向不规则互反测试（式 3.2 & 3.3）**：
   令 `poleCoupling p q : ℚ := 2 * (Nat.choose (p + q - 2) (p - 1) : ℚ) * bernoulli (p - 1) * bernoulli (q - 1)`：
   - 证明 `IsLocalInt p (poleCoupling p q)` 与 `IsLocalInt q (poleCoupling p q)`，且 Euler 二次卷积中其余各项均同时 `p`-局部整与 `q`-局部整；
   - 模 `q` 精确同余：
     `IsLocalZeroMod q (((p : ℚ) - 1) * poleCoupling p q - (-2 * bernoulli (p - 1)))` 及商形式
     `IsLocalZeroMod q (poleCoupling p q - (-2 * bernoulli (p - 1) / ((p : ℚ) - 1)))`
     （以及乘 `(p : ℚ)` 后的 `IsLocalZeroMod q ((p : ℚ) * ((p : ℚ) - 1) * poleCoupling p q - (-2 * (p : ℚ) * bernoulli (p - 1)))`）；
   - 模 `p` 精确同余与跨周期 Kummer 互反测试：
     `IsLocalZeroMod p (((q : ℚ) - p - 1) * poleCoupling p q - (-4 * bernoulli (q - 1)))`
     （以及乘 `(q - p)` 后的 `IsLocalZeroMod p (((q : ℚ) - p) * ((q : ℚ) - p - 1) * poleCoupling p q - (-4 * ((q : ℚ) - p) * bernoulli (q - 1)))`），
     并进一步通过一阶算术射流无条件证明跨周期 Kummer 同余 `B_{q-1} / (q - 1) ≡ B_{q-p} / (q - p) (mod p)`，
     最终闭合式 (3.3) 原式：`IsLocalZeroMod p (poleCoupling p q - (-4 * bernoulli (q - p) / ((q : ℚ) - p)))`！
-/

open Finset
open IndependentTargets WeightedRadicalReduction EulerBernoulliRigidity ArithmeticJetBernoulli

namespace DoublePrimePoleReciprocity

/- ## 1. 阶乘区间乘积分解与二项式系数精确一阶双整除 -/

/-- 阶乘向上连乘拆分引理：对 `a ≥ 1` 和任意 `k : ℕ`，`(a + k)! = (a - 1)! * a * ∏_{r=1}^k (a + r)`。 -/
theorem factorial_add_eq_mul_prod {a : ℕ} (ha : 1 ≤ a) :
    ∀ k : ℕ, (a + k).factorial =
      (a - 1).factorial * a * ∏ r ∈ Finset.Icc 1 k, (a + r)
  | 0 => by
      have ha_eq : a = (a - 1) + 1 := by omega
      simp only [Nat.add_zero, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty, mul_one]
      conv_lhs => rw [ha_eq, Nat.factorial_succ]
      have h1 : a - 1 + 1 = a := by omega
      rw [h1, mul_comm]
  | k + 1 => by
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [← Nat.add_assoc, Nat.factorial_succ, factorial_add_eq_mul_prod ha k,
        hsplit, Finset.prod_insert (by simp)]
      ring

/-- 在 `ZMod M` 中，平移区间连乘积 `∏_{r=1}^k (c * M + r)` 等于 `(k! : ZMod M)`。 -/
theorem prod_Icc_mul_add_zmod (M c : ℕ) :
    ∀ k : ℕ, (∏ r ∈ Finset.Icc 1 k, ((c * M + r : ℕ) : ZMod M)) = (k.factorial : ZMod M)
  | 0 => by
      simp
  | k + 1 => by
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.prod_insert (by simp), prod_Icc_mul_add_zmod M c k,
        Nat.factorial_succ]
      push_cast
      simp

/-- 关于右素数 `q` 的二项式阶乘约化恒等式：
`Nat.choose (p + q - 2) (p - 1) * (p - 1)! = q * ∏_{r=1}^{p-2} (q + r)`。 -/
theorem choose_glue_mul_fac_right {p q : ℕ} (hp5 : 5 ≤ p) (hpq : p < q) :
    Nat.choose (p + q - 2) (p - 1) * (p - 1).factorial =
      q * ∏ r ∈ Finset.Icc 1 (p - 2), (q + r) := by
  have hle : p - 1 ≤ p + q - 2 := by omega
  have hsub : p + q - 2 - (p - 1) = q - 1 := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hchoose
  have hadd : q + (p - 2) = p + q - 2 := by omega
  have hfac := factorial_add_eq_mul_prod (a := q) (by omega) (p - 2)
  rw [hadd] at hfac
  have hqm1_pos : 0 < (q - 1).factorial := Nat.factorial_pos (q - 1)
  have h1 : (Nat.choose (p + q - 2) (p - 1) * (p - 1).factorial) * (q - 1).factorial =
      (q * ∏ r ∈ Finset.Icc 1 (p - 2), (q + r)) * (q - 1).factorial := by
    calc
      (Nat.choose (p + q - 2) (p - 1) * (p - 1).factorial) * (q - 1).factorial
          = (p + q - 2).factorial := hchoose
      _ = (q - 1).factorial * q * ∏ r ∈ Finset.Icc 1 (p - 2), (q + r) := hfac
      _ = (q * ∏ r ∈ Finset.Icc 1 (p - 2), (q + r)) * (q - 1).factorial := by ring
  exact Nat.eq_of_mul_eq_mul_right hqm1_pos h1

/-- 关于左素数 `p` 的二项式阶乘约化恒等式（令 `d = q - p ≥ 2`）：
`Nat.choose (p + q - 2) (p - 1) * (p - 1)! * ∏_{t=1}^{d-1} (p + t) = 2 * p * (∏_{s=1}^{p-1} (p + s)) * (∏_{r=1}^{d-2} (2p + r))`。 -/
theorem choose_glue_mul_fac_left {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) :
    Nat.choose (p + q - 2) (p - 1) * (p - 1).factorial *
        (∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t)) =
      2 * p * (∏ s ∈ Finset.Icc 1 (p - 1), (p + s)) *
        (∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r)) := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
  have hd2 : 2 ≤ q - p := by
    rcases hodd_p with ⟨a, ha⟩
    rcases hodd_q with ⟨b, hb⟩
    omega
  have hle : p - 1 ≤ p + q - 2 := by omega
  have hsub : p + q - 2 - (p - 1) = q - 1 := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hchoose
  have hfac_q : (q - 1).factorial =
      (p - 1).factorial * p * ∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t) := by
    have hadd : p + (q - p - 1) = q - 1 := by omega
    simpa [hadd] using factorial_add_eq_mul_prod (a := p) (by omega) (q - p - 1)
  have hfac_2p : (2 * p - 1).factorial =
      (p - 1).factorial * p * ∏ s ∈ Finset.Icc 1 (p - 1), (p + s) := by
    have hadd : p + (p - 1) = 2 * p - 1 := by omega
    simpa [hadd] using factorial_add_eq_mul_prod (a := p) (by omega) (p - 1)
  have hfac_tot : (p + q - 2).factorial =
      (2 * p - 1).factorial * (2 * p) * ∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r) := by
    have hadd : 2 * p + (q - p - 2) = p + q - 2 := by omega
    simpa [hadd] using factorial_add_eq_mul_prod (a := 2 * p) (by omega) (q - p - 2)
  rw [hfac_2p] at hfac_tot
  rw [hfac_q, hfac_tot] at hchoose
  have hcancel_pos : 0 < (p - 1).factorial * p :=
    Nat.mul_pos (Nat.factorial_pos _) hp.pos
  have rearranged :
      (Nat.choose (p + q - 2) (p - 1) * (p - 1).factorial *
          ∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t)) * ((p - 1).factorial * p) =
        (2 * p * (∏ s ∈ Finset.Icc 1 (p - 1), (p + s)) *
          (∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r))) * ((p - 1).factorial * p) := by
    calc
      (Nat.choose (p + q - 2) (p - 1) * (p - 1).factorial *
          ∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t)) * ((p - 1).factorial * p)
          = Nat.choose (p + q - 2) (p - 1) * (p - 1).factorial *
              ((p - 1).factorial * p * ∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t)) := by ring
      _ = ((p - 1).factorial * p * ∏ s ∈ Finset.Icc 1 (p - 1), (p + s)) * (2 * p) *
            ∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r) := hchoose
      _ = (2 * p * (∏ s ∈ Finset.Icc 1 (p - 1), (p + s)) *
            (∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r))) * ((p - 1).factorial * p) := by ring
  exact Nat.eq_of_mul_eq_mul_right hcancel_pos rearranged

/-- 右素数整除：`q ∣ Nat.choose (p + q - 2) (p - 1)`。 -/
theorem prime_right_dvd_choose_glue {p q : ℕ} (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) :
    q ∣ Nat.choose (p + q - 2) (p - 1) := by
  have hrel := choose_glue_mul_fac_right hp5 hpq
  have hdvd_mul : q ∣ Nat.choose (p + q - 2) (p - 1) * (p - 1).factorial :=
    ⟨∏ r ∈ Finset.Icc 1 (p - 2), (q + r), hrel⟩
  have hnot_fac : ¬ q ∣ (p - 1).factorial := by
    rw [hq.dvd_factorial]
    omega
  exact (hq.dvd_mul.mp hdvd_mul).resolve_right hnot_fac

/-- 左素数整除：`p ∣ Nat.choose (p + q - 2) (p - 1)`。 -/
theorem prime_left_dvd_choose_glue {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    p ∣ Nat.choose (p + q - 2) (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hrel := choose_glue_mul_fac_left hp hq hp5 hpq
  have hdvd_lhs : p ∣ Nat.choose (p + q - 2) (p - 1) *
      ((p - 1).factorial * ∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t)) := by
    refine ⟨2 * (∏ s ∈ Finset.Icc 1 (p - 1), (p + s)) *
      (∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r)), ?_⟩
    calc
      Nat.choose (p + q - 2) (p - 1) *
          ((p - 1).factorial * ∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t))
          = Nat.choose (p + q - 2) (p - 1) * (p - 1).factorial *
              (∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t)) := by ring
      _ = 2 * p * (∏ s ∈ Finset.Icc 1 (p - 1), (p + s)) *
            (∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r)) := hrel
      _ = p * (2 * (∏ s ∈ Finset.Icc 1 (p - 1), (p + s)) *
            (∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r))) := by ring
  have hnot_rhs : ¬ p ∣ (p - 1).factorial * ∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have h1 : ((p - 1).factorial : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
      omega
    have hprod_eq : (∏ t ∈ Finset.Icc 1 (q - p - 1), ((p : ZMod p) + (t : ZMod p))) =
        ((q - p - 1).factorial : ZMod p) := by
      simpa using prod_Icc_mul_add_zmod p 1 (q - p - 1)
    rw [hprod_eq]
    have h2 : ((q - p - 1).factorial : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
      omega
    exact mul_ne_zero h1 h2
  exact (hp.dvd_mul.mp hdvd_lhs).resolve_right hnot_rhs

/-- **定理 3.1(1a)（双素数乘积整除）**：对满足 `5 ≤ p < q < 2p - 1` 的素数对 `p, q`，
有 `p * q ∣ Nat.choose (p + q - 2) (p - 1)`。 -/
theorem mul_primes_dvd_choose_glue {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    p * q ∣ Nat.choose (p + q - 2) (p - 1) := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  exact hcop.mul_dvd_of_dvd_of_dvd
    (prime_left_dvd_choose_glue hp hq hp5 hpq hqp)
    (prime_right_dvd_choose_glue hq hp5 hpq)

/- ## 2. 核心互素整数商 `poleKernel p q` 的双模闭合残数与一阶非平方整除 -/

/-- 双素数粘合二项式系数的核心互素商：`K(p, q) = Nat.choose (p + q - 2) (p - 1) / (p * q)`。 -/
def poleKernel (p q : ℕ) : ℕ :=
  Nat.choose (p + q - 2) (p - 1) / (p * q)

theorem choose_glue_eq_mul_poleKernel {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    Nat.choose (p + q - 2) (p - 1) = p * q * poleKernel p q :=
  (Nat.mul_div_cancel' (mul_primes_dvd_choose_glue hp hq hp5 hpq hqp)).symm

/-- **定理 3.1(1b) 式 (3.1) 右式（`poleKernel` 模 `q` 闭合残数）**：
`(q : ℤ) ∣ ((p : ℤ) * ((p : ℤ) - 1) * (poleKernel p q : ℤ) - 1)`。 -/
theorem dvd_poleKernel_mod_right {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    (q : ℤ) ∣ ((p : ℤ) * ((p : ℤ) - 1) * (poleKernel p q : ℤ) - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have hrel := choose_glue_mul_fac_right hp5 hpq
  rw [choose_glue_eq_mul_poleKernel hp hq hp5 hpq hqp] at hrel
  have hcancel_q : p * poleKernel p q * (p - 1).factorial =
      ∏ r ∈ Finset.Icc 1 (p - 2), (q + r) := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      q * (p * poleKernel p q * (p - 1).factorial)
          = p * q * poleKernel p q * (p - 1).factorial := by ring
      _ = q * ∏ r ∈ Finset.Icc 1 (p - 2), (q + r) := hrel
  have hfac_split : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
    have hp1 : p - 1 = (p - 2) + 1 := by omega
    rw [hp1, Nat.factorial_succ]
  rw [hfac_split] at hcancel_q
  have hzmod := congrArg (Nat.cast : ℕ → ZMod q) hcancel_q
  have hrhs : ((∏ r ∈ Finset.Icc 1 (p - 2), (q + r) : ℕ) : ZMod q) =
      ((p - 2).factorial : ZMod q) := by
    push_cast
    simpa using prod_Icc_mul_add_zmod q 1 (p - 2)
  rw [hrhs] at hzmod
  push_cast at hzmod
  have hfac_ne : ((p - 2).factorial : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hq.dvd_factorial]
    omega
  have h1 : (p : ZMod q) * ((p - 1 : ℕ) : ZMod q) * (poleKernel p q : ZMod q) = 1 := by
    apply mul_right_cancel₀ hfac_ne
    calc
      (p : ZMod q) * ((p - 1 : ℕ) : ZMod q) * (poleKernel p q : ZMod q) *
          ((p - 2).factorial : ZMod q)
          = (p : ZMod q) * (poleKernel p q : ZMod q) *
              (((p - 1 : ℕ) : ZMod q) * ((p - 2).factorial : ZMod q)) := by ring
      _ = 1 * ((p - 2).factorial : ZMod q) := by rw [hzmod, one_mul]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp_sub : ((p - 1 : ℕ) : ZMod q) = (p : ZMod q) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hp_sub] at h1
  push_cast
  rw [h1, sub_self]

/-- **定理 3.1(1b) 式 (3.1) 左式（`poleKernel` 模 `p` 闭合残数）**：
`(p : ℤ) ∣ (((q : ℤ) - p) * ((q : ℤ) - p - 1) * (poleKernel p q : ℤ) - 2)`。 -/
theorem dvd_poleKernel_mod_left {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    (p : ℤ) ∣ (((q : ℤ) - (p : ℤ)) * ((q : ℤ) - (p : ℤ) - 1) * (poleKernel p q : ℤ) - 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
  have hd2 : 2 ≤ q - p := by
    rcases hodd_p with ⟨a, ha⟩
    rcases hodd_q with ⟨b, hb⟩
    omega
  have hrel := choose_glue_mul_fac_left hp hq hp5 hpq
  rw [choose_glue_eq_mul_poleKernel hp hq hp5 hpq hqp] at hrel
  have hcancel_p : q * poleKernel p q * (p - 1).factorial *
      (∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t)) =
      2 * (∏ s ∈ Finset.Icc 1 (p - 1), (p + s)) *
        (∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r)) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p * (q * poleKernel p q * (p - 1).factorial *
          ∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t))
          = p * q * poleKernel p q * (p - 1).factorial *
              (∏ t ∈ Finset.Icc 1 (q - p - 1), (p + t)) := by ring
      _ = 2 * p * (∏ s ∈ Finset.Icc 1 (p - 1), (p + s)) *
            (∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r)) := hrel
      _ = p * (2 * (∏ s ∈ Finset.Icc 1 (p - 1), (p + s)) *
            (∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r))) := by ring
  have hzmod := congrArg (Nat.cast : ℕ → ZMod p) hcancel_p
  push_cast at hzmod
  have hprod_t : (∏ t ∈ Finset.Icc 1 (q - p - 1), ((p : ZMod p) + (t : ZMod p))) =
      ((q - p - 1 : ℕ) : ZMod p) * ((q - p - 2).factorial : ZMod p) := by
    have h1 : (∏ t ∈ Finset.Icc 1 (q - p - 1), ((p : ZMod p) + (t : ZMod p))) =
        ((q - p - 1).factorial : ZMod p) := by
      simpa using prod_Icc_mul_add_zmod p 1 (q - p - 1)
    have h2 : q - p - 1 = (q - p - 2) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ]
    have h3 : q - p - 2 + 1 = q - p - 1 := by omega
    rw [h3]
    push_cast
    rfl
  have hprod_s : (∏ s ∈ Finset.Icc 1 (p - 1), ((p : ZMod p) + (s : ZMod p))) =
      ((p - 1).factorial : ZMod p) := by
    simpa using prod_Icc_mul_add_zmod p 1 (p - 1)
  have hprod_r : (∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * (p : ZMod p) + (r : ZMod p))) =
      ((q - p - 2).factorial : ZMod p) := by
    simpa using prod_Icc_mul_add_zmod p 2 (q - p - 2)
  rw [hprod_t, hprod_s, hprod_r] at hzmod
  have hfac1_ne : ((p - 1).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  have hfac2_ne : ((q - p - 2).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  have hcommon_ne : ((p - 1).factorial : ZMod p) * ((q - p - 2).factorial : ZMod p) ≠ 0 :=
    mul_ne_zero hfac1_ne hfac2_ne
  have h2 : (q : ZMod p) * ((q - p - 1 : ℕ) : ZMod p) * (poleKernel p q : ZMod p) = 2 := by
    apply mul_right_cancel₀ hcommon_ne
    calc
      (q : ZMod p) * ((q - p - 1 : ℕ) : ZMod p) * (poleKernel p q : ZMod p) *
          (((p - 1).factorial : ZMod p) * ((q - p - 2).factorial : ZMod p))
          = (q : ZMod p) * (poleKernel p q : ZMod p) * ((p - 1).factorial : ZMod p) *
              (((q - p - 1 : ℕ) : ZMod p) * ((q - p - 2).factorial : ZMod p)) := by ring
      _ = 2 * (((p - 1).factorial : ZMod p) * ((q - p - 2).factorial : ZMod p)) := by
            rw [hzmod]; ring
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hq_mod : ((q : ZMod p) - (p : ZMod p)) = (q : ZMod p) := by
    rw [ZMod.natCast_self, sub_zero]
  have hqp1_mod : ((q - p - 1 : ℕ) : ZMod p) = (q : ZMod p) - (p : ZMod p) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hqp1_mod] at h2
  push_cast
  have hgoal : ((q : ZMod p) - (p : ZMod p)) * ((q : ZMod p) - (p : ZMod p) - 1) *
      (poleKernel p q : ZMod p) = 2 := by
    conv_lhs => lhs; lhs; rw [hq_mod]
    exact h2
  rw [hgoal, sub_self]

/-- **精确一阶整除（非 `p^2` 整除）**：`¬ (p ^ 2 ∣ Nat.choose (p + q - 2) (p - 1))`。 -/
theorem not_prime_sq_left_dvd_choose_glue {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    ¬ (p ^ 2 ∣ Nat.choose (p + q - 2) (p - 1)) := by
  intro hsq
  rw [choose_glue_eq_mul_poleKernel hp hq hp5 hpq hqp, sq] at hsq
  have hp_dvd_qk : p ∣ q * poleKernel p q := by
    rcases hsq with ⟨t, ht⟩
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    exact ⟨t, by linarith⟩
  have hnot_q : ¬ p ∣ q :=
    hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr (by omega))
  have hp_dvd_k : (p : ℤ) ∣ (poleKernel p q : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((hp.dvd_mul.mp hp_dvd_qk).resolve_left hnot_q)
  have hmod := dvd_poleKernel_mod_left hp hq hp5 hpq hqp
  have hdvd_term : (p : ℤ) ∣ ((q : ℤ) - (p : ℤ)) * ((q : ℤ) - (p : ℤ) - 1) *
      (poleKernel p q : ℤ) := dvd_mul_of_dvd_right hp_dvd_k _
  have hdvd2 : (p : ℤ) ∣ 2 := by
    have h := dvd_sub hdvd_term hmod
    have halg : ((q : ℤ) - (p : ℤ)) * ((q : ℤ) - (p : ℤ) - 1) * (poleKernel p q : ℤ) -
        (((q : ℤ) - (p : ℤ)) * ((q : ℤ) - (p : ℤ) - 1) * (poleKernel p q : ℤ) - 2) = 2 := by
      ring
    rwa [halg] at h
  have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd2)
  omega

/-- **精确一阶整除（非 `q^2` 整除）**：`¬ (q ^ 2 ∣ Nat.choose (p + q - 2) (p - 1))`。 -/
theorem not_prime_sq_right_dvd_choose_glue {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    ¬ (q ^ 2 ∣ Nat.choose (p + q - 2) (p - 1)) := by
  intro hsq
  rw [choose_glue_eq_mul_poleKernel hp hq hp5 hpq hqp, sq] at hsq
  have hq_dvd_pk : q ∣ p * poleKernel p q := by
    rcases hsq with ⟨t, ht⟩
    apply Nat.dvd_of_mul_dvd_mul_left hq.pos
    exact ⟨t, by linarith⟩
  have hnot_p : ¬ q ∣ p :=
    hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp).mpr (by omega))
  have hq_dvd_k : (q : ℤ) ∣ (poleKernel p q : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((hq.dvd_mul.mp hq_dvd_pk).resolve_left hnot_p)
  have hmod := dvd_poleKernel_mod_right hp hq hp5 hpq hqp
  have hdvd_term : (q : ℤ) ∣ (p : ℤ) * ((p : ℤ) - 1) * (poleKernel p q : ℤ) :=
    dvd_mul_of_dvd_right hq_dvd_k _
  have hdvd1 : (q : ℤ) ∣ 1 := by
    have h := dvd_sub hdvd_term hmod
    have halg : (p : ℤ) * ((p : ℤ) - 1) * (poleKernel p q : ℤ) -
        ((p : ℤ) * ((p : ℤ) - 1) * (poleKernel p q : ℤ) - 1) = 1 := by ring
    rwa [halg] at h
  exact not_prime_int_dvd_one hq hdvd1

/- ## 3. 跨周期 Kummer 同余与极点耦合项 `poleCoupling` 的双模互反残数 -/

/-- 当素数 `p` 满足 `¬ (p - 1) ∣ 2 * k`（且 `k ≥ 1`）时，由 `Bernoulli.vonStaudt_clausen` 知 `B_{2k}` 是 `p`-局部整的。 -/
theorem isLocalInt_bernoulli_of_not_pred_dvd {p k : ℕ} (hp : p.Prime)
    (hnot_dvd : ¬ (p - 1) ∣ 2 * k) :
    IsLocalInt p (bernoulli (2 * k)) := by
  rcases Bernoulli.vonStaudt_clausen k with ⟨z, hz⟩
  have heq : bernoulli (2 * k) = (z : ℚ) -
      ∑ r ∈ (Finset.range (2 * k + 2)).filter (fun r => r.Prime ∧ (r - 1) ∣ 2 * k),
        (1 : ℚ) / (r : ℚ) := by
    linarith
  rw [heq]
  apply isLocalInt_sub hp (isLocalInt_intCast hp z)
  apply isLocalInt_sum hp
  intro r hr
  simp only [Finset.mem_filter] at hr
  rcases hr with ⟨_, hr_prime, hr_dvd⟩
  have hr_ne_p : r ≠ p := fun heq_p => hnot_dvd (heq_p ▸ hr_dvd)
  have hnot_p_r : ¬ (p : ℤ) ∣ (r : ℤ) := by
    exact_mod_cast (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hr_prime).mpr hr_ne_p.symm))
  exact isLocalInt_of_eq_div hp hnot_p_r (a := 1) (b := (r : ℤ)) (by simp)

/-- 对满足 `5 ≤ p < q < 2p - 1` 的素数对，`bernoulli (q - 1)` 是 `p`-局部整的。 -/
theorem isLocalInt_left_bernoulli_right_pred {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    IsLocalInt p (bernoulli (q - 1)) := by
  have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
  let k := (q - 1) / 2
  have h2k : q - 1 = 2 * k := by
    rcases hodd_q with ⟨s, hs⟩
    omega
  rw [h2k]
  apply isLocalInt_bernoulli_of_not_pred_dvd hp
  rw [← h2k]
  rintro ⟨c, hc⟩
  have hc_not0 : c ≠ 0 := by intro h0; simp [h0] at hc; omega
  have hc_not1 : c ≠ 1 := by intro h1; simp [h1] at hc; omega
  have hc_ge2 : 2 ≤ c := by omega
  have hge : 2 * (p - 1) ≤ q - 1 := by nlinarith
  omega

/-- Euler 二次卷积在粘合指标 `2n = p + q - 2` 处的唯一双极点耦合单项式：
`T_pole(p, q) = 2 * Nat.choose (p + q - 2) (p - 1) * B_{p-1} * B_{q-1}`。 -/
def poleCoupling (p q : ℕ) : ℚ :=
  2 * (Nat.choose (p + q - 2) (p - 1) : ℚ) * bernoulli (p - 1) * bernoulli (q - 1)

theorem poleCoupling_eq_kernel_form {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    poleCoupling p q =
      2 * (poleKernel p q : ℚ) * ((p : ℚ) * bernoulli (p - 1)) *
        ((q : ℚ) * bernoulli (q - 1)) := by
  unfold poleCoupling
  rw [choose_glue_eq_mul_poleKernel hp hq hp5 hpq hqp]
  push_cast
  ring

/-- `p * B_{p-1}` 是 `p`-局部整的，且模 `p` 同余于 `-1`。 -/
theorem isLocalZeroMod_mul_bernoulli_pred_add_one {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    IsLocalZeroMod r ((r : ℚ) * bernoulli (r - 1) + 1) := by
  have h := isLocalZeroMod_neg (isLocalZeroMod_neg_mul_bernoulli_sub_one hr hr3)
  have halg : -(-(r : ℚ) * bernoulli (r - 1) - 1) = (r : ℚ) * bernoulli (r - 1) + 1 := by
    ring
  rwa [halg] at h

theorem isLocalInt_mul_bernoulli_pred {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    IsLocalInt r ((r : ℚ) * bernoulli (r - 1)) := by
  have h := (isLocalZeroMod_mul_bernoulli_pred_add_one hr hr3).1
  have hsub := isLocalInt_sub hr h (isLocalInt_intCast hr 1)
  have halg : ((r : ℚ) * bernoulli (r - 1) + 1) - ((1 : ℤ) : ℚ) =
      (r : ℚ) * bernoulli (r - 1) := by push_cast; ring
  rwa [halg] at hsub

/-- **定理 3.1(2a)（极点耦合项的双素数局部整性）**：`poleCoupling p q` 同时为 `p`-局部整与 `q`-局部整。 -/
theorem isLocalInt_left_poleCoupling {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    IsLocalInt p (poleCoupling p q) := by
  rw [poleCoupling_eq_kernel_form hp hq hp5 hpq hqp]
  have h1 : IsLocalInt p (2 * (poleKernel p q : ℚ)) := by
    simpa using isLocalInt_intCast hp (2 * (poleKernel p q : ℤ))
  have h2 : IsLocalInt p ((p : ℚ) * bernoulli (p - 1)) :=
    isLocalInt_mul_bernoulli_pred hp (by omega)
  have h3 : IsLocalInt p ((q : ℚ) * bernoulli (q - 1)) :=
    isLocalInt_mul hp (by simpa using isLocalInt_intCast hp (q : ℤ))
      (isLocalInt_left_bernoulli_right_pred hp hq hp5 hpq hqp)
  exact isLocalInt_mul hp (isLocalInt_mul hp h1 h2) h3

theorem isLocalInt_right_poleCoupling {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    IsLocalInt q (poleCoupling p q) := by
  rw [poleCoupling_eq_kernel_form hp hq hp5 hpq hqp]
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hp_even : ∃ m : ℕ, 1 ≤ m ∧ 2 * m = p - 1 ∧ 2 * m < q - 1 := by
    rcases hodd_p with ⟨s, hs⟩
    exact ⟨s, by omega, by omega, by omega⟩
  rcases hp_even with ⟨m, hm1, h2m, hlt⟩
  have hBp_q : IsLocalInt q (bernoulli (p - 1)) := by
    rw [← h2m]
    exact isLocalInt_bernoulli_of_lt hq hm1 hlt
  have h1 : IsLocalInt q (2 * (poleKernel p q : ℚ)) := by
    simpa using isLocalInt_intCast hq (2 * (poleKernel p q : ℤ))
  have h2 : IsLocalInt q ((p : ℚ) * bernoulli (p - 1)) :=
    isLocalInt_mul hq (by simpa using isLocalInt_intCast hq (p : ℤ)) hBp_q
  have h3 : IsLocalInt q ((q : ℚ) * bernoulli (q - 1)) :=
    isLocalInt_mul_bernoulli_pred hq (by omega)
  exact isLocalInt_mul hq (isLocalInt_mul hq h1 h2) h3

/-- 对任意素数 `p` 和任意 `k : ℕ`，`(p : ℚ) * bernoulli (2 * k)` 恒为 `p`-局部整（von Staudt–Clausen 极点至多一阶）。 -/
theorem isLocalInt_mul_bernoulli_even {p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsLocalInt p ((p : ℚ) * bernoulli (2 * k)) := by
  rcases Bernoulli.vonStaudt_clausen k with ⟨z, hz⟩
  have heq : (p : ℚ) * bernoulli (2 * k) = ((p : ℤ) * z : ℚ) -
      ∑ r ∈ (Finset.range (2 * k + 2)).filter (fun r => r.Prime ∧ (r - 1) ∣ 2 * k),
        (p : ℚ) / (r : ℚ) := by
    have hmul := congrArg ((p : ℚ) * ·) hz
    simp only [mul_add, Finset.mul_sum] at hmul
    have hsum_eq : ∑ x ∈ (Finset.range (2 * k + 2)).filter (fun r => r.Prime ∧ (r - 1) ∣ 2 * k),
        (p : ℚ) * (1 / (x : ℚ)) =
        ∑ x ∈ (Finset.range (2 * k + 2)).filter (fun r => r.Prime ∧ (r - 1) ∣ 2 * k),
        (p : ℚ) / (x : ℚ) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hsum_eq] at hmul
    push_cast
    linarith
  rw [heq]
  apply isLocalInt_sub hp (by simpa using isLocalInt_intCast hp ((p : ℤ) * z))
  apply isLocalInt_sum hp
  intro r hr
  simp only [Finset.mem_filter] at hr
  rcases hr with ⟨_, hr_prime, _⟩
  by_cases hrp : r = p
  · subst hrp
    have hp_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_prime.ne_zero
    rw [div_self hp_ne]
    simpa using isLocalInt_intCast hr_prime 1
  · have hnot_p_r : ¬ (p : ℤ) ∣ (r : ℤ) := by
      exact_mod_cast (hp.coprime_iff_not_dvd.mp
        ((Nat.coprime_primes hp hr_prime).mpr (fun hpr => hrp hpr.symm)))
    exact isLocalInt_of_eq_div hp (a := (p : ℤ)) (b := (r : ℤ)) hnot_p_r (by push_cast; rfl)

/-- 当 `p + 2 ≤ q < 2 * p - 1` 时，次级边界二项式系数 `Nat.choose (p + q - 2) (q - p)` 被 `p` 整除。 -/
theorem prime_left_dvd_choose_sub {p q : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpq2 : p + 2 ≤ q) (hqp : q < 2 * p - 1) :
    p ∣ Nat.choose (p + q - 2) (q - p) := by
  have hle : q - p ≤ p + q - 2 := by omega
  have hsub : (p + q - 2) - (q - p) = 2 * p - 2 := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hchoose
  have hfac_tot : (p + q - 2).factorial =
      (2 * p - 1).factorial * (2 * p) * ∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r) := by
    have hadd : 2 * p + (q - p - 2) = p + q - 2 := by omega
    simpa [hadd] using factorial_add_eq_mul_prod (a := 2 * p) (by omega) (q - p - 2)
  have hfac_2p1 : (2 * p - 1).factorial = (2 * p - 1) * (2 * p - 2).factorial := by
    have h1 : 2 * p - 1 = (2 * p - 2) + 1 := by omega
    rw [h1, Nat.factorial_succ]
  rw [hfac_2p1] at hfac_tot
  rw [hfac_tot] at hchoose
  have hcancel : Nat.choose (p + q - 2) (q - p) * (q - p).factorial =
      (2 * p - 1) * (2 * p) * ∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (2 * p - 2))
    calc
      Nat.choose (p + q - 2) (q - p) * (q - p).factorial * (2 * p - 2).factorial
          = (2 * p - 1) * (2 * p - 2).factorial * (2 * p) *
              ∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r) := hchoose
      _ = ((2 * p - 1) * (2 * p) * ∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r)) *
              (2 * p - 2).factorial := by ring
  have hdvd_mul : p ∣ Nat.choose (p + q - 2) (q - p) * (q - p).factorial := by
    refine ⟨2 * (2 * p - 1) * ∏ r ∈ Finset.Icc 1 (q - p - 2), (2 * p + r), ?_⟩
    linarith
  have hnot_fac : ¬ p ∣ (q - p).factorial := by
    rw [hp.dvd_factorial]
    omega
  exact (hp.dvd_mul.mp hdvd_mul).resolve_right hnot_fac

/-- Euler 二次卷积式 (3.2) 中除极点对 `{p - 1, q - 1}` 外的一切非极点项均同时 `p`-局部整与 `q`-局部整。 -/
theorem isLocalInt_nonpole_euler_summand {p q j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ p + q - 4)
    (hne_p : 2 * j ≠ p - 1) (hne_q : 2 * j ≠ q - 1) :
    IsLocalInt p ((Nat.choose (p + q - 2) (2 * j) : ℚ) *
        bernoulli (2 * j) * bernoulli (p + q - 2 - 2 * j)) ∧
      IsLocalInt q ((Nat.choose (p + q - 2) (2 * j) : ℚ) *
        bernoulli (2 * j) * bernoulli (p + q - 2 - 2 * j)) := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
  have hne_sub_p : p + q - 2 - 2 * j ≠ p - 1 := by omega
  have hne_sub_q : p + q - 2 - 2 * j ≠ q - 1 := by omega
  have hsub_pos : 2 ≤ p + q - 2 - 2 * j := by omega
  obtain ⟨j', h2j'⟩ : ∃ j' : ℕ, p + q - 2 - 2 * j = 2 * j' := by
    rcases hodd_p with ⟨a, ha⟩
    rcases hodd_q with ⟨b, hb⟩
    exact ⟨a + b - j, by omega⟩
  have hnot_q1 : ¬ (q - 1) ∣ 2 * j := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
    have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact hne_q hc
    have hc_ge2 : 2 ≤ c := by omega
    have hmul : (q - 1) * 2 ≤ (q - 1) * c := Nat.mul_le_mul_left (q - 1) hc_ge2
    rw [← hc] at hmul
    omega
  have hnot_q2 : ¬ (q - 1) ∣ 2 * j' := by
    rw [← h2j']
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
    have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact hne_sub_q hc
    have hc_ge2 : 2 ≤ c := by omega
    have hmul : (q - 1) * 2 ≤ (q - 1) * c := Nat.mul_le_mul_left (q - 1) hc_ge2
    rw [← hc] at hmul
    omega
  have hchoose_p : IsLocalInt p (Nat.choose (p + q - 2) (2 * j) : ℚ) := by
    simpa only [Int.cast_natCast] using
      isLocalInt_intCast hp (Nat.choose (p + q - 2) (2 * j) : ℤ)
  have hchoose_q : IsLocalInt q (Nat.choose (p + q - 2) (2 * j) : ℚ) := by
    simpa only [Int.cast_natCast] using
      isLocalInt_intCast hq (Nat.choose (p + q - 2) (2 * j) : ℤ)
  refine ⟨?_, ?_⟩
  · -- 对模 p：区分 2j = 2(p-1)、2j' = 2(p-1)（二项式系数贡献因子 p 抵消一阶极点）与一般无极点情形
    by_cases hcase1 : 2 * j = 2 * (p - 1)
    · have hpq2 : p + 2 ≤ q := by omega
      have hsub_eq : p + q - 2 - 2 * j = q - p := by omega
      have hsymm : Nat.choose (p + q - 2) (2 * j) = Nat.choose (p + q - 2) (q - p) := by
        rw [← hsub_eq]
        exact (Nat.choose_symm (by omega)).symm
      rcases prime_left_dvd_choose_sub hp hp5 hpq2 hqp with ⟨u, hu⟩
      rw [← hsymm] at hu
      have hnot_p2 : ¬ (p - 1) ∣ 2 * j' := by
        rw [← h2j']
        rintro ⟨c, hc⟩
        have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
        have hc_ge1 : 1 ≤ c := by omega
        have hmul : (p - 1) * 1 ≤ (p - 1) * c := Nat.mul_le_mul_left (p - 1) hc_ge1
        rw [← hc] at hmul
        omega
      have hrew : (Nat.choose (p + q - 2) (2 * j) : ℚ) *
          bernoulli (2 * j) * bernoulli (p + q - 2 - 2 * j) =
          (u : ℚ) * ((p : ℚ) * bernoulli (2 * j)) * bernoulli (2 * j') := by
        rw [hu, h2j']
        push_cast
        ring
      rw [hrew]
      have hu_int : IsLocalInt p (u : ℚ) := by
        simpa only [Int.cast_natCast] using isLocalInt_intCast hp (u : ℤ)
      exact isLocalInt_mul hp
        (isLocalInt_mul hp hu_int (isLocalInt_mul_bernoulli_even hp j))
        (isLocalInt_bernoulli_of_not_pred_dvd hp hnot_p2)
    · by_cases hcase2 : 2 * j' = 2 * (p - 1)
      · have hpq2 : p + 2 ≤ q := by omega
        have h2j_eq : 2 * j = q - p := by omega
        rcases prime_left_dvd_choose_sub hp hp5 hpq2 hqp with ⟨u, hu⟩
        rw [← h2j_eq] at hu
        have hnot_p1 : ¬ (p - 1) ∣ 2 * j := by
          rintro ⟨c, hc⟩
          have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
          have hc_ge1 : 1 ≤ c := by omega
          have hmul : (p - 1) * 1 ≤ (p - 1) * c := Nat.mul_le_mul_left (p - 1) hc_ge1
          rw [← hc] at hmul
          omega
        have hrew : (Nat.choose (p + q - 2) (2 * j) : ℚ) *
            bernoulli (2 * j) * bernoulli (p + q - 2 - 2 * j) =
            (u : ℚ) * bernoulli (2 * j) * ((p : ℚ) * bernoulli (2 * j')) := by
          rw [hu, h2j']
          push_cast
          ring
        rw [hrew]
        have hu_int : IsLocalInt p (u : ℚ) := by
          simpa only [Int.cast_natCast] using isLocalInt_intCast hp (u : ℤ)
        exact isLocalInt_mul hp
          (isLocalInt_mul hp hu_int (isLocalInt_bernoulli_of_not_pred_dvd hp hnot_p1))
          (isLocalInt_mul_bernoulli_even hp j')
      · have hnot_p1 : ¬ (p - 1) ∣ 2 * j := by
          rintro ⟨c, hc⟩
          have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
          have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact hne_p hc
          have hc2 : c ≠ 2 := by rintro rfl; exact hcase1 (by linarith)
          have hc_ge3 : 3 ≤ c := by omega
          have hmul : (p - 1) * 3 ≤ (p - 1) * c := Nat.mul_le_mul_left (p - 1) hc_ge3
          rw [← hc] at hmul
          omega
        have hnot_p2 : ¬ (p - 1) ∣ 2 * j' := by
          rintro ⟨c, hc⟩
          have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
          have hc1 : c ≠ 1 := by rintro rfl; simp at hc; omega
          have hc2 : c ≠ 2 := by rintro rfl; exact hcase2 (by linarith)
          have hc_ge3 : 3 ≤ c := by omega
          have hmul : (p - 1) * 3 ≤ (p - 1) * c := Nat.mul_le_mul_left (p - 1) hc_ge3
          rw [← hc] at hmul
          omega
        rw [h2j']
        exact isLocalInt_mul hp
          (isLocalInt_mul hp hchoose_p (isLocalInt_bernoulli_of_not_pred_dvd hp hnot_p1))
          (isLocalInt_bernoulli_of_not_pred_dvd hp hnot_p2)
  · rw [h2j']
    exact isLocalInt_mul hq
      (isLocalInt_mul hq hchoose_q
        (isLocalInt_bernoulli_of_not_pred_dvd hq hnot_q1))
      (isLocalInt_bernoulli_of_not_pred_dvd hq hnot_q2)

/-- **定理 3.1(2b) 式 (3.3) 右式（`poleCoupling` 模 `q` 精确同余 — 线性消分母形式）**：
`IsLocalZeroMod q (((p : ℚ) - 1) * poleCoupling p q - (-2 * bernoulli (p - 1)))`。 -/
theorem isLocalZeroMod_right_poleCoupling_sub {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    IsLocalZeroMod q
      (((p : ℚ) - 1) * poleCoupling p q - (-2 * bernoulli (p - 1))) := by
  rw [poleCoupling_eq_kernel_form hp hq hp5 hpq hqp]
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hBp_q : IsLocalInt q (bernoulli (p - 1)) := by
    rcases hodd_p with ⟨m, hm⟩
    have h2m : p - 1 = 2 * m := by omega
    rw [h2m]
    exact isLocalInt_bernoulli_of_lt hq (by omega) (by omega)
  have hK_zero : IsLocalZeroMod q
      ((p : ℚ) * ((p : ℚ) - 1) * (poleKernel p q : ℚ) - 1) := by
    apply isLocalZeroMod_of_eq_div hq
      (a := (p : ℤ) * ((p : ℤ) - 1) * (poleKernel p q : ℤ) - 1) (b := 1)
    · exact not_prime_int_dvd_one hq
    · exact dvd_poleKernel_mod_right hp hq hp5 hpq hqp
    · push_cast
      ring
  have hqB_zero : IsLocalZeroMod q ((q : ℚ) * bernoulli (q - 1) + 1) :=
    isLocalZeroMod_mul_bernoulli_pred_add_one hq (by omega)
  have hqB_int : IsLocalInt q ((q : ℚ) * bernoulli (q - 1)) :=
    isLocalInt_mul_bernoulli_pred hq (by omega)
  -- 代数恒等分解为两个模 q 为零的局部整项之和
  have halg : ((p : ℚ) - 1) * (2 * (poleKernel p q : ℚ) * ((p : ℚ) * bernoulli (p - 1)) *
        ((q : ℚ) * bernoulli (q - 1))) - (-2 * bernoulli (p - 1)) =
      (2 * bernoulli (p - 1) * ((q : ℚ) * bernoulli (q - 1))) *
        ((p : ℚ) * ((p : ℚ) - 1) * (poleKernel p q : ℚ) - 1) +
      (2 * bernoulli (p - 1)) * ((q : ℚ) * bernoulli (q - 1) + 1) := by
    ring
  rw [halg]
  have h2Bp : IsLocalInt q (2 * bernoulli (p - 1)) :=
    isLocalInt_mul hq (isLocalInt_intCast hq 2) hBp_q
  exact isLocalZeroMod_add hq
    (isLocalZeroMod_mul_left hq (isLocalInt_mul hq h2Bp hqB_int) hK_zero)
    (isLocalZeroMod_mul_left hq h2Bp hqB_zero)

/-- **定理 3.1(2b') 式 (3.3) 右式（`poleCoupling` 模 `q` 精确同余 — 原商形式）**：
`IsLocalZeroMod q (poleCoupling p q - (-2 * bernoulli (p - 1) / ((p : ℚ) - 1)))`。 -/
theorem isLocalZeroMod_right_poleCoupling_quot {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    IsLocalZeroMod q
      (poleCoupling p q - (-2 * bernoulli (p - 1) / ((p : ℚ) - 1))) := by
  have hlin := isLocalZeroMod_right_poleCoupling_sub hp hq hp5 hpq hqp
  have hnot_pm1 : ¬ (q : ℤ) ∣ ((p : ℤ) - 1) := by
    intro hdvd
    have hnat : q ∣ p - 1 := Int.natCast_dvd_natCast.mp (by
      have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub (by omega)
      rwa [this])
    have : q ≤ p - 1 := Nat.le_of_dvd (by omega) hnat
    omega
  have hinv : IsLocalInt q (1 / ((p : ℚ) - 1)) :=
    isLocalInt_of_eq_div hq (a := 1) (b := (p : ℤ) - 1) hnot_pm1 (by push_cast; rfl)
  have hprod := isLocalZeroMod_mul_right hq hlin hinv
  have hpm1_ne : ((p : ℚ) - 1) ≠ 0 := by
    have : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
    linarith
  have halg : (((p : ℚ) - 1) * poleCoupling p q - (-2 * bernoulli (p - 1))) *
      (1 / ((p : ℚ) - 1)) =
      poleCoupling p q - (-2 * bernoulli (p - 1) / ((p : ℚ) - 1)) := by
    field_simp [hpm1_ne]
  rwa [halg] at hprod

/-- 乘以 `(p : ℚ)` 后的模 `q` 同余变体。 -/
theorem isLocalZeroMod_right_mul_p_poleCoupling {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    IsLocalZeroMod q
      ((p : ℚ) * ((p : ℚ) - 1) * poleCoupling p q - (-2 * (p : ℚ) * bernoulli (p - 1))) := by
  have hlin := isLocalZeroMod_right_poleCoupling_sub hp hq hp5 hpq hqp
  have hp_int : IsLocalInt q (p : ℚ) := by simpa using isLocalInt_intCast hq (p : ℤ)
  have hprod := isLocalZeroMod_mul_left hq hp_int hlin
  have halg : (p : ℚ) * (((p : ℚ) - 1) * poleCoupling p q - (-2 * bernoulli (p - 1))) =
      (p : ℚ) * ((p : ℚ) - 1) * poleCoupling p q - (-2 * (p : ℚ) * bernoulli (p - 1)) := by
    ring
  rwa [halg] at hprod

/-- **定理 3.1(2c)（`poleCoupling` 模 `p` 直接关于 `B_{q-1}` 的精确同余）**：
`IsLocalZeroMod p (((q : ℚ) - p - 1) * poleCoupling p q - (-4 * bernoulli (q - 1)))`。 -/
theorem isLocalZeroMod_left_poleCoupling_bernoulli_right {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    IsLocalZeroMod p
      (((q : ℚ) - (p : ℚ) - 1) * poleCoupling p q - (-4 * bernoulli (q - 1))) := by
  rw [poleCoupling_eq_kernel_form hp hq hp5 hpq hqp]
  have hBq_p : IsLocalInt p (bernoulli (q - 1)) :=
    isLocalInt_left_bernoulli_right_pred hp hq hp5 hpq hqp
  have hK_zero : IsLocalZeroMod p
      (((q : ℚ) - (p : ℚ)) * ((q : ℚ) - (p : ℚ) - 1) * (poleKernel p q : ℚ) - 2) := by
    apply isLocalZeroMod_of_eq_div hp
      (a := ((q : ℤ) - (p : ℤ)) * ((q : ℤ) - (p : ℤ) - 1) * (poleKernel p q : ℤ) - 2) (b := 1)
    · exact not_prime_int_dvd_one hp
    · exact dvd_poleKernel_mod_left hp hq hp5 hpq hqp
    · push_cast
      ring
  have hpB_zero : IsLocalZeroMod p ((p : ℚ) * bernoulli (p - 1) + 1) :=
    isLocalZeroMod_mul_bernoulli_pred_add_one hp (by omega)
  have hpB_int : IsLocalInt p ((p : ℚ) * bernoulli (p - 1)) :=
    isLocalInt_mul_bernoulli_pred hp (by omega)
  have hp_zero : IsLocalZeroMod p (p : ℚ) :=
    isLocalZeroMod_of_eq_div hp (a := (p : ℤ)) (b := 1)
      (not_prime_int_dvd_one hp) (dvd_refl _) (by simp)
  -- 先证 (q - p) * (q - p - 1) * poleCoupling - (-4 * (q - p) * B_{q-1}) 模 p 为 0，再消去可逆因子 (q - p)
  have hscaled : IsLocalZeroMod p
      (((q : ℚ) - (p : ℚ)) *
        (((q : ℚ) - (p : ℚ) - 1) *
          (2 * (poleKernel p q : ℚ) * ((p : ℚ) * bernoulli (p - 1)) *
            ((q : ℚ) * bernoulli (q - 1))) - (-4 * bernoulli (q - 1)))) := by
    have halg : ((q : ℚ) - (p : ℚ)) *
        (((q : ℚ) - (p : ℚ) - 1) *
          (2 * (poleKernel p q : ℚ) * ((p : ℚ) * bernoulli (p - 1)) *
            ((q : ℚ) * bernoulli (q - 1))) - (-4 * bernoulli (q - 1))) =
        (2 * ((q : ℚ) - (p : ℚ)) * ((q : ℚ) - (p : ℚ) - 1) * (poleKernel p q : ℚ) *
          ((p : ℚ) * bernoulli (p - 1)) * bernoulli (q - 1)) * (p : ℚ) +
        (2 * ((q : ℚ) - (p : ℚ)) * ((p : ℚ) * bernoulli (p - 1)) * bernoulli (q - 1)) *
          (((q : ℚ) - (p : ℚ)) * ((q : ℚ) - (p : ℚ) - 1) * (poleKernel p q : ℚ) - 2) +
        (4 * ((q : ℚ) - (p : ℚ)) * bernoulli (q - 1)) *
          ((p : ℚ) * bernoulli (p - 1) + 1) := by
      ring
    rw [halg]
    have hqp_int : IsLocalInt p ((q : ℚ) - (p : ℚ)) := by
      simpa using isLocalInt_intCast hp ((q : ℤ) - (p : ℤ))
    have hqp1_int : IsLocalInt p ((q : ℚ) - (p : ℚ) - 1) := by
      simpa using isLocalInt_intCast hp ((q : ℤ) - (p : ℤ) - 1)
    have hK_int : IsLocalInt p (poleKernel p q : ℚ) := by
      simpa using isLocalInt_intCast hp (poleKernel p q : ℤ)
    have hc1 : IsLocalInt p
        (2 * ((q : ℚ) - (p : ℚ)) * ((q : ℚ) - (p : ℚ) - 1) * (poleKernel p q : ℚ) *
          ((p : ℚ) * bernoulli (p - 1)) * bernoulli (q - 1)) :=
      isLocalInt_mul hp
        (isLocalInt_mul hp
          (isLocalInt_mul hp
            (isLocalInt_mul hp
              (isLocalInt_mul hp (isLocalInt_intCast hp 2) hqp_int) hqp1_int) hK_int) hpB_int) hBq_p
    have hc2 : IsLocalInt p
        (2 * ((q : ℚ) - (p : ℚ)) * ((p : ℚ) * bernoulli (p - 1)) * bernoulli (q - 1)) :=
      isLocalInt_mul hp
        (isLocalInt_mul hp (isLocalInt_mul hp (isLocalInt_intCast hp 2) hqp_int) hpB_int) hBq_p
    have hc3 : IsLocalInt p (4 * ((q : ℚ) - (p : ℚ)) * bernoulli (q - 1)) :=
      isLocalInt_mul hp (isLocalInt_mul hp (isLocalInt_intCast hp 4) hqp_int) hBq_p
    exact isLocalZeroMod_add hp
      (isLocalZeroMod_add hp
        (isLocalZeroMod_mul_left hp hc1 hp_zero)
        (isLocalZeroMod_mul_left hp hc2 hK_zero))
      (isLocalZeroMod_mul_left hp hc3 hpB_zero)
  have hnot_qp : ¬ (p : ℤ) ∣ ((q : ℤ) - (p : ℤ)) := by
    intro hdvd
    have hnat : p ∣ q - p := Int.natCast_dvd_natCast.mp (by
      have : ((q - p : ℕ) : ℤ) = (q : ℤ) - (p : ℤ) := Nat.cast_sub (by omega)
      rwa [this])
    have : p ≤ q - p := Nat.le_of_dvd (by omega) hnat
    omega
  have hinv_qp : IsLocalInt p (1 / ((q : ℚ) - (p : ℚ))) :=
    isLocalInt_of_eq_div hp (a := 1) (b := (q : ℤ) - (p : ℤ)) hnot_qp (by push_cast; rfl)
  have hprod := isLocalZeroMod_mul_left hp hinv_qp hscaled
  have hqp_ne : ((q : ℚ) - (p : ℚ)) ≠ 0 := by
    have : (p : ℚ) < (q : ℚ) := by exact_mod_cast hpq
    linarith
  have halg_cancel : (1 / ((q : ℚ) - (p : ℚ))) *
      (((q : ℚ) - (p : ℚ)) *
        (((q : ℚ) - (p : ℚ) - 1) *
          (2 * (poleKernel p q : ℚ) * ((p : ℚ) * bernoulli (p - 1)) *
            ((q : ℚ) * bernoulli (q - 1))) - (-4 * bernoulli (q - 1)))) =
      ((q : ℚ) - (p : ℚ) - 1) *
        (2 * (poleKernel p q : ℚ) * ((p : ℚ) * bernoulli (p - 1)) *
          ((q : ℚ) * bernoulli (q - 1))) - (-4 * bernoulli (q - 1)) := by
    field_simp [hqp_ne]
  rwa [halg_cancel] at hprod

/-- 乘以 `(q - p : ℚ)` 后的模 `p` 同余变体。 -/
theorem isLocalZeroMod_left_mul_qp_poleCoupling {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    IsLocalZeroMod p
      (((q : ℚ) - (p : ℚ)) * ((q : ℚ) - (p : ℚ) - 1) * poleCoupling p q -
        (-4 * ((q : ℚ) - (p : ℚ)) * bernoulli (q - 1))) := by
  have hlin := isLocalZeroMod_left_poleCoupling_bernoulli_right hp hq hp5 hpq hqp
  have hqp_int : IsLocalInt p ((q : ℚ) - (p : ℚ)) := by
    simpa using isLocalInt_intCast hp ((q : ℤ) - (p : ℤ))
  have hprod := isLocalZeroMod_mul_left hp hqp_int hlin
  have halg : ((q : ℚ) - (p : ℚ)) *
      (((q : ℚ) - (p : ℚ) - 1) * poleCoupling p q - (-4 * bernoulli (q - 1))) =
      ((q : ℚ) - (p : ℚ)) * ((q : ℚ) - (p : ℚ) - 1) * poleCoupling p q -
        (-4 * ((q : ℚ) - (p : ℚ)) * bernoulli (q - 1)) := by
    ring
  rwa [halg] at hprod

/-- **跨周期一阶射流幂矩引理（`2k = q - 1` 窗口）**：
对满足 `5 ≤ p < q < 2p - 1` 的素数对，基本块 `[1, p]` 上的 `(q - 1)` 阶射流矩同样精确编码 `B_{q-1} / (q - 1)`。 -/
theorem isLocalZeroMod_fermatJet_moment_right_pred {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    IsLocalZeroMod p
      ((∑ a ∈ Finset.Icc (1 : ℤ) (p : ℤ),
          ((a ^ (q - 2) * fermatJet p a : ℤ) : ℚ)) -
        bernoulli (q - 1) / ((q : ℚ) - 1)) := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
  let k : ℕ := (q - 1) / 2
  have hk1 : 1 ≤ k := by omega
  have h2k : 2 * k = q - 1 := by
    rcases hodd_q with ⟨s, hs⟩
    omega
  let δ : ℕ := (q - p) / 2
  have hδ1 : 1 ≤ δ := by
    rcases hodd_p with ⟨a, ha⟩
    rcases hodd_q with ⟨b, hb⟩
    omega
  have h2δ : 2 * δ = q - p := by
    rcases hodd_p with ⟨a, ha⟩
    rcases hodd_q with ⟨b, hb⟩
    omega
  have h2δ_le : 2 * δ ≤ p - 3 := by omega
  let I := Finset.Icc (1 : ℤ) (p : ℤ)
  let M : ℤ := ∑ a ∈ I, a ^ (2 * k - 1) * fermatJet p a
  -- 1. 基本块逐点模 p^2 射流展开求和
  have hsum_jet : (p : ℤ) ^ 2 ∣
      ((∑ a ∈ I, a ^ (2 * k)) - (∑ a ∈ I, a ^ (2 * k * p)) - 2 * (k : ℤ) * (p : ℤ) * M) := by
    have hrew : (∑ a ∈ I, a ^ (2 * k)) - (∑ a ∈ I, a ^ (2 * k * p)) -
        2 * (k : ℤ) * (p : ℤ) * M =
        ∑ a ∈ I, (a ^ (2 * k) - a ^ (2 * k * p) -
          2 * (k : ℤ) * (p : ℤ) * a ^ (2 * k - 1) * fermatJet p a) := by
      simp only [M, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hrew]
    apply Finset.dvd_sum
    intro a _
    exact sq_dvd_even_pow_sub_pow_two_mul_prime_sub_jet hp a hk1
  -- 2. 模 p^2 Teichmüller 2kp 次幂和消失（利用 g^(2k) = g^(2δ + (p-1)) = g^(2δ) ≠ 1 in ZMod p）
  have hteich : (p : ℤ) ^ 2 ∣ ∑ a ∈ I, a ^ (2 * k * p) := by
    have : Fact p.Prime := ⟨hp⟩
    have hI_eq : ∑ a ∈ I, a ^ (2 * k * p) = ∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k * p) := by
      have h0 := sum_Icc_block_eq_sum_Ico p 0 (fun a => a ^ (2 * k * p))
      simpa [I] using h0
    rw [hI_eq]
    have hsplit : Finset.Ico 1 (p + 1) = insert p (Finset.Ico 1 p) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    apply dvd_add
    · exact pow_dvd_pow (p : ℤ) (by nlinarith)
    · obtain ⟨g, hg1, hgp, hg_pow_δ⟩ := exists_unit_pow_two_mul_ne_one hp hp5 hδ1 h2δ_le
      have hg_zmod_ne : (g : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff g p).mp h0)
        omega
      have hg_pow_k : (g : ZMod p) ^ (2 * k) ≠ 1 := by
        have hk_decomp : 2 * k = 2 * δ + (p - 1) := by omega
        rw [hk_decomp, pow_add, ZMod.pow_card_sub_one_eq_one hg_zmod_ne, mul_one]
        exact hg_pow_δ
      let S : ℤ := ∑ r ∈ Finset.Ico 1 p, (r : ℤ) ^ (2 * k * p)
      have hbij : ∑ r ∈ Finset.Ico 1 p, (((g * r) % p : ℕ) : ℤ) ^ (2 * k * p) = S := by
        refine Finset.sum_nbij'
          (fun r => (g * r) % p)
          (fun s => (((g : ZMod p)⁻¹ * (s : ZMod p)).val))
          ?_ ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_Ico] at hr ⊢
          refine ⟨?_, Nat.mod_lt _ hp.pos⟩
          have hr_ne : (r : ZMod p) ≠ 0 := fun h0 => by
            have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r p).mp h0); omega
          have hmod_ne : (g * r) % p ≠ 0 := fun hm0 =>
            (mul_ne_zero hg_zmod_ne hr_ne) (by
              have : ((g * r : ℕ) : ZMod p) = 0 :=
                (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hm0)
              simpa [Nat.cast_mul] using this)
          omega
        · intro s hs
          rw [Finset.mem_Ico] at hs ⊢
          refine ⟨?_, ZMod.val_lt _⟩
          have hs_ne : (s : ZMod p) ≠ 0 := fun h0 => by
            have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff s p).mp h0); omega
          have hval_ne : ((g : ZMod p)⁻¹ * (s : ZMod p)).val ≠ 0 :=
            (ZMod.val_ne_zero _).mpr (mul_ne_zero (inv_ne_zero hg_zmod_ne) hs_ne)
          omega
        · intro r hr
          rw [Finset.mem_Ico] at hr
          have hc : (((g * r) % p : ℕ) : ZMod p) = (g : ZMod p) * (r : ZMod p) := by
            rw [ZMod.natCast_mod (g * r) p, Nat.cast_mul]
          rw [hc, inv_mul_cancel_left₀ hg_zmod_ne]
          exact ZMod.val_cast_of_lt hr.2
        · intro s hs
          rw [Finset.mem_Ico] at hs
          have h1 : ((g * ((g : ZMod p)⁻¹ * (s : ZMod p)).val) % p) =
              (((g : ZMod p) * (((g : ZMod p)⁻¹ * (s : ZMod p)).val : ZMod p)).val) := by
            rw [← Nat.cast_mul, ZMod.val_natCast]
          rw [h1, ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hg_zmod_ne]
          exact ZMod.val_cast_of_lt hs.2
        · intro _ _; rfl
      have hcong : (p : ℤ) ^ 2 ∣
          ((g : ℤ) ^ (2 * k * p) * S -
            ∑ r ∈ Finset.Ico 1 p, (((g * r) % p : ℕ) : ℤ) ^ (2 * k * p)) := by
        have hmul_sum : (g : ℤ) ^ (2 * k * p) * S =
            ∑ r ∈ Finset.Ico 1 p, ((g : ℤ) * (r : ℤ)) ^ (2 * k * p) := by
          simp only [S, Finset.mul_sum, mul_pow]
        rw [hmul_sum, ← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro r _
        apply sq_dvd_pow_two_mul_prime_sub_of_dvd_sub hp.pos
        have hdiv : (g * r : ℕ) = p * ((g * r) / p) + (g * r) % p := (Nat.div_add_mod _ _).symm
        refine ⟨(((g * r) / p : ℕ) : ℤ), ?_⟩
        have hcast : ((g * r : ℕ) : ℤ) = (p : ℤ) * (((g * r) / p : ℕ) : ℤ) +
            (((g * r) % p : ℕ) : ℤ) := by exact_mod_cast hdiv
        rw [Nat.cast_mul] at hcast
        linarith
      rw [hbij] at hcong
      have hfactor : (g : ℤ) ^ (2 * k * p) * S - S = ((g : ℤ) ^ (2 * k * p) - 1) * S := by ring
      rw [hfactor] at hcong
      have hnot_dvd_f : ¬ (p : ℤ) ∣ ((g : ℤ) ^ (2 * k * p) - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        intro h0
        push_cast at h0
        have hpc : ((g : ZMod p) ^ (2 * k * p)) = (g : ZMod p) ^ (2 * k) := by
          rw [mul_comm (2 * k) p, pow_mul, ZMod.pow_card]
        rw [hpc, sub_eq_zero] at h0
        exact hg_pow_k h0
      rcases hcong with ⟨u, hu⟩
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hdvdS : (p : ℤ) ∣ S :=
        (hp_int.dvd_or_dvd ⟨(p : ℤ) * u, by linarith⟩).resolve_left hnot_dvd_f
      rcases hdvdS with ⟨s, hs⟩
      have hcancel : ((g : ℤ) ^ (2 * k * p) - 1) * s = (p : ℤ) * u := by
        apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
        calc
          (p : ℤ) * (((g : ℤ) ^ (2 * k * p) - 1) * s)
              = ((g : ℤ) ^ (2 * k * p) - 1) * S := by rw [hs]; ring
          _ = (p : ℤ) * ((p : ℤ) * u) := by rw [hu]; ring
      rcases (hp_int.dvd_or_dvd ⟨u, hcancel⟩).resolve_left hnot_dvd_f with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      change S = (p : ℤ) ^ 2 * t
      rw [hs, ht]; ring
  -- 3. Faulhaber 公式在 2k = q - 1 处的模 p^2 余项消失（分母为 2k + 1 = q 与 p 互素，唯一 p-极点项 i = p - 1 含 p^(q - p) 而 q - p ≥ 2！）
  have hshift := sq_dvd_block_even_pow_sum_sub_range_sum hp (by omega) hk1 0
  simp only [zero_mul, zero_add, one_mul] at hshift
  have hcomb : (p : ℤ) ^ 2 ∣
      ((∑ r ∈ Finset.range p, (r : ℤ) ^ (2 * k)) - 2 * (k : ℤ) * (p : ℤ) * M) := by
    have h12 := dvd_add hsum_jet hteich
    have h123 := dvd_sub h12 hshift
    have halg : (((∑ a ∈ I, a ^ (2 * k)) - (∑ a ∈ I, a ^ (2 * k * p)) -
          2 * (k : ℤ) * (p : ℤ) * M) + (∑ a ∈ I, a ^ (2 * k * p))) -
        ((∑ a ∈ I, a ^ (2 * k)) - (∑ r ∈ Finset.range p, (r : ℤ) ^ (2 * k))) =
        (∑ r ∈ Finset.range p, (r : ℤ) ^ (2 * k)) - 2 * (k : ℤ) * (p : ℤ) * M := by ring
    rwa [halg] at h123
  have hfaul_mod : IsLocalZeroMod p
      (((∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) - (p : ℚ) * bernoulli (2 * k)) / (p : ℚ)) := by
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h2k1_ne : ((2 * k : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have hfaul := sum_range_pow p (2 * k)
    rw [Finset.sum_range_succ] at hfaul
    have hlast : bernoulli (2 * k) * (Nat.choose (2 * k + 1) (2 * k) : ℚ) *
        (p : ℚ) ^ (2 * k + 1 - 2 * k) / (((2 * k : ℕ) : ℚ) + 1) =
        (p : ℚ) * bernoulli (2 * k) := by
      have hsub1 : 2 * k + 1 - 2 * k = 1 := by omega
      have hcast1 : ((2 * k + 1 : ℕ) : ℚ) = ((2 * k : ℕ) : ℚ) + 1 := by push_cast; ring
      rw [hsub1, pow_one, Nat.choose_succ_self_right, hcast1]
      field_simp [h2k1_ne]
    rw [hlast] at hfaul
    have hrem_eq : ((∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) - (p : ℚ) * bernoulli (2 * k)) /
        (p : ℚ) =
        ∑ i ∈ Finset.range (2 * k),
          bernoulli i * (Nat.choose q i : ℚ) * (p : ℚ) ^ (2 * k - i) / (q : ℚ) := by
      have hsub : (∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) - (p : ℚ) * bernoulli (2 * k) =
          ∑ i ∈ Finset.range (2 * k),
            bernoulli i * (Nat.choose (2 * k + 1) i : ℚ) * (p : ℚ) ^ (2 * k + 1 - i) /
              (((2 * k : ℕ) : ℚ) + 1) := by linarith
      rw [hsub, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have h2k1_q : 2 * k + 1 = q := by omega
      have hexp : 2 * k + 1 - i = (2 * k - i) + 1 := by omega
      have hcast_q : (((2 * k : ℕ) : ℚ) + 1) = (q : ℚ) := by
        rw [← Nat.cast_one, ← Nat.cast_add, h2k1_q]
      rw [hexp, pow_succ, h2k1_q, hcast_q]
      field_simp [hp_ne]
    rw [hrem_eq]
    have hnot_pq : ¬ (p : ℤ) ∣ (q : ℤ) := by
      exact_mod_cast (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr (by omega)))
    apply isLocalZeroMod_sum hp
    intro i hi
    rw [Finset.mem_range] at hi
    have hchoose_q : IsLocalInt p ((Nat.choose q i : ℚ) / (q : ℚ)) :=
      isLocalInt_of_eq_div hp (a := (Nat.choose q i : ℤ)) (b := (q : ℤ)) hnot_pq (by push_cast; rfl)
    by_cases hip : i = p - 1
    · -- 唯一极点项 i = p - 1：因 2k - (p - 1) = q - p ≥ 2，提取一个 p 与 B_{p-1} 配成局部整，剩余 p^(q - p - 1) 仍被 p 整除！
      subst hip
      have hexp_ge2 : 2 ≤ 2 * k - (p - 1) := by omega
      have hexp_split : 2 * k - (p - 1) = 1 + (2 * k - p) := by omega
      have hpB_int : IsLocalInt p ((p : ℚ) * bernoulli (p - 1)) :=
        isLocalInt_mul_bernoulli_pred hp (by omega)
      have hpow_rem : IsLocalZeroMod p ((p : ℚ) ^ (2 * k - p)) := by
        apply isLocalZeroMod_of_eq_div hp (a := (p : ℤ) ^ (2 * k - p)) (b := 1)
          (not_prime_int_dvd_one hp) (dvd_pow_self (p : ℤ) (by omega))
        push_cast; ring
      have hrew : bernoulli (p - 1) * (Nat.choose q (p - 1) : ℚ) *
          (p : ℚ) ^ (2 * k - (p - 1)) / (q : ℚ) =
          (((p : ℚ) * bernoulli (p - 1)) * ((Nat.choose q (p - 1) : ℚ) / (q : ℚ))) *
            (p : ℚ) ^ (2 * k - p) := by
        rw [hexp_split, pow_add, pow_one]
        ring
      rw [hrew]
      exact isLocalZeroMod_mul_left hp (isLocalInt_mul hp hpB_int hchoose_q) hpow_rem
    · -- 其余所有 i ≠ p - 1（且 i < q - 1 < 2(p - 1)）处 bernoulli i 均为 p-局部整！
      have hBi_int : IsLocalInt p (bernoulli i) := by
        rcases i with _ | _ | i'
        · simpa using isLocalInt_intCast hp 1
        · apply isLocalInt_of_eq_div hp (a := -1) (b := 2)
          · intro hd2
            have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd2)
            omega
          · norm_num [bernoulli_one]
        · rcases Nat.even_or_odd (i' + 2) with ⟨j, hj⟩ | hodd
          · have heq : i' + 2 = 2 * j := by omega
            rw [heq]
            apply isLocalInt_bernoulli_of_not_pred_dvd hp
            rintro ⟨c, hc⟩
            have hc_not0 : c ≠ 0 := by intro h0; simp [h0] at hc; omega
            have hc_not1 : c ≠ 1 := by intro h1; simp [h1] at hc; omega
            have hc_ge2 : 2 ≤ c := by omega
            have hmul : (p - 1) * 2 ≤ (p - 1) * c := Nat.mul_le_mul_left (p - 1) hc_ge2
            have hi_bound : 2 * j < 2 * k := by omega
            have hk_bound : 2 * k = q - 1 := h2k
            omega
          · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
            simpa using isLocalInt_intCast hp 0
      have hpow_zero : IsLocalZeroMod p ((p : ℚ) ^ (2 * k - i)) := by
        apply isLocalZeroMod_of_eq_div hp (a := (p : ℤ) ^ (2 * k - i)) (b := 1)
          (not_prime_int_dvd_one hp) (dvd_pow_self (p : ℤ) (by omega))
        push_cast; ring
      have hrew : bernoulli i * (Nat.choose q i : ℚ) * (p : ℚ) ^ (2 * k - i) / (q : ℚ) =
          (bernoulli i * ((Nat.choose q i : ℚ) / (q : ℚ))) * (p : ℚ) ^ (2 * k - i) := by
        ring
      rw [hrew]
      exact isLocalZeroMod_mul_left hp (isLocalInt_mul hp hBi_int hchoose_q) hpow_zero
  -- 4. 合并并除以 2k = q - 1（因 p < q - 1 < 2p - 2，p ∤ (q - 1)）
  rcases hcomb with ⟨u, hu⟩
  have hnot_dvd_2k : ¬ (p : ℤ) ∣ (2 * (k : ℤ)) := by
    intro hdvd
    have hnat : p ∣ q - 1 := by
      have h1 : p ∣ 2 * k := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
      rwa [h2k] at h1
    rcases hnat with ⟨c, hc⟩
    have hc_not0 : c ≠ 0 := by intro h0; simp [h0] at hc; omega
    have hc_not1 : c ≠ 1 := by intro h1; simp [h1] at hc; omega
    have hc_ge2 : 2 ≤ c := by omega
    have hmul : p * 2 ≤ p * c := Nat.mul_le_mul_left p hc_ge2
    omega
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2k_ne : (2 * (k : ℚ)) ≠ 0 := by positivity
  have hjet_mod : IsLocalZeroMod p
      ((M : ℚ) - (∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) / (2 * (k : ℚ) * (p : ℚ))) := by
    apply isLocalZeroMod_of_eq_div hp (a := -(p : ℤ) * u) (b := 2 * (k : ℤ)) hnot_dvd_2k
      (dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) u)
    have hu_rat : (∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) =
        2 * (k : ℚ) * (p : ℚ) * (M : ℚ) + (p : ℚ) ^ 2 * (u : ℚ) := by
      have h0 : (∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) -
          2 * (k : ℚ) * (p : ℚ) * (M : ℚ) = (p : ℚ) ^ 2 * (u : ℚ) := by exact_mod_cast hu
      linarith
    rw [hu_rat]
    field_simp [hp_ne, h2k_ne]
    push_cast
    ring
  have hinv_2k : IsLocalInt p ((1 : ℚ) / (2 * (k : ℚ))) :=
    isLocalInt_of_eq_div hp (a := 1) (b := 2 * (k : ℤ)) hnot_dvd_2k (by push_cast; rfl)
  have hfinal := isLocalZeroMod_add hp hjet_mod (isLocalZeroMod_mul_right hp hfaul_mod hinv_2k)
  have halg_f : ((M : ℚ) - (∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) /
        (2 * (k : ℚ) * (p : ℚ))) +
      (((∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) - (p : ℚ) * bernoulli (2 * k)) / (p : ℚ)) *
        ((1 : ℚ) / (2 * (k : ℚ))) =
      (M : ℚ) - bernoulli (2 * k) / (2 * (k : ℚ)) := by
    field_simp [hp_ne, h2k_ne]
    ring
  rw [halg_f] at hfinal
  have h2k_sub : q - 1 - 1 = q - 2 := by omega
  have h2k_rat : (2 * (k : ℚ)) = (q : ℚ) - 1 := by
    have : ((2 * k : ℕ) : ℚ) = ((q - 1 : ℕ) : ℚ) := by exact_mod_cast h2k
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    exact this
  dsimp only [M, I] at hfinal
  rw [h2k, h2k_sub, h2k_rat] at hfinal
  simpa only [Int.cast_sum] using hfinal

/-- **跨周期 Kummer 同余定理**：对满足 `5 ≤ p < q < 2p - 1` 的素数对，
`IsLocalZeroMod p (bernoulli (q - 1) / ((q : ℚ) - 1) - bernoulli (q - p) / ((q : ℚ) - p))`！ -/
theorem isLocalZeroMod_kummer_glue_shift {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    IsLocalZeroMod p
      (bernoulli (q - 1) / ((q : ℚ) - 1) - bernoulli (q - p) / ((q : ℚ) - (p : ℚ))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
  let δ : ℕ := (q - p) / 2
  have hδ1 : 1 ≤ δ := by
    rcases hodd_p with ⟨a, ha⟩; rcases hodd_q with ⟨b, hb⟩; omega
  have h2δ : 2 * δ = q - p := by
    rcases hodd_p with ⟨a, ha⟩; rcases hodd_q with ⟨b, hb⟩; omega
  have h2δ_le : 2 * δ ≤ p - 3 := by
    rcases hodd_p with ⟨a, ha⟩
    rcases hodd_q with ⟨b, hb⟩
    omega
  -- 1. 取 δ 处的标准块射流矩与 q - 1 处的跨周期射流矩
  have hlow := isLocalZeroMod_fermatJet_moment_sub_bernoulli_div hp hp5 hδ1 h2δ_le 0
  simp only [zero_mul, zero_add, one_mul] at hlow
  have h2δ_rat : (2 * (δ : ℚ)) = (q : ℚ) - (p : ℚ) := by
    have : ((2 * δ : ℕ) : ℚ) = ((q - p : ℕ) : ℚ) := by exact_mod_cast h2δ
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    exact this
  rw [h2δ, h2δ_rat] at hlow
  have hhigh := isLocalZeroMod_fermatJet_moment_right_pred hp hq hp5 hpq hqp
  -- 2. 两个整数射流矩在 Icc 1 p 上逐项满足 a^(q - 2) ≡ a^(q - p - 1) (mod p)
  let M_high : ℤ := ∑ a ∈ Finset.Icc (1 : ℤ) (p : ℤ), a ^ (q - 2) * fermatJet p a
  let M_low : ℤ := ∑ a ∈ Finset.Icc (1 : ℤ) (p : ℤ), a ^ (q - p - 1) * fermatJet p a
  have hM_diff_dvd : (p : ℤ) ∣ (M_high - M_low) := by
    dsimp [M_high, M_low]
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro a ha
    rw [Finset.mem_Icc] at ha
    have hfactor : a ^ (q - 2) * fermatJet p a - a ^ (q - p - 1) * fermatJet p a =
        (a ^ (q - 2) - a ^ (q - p - 1)) * fermatJet p a := by ring
    rw [hfactor]
    apply dvd_mul_of_dvd_left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    by_cases hap : (a : ZMod p) = 0
    · rw [hap, zero_pow (by omega), zero_pow (by omega), sub_self]
    · have hexp : q - 2 = (q - p - 1) + (p - 1) := by omega
      rw [hexp, pow_add, ZMod.pow_card_sub_one_eq_one hap, mul_one, sub_self]
  have hM_diff_zero : IsLocalZeroMod p ((M_high : ℚ) - (M_low : ℚ)) := by
    apply isLocalZeroMod_of_eq_div hp (a := M_high - M_low) (b := 1)
      (not_prime_int_dvd_one hp) hM_diff_dvd
    push_cast; ring
  have hhigh' : IsLocalZeroMod p ((M_high : ℚ) - bernoulli (q - 1) / ((q : ℚ) - 1)) := by
    simpa only [M_high, Int.cast_sum] using hhigh
  have hlow' : IsLocalZeroMod p ((M_low : ℚ) - bernoulli (q - p) / ((q : ℚ) - (p : ℚ))) := by
    simpa only [M_low, Int.cast_sum] using hlow
  have h12 := isLocalZeroMod_sub hp hM_diff_zero hhigh'
  have h123 := isLocalZeroMod_add hp h12 hlow'
  have halg : (((M_high : ℚ) - (M_low : ℚ)) -
        ((M_high : ℚ) - bernoulli (q - 1) / ((q : ℚ) - 1))) +
      ((M_low : ℚ) - bernoulli (q - p) / ((q : ℚ) - (p : ℚ))) =
      bernoulli (q - 1) / ((q : ℚ) - 1) - bernoulli (q - p) / ((q : ℚ) - (p : ℚ)) := by
    ring
  rwa [halg] at h123

/-- **定理 3.1(2c') 式 (3.3) 左式终极完全体（`poleCoupling` 模 `p` 编码 `-4 * B_{q-p} / (q - p)`）**：
对一切满足 `5 ≤ p < q < 2p - 1` 的素数对，有
`IsLocalZeroMod p (poleCoupling p q - (-4 * bernoulli (q - p) / ((q : ℚ) - (p : ℚ))))`！ -/
theorem isLocalZeroMod_left_poleCoupling_quot {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    IsLocalZeroMod p
      (poleCoupling p q - (-4 * bernoulli (q - p) / ((q : ℚ) - (p : ℚ)))) := by
  have hlin := isLocalZeroMod_left_poleCoupling_bernoulli_right hp hq hp5 hpq hqp
  have hkummer := isLocalZeroMod_kummer_glue_shift hp hq hp5 hpq hqp
  have hBq_p : IsLocalInt p (bernoulli (q - 1)) :=
    isLocalInt_left_bernoulli_right_pred hp hq hp5 hpq hqp
  -- 1. (q - p - 1) 模 p 可逆（因 1 ≤ q - p - 1 ≤ p - 4 < p）
  have hnot_qpm1 : ¬ (p : ℤ) ∣ ((q : ℤ) - (p : ℤ) - 1) := by
    intro hdvd
    have hnat : p ∣ q - p - 1 := Int.natCast_dvd_natCast.mp (by
      have : ((q - p - 1 : ℕ) : ℤ) = (q : ℤ) - (p : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rwa [this])
    have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
    have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
    have hpos : 0 < q - p - 1 := by
      rcases hodd_p with ⟨a, ha⟩; rcases hodd_q with ⟨b, hb⟩; omega
    have : p ≤ q - p - 1 := Nat.le_of_dvd hpos hnat
    omega
  have hinv_qpm1 : IsLocalInt p (1 / ((q : ℚ) - (p : ℚ) - 1)) :=
    isLocalInt_of_eq_div hp (a := 1) (b := (q : ℤ) - (p : ℤ) - 1) hnot_qpm1 (by push_cast; rfl)
  have hnot_qm1 : ¬ (p : ℤ) ∣ ((q : ℤ) - 1) := by
    intro hdvd
    have hsub : (p : ℤ) ∣ (((q : ℤ) - 1) - (p : ℤ)) := dvd_sub hdvd (dvd_refl _)
    have halg : ((q : ℤ) - 1) - (p : ℤ) = (q : ℤ) - (p : ℤ) - 1 := by ring
    rw [halg] at hsub
    exact hnot_qpm1 hsub
  have hinv_qm1 : IsLocalInt p (1 / ((q : ℚ) - 1)) :=
    isLocalInt_of_eq_div hp (a := 1) (b := (q : ℤ) - 1) hnot_qm1 (by push_cast; rfl)
  have hqpm1_ne : ((q : ℚ) - (p : ℚ) - 1) ≠ 0 := by
    intro h0
    apply hnot_qpm1
    have : (q : ℤ) - (p : ℤ) - 1 = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  have hqm1_ne : ((q : ℚ) - 1) ≠ 0 := by
    have : (5 : ℚ) < (q : ℚ) := by exact_mod_cast (lt_of_le_of_lt hp5 hpq)
    linarith
  -- 2. 先得 poleCoupling - (-4 * B_{q-1} / (q - p - 1)) 模 p 为 0
  have hstep1 : IsLocalZeroMod p
      (poleCoupling p q - (-4 * bernoulli (q - 1) / ((q : ℚ) - (p : ℚ) - 1))) := by
    have hprod := isLocalZeroMod_mul_right hp hlin hinv_qpm1
    have halg : (((q : ℚ) - (p : ℚ) - 1) * poleCoupling p q - (-4 * bernoulli (q - 1))) *
        (1 / ((q : ℚ) - (p : ℚ) - 1)) =
        poleCoupling p q - (-4 * bernoulli (q - 1) / ((q : ℚ) - (p : ℚ) - 1)) := by
      field_simp [hqpm1_ne]
    rwa [halg] at hprod
  -- 3. 再证 1 / (q - p - 1) ≡ 1 / (q - 1) (mod p)
  have hp_zero : IsLocalZeroMod p (p : ℚ) :=
    isLocalZeroMod_of_eq_div hp (a := (p : ℤ)) (b := 1)
      (not_prime_int_dvd_one hp) (dvd_refl _) (by simp)
  have hdenom_shift : IsLocalZeroMod p
      ((-4 * bernoulli (q - 1) / ((q : ℚ) - (p : ℚ) - 1)) -
        (-4 * bernoulli (q - 1) / ((q : ℚ) - 1))) := by
    have hc : IsLocalInt p
        ((-4 * bernoulli (q - 1)) * (1 / ((q : ℚ) - (p : ℚ) - 1)) * (1 / ((q : ℚ) - 1))) :=
      isLocalInt_mul hp
        (isLocalInt_mul hp (isLocalInt_mul hp (isLocalInt_intCast hp (-4)) hBq_p) hinv_qpm1)
        hinv_qm1
    have hprod := isLocalZeroMod_mul_left hp hc hp_zero
    have halg : ((-4 * bernoulli (q - 1)) * (1 / ((q : ℚ) - (p : ℚ) - 1)) *
          (1 / ((q : ℚ) - 1))) * (p : ℚ) =
        (-4 * bernoulli (q - 1) / ((q : ℚ) - (p : ℚ) - 1)) -
          (-4 * bernoulli (q - 1) / ((q : ℚ) - 1)) := by
      field_simp [hqpm1_ne, hqm1_ne]
      ring
    rwa [halg] at hprod
  -- 4. 结合 -4 倍跨周期 Kummer 同余闭合
  have hkummer4 := isLocalZeroMod_mul_left hp (isLocalInt_intCast hp (-4)) hkummer
  have htot := isLocalZeroMod_add hp (isLocalZeroMod_add hp hstep1 hdenom_shift) hkummer4
  have halg_tot : ((poleCoupling p q - (-4 * bernoulli (q - 1) / ((q : ℚ) - (p : ℚ) - 1))) +
        ((-4 * bernoulli (q - 1) / ((q : ℚ) - (p : ℚ) - 1)) -
          (-4 * bernoulli (q - 1) / ((q : ℚ) - 1)))) +
      ((-4 : ℤ) : ℚ) * (bernoulli (q - 1) / ((q : ℚ) - 1) -
        bernoulli (q - p) / ((q : ℚ) - (p : ℚ))) =
      poleCoupling p q - (-4 * bernoulli (q - p) / ((q : ℚ) - (p : ℚ))) := by
    push_cast
    ring
  rwa [halg_tot] at htot

/-- 粘合指标 `2n = p + q - 2` 处 Euler 二次卷积和中的非极点局部整余项之和。 -/
def nonPoleEulerSum (p q : ℕ) : ℚ :=
  ∑ j ∈ (Finset.Ico 1 ((p + q - 2) / 2)).filter
      (fun j => 2 * j ≠ p - 1 ∧ 2 * j ≠ q - 1),
    (Nat.choose (p + q - 2) (2 * j) : ℚ) *
      bernoulli (2 * j) * bernoulli (p + q - 2 - 2 * j)

/-- **Euler 二次卷积在粘合指标 `2n = p + q - 2` 处的唯一双极点剥离定理（式 3.2）**：
`-((p : ℚ) + q - 1) * bernoulli (p + q - 2) = poleCoupling p q + nonPoleEulerSum p q`，
且 `nonPoleEulerSum p q` 同时为 `p`-局部整与 `q`-局部整！ -/
theorem euler_convolution_glue_split {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqp : q < 2 * p - 1) :
    -((p : ℚ) + (q : ℚ) - 1) * bernoulli (p + q - 2) =
        poleCoupling p q + nonPoleEulerSum p q ∧
      IsLocalInt p (nonPoleEulerSum p q) ∧
      IsLocalInt q (nonPoleEulerSum p q) := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
  let n := (p + q - 2) / 2
  have hn2 : 2 ≤ n := by omega
  have h2n : 2 * n = p + q - 2 := by
    rcases hodd_p with ⟨a, ha⟩; rcases hodd_q with ⟨b, hb⟩; omega
  let jp := (p - 1) / 2
  let jq := (q - 1) / 2
  have h2jp : 2 * jp = p - 1 := by rcases hodd_p with ⟨a, ha⟩; omega
  have h2jq : 2 * jq = q - 1 := by rcases hodd_q with ⟨b, hb⟩; omega
  have hjp_ne_jq : jp ≠ jq := by omega
  have hjp_mem : jp ∈ Finset.Ico 1 n := by
    rw [Finset.mem_Ico]; omega
  have hjq_mem : jq ∈ Finset.Ico 1 n := by
    rw [Finset.mem_Ico]; omega
  have heuler := euler_bernoulli_quadratic_convolution hn2
  have h2n1_rat : (2 * (n : ℚ) + 1) = (p : ℚ) + (q : ℚ) - 1 := by
    have : ((2 * n + 1 : ℕ) : ℚ) = (p : ℚ) + (q : ℚ) - 1 := by
      have hnat : 2 * n + 1 = p + q - 1 := by omega
      rw [hnat, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    push_cast at this
    exact this
  rw [h2n1_rat, h2n] at heuler
  have hsum_congr :
      ∑ j ∈ Finset.Ico 1 n,
          (Nat.choose (p + q - 2) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (2 * (n - j)) =
        ∑ j ∈ Finset.Ico 1 n,
          (Nat.choose (p + q - 2) (2 * j) : ℚ) * bernoulli (2 * j) *
            bernoulli (p + q - 2 - 2 * j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hsub : 2 * (n - j) = p + q - 2 - 2 * j := by omega
    rw [hsub]
  rw [hsum_congr] at heuler
  let f : ℕ → ℚ := fun j =>
    (Nat.choose (p + q - 2) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (p + q - 2 - 2 * j)
  have hfilter_compl :
      Finset.Ico 1 n =
        insert jp (insert jq
          ((Finset.Ico 1 n).filter (fun j => 2 * j ≠ p - 1 ∧ 2 * j ≠ q - 1))) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hj
      by_cases h1 : 2 * j = p - 1
      · left; omega
      · right
        by_cases h2 : 2 * j = q - 1
        · left; omega
        · right; exact ⟨hj, h1, h2⟩
    · rintro (rfl | rfl | ⟨hj, _, _⟩)
      · exact Finset.mem_Ico.mp hjp_mem
      · exact Finset.mem_Ico.mp hjq_mem
      · exact hj
  have hnot_jp_in : jp ∉ insert jq
      ((Finset.Ico 1 n).filter (fun j => 2 * j ≠ p - 1 ∧ 2 * j ≠ q - 1)) := by
    simp [hjp_ne_jq, h2jp]
  have hnot_jq_in : jq ∉ (Finset.Ico 1 n).filter (fun j => 2 * j ≠ p - 1 ∧ 2 * j ≠ q - 1) := by
    simp [h2jq]
  have hsplit : ∑ j ∈ Finset.Ico 1 n, f j = f jp + f jq + nonPoleEulerSum p q := by
    conv_lhs => rw [hfilter_compl]
    rw [Finset.sum_insert hnot_jp_in, Finset.sum_insert hnot_jq_in]
    change f jp + (f jq + nonPoleEulerSum p q) = f jp + f jq + nonPoleEulerSum p q
    ring
  have htwo_poles : f jp + f jq = poleCoupling p q := by
    dsimp [f, poleCoupling]
    rw [h2jp, h2jq]
    have hsub_p : p + q - 2 - (p - 1) = q - 1 := by omega
    have hsub_q : p + q - 2 - (q - 1) = p - 1 := by omega
    rw [hsub_p, hsub_q]
    have hsymm : Nat.choose (p + q - 2) (q - 1) = Nat.choose (p + q - 2) (p - 1) := by
      rw [← hsub_p]
      exact Nat.choose_symm (by omega)
    rw [hsymm]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [heuler]
    change ∑ j ∈ Finset.Ico 1 n, f j = poleCoupling p q + nonPoleEulerSum p q
    rw [hsplit, htwo_poles]
  · apply isLocalInt_sum hp
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    exact (isLocalInt_nonpole_euler_summand hp hq hp5 hpq hqp hj.1.1 (by omega) hj.2.1 hj.2.2).1
  · apply isLocalInt_sum hq
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    exact (isLocalInt_nonpole_euler_summand hp hq hp5 hpq hqp hj.1.1 (by omega) hj.2.1 hj.2.2).2

end DoublePrimePoleReciprocity

/- ## 4. 公理依赖审计 (`#print axioms`) -/

#print axioms DoublePrimePoleReciprocity.mul_primes_dvd_choose_glue
#print axioms DoublePrimePoleReciprocity.not_prime_sq_left_dvd_choose_glue
#print axioms DoublePrimePoleReciprocity.not_prime_sq_right_dvd_choose_glue
#print axioms DoublePrimePoleReciprocity.dvd_poleKernel_mod_left
#print axioms DoublePrimePoleReciprocity.dvd_poleKernel_mod_right
#print axioms DoublePrimePoleReciprocity.isLocalInt_left_poleCoupling
#print axioms DoublePrimePoleReciprocity.isLocalInt_right_poleCoupling
#print axioms DoublePrimePoleReciprocity.isLocalInt_nonpole_euler_summand
#print axioms DoublePrimePoleReciprocity.isLocalZeroMod_right_poleCoupling_sub
#print axioms DoublePrimePoleReciprocity.isLocalZeroMod_right_poleCoupling_quot
#print axioms DoublePrimePoleReciprocity.isLocalZeroMod_left_poleCoupling_bernoulli_right
#print axioms DoublePrimePoleReciprocity.isLocalZeroMod_left_mul_qp_poleCoupling
#print axioms DoublePrimePoleReciprocity.isLocalZeroMod_kummer_glue_shift
#print axioms DoublePrimePoleReciprocity.isLocalZeroMod_left_poleCoupling_quot
#print axioms DoublePrimePoleReciprocity.euler_convolution_glue_split
