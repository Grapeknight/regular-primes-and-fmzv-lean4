/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import DoublePrimePoleReciprocity

/-!
# Raabe–Parseval–Wieferich 极点二次闭合同余与 Wieferich 素数纯模 `p` 充要判据 (`RaabeWieferichQuadratic`)

本模块无条件形式化证明 `notes/12_Miki_Reciprocity_and_CrossPrime_Graph.md` §1.2 定理 1.3：
首次在 Lean 4 + Mathlib 中将 **Wieferich 素数**（`p^2 ∣ 2^(p-1) - 1`）100% 等价刻画为**纯模 `p` 偶伯努利数的二次型零点**
（严格零 `sorry`、零自定义 `axiom`、零 `native_decide`）：

1. **Eisenstein 半调和数模 `p` 同余引理 (`eisenstein_half_harmonic_zmod`)**：
   对任意奇素数 `p ≥ 3`，记 Fermat 商 `fermatQuotTwo p : ℤ := ((2 : ℤ) ^ (p - 1) - 1) / (p : ℤ)`，
   经由二项式展开 `2^p - 2 = ∑_{k=1}^{p-1} C(p, k)`、`(C(p, k) / p) * k = C(p - 1, k - 1) ≡ (-1)^(k - 1) (mod p)`
   与交错调和和偶奇折叠，无条件证明在 `ZMod p` 中：
   `∑ a ∈ Finset.Icc 1 ((p - 1) / 2), ((a : ZMod p))⁻¹ = -2 * (fermatQuotTwo p : ZMod p)`！

2. **一阶除指标伯努利向量的离散傅里叶展开与消 `w_p` 倍角平移差公式（式 1.8）**：
   对奇素数 `p ≥ 5`（令 `m = (p - 1) / 2`），定义 `bMod p j : ZMod p` 为 `bernoulli (2 * j) / (2 * j)`
   在 `ZMod p` 中的局部约化（与 `localModPHom` 精确对齐），并定义
   `bHat p (a : ZMod p) : ZMod p := ∑ j ∈ Finset.Ico 1 m, bMod p j * a ^ (p - 1 - 2 * j)`：
   - 由 Faulhaber 幂和 `sum_range_pow` 在 `p - 1` 次幂处的局部整分解，无条件证出本原傅里叶展开式 (1.8)：
     对一切 `1 ≤ a ≤ p - 1`，`bHat p (a : ZMod p) = (fermatQuot p a : ZMod p) + (2 * (a : ZMod p))⁻¹ + wMod p - 1`；
   - 作倍角差彻底消去未知 Clausen 余项 `wMod p`，并结合一阶算术射流展开证明：
     * 当 `1 ≤ a ≤ (p - 1) / 2` 时：`bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p) = (fermatQuotTwo p : ZMod p) - (4 * (a : ZMod p))⁻¹`；
     * 当 `(p - 1) / 2 + 1 ≤ a ≤ p - 1` 时：`bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p) = (fermatQuotTwo p : ZMod p) + (4 * (a : ZMod p))⁻¹`！

3. **Raabe–Parseval–Wieferich 极点二次闭合主定理（式 1.7）与 Wieferich 素数纯模 `p` 充要判据**：
   - 利用 `ZMod p` 上偶次幂特征正交性与 Parseval 倍角重排配方法，无条件证明对一切素数 `p ≥ 5`：
     `∑ j ∈ Finset.Ico 1 ((p - 1) / 2), (1 - ((2 : ZMod p) ^ (2 * j))⁻¹) * bMod p j * bMod p ((p - 1) / 2 - j) = - ((2 : ZMod p))⁻¹ * (fermatQuotTwo p : ZMod p) ^ 2`；
   - **主等价推论 (`wieferich_iff_bernoulli_quadratic_eq_zero`)**：对任意素数 `p ≥ 5`，
     `(p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ (p - 1) - 1)` **当且仅当** 上述纯模 `p` 偶伯努利二次和在 `ZMod p` 中等于 `0`；
   - **非单对孤立刚性推论 (`exists_second_symmetric_pair_of_wieferich`)**：通过对称化完全平方权重恒等式，
     无条件证明任何 Wieferich 素数 `p ≥ 5` 不可能仅由唯一一对满足 `2^(2j₀) ≠ 1 (mod p)` 的对称非零偶伯努利配对支撑！
-/

open Finset
open WeightedRadicalReduction EulerBernoulliRigidity ArithmeticJetBernoulli HankelRunLengthRigidity
open DoublePrimePoleReciprocity

namespace RaabeWieferichQuadratic

/- ## 1. Fermat 商、`ZMod p` 乘法群重排工具与 Eisenstein 半调和数模 `p` 同余引理 -/

/-- 一般整数底数 `a` 的模 `p` Fermat 商：`q_p(a) = (a^(p - 1) - 1) / p`。 -/
def fermatQuot (p : ℕ) (a : ℤ) : ℤ :=
  (a ^ (p - 1) - 1) / (p : ℤ)

/-- 底数 `2` 的模 `p` Fermat 商：`q_p(2) = (2^(p - 1) - 1) / p`。 -/
def fermatQuotTwo (p : ℕ) : ℤ :=
  ((2 : ℤ) ^ (p - 1) - 1) / (p : ℤ)

theorem fermatQuotTwo_eq (p : ℕ) : fermatQuotTwo p = fermatQuot p 2 := rfl

/-- 当素数 `p` 不整除整数 `a` 时，`(p : ℤ) ∣ (a ^ (p - 1) - 1)`，故 `a ^ (p - 1) - 1 = p * fermatQuot p a`。 -/
theorem dvd_pow_pred_sub_one {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    (p : ℤ) ∣ (a ^ (p - 1) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have ha_ne : (a : ZMod p) ≠ 0 :=
    fun h0 => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  rw [ZMod.pow_card_sub_one_eq_one ha_ne, sub_self]

theorem pow_pred_sub_one_eq_mul_fermatQuot {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    a ^ (p - 1) - 1 = (p : ℤ) * fermatQuot p a :=
  (Int.mul_ediv_cancel' (dvd_pow_pred_sub_one hp ha)).symm

theorem two_pow_pred_sub_one_eq_mul_fermatQuotTwo {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (2 : ℤ) ^ (p - 1) - 1 = (p : ℤ) * fermatQuotTwo p := by
  apply pow_pred_sub_one_eq_mul_fermatQuot hp
  intro hdvd
  have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
  omega

/-- 在 `ZMod p` 中，`Finset.Ico 1 p` 上的求和与非零元集合 `Finset.univ.erase 0` 上的求和自然等同。 -/
theorem sum_Ico_zmod_eq_sum_univ_erase_zero {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) :
    (∑ a ∈ Finset.Ico 1 p, f (a : ZMod p)) =
      ∑ x ∈ (Finset.univ.erase (0 : ZMod p)), f x := by
  have hp : p.Prime := Fact.out
  refine Finset.sum_nbij' (fun a : ℕ => (a : ZMod p)) (fun x : ZMod p => x.val)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Ico] at ha
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    have := Nat.le_of_dvd ha.1 ((ZMod.natCast_eq_zero_iff a p).mp h0)
    omega
  · intro x hx
    rw [Finset.mem_erase] at hx
    rw [Finset.mem_Ico]
    have hval_ne : x.val ≠ 0 := (ZMod.val_ne_zero x).mpr hx.1
    exact ⟨by omega, ZMod.val_lt x⟩
  · intro a ha
    rw [Finset.mem_Ico] at ha
    exact ZMod.val_cast_of_lt ha.2
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro _ _; rfl

/-- `ZMod p` 非零乘法群上的平移重排不变性：对任意 `u ≠ 0`，`∑_{x ≠ 0} f(u * x) = ∑_{x ≠ 0} f(x)`。 -/
theorem sum_univ_erase_zero_mul_left {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    (f : ZMod p → ZMod p) :
    (∑ x ∈ (Finset.univ.erase (0 : ZMod p)), f (u * x)) =
      ∑ x ∈ (Finset.univ.erase (0 : ZMod p)), f x := by
  refine Finset.sum_nbij' (fun x => u * x) (fun y => u⁻¹ * y) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨mul_ne_zero hu hx.1, Finset.mem_univ _⟩
  · intro y hy
    rw [Finset.mem_erase] at hy ⊢
    exact ⟨mul_ne_zero (inv_ne_zero hu) hy.1, Finset.mem_univ _⟩
  · intro x _; exact inv_mul_cancel_left₀ hu x
  · intro y _; exact mul_inv_cancel_left₀ hu y
  · intro _ _; rfl

/-- 奇素数 `p ≥ 3` 时，`ZMod p` 非零元全体倒数和恒为 `0`。 -/
theorem sum_Ico_inv_zmod_eq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (∑ a ∈ Finset.Ico 1 p, ((a : ZMod p))⁻¹) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sum_Ico_zmod_eq_sum_univ_erase_zero (fun x => x⁻¹)]
  have hm1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hrefl := sum_univ_erase_zero_mul_left hm1_ne (fun x : ZMod p => x⁻¹)
  have hneg : (∑ x ∈ Finset.univ.erase (0 : ZMod p), ((-1 : ZMod p) * x)⁻¹) =
      - (∑ x ∈ Finset.univ.erase (0 : ZMod p), x⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [neg_one_mul, inv_neg]
  rw [hneg] at hrefl
  have h2 : (2 : ZMod p) * (∑ x ∈ Finset.univ.erase (0 : ZMod p), x⁻¹) = 0 := by
    calc
      (2 : ZMod p) * (∑ x ∈ Finset.univ.erase (0 : ZMod p), x⁻¹)
          = (∑ x ∈ Finset.univ.erase (0 : ZMod p), x⁻¹) +
              (∑ x ∈ Finset.univ.erase (0 : ZMod p), x⁻¹) := two_mul _
      _ = - (∑ x ∈ Finset.univ.erase (0 : ZMod p), x⁻¹) +
            (∑ x ∈ Finset.univ.erase (0 : ZMod p), x⁻¹) := by
              conv_lhs => lhs; rw [← hrefl]
      _ = 0 := neg_add_cancel _
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  exact (mul_eq_zero.mp h2).resolve_left h2_ne

/-- 二项式商的精确自然数吸收恒等式：对素数 `p` 和 `1 ≤ k ≤ p - 1`，有
`(Nat.choose p k / p) * k = Nat.choose (p - 1) (k - 1)`。 -/
theorem choose_div_prime_mul_eq_choose_pred {p k : ℕ} (hp : p.Prime)
    (hk1 : 1 ≤ k) (hkp : k < p) :
    (Nat.choose p k / p) * k = Nat.choose (p - 1) (k - 1) := by
  have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hkp
  have hpk_eq : Nat.choose p k = p * (Nat.choose p k / p) := (Nat.mul_div_cancel' hdvd).symm
  have hc_p := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ p)
  have hc_pm1 := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ p - 1)
  have hsub_eq : (p - 1) - (k - 1) = p - k := by omega
  rw [hsub_eq] at hc_pm1
  have hp_fac : p.factorial = p * (p - 1).factorial := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1, Nat.factorial_succ, ← hp1]
  have hk_fac : k.factorial = k * (k - 1).factorial := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, Nat.factorial_succ, ← hk_eq]
  have hcancel_pos : 0 < p * ((k - 1).factorial * (p - k).factorial) :=
    Nat.mul_pos hp.pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  apply Nat.eq_of_mul_eq_mul_right hcancel_pos
  calc
    ((Nat.choose p k / p) * k) * (p * ((k - 1).factorial * (p - k).factorial))
        = (p * (Nat.choose p k / p)) * (k * (k - 1).factorial) * (p - k).factorial := by ring
    _ = Nat.choose p k * k.factorial * (p - k).factorial := by rw [← hpk_eq, ← hk_fac]
    _ = p.factorial := hc_p
    _ = p * (p - 1).factorial := hp_fac
    _ = p * (Nat.choose (p - 1) (k - 1) * (k - 1).factorial * (p - k).factorial) := by
          rw [← hc_pm1]
    _ = Nat.choose (p - 1) (k - 1) * (p * ((k - 1).factorial * (p - k).factorial)) := by ring

/-- 在 `ZMod p` 中，对 `1 ≤ k ≤ p - 1` 有 `((Nat.choose p k / p : ℕ) : ZMod p) = (-1)^(k - 1) * k⁻¹`。 -/
theorem choose_div_prime_zmod {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    ((Nat.choose p k / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hnat := choose_div_prime_mul_eq_choose_pred hp hk1 hkp
  have hz := congrArg (Nat.cast : ℕ → ZMod p) hnat
  push_cast at hz
  have hchoose_mod : (Nat.choose (p - 1) (k - 1) : ZMod p) = (-1 : ZMod p) ^ (k - 1) := by
    have hdvd := dvd_choose_pred_sub_neg_one_pow hp (k := k - 1) (by omega)
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  rw [hchoose_mod] at hz
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd hk1 ((ZMod.natCast_eq_zero_iff k p).mp h0)
    omega
  calc
    ((Nat.choose p k / p : ℕ) : ZMod p)
        = (((Nat.choose p k / p : ℕ) : ZMod p) * (k : ZMod p)) * ((k : ZMod p))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hk_ne, mul_one]
    _ = (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ := by rw [hz]

/-- **核心定理 1（Eisenstein 半调和数模 `p` 同余引理）**：
对任意奇素数 `p ≥ 3`，在 `ZMod p` 中恒有：
`∑ a ∈ Finset.Icc 1 ((p - 1) / 2), ((a : ZMod p))⁻¹ = -2 * (fermatQuotTwo p : ZMod p)`！ -/
theorem eisenstein_half_harmonic_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (∑ a ∈ Finset.Icc 1 ((p - 1) / 2), ((a : ZMod p))⁻¹) =
      -2 * (fermatQuotTwo p : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  -- 1. 由 ∑_{k=0}^p C(p, k) = 2^p 导出 ∑_{k=1}^{p-1} (C(p, k) / p) = 2 * fermatQuotTwo p
  have hsum_choose : ∑ k ∈ Finset.Ico 1 p, Nat.choose p k = 2 ^ p - 2 := by
    have htot := Nat.sum_range_choose p
    rw [Finset.sum_range_succ, Nat.choose_self] at htot
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.choose_zero_right] at htot
    omega
  have hsum_div_int :
      (∑ k ∈ Finset.Ico 1 p, ((Nat.choose p k / p : ℕ) : ℤ)) = 2 * fermatQuotTwo p := by
    have hp_mul : (p : ℤ) * (∑ k ∈ Finset.Ico 1 p, ((Nat.choose p k / p : ℕ) : ℤ)) =
        (p : ℤ) * (2 * fermatQuotTwo p) := by
      rw [Finset.mul_sum]
      have hlhs : (∑ k ∈ Finset.Ico 1 p, (p : ℤ) * ((Nat.choose p k / p : ℕ) : ℤ)) =
          ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ℤ) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hdvd := hp.dvd_choose_self (by omega) hk.2
        exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [hlhs, ← Nat.cast_sum, hsum_choose]
      have h2ge : 2 ≤ 2 ^ p := by
        have : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      rw [Nat.cast_sub h2ge]
      push_cast
      have h2p : (2 : ℤ) ^ p - 2 = 2 * ((2 : ℤ) ^ (p - 1) - 1) := by
        have hp1 : p = (p - 1) + 1 := by omega
        conv_lhs => rw [hp1, pow_succ]
        ring
      rw [h2p, two_pow_pred_sub_one_eq_mul_fermatQuotTwo hp hp3]
      ring
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hp_mul
  -- 2. 投射到 ZMod p，化为交错调和和
  have halt_zmod :
      2 * (fermatQuotTwo p : ZMod p) =
        ∑ k ∈ Finset.Ico 1 p, (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹ := by
    have hz := congrArg (Int.cast : ℤ → ZMod p) hsum_div_int.symm
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_sum] at hz
    rw [hz]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Int.cast_natCast]
    exact choose_div_prime_zmod hp hk.1 hk.2
  -- 3. 用全倒数和 0 减去交错调和和，仅余偶数项 2 * (2a)⁻¹ = a⁻¹
  have hdiff :
      (∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹) -
        (∑ k ∈ Finset.Ico 1 p, (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹) =
      ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), ((a : ZMod p))⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    have hterm :
        (∑ k ∈ Finset.Ico 1 p,
            (((k : ZMod p))⁻¹ - (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p))⁻¹)) =
          ∑ k ∈ (Finset.Ico 1 p).filter Even, (2 : ZMod p) * ((k : ZMod p))⁻¹ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Ico] at hk
      by_cases hev : Even k
      · rcases hev with ⟨a, rfl⟩
        have ha1 : 1 ≤ a := by omega
        have hodd_sub : Odd (a + a - 1) := ⟨a - 1, by omega⟩
        have hpow : (-1 : ZMod p) ^ (a + a - 1) = -1 := Odd.neg_one_pow hodd_sub
        simp only [Even.add_self, ↓reduceIte, hpow]
        ring
      · have hodd_k : Odd k := Nat.not_even_iff_odd.mp hev
        rcases hodd_k with ⟨a, rfl⟩
        have hev_sub : Even (2 * a + 1 - 1) := ⟨a, by omega⟩
        have hpow : (-1 : ZMod p) ^ (2 * a + 1 - 1) = 1 := Even.neg_one_pow hev_sub
        simp only [hev, ↓reduceIte, hpow, one_mul, sub_self]
    rw [hterm]
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      omega
    refine Finset.sum_nbij' (fun k => k / 2) (fun a => 2 * a) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
      rcases hk with ⟨⟨hk1, hk2⟩, ⟨a, rfl⟩⟩
      omega
    · intro a ha
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico] at ha ⊢
      refine ⟨⟨by omega, ?_⟩, ⟨a, by ring⟩⟩
      rcases hodd_p with ⟨s, hs⟩; omega
    · intro k hk
      simp only [Finset.mem_filter] at hk
      rcases hk.2 with ⟨a, rfl⟩; omega
    · intro a _; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      rcases hk with ⟨⟨hk1, _⟩, ⟨a, rfl⟩⟩
      have hdiv : (a + a) / 2 = a := by omega
      rw [hdiv]
      have hcast : ((a + a : ℕ) : ZMod p) = (2 : ZMod p) * (a : ZMod p) := by
        push_cast; ring
      rw [hcast]
      field_simp [h2_ne]
  rw [sum_Ico_inv_zmod_eq_zero hp hp3, ← halt_zmod, zero_sub] at hdiff
  rw [← hdiff]
  ring

/- ## 2. 局部约化同态桥接、除指标伯努利向量 `bMod` 与本原傅里叶展开（式 1.8） -/

/-- 有理数到 `ZMod p` 的局部约化函数（对 `IsLocalInt p q` 与 `localModPHom` 定义完全一致）。 -/
def ratModP (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

/-- 与 `HankelRunLengthRigidity.localModPHom` 的内核级 `rfl` 对齐定理。 -/
theorem ratModP_eq_localModPHom {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : IsLocalInt p q) :
    ratModP p q = localModPHom hp ⟨q, hq⟩ := rfl

theorem ratModP_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) :
    ratModP p (z : ℚ) = (z : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold ratModP
  simp

theorem ratModP_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ratModP p (n : ℚ) = (n : ZMod p) := by
  simpa using ratModP_intCast hp (n : ℤ)

theorem ratModP_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) :
    ratModP p (x + y) = ratModP p x + ratModP p y :=
  (localModPHom hp).map_add ⟨x, hx⟩ ⟨y, hy⟩

theorem ratModP_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) :
    ratModP p (x - y) = ratModP p x - ratModP p y :=
  (localModPHom hp).map_sub ⟨x, hx⟩ ⟨y, hy⟩

theorem ratModP_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) :
    ratModP p (x * y) = ratModP p x * ratModP p y :=
  (localModPHom hp).map_mul ⟨x, hx⟩ ⟨y, hy⟩

theorem ratModP_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsLocalInt p (f i)) :
    ratModP p (∑ i ∈ s, f i) = ∑ i ∈ s, ratModP p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold ratModP
      simp
  | @insert a s ha ih =>
      have hfa : IsLocalInt p (f a) := hf a (Finset.mem_insert_self a s)
      have hfs : IsLocalInt p (∑ i ∈ s, f i) :=
        isLocalInt_sum hp s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      rw [Finset.sum_insert ha, ratModP_add hp hfa hfs, Finset.sum_insert ha,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem ratModP_div_of_not_dvd {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) :
    ratModP p ((a : ℚ) / (b : ℚ)) = (a : ZMod p) * ((b : ZMod p))⁻¹ :=
  modP_val_eq_of_eq_div hp hb rfl

/-- 除指标偶伯努利数 `β_j = B_{2j} / (2j)` 在 `ZMod p` 中的局部约化 `bMod p j`。 -/
def bMod (p j : ℕ) : ZMod p :=
  ratModP p (bernoulli (2 * j) / (2 * (j : ℚ)))

/-- 一阶除指标偶伯努利向量的离散傅里叶变换：
`bHat p a = ∑_{j=1}^{(p-1)/2 - 1} b_j * a^(p - 1 - 2j)`。 -/
def bHat (p : ℕ) (a : ZMod p) : ZMod p :=
  ∑ j ∈ Finset.Ico 1 ((p - 1) / 2), bMod p j * a ^ (p - 1 - 2 * j)

/-- 对 `1 ≤ j` 且 `2 * j < p - 1`，`bernoulli (2 * j) / (2 * j)` 是 `p`-局部整的。 -/
theorem isLocalInt_bernoulli_div_two_mul {p j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hj2 : 2 * j < p - 1) :
    IsLocalInt p (bernoulli (2 * j) / (2 * (j : ℚ))) := by
  have hB : IsLocalInt p (bernoulli (2 * j)) := isLocalInt_bernoulli_of_lt hp hj1 hj2
  have hnot : ¬ (p : ℤ) ∣ (2 * (j : ℤ)) := by
    intro hdvd
    have hnat : p ∣ 2 * j := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
    have : p ≤ 2 * j := Nat.le_of_dvd (by omega) hnat
    omega
  have hinv : IsLocalInt p (1 / (2 * (j : ℚ))) :=
    isLocalInt_of_eq_div hp (a := 1) (b := 2 * (j : ℤ)) hnot (by push_cast; rfl)
  rw [div_eq_mul_one_div]
  exact isLocalInt_mul hp hB hinv

/-- `bMod p j` 与 `localModPHom` 的精确等同性，且 `bMod p j = ratModP p (B_{2j}) * (2j)⁻¹`。 -/
theorem bMod_eq_ratModP_mul_inv {p j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hj2 : 2 * j < p - 1) :
    bMod p j = ratModP p (bernoulli (2 * j)) * ((2 * (j : ZMod p)))⁻¹ := by
  have hB : IsLocalInt p (bernoulli (2 * j)) := isLocalInt_bernoulli_of_lt hp hj1 hj2
  have hnot : ¬ (p : ℤ) ∣ (2 * (j : ℤ)) := by
    intro hdvd
    have : p ≤ 2 * j := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (by simpa using hdvd))
    omega
  have hinv_int : IsLocalInt p ((1 : ℚ) / ((2 * (j : ℤ) : ℤ) : ℚ)) :=
    isLocalInt_of_eq_div hp (a := 1) (b := 2 * (j : ℤ)) hnot (by simp)
  unfold bMod
  have hrew : bernoulli (2 * j) / (2 * (j : ℚ)) =
      bernoulli (2 * j) * ((1 : ℚ) / ((2 * (j : ℤ) : ℤ) : ℚ)) := by
    push_cast; ring
  have hinv_mod : ratModP p ((1 : ℚ) / ((2 * (j : ℤ) : ℤ) : ℚ)) = ((2 * (j : ZMod p)))⁻¹ := by
    simpa using ratModP_div_of_not_dvd hp (a := 1) (b := 2 * (j : ℤ)) hnot
  rw [hrew, ratModP_mul hp hB hinv_int, hinv_mod]

/-- `bMod p j = 0` 当且仅当 `(p : ℤ) ∣ (bernoulli (2 * j)).num`（即 `2j` 是 `p` 的不规则指标）。 -/
theorem bMod_eq_zero_iff_dvd_bernoulli_num {p j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hj2 : 2 * j < p - 1) :
    bMod p j = 0 ↔ (p : ℤ) ∣ (bernoulli (2 * j)).num := by
  have : Fact p.Prime := ⟨hp⟩
  rw [bMod_eq_ratModP_mul_inv hp hj1 hj2]
  have h2j_ne : (2 * (j : ZMod p)) ≠ 0 := by
    have : ((2 * j : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (2 * j) p).mp h0)
      omega
    simpa using this
  have hB : IsLocalInt p (bernoulli (2 * j)) := isLocalInt_bernoulli_of_lt hp hj1 hj2
  have hden_ne : ((bernoulli (2 * j)).den : ZMod p) ≠ 0 :=
    fun h0 => hB ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  unfold ratModP
  rw [mul_assoc, mul_eq_zero]
  simp only [inv_ne_zero hden_ne, inv_ne_zero h2j_ne, mul_eq_zero, or_false]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ p

/-- Clausen 边界极点余项有理数 `wRat p = (p * B_{p - 1} + 1) / p` 及其模 `p` 约化 `wMod p`。 -/
def wRat (p : ℕ) : ℚ :=
  ((p : ℚ) * bernoulli (p - 1) + 1) / (p : ℚ)

def wMod (p : ℕ) : ZMod p :=
  ratModP p (wRat p)

theorem isLocalInt_wRat {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    IsLocalInt p (wRat p) := by
  have hz : IsLocalZeroMod p ((p : ℚ) * bernoulli (p - 1) + 1) :=
    isLocalZeroMod_mul_bernoulli_pred_add_one hp hp3
  rcases hz with ⟨hden, ⟨u, hu⟩⟩
  have hnot_b : ¬ (p : ℤ) ∣ (((p : ℚ) * bernoulli (p - 1) + 1).den : ℤ) := by
    exact_mod_cast hden
  apply isLocalInt_of_eq_div hp (a := u) (b := (((p : ℚ) * bernoulli (p - 1) + 1).den : ℤ)) hnot_b
  unfold wRat
  conv_lhs => lhs; rw [← Rat.num_div_den ((p : ℚ) * bernoulli (p - 1) + 1)]
  rw [hu]
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hd_ne : ((((p : ℚ) * bernoulli (p - 1) + 1).den : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((p : ℚ) * bernoulli (p - 1) + 1).den_nz
  push_cast
  field_simp [hp_ne, hd_ne]

/-- **本原离散傅里叶展开引理（`12` 号报告式 1.8）**：
对任意素数 `p ≥ 5` 和任意 `1 ≤ a ≤ p - 1`，在 `ZMod p` 中恒有：
`bHat p (a : ZMod p) = (fermatQuot p a : ZMod p) + (2 * (a : ZMod p))⁻¹ + wMod p - 1`！ -/
theorem bHat_eq_fermatQuot_add_inv_add_wMod {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha1 : 1 ≤ a) (hap : a < p) :
    bHat p (a : ZMod p) =
      (fermatQuot p (a : ℤ) : ZMod p) + (2 * (a : ZMod p))⁻¹ + wMod p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  let m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by rcases hodd_p with ⟨s, hs⟩; omega
  have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ha_zmod_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd ha1 ((ZMod.natCast_eq_zero_iff a p).mp h0)
    omega
  -- 1. 取 Faulhaber 恒等式 sum_range_pow a (p - 1)，拆出 i = p - 1, i = 0, i = 1 与 2 ≤ i < p - 1
  have hfaul := sum_range_pow a (p - 1)
  have hp1_add : p - 1 + 1 = p := by omega
  have hp1_rat : (((p - 1 : ℕ) : ℚ) + 1) = (p : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hp1_add, hp1_rat] at hfaul
  -- 拆出右端顶项 i = p - 1
  have hrange_top : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega
  rw [hrange_top, Finset.sum_insert (by simp)] at hfaul
  -- 拆出 i = 0 与 i = 1
  have hrange_bot : Finset.range (p - 1) = insert 0 (insert 1 (Finset.Ico 2 (p - 1))) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange_bot, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hfaul
  -- 化简边界三项的和：(i = p - 1) + (i = 0) + (i = 1)
  have hnot_pa : ¬ (p : ℤ) ∣ (a : ℤ) := by
    intro hdvd
    have := Nat.le_of_dvd ha1 (Int.natCast_dvd_natCast.mp hdvd)
    omega
  have hfq_a := pow_pred_sub_one_eq_mul_fermatQuot hp hnot_pa
  have hfq_rat : ((a : ℚ) ^ (p - 1) - 1) / (p : ℚ) = (fermatQuot p (a : ℤ) : ℚ) := by
    have h1 : ((a : ℚ) ^ (p - 1) - 1) = (p : ℚ) * (fermatQuot p (a : ℤ) : ℚ) := by
      exact_mod_cast hfq_a
    rw [h1]
    field_simp [hp_ne_rat]
  have hboundary_eq :
      bernoulli (p - 1) * (Nat.choose p (p - 1) : ℚ) * (a : ℚ) ^ (p - (p - 1)) / (p : ℚ) +
        (bernoulli 0 * (Nat.choose p 0 : ℚ) * (a : ℚ) ^ (p - 0) / (p : ℚ) +
          bernoulli 1 * (Nat.choose p 1 : ℚ) * (a : ℚ) ^ (p - 1) / (p : ℚ)) =
      (a : ℚ) * ((fermatQuot p (a : ℤ) : ℚ) + wRat p) +
        ((-1 : ℚ) / 2) * (a : ℚ) ^ (p - 1) := by
    have hsub1 : p - (p - 1) = 1 := by omega
    have hcp1 : Nat.choose p (p - 1) = p := by
      have hp_eq : p = (p - 1) + 1 := by omega
      nth_rw 1 [hp_eq]
      rw [Nat.choose_succ_self_right (p - 1), ← hp_eq]
    rw [hsub1, hcp1, Nat.choose_zero_right, Nat.sub_zero, Nat.choose_one_right,
      bernoulli_zero, bernoulli_one]
    unfold wRat
    rw [← hfq_rat]
    have hap_pow : (a : ℚ) ^ p = (a : ℚ) * (a : ℚ) ^ (p - 1) := by
      have hp_eq : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp_eq, pow_succ]
      ring
    rw [hap_pow]
    field_simp [hp_ne_rat]
    ring
  -- 化简中间项 2 ≤ i < p - 1：仅偶指标 i = 2j (1 ≤ j < m) 非零
  have hmid_eq :
      (∑ i ∈ Finset.Ico 2 (p - 1),
          bernoulli i * (Nat.choose p i : ℚ) * (a : ℚ) ^ (p - i) / (p : ℚ)) =
        ∑ j ∈ Finset.Ico 1 m,
          bernoulli (2 * j) * ((Nat.choose p (2 * j) / p : ℕ) : ℚ) *
            (a : ℚ) ^ (p - 2 * j) := by
    have hvanish : ∀ i ∈ Finset.Ico 2 (p - 1), ¬ Even i →
        bernoulli i * (Nat.choose p i : ℚ) * (a : ℚ) ^ (p - i) / (p : ℚ) = 0 := by
      intro i hi hnot_ev
      rw [Finset.mem_Ico] at hi
      have hodd_i : Odd i := Nat.not_even_iff_odd.mp hnot_ev
      rw [bernoulli_eq_zero_of_odd hodd_i (by omega)]
      ring
    rw [← Finset.sum_filter_of_ne (p := Even)
      (fun i hi hne => by by_contra hnot; exact hne (hvanish i hi hnot))]
    refine Finset.sum_nbij' (fun i => i / 2) (fun j => 2 * j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      rcases hi with ⟨⟨hi1, hi2⟩, ⟨j, rfl⟩⟩; omega
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_filter] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
    · intro i hi
      simp only [Finset.mem_filter] at hi
      rcases hi.2 with ⟨j, rfl⟩; omega
    · intro j _; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      rcases hi with ⟨⟨hi1, hi2⟩, ⟨j, rfl⟩⟩
      have hdiv : (j + j) / 2 = j := by omega
      have h2j_eq : j + j = 2 * j := by ring
      rw [hdiv, h2j_eq]
      have hdvd : p ∣ Nat.choose p (2 * j) := hp.dvd_choose_self (by omega) (by omega)
      have hchoose_q : (Nat.choose p (2 * j) : ℚ) =
          (p : ℚ) * ((Nat.choose p (2 * j) / p : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hchoose_q]
      field_simp [hp_ne_rat]
  have hfaul_clean :
      (∑ r ∈ Finset.range a, (r : ℚ) ^ (p - 1)) =
        ((a : ℚ) * ((fermatQuot p (a : ℤ) : ℚ) + wRat p) +
          ((-1 : ℚ) / 2) * (a : ℚ) ^ (p - 1)) +
        ∑ j ∈ Finset.Ico 1 m,
          bernoulli (2 * j) * ((Nat.choose p (2 * j) / p : ℕ) : ℚ) *
            (a : ℚ) ^ (p - 2 * j) := by
    linarith [hfaul, hboundary_eq, hmid_eq]
  -- 2. 两端各项均为 IsLocalInt p，应用环同态 ratModP p 投射到 ZMod p
  have hlhs_mod : ratModP p (∑ r ∈ Finset.range a, (r : ℚ) ^ (p - 1)) = (a : ZMod p) - 1 := by
    have hrange_a : Finset.range a = insert 0 (Finset.Ico 1 a) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hsum_nat : (∑ r ∈ Finset.range a, (r : ℚ) ^ (p - 1)) =
        ((∑ r ∈ Finset.Ico 1 a, r ^ (p - 1) : ℕ) : ℚ) := by
      rw [hrange_a, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
      push_cast; rfl
    rw [hsum_nat, ratModP_natCast hp]
    push_cast
    have hones : (∑ r ∈ Finset.Ico 1 a, (r : ZMod p) ^ (p - 1)) =
        ∑ _r ∈ Finset.Ico 1 a, (1 : ZMod p) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_Ico] at hr
      have hr_ne : (r : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd hr.1 ((ZMod.natCast_eq_zero_iff r p).mp h0)
        omega
      exact ZMod.pow_card_sub_one_eq_one hr_ne
    rw [hones, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub ha1, Nat.cast_one]
  have hb1_int : IsLocalInt p ((a : ℚ) * ((fermatQuot p (a : ℤ) : ℚ) + wRat p)) :=
    isLocalInt_mul hp (by simpa using isLocalInt_intCast hp (a : ℤ))
      (isLocalInt_add hp (isLocalInt_intCast hp _) (isLocalInt_wRat hp (by omega)))
  have hnot_p2 : ¬ (p : ℤ) ∣ 2 := by
    intro hdvd
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
    omega
  have hhalf_int : IsLocalInt p ((-1 : ℚ) / 2) :=
    isLocalInt_of_eq_div hp (a := -1) (b := 2) hnot_p2 (by norm_num)
  have hapow_int : IsLocalInt p ((a : ℚ) ^ (p - 1)) := by
    simpa using isLocalInt_intCast hp ((a : ℤ) ^ (p - 1))
  have hb2_int : IsLocalInt p (((-1 : ℚ) / 2) * (a : ℚ) ^ (p - 1)) :=
    isLocalInt_mul hp hhalf_int hapow_int
  have hmid_term_int : ∀ j ∈ Finset.Ico 1 m,
      IsLocalInt p (bernoulli (2 * j) * ((Nat.choose p (2 * j) / p : ℕ) : ℚ) *
        (a : ℚ) ^ (p - 2 * j)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h2j_lt : 2 * j < p - 1 := by linarith [hj.2, h2m]
    exact isLocalInt_mul hp
      (isLocalInt_mul hp (isLocalInt_bernoulli_of_lt hp hj.1 h2j_lt)
        (by simpa only [Int.cast_natCast] using
          isLocalInt_intCast hp ((Nat.choose p (2 * j) / p : ℕ) : ℤ)))
      (by simpa using isLocalInt_intCast hp ((a : ℤ) ^ (p - 2 * j)))
  have hrhs_mod := congrArg (ratModP p) hfaul_clean
  rw [hlhs_mod, ratModP_add hp (isLocalInt_add hp hb1_int hb2_int)
      (isLocalInt_sum hp (Finset.Ico 1 m) _ hmid_term_int),
    ratModP_add hp hb1_int hb2_int,
    ratModP_mul hp (by simpa using isLocalInt_intCast hp (a : ℤ))
      (isLocalInt_add hp (isLocalInt_intCast hp _) (isLocalInt_wRat hp (by omega))),
    ratModP_add hp (isLocalInt_intCast hp _) (isLocalInt_wRat hp (by omega)),
    ratModP_natCast hp a, ratModP_intCast hp (fermatQuot p (a : ℤ)),
    ratModP_mul hp hhalf_int hapow_int,
    ratModP_sum hp (Finset.Ico 1 m) _ hmid_term_int] at hrhs_mod
  have hhalf_mod : ratModP p ((-1 : ℚ) / 2) = - ((2 : ZMod p))⁻¹ := by
    have h := ratModP_div_of_not_dvd hp (a := -1) (b := 2) hnot_p2
    push_cast at h
    simpa using h
  have hapow_mod : ratModP p ((a : ℚ) ^ (p - 1)) = 1 := by
    have h1 : ((a : ℚ) ^ (p - 1)) = ((a ^ (p - 1) : ℕ) : ℚ) := by push_cast; rfl
    rw [h1, ratModP_natCast hp, Nat.cast_pow]
    exact ZMod.pow_card_sub_one_eq_one ha_zmod_ne
  have hmid_mod :
      (∑ j ∈ Finset.Ico 1 m,
          ratModP p (bernoulli (2 * j) * ((Nat.choose p (2 * j) / p : ℕ) : ℚ) *
            (a : ℚ) ^ (p - 2 * j))) =
        - (a : ZMod p) * bHat p (a : ZMod p) := by
    unfold bHat
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h2j_lt : 2 * j < p - 1 := by linarith [hj.2, h2m]
    have hB : IsLocalInt p (bernoulli (2 * j)) := isLocalInt_bernoulli_of_lt hp hj.1 h2j_lt
    have hC : IsLocalInt p ((Nat.choose p (2 * j) / p : ℕ) : ℚ) := by
      simpa only [Int.cast_natCast] using
        isLocalInt_intCast hp ((Nat.choose p (2 * j) / p : ℕ) : ℤ)
    have hA : IsLocalInt p ((a : ℚ) ^ (p - 2 * j)) := by
      simpa using isLocalInt_intCast hp ((a : ℤ) ^ (p - 2 * j))
    rw [ratModP_mul hp (isLocalInt_mul hp hB hC) hA, ratModP_mul hp hB hC,
      ratModP_natCast hp (Nat.choose p (2 * j) / p)]
    have hA_mod : ratModP p ((a : ℚ) ^ (p - 2 * j)) =
        (a : ZMod p) * (a : ZMod p) ^ (p - 1 - 2 * j) := by
      have h1 : ((a : ℚ) ^ (p - 2 * j)) = ((a ^ (p - 2 * j) : ℕ) : ℚ) := by push_cast; rfl
      rw [h1, ratModP_natCast hp, Nat.cast_pow]
      have hexp : p - 2 * j = (p - 1 - 2 * j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hA_mod, choose_div_prime_zmod hp (by omega) (by omega)]
    have hodd_2jm1 : Odd (2 * j - 1) := ⟨j - 1, by omega⟩
    rw [Odd.neg_one_pow hodd_2jm1, bMod_eq_ratModP_mul_inv hp hj.1 h2j_lt]
    push_cast
    ring
  rw [hhalf_mod, hapow_mod, hmid_mod] at hrhs_mod
  change (a : ZMod p) - 1 =
      ((a : ZMod p) * ((fermatQuot p (a : ℤ) : ZMod p) + wMod p) + (-((2 : ZMod p))⁻¹ * 1)) +
        (-(a : ZMod p) * bHat p (a : ZMod p)) at hrhs_mod
  -- 3. 两边同乘 a⁻¹ 解出 bHat p a
  apply mul_left_cancel₀ ha_zmod_ne
  have h2_ne : (2 : ZMod p) ≠ 0 :=
    fun h0 => hnot_p2 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0))
  have h2a_inv : (a : ZMod p) * (2 * (a : ZMod p))⁻¹ = ((2 : ZMod p))⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ ha_zmod_ne, one_mul]
  calc
    (a : ZMod p) * bHat p (a : ZMod p)
        = (a : ZMod p) * ((fermatQuot p (a : ℤ) : ZMod p) + wMod p) - ((2 : ZMod p))⁻¹ -
            ((a : ZMod p) - 1) := by
          linear_combination hrhs_mod
    _ = (a : ZMod p) * (fermatQuot p (a : ℤ) : ZMod p) + ((2 : ZMod p))⁻¹ +
          (a : ZMod p) * wMod p - (a : ZMod p) := by
          field_simp [h2_ne]
          ring
    _ = (a : ZMod p) * ((fermatQuot p (a : ℤ) : ZMod p) + (2 * (a : ZMod p))⁻¹ + wMod p - 1) := by
          rw [← h2a_inv]
          ring

/- ## 3. 倍角平移差消 `w_p` 双分段公式 -/

/-- Fermat 商的乘法对数律：当 `p ∤ a` 且 `p ∤ b` 时，
`(fermatQuot p (a * b) : ZMod p) = (fermatQuot p a : ZMod p) + (fermatQuot p b : ZMod p)`。 -/
theorem fermatQuot_mul_zmod {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    (fermatQuot p (a * b) : ZMod p) =
      (fermatQuot p a : ZMod p) + (fermatQuot p b : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hab : ¬ (p : ℤ) ∣ a * b := fun h => (hp_int.dvd_or_dvd h).elim ha hb
  have h1 := pow_pred_sub_one_eq_mul_fermatQuot hp ha
  have h2 := pow_pred_sub_one_eq_mul_fermatQuot hp hb
  have h12 := pow_pred_sub_one_eq_mul_fermatQuot hp hab
  have halg : (p : ℤ) * fermatQuot p (a * b) =
      (p : ℤ) * (a ^ (p - 1) * fermatQuot p b + fermatQuot p a) := by
    calc
      (p : ℤ) * fermatQuot p (a * b)
          = (a * b) ^ (p - 1) - 1 := h12.symm
      _ = a ^ (p - 1) * (b ^ (p - 1) - 1) + (a ^ (p - 1) - 1) := by
            rw [mul_pow]; ring
      _ = a ^ (p - 1) * ((p : ℤ) * fermatQuot p b) + (p : ℤ) * fermatQuot p a := by
            rw [h1, h2]
      _ = (p : ℤ) * (a ^ (p - 1) * fermatQuot p b + fermatQuot p a) := by ring
  have hint := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) halg
  have hz := congrArg (Int.cast : ℤ → ZMod p) hint
  push_cast at hz
  have ha_ne : (a : ZMod p) ≠ 0 :=
    fun h0 => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  rw [ZMod.pow_card_sub_one_eq_one ha_ne, one_mul, add_comm] at hz
  exact hz

/-- Fermat 商的负平移一阶射流律：当 `p ≥ 3` 且 `p ∤ w` 时，
`(fermatQuot p (w - p) : ZMod p) = (fermatQuot p w : ZMod p) + ((w : ZMod p))⁻¹`。 -/
theorem fermatQuot_sub_prime_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {w : ℤ}
    (hw : ¬ (p : ℤ) ∣ w) :
    (fermatQuot p (w - (p : ℤ)) : ZMod p) =
      (fermatQuot p w : ZMod p) + ((w : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hwp : ¬ (p : ℤ) ∣ (w - (p : ℤ)) := by
    intro hdvd
    exact hw (by simpa using dvd_add hdvd (dvd_refl (p : ℤ)))
  have hjet := sq_dvd_pow_sub_first_jet_gen (q := (p : ℤ)) (a := w - (p : ℤ))
    (w := w) (u := -1) (by ring) (n := p - 1) (by omega)
  rcases hjet with ⟨t, ht⟩
  have h1 := pow_pred_sub_one_eq_mul_fermatQuot hp hw
  have h2 := pow_pred_sub_one_eq_mul_fermatQuot hp hwp
  have hmul : (p : ℤ) * fermatQuot p (w - (p : ℤ)) =
      (p : ℤ) * (fermatQuot p w - ((p - 1 : ℕ) : ℤ) * w ^ (p - 2) + (p : ℤ) * t) := by
    have hexp_sub : p - 1 - 1 = p - 2 := by omega
    rw [hexp_sub] at ht
    calc
      (p : ℤ) * fermatQuot p (w - (p : ℤ))
          = (w - (p : ℤ)) ^ (p - 1) - 1 := h2.symm
      _ = ((w - (p : ℤ)) ^ (p - 1) - w ^ (p - 1) -
            ((p - 1 : ℕ) : ℤ) * (p : ℤ) * w ^ (p - 2) * (-1)) +
            (w ^ (p - 1) - 1) + ((p - 1 : ℕ) : ℤ) * (p : ℤ) * w ^ (p - 2) * (-1) := by ring
      _ = (p : ℤ) ^ 2 * t + (p : ℤ) * fermatQuot p w +
            ((p - 1 : ℕ) : ℤ) * (p : ℤ) * w ^ (p - 2) * (-1) := by rw [ht, h1]
      _ = (p : ℤ) * (fermatQuot p w - ((p - 1 : ℕ) : ℤ) * w ^ (p - 2) + (p : ℤ) * t) := by ring
  have hint := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hmul
  have hz := congrArg (Int.cast : ℤ → ZMod p) hint
  push_cast at hz
  have hpm1_mod : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hw_ne : (w : ZMod p) ≠ 0 :=
    fun h0 => hw ((ZMod.intCast_zmod_eq_zero_iff_dvd w p).mp h0)
  have hw_pow : (w : ZMod p) ^ (p - 2) = ((w : ZMod p))⁻¹ := by
    apply mul_left_cancel₀ hw_ne
    have hexp : p - 1 = (p - 2) + 1 := by omega
    calc
      (w : ZMod p) * (w : ZMod p) ^ (p - 2) = (w : ZMod p) ^ (p - 1) := by
        rw [hexp, pow_succ]; ring
      _ = 1 := ZMod.pow_card_sub_one_eq_one hw_ne
      _ = (w : ZMod p) * ((w : ZMod p))⁻¹ := (mul_inv_cancel₀ hw_ne).symm
  rw [ZMod.natCast_self, zero_mul, add_zero, hpm1_mod, hw_pow] at hz
  calc
    (fermatQuot p (w - (p : ℤ)) : ZMod p)
        = (fermatQuot p w : ZMod p) - (-1) * ((w : ZMod p))⁻¹ := hz
    _ = (fermatQuot p w : ZMod p) + ((w : ZMod p))⁻¹ := by ring

/-- **核心定理 2A（左半区间 `1 ≤ a ≤ (p - 1) / 2` 倍角平移差公式）**：
对任意素数 `p ≥ 5` 与 `1 ≤ a ≤ (p - 1) / 2`，在 `ZMod p` 中恒有：
`bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p) = (fermatQuotTwo p : ZMod p) - (4 * (a : ZMod p))⁻¹`！ -/
theorem bHat_double_sub_of_le_half {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha_le : a ≤ (p - 1) / 2) :
    bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p) =
      (fermatQuotTwo p : ZMod p) - (4 * (a : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have h2a_lt : 2 * a < p := by omega
  have hap : a < p := by omega
  have h1 := bHat_eq_fermatQuot_add_inv_add_wMod hp hp5 (a := 2 * a) (by omega) h2a_lt
  have h2 := bHat_eq_fermatQuot_add_inv_add_wMod hp hp5 (a := a) ha1 hap
  have hcast2a : ((2 * a : ℕ) : ZMod p) = 2 * (a : ZMod p) := by push_cast; rfl
  rw [hcast2a] at h1
  rw [h1, h2]
  have hnot_2 : ¬ (p : ℤ) ∣ 2 := by
    intro hdvd
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
    omega
  have hnot_a : ¬ (p : ℤ) ∣ (a : ℤ) := by
    intro hdvd
    have := Nat.le_of_dvd ha1 (Int.natCast_dvd_natCast.mp hdvd)
    omega
  have hfq_mul : (fermatQuot p ((2 * a : ℕ) : ℤ) : ZMod p) =
      (fermatQuotTwo p : ZMod p) + (fermatQuot p (a : ℤ) : ZMod p) := by
    have hmul_int : ((2 * a : ℕ) : ℤ) = 2 * (a : ℤ) := by push_cast; rfl
    rw [hmul_int, fermatQuot_mul_zmod hp hnot_2 hnot_a, fermatQuotTwo_eq]
  rw [hfq_mul]
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd ha1 ((ZMod.natCast_eq_zero_iff a p).mp h0)
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have h4_eq : (4 : ZMod p) = 2 * 2 := by norm_num
  have hinv_diff : (2 * (2 * (a : ZMod p)))⁻¹ - (2 * (a : ZMod p))⁻¹ =
      - (4 * (a : ZMod p))⁻¹ := by
    rw [h4_eq]
    field_simp [ha_ne, h2_ne]
    ring
  linear_combination hinv_diff

/-- **核心定理 2B（右半区间 `(p - 1) / 2 + 1 ≤ a ≤ p - 1` 倍角平移差公式）**：
对任意素数 `p ≥ 5` 与 `(p - 1) / 2 + 1 ≤ a ≤ p - 1`，在 `ZMod p` 中恒有：
`bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p) = (fermatQuotTwo p : ZMod p) + (4 * (a : ZMod p))⁻¹`！ -/
theorem bHat_double_sub_of_gt_half {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha_gt : (p - 1) / 2 + 1 ≤ a) (hap : a < p) :
    bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p) =
      (fermatQuotTwo p : ZMod p) + (4 * (a : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have h2a_gt_p : p < 2 * a := by
    rcases hodd_p with ⟨s, hs⟩; omega
  let a₂ : ℕ := 2 * a - p
  have ha₂1 : 1 ≤ a₂ := by omega
  have ha₂p : a₂ < p := by omega
  have ha1 : 1 ≤ a := by omega
  have hcast_a₂ : (a₂ : ZMod p) = 2 * (a : ZMod p) := by
    dsimp [a₂]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  have h1 := bHat_eq_fermatQuot_add_inv_add_wMod hp hp5 (a := a₂) ha₂1 ha₂p
  have h2 := bHat_eq_fermatQuot_add_inv_add_wMod hp hp5 (a := a) ha1 hap
  rw [hcast_a₂] at h1
  rw [h1, h2]
  have hnot_2 : ¬ (p : ℤ) ∣ 2 := by
    intro hdvd
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
    omega
  have hnot_a : ¬ (p : ℤ) ∣ (a : ℤ) := by
    intro hdvd
    have := Nat.le_of_dvd ha1 (Int.natCast_dvd_natCast.mp hdvd)
    omega
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_2a : ¬ (p : ℤ) ∣ (2 * (a : ℤ)) :=
    fun h => (hp_int.dvd_or_dvd h).elim hnot_2 hnot_a
  have hfq_a₂ : (fermatQuot p (a₂ : ℤ) : ZMod p) =
      (fermatQuotTwo p : ZMod p) + (fermatQuot p (a : ℤ) : ZMod p) +
        (2 * (a : ZMod p))⁻¹ := by
    have ha₂_int : (a₂ : ℤ) = 2 * (a : ℤ) - (p : ℤ) := by
      dsimp [a₂]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    rw [ha₂_int, fermatQuot_sub_prime_zmod hp (by omega) hnot_2a,
      fermatQuot_mul_zmod hp hnot_2 hnot_a, fermatQuotTwo_eq]
    push_cast
    rfl
  rw [hfq_a₂]
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd ha1 ((ZMod.natCast_eq_zero_iff a p).mp h0)
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have h4_eq : (4 : ZMod p) = 2 * 2 := by norm_num
  have hinv_add : (2 * (a : ZMod p))⁻¹ + (2 * (2 * (a : ZMod p)))⁻¹ - (2 * (a : ZMod p))⁻¹ =
      (4 * (a : ZMod p))⁻¹ := by
    rw [h4_eq]
    field_simp [ha_ne, h2_ne]
    ring
  linear_combination hinv_add

/- ## 4. Parseval 特征正交性、Raabe–Parseval–Wieferich 主定理与 Wieferich 素数判据 -/

/-- `ZMod p` 上非零元的偶次幂和消失引理：对 `p ≥ 5` 及 `1 ≤ r`、`2 * r ≤ p - 3`，
恒有 `∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ (2 * r) = 0`。 -/
theorem sum_Ico_even_pow_zmod_eq_zero {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ p - 3) :
    (∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ (2 * r)) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sum_Ico_zmod_eq_sum_univ_erase_zero (fun x => x ^ (2 * r))]
  obtain ⟨g, hg1, _hgp, hg_pow⟩ := exists_unit_pow_two_mul_ne_one hp hp5 hr1 hr2
  have hg_ne : (g : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd hg1 ((ZMod.natCast_eq_zero_iff g p).mp h0)
    omega
  have hshift := sum_univ_erase_zero_mul_left hg_ne (fun x : ZMod p => x ^ (2 * r))
  have hmul : (∑ x ∈ Finset.univ.erase (0 : ZMod p), ((g : ZMod p) * x) ^ (2 * r)) =
      (g : ZMod p) ^ (2 * r) * ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (2 * r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_pow]
  rw [hmul] at hshift
  have hdiff : ((g : ZMod p) ^ (2 * r) - 1) *
      (∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (2 * r)) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hg_pow)

/-- 当 `p ≥ 5` 时，`∑ a ∈ Finset.Ico 1 p, ((a : ZMod p)⁻¹) ^ 2 = 0`。 -/
theorem sum_Ico_inv_sq_zmod_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∑ a ∈ Finset.Ico 1 p, (((a : ZMod p))⁻¹) ^ 2) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  let r := (p - 3) / 2
  have hr1 : 1 ≤ r := by rcases hodd_p with ⟨s, hs⟩; omega
  have h2r : 2 * r = p - 3 := by rcases hodd_p with ⟨s, hs⟩; omega
  have heq : (∑ a ∈ Finset.Ico 1 p, (((a : ZMod p))⁻¹) ^ 2) =
      ∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ (2 * r) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_Ico] at ha
    have ha_ne : (a : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd ha.1 ((ZMod.natCast_eq_zero_iff a p).mp h0)
      omega
    have ha2_ne : (a : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 ha_ne
    apply mul_left_cancel₀ ha2_ne
    rw [inv_pow, mul_inv_cancel₀ ha2_ne, ← pow_add, h2r]
    have hexp : 2 + (p - 3) = p - 1 := by omega
    rw [hexp, ZMod.pow_card_sub_one_eq_one ha_ne]
  rw [heq]
  exact sum_Ico_even_pow_zmod_eq_zero hp hp5 hr1 (by omega)

/-- 离散傅里叶偶特征双线性内积引理：对 `p ≥ 5`（`m = (p - 1) / 2`）及任意系数 `c : ℕ → ZMod p`，
`∑ a ∈ Finset.Ico 1 p, (∑ j ∈ Finset.Ico 1 m, c j * a^(p - 1 - 2j)) * bHat p a = - ∑ j ∈ Finset.Ico 1 m, c j * bMod p (m - j)`。 -/
theorem sum_Ico_fourier_inner_bHat {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (c : ℕ → ZMod p) :
    (∑ a ∈ Finset.Ico 1 p,
        (∑ j ∈ Finset.Ico 1 ((p - 1) / 2), c j * (a : ZMod p) ^ (p - 1 - 2 * j)) *
          bHat p (a : ZMod p)) =
      - ∑ j ∈ Finset.Ico 1 ((p - 1) / 2), c j * bMod p ((p - 1) / 2 - j) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  let m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by rcases hodd_p with ⟨s, hs⟩; omega
  unfold bHat
  -- 展开双线性积并交换求和次序：a 在内层，(j, k) 在外层
  have hexpand :
      (∑ a ∈ Finset.Ico 1 p,
          (∑ j ∈ Finset.Ico 1 m, c j * (a : ZMod p) ^ (p - 1 - 2 * j)) *
            (∑ k ∈ Finset.Ico 1 m, bMod p k * (a : ZMod p) ^ (p - 1 - 2 * k))) =
        ∑ j ∈ Finset.Ico 1 m, ∑ k ∈ Finset.Ico 1 m,
          c j * bMod p k *
            (∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ ((p - 1 - 2 * j) + (p - 1 - 2 * k))) := by
    trans (∑ a ∈ Finset.Ico 1 p, ∑ j ∈ Finset.Ico 1 m, ∑ k ∈ Finset.Ico 1 m,
        c j * bMod p k * (a : ZMod p) ^ ((p - 1 - 2 * j) + (p - 1 - 2 * k)))
    · apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add]
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum]
  change (∑ a ∈ Finset.Ico 1 p,
      (∑ j ∈ Finset.Ico 1 m, c j * (a : ZMod p) ^ (p - 1 - 2 * j)) *
        (∑ k ∈ Finset.Ico 1 m, bMod p k * (a : ZMod p) ^ (p - 1 - 2 * k))) =
    - ∑ j ∈ Finset.Ico 1 m, c j * bMod p (m - j)
  rw [hexpand, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  have hmj_mem : m - j ∈ Finset.Ico 1 m := by
    rw [Finset.mem_Ico]; omega
  rw [Finset.sum_eq_single (m - j)]
  · -- 对角项 k = m - j：指数恰好为 p - 1，求和得 p - 1 = -1
    have hexp_diag : (p - 1 - 2 * j) + (p - 1 - 2 * (m - j)) = p - 1 := by omega
    rw [hexp_diag]
    have hsum_one : (∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ (p - 1)) = -1 := by
      have hones : (∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ (p - 1)) =
          ∑ _a ∈ Finset.Ico 1 p, (1 : ZMod p) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mem_Ico] at ha
        have ha_ne : (a : ZMod p) ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd ha.1 ((ZMod.natCast_eq_zero_iff a p).mp h0)
          omega
        exact ZMod.pow_card_sub_one_eq_one ha_ne
      rw [hones, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hsum_one]
    ring
  · -- 非对角项 k ≠ m - j：内层偶次幂和恒等于 0
    intro k hk hkne
    rw [Finset.mem_Ico] at hk
    have dinner_zero :
        (∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ ((p - 1 - 2 * j) + (p - 1 - 2 * k))) = 0 := by
      by_cases hlt : j + k < m
      · let r := m - (j + k)
        have hr1 : 1 ≤ r := by omega
        have h2r_le : 2 * r ≤ p - 3 := by omega
        have hexp_split : (p - 1 - 2 * j) + (p - 1 - 2 * k) = (p - 1) + 2 * r := by omega
        have hred : (∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ ((p - 1 - 2 * j) + (p - 1 - 2 * k))) =
            ∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ (2 * r) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mem_Ico] at ha
          have ha_ne : (a : ZMod p) ≠ 0 := by
            intro h0
            have := Nat.le_of_dvd ha.1 ((ZMod.natCast_eq_zero_iff a p).mp h0)
            omega
          rw [hexp_split, pow_add, ZMod.pow_card_sub_one_eq_one ha_ne, one_mul]
        rw [hred]
        exact sum_Ico_even_pow_zmod_eq_zero hp hp5 hr1 h2r_le
      · have hgt : m < j + k := by omega
        let r := p - 1 - (j + k)
        have hr1 : 1 ≤ r := by omega
        have h2r_le : 2 * r ≤ p - 3 := by omega
        have hexp_eq : (p - 1 - 2 * j) + (p - 1 - 2 * k) = 2 * r := by omega
        rw [hexp_eq]
        exact sum_Ico_even_pow_zmod_eq_zero hp hp5 hr1 h2r_le
    rw [dinner_zero, mul_zero]
  · intro hnot
    exact absurd hmj_mem hnot

/-- **核心主定理 3（Raabe–Parseval–Wieferich 极点二次闭合同余定理，`12` 号报告定理 1.3 式 1.7）**：
对一切素数 `p ≥ 5`，在 `ZMod p` 中恒有精确二次闭合恒等式：
`∑ j ∈ Finset.Ico 1 ((p - 1) / 2), (1 - ((2 : ZMod p) ^ (2 * j))⁻¹) * bMod p j * bMod p ((p - 1) / 2 - j) =
  - ((2 : ZMod p))⁻¹ * (fermatQuotTwo p : ZMod p) ^ 2`！ -/
theorem raabe_parseval_wieferich_quadratic {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∑ j ∈ Finset.Ico 1 ((p - 1) / 2),
        (1 - ((2 : ZMod p) ^ (2 * j))⁻¹) * bMod p j * bMod p ((p - 1) / 2 - j)) =
      - ((2 : ZMod p))⁻¹ * (fermatQuotTwo p : ZMod p) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  let m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by rcases hodd_p with ⟨s, hs⟩; omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  -- 1. Parseval 双线性展开：连接倍角差平方和与左端伯努利二次和 Q
  let Q : ZMod p := ∑ j ∈ Finset.Ico 1 m,
    (1 - ((2 : ZMod p) ^ (2 * j))⁻¹) * bMod p j * bMod p (m - j)
  have hnorm_sq :
      (∑ a ∈ Finset.Ico 1 p, (bHat p (a : ZMod p)) ^ 2) =
        - ∑ j ∈ Finset.Ico 1 m, bMod p j * bMod p (m - j) := by
    have h := sum_Ico_fourier_inner_bHat hp hp5 (fun j => bMod p j)
    simpa only [sq, bHat] using h
  have hnorm_double_sq :
      (∑ a ∈ Finset.Ico 1 p, (bHat p (2 * (a : ZMod p))) ^ 2) =
        ∑ a ∈ Finset.Ico 1 p, (bHat p (a : ZMod p)) ^ 2 := by
    rw [sum_Ico_zmod_eq_sum_univ_erase_zero (fun x => (bHat p (2 * x)) ^ 2),
      sum_Ico_zmod_eq_sum_univ_erase_zero (fun x => (bHat p x) ^ 2)]
    exact sum_univ_erase_zero_mul_left h2_ne (fun x => (bHat p x) ^ 2)
  have hcross_inner :
      (∑ a ∈ Finset.Ico 1 p, bHat p (2 * (a : ZMod p)) * bHat p (a : ZMod p)) =
        - ∑ j ∈ Finset.Ico 1 m, ((2 : ZMod p) ^ (2 * j))⁻¹ * bMod p j * bMod p (m - j) := by
    have hbHat_2a : ∀ a ∈ Finset.Ico 1 p,
        bHat p (2 * (a : ZMod p)) =
          ∑ j ∈ Finset.Ico 1 m,
            (((2 : ZMod p) ^ (2 * j))⁻¹ * bMod p j) * (a : ZMod p) ^ (p - 1 - 2 * j) := by
      intro a _
      unfold bHat
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [mul_pow]
      have h2_pow : (2 : ZMod p) ^ (p - 1 - 2 * j) = ((2 : ZMod p) ^ (2 * j))⁻¹ := by
        have h2j_ne : (2 : ZMod p) ^ (2 * j) ≠ 0 := pow_ne_zero _ h2_ne
        apply mul_left_cancel₀ h2j_ne
        rw [← pow_add, mul_inv_cancel₀ h2j_ne]
        have hexp : 2 * j + (p - 1 - 2 * j) = p - 1 := by omega
        rw [hexp]
        exact ZMod.pow_card_sub_one_eq_one h2_ne
      rw [h2_pow]
      ring
    have hcongr :
        (∑ a ∈ Finset.Ico 1 p, bHat p (2 * (a : ZMod p)) * bHat p (a : ZMod p)) =
          ∑ a ∈ Finset.Ico 1 p,
            (∑ j ∈ Finset.Ico 1 m,
              (((2 : ZMod p) ^ (2 * j))⁻¹ * bMod p j) * (a : ZMod p) ^ (p - 1 - 2 * j)) *
              bHat p (a : ZMod p) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hbHat_2a a ha]
    rw [hcongr, sum_Ico_fourier_inner_bHat hp hp5]
  have hparseval :
      (∑ a ∈ Finset.Ico 1 p, (bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p)) ^ 2) =
        -2 * Q := by
    have hsq_exp :
        (∑ a ∈ Finset.Ico 1 p, (bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p)) ^ 2) =
          (∑ a ∈ Finset.Ico 1 p, (bHat p (2 * (a : ZMod p))) ^ 2) +
            (∑ a ∈ Finset.Ico 1 p, (bHat p (a : ZMod p)) ^ 2) -
            2 * (∑ a ∈ Finset.Ico 1 p, bHat p (2 * (a : ZMod p)) * bHat p (a : ZMod p)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hsq_exp, hnorm_double_sq, hnorm_sq, hcross_inner]
    dsimp [Q]
    have hQ_sub :
        (∑ j ∈ Finset.Ico 1 m, (1 - ((2 : ZMod p) ^ (2 * j))⁻¹) * bMod p j * bMod p (m - j)) =
          (∑ j ∈ Finset.Ico 1 m, bMod p j * bMod p (m - j)) -
            (∑ j ∈ Finset.Ico 1 m, ((2 : ZMod p) ^ (2 * j))⁻¹ * bMod p j * bMod p (m - j)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hQ_sub]
    ring
  -- 2. 用分段倍角差公式与 Eisenstein 半调和数定理计算倍角差平方和 = q_p(2)^2
  let q₂ : ZMod p := (fermatQuotTwo p : ZMod p)
  have hsplit := (Finset.sum_Ico_consecutive
    (f := fun a => (bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p)) ^ 2)
    (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ p)).symm
  have hIco_m : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
    ext a; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have h4_eq : (4 : ZMod p) = 2 * 2 := by norm_num
  have hleft_sum :
      (∑ a ∈ Finset.Ico 1 (m + 1), (bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p)) ^ 2) =
        ∑ a ∈ Finset.Icc 1 m,
          (q₂ ^ 2 - (2 : ZMod p)⁻¹ * q₂ * ((a : ZMod p))⁻¹ +
            ((4 : ZMod p)⁻¹) ^ 2 * (((a : ZMod p))⁻¹) ^ 2) := by
    rw [hIco_m]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [bHat_double_sub_of_le_half hp hp5 ha.1 ha.2]
    dsimp [q₂]
    have h4_inv : (4 * (a : ZMod p))⁻¹ = (4 : ZMod p)⁻¹ * ((a : ZMod p))⁻¹ := by
      rw [mul_inv_rev, mul_comm]
    have h24 : (2 : ZMod p) * (4 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ := by
      rw [h4_eq]; field_simp [h2_ne]
    rw [h4_inv]
    calc
      (q₂ - (4 : ZMod p)⁻¹ * ((a : ZMod p))⁻¹) ^ 2
          = q₂ ^ 2 - ((2 : ZMod p) * (4 : ZMod p)⁻¹) * q₂ * ((a : ZMod p))⁻¹ +
              ((4 : ZMod p)⁻¹) ^ 2 * (((a : ZMod p))⁻¹) ^ 2 := by ring
      _ = q₂ ^ 2 - (2 : ZMod p)⁻¹ * q₂ * ((a : ZMod p))⁻¹ +
            ((4 : ZMod p)⁻¹) ^ 2 * (((a : ZMod p))⁻¹) ^ 2 := by rw [h24]
  have hright_sum :
      (∑ a ∈ Finset.Ico (m + 1) p, (bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p)) ^ 2) =
        ∑ a ∈ Finset.Ico (m + 1) p,
          (q₂ ^ 2 + (2 : ZMod p)⁻¹ * q₂ * ((a : ZMod p))⁻¹ +
            ((4 : ZMod p)⁻¹) ^ 2 * (((a : ZMod p))⁻¹) ^ 2) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_Ico] at ha
    rw [bHat_double_sub_of_gt_half hp hp5 ha.1 ha.2]
    dsimp [q₂]
    have h4_inv : (4 * (a : ZMod p))⁻¹ = (4 : ZMod p)⁻¹ * ((a : ZMod p))⁻¹ := by
      rw [mul_inv_rev, mul_comm]
    have h24 : (2 : ZMod p) * (4 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ := by
      rw [h4_eq]; field_simp [h2_ne]
    rw [h4_inv]
    calc
      (q₂ + (4 : ZMod p)⁻¹ * ((a : ZMod p))⁻¹) ^ 2
          = q₂ ^ 2 + ((2 : ZMod p) * (4 : ZMod p)⁻¹) * q₂ * ((a : ZMod p))⁻¹ +
              ((4 : ZMod p)⁻¹) ^ 2 * (((a : ZMod p))⁻¹) ^ 2 := by ring
      _ = q₂ ^ 2 + (2 : ZMod p)⁻¹ * q₂ * ((a : ZMod p))⁻¹ +
            ((4 : ZMod p)⁻¹) ^ 2 * (((a : ZMod p))⁻¹) ^ 2 := by rw [h24]
  -- 右半段倒数和经由全区间倒数和为 0 等于负的左半段倒数和
  have hright_inv :
      (∑ a ∈ Finset.Ico (m + 1) p, ((a : ZMod p))⁻¹) =
        - (∑ a ∈ Finset.Icc 1 m, ((a : ZMod p))⁻¹) := by
    have hfull := sum_Ico_inv_zmod_eq_zero hp (by omega)
    have hsp := (Finset.sum_Ico_consecutive
      (f := fun a => ((a : ZMod p))⁻¹) (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ p)).symm
    rw [hsp, hIco_m] at hfull
    linear_combination hfull
  -- 合并全区间常数项 q₂^2 与二次倒数项 ((a)⁻¹)^2
  have hconst_full :
      (∑ _a ∈ Finset.Icc 1 m, q₂ ^ 2) + (∑ _a ∈ Finset.Ico (m + 1) p, q₂ ^ 2) = - q₂ ^ 2 := by
    rw [← hIco_m, Finset.sum_Ico_consecutive _ (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ p),
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub, neg_one_mul]
  have hinv_sq_full :
      ((4 : ZMod p)⁻¹) ^ 2 * (∑ a ∈ Finset.Icc 1 m, (((a : ZMod p))⁻¹) ^ 2) +
        ((4 : ZMod p)⁻¹) ^ 2 * (∑ a ∈ Finset.Ico (m + 1) p, (((a : ZMod p))⁻¹) ^ 2) = 0 := by
    rw [← mul_add, ← hIco_m,
      Finset.sum_Ico_consecutive _ (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ p),
      sum_Ico_inv_sq_zmod_eq_zero hp hp5, mul_zero]
  have hdiff_sq_val :
      (∑ a ∈ Finset.Ico 1 p, (bHat p (2 * (a : ZMod p)) - bHat p (a : ZMod p)) ^ 2) = q₂ ^ 2 := by
    rw [hsplit, hleft_sum, hright_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have heisen : (∑ a ∈ Finset.Icc 1 m, ((a : ZMod p))⁻¹) = -2 * q₂ :=
      eisenstein_half_harmonic_zmod hp (by omega)
    rw [hright_inv, heisen]
    have hlin :
        - ((2 : ZMod p)⁻¹ * q₂ * (-2 * q₂)) + (2 : ZMod p)⁻¹ * q₂ * (-(-2 * q₂)) =
          2 * q₂ ^ 2 := by
      field_simp [h2_ne]
      ring
    linear_combination hconst_full + hinv_sq_full + hlin
  -- 3. 联立 -2 * Q = q₂^2，两边消去 -2 即得主公式
  rw [hdiff_sq_val] at hparseval
  change Q = - ((2 : ZMod p))⁻¹ * q₂ ^ 2
  apply mul_left_cancel₀ h2_ne
  calc
    (2 : ZMod p) * Q = - (-2 * Q) := by ring
    _ = - q₂ ^ 2 := by rw [← hparseval]
    _ = (2 : ZMod p) * (- ((2 : ZMod p))⁻¹ * q₂ ^ 2) := by
          field_simp [h2_ne]

/-- **对称化完全平方权重形式（`12` 号报告式 1.7 等价形式）**：
对一切素数 `p ≥ 5`，利用对称指标反射 `j ↔ m - j` 合并权重，恒有：
`∑ j ∈ Finset.Ico 1 ((p - 1) / 2),
  ((2 : ZMod p) ^ (2 * j))⁻¹ * ((2 : ZMod p) ^ (2 * j) - 1) ^ 2 * bMod p j * bMod p ((p - 1) / 2 - j) =
  (fermatQuotTwo p : ZMod p) ^ 2`！ -/
theorem raabe_parseval_wieferich_symmetric_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∑ j ∈ Finset.Ico 1 ((p - 1) / 2),
        ((2 : ZMod p) ^ (2 * j))⁻¹ * ((2 : ZMod p) ^ (2 * j) - 1) ^ 2 *
          bMod p j * bMod p ((p - 1) / 2 - j)) =
      (fermatQuotTwo p : ZMod p) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  let m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by rcases hodd_p with ⟨s, hs⟩; omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have hmain := raabe_parseval_wieferich_quadratic hp hp5
  -- 对称双射 j ↦ m - j
  have hrefl :
      (∑ j ∈ Finset.Ico 1 m,
          (1 - ((2 : ZMod p) ^ (2 * j))⁻¹) * bMod p j * bMod p (m - j)) =
        ∑ j ∈ Finset.Ico 1 m,
          (1 - (2 : ZMod p) ^ (2 * j)) * bMod p j * bMod p (m - j) := by
    refine Finset.sum_nbij' (fun j => m - j) (fun j => m - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hsub : m - (m - j) = j := by omega
      have h2pow_eq : (2 : ZMod p) ^ (2 * (m - j)) = ((2 : ZMod p) ^ (2 * j))⁻¹ := by
        have h1 : (2 : ZMod p) ^ (2 * j) * (2 : ZMod p) ^ (2 * (m - j)) = 1 := by
          rw [← pow_add]
          have hexp : 2 * j + 2 * (m - j) = p - 1 := by omega
          rw [hexp]
          exact ZMod.pow_card_sub_one_eq_one h2_ne
        have hne : (2 : ZMod p) ^ (2 * j) ≠ 0 := pow_ne_zero _ h2_ne
        apply mul_left_cancel₀ hne
        rw [h1, mul_inv_cancel₀ hne]
      conv_rhs => rw [h2pow_eq, hsub]
      ring
  have hsum_sq :
      (∑ j ∈ Finset.Ico 1 m,
          ((2 : ZMod p) ^ (2 * j))⁻¹ * ((2 : ZMod p) ^ (2 * j) - 1) ^ 2 *
            bMod p j * bMod p (m - j)) =
        - ((∑ j ∈ Finset.Ico 1 m,
              (1 - ((2 : ZMod p) ^ (2 * j))⁻¹) * bMod p j * bMod p (m - j)) +
            (∑ j ∈ Finset.Ico 1 m,
              (1 - (2 : ZMod p) ^ (2 * j)) * bMod p j * bMod p (m - j))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h2j_ne : (2 : ZMod p) ^ (2 * j) ≠ 0 := pow_ne_zero _ h2_ne
    have hwt : ((2 : ZMod p) ^ (2 * j))⁻¹ * ((2 : ZMod p) ^ (2 * j) - 1) ^ 2 =
        - ((1 - ((2 : ZMod p) ^ (2 * j))⁻¹) + (1 - (2 : ZMod p) ^ (2 * j))) := by
      field_simp [h2j_ne]
      ring
    rw [hwt]
    ring
  change (∑ j ∈ Finset.Ico 1 m,
      ((2 : ZMod p) ^ (2 * j))⁻¹ * ((2 : ZMod p) ^ (2 * j) - 1) ^ 2 *
        bMod p j * bMod p (m - j)) = (fermatQuotTwo p : ZMod p) ^ 2
  rw [hsum_sq, ← hrefl, hmain]
  field_simp [h2_ne]
  ring

/- ## 5. Wieferich 素数的纯模 `p` 偶伯努利二次型充要判据与非单对孤立刚性推论 -/

/-- 经典 Wieferich 素数定义：素数 `p` 满足 `p^2 ∣ 2^(p - 1) - 1`。 -/
def IsWieferichPrime (p : ℕ) : Prop :=
  p.Prime ∧ (p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ (p - 1) - 1)

/-- 对奇素数 `p ≥ 3`，`(p : ℤ)^2 ∣ (2^(p - 1) - 1)` 当且仅当 `(fermatQuotTwo p : ZMod p) = 0`。 -/
theorem sq_dvd_two_pow_pred_sub_one_iff_fermatQuotTwo_zmod_eq_zero
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ (p - 1) - 1) ↔ (fermatQuotTwo p : ZMod p) = 0 := by
  rw [two_pow_pred_sub_one_eq_mul_fermatQuotTwo hp hp3, sq,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **核心推论 4A（Wieferich 素数的纯模 `p` 偶伯努利二次型充要判据）**：
对任意素数 `p ≥ 5`，`(p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ (p - 1) - 1)` **当且仅当**
`∑ j ∈ Finset.Ico 1 ((p - 1) / 2), (1 - ((2 : ZMod p) ^ (2 * j))⁻¹) * bMod p j * bMod p ((p - 1) / 2 - j) = 0`！ -/
theorem wieferich_iff_bernoulli_quadratic_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ (p - 1) - 1) ↔
      (∑ j ∈ Finset.Ico 1 ((p - 1) / 2),
          (1 - ((2 : ZMod p) ^ (2 * j))⁻¹) * bMod p j * bMod p ((p - 1) / 2 - j)) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sq_dvd_two_pow_pred_sub_one_iff_fermatQuotTwo_zmod_eq_zero hp (by omega),
    raabe_parseval_wieferich_quadratic hp hp5]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have hcoeff_ne : (- ((2 : ZMod p))⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2_ne)
  rw [mul_eq_zero, or_iff_right hcoeff_ne, sq_eq_zero_iff]

/-- **核心推论 4B（Wieferich 素数的非单对孤立刚性定理）**：
若素数 `p ≥ 5` 是 Wieferich 素数（`(p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ (p - 1) - 1)`），
且存在 `j₀ ∈ Finset.Ico 1 ((p - 1) / 2)` 满足 `(2 : ZMod p) ^ (2 * j₀) ≠ 1`、
`bMod p j₀ ≠ 0` 且 `bMod p ((p - 1) / 2 - j₀) ≠ 0`，
则必存在**另一不在对称对 `{j₀, (p - 1) / 2 - j₀}` 中的指标** `j₁ ∈ Finset.Ico 1 ((p - 1) / 2)`，
同样满足 `(2 : ZMod p) ^ (2 * j₁) ≠ 1`、`bMod p j₁ ≠ 0` 且 `bMod p ((p - 1) / 2 - j₁) ≠ 0`！ -/
theorem exists_second_symmetric_pair_of_wieferich {p j₀ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hW : (p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ (p - 1) - 1))
    (hj₀_mem : j₀ ∈ Finset.Ico 1 ((p - 1) / 2))
    (h2_pow_ne : (2 : ZMod p) ^ (2 * j₀) ≠ 1)
    (hb_j₀ : bMod p j₀ ≠ 0)
    (hb_sym : bMod p ((p - 1) / 2 - j₀) ≠ 0) :
    ∃ j₁ ∈ Finset.Ico 1 ((p - 1) / 2),
      j₁ ≠ j₀ ∧ j₁ ≠ (p - 1) / 2 - j₀ ∧
        (2 : ZMod p) ^ (2 * j₁) ≠ 1 ∧
        bMod p j₁ ≠ 0 ∧ bMod p ((p - 1) / 2 - j₁) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let m := (p - 1) / 2
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have hfq0 : (fermatQuotTwo p : ZMod p) = 0 :=
    (sq_dvd_two_pow_pred_sub_one_iff_fermatQuotTwo_zmod_eq_zero hp (by omega)).mp hW
  have hsym_eq := raabe_parseval_wieferich_symmetric_sq hp hp5
  rw [hfq0, zero_pow (by norm_num)] at hsym_eq
  let term : ℕ → ZMod p := fun j =>
    ((2 : ZMod p) ^ (2 * j))⁻¹ * ((2 : ZMod p) ^ (2 * j) - 1) ^ 2 *
      bMod p j * bMod p (m - j)
  change (∑ j ∈ Finset.Ico 1 m, term j) = 0 at hsym_eq
  have hterm_j₀_ne : term j₀ ≠ 0 := by
    dsimp [term]
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (inv_ne_zero (pow_ne_zero _ h2_ne))
          (pow_ne_zero 2 (sub_ne_zero.mpr h2_pow_ne)))
        hb_j₀)
      hb_sym
  -- 反证：假设除 {j₀, m - j₀} 外所有项均为 0
  by_contra hno_other
  have hrest_zero : ∀ j ∈ Finset.Ico 1 m, j ≠ j₀ → j ≠ m - j₀ → term j = 0 := by
    intro j hj hne1 hne2
    by_contra hne0
    dsimp [term] at hne0
    have hpow1 : (2 : ZMod p) ^ (2 * j) ≠ 1 := by
      intro h1
      apply hne0
      rw [h1, sub_self, zero_pow (by norm_num), mul_zero, zero_mul, zero_mul]
    have hbj : bMod p j ≠ 0 := by
      intro h0
      apply hne0
      rw [h0, mul_zero, zero_mul]
    have hbs : bMod p (m - j) ≠ 0 := by
      intro h0
      apply hne0
      rw [h0, mul_zero]
    exact hno_other ⟨j, hj, hne1, hne2, hpow1, hbj, hbs⟩
  by_cases hmid : j₀ = m - j₀
  · -- 情形 1：j₀ 是中心点 j₀ = m - j₀，唯一非零项 term j₀ = 0，矛盾！
    have hsingle : (∑ j ∈ Finset.Ico 1 m, term j) = term j₀ :=
      Finset.sum_eq_single j₀
        (fun j hj hnej => hrest_zero j hj hnej (by rwa [← hmid]))
        (fun hnot => absurd hj₀_mem hnot)
    rw [hsingle] at hsym_eq
    exact hterm_j₀_ne hsym_eq
  · -- 情形 2：j₀ ≠ m - j₀，则 term (m - j₀) = term j₀，和等于 2 * term j₀ = 0，矛盾！
    have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
    have h2m : 2 * m = p - 1 := by rcases hodd_p with ⟨s, hs⟩; omega
    have hsym_mem : m - j₀ ∈ Finset.Ico 1 m := by
      rw [Finset.mem_Ico] at hj₀_mem ⊢; omega
    have hterm_sym : term (m - j₀) = term j₀ := by
      dsimp [term]
      rw [Finset.mem_Ico] at hj₀_mem
      have hsub : m - (m - j₀) = j₀ := by omega
      have h2pow_sym : (2 : ZMod p) ^ (2 * (m - j₀)) = ((2 : ZMod p) ^ (2 * j₀))⁻¹ := by
        have h1 : (2 : ZMod p) ^ (2 * j₀) * (2 : ZMod p) ^ (2 * (m - j₀)) = 1 := by
          rw [← pow_add]
          have hexp : 2 * j₀ + 2 * (m - j₀) = p - 1 := by omega
          rw [hexp]
          exact ZMod.pow_card_sub_one_eq_one h2_ne
        have hne : (2 : ZMod p) ^ (2 * j₀) ≠ 0 := pow_ne_zero _ h2_ne
        apply mul_left_cancel₀ hne
        rw [h1, mul_inv_cancel₀ hne]
      rw [hsub, h2pow_sym, inv_inv]
      have hne : (2 : ZMod p) ^ (2 * j₀) ≠ 0 := pow_ne_zero _ h2_ne
      field_simp [hne]
      ring
    have hpair_sum : (∑ j ∈ Finset.Ico 1 m, term j) = (2 : ZMod p) * term j₀ := by
      rw [← Finset.add_sum_erase _ _ hj₀_mem]
      have hmem2 : m - j₀ ∈ (Finset.Ico 1 m).erase j₀ :=
        Finset.mem_erase.mpr ⟨Ne.symm hmid, hsym_mem⟩
      rw [← Finset.add_sum_erase _ _ hmem2]
      have hzero : (∑ j ∈ ((Finset.Ico 1 m).erase j₀).erase (m - j₀), term j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_erase] at hj
        exact hrest_zero j hj.2.2 hj.2.1 hj.1
      rw [hzero, add_zero, hterm_sym, two_mul]
    rw [hpair_sum] at hsym_eq
    exact mul_ne_zero h2_ne hterm_j₀_ne hsym_eq

end RaabeWieferichQuadratic

/- ## 6. 公理依赖审计 (`#print axioms`) -/

#print axioms RaabeWieferichQuadratic.eisenstein_half_harmonic_zmod
#print axioms RaabeWieferichQuadratic.ratModP_eq_localModPHom
#print axioms RaabeWieferichQuadratic.bMod_eq_zero_iff_dvd_bernoulli_num
#print axioms RaabeWieferichQuadratic.bHat_eq_fermatQuot_add_inv_add_wMod
#print axioms RaabeWieferichQuadratic.bHat_double_sub_of_le_half
#print axioms RaabeWieferichQuadratic.bHat_double_sub_of_gt_half
#print axioms RaabeWieferichQuadratic.raabe_parseval_wieferich_quadratic
#print axioms RaabeWieferichQuadratic.raabe_parseval_wieferich_symmetric_sq
#print axioms RaabeWieferichQuadratic.wieferich_iff_bernoulli_quadratic_eq_zero
#print axioms RaabeWieferichQuadratic.exists_second_symmetric_pair_of_wieferich
