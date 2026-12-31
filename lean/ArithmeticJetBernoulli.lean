/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import EulerBernoulliRigidity

/-!
# 一阶算术射流（Fermat/Witt 商）与平移周期块上的伯努利幂矩同余定理 (`ArithmeticJetBernoulli`)

本模块无条件形式化证明算术射流（ATG / 特征 0 Fermat 商）连接伯努利数可除性的核心算术几何桥梁：

1. **特征 0 无分支一阶算术射流与模 `p^2` 逐点展开**：
   定义 `fermatJet (p : ℕ) (a : ℤ) : ℤ := (a - a ^ p) / (p : ℤ)`。
   - 由费马小定理对**一切**整数 `a : ℤ`（含 `p ∣ a` 与 `p ∤ a`）建立无分支精确恒等式：
     `a = a ^ p + (p : ℤ) * fermatJet p a`；
   - 对任意 `k ≥ 1`，无条件证明逐点模 `p^2` 射流展开：
     `(p : ℤ) ^ 2 ∣ (a ^ (2 * k) - a ^ (2 * k * p) - 2 * (k : ℤ) * (p : ℤ) * a ^ (2 * k - 1) * fermatJet p a)`。

2. **任意平移完整周期块 `[m * p + 1, (m + 1) * p]` 上的射流伯努利幂矩定理**：
   对任意素数 `p ≥ 5`、合法指标 `1 ≤ k` 且 `2 * k ≤ p - 3` 以及**任意平移块 `m : ℤ`**：
   - 模 `p^2` 下 `2 * k * p` 次幂和在完整周期块上精确消失（Teichmüller 伸缩正交性）；
   - 偶次幂和 `∑ a ∈ Icc (m * p + 1) ((m + 1) * p), a ^ (2 * k)` 模 `p^2` 具有关于 `m : ℤ` 的完全平移不变性；
   - 结合 Faulhaber 公式 `sum_range_pow` 与 `EulerBernoulliRigidity` 中的 `p`-局部整性工具，无条件证明：
     `IsLocalZeroMod p ((∑ a ∈ Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ)), ((a ^ (2 * k - 1) * fermatJet p a : ℤ) : ℚ)) - bernoulli (2 * k) / (2 * (k : ℚ)))`。

3. **特征 0 算术射流正则素数判别准则**：
   素数 `p ≥ 5` 属于 `bernoulliRegularPrimes`，当且仅当对所有 `k ∈ Finset.Icc 1 ((p - 3) / 2)`（关于任一或一切平移块 `m : ℤ`），整数射流矩
   `∑ a ∈ Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ)), a ^ (2 * k - 1) * fermatJet p a`
   均不被 `(p : ℤ)` 整除！
-/

open Finset
open IndependentTargets WeightedRadicalReduction EulerBernoulliRigidity

namespace ArithmeticJetBernoulli

/- ## 1. 特征 0 无分支一阶 Fermat/Witt 算术射流与逐点模 `p^2` 展开 -/

/-- 特征 0 整数的一阶 Fermat/Witt 算术射流商：`(a - a ^ p) / p`。 -/
def fermatJet (p : ℕ) (a : ℤ) : ℤ :=
  (a - a ^ p) / (p : ℤ)

/-- 费马小定理整除形式：对任意素数 `p` 和任意整数 `a : ℤ`，有 `(p : ℤ) ∣ (a - a ^ p)`。 -/
theorem dvd_sub_pow_prime {p : ℕ} (hp : p.Prime) (a : ℤ) :
    (p : ℤ) ∣ (a - a ^ p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

/-- **无分支射流分解恒等式**：对任意素数 `p`（特别地奇素数 `p ≥ 3`）和任意整数 `a : ℤ`，
恒有 `a = a ^ p + (p : ℤ) * fermatJet p a`。 -/
theorem eq_pow_add_mul_fermatJet {p : ℕ} (hp : p.Prime) (a : ℤ) :
    a = a ^ p + (p : ℤ) * fermatJet p a := by
  unfold fermatJet
  have hmul : (p : ℤ) * ((a - a ^ p) / (p : ℤ)) = a - a ^ p :=
    Int.mul_ediv_cancel' (dvd_sub_pow_prime hp a)
  linarith

/-- 代入 `w = a ^ p` 的未化简一阶射流模 `p^2` 展开。 -/
theorem sq_dvd_even_pow_sub_pow_prime_raw {p : ℕ} (hp : p.Prime) (a : ℤ)
    {k : ℕ} (hk : 1 ≤ k) :
    (p : ℤ) ^ 2 ∣
      (a ^ (2 * k) - (a ^ p) ^ (2 * k) -
        2 * (k : ℤ) * (p : ℤ) * (a ^ p) ^ (2 * k - 1) * fermatJet p a) :=
  prime_sq_dvd_even_pow_sub_first_jet hp (eq_pow_add_mul_fermatJet hp a) hk

/-- 一阶导数项模 `p^2` 替换引理：可将 `(a ^ p) ^ (2 * k - 1)` 替换为 `a ^ (2 * k - 1)`。 -/
theorem sq_dvd_jet_derivative_replacement {p : ℕ} (hp : p.Prime) (a : ℤ) (k : ℕ) :
    (p : ℤ) ^ 2 ∣
      2 * (k : ℤ) * (p : ℤ) * ((a ^ p) ^ (2 * k - 1) - a ^ (2 * k - 1)) * fermatJet p a := by
  have hdvd_base : (p : ℤ) ∣ (a ^ p - a) := by
    have h := dvd_sub_pow_prime hp a
    have hneg : a ^ p - a = -(a - a ^ p) := by ring
    rw [hneg]
    exact dvd_neg.mpr h
  have hdvd_pow : (p : ℤ) ∣ ((a ^ p) ^ (2 * k - 1) - a ^ (2 * k - 1)) :=
    dvd_trans hdvd_base (sub_dvd_pow_sub_pow (a ^ p) a (2 * k - 1))
  rcases hdvd_pow with ⟨t, ht⟩
  refine ⟨2 * (k : ℤ) * t * fermatJet p a, ?_⟩
  rw [ht]
  ring

/-- **核心逐点射流同余定理**：对任意素数 `p`、整数 `a : ℤ` 及 `k ≥ 1`，有
`(p : ℤ) ^ 2 ∣ (a ^ (2 * k) - a ^ (2 * k * p) - 2 * (k : ℤ) * (p : ℤ) * a ^ (2 * k - 1) * fermatJet p a)`。 -/
theorem sq_dvd_even_pow_sub_pow_two_mul_prime_sub_jet {p : ℕ} (hp : p.Prime) (a : ℤ)
    {k : ℕ} (hk : 1 ≤ k) :
    (p : ℤ) ^ 2 ∣
      (a ^ (2 * k) - a ^ (2 * k * p) -
        2 * (k : ℤ) * (p : ℤ) * a ^ (2 * k - 1) * fermatJet p a) := by
  have h1 := sq_dvd_even_pow_sub_pow_prime_raw hp a hk
  have h2 := sq_dvd_jet_derivative_replacement hp a k
  have hsum := dvd_add h1 h2
  have hpow : (a ^ p) ^ (2 * k) = a ^ (2 * k * p) := by
    rw [← pow_mul, mul_comm p (2 * k)]
  have halg : (a ^ (2 * k) - (a ^ p) ^ (2 * k) -
        2 * (k : ℤ) * (p : ℤ) * (a ^ p) ^ (2 * k - 1) * fermatJet p a) +
      2 * (k : ℤ) * (p : ℤ) * ((a ^ p) ^ (2 * k - 1) - a ^ (2 * k - 1)) * fermatJet p a =
      a ^ (2 * k) - a ^ (2 * k * p) -
        2 * (k : ℤ) * (p : ℤ) * a ^ (2 * k - 1) * fermatJet p a := by
    rw [hpow]
    ring
  rwa [halg] at hsum

/- ## 2. 模 `p^2` 同余保 `p` 次幂引理与 Teichmüller 幂和正交消失定理 -/

/-- 若 `p ∣ (x - y)` 且 `p ≥ 1`，则 `p ^ 2 ∣ (x ^ (2 * k * p) - y ^ (2 * k * p))`。 -/
theorem sq_dvd_pow_two_mul_prime_sub_of_dvd_sub {p : ℕ} (hp : 1 ≤ p) {x y : ℤ}
    (hxy : (p : ℤ) ∣ (x - y)) (k : ℕ) :
    (p : ℤ) ^ 2 ∣ (x ^ (2 * k * p) - y ^ (2 * k * p)) := by
  rcases hxy with ⟨u, hu⟩
  have hx : x = y + (p : ℤ) * u := by linarith
  have hjet := sq_dvd_pow_sub_first_jet_gen (q := (p : ℤ)) hx hp
  have hdvd_p : (p : ℤ) ^ 2 ∣ (x ^ p - y ^ p) := by
    have hmul_p2 : (p : ℤ) ^ 2 ∣ (p : ℤ) * (p : ℤ) * y ^ (p - 1) * u :=
      ⟨y ^ (p - 1) * u, by ring⟩
    have hadd := dvd_add hjet hmul_p2
    have halg : (x ^ p - y ^ p - (p : ℤ) * (p : ℤ) * y ^ (p - 1) * u) +
        (p : ℤ) * (p : ℤ) * y ^ (p - 1) * u = x ^ p - y ^ p := by ring
    rwa [halg] at hadd
  have hpow_rewrite : x ^ (2 * k * p) - y ^ (2 * k * p) =
      (x ^ p) ^ (2 * k) - (y ^ p) ^ (2 * k) := by
    rw [← pow_mul, ← pow_mul, mul_comm p (2 * k)]
  rw [hpow_rewrite]
  exact dvd_trans hdvd_p (sub_dvd_pow_sub_pow (x ^ p) (y ^ p) (2 * k))

/-- 当 `p ≥ 5` 为素数且 `1 ≤ k`、`2 * k ≤ p - 3` 时，`ZMod p` 中存在非零元 `x` 使 `x ^ (2 * k) ≠ 1`。 -/
theorem exists_unit_pow_two_mul_ne_one {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ p - 3) :
    ∃ g : ℕ, 1 ≤ g ∧ g < p ∧ ((g : ZMod p) ^ (2 * k) ≠ 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Polynomial (ZMod p) := Polynomial.X ^ (2 * k) - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc : P.coeff (2 * k) = 0 := by rw [h0, Polynomial.coeff_zero]
    have h2k_ne : 2 * k ≠ 0 := by omega
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_true,
      Polynomial.coeff_one] at hc
    rw [if_neg h2k_ne, sub_zero] at hc
    exact one_ne_zero hc
  have hdeg : P.natDegree ≤ 2 * k := by
    calc
      P.natDegree ≤ max (Polynomial.X ^ (2 * k) : Polynomial (ZMod p)).natDegree
          (1 : Polynomial (ZMod p)).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ 2 * k := by simp
  let U : Finset (ZMod p) := Finset.univ.erase 0
  have hU_card : U.card = p - 1 := by
    simp [U, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), ZMod.card]
  have hnot_sub : ¬ U ⊆ P.roots.toFinset := by
    intro hsub
    have hle1 : U.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    have hle3 : Multiset.card P.roots ≤ P.natDegree := Polynomial.card_roots' P
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨x, hxU, hx_not_root⟩
  have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxU).1
  have hx_pow : x ^ (2 * k) ≠ 1 := by
    intro h1
    apply hx_not_root
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp [P, h1]
  refine ⟨x.val, ?_, ZMod.val_lt x, ?_⟩
  · have hval_ne : x.val ≠ 0 := (ZMod.val_ne_zero x).mpr hx0
    omega
  · rwa [ZMod.natCast_zmod_val x]

/-- **模 `p^2` Teichmüller 幂和消失定理**：对素数 `p ≥ 5` 及 `1 ≤ k`、`2 * k ≤ p - 3`，有
`(p : ℤ) ^ 2 ∣ ∑ r ∈ Finset.Ico 1 p, (r : ℤ) ^ (2 * k * p)`。 -/
theorem sq_dvd_sum_Ico_pow_two_mul_prime {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ p - 3) :
    (p : ℤ) ^ 2 ∣ ∑ r ∈ Finset.Ico 1 p, (r : ℤ) ^ (2 * k * p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg1, hgp, hg_pow⟩ := exists_unit_pow_two_mul_ne_one hp hp5 hk1 hk2
  have hg_zmod_ne : (g : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp h0
    have hle : p ≤ g := Nat.le_of_dvd (by omega) hdvd
    omega
  -- 在 Ico 1 p 上通过乘以可逆元 g mod p 建立重排双射
  let S : ℤ := ∑ r ∈ Finset.Ico 1 p, (r : ℤ) ^ (2 * k * p)
  have hbij : ∑ r ∈ Finset.Ico 1 p, (((g * r) % p : ℕ) : ℤ) ^ (2 * k * p) = S := by
    refine Finset.sum_nbij'
      (fun r => (g * r) % p)
      (fun s => (((g : ZMod p)⁻¹ * (s : ZMod p)).val))
      ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Ico] at hr ⊢
      refine ⟨?_, Nat.mod_lt _ hp.pos⟩
      have hr_ne : (r : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r p).mp h0)
        omega
      have hprod_ne : (g : ZMod p) * (r : ZMod p) ≠ 0 := mul_ne_zero hg_zmod_ne hr_ne
      have hmod_ne : (g * r) % p ≠ 0 := by
        intro hmod0
        apply hprod_ne
        have : ((g * r : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff (g * r) p).mpr (Nat.dvd_of_mod_eq_zero hmod0)
        simpa [Nat.cast_mul] using this
      omega
    · intro s hs
      rw [Finset.mem_Ico] at hs ⊢
      refine ⟨?_, ZMod.val_lt _⟩
      have hs_ne : (s : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff s p).mp h0)
        omega
      have hinv_ne : (g : ZMod p)⁻¹ ≠ 0 := inv_ne_zero hg_zmod_ne
      have hval_ne : ((g : ZMod p)⁻¹ * (s : ZMod p)).val ≠ 0 :=
        (ZMod.val_ne_zero _).mpr (mul_ne_zero hinv_ne hs_ne)
      omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      have hcast_mod : (((g * r) % p : ℕ) : ZMod p) = (g : ZMod p) * (r : ZMod p) := by
        rw [ZMod.natCast_mod (g * r) p, Nat.cast_mul]
      rw [hcast_mod, inv_mul_cancel_left₀ hg_zmod_ne]
      exact ZMod.val_cast_of_lt hr.2
    · intro s hs
      rw [Finset.mem_Ico] at hs
      have h1 : ((g * ((g : ZMod p)⁻¹ * (s : ZMod p)).val) % p) =
          (((g : ZMod p) * (((g : ZMod p)⁻¹ * (s : ZMod p)).val : ZMod p)).val) := by
        rw [← Nat.cast_mul, ZMod.val_natCast]
      rw [h1, ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hg_zmod_ne]
      exact ZMod.val_cast_of_lt hs.2
    · intro _ _
      rfl
  -- 对每个 r，g * r ≡ (g * r) % p (mod p)，故 2kp 次幂模 p^2 同余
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
  -- 因 g^(2kp) - 1 模 p 非零，故与 p^2 互素，消去该因子即得 p^2 ∣ S
  have hnot_dvd_factor : ¬ (p : ℤ) ∣ ((g : ℤ) ^ (2 * k * p) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h0
    push_cast at h0
    have hpow_card : ((g : ZMod p) ^ (2 * k * p)) = (g : ZMod p) ^ (2 * k) := by
      rw [mul_comm (2 * k) p, pow_mul, ZMod.pow_card]
    rw [hpow_card, sub_eq_zero] at h0
    exact hg_pow h0
  rcases hcong with ⟨q, hq⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd1 : (p : ℤ) ∣ ((g : ℤ) ^ (2 * k * p) - 1) * S :=
    ⟨(p : ℤ) * q, by linarith⟩
  have hdvdS : (p : ℤ) ∣ S := (hp_int.dvd_or_dvd hdvd1).resolve_left hnot_dvd_factor
  rcases hdvdS with ⟨s, hs⟩
  have hcancel_p : ((g : ℤ) ^ (2 * k * p) - 1) * s = (p : ℤ) * q := by
    have h2 : (p : ℤ) * (((g : ℤ) ^ (2 * k * p) - 1) * s) = (p : ℤ) * ((p : ℤ) * q) := by
      calc
        (p : ℤ) * (((g : ℤ) ^ (2 * k * p) - 1) * s)
            = ((g : ℤ) ^ (2 * k * p) - 1) * ((p : ℤ) * s) := by ring
        _ = ((g : ℤ) ^ (2 * k * p) - 1) * S := by rw [← hs]
        _ = (p : ℤ) ^ 2 * q := hq
        _ = (p : ℤ) * ((p : ℤ) * q) := by ring
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) h2
  have hdvd_s : (p : ℤ) ∣ s := by
    have hdvd2 : (p : ℤ) ∣ ((g : ℤ) ^ (2 * k * p) - 1) * s := ⟨q, hcancel_p⟩
    exact (hp_int.dvd_or_dvd hdvd2).resolve_left hnot_dvd_factor
  rcases hdvd_s with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  change S = (p : ℤ) ^ 2 * t
  rw [hs, ht]
  ring

/- ## 3. 任意整数平移周期块 `[m * p + 1, (m + 1) * p]` 上的模 `p^2` 平移不变性 -/

/-- 任意平移周期块 `Icc (m * p + 1) ((m + 1) * p)` 与基本自然数区间 `Ico 1 (p + 1)` 的线性双射求和。 -/
theorem sum_Icc_block_eq_sum_Ico {α : Type*} [AddCommMonoid α] (p : ℕ) (m : ℤ) (f : ℤ → α) :
    ∑ a ∈ Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ)), f a =
      ∑ r ∈ Finset.Ico 1 (p + 1), f ((r : ℤ) + (p : ℤ) * m) := by
  have hmp : (m + 1) * (p : ℤ) = m * (p : ℤ) + (p : ℤ) := by ring
  have hcomm : (p : ℤ) * m = m * (p : ℤ) := by ring
  refine Finset.sum_nbij'
    (fun a => (a - m * (p : ℤ)).toNat)
    (fun r => (r : ℤ) + (p : ℤ) * m)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Icc, hmp] at ha
    rw [Finset.mem_Ico]
    omega
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [Finset.mem_Icc, hmp, hcomm]
    omega
  · intro a ha
    rw [Finset.mem_Icc, hmp] at ha
    rw [hcomm]
    omega
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [hcomm]
    omega
  · intro a ha
    rw [Finset.mem_Icc, hmp] at ha
    congr 1
    rw [hcomm]
    omega

/-- 任意平移周期块上的 `2 * k * p` 次幂和模 `p^2` 恒等于 `0`。 -/
theorem sq_dvd_block_sum_pow_two_mul_prime {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ p - 3) (m : ℤ) :
    (p : ℤ) ^ 2 ∣
      ∑ a ∈ Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ)), a ^ (2 * k * p) := by
  rw [sum_Icc_block_eq_sum_Ico p m (fun a => a ^ (2 * k * p))]
  -- 先与 m = 0 的基本块 Ico 1 (p + 1) 作差
  have hdiff : (p : ℤ) ^ 2 ∣
      ((∑ r ∈ Finset.Ico 1 (p + 1), ((r : ℤ) + (p : ℤ) * m) ^ (2 * k * p)) -
        (∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k * p))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro r _
    apply sq_dvd_pow_two_mul_prime_sub_of_dvd_sub hp.pos _ k
    exact ⟨m, by ring⟩
  -- 基本块 Ico 1 (p + 1) 拆为 Ico 1 p 与 r = p 两部分
  have hbase : (p : ℤ) ^ 2 ∣ ∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k * p) := by
    have hsplit : Finset.Ico 1 (p + 1) = insert p (Finset.Ico 1 p) := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    apply dvd_add
    · have h2kp : 2 ≤ 2 * k * p := by
        have hp2 := hp.two_le
        nlinarith
      exact pow_dvd_pow (p : ℤ) h2kp
    · exact sq_dvd_sum_Ico_pow_two_mul_prime hp hp5 hk1 hk2
  have htot := dvd_add hdiff hbase
  have halg : ((∑ r ∈ Finset.Ico 1 (p + 1), ((r : ℤ) + (p : ℤ) * m) ^ (2 * k * p)) -
      (∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k * p))) +
      (∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k * p)) =
      ∑ r ∈ Finset.Ico 1 (p + 1), ((r : ℤ) + (p : ℤ) * m) ^ (2 * k * p) := by
    ring
  rwa [halg] at htot

/-- 奇次幂对称抵消引理：对奇素数 `p ≥ 3` 和 `k ≥ 1`，`p ∣ ∑ r ∈ Ico 1 (p + 1), r ^ (2 * k - 1)`。 -/
theorem dvd_sum_Ico_odd_pow {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk1 : 1 ≤ k) :
    (p : ℤ) ∣ ∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsplit : Finset.Ico 1 (p + 1) = insert p (Finset.Ico 1 p) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  apply dvd_add
  · exact dvd_pow_self (p : ℤ) (by omega)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    let S : ZMod p := ∑ r ∈ Finset.Ico 1 p, (r : ZMod p) ^ (2 * k - 1)
    change S = 0
    have hrefl : S = -S := by
      calc
        S = ∑ r ∈ Finset.Ico 1 p, ((p - r : ℕ) : ZMod p) ^ (2 * k - 1) := by
            refine Finset.sum_nbij' (fun r => p - r) (fun r => p - r) ?_ ?_ ?_ ?_ ?_
            · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
            · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
            · intro r hr; rw [Finset.mem_Ico] at hr; omega
            · intro r hr; rw [Finset.mem_Ico] at hr; omega
            · intro r hr
              rw [Finset.mem_Ico] at hr
              have hpr : p - (p - r) = r := by omega
              rw [hpr]
        _ = ∑ r ∈ Finset.Ico 1 p, -((r : ZMod p) ^ (2 * k - 1)) := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.mem_Ico] at hr
            have hcast : ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
              rw [Nat.cast_sub (le_of_lt hr.2), ZMod.natCast_self, zero_sub]
            have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
            rw [hcast, hodd.neg_pow]
        _ = -S := by simp [S]
    have h2S : (2 : ZMod p) * S = 0 := by
      calc
        (2 : ZMod p) * S = S + S := two_mul S
        _ = S + (-S) := by conv_lhs => rhs; rw [hrefl]
        _ = 0 := add_neg_cancel S
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    exact (mul_eq_zero.mp h2S).resolve_left h2_ne

/-- **任意平移周期块偶次幂和模 `p^2` 平移不变性**：
对奇素数 `p ≥ 3`、`k ≥ 1` 和任意整数 `m : ℤ`，
`∑ a ∈ Icc (m * p + 1) ((m + 1) * p), a ^ (2 * k)` 与 `∑ r ∈ range p, r ^ (2 * k)` 模 `p^2` 同余。 -/
theorem sq_dvd_block_even_pow_sum_sub_range_sum {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk1 : 1 ≤ k) (m : ℤ) :
    (p : ℤ) ^ 2 ∣
      ((∑ a ∈ Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ)), a ^ (2 * k)) -
        (∑ r ∈ Finset.range p, (r : ℤ) ^ (2 * k))) := by
  rw [sum_Icc_block_eq_sum_Ico p m (fun a => a ^ (2 * k))]
  -- 第 1 步：利用一阶射流求和引理比较 Ico 1 (p + 1) 上 (r + p * m)^(2k) 与 r^(2k)
  have hjet := sq_dvd_weighted_sum_even_pow_sub_first_jet
    (Finset.Ico 1 (p + 1)) p (fun _ => 1)
    (fun r => (r : ℤ) + (p : ℤ) * m) (fun r => (r : ℤ)) (fun _ => m)
    (fun _ _ => rfl) hk1
  simp only [one_mul] at hjet
  have hderiv_p2 : (p : ℤ) ^ 2 ∣
      2 * (k : ℤ) * (p : ℤ) * ∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k - 1) * m := by
    have hpull : (∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k - 1) * m) =
        (∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k - 1)) * m := by
      rw [Finset.sum_mul]
    rw [hpull]
    rcases dvd_sum_Ico_odd_pow hp hp3 hk1 with ⟨t, ht⟩
    refine ⟨2 * (k : ℤ) * t * m, ?_⟩
    rw [ht]
    ring
  have hshift := dvd_add hjet hderiv_p2
  have halg1 : ((∑ r ∈ Finset.Ico 1 (p + 1), ((r : ℤ) + (p : ℤ) * m) ^ (2 * k)) -
        (∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k)) -
        2 * (k : ℤ) * (p : ℤ) * ∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k - 1) * m) +
      2 * (k : ℤ) * (p : ℤ) * ∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k - 1) * m =
      (∑ r ∈ Finset.Ico 1 (p + 1), ((r : ℤ) + (p : ℤ) * m) ^ (2 * k)) -
        (∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k)) := by
    ring
  rw [halg1] at hshift
  -- 第 2 步：比较 Ico 1 (p + 1) 与 range p（两端仅差 r = p 的 p^(2k) 与 r = 0 的 0^(2k) = 0）
  have hrange_diff : (p : ℤ) ^ 2 ∣
      ((∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k)) -
        (∑ r ∈ Finset.range p, (r : ℤ) ^ (2 * k))) := by
    have h1 : Finset.Ico 1 (p + 1) = insert p (Finset.Ico 1 p) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero]
    have h0 : (0 : ℤ) ^ (2 * k) = 0 := zero_pow (by omega)
    rw [h0, zero_add, add_sub_cancel_right]
    exact pow_dvd_pow (p : ℤ) (by omega)
  have htot := dvd_add hshift hrange_diff
  have halg2 : ((∑ r ∈ Finset.Ico 1 (p + 1), ((r : ℤ) + (p : ℤ) * m) ^ (2 * k)) -
      (∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k))) +
      ((∑ r ∈ Finset.Ico 1 (p + 1), (r : ℤ) ^ (2 * k)) -
        (∑ r ∈ Finset.range p, (r : ℤ) ^ (2 * k))) =
      (∑ r ∈ Finset.Ico 1 (p + 1), ((r : ℤ) + (p : ℤ) * m) ^ (2 * k)) -
        (∑ r ∈ Finset.range p, (r : ℤ) ^ (2 * k)) := by
    ring
  rwa [halg2] at htot

/- ## 4. Faulhaber 幂和在 Kummer 范围 `2 * k ≤ p - 3` 内的模 `p^2` 局部整展开 -/

/-- 在 Kummer 范围 `1 ≤ k` 且 `2 * k ≤ p - 3` 内，基本块 Faulhaber 幂和满足：
`IsLocalZeroMod p (((∑ r ∈ range p, (r : ℚ) ^ (2 * k)) - (p : ℚ) * bernoulli (2 * k)) / (p : ℚ))`。 -/
theorem isLocalZeroMod_faulhaber_range_div_prime {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ p - 3) :
    IsLocalZeroMod p
      (((∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) - (p : ℚ) * bernoulli (2 * k)) / (p : ℚ)) := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2k1_ne : ((2 * k : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  -- 应用 Mathlib 的 Faulhaber 定理 sum_range_pow
  have hfaul := sum_range_pow p (2 * k)
  rw [Finset.sum_range_succ] at hfaul
  have hlast : bernoulli (2 * k) * (Nat.choose (2 * k + 1) (2 * k) : ℚ) *
      (p : ℚ) ^ (2 * k + 1 - 2 * k) / (((2 * k : ℕ) : ℚ) + 1) =
      (p : ℚ) * bernoulli (2 * k) := by
    have hsub1 : 2 * k + 1 - 2 * k = 1 := by omega
    rw [hsub1, pow_one, Nat.choose_succ_self_right]
    have hcast1 : ((2 * k + 1 : ℕ) : ℚ) = ((2 * k : ℕ) : ℚ) + 1 := by push_cast; ring
    rw [hcast1]
    field_simp [h2k1_ne]
  rw [hlast] at hfaul
  have hrem_eq : ((∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) - (p : ℚ) * bernoulli (2 * k)) /
      (p : ℚ) =
      ∑ i ∈ Finset.range (2 * k),
        bernoulli i * (Nat.choose (2 * k + 1) i : ℚ) * (p : ℚ) ^ (2 * k - i) /
          ((2 * k + 1 : ℕ) : ℚ) := by
    have hsub : (∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) - (p : ℚ) * bernoulli (2 * k) =
        ∑ i ∈ Finset.range (2 * k),
          bernoulli i * (Nat.choose (2 * k + 1) i : ℚ) * (p : ℚ) ^ (2 * k + 1 - i) /
            (((2 * k : ℕ) : ℚ) + 1) := by
      linarith
    rw [hsub, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hexp : 2 * k + 1 - i = (2 * k - i) + 1 := by omega
    have hcast1 : ((2 * k + 1 : ℕ) : ℚ) = ((2 * k : ℕ) : ℚ) + 1 := by push_cast; ring
    rw [hexp, pow_succ, hcast1]
    field_simp [hp_ne]
  rw [hrem_eq]
  apply isLocalZeroMod_sum hp
  intro i hi
  rw [Finset.mem_range] at hi
  -- 第 1 因子：bernoulli i 对所有 i < 2k ≤ p - 3 均为 p-局部整
  have hBi_int : IsLocalInt p (bernoulli i) := by
    rcases i with _ | _ | i'
    · simpa using isLocalInt_intCast hp 1
    · apply isLocalInt_of_eq_div hp (a := -1) (b := 2)
      · intro hdvd2
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd2)
        omega
      · norm_num [bernoulli_one]
    · rcases Nat.even_or_odd (i' + 2) with ⟨j, hj⟩ | hodd
      · have hj1 : 1 ≤ j := by omega
        have h2j_lt : 2 * j < p - 1 := by omega
        have heq : i' + 2 = 2 * j := by omega
        rw [heq]
        exact isLocalInt_bernoulli_of_lt hp hj1 h2j_lt
      · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
        simpa using isLocalInt_intCast hp 0
  -- 第 2 因子：二项式系数除以 2k + 1（因 2k + 1 ≤ p - 2 < p，分母与 p 互素）
  have hchoose_int : IsLocalInt p
      ((Nat.choose (2 * k + 1) i : ℚ) / ((2 * k + 1 : ℕ) : ℚ)) := by
    apply isLocalInt_of_eq_div hp
      (a := (Nat.choose (2 * k + 1) i : ℤ)) (b := (2 * k + 1 : ℤ))
    · intro hdvd
      have : p ≤ 2 * k + 1 := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hdvd)
      omega
    · push_cast
      rfl
  -- 第 3 因子：p^(2k - i) 满足 2k - i ≥ 1，故模 p 同余于 0
  have hpow_zero : IsLocalZeroMod p ((p : ℚ) ^ (2 * k - i)) := by
    apply isLocalZeroMod_of_eq_div hp (a := (p : ℤ) ^ (2 * k - i)) (b := 1)
    · exact not_prime_int_dvd_one hp
    · exact dvd_pow_self (p : ℤ) (by omega)
    · push_cast
      ring
  have hrew : bernoulli i * (Nat.choose (2 * k + 1) i : ℚ) * (p : ℚ) ^ (2 * k - i) /
      ((2 * k + 1 : ℕ) : ℚ) =
      (bernoulli i * ((Nat.choose (2 * k + 1) i : ℚ) / ((2 * k + 1 : ℕ) : ℚ))) *
        (p : ℚ) ^ (2 * k - i) := by
    ring
  rw [hrew]
  exact isLocalZeroMod_mul_left hp (isLocalInt_mul hp hBi_int hchoose_int) hpow_zero

/- ## 5. 主定理：任意平移周期块上的一阶算术射流伯努利幂矩定理与特征 0 判别准则 -/

/-- **核心桥梁主定理（任意平移周期块上的一阶算术射流伯努利幂矩同余定理）**：
对任意素数 `p ≥ 5`、合法指标 `1 ≤ k` 且 `2 * k ≤ p - 3` 以及任意平移块 `m : ℤ`，有
`IsLocalZeroMod p ((∑ a ∈ Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ)), ((a ^ (2 * k - 1) * fermatJet p a : ℤ) : ℚ)) - bernoulli (2 * k) / (2 * (k : ℚ)))`。 -/
theorem isLocalZeroMod_fermatJet_moment_sub_bernoulli_div {p k : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ p - 3) (m : ℤ) :
    IsLocalZeroMod p
      ((∑ a ∈ Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ)),
          ((a ^ (2 * k - 1) * fermatJet p a : ℤ) : ℚ)) -
        bernoulli (2 * k) / (2 * (k : ℚ))) := by
  let I := Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ))
  let M : ℤ := ∑ a ∈ I, a ^ (2 * k - 1) * fermatJet p a
  -- 1. 在整个块 I 上对逐点模 p^2 射流展开求和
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
  -- 2. 结合 ∑ a ∈ I, a^(2kp) ≡ 0 (mod p^2) 与平移不变性 ∑ a ∈ I, a^(2k) ≡ ∑ r ∈ range p, r^(2k) (mod p^2)
  have hteich := sq_dvd_block_sum_pow_two_mul_prime hp hp5 hk1 hk2 m
  have hshift := sq_dvd_block_even_pow_sum_sub_range_sum hp (by omega) hk1 m
  have hcomb : (p : ℤ) ^ 2 ∣
      ((∑ r ∈ Finset.range p, (r : ℤ) ^ (2 * k)) - 2 * (k : ℤ) * (p : ℤ) * M) := by
    have h12 := dvd_add hsum_jet hteich
    have h123 := dvd_sub h12 hshift
    have halg : (((∑ a ∈ I, a ^ (2 * k)) - (∑ a ∈ I, a ^ (2 * k * p)) -
          2 * (k : ℤ) * (p : ℤ) * M) + (∑ a ∈ I, a ^ (2 * k * p))) -
        ((∑ a ∈ I, a ^ (2 * k)) - (∑ r ∈ Finset.range p, (r : ℤ) ^ (2 * k))) =
        (∑ r ∈ Finset.range p, (r : ℤ) ^ (2 * k)) - 2 * (k : ℤ) * (p : ℤ) * M := by
      ring
    rwa [halg] at h123
  -- 3. 除以 2 * k * p（因 1 ≤ 2k ≤ p - 3 < p，p ∤ 2k）
  rcases hcomb with ⟨q, hq⟩
  have hnot_dvd_2k : ¬ (p : ℤ) ∣ (2 * (k : ℤ)) := by
    intro hdvd
    have hnat : p ∣ 2 * k := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
    have hle : p ≤ 2 * k := Nat.le_of_dvd (by omega) hnat
    omega
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2k_ne : (2 * (k : ℚ)) ≠ 0 := by positivity
  have hjet_mod : IsLocalZeroMod p
      ((M : ℚ) - (∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) / (2 * (k : ℚ) * (p : ℚ))) := by
    apply isLocalZeroMod_of_eq_div hp (a := -(p : ℤ) * q) (b := 2 * (k : ℤ)) hnot_dvd_2k
      (dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl (p : ℤ))) q)
    have hq_rat : (∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) =
        2 * (k : ℚ) * (p : ℚ) * (M : ℚ) + (p : ℚ) ^ 2 * (q : ℚ) := by
      have h0 : (∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) -
          2 * (k : ℚ) * (p : ℚ) * (M : ℚ) = (p : ℚ) ^ 2 * (q : ℚ) := by
        exact_mod_cast hq
      linarith
    rw [hq_rat]
    field_simp [hp_ne, h2k_ne]
    push_cast
    ring
  -- 4. 结合 Faulhaber 局部整展开并乘以 1 / (2k)
  have hfaul := isLocalZeroMod_faulhaber_range_div_prime hp hp5 hk1 hk2
  have hinv_2k : IsLocalInt p ((1 : ℚ) / (2 * (k : ℚ))) := by
    apply isLocalInt_of_eq_div hp (a := 1) (b := 2 * (k : ℤ)) hnot_dvd_2k
    push_cast
    rfl
  have hfaul_scaled := isLocalZeroMod_mul_right hp hfaul hinv_2k
  have hfinal := isLocalZeroMod_add hp hjet_mod hfaul_scaled
  have halg_final : ((M : ℚ) - (∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) /
        (2 * (k : ℚ) * (p : ℚ))) +
      (((∑ r ∈ Finset.range p, (r : ℚ) ^ (2 * k)) - (p : ℚ) * bernoulli (2 * k)) / (p : ℚ)) *
        ((1 : ℚ) / (2 * (k : ℚ))) =
      (M : ℚ) - bernoulli (2 * k) / (2 * (k : ℚ)) := by
    field_simp [hp_ne, h2k_ne]
    ring
  rw [halg_final] at hfinal
  simpa only [M, I, Int.cast_sum] using hfinal

/-- 单指标整除等价桥梁：对素数 `p ≥ 5`、`1 ≤ k` 且 `2 * k ≤ p - 3` 及任意平移块 `m : ℤ`，
整数射流矩被 `p` 整除当且仅当 `B_{2k}` 的既约分子被 `p` 整除。 -/
theorem dvd_fermatJet_moment_iff_dvd_bernoulli_num {p k : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ p - 3) (m : ℤ) :
    (p : ℤ) ∣
        (∑ a ∈ Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ)),
          a ^ (2 * k - 1) * fermatJet p a) ↔
      (p : ℤ) ∣ (bernoulli (2 * k)).num := by
  let M : ℤ := ∑ a ∈ Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ)),
    a ^ (2 * k - 1) * fermatJet p a
  have hmain : IsLocalZeroMod p ((M : ℚ) - bernoulli (2 * k) / (2 * (k : ℚ))) := by
    simpa only [M, Int.cast_sum] using
      isLocalZeroMod_fermatJet_moment_sub_bernoulli_div hp hp5 hk1 hk2 m
  have hB_int : IsLocalInt p (bernoulli (2 * k)) :=
    isLocalInt_bernoulli_of_lt hp hk1 (by omega)
  have hnot_dvd_2k : ¬ (p : ℤ) ∣ (2 * (k : ℤ)) := by
    intro hdvd
    have hnat : p ∣ 2 * k := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
    have hle : p ≤ 2 * k := Nat.le_of_dvd (by omega) hnat
    omega
  have h2k_ne : (2 * (k : ℚ)) ≠ 0 := by positivity
  constructor
  · intro hdvdM
    have hM_zero : IsLocalZeroMod p (M : ℚ) :=
      isLocalZeroMod_of_eq_div hp (a := M) (b := 1) (not_prime_int_dvd_one hp) hdvdM (by simp)
    have hquot_zero : IsLocalZeroMod p (bernoulli (2 * k) / (2 * (k : ℚ))) := by
      have hsub := isLocalZeroMod_sub hp hM_zero hmain
      have halg : (M : ℚ) - ((M : ℚ) - bernoulli (2 * k) / (2 * (k : ℚ))) =
          bernoulli (2 * k) / (2 * (k : ℚ)) := by ring
      rwa [halg] at hsub
    have h2k_int : IsLocalInt p (2 * (k : ℚ)) := by
      simpa using isLocalInt_intCast hp (2 * (k : ℤ))
    have hB_zero := isLocalZeroMod_mul_right hp hquot_zero h2k_int
    have hcancel : (bernoulli (2 * k) / (2 * (k : ℚ))) * (2 * (k : ℚ)) = bernoulli (2 * k) :=
      div_mul_cancel₀ _ h2k_ne
    rw [hcancel] at hB_zero
    exact hB_zero.2
  · intro hdvdB
    have hB_zero : IsLocalZeroMod p (bernoulli (2 * k)) := ⟨hB_int, hdvdB⟩
    have hinv_int : IsLocalInt p ((1 : ℚ) / (2 * (k : ℚ))) := by
      apply isLocalInt_of_eq_div hp (a := 1) (b := 2 * (k : ℤ)) hnot_dvd_2k
      push_cast
      rfl
    have hquot_zero : IsLocalZeroMod p (bernoulli (2 * k) / (2 * (k : ℚ))) := by
      have hprod := isLocalZeroMod_mul_right hp hB_zero hinv_int
      have halg : bernoulli (2 * k) * ((1 : ℚ) / (2 * (k : ℚ))) =
          bernoulli (2 * k) / (2 * (k : ℚ)) := by ring
      rwa [halg] at hprod
    have hM_zero : IsLocalZeroMod p (M : ℚ) := by
      have hadd := isLocalZeroMod_add hp hmain hquot_zero
      have halg : ((M : ℚ) - bernoulli (2 * k) / (2 * (k : ℚ))) +
          bernoulli (2 * k) / (2 * (k : ℚ)) = (M : ℚ) := by ring
      rwa [halg] at hadd
    simpa using hM_zero.2

/-- **直接推论 1（特征 0 算术射流正则素数判别准则 — 任一固定平移块 `m : ℤ` 版）**：
奇素数 `p ≥ 5` 是伯努利正则素数，当且仅当对给定平移块 `m : ℤ` 及所有 `k ∈ Finset.Icc 1 ((p - 3) / 2)`，
整数射流矩 `∑ a ∈ Icc (m * p + 1) ((m + 1) * p), a ^ (2 * k - 1) * fermatJet p a` 均不被 `(p : ℤ)` 整除。 -/
theorem mem_bernoulliRegularPrimes_iff_fermatJet_moment_not_dvd {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (m : ℤ) :
    p ∈ bernoulliRegularPrimes ↔
      ∀ k ∈ Finset.Icc 1 ((p - 3) / 2),
        ¬ ((p : ℤ) ∣ ∑ a ∈ Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ)),
          a ^ (2 * k - 1) * fermatJet p a) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  simp only [bernoulliRegularPrimes, Set.mem_ofPred, IsIrregular]
  push Not
  constructor
  · rintro ⟨_, hreg⟩ k hk
    rw [Finset.mem_Icc] at hk
    have h2k_le : 2 * k ≤ p - 3 := by
      rcases hodd with ⟨s, hs⟩
      omega
    rw [dvd_fermatJet_moment_iff_dvd_bernoulli_num hp hp5 hk.1 h2k_le m]
    exact hreg (2 * k) (Finset.mem_Icc.mpr ⟨by omega, h2k_le⟩) ⟨k, by ring⟩
  · intro hjet
    refine ⟨hp, ?_⟩
    intro l hl heven
    rw [Finset.mem_Icc] at hl
    rcases heven with ⟨k, rfl⟩
    have hk_eq : k + k = 2 * k := by ring
    rw [hk_eq] at hl ⊢
    have hk_mem : k ∈ Finset.Icc 1 ((p - 3) / 2) := by
      rw [Finset.mem_Icc]
      omega
    rw [← dvd_fermatJet_moment_iff_dvd_bernoulli_num hp hp5 (by omega) hl.2 m]
    exact hjet k hk_mem

/-- **直接推论 2（特征 0 算术射流正则素数判别准则 — 全平移块一致版）**：
奇素数 `p ≥ 5` 是伯努利正则素数，当且仅当对**一切**平移块 `m : ℤ` 及所有 `k ∈ Finset.Icc 1 ((p - 3) / 2)`，
对应整数射流矩均不被 `(p : ℤ)` 整除。 -/
theorem mem_bernoulliRegularPrimes_iff_forall_block_fermatJet_moment_not_dvd
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∈ bernoulliRegularPrimes ↔
      ∀ (m : ℤ), ∀ k ∈ Finset.Icc 1 ((p - 3) / 2),
        ¬ ((p : ℤ) ∣ ∑ a ∈ Finset.Icc (m * (p : ℤ) + 1) ((m + 1) * (p : ℤ)),
          a ^ (2 * k - 1) * fermatJet p a) := by
  constructor
  · intro hreg m
    exact (mem_bernoulliRegularPrimes_iff_fermatJet_moment_not_dvd hp hp5 m).mp hreg
  · intro hall
    exact (mem_bernoulliRegularPrimes_iff_fermatJet_moment_not_dvd hp hp5 0).mpr (hall 0)

end ArithmeticJetBernoulli

/- ## 6. 公理依赖审计 (`#print axioms`) -/

#print axioms ArithmeticJetBernoulli.eq_pow_add_mul_fermatJet
#print axioms ArithmeticJetBernoulli.sq_dvd_even_pow_sub_pow_two_mul_prime_sub_jet
#print axioms ArithmeticJetBernoulli.sq_dvd_block_sum_pow_two_mul_prime
#print axioms ArithmeticJetBernoulli.sq_dvd_block_even_pow_sum_sub_range_sum
#print axioms ArithmeticJetBernoulli.isLocalZeroMod_fermatJet_moment_sub_bernoulli_div
#print axioms ArithmeticJetBernoulli.dvd_fermatJet_moment_iff_dvd_bernoulli_num
#print axioms ArithmeticJetBernoulli.mem_bernoulliRegularPrimes_iff_fermatJet_moment_not_dvd
#print axioms ArithmeticJetBernoulli.mem_bernoulliRegularPrimes_iff_forall_block_fermatJet_moment_not_dvd
