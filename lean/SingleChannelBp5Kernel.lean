/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import RaabeWieferichQuadratic

/-!
# 单区间 `{3, 4}` 单通道幺模左零空间混合核与 `B_{p-5}` 秩亏代数基石 (`SingleChannelBp5Kernel`)

本模块无条件形式化证明 `notes/13_Simplex_Pade_Bp5_Breakthrough_Attempt.md` §2.2.1（定理 2.1）中
单区间 `(p/4, p/3)` 单通道（`κ = 1`）幺模左零空间混合核 `K_{m1, m2}^mix` 的四大代数基石定理
（严格零 `sorry`、零自定义 `axiom`、零 `native_decide`）：

1. **单区间 `(p/4, p/3)` 的 Raabe–Faulhaber 模 `p` 精确约化定理（覆盖一切素数 `p ≥ 7`）**：
   - 定义自然数采样区间 `S_p p := Finset.Ioc (p / 4) (p / 3)`（对不被 `3, 4` 整除的素数 `p ≥ 7`，
     精确等价于实数开区间 `(p/4, p/3)` 内的整数条件 `p < 4 * t ∧ 3 * t < p`）及负奇幂和
     `H3Mod p`、`H5Mod p`（以及一般奇阶 `HOddMod p k`）；
   - 通过形式导数降阶在 `ℚ[X]` 中无条件证明伯努利多项式的 Raabe 倍乘公式
     `d ^ (n - 1) * ∑ j ∈ range d, B_n(x + j / d) = B_n(d * x)`，结合偶指标对称性
     `B_n(1 - x) = B_n(x)` 与局部模 `p` 同态 `ratModP p`，对一切素数 `p ≥ 7` 无条件证明：
     * `H3Mod_eq_five_bernoulli` : `H3Mod p = 5 * ratModP p (bernoulli (p - 3))`；
     * `H5Mod_eq_seventyFive_bernoulli` : `H5Mod p = 75 * ratModP p (bernoulli (p - 5))`；
     * `H5Mod_eq_zero_iff_dvd_bernoulli_sub_five` : `H5Mod p = 0 ↔ (p : ℤ) ∣ (bernoulli (p - 5)).num`。

2. **非对称阶池 `{1,2,3,4} × {1,2}` 的幺模对合消-`C_3` 与满核心秩-`C_5` 定理（定理 2.1(1)）**：
   - 形式化低阶 `C_3` 留数矩阵 `lowC3Matrix m1 m2`（前 `m1` 个 `2×2` 对角块为 `[[0, 1], [1, 0]]`，
     后 `m2 - m1` 个对角元为 `1`），证明其自逆性 `M * M = 1` 与幺模性 `M.det = (-1)^m1`（`|M.det| = 1`）；
   - 形式化真实有理部分分式总留数算子 `residueCk` 与左零空间修正组合
     `UMix = EMain - C3Main * lowC3Matrix * ELow`，严格证明混合核的总三阶留数矩阵恒为零矩阵
     `C3Mix m1 m2 = 0`（且一切 `k ≥ 7` 高阶留数矩阵恒为 `0`），同时五阶留数矩阵 `C5Mix m1 m2`
     在核心 `2 * m1 × 2 * m1` 子块上自逆且行列式为 `(-1)^m1 ≠ 0`（满核心秩 `2 * m1`）。

3. **单通道（`κ = 1`）模 `p` 秩坍缩高幂次整除引理（定理 2.1(2) 核心引擎）**：
   - 通过多项式环 `ℤ[X]` / `ℚ[X]` 行多重线性单项式展开与子空间维数鸽巢论证（零 Smith 标准型依赖），
     无条件证明普适整矩阵高幂次秩亏整除定理 `pow_sub_rank_dvd_det_of_mod_factor`：
     若 `M : Matrix (Fin n) (Fin n) ℤ` 在 `ZMod p` 中分解为 `n × s` 与 `s × n` 矩阵之积（`s ≤ n`），
     则 `(p : ℤ) ^ (n - s) ∣ M.det`；
   - 结合 (1)(2) 证明：当素数 `p ≥ 7`、`(p : ℤ) ∣ (bernoulli (p - 5)).num` 且 `#(S_p p) ≤ m1 + m2` 时，
     任何模 `p` 同余于 `UMixEval * VEvalᵀ - 2 * H5Mod p • C5MixMod` 的整化矩阵行列式必被
     `(p : ℤ) ^ ((m1 + m2) - #(S_p p))` 整除。

4. **临界尺度 `#(S_q) = n` 处奇有理列求值方阵 `VEval` 的无条件可逆定理（定理 2.1(4)）**：
   - 对任意 `1 ≤ m1 ≤ m2`（`n = m1 + m2`）与素数 `q > 4 * m2`（满足 `#(S_p q) = n`），
     利用奇偶反射零点集 `S_p q ∪ (- S_p q) ∪ {0}`（恰含 `2 * n + 1` 个模 `q` 互异元）与通分分子次数上界
     `≤ 2 * n - 1` 迫使分子多项式恒为零，并经极点逐点消元无条件证明列求值方阵 `VEvalSquare` 在 `ZMod q`
     上非奇异（`IsUnit VEvalSquare.det`）。
-/

open Finset Matrix
open WeightedRadicalReduction EulerBernoulliRigidity ArithmeticJetBernoulli HankelRunLengthRigidity
open DoublePrimePoleReciprocity RaabeWieferichQuadratic

namespace SingleChannelBp5Kernel

/- ## 0. 域上多项式根个数超限归零辅助引理 -/

/-- 在任意域 `F` 上，若多项式 `P : Polynomial F` 在基数严格大于 `P.natDegree` 的有限集 `Z` 上处处为零，
则 `P` 必为零多项式。 -/
theorem eq_zero_of_card_roots_gt {F : Type*} [Field F] {P : Polynomial F}
    (Z : Finset F) (hroots : ∀ x ∈ Z, P.eval x = 0) (hgt : P.natDegree < Z.card) :
    P = 0 := by
  classical
  by_contra hP
  have hsub : Z ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hroots x hx
  have h1 : Z.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
  have h3 : Multiset.card P.roots ≤ P.natDegree := Polynomial.card_roots' P
  omega

/- ## 1. 单区间 `(p/4, p/3)` 的 Raabe–Faulhaber 模 `p` 精确约化定理 -/

/-- 单区间 `{3, 4}` 的自然数采样集 `S_p p := (p / 4, p / 3] ∩ ℕ = Finset.Ioc (p / 4) (p / 3)`。
对不被 `3, 4` 整除的正整数（特别是一切素数 `p ≥ 5`），它精确对应实数开区间 `(p/4, p/3)` 内的全体整数
`{t ∈ ℕ | p < 4 * t ∧ 3 * t < p}`。 -/
def S_p (p : ℕ) : Finset ℕ :=
  Finset.Ioc (p / 4) (p / 3)

theorem S_p_eq_Icc (p : ℕ) : S_p p = Finset.Icc (p / 4 + 1) (p / 3) := by
  ext t
  simp only [S_p, Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- 当 `3 ∤ p` 且 `4 ∤ p` 时，`t ∈ S_p p` 等价于精确严格不等式 `p < 4 * t ∧ 3 * t < p`。 -/
theorem mem_S_p_iff {p t : ℕ} (hp3 : ¬ 3 ∣ p) (hp4 : ¬ 4 ∣ p) :
    t ∈ S_p p ↔ p < 4 * t ∧ 3 * t < p := by
  rw [S_p, Finset.mem_Ioc]
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hmod4 : p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  omega

theorem mem_S_p_iff_of_prime_ge_five {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    t ∈ S_p p ↔ p < 4 * t ∧ 3 * t < p := by
  refine mem_S_p_iff ?_ ?_
  · intro h3
    rcases (Nat.dvd_prime hp).mp h3 with h1 | h3eq <;> omega
  · intro ⟨k, hk⟩
    have h2 : 2 ∣ p := ⟨2 * k, by omega⟩
    rcases (Nat.dvd_prime hp).mp h2 with h1 | h2eq <;> omega

/-- 临界尺度 `q = 12 * n + 1` 处，采样集 `S_p (12 * n + 1)` 的基数恒等于 `n`。 -/
theorem card_S_p_twelve_mul_add_one (n : ℕ) :
    (S_p (12 * n + 1)).card = n := by
  rw [S_p, Nat.card_Ioc]
  omega

/-- 单区间 `S_p p` 上的模 `p` 一般负奇次幂和：`HOddMod p k = ∑_{t ∈ S_p} (t^(2k+1))⁻¹`。 -/
def HOddMod (p k : ℕ) : ZMod p :=
  ∑ t ∈ S_p p, ((t : ZMod p) ^ (2 * k + 1))⁻¹

/-- 单区间 `S_p p` 上的模 `p` 负三次幂和 `H_3(p)`。 -/
def H3Mod (p : ℕ) : ZMod p :=
  ∑ t ∈ S_p p, ((t : ZMod p) ^ 3)⁻¹

/-- 单区间 `S_p p` 上的模 `p` 负五次幂和 `H_5(p)`。 -/
def H5Mod (p : ℕ) : ZMod p :=
  ∑ t ∈ S_p p, ((t : ZMod p) ^ 5)⁻¹

theorem H3Mod_eq_HOddMod_one (p : ℕ) : H3Mod p = HOddMod p 1 := rfl

theorem H5Mod_eq_HOddMod_two (p : ℕ) : H5Mod p = HOddMod p 2 := rfl

/-- **伯努利多项式的 Raabe 倍乘恒等式（`ℚ[X]` 纯代数导数降阶证明）**：
对任意 `n ≥ 1`、`d ≥ 1` 与任意 `x : ℚ`，恒有
`(d : ℚ) ^ (n - 1) * ∑ j ∈ Finset.range d, (Polynomial.bernoulli n).eval (x + (j : ℚ) / (d : ℚ))
  = (Polynomial.bernoulli n).eval ((d : ℚ) * x)`。 -/
theorem bernoulli_poly_raabe_eval {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (x : ℚ) :
    (d : ℚ) ^ (n - 1) *
        (∑ j ∈ Finset.range d, (Polynomial.bernoulli n).eval (x + (j : ℚ) / (d : ℚ))) =
      (Polynomial.bernoulli n).eval ((d : ℚ) * x) := by
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let R_aux : Polynomial ℚ :=
    Polynomial.C ((d : ℚ) ^ n) *
        (∑ j ∈ Finset.range d,
          (Polynomial.bernoulli (n + 1)).comp (Polynomial.X + Polynomial.C ((j : ℚ) / (d : ℚ)))) -
      (Polynomial.bernoulli (n + 1)).comp (Polynomial.C (d : ℚ) * Polynomial.X)
  -- 1. 证明 R_aux(y + 1/d) = R_aux(y) 对一切 y : ℚ 成立
  have hshift : ∀ y : ℚ, R_aux.eval (y + 1 / (d : ℚ)) = R_aux.eval y := by
    intro y
    have heval : ∀ z : ℚ,
        R_aux.eval z =
          (d : ℚ) ^ n *
              (∑ j ∈ Finset.range d,
                (Polynomial.bernoulli (n + 1)).eval (z + (j : ℚ) / (d : ℚ))) -
            (Polynomial.bernoulli (n + 1)).eval ((d : ℚ) * z) := by
      intro z
      simp [R_aux, Polynomial.eval_finsetSum, Polynomial.eval_comp]
    rw [heval (y + 1 / (d : ℚ)), heval y]
    have htele :
        (∑ j ∈ Finset.range d,
            (Polynomial.bernoulli (n + 1)).eval ((y + 1 / (d : ℚ)) + (j : ℚ) / (d : ℚ))) -
          (∑ j ∈ Finset.range d,
            (Polynomial.bernoulli (n + 1)).eval (y + (j : ℚ) / (d : ℚ))) =
          ((n : ℚ) + 1) * y ^ n := by
      rw [← Finset.sum_sub_distrib]
      let f : ℕ → ℚ := fun j => (Polynomial.bernoulli (n + 1)).eval (y + (j : ℚ) / (d : ℚ))
      have hcongr :
          (∑ j ∈ Finset.range d,
              ((Polynomial.bernoulli (n + 1)).eval ((y + 1 / (d : ℚ)) + (j : ℚ) / (d : ℚ)) -
                (Polynomial.bernoulli (n + 1)).eval (y + (j : ℚ) / (d : ℚ)))) =
            ∑ j ∈ Finset.range d, (f (j + 1) - f j) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [f]
        have harg : (y + 1 / (d : ℚ)) + (j : ℚ) / (d : ℚ) = y + ((j + 1 : ℕ) : ℚ) / (d : ℚ) := by
          push_cast; ring
        rw [harg]
      rw [hcongr, Finset.sum_range_sub f d]
      dsimp [f]
      have harg0 : y + (0 : ℚ) / (d : ℚ) = y := by simp
      have hargd : y + (d : ℚ) / (d : ℚ) = 1 + y := by rw [div_self hd_ne, add_comm]
      rw [harg0, hargd, Polynomial.bernoulli_eval_one_add (n + 1) y]
      push_cast
      ring
    have hrhs_diff :
        (Polynomial.bernoulli (n + 1)).eval ((d : ℚ) * (y + 1 / (d : ℚ))) -
          (Polynomial.bernoulli (n + 1)).eval ((d : ℚ) * y) =
          (d : ℚ) ^ n * (((n : ℚ) + 1) * y ^ n) := by
      have harg : (d : ℚ) * (y + 1 / (d : ℚ)) = 1 + (d : ℚ) * y := by
        field_simp [hd_ne]; ring
      rw [harg, Polynomial.bernoulli_eval_one_add (n + 1) ((d : ℚ) * y)]
      push_cast
      rw [mul_pow]
      ring
    have hlhs :
        (d : ℚ) ^ n *
            (∑ j ∈ Finset.range d,
              (Polynomial.bernoulli (n + 1)).eval ((y + 1 / (d : ℚ)) + (j : ℚ) / (d : ℚ))) -
          (d : ℚ) ^ n *
            (∑ j ∈ Finset.range d,
              (Polynomial.bernoulli (n + 1)).eval (y + (j : ℚ) / (d : ℚ))) =
          (d : ℚ) ^ n * (((n : ℚ) + 1) * y ^ n) := by
      rw [← mul_sub, htele]
    linarith
  -- 2. 由归纳得 R_aux(k / d) = R_aux(0) 对一切 k : ℕ 成立，故 R_aux 为常数多项式
  have hperiodic : ∀ k : ℕ, R_aux.eval ((k : ℚ) / (d : ℚ)) = R_aux.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have harg : ((k + 1 : ℕ) : ℚ) / (d : ℚ) = (k : ℚ) / (d : ℚ) + 1 / (d : ℚ) := by
          push_cast; ring
        rw [harg, hshift, ih]
  let D : Polynomial ℚ := R_aux - Polynomial.C (R_aux.eval 0)
  have hD_zero : D = 0 := by
    let Z : Finset ℚ := (Finset.range (D.natDegree + 1)).image (fun k : ℕ => (k : ℚ) / (d : ℚ))
    have hinj : Function.Injective (fun k : ℕ => (k : ℚ) / (d : ℚ)) := by
      intro a b hab
      have := (div_left_inj' hd_ne).mp hab
      exact_mod_cast this
    have hZ_card : Z.card = D.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    apply eq_zero_of_card_roots_gt Z
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      simp [D, hperiodic k]
    · omega
  -- 3. 对 R_aux = C(R_aux(0)) 两边取形式导数并在 x 处求值，直接降阶得出 n 阶 Raabe 公式
  have hderiv_zero : (Polynomial.derivative R_aux).eval x = 0 := by
    have hR_eq : R_aux = Polynomial.C (R_aux.eval 0) := sub_eq_zero.mp hD_zero
    rw [hR_eq, Polynomial.derivative_C, Polynomial.eval_zero]
  have hB_deriv :
      Polynomial.derivative (Polynomial.bernoulli (n + 1)) =
        Polynomial.C ((n : ℚ) + 1) * Polynomial.bernoulli n := by
    rw [Polynomial.derivative_bernoulli_add_one]
    simp [Polynomial.C_add]
  have hderiv_calc :
      Polynomial.derivative R_aux =
        Polynomial.C ((d : ℚ) ^ n * ((n : ℚ) + 1)) *
            (∑ j ∈ Finset.range d,
              (Polynomial.bernoulli n).comp (Polynomial.X + Polynomial.C ((j : ℚ) / (d : ℚ)))) -
          Polynomial.C ((d : ℚ) * ((n : ℚ) + 1)) *
            (Polynomial.bernoulli n).comp (Polynomial.C (d : ℚ) * Polynomial.X) := by
    dsimp [R_aux]
    rw [map_sub, Polynomial.derivative_C_mul, map_sum]
    have hsum_d :
        (∑ j ∈ Finset.range d,
            Polynomial.derivative
              ((Polynomial.bernoulli (n + 1)).comp
                (Polynomial.X + Polynomial.C ((j : ℚ) / (d : ℚ))))) =
          Polynomial.C ((n : ℚ) + 1) *
            ∑ j ∈ Finset.range d,
              (Polynomial.bernoulli n).comp (Polynomial.X + Polynomial.C ((j : ℚ) / (d : ℚ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.derivative_comp, hB_deriv, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul, Polynomial.mul_comp, Polynomial.C_comp]
    have hrhs_d :
        Polynomial.derivative
            ((Polynomial.bernoulli (n + 1)).comp (Polynomial.C (d : ℚ) * Polynomial.X)) =
          Polynomial.C ((d : ℚ) * ((n : ℚ) + 1)) *
            (Polynomial.bernoulli n).comp (Polynomial.C (d : ℚ) * Polynomial.X) := by
      rw [Polynomial.derivative_comp, hB_deriv, Polynomial.derivative_C_mul,
        Polynomial.derivative_X, mul_one, Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc,
        ← Polynomial.C_mul]
    rw [hsum_d, hrhs_d, ← mul_assoc, ← Polynomial.C_mul]
  rw [hderiv_calc] at hderiv_zero
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X] at hderiv_zero
  have hdn : (d : ℚ) ^ n = (d : ℚ) * (d : ℚ) ^ (n - 1) := by
    nth_rw 1 [show n = (n - 1) + 1 by omega]
    rw [pow_succ']
  rw [hdn] at hderiv_zero
  have hfac_ne : (d : ℚ) * ((n : ℚ) + 1) ≠ 0 := mul_ne_zero hd_ne (by positivity)
  apply mul_left_cancel₀ hfac_ne
  linarith

/-- 偶阶 `n` 的伯努利多项式在 `1/3` 与 `2/3` 处的精确闭合值。 -/
theorem bernoulli_poly_eval_third_of_even {n : ℕ} (hn1 : 1 ≤ n) (hev : Even n) :
    (Polynomial.bernoulli n).eval (1 / 3 : ℚ) - bernoulli n =
      ((1 - (3 : ℚ) ^ n) / (2 * (3 : ℚ) ^ (n - 1))) * bernoulli n ∧
    (Polynomial.bernoulli n).eval (2 / 3 : ℚ) = (Polynomial.bernoulli n).eval (1 / 3 : ℚ) := by
  have hsym : (Polynomial.bernoulli n).eval (2 / 3 : ℚ) =
      (Polynomial.bernoulli n).eval (1 / 3 : ℚ) := by
    have h1 : (2 / 3 : ℚ) = 1 - (1 / 3 : ℚ) := by norm_num
    rw [h1, Polynomial.bernoulli_eval_one_sub, Even.neg_one_pow hev, one_mul]
  refine ⟨?_, hsym⟩
  have hraabe := bernoulli_poly_raabe_eval hn1 (d := 3) (by norm_num) 0
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hraabe
  have ha0 : (0 : ℚ) + ((0 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) = 0 := by norm_num
  have ha1 : (0 : ℚ) + ((1 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) = 1 / 3 := by norm_num
  have ha2 : (0 : ℚ) + ((2 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) = 2 / 3 := by norm_num
  have har : ((3 : ℕ) : ℚ) * (0 : ℚ) = 0 := by norm_num
  rw [ha0, ha1, ha2, har, Polynomial.bernoulli_eval_zero, hsym] at hraabe
  push_cast at hraabe
  have h3pow_ne : (2 : ℚ) * (3 : ℚ) ^ (n - 1) ≠ 0 := by positivity
  have h3n : (3 : ℚ) ^ n = 3 * (3 : ℚ) ^ (n - 1) := by
    nth_rw 1 [show n = (n - 1) + 1 by omega]
    rw [pow_succ']
  apply mul_left_cancel₀ h3pow_ne
  calc
    (2 * (3 : ℚ) ^ (n - 1)) * ((Polynomial.bernoulli n).eval (1 / 3 : ℚ) - bernoulli n)
        = (3 : ℚ) ^ (n - 1) *
            ((bernoulli n + (Polynomial.bernoulli n).eval (1 / 3 : ℚ)) +
              (Polynomial.bernoulli n).eval (1 / 3 : ℚ)) -
          3 * (3 : ℚ) ^ (n - 1) * bernoulli n := by ring
    _ = bernoulli n - (3 : ℚ) ^ n * bernoulli n := by rw [hraabe, h3n]
    _ = (2 * (3 : ℚ) ^ (n - 1)) *
          (((1 - (3 : ℚ) ^ n) / (2 * (3 : ℚ) ^ (n - 1))) * bernoulli n) := by
          field_simp [h3pow_ne]

/-- 偶阶 `n` 的伯努利多项式在 `1/4` 与 `3/4` 处的精确闭合值。 -/
theorem bernoulli_poly_eval_quarter_of_even {n : ℕ} (hn1 : 1 ≤ n) (hev : Even n) :
    (Polynomial.bernoulli n).eval (1 / 4 : ℚ) - bernoulli n =
      ((1 - (2 : ℚ) ^ (n - 1) - 2 * (4 : ℚ) ^ (n - 1)) / (2 * (4 : ℚ) ^ (n - 1))) * bernoulli n ∧
    (Polynomial.bernoulli n).eval (3 / 4 : ℚ) = (Polynomial.bernoulli n).eval (1 / 4 : ℚ) := by
  have hsym : (Polynomial.bernoulli n).eval (3 / 4 : ℚ) =
      (Polynomial.bernoulli n).eval (1 / 4 : ℚ) := by
    have h1 : (3 / 4 : ℚ) = 1 - (1 / 4 : ℚ) := by norm_num
    rw [h1, Polynomial.bernoulli_eval_one_sub, Even.neg_one_pow hev, one_mul]
  refine ⟨?_, hsym⟩
  have hr_half := bernoulli_poly_raabe_eval hn1 (d := 2) (by norm_num) 0
  have hr_quar := bernoulli_poly_raabe_eval hn1 (d := 2) (by norm_num) (1 / 4 : ℚ)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hr_half hr_quar
  have hh0 : (0 : ℚ) + ((0 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = 0 := by norm_num
  have hh1 : (0 : ℚ) + ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = 1 / 2 := by norm_num
  have hhr : ((2 : ℕ) : ℚ) * (0 : ℚ) = 0 := by norm_num
  have hq0 : (1 / 4 : ℚ) + ((0 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = 1 / 4 := by norm_num
  have hq1 : (1 / 4 : ℚ) + ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = 3 / 4 := by norm_num
  have hqr : ((2 : ℕ) : ℚ) * (1 / 4 : ℚ) = 1 / 2 := by norm_num
  rw [hh0, hh1, hhr, Polynomial.bernoulli_eval_zero] at hr_half
  rw [hq0, hq1, hqr, hsym] at hr_quar
  push_cast at hr_half hr_quar
  have h4_eq : (4 : ℚ) ^ (n - 1) = (2 : ℚ) ^ (n - 1) * (2 : ℚ) ^ (n - 1) := by
    rw [← mul_pow]; norm_num
  have h4pow_ne : (2 : ℚ) * (4 : ℚ) ^ (n - 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ h4pow_ne
  calc
    (2 * (4 : ℚ) ^ (n - 1)) * ((Polynomial.bernoulli n).eval (1 / 4 : ℚ) - bernoulli n)
        = (2 : ℚ) ^ (n - 1) *
            ((2 : ℚ) ^ (n - 1) *
              ((Polynomial.bernoulli n).eval (1 / 4 : ℚ) +
                (Polynomial.bernoulli n).eval (1 / 4 : ℚ))) -
          2 * (4 : ℚ) ^ (n - 1) * bernoulli n := by rw [h4_eq]; ring
    _ = (2 : ℚ) ^ (n - 1) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) -
          2 * (4 : ℚ) ^ (n - 1) * bernoulli n := by rw [hr_quar]
    _ = (bernoulli n - (2 : ℚ) ^ (n - 1) * bernoulli n) -
          2 * (4 : ℚ) ^ (n - 1) * bernoulli n := by
          have : (2 : ℚ) ^ (n - 1) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) =
              bernoulli n - (2 : ℚ) ^ (n - 1) * bernoulli n := by linarith
          rw [this]
    _ = (2 * (4 : ℚ) ^ (n - 1)) *
          (((1 - (2 : ℚ) ^ (n - 1) - 2 * (4 : ℚ) ^ (n - 1)) / (2 * (4 : ℚ) ^ (n - 1))) *
            bernoulli n) := by
          field_simp [h4pow_ne]

/-- 对任意奇素数 `p ≥ 3` 与任意指标 `i < p - 1`（包含 `i = 0, 1` 及一切奇偶指标），
`bernoulli i` 均为 `p`-局部整的（`IsLocalInt p (bernoulli i)`）。 -/
theorem isLocalInt_bernoulli_of_lt_pred {p i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hi : i < p - 1) :
    IsLocalInt p (bernoulli i) := by
  by_cases hi0 : i = 0
  · subst hi0; rw [bernoulli_zero]; simpa using isLocalInt_intCast hp 1
  · by_cases hi1 : i = 1
    · subst hi1
      rw [bernoulli_one]
      have hnot2 : ¬ (p : ℤ) ∣ 2 := by
        intro hdvd
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
        omega
      exact isLocalInt_of_eq_div hp (a := -1) (b := 2) hnot2 (by norm_num)
    · by_cases hev : Even i
      · rcases hev with ⟨j, rfl⟩
        have h2j : j + j = 2 * j := by ring
        rw [h2j] at hi ⊢
        exact isLocalInt_bernoulli_of_lt hp (by omega) hi
      · have hodd : Odd i := Nat.not_even_iff_odd.mp hev
        rw [bernoulli_eq_zero_of_odd hodd (by omega)]
        simpa using isLocalInt_intCast hp 0

/-- `IsLocalInt p` 对非负次幂封闭。 -/
theorem isLocalInt_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsLocalInt p x) (m : ℕ) :
    IsLocalInt p (x ^ m) := by
  induction m with
  | zero => rw [pow_zero]; simpa using isLocalInt_intCast hp 1
  | succ m ih => rw [pow_succ]; exact isLocalInt_mul hp ih hx

theorem ratModP_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsLocalInt p x) (m : ℕ) :
    ratModP p (x ^ m) = (ratModP p x) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; simpa using ratModP_intCast hp 1
  | succ m ih =>
      rw [pow_succ, pow_succ, ratModP_mul hp (isLocalInt_pow hp hx m) hx, ih]

/-- 当 `n < p - 1` 且 `p ≥ 3` 时，`Polynomial.bernoulli n` 在任意 `p`-局部整点处的求值仍为 `p`-局部整，
且其 `ratModP p` 约化值仅依赖于自变量的 `ratModP p` 约化值。 -/
theorem isLocalInt_bernoulli_poly_eval {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : n < p - 1) {x : ℚ} (hx : IsLocalInt p x) :
    IsLocalInt p ((Polynomial.bernoulli n).eval x) := by
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum]
  apply isLocalInt_sum hp
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Polynomial.eval_monomial]
  exact isLocalInt_mul hp
    (isLocalInt_mul hp (isLocalInt_bernoulli_of_lt_pred hp hp3 (by omega))
      (by simpa using isLocalInt_intCast hp (Nat.choose n i : ℤ)))
    (isLocalInt_pow hp hx (n - i))

theorem ratModP_bernoulli_poly_eval_congr {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : n < p - 1) {x y : ℚ} (hx : IsLocalInt p x) (hy : IsLocalInt p y)
    (hxy : ratModP p x = ratModP p y) :
    ratModP p ((Polynomial.bernoulli n).eval x) =
      ratModP p ((Polynomial.bernoulli n).eval y) := by
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  have hterm_int : ∀ (z : ℚ), IsLocalInt p z → ∀ i ∈ Finset.range (n + 1),
      IsLocalInt p ((Polynomial.monomial (n - i) (bernoulli i * (Nat.choose n i : ℚ))).eval z) := by
    intro z hz i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.eval_monomial]
    exact isLocalInt_mul hp
      (isLocalInt_mul hp (isLocalInt_bernoulli_of_lt_pred hp hp3 (by omega))
        (by simpa using isLocalInt_intCast hp (Nat.choose n i : ℤ)))
      (isLocalInt_pow hp hz (n - i))
  rw [ratModP_sum hp _ _ (hterm_int x hx), ratModP_sum hp _ _ (hterm_int y hy)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [Polynomial.eval_monomial]
  have hBi : IsLocalInt p (bernoulli i) := isLocalInt_bernoulli_of_lt_pred hp hp3 (by omega)
  have hCi : IsLocalInt p (Nat.choose n i : ℚ) := by
    simpa using isLocalInt_intCast hp (Nat.choose n i : ℤ)
  rw [ratModP_mul hp (isLocalInt_mul hp hBi hCi) (isLocalInt_pow hp hx (n - i)),
    ratModP_mul hp (isLocalInt_mul hp hBi hCi) (isLocalInt_pow hp hy (n - i)),
    ratModP_pow hp hx (n - i), ratModP_pow hp hy (n - i), hxy]

/-- **广义单区间 `(p/4, p/3)` 任意负奇次幂和模 `p` 闭合定理**：
对任意素数 `p` 与正整数 `k ≥ 1` 满足 `2 * k + 3 ≤ p`（特别地对 `k = 1, 2` 覆盖一切素数 `p ≥ 7`），
在 `ZMod p` 中恒有：
`HOddMod p k = ((4^(2k+1) - 3^(2k+1) - 2^(2k+1) + 1 : ZMod p) * (2 * (2k + 1 : ZMod p))⁻¹)
  * ratModP p (bernoulli (p - (2 * k + 1)))`！ -/
theorem HOddMod_eq_bernoulli {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hpk : 2 * k + 3 ≤ p) :
    HOddMod p k =
      (((4 : ZMod p) ^ (2 * k + 1) - (3 : ZMod p) ^ (2 * k + 1) -
          (2 : ZMod p) ^ (2 * k + 1) + 1) *
        ((2 * ((2 * k + 1 : ℕ) : ZMod p)))⁻¹) *
        ratModP p (bernoulli (p - (2 * k + 1))) := by
  have : Fact p.Prime := ⟨hp⟩
  let n : ℕ := p - (2 * k + 1)
  have hn_ge2 : 2 ≤ n := by omega
  have hn_lt : n < p - 1 := by omega
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hev_n : Even n := by
    rcases hodd_p with ⟨m, hm⟩
    exact ⟨m - k, by omega⟩
  have hnot2 : ¬ (p : ℤ) ∣ 2 := by
    intro hdvd
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
    omega
  have hnot3 : ¬ (p : ℤ) ∣ 3 := by
    intro hdvd
    have : p ≤ 3 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
    omega
  have hnot4 : ¬ (p : ℤ) ∣ 4 := by
    intro hdvd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : (4 : ℤ) = 2 * 2 := by norm_num
    rw [this] at hdvd
    exact hnot2 ((hp_int.dvd_or_dvd hdvd).elim id id)
  have h2_ne : (2 : ZMod p) ≠ 0 :=
    fun h0 => hnot2 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0))
  have h3_ne : (3 : ZMod p) ≠ 0 :=
    fun h0 => hnot3 ((ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp (by simpa using h0))
  have h4_ne : (4 : ZMod p) ≠ 0 :=
    fun h0 => hnot4 ((ZMod.intCast_zmod_eq_zero_iff_dvd 4 p).mp (by simpa using h0))
  have h2k1_ne : ((2 * k + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (2 * k + 1) p).mp h0)
    omega
  have hBn_int : IsLocalInt p (bernoulli n) := isLocalInt_bernoulli_of_lt_pred hp (by omega) hn_lt
  have hnat_localInt : ∀ m : ℕ, IsLocalInt p (m : ℚ) := by
    intro m
    rw [← Int.cast_natCast m]
    exact isLocalInt_intCast hp (m : ℤ)
  -- 1. 前缀幂和转换引理：对任意 N < p，(n : ZMod p) * ∑_{t=1}^N (t^(2k+1))⁻¹ = ratModP (B_n(N+1) - B_n)
  have hprefix : ∀ N : ℕ, N < p →
      (n : ZMod p) * (∑ t ∈ Finset.Icc 1 N, ((t : ZMod p) ^ (2 * k + 1))⁻¹) =
        ratModP p ((Polynomial.bernoulli n).eval ((N + 1 : ℕ) : ℚ)) - ratModP p (bernoulli n) := by
    intro N _hNp
    have hfaul := Polynomial.sum_range_pow_eq_bernoulli_sub (N + 1) (n - 1)
    have hsucc : (n - 1).succ = n := by omega
    have hcast_n : (((n - 1 : ℕ) : ℚ) + 1) = (n : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hsucc, hcast_n] at hfaul
    have hrange_eq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsum_nat :
        (n : ℚ) * (∑ t ∈ Finset.range (N + 1), (t : ℚ) ^ (n - 1)) =
          ((n * ∑ t ∈ Finset.Icc 1 N, t ^ (n - 1) : ℕ) : ℚ) := by
      rw [hrange_eq, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
      push_cast; rfl
    rw [hsum_nat] at hfaul
    have hmod := congrArg (ratModP p) hfaul
    have hN_int : IsLocalInt p ((N + 1 : ℕ) : ℚ) := hnat_localInt (N + 1)
    rw [ratModP_natCast hp,
      ratModP_sub hp (isLocalInt_bernoulli_poly_eval hp (by omega) hn_lt hN_int) hBn_int] at hmod
    have hlhs_cast :
        ((n * ∑ t ∈ Finset.Icc 1 N, t ^ (n - 1) : ℕ) : ZMod p) =
          (n : ZMod p) * ∑ t ∈ Finset.Icc 1 N, (t : ZMod p) ^ (n - 1) := by
      push_cast; rfl
    rw [hlhs_cast] at hmod
    rw [← hmod]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_ne : (t : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd ht.1 ((ZMod.natCast_eq_zero_iff t p).mp h0)
      omega
    apply mul_right_cancel₀ (pow_ne_zero (2 * k + 1) ht_ne)
    rw [inv_mul_cancel₀ (pow_ne_zero (2 * k + 1) ht_ne), ← pow_add]
    have hexp : (n - 1) + (2 * k + 1) = p - 1 := by omega
    rw [hexp]
    exact (ZMod.pow_card_sub_one_eq_one ht_ne).symm
  -- 2. 计算 N = p / 3 处的约化：ratModP (B_n(p/3 + 1)) = ratModP (B_n(1/3))
  have h13_int : IsLocalInt p (1 / 3 : ℚ) :=
    isLocalInt_of_eq_div hp (a := 1) (b := 3) hnot3 (by norm_num)
  have h23_int : IsLocalInt p (2 / 3 : ℚ) :=
    isLocalInt_of_eq_div hp (a := 2) (b := 3) hnot3 (by norm_num)
  have h_eval_p3 :
      ratModP p ((Polynomial.bernoulli n).eval ((p / 3 + 1 : ℕ) : ℚ)) =
        ratModP p ((Polynomial.bernoulli n).eval (1 / 3 : ℚ)) := by
    have hN_int : IsLocalInt p ((p / 3 + 1 : ℕ) : ℚ) := hnat_localInt (p / 3 + 1)
    have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have h3ndvd : ¬ 3 ∣ p := by
        intro h3
        rcases (Nat.dvd_prime hp).mp h3 with h1 | h3eq <;> omega
      omega
    rcases hmod3 with hr1 | hr2
    · have h3mul : 3 * (p / 3 + 1) = p + 2 := by omega
      have hz : ((p / 3 + 1 : ℕ) : ZMod p) = (2 : ZMod p) * ((3 : ZMod p))⁻¹ := by
        apply mul_left_cancel₀ h3_ne
        have hcast := congrArg (Nat.cast : ℕ → ZMod p) h3mul
        rw [Nat.cast_mul, Nat.cast_add p 2, ZMod.natCast_self, zero_add] at hcast
        have h3c : ((3 : ℕ) : ZMod p) = (3 : ZMod p) := by norm_num
        have h2c : ((2 : ℕ) : ZMod p) = (2 : ZMod p) := by norm_num
        rw [h3c, h2c] at hcast
        rw [hcast, ← mul_assoc, mul_comm (3 : ZMod p) (2 : ZMod p), mul_assoc,
          mul_inv_cancel₀ h3_ne, mul_one]
      have hrat23 : ratModP p (2 / 3 : ℚ) = (2 : ZMod p) * ((3 : ZMod p))⁻¹ := by
        simpa using ratModP_div_of_not_dvd hp (a := 2) (b := 3) hnot3
      rw [ratModP_bernoulli_poly_eval_congr hp (by omega) hn_lt hN_int h23_int
        (by rw [ratModP_natCast hp, hz, hrat23]),
        (bernoulli_poly_eval_third_of_even (by omega) hev_n).2]
    · have h3mul : 3 * (p / 3 + 1) = p + 1 := by omega
      have hz : ((p / 3 + 1 : ℕ) : ZMod p) = ((3 : ZMod p))⁻¹ := by
        apply mul_left_cancel₀ h3_ne
        have hcast := congrArg (Nat.cast : ℕ → ZMod p) h3mul
        rw [Nat.cast_mul, Nat.cast_add p 1, ZMod.natCast_self, zero_add, Nat.cast_one] at hcast
        have h3c : ((3 : ℕ) : ZMod p) = (3 : ZMod p) := by norm_num
        rw [h3c] at hcast
        rw [hcast, mul_inv_cancel₀ h3_ne]
      have hrat13 : ratModP p (1 / 3 : ℚ) = ((3 : ZMod p))⁻¹ := by
        simpa using ratModP_div_of_not_dvd hp (a := 1) (b := 3) hnot3
      exact ratModP_bernoulli_poly_eval_congr hp (by omega) hn_lt hN_int h13_int
        (by rw [ratModP_natCast hp, hz, hrat13])
  -- 3. 计算 N = p / 4 处的约化：ratModP (B_n(p/4 + 1)) = ratModP (B_n(1/4))
  have h14_int : IsLocalInt p (1 / 4 : ℚ) :=
    isLocalInt_of_eq_div hp (a := 1) (b := 4) hnot4 (by norm_num)
  have h34_int : IsLocalInt p (3 / 4 : ℚ) :=
    isLocalInt_of_eq_div hp (a := 3) (b := 4) hnot4 (by norm_num)
  have h_eval_p4 :
      ratModP p ((Polynomial.bernoulli n).eval ((p / 4 + 1 : ℕ) : ℚ)) =
        ratModP p ((Polynomial.bernoulli n).eval (1 / 4 : ℚ)) := by
    have hN_int : IsLocalInt p ((p / 4 + 1 : ℕ) : ℚ) := hnat_localInt (p / 4 + 1)
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hodd_p with ⟨m, hm⟩; omega
    rcases hmod4 with hr1 | hr3
    · have h4mul : 4 * (p / 4 + 1) = p + 3 := by omega
      have hz : ((p / 4 + 1 : ℕ) : ZMod p) = (3 : ZMod p) * ((4 : ZMod p))⁻¹ := by
        apply mul_left_cancel₀ h4_ne
        have hcast := congrArg (Nat.cast : ℕ → ZMod p) h4mul
        rw [Nat.cast_mul, Nat.cast_add p 3, ZMod.natCast_self, zero_add] at hcast
        have h4c : ((4 : ℕ) : ZMod p) = (4 : ZMod p) := by norm_num
        have h3c : ((3 : ℕ) : ZMod p) = (3 : ZMod p) := by norm_num
        rw [h4c, h3c] at hcast
        rw [hcast, ← mul_assoc, mul_comm (4 : ZMod p) (3 : ZMod p), mul_assoc,
          mul_inv_cancel₀ h4_ne, mul_one]
      have hrat34 : ratModP p (3 / 4 : ℚ) = (3 : ZMod p) * ((4 : ZMod p))⁻¹ := by
        simpa using ratModP_div_of_not_dvd hp (a := 3) (b := 4) hnot4
      rw [ratModP_bernoulli_poly_eval_congr hp (by omega) hn_lt hN_int h34_int
        (by rw [ratModP_natCast hp, hz, hrat34]),
        (bernoulli_poly_eval_quarter_of_even (by omega) hev_n).2]
    · have h4mul : 4 * (p / 4 + 1) = p + 1 := by omega
      have hz : ((p / 4 + 1 : ℕ) : ZMod p) = ((4 : ZMod p))⁻¹ := by
        apply mul_left_cancel₀ h4_ne
        have hcast := congrArg (Nat.cast : ℕ → ZMod p) h4mul
        rw [Nat.cast_mul, Nat.cast_add p 1, ZMod.natCast_self, zero_add, Nat.cast_one] at hcast
        have h4c : ((4 : ℕ) : ZMod p) = (4 : ZMod p) := by norm_num
        rw [h4c] at hcast
        rw [hcast, mul_inv_cancel₀ h4_ne]
      have hrat14 : ratModP p (1 / 4 : ℚ) = ((4 : ZMod p))⁻¹ := by
        simpa using ratModP_div_of_not_dvd hp (a := 1) (b := 4) hnot4
      exact ratModP_bernoulli_poly_eval_congr hp (by omega) hn_lt hN_int h14_int
        (by rw [ratModP_natCast hp, hz, hrat14])
  -- 4. 将 B_n(1/3) - B_n 与 B_n(1/4) - B_n 的闭合式投射到 ZMod p，并在 Fermat 小定理下化简指数
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_2_3pow : ¬ (p : ℤ) ∣ (2 * (3 : ℤ) ^ (n - 1)) := by
    intro hdvd
    rcases hp_int.dvd_or_dvd hdvd with h2 | h3p
    · exact hnot2 h2
    · exact hnot3 (hp_int.dvd_of_dvd_pow h3p)
  have hnot_2_4pow : ¬ (p : ℤ) ∣ (2 * (4 : ℤ) ^ (n - 1)) := by
    intro hdvd
    rcases hp_int.dvd_or_dvd hdvd with h2 | h4p
    · exact hnot2 h2
    · exact hnot4 (hp_int.dvd_of_dvd_pow h4p)
  have hc3_int : IsLocalInt p ((1 - (3 : ℚ) ^ n) / (2 * (3 : ℚ) ^ (n - 1))) :=
    isLocalInt_of_eq_div hp (a := 1 - (3 : ℤ) ^ n) (b := 2 * (3 : ℤ) ^ (n - 1))
      hnot_2_3pow (by push_cast; rfl)
  have hc4_int :
      IsLocalInt p ((1 - (2 : ℚ) ^ (n - 1) - 2 * (4 : ℚ) ^ (n - 1)) / (2 * (4 : ℚ) ^ (n - 1))) :=
    isLocalInt_of_eq_div hp
      (a := 1 - (2 : ℤ) ^ (n - 1) - 2 * (4 : ℤ) ^ (n - 1))
      (b := 2 * (4 : ℤ) ^ (n - 1)) hnot_2_4pow (by push_cast; rfl)
  have hdiff3_mod :
      ratModP p ((Polynomial.bernoulli n).eval (1 / 3 : ℚ)) - ratModP p (bernoulli n) =
        (((3 : ZMod p) ^ (2 * k + 1) - 3) * ((2 : ZMod p))⁻¹) * ratModP p (bernoulli n) := by
    rw [← ratModP_sub hp (isLocalInt_bernoulli_poly_eval hp (by omega) hn_lt h13_int) hBn_int,
      (bernoulli_poly_eval_third_of_even (by omega) hev_n).1,
      ratModP_mul hp hc3_int hBn_int]
    congr 1
    have hq_eq : ((1 - (3 : ℚ) ^ n) / (2 * (3 : ℚ) ^ (n - 1))) =
        (((1 - (3 : ℤ) ^ n : ℤ) : ℚ) / ((2 * (3 : ℤ) ^ (n - 1) : ℤ) : ℚ)) := by
      push_cast; rfl
    rw [hq_eq, ratModP_div_of_not_dvd hp hnot_2_3pow]
    push_cast
    have h3_fermat : (3 : ZMod p) ^ (n - 1) * (3 : ZMod p) ^ (2 * k + 1) = 1 := by
      rw [← pow_add]
      have hexp : (n - 1) + (2 * k + 1) = p - 1 := by omega
      rw [hexp]
      exact ZMod.pow_card_sub_one_eq_one h3_ne
    have h3n_eq : (3 : ZMod p) ^ n = 3 * (3 : ZMod p) ^ (n - 1) := by
      nth_rw 1 [show n = (n - 1) + 1 by omega]
      rw [pow_succ']
    apply mul_right_cancel₀ (mul_ne_zero h2_ne (pow_ne_zero (n - 1) h3_ne))
    rw [inv_mul_cancel_right₀ (mul_ne_zero h2_ne (pow_ne_zero (n - 1) h3_ne)), h3n_eq]
    calc
      1 - 3 * (3 : ZMod p) ^ (n - 1)
          = (3 : ZMod p) ^ (n - 1) * (3 : ZMod p) ^ (2 * k + 1) - 3 * (3 : ZMod p) ^ (n - 1) := by
            rw [h3_fermat]
      _ = (((3 : ZMod p) ^ (2 * k + 1) - 3) * ((2 : ZMod p))⁻¹ * (2 : ZMod p)) *
            (3 : ZMod p) ^ (n - 1) := by
            rw [inv_mul_cancel_right₀ h2_ne]; ring
      _ = (((3 : ZMod p) ^ (2 * k + 1) - 3) * ((2 : ZMod p))⁻¹) *
            (2 * (3 : ZMod p) ^ (n - 1)) := by ring
  have hdiff4_mod :
      ratModP p ((Polynomial.bernoulli n).eval (1 / 4 : ℚ)) - ratModP p (bernoulli n) =
        (((4 : ZMod p) ^ (2 * k + 1) - (2 : ZMod p) ^ (2 * k + 1) - 2) * ((2 : ZMod p))⁻¹) *
          ratModP p (bernoulli n) := by
    rw [← ratModP_sub hp (isLocalInt_bernoulli_poly_eval hp (by omega) hn_lt h14_int) hBn_int,
      (bernoulli_poly_eval_quarter_of_even (by omega) hev_n).1,
      ratModP_mul hp hc4_int hBn_int]
    congr 1
    have hq_eq : ((1 - (2 : ℚ) ^ (n - 1) - 2 * (4 : ℚ) ^ (n - 1)) / (2 * (4 : ℚ) ^ (n - 1))) =
        (((1 - (2 : ℤ) ^ (n - 1) - 2 * (4 : ℤ) ^ (n - 1) : ℤ) : ℚ) /
          ((2 * (4 : ℤ) ^ (n - 1) : ℤ) : ℚ)) := by
      push_cast; rfl
    rw [hq_eq, ratModP_div_of_not_dvd hp hnot_2_4pow]
    push_cast
    have h2_fermat : (2 : ZMod p) ^ (n - 1) * (2 : ZMod p) ^ (2 * k + 1) = 1 := by
      rw [← pow_add]
      have hexp : (n - 1) + (2 * k + 1) = p - 1 := by omega
      rw [hexp]
      exact ZMod.pow_card_sub_one_eq_one h2_ne
    have h4_fermat : (4 : ZMod p) ^ (n - 1) * (4 : ZMod p) ^ (2 * k + 1) = 1 := by
      rw [← pow_add]
      have hexp : (n - 1) + (2 * k + 1) = p - 1 := by omega
      rw [hexp]
      exact ZMod.pow_card_sub_one_eq_one h4_ne
    have h4_split : (4 : ZMod p) ^ (n - 1) = (2 : ZMod p) ^ (n - 1) * (2 : ZMod p) ^ (n - 1) := by
      have h42 : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [h42, mul_pow]
    have h2_mixed : (4 : ZMod p) ^ (n - 1) * (2 : ZMod p) ^ (2 * k + 1) = (2 : ZMod p) ^ (n - 1) := by
      rw [h4_split, mul_assoc, h2_fermat, mul_one]
    apply mul_right_cancel₀ (mul_ne_zero h2_ne (pow_ne_zero (n - 1) h4_ne))
    rw [inv_mul_cancel_right₀ (mul_ne_zero h2_ne (pow_ne_zero (n - 1) h4_ne))]
    calc
      1 - (2 : ZMod p) ^ (n - 1) - 2 * (4 : ZMod p) ^ (n - 1)
          = (4 : ZMod p) ^ (n - 1) * (4 : ZMod p) ^ (2 * k + 1) -
              (4 : ZMod p) ^ (n - 1) * (2 : ZMod p) ^ (2 * k + 1) -
              2 * (4 : ZMod p) ^ (n - 1) := by
            rw [h4_fermat, h2_mixed]
      _ = (((4 : ZMod p) ^ (2 * k + 1) - (2 : ZMod p) ^ (2 * k + 1) - 2) *
            ((2 : ZMod p))⁻¹ * (2 : ZMod p)) * (4 : ZMod p) ^ (n - 1) := by
            rw [inv_mul_cancel_right₀ h2_ne]; ring
      _ = (((4 : ZMod p) ^ (2 * k + 1) - (2 : ZMod p) ^ (2 * k + 1) - 2) * ((2 : ZMod p))⁻¹) *
            (2 * (4 : ZMod p) ^ (n - 1)) := by ring
  -- 5. 作差得到 S_p = Ioc (p / 4) (p / 3) 上的幂和
  have hIcc_split :
      (∑ t ∈ Finset.Icc 1 (p / 3), ((t : ZMod p) ^ (2 * k + 1))⁻¹) -
        (∑ t ∈ Finset.Icc 1 (p / 4), ((t : ZMod p) ^ (2 * k + 1))⁻¹) =
        HOddMod p k := by
    unfold HOddMod S_p
    have hunion : Finset.Icc 1 (p / 4) ∪ Finset.Ioc (p / 4) (p / 3) = Finset.Icc 1 (p / 3) := by
      ext t; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (p / 4)) (Finset.Ioc (p / 4) (p / 3)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at ht1 ht2
      omega
    rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hn_mod : (n : ZMod p) = - ((2 * k + 1 : ℕ) : ZMod p) := by
    dsimp [n]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have hn_ne : (n : ZMod p) ≠ 0 := by
    rw [hn_mod]; exact neg_ne_zero.mpr h2k1_ne
  have hp3_eq := hprefix (p / 3) (by omega)
  have hp4_eq := hprefix (p / 4) (by omega)
  rw [h_eval_p3, hdiff3_mod] at hp3_eq
  rw [h_eval_p4, hdiff4_mod] at hp4_eq
  apply mul_left_cancel₀ hn_ne
  calc
    (n : ZMod p) * HOddMod p k
        = (n : ZMod p) * (∑ t ∈ Finset.Icc 1 (p / 3), ((t : ZMod p) ^ (2 * k + 1))⁻¹) -
            (n : ZMod p) * (∑ t ∈ Finset.Icc 1 (p / 4), ((t : ZMod p) ^ (2 * k + 1))⁻¹) := by
          rw [← mul_sub, hIcc_split]
    _ = (((3 : ZMod p) ^ (2 * k + 1) - 3) * ((2 : ZMod p))⁻¹) * ratModP p (bernoulli n) -
          (((4 : ZMod p) ^ (2 * k + 1) - (2 : ZMod p) ^ (2 * k + 1) - 2) * ((2 : ZMod p))⁻¹) *
            ratModP p (bernoulli n) := by
          rw [hp3_eq, hp4_eq]
    _ = (- ((4 : ZMod p) ^ (2 * k + 1) - (3 : ZMod p) ^ (2 * k + 1) -
            (2 : ZMod p) ^ (2 * k + 1) + 1) * ((2 : ZMod p))⁻¹) *
          ratModP p (bernoulli n) := by ring
    _ = (n : ZMod p) *
          ((((4 : ZMod p) ^ (2 * k + 1) - (3 : ZMod p) ^ (2 * k + 1) -
              (2 : ZMod p) ^ (2 * k + 1) + 1) *
            ((2 * ((2 * k + 1 : ℕ) : ZMod p)))⁻¹) *
            ratModP p (bernoulli n)) := by
          rw [hn_mod, _root_.mul_inv_rev]
          have : -((2 * k + 1 : ℕ) : ZMod p) *
              ((((4 : ZMod p) ^ (2 * k + 1) - (3 : ZMod p) ^ (2 * k + 1) -
                  (2 : ZMod p) ^ (2 * k + 1) + 1) *
                ((((2 * k + 1 : ℕ) : ZMod p))⁻¹ * ((2 : ZMod p))⁻¹)) *
                ratModP p (bernoulli n)) =
              ((((2 * k + 1 : ℕ) : ZMod p) * (((2 * k + 1 : ℕ) : ZMod p))⁻¹) *
                (- ((4 : ZMod p) ^ (2 * k + 1) - (3 : ZMod p) ^ (2 * k + 1) -
                    (2 : ZMod p) ^ (2 * k + 1) + 1) * ((2 : ZMod p))⁻¹)) *
                ratModP p (bernoulli n) := by ring
          rw [this, mul_inv_cancel₀ h2k1_ne, one_mul]

/-- **核心基石定理 1A (`H3Mod_eq_five_bernoulli`)**：
对一切素数 `p ≥ 7`，单区间 `(p/4, p/3)` 上的模 `p` 负三次幂和恒等于 `5 * B_{p - 3} (mod p)`。 -/
theorem H3Mod_eq_five_bernoulli {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    H3Mod p = 5 * ratModP p (bernoulli (p - 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [H3Mod_eq_HOddMod_one, HOddMod_eq_bernoulli hp (by norm_num) (by omega)]
  have h6_ne : (6 : ZMod p) ≠ 0 := by
    have : ((6 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 6 p).mp h0)
      omega
    simpa using this
  have hcoef :
      (((4 : ZMod p) ^ (2 * 1 + 1) - (3 : ZMod p) ^ (2 * 1 + 1) -
          (2 : ZMod p) ^ (2 * 1 + 1) + 1) *
        ((2 * ((2 * 1 + 1 : ℕ) : ZMod p)))⁻¹) = (5 : ZMod p) := by
    have hnum : (4 : ZMod p) ^ (2 * 1 + 1) - (3 : ZMod p) ^ (2 * 1 + 1) -
        (2 : ZMod p) ^ (2 * 1 + 1) + 1 = 5 * (6 : ZMod p) := by norm_num
    have hden : (2 * ((2 * 1 + 1 : ℕ) : ZMod p)) = (6 : ZMod p) := by push_cast; norm_num
    rw [hnum, hden, mul_assoc, mul_inv_cancel₀ h6_ne, mul_one]
  rw [hcoef]

/-- **核心基石定理 1B (`H5Mod_eq_seventyFive_bernoulli`)**：
对一切素数 `p ≥ 7`，单区间 `(p/4, p/3)` 上的模 `p` 负五次幂和恒等于 `75 * B_{p - 5} (mod p)`。 -/
theorem H5Mod_eq_seventyFive_bernoulli {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    H5Mod p = 75 * ratModP p (bernoulli (p - 5)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [H5Mod_eq_HOddMod_two, HOddMod_eq_bernoulli hp (by norm_num) (by omega)]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  have h5_ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have : p ≤ 5 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0))
    omega
  have h10_ne : (10 : ZMod p) ≠ 0 := by
    have h10 : (10 : ZMod p) = 2 * 5 := by norm_num
    rw [h10]
    exact mul_ne_zero h2_ne h5_ne
  have hcoef :
      (((4 : ZMod p) ^ (2 * 2 + 1) - (3 : ZMod p) ^ (2 * 2 + 1) -
          (2 : ZMod p) ^ (2 * 2 + 1) + 1) *
        ((2 * ((2 * 2 + 1 : ℕ) : ZMod p)))⁻¹) = (75 : ZMod p) := by
    have hnum : (4 : ZMod p) ^ (2 * 2 + 1) - (3 : ZMod p) ^ (2 * 2 + 1) -
        (2 : ZMod p) ^ (2 * 2 + 1) + 1 = 75 * (10 : ZMod p) := by norm_num
    have hden : (2 * ((2 * 2 + 1 : ℕ) : ZMod p)) = (10 : ZMod p) := by push_cast; norm_num
    rw [hnum, hden, mul_assoc, mul_inv_cancel₀ h10_ne, mul_one]
  rw [hcoef]

/-- **核心基石定理 1C (`H5Mod_eq_zero_iff_dvd_bernoulli_sub_five`)**：
对一切素数 `p ≥ 7`（因 `75 = 3 * 5^2` 的全部素因子 `< 7`），
`H5Mod p = 0` 当且仅当 `(p : ℤ) ∣ (bernoulli (p - 5)).num`。 -/
theorem H5Mod_eq_zero_iff_dvd_bernoulli_sub_five {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    H5Mod p = 0 ↔ (p : ℤ) ∣ (bernoulli (p - 5)).num := by
  have : Fact p.Prime := ⟨hp⟩
  rw [H5Mod_eq_seventyFive_bernoulli hp hp7]
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have : p ≤ 3 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0))
    omega
  have h5_ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have : p ≤ 5 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0))
    omega
  have h75_ne : (75 : ZMod p) ≠ 0 := by
    have h75 : (75 : ZMod p) = 3 * (5 * 5) := by norm_num
    rw [h75]
    exact mul_ne_zero h3_ne (mul_ne_zero h5_ne h5_ne)
  have hB : IsLocalInt p (bernoulli (p - 5)) :=
    isLocalInt_bernoulli_of_lt_pred hp (by omega) (by omega)
  have hden_ne : ((bernoulli (p - 5)).den : ZMod p) ≠ 0 :=
    fun h0 => hB ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  unfold ratModP
  rw [mul_eq_zero, or_iff_right h75_ne, mul_eq_zero, or_iff_left (inv_ne_zero hden_ne)]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ p

/-- 对一切素数 `p ≥ 7`，`H3Mod p = 0` 当且仅当 `(p : ℤ) ∣ (bernoulli (p - 3)).num`。 -/
theorem H3Mod_eq_zero_iff_dvd_bernoulli_sub_three {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    H3Mod p = 0 ↔ (p : ℤ) ∣ (bernoulli (p - 3)).num := by
  have : Fact p.Prime := ⟨hp⟩
  rw [H3Mod_eq_five_bernoulli hp hp7]
  have h5_ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have : p ≤ 5 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0))
    omega
  have hB : IsLocalInt p (bernoulli (p - 3)) :=
    isLocalInt_bernoulli_of_lt_pred hp (by omega) (by omega)
  have hden_ne : ((bernoulli (p - 3)).den : ZMod p) ≠ 0 :=
    fun h0 => hB ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  unfold ratModP
  rw [mul_eq_zero, or_iff_right h5_ne, mul_eq_zero, or_iff_left (inv_ne_zero hden_ne)]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ p

/- ## 2. 非对称阶池 `{1,2,3,4} × {1,2}` 的幺模对合消-`C_3` 与满核心秩-`C_5` 定理（定理 2.1(1)） -/

/-- 前 `2 * m1` 个坐标按奇偶相邻对翻转、其余坐标保持不变的自然数对合映射。 -/
def swapPairUpTo (m1 i : ℕ) : ℕ :=
  if i < 2 * m1 then (if i % 2 = 0 then i + 1 else i - 1) else i

theorem swapPairUpTo_involutive (m1 i : ℕ) :
    swapPairUpTo m1 (swapPairUpTo m1 i) = i := by
  unfold swapPairUpTo
  by_cases hi : i < 2 * m1
  · by_cases hev : i % 2 = 0
    · have h1 : i + 1 < 2 * m1 := by omega
      have h2 : (i + 1) % 2 ≠ 0 := by omega
      simp [hi, hev, h1, h2]
    · have h1 : i - 1 < 2 * m1 := by omega
      have h2 : (i - 1) % 2 = 0 := by omega
      simp [hi, hev, h1, h2]
      omega
  · simp [hi]

theorem swapPairUpTo_lt {m1 m2 i : ℕ} (hm : m1 ≤ m2) (hi : i < m1 + m2) :
    swapPairUpTo m1 i < m1 + m2 := by
  unfold swapPairUpTo
  split_ifs <;> omega

/-- **低阶 `C_3` 留数幺模整矩阵 `lowC3Matrix m1 m2`**：
前 `m1` 个 `2 × 2` 对角块为 `[[0, 1], [1, 0]]`，后 `m2 - m1` 个对角元为 `1`。 -/
def lowC3Matrix (m1 m2 : ℕ) : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℤ :=
  Matrix.of fun i j => if j.1 = swapPairUpTo m1 i.1 then 1 else 0

/-- 核验 `lowC3Matrix` 的第 `b` 个核心 `2 × 2` 对角块精确等于 `!![0, 1; 1, 0]`。 -/
theorem lowC3Matrix_core_block {m1 m2 : ℕ} (hm : m1 ≤ m2) (b : Fin m1) :
    (lowC3Matrix m1 m2).submatrix
      (fun r : Fin 2 => ⟨2 * b.1 + r.1, by omega⟩)
      (fun s : Fin 2 => ⟨2 * b.1 + s.1, by omega⟩) = !![(0 : ℤ), 1; 1, 0] := by
  ext r s
  fin_cases r <;> fin_cases s <;>
  · simp only [Matrix.submatrix_apply, lowC3Matrix, Matrix.of_apply, swapPairUpTo]
    have hb := b.2
    split_ifs <;> first | rfl | omega

/-- 核验 `lowC3Matrix` 在外围区间 `2 * m1 ≤ i < m1 + m2` 上为单位对角元。 -/
theorem lowC3Matrix_outer_apply {m1 m2 : ℕ} (i j : Fin (m1 + m2)) (hi : 2 * m1 ≤ i.1) :
    lowC3Matrix m1 m2 i j = if i = j then 1 else 0 := by
  simp only [lowC3Matrix, Matrix.of_apply, swapPairUpTo, show ¬ i.1 < 2 * m1 by omega, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
    simp [hij, hne]

/-- **核心基石定理 2A (`lowC3Matrix_mul_self`)**：
当 `m1 ≤ m2` 时，`lowC3Matrix m1 m2` 严格自逆（对合）：`M * M = 1`。 -/
theorem lowC3Matrix_mul_self {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    lowC3Matrix m1 m2 * lowC3Matrix m1 m2 = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  let j₀ : Fin (m1 + m2) := ⟨swapPairUpTo m1 i.1, swapPairUpTo_lt hm i.2⟩
  rw [Finset.sum_eq_single j₀]
  · have hj₀ : j₀.1 = swapPairUpTo m1 i.1 := rfl
    simp only [lowC3Matrix, Matrix.of_apply, hj₀, ↓reduceIte, one_mul,
      swapPairUpTo_involutive]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : k.1 ≠ i.1 := fun h => hik (Fin.ext h.symm)
      simp [hik, hne]
  · intro j _ hjne
    have hval_ne : j.1 ≠ swapPairUpTo m1 i.1 := fun h => hjne (Fin.ext h)
    simp [lowC3Matrix, hval_ne]
  · intro hnot
    exact absurd (Finset.mem_univ j₀) hnot

/-- 核心 `m1` 个 `2 × 2` 块与外围 `m2 - m1` 维之间的标准索引双射。 -/
def blockIndexEquiv {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    (Fin 2 × Fin m1) ⊕ Fin (m2 - m1) ≃ Fin (m1 + m2) where
  toFun
    | Sum.inl (s, b) => ⟨2 * b.1 + s.1, by omega⟩
    | Sum.inr c => ⟨2 * m1 + c.1, by omega⟩
  invFun i :=
    if h : i.1 < 2 * m1 then
      Sum.inl (⟨i.1 % 2, by omega⟩, ⟨i.1 / 2, by omega⟩)
    else
      Sum.inr ⟨i.1 - 2 * m1, by omega⟩
  left_inv x := by
    rcases x with ⟨s, b⟩ | c
    · have hs := s.2; have hb := b.2
      have hlt : 2 * b.1 + s.1 < 2 * m1 := by omega
      simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
      constructor <;> ext <;> dsimp <;> omega
    · have hc := c.2
      have hnlt : ¬ (2 * m1 + c.1 < 2 * m1) := by omega
      simp only [hnlt, ↓reduceDIte, Sum.inr.injEq]
      ext; dsimp; omega
  right_inv i := by
    by_cases h : i.1 < 2 * m1
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

/-- **核心基石定理 2B (`det_lowC3Matrix` & `abs_det_lowC3Matrix`)**：
当 `m1 ≤ m2` 时，`(lowC3Matrix m1 m2).det = (-1 : ℤ) ^ m1`，故 `|(lowC3Matrix m1 m2).det| = 1`。 -/
theorem det_lowC3Matrix {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    (lowC3Matrix m1 m2).det = (-1 : ℤ) ^ m1 := by
  let J2 : Matrix (Fin 2) (Fin 2) ℤ := !![(0 : ℤ), 1; 1, 0]
  let B : Matrix ((Fin 2 × Fin m1) ⊕ Fin (m2 - m1)) ((Fin 2 × Fin m1) ⊕ Fin (m2 - m1)) ℤ :=
    Matrix.fromBlocks (Matrix.blockDiagonal (fun _ : Fin m1 => J2)) 0 0
      (1 : Matrix (Fin (m2 - m1)) (Fin (m2 - m1)) ℤ)
  have hre : Matrix.reindex (blockIndexEquiv hm) (blockIndexEquiv hm) B = lowC3Matrix m1 m2 := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases hx : (blockIndexEquiv hm).symm i with ⟨si, bi⟩ | ci <;>
    rcases hy : (blockIndexEquiv hm).symm j with ⟨sj, bj⟩ | cj
    · have hi : i = blockIndexEquiv hm (Sum.inl (si, bi)) := by rw [← hx, Equiv.apply_symm_apply]
      have hj : j = blockIndexEquiv hm (Sum.inl (sj, bj)) := by rw [← hy, Equiv.apply_symm_apply]
      change (Matrix.blockDiagonal (fun _ : Fin m1 => J2)) (si, bi) (sj, bj) = lowC3Matrix m1 m2 i j
      rw [Matrix.blockDiagonal_apply, hi, hj]
      dsimp [blockIndexEquiv, lowC3Matrix, swapPairUpTo]
      have hsi := si.2; have hbi := bi.2; have hsj := sj.2; have hbj := bj.2
      by_cases hbb : bi = bj
      · subst hbb
        rw [if_pos rfl]
        fin_cases si <;> fin_cases sj <;>
        · dsimp [J2]
          split_ifs <;> first | rfl | omega
      · rw [if_neg hbb]
        have hbane : bi.1 ≠ bj.1 := fun h => hbb (Fin.ext h)
        split_ifs <;> first | rfl | omega
    · have hi : i = blockIndexEquiv hm (Sum.inl (si, bi)) := by rw [← hx, Equiv.apply_symm_apply]
      have hj : j = blockIndexEquiv hm (Sum.inr cj) := by rw [← hy, Equiv.apply_symm_apply]
      rw [hi, hj]
      change (0 : ℤ) = lowC3Matrix m1 m2 _ _
      dsimp [blockIndexEquiv, lowC3Matrix, swapPairUpTo]
      have hsi := si.2; have hbi := bi.2
      split_ifs <;> first | rfl | omega
    · have hi : i = blockIndexEquiv hm (Sum.inr ci) := by rw [← hx, Equiv.apply_symm_apply]
      have hj : j = blockIndexEquiv hm (Sum.inl (sj, bj)) := by rw [← hy, Equiv.apply_symm_apply]
      rw [hi, hj]
      change (0 : ℤ) = lowC3Matrix m1 m2 _ _
      dsimp [blockIndexEquiv, lowC3Matrix, swapPairUpTo]
      have hsj := sj.2; have hbj := bj.2
      split_ifs <;> first | rfl | omega
    · have hi : i = blockIndexEquiv hm (Sum.inr ci) := by rw [← hx, Equiv.apply_symm_apply]
      have hj : j = blockIndexEquiv hm (Sum.inr cj) := by rw [← hy, Equiv.apply_symm_apply]
      rw [hi, hj]
      change (1 : Matrix (Fin (m2 - m1)) (Fin (m2 - m1)) ℤ) ci cj = lowC3Matrix m1 m2 _ _
      rw [Matrix.one_apply]
      dsimp [blockIndexEquiv, lowC3Matrix, swapPairUpTo]
      by_cases hcc : ci = cj
      · subst hcc
        split_ifs <;> first | rfl | omega
      · have hcne : ci.1 ≠ cj.1 := fun h => hcc (Fin.ext h)
        rw [if_neg hcc]
        split_ifs <;> first | rfl | omega
  rw [← hre, Matrix.det_reindex_self]
  dsimp [B]
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_blockDiagonal]
  have hJ2 : J2.det = -1 := by
    dsimp [J2]
    rw [Matrix.det_fin_two_of]
    norm_num
  simp [hJ2]

theorem abs_det_lowC3Matrix {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    |(lowC3Matrix m1 m2).det| = 1 := by
  rw [det_lowC3Matrix hm, abs_pow, abs_neg, abs_one, one_pow]

theorem isUnit_det_lowC3Matrix {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    IsUnit (lowC3Matrix m1 m2).det := by
  rw [Int.isUnit_iff_abs_eq, abs_det_lowC3Matrix hm]

/-- 偶/奇基函数乘积 `E_{a,r}(t) * O_{b,s}(t)` 按奇部分分式基 `{O_{u,k}(t)}` 展开后的第 `k` 阶总有理留数
`C_k(E_{a,r} O_{b,s})`（与精确符号展开 `pf_fast` 100% 一致）。 -/
def residueCk (a r b s k : ℕ) : ℚ :=
  if a = b then
    (if k = r + s then (1 : ℚ) else 0) +
      (if 1 ≤ k ∧ k ≤ r then
        - ((Nat.choose (r + s - k - 1) (r - k) : ℚ) / ((2 * (a : ℚ)) ^ (r + s - k)))
      else 0) +
      (if 1 ≤ k ∧ k ≤ s then
        (Nat.choose (r + s - k - 1) (s - k) : ℚ) / ((2 * (a : ℚ)) ^ (r + s - k))
      else 0)
  else
    (if 1 ≤ k ∧ k ≤ r then
      (Nat.choose (s + (r - k) - 1) (r - k) : ℚ) *
        ((-1 : ℚ) ^ (r - k) / (((b : ℚ) - (a : ℚ)) ^ (s + (r - k))) -
          1 / (((a : ℚ) + (b : ℚ)) ^ (s + (r - k))))
    else 0) +
    (if 1 ≤ k ∧ k ≤ s then
      (Nat.choose (r + (s - k) - 1) (s - k) : ℚ) *
        ((-1 : ℚ) ^ (s - k) / (((a : ℚ) - (b : ℚ)) ^ (r + (s - k))) +
          1 / (((a : ℚ) + (b : ℚ)) ^ (r + (s - k))))
    else 0)

/-- **部分分式高阶截断引理**：当 `r < k` 且 `s < k` 时，`E_{a,r} O_{b,s}` 的第 `k` 阶总留数
仅在同极点 `a = b` 且阶和 `k = r + s` 处取 `1`，其余情形恒为 `0`。 -/
theorem residueCk_of_lt {a r b s k : ℕ} (hr : r < k) (hs : s < k) :
    residueCk a r b s k = if a = b ∧ k = r + s then 1 else 0 := by
  unfold residueCk
  split_ifs <;> first | rfl | linarith | omega

/-- 列基规格 `colSpec m1 j = (pole, order)`：
前 `2 * m1` 列为 `{(b, 1), (b, 2)}_{1 ≤ b ≤ m1}`，后 `m2 - m1` 列为 `{(c, 1)}_{m1 + 1 ≤ c ≤ m2}`。 -/
def colSpec (m1 : ℕ) {n : ℕ} (j : Fin n) : ℕ × ℕ :=
  if j.1 < 2 * m1 then (j.1 / 2 + 1, j.1 % 2 + 1)
  else (j.1 - m1 + 1, 1)

theorem colSpec_fst (m1 : ℕ) {n : ℕ} (j : Fin n) :
    (colSpec m1 j).1 = if j.1 < 2 * m1 then j.1 / 2 + 1 else j.1 - m1 + 1 := by
  unfold colSpec; split_ifs <;> rfl

theorem colSpec_snd (m1 : ℕ) {n : ℕ} (j : Fin n) :
    (colSpec m1 j).2 = if j.1 < 2 * m1 then j.1 % 2 + 1 else 1 := by
  unfold colSpec; split_ifs <;> rfl

/-- 低阶辅助行基规格 `lowRowSpec m1 i = (pole, order)`：
前 `2 * m1` 行为 `{(b, 1), (b, 2)}_{1 ≤ b ≤ m1}`，后 `m2 - m1` 行为 `{(c, 2)}_{m1 + 1 ≤ c ≤ m2}`。 -/
def lowRowSpec (m1 : ℕ) {n : ℕ} (i : Fin n) : ℕ × ℕ :=
  if i.1 < 2 * m1 then (i.1 / 2 + 1, i.1 % 2 + 1)
  else (i.1 - m1 + 1, 2)

theorem lowRowSpec_fst (m1 : ℕ) {n : ℕ} (i : Fin n) :
    (lowRowSpec m1 i).1 = if i.1 < 2 * m1 then i.1 / 2 + 1 else i.1 - m1 + 1 := by
  unfold lowRowSpec; split_ifs <;> rfl

theorem lowRowSpec_snd (m1 : ℕ) {n : ℕ} (i : Fin n) :
    (lowRowSpec m1 i).2 = if i.1 < 2 * m1 then i.1 % 2 + 1 else 2 := by
  unfold lowRowSpec; split_ifs <;> rfl

/-- 主原始行基规格 `mainRowSpec m1 i = (pole, order)`：
前 `2 * m1` 核心高阶行为 `{(a, 3), (a, 4)}_{1 ≤ a ≤ m1}`，
后 `m2 - m1` 外围一阶行为 `{(c, 1)}_{m1 + 1 ≤ c ≤ m2}`。 -/
def mainRowSpec (m1 : ℕ) {n : ℕ} (i : Fin n) : ℕ × ℕ :=
  if i.1 < 2 * m1 then (i.1 / 2 + 1, i.1 % 2 + 3)
  else (i.1 - m1 + 1, 1)

theorem mainRowSpec_fst (m1 : ℕ) {n : ℕ} (i : Fin n) :
    (mainRowSpec m1 i).1 = if i.1 < 2 * m1 then i.1 / 2 + 1 else i.1 - m1 + 1 := by
  unfold mainRowSpec; split_ifs <;> rfl

theorem mainRowSpec_snd (m1 : ℕ) {n : ℕ} (i : Fin n) :
    (mainRowSpec m1 i).2 = if i.1 < 2 * m1 then i.1 % 2 + 3 else 1 := by
  unfold mainRowSpec; split_ifs <;> rfl

/-- 低阶辅助行池与列池之间的第 `k` 阶有理留数矩阵。 -/
def CkLow (m1 m2 k : ℕ) : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℚ :=
  Matrix.of fun i j =>
    residueCk (lowRowSpec m1 i).1 (lowRowSpec m1 i).2 (colSpec m1 j).1 (colSpec m1 j).2 k

/-- 主原始行池与列池之间的第 `k` 阶有理留数矩阵。 -/
def CkMain (m1 m2 k : ℕ) : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℚ :=
  Matrix.of fun i j =>
    residueCk (mainRowSpec m1 i).1 (mainRowSpec m1 i).2 (colSpec m1 j).1 (colSpec m1 j).2 k

abbrev C3Low (m1 m2 : ℕ) : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℚ := CkLow m1 m2 3
abbrev C3Main (m1 m2 : ℕ) : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℚ := CkMain m1 m2 3

/-- 有理形式 `lowC3MatrixQ m1 m2`。 -/
def lowC3MatrixQ (m1 m2 : ℕ) : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℚ :=
  (lowC3Matrix m1 m2).map (Int.cast : ℤ → ℚ)

theorem lowC3MatrixQ_eq_map_ringHom (m1 m2 : ℕ) :
    lowC3MatrixQ m1 m2 = (Int.castRingHom ℚ).mapMatrix (lowC3Matrix m1 m2) := rfl

theorem lowC3MatrixQ_mul_self {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    lowC3MatrixQ m1 m2 * lowC3MatrixQ m1 m2 = 1 := by
  rw [lowC3MatrixQ_eq_map_ringHom, ← map_mul ((Int.castRingHom ℚ).mapMatrix),
    lowC3Matrix_mul_self hm, map_one]

/-- 低阶辅助行池与列池的三阶留数矩阵 `C3Low m1 m2` 精确等于幺模整置换矩阵 `lowC3MatrixQ m1 m2`。 -/
theorem C3Low_eq_lowC3MatrixQ {m1 m2 : ℕ} (_hm : m1 ≤ m2) :
    C3Low m1 m2 = lowC3MatrixQ m1 m2 := by
  ext i j
  dsimp [C3Low, CkLow, lowC3MatrixQ, lowC3Matrix]
  have hr : (lowRowSpec m1 i).2 < 3 := by rw [lowRowSpec_snd]; split_ifs <;> omega
  have hs : (colSpec m1 j).2 < 3 := by rw [colSpec_snd]; split_ifs <;> omega
  rw [residueCk_of_lt hr hs, lowRowSpec_fst, lowRowSpec_snd, colSpec_fst, colSpec_snd]
  unfold swapPairUpTo
  have hdiv_i : 2 * (i.1 / 2) + i.1 % 2 = i.1 := Nat.div_add_mod i.1 2
  have hrem_i : i.1 % 2 < 2 := Nat.mod_lt i.1 (by norm_num)
  have hdiv_j : 2 * (j.1 / 2) + j.1 % 2 = j.1 := Nat.div_add_mod j.1 2
  have hrem_j : j.1 % 2 < 2 := Nat.mod_lt j.1 (by norm_num)
  split_ifs <;> norm_num <;> omega

/-- 外围一阶行（`2 * m1 ≤ i.1`）在 `C3Main m1 m2` 中的原始三阶留数本来就恒为 `0`。 -/
theorem C3Main_outer_eq_zero {m1 m2 : ℕ} (i j : Fin (m1 + m2)) (hi : 2 * m1 ≤ i.1) :
    C3Main m1 m2 i j = 0 := by
  dsimp [C3Main, CkMain]
  have hr : (mainRowSpec m1 i).2 < 3 := by rw [mainRowSpec_snd, if_neg (by omega)]; norm_num
  have hs : (colSpec m1 j).2 < 3 := by rw [colSpec_snd]; split_ifs <;> omega
  rw [residueCk_of_lt hr hs, mainRowSpec_fst, mainRowSpec_snd, colSpec_fst, colSpec_snd]
  have hdiv_j : 2 * (j.1 / 2) + j.1 % 2 = j.1 := Nat.div_add_mod j.1 2
  have hrem_j : j.1 % 2 < 2 := Nat.mod_lt j.1 (by norm_num)
  split_ifs <;> first | rfl | omega

/-- 左零空间修正组合系数矩阵 `PhiMatrix := - C3Main * lowC3MatrixQ`（完全零全局矩阵求逆分母！）。 -/
def PhiMatrix (m1 m2 : ℕ) : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℚ :=
  - (C3Main m1 m2 * lowC3MatrixQ m1 m2)

/-- 外围行（`2 * m1 ≤ i.1`）的左零空间修正系数恒为 `0`（即外围行保持纯粹的 `U_{c,1}^mix = E_{c,1}`）。 -/
theorem PhiMatrix_outer_eq_zero {m1 m2 : ℕ} (i l : Fin (m1 + m2)) (hi : 2 * m1 ≤ i.1) :
    PhiMatrix m1 m2 i l = 0 := by
  simp only [PhiMatrix, Matrix.neg_apply, Matrix.mul_apply, C3Main_outer_eq_zero i _ hi,
    zero_mul, Finset.sum_const_zero, neg_zero]

/-- 混合核左零空间行组合算子：`UMix = EMain + PhiMatrix * ELow = EMain - C3Main * lowC3Matrix * ELow`。 -/
def UMixCombine {R : Type*} [CommRing R] {lType : Type*} (m1 m2 : ℕ)
    (castCoeff : ℚ → R)
    (EMain ELow : Matrix (Fin (m1 + m2)) lType R) : Matrix (Fin (m1 + m2)) lType R :=
  EMain + (PhiMatrix m1 m2).map castCoeff * ELow

/-- 混合核 `U^mix × V` 的第 `k` 阶总有理留数矩阵 `CkMix m1 m2 k`。 -/
def CkMix (m1 m2 k : ℕ) : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℚ :=
  UMixCombine m1 m2 id (CkMain m1 m2 k) (CkLow m1 m2 k)

abbrev C3Mix (m1 m2 : ℕ) : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℚ := CkMix m1 m2 3
abbrev C5Mix (m1 m2 : ℕ) : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℚ := CkMix m1 m2 5

theorem CkMix_eq_sub_mul (m1 m2 k : ℕ) :
    CkMix m1 m2 k = CkMain m1 m2 k - C3Main m1 m2 * lowC3MatrixQ m1 m2 * CkLow m1 m2 k := by
  simp [CkMix, UMixCombine, PhiMatrix, Matrix.map_id, sub_eq_add_neg]

/-- **核心基石定理 2C (`C3Mix_eq_zero`)**：
对一切 `m1 ≤ m2`，混合核的总三阶留数矩阵恒等于绝对零矩阵 `C3Mix m1 m2 = 0`！ -/
theorem C3Mix_eq_zero {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    C3Mix m1 m2 = 0 := by
  rw [C3Mix, CkMix_eq_sub_mul]
  change C3Main m1 m2 - C3Main m1 m2 * lowC3MatrixQ m1 m2 * C3Low m1 m2 = 0
  rw [C3Low_eq_lowC3MatrixQ hm, Matrix.mul_assoc, lowC3MatrixQ_mul_self hm,
    Matrix.mul_one, sub_self]

/-- 对一切 `k ≥ 7`（涵盖全部 `B_{p - (2ℓ+1)}, ℓ ≥ 3`），混合核的总第 `k` 阶留数矩阵亦恒为 `0`。 -/
theorem CkMix_eq_zero_of_ge_seven (m1 m2 k : ℕ) (hk : 7 ≤ k) :
    CkMix m1 m2 k = 0 := by
  have hlow0 : CkLow m1 m2 k = 0 := by
    ext i j
    dsimp [CkLow]
    have hr : (lowRowSpec m1 i).2 < k := by rw [lowRowSpec_snd]; split_ifs <;> omega
    have hs : (colSpec m1 j).2 < k := by rw [colSpec_snd]; split_ifs <;> omega
    rw [residueCk_of_lt hr hs, lowRowSpec_snd, colSpec_snd]
    split_ifs <;> first | rfl | omega
  have hmain0 : CkMain m1 m2 k = 0 := by
    ext i j
    dsimp [CkMain]
    have hr : (mainRowSpec m1 i).2 < k := by rw [mainRowSpec_snd]; split_ifs <;> omega
    have hs : (colSpec m1 j).2 < k := by rw [colSpec_snd]; split_ifs <;> omega
    rw [residueCk_of_lt hr hs, mainRowSpec_snd, colSpec_snd]
    split_ifs <;> first | rfl | omega
  rw [CkMix_eq_sub_mul, hlow0, hmain0, Matrix.mul_zero, sub_zero]

/-- 低阶辅助池对五阶留数矩阵无任何贡献：`CkLow m1 m2 5 = 0`，故 `C5Mix m1 m2 = CkMain m1 m2 5`。 -/
theorem C5Low_eq_zero (m1 m2 : ℕ) : CkLow m1 m2 5 = 0 := by
  ext i j
  dsimp [CkLow]
  have hr : (lowRowSpec m1 i).2 < 5 := by rw [lowRowSpec_snd]; split_ifs <;> omega
  have hs : (colSpec m1 j).2 < 5 := by rw [colSpec_snd]; split_ifs <;> omega
  rw [residueCk_of_lt hr hs, lowRowSpec_snd, colSpec_snd]
  split_ifs <;> first | rfl | omega

theorem C5Mix_eq_CkMain_five (m1 m2 : ℕ) :
    C5Mix m1 m2 = CkMain m1 m2 5 := by
  rw [C5Mix, CkMix_eq_sub_mul, C5Low_eq_zero, Matrix.mul_zero, sub_zero]

/-- 核心 `2 * m1` 维子空间嵌入 `Fin (2 * m1) → Fin (m1 + m2)`（当 `m1 ≤ m2` 时）。 -/
def coreEmb {m1 m2 : ℕ} (hm : m1 ≤ m2) (i : Fin (2 * m1)) : Fin (m1 + m2) :=
  ⟨i.1, by omega⟩

/-- 五阶留数矩阵 `C5Mix m1 m2` 的核心 `2 * m1 × 2 * m1` 子块。 -/
def C5MixCore (m1 m2 : ℕ) (hm : m1 ≤ m2) : Matrix (Fin (2 * m1)) (Fin (2 * m1)) ℚ :=
  (C5Mix m1 m2).submatrix (coreEmb hm) (coreEmb hm)

/-- `C5Mix m1 m2` 在核心 `2 * m1 × 2 * m1` 之外的元素恒为 `0`。 -/
theorem C5Mix_eq_zero_outside_core (m1 m2 : ℕ) (i j : Fin (m1 + m2))
    (hout : 2 * m1 ≤ i.1 ∨ 2 * m1 ≤ j.1) :
    C5Mix m1 m2 i j = 0 := by
  rw [C5Mix_eq_CkMain_five]
  dsimp [CkMain]
  have hr : (mainRowSpec m1 i).2 < 5 := by rw [mainRowSpec_snd]; split_ifs <;> omega
  have hs : (colSpec m1 j).2 < 5 := by rw [colSpec_snd]; split_ifs <;> omega
  rw [residueCk_of_lt hr hs, mainRowSpec_fst, mainRowSpec_snd, colSpec_fst, colSpec_snd]
  have hdiv_i : 2 * (i.1 / 2) + i.1 % 2 = i.1 := Nat.div_add_mod i.1 2
  have hdiv_j : 2 * (j.1 / 2) + j.1 % 2 = j.1 := Nat.div_add_mod j.1 2
  rcases hout with hi | hj <;> split_ifs <;> first | rfl | omega

/-- **核心基石定理 2D (`C5MixCore_mul_self`、`det_C5MixCore`、`isUnit_det_C5MixCore`)**：
五阶留数矩阵 `C5Mix m1 m2` 的核心 `2 * m1 × 2 * m1` 子块精确等于对合置换矩阵 `I_{m1} ⊗ [[0, 1], [1, 0]]`，
满足 `C5MixCore * C5MixCore = 1` 且 `(C5MixCore m1 m2 hm).det = (-1 : ℚ) ^ m1 ≠ 0`（无条件可逆，满秩 `2 * m1`）。 -/
theorem C5MixCore_eq_swap {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    C5MixCore m1 m2 hm =
      Matrix.of (fun i j : Fin (2 * m1) => if j.1 = swapPairUpTo m1 i.1 then (1 : ℚ) else 0) := by
  ext i j
  simp only [C5MixCore, Matrix.submatrix_apply, C5Mix_eq_CkMain_five, CkMain, Matrix.of_apply]
  have hi : (coreEmb hm i).1 < 2 * m1 := i.2
  have hj : (coreEmb hm j).1 < 2 * m1 := j.2
  have hr : (mainRowSpec m1 (coreEmb hm i)).2 < 5 := by
    rw [mainRowSpec_snd, if_pos hi]; omega
  have hs : (colSpec m1 (coreEmb hm j)).2 < 5 := by
    rw [colSpec_snd, if_pos hj]; omega
  rw [residueCk_of_lt hr hs, mainRowSpec_fst, mainRowSpec_snd, colSpec_fst, colSpec_snd]
  unfold swapPairUpTo coreEmb
  simp only [i.2, j.2, ↓reduceIte]
  let qi := i.1 / 2; let ri := i.1 % 2
  let qj := j.1 / 2; let rj := j.1 % 2
  have hdiv_i : 2 * qi + ri = i.1 := Nat.div_add_mod i.1 2
  have hrem_i : ri < 2 := Nat.mod_lt i.1 (by norm_num)
  have hdiv_j : 2 * qj + rj = j.1 := Nat.div_add_mod j.1 2
  have hrem_j : rj < 2 := Nat.mod_lt j.1 (by norm_num)
  change (if qi + 1 = qj + 1 ∧ 5 = ri + 3 + (rj + 1) then (1 : ℚ) else 0) =
    if j.1 = if ri = 0 then i.1 + 1 else i.1 - 1 then (1 : ℚ) else 0
  split_ifs <;> first | rfl | omega

theorem C5MixCore_eq_reindex_lowC3 {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    C5MixCore m1 m2 hm =
      Matrix.reindex (finCongr (Nat.two_mul m1).symm) (finCongr (Nat.two_mul m1).symm)
        (lowC3MatrixQ m1 m1) := by
  rw [C5MixCore_eq_swap hm]
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, lowC3MatrixQ, lowC3Matrix]

theorem C5MixCore_mul_self {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    C5MixCore m1 m2 hm * C5MixCore m1 m2 hm = 1 := by
  rw [C5MixCore_eq_swap hm]
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hlt : swapPairUpTo m1 i.1 < 2 * m1 := by
    have := swapPairUpTo_lt (le_refl m1) (show i.1 < m1 + m1 by have := i.2; omega)
    omega
  let j₀ : Fin (2 * m1) := ⟨swapPairUpTo m1 i.1, hlt⟩
  rw [Finset.sum_eq_single j₀]
  · have hj₀ : j₀.1 = swapPairUpTo m1 i.1 := rfl
    simp only [Matrix.of_apply, hj₀, ↓reduceIte, one_mul, swapPairUpTo_involutive]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : k.1 ≠ i.1 := fun h => hik (Fin.ext h.symm)
      simp [hik, hne]
  · intro j _ hjne
    have hval_ne : j.1 ≠ swapPairUpTo m1 i.1 := fun h => hjne (Fin.ext h)
    simp [hval_ne]
  · intro hnot
    exact absurd (Finset.mem_univ j₀) hnot

theorem det_C5MixCore {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    (C5MixCore m1 m2 hm).det = (-1 : ℚ) ^ m1 := by
  rw [C5MixCore_eq_reindex_lowC3 hm, Matrix.det_reindex_self, lowC3MatrixQ_eq_map_ringHom,
    ← RingHom.map_det, det_lowC3Matrix (le_refl m1)]
  simp

theorem det_C5MixCore_ne_zero {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    (C5MixCore m1 m2 hm).det ≠ 0 := by
  rw [det_C5MixCore hm]
  exact pow_ne_zero m1 (by norm_num)

theorem isUnit_det_C5MixCore {m1 m2 : ℕ} (hm : m1 ≤ m2) :
    IsUnit (C5MixCore m1 m2 hm).det :=
  (det_C5MixCore_ne_zero hm).isUnit

/- ## 3. 单通道（`κ = 1`）模 `p` 秩坍缩高幂次整除引理（定理 2.1(2) 核心引擎） -/

/-- 行选择混合矩阵：在行集 `T` 上取矩阵 `V` 的行，在补集上取矩阵 `U` 的行。 -/
def rowSelectMatrix {R : Type*} {n : ℕ} (U V : Matrix (Fin n) (Fin n) R)
    (T : Finset (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i ∈ T then V i j else U i j

/-- 三分区间辅助矩阵：在 `V₀` 上取 `V`，在 `S` 上取 `U + V`，其余行取 `U`。 -/
private def rowMixAux {R : Type*} [Add R] {n : ℕ} (U V : Matrix (Fin n) (Fin n) R)
    (V₀ S : Finset (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i ∈ V₀ then V i j else if i ∈ S then U i j + V i j else U i j

private theorem det_rowMixAux_eq_sum_powerset {R : Type*} [CommRing R] {n : ℕ}
    (U V : Matrix (Fin n) (Fin n) R) :
    ∀ (S V₀ : Finset (Fin n)), Disjoint V₀ S →
      (rowMixAux U V V₀ S).det =
        ∑ T ∈ S.powerset, (rowSelectMatrix U V (V₀ ∪ T)).det := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro V₀ _
      rw [Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty]
      have heq : rowMixAux U V V₀ ∅ = rowSelectMatrix U V V₀ := by
        ext i j
        simp [rowMixAux, rowSelectMatrix]
      rw [heq]
  | @insert a S ha ih =>
      intro V₀ hdisj
      have haV₀ : a ∉ V₀ := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a S)
      have hdisj_S : Disjoint V₀ S :=
        Disjoint.mono_right (Finset.subset_insert a S) hdisj
      have hdisj_ins : Disjoint (insert a V₀) S := by
        rw [Finset.disjoint_insert_left]
        exact ⟨ha, hdisj_S⟩
      have hupd :
          rowMixAux U V V₀ (insert a S) =
            (rowMixAux U V V₀ S).updateRow a (U a + V a) := by
        ext i j
        by_cases hia : i = a
        · subst hia
          simp [rowMixAux, haV₀]
        · simp [rowMixAux, hia]
      have hupd_U :
          (rowMixAux U V V₀ S).updateRow a (U a) = rowMixAux U V V₀ S := by
        ext i j
        by_cases hia : i = a
        · subst hia
          simp [rowMixAux, haV₀, ha]
        · simp [hia]
      have hupd_V :
          (rowMixAux U V V₀ S).updateRow a (V a) = rowMixAux U V (insert a V₀) S := by
        ext i j
        by_cases hia : i = a
        · subst hia
          simp [rowMixAux]
        · simp [rowMixAux, hia]
      rw [hupd, Matrix.det_updateRow_add, hupd_U, hupd_V,
        ih V₀ hdisj_S, ih (insert a V₀) hdisj_ins, Finset.sum_powerset_insert ha]
      congr 1
      apply Finset.sum_congr rfl
      intro T _
      congr 2
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto

/-- 两个 `n × n` 方阵之和的行列式按行二选一子集精确展开恒等式。 -/
theorem det_add_eq_sum_rowSelectMatrix {R : Type*} [CommRing R] {n : ℕ}
    (U V : Matrix (Fin n) (Fin n) R) :
    (U + V).det = ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset, (rowSelectMatrix U V T).det := by
  have h := det_rowMixAux_eq_sum_powerset U V Finset.univ ∅ (Finset.disjoint_empty_left _)
  have hlhs : rowMixAux U V ∅ Finset.univ = U + V := by
    ext i j
    simp [rowMixAux]
  rw [hlhs] at h
  simpa only [Finset.empty_union] using h

/-- 若有理矩阵 `N = rowSelectMatrix (A * B) R T` 中来自 `R` 的行数 `T.card < n - s`（`s ≤ n`），
则来自 `A * B` 的行数 `n - T.card > s` 超过 `A * B` 的行空间维数上界 `s`，故 `N.det = 0`。 -/
theorem det_rowSelectMatrix_mul_eq_zero_of_card_lt {n s : ℕ} (hs : s ≤ n)
    (A : Matrix (Fin n) (Fin s) ℚ) (B : Matrix (Fin s) (Fin n) ℚ)
    (R : Matrix (Fin n) (Fin n) ℚ) {T : Finset (Fin n)} (hT : T.card < n - s) :
    (rowSelectMatrix (A * B) R T).det = 0 := by
  let N := rowSelectMatrix (A * B) R T
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro hli
  have hsub : LinearIndependent ℚ (fun x : ↥(Tᶜ) => N x.1) :=
    hli.comp Subtype.val Subtype.val_injective
  let fB : (Fin s → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun v j => ∑ l : Fin s, v l * B l j
      map_add' := fun u v => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hcomp : (fun x : ↥(Tᶜ) => N x.1) = fB ∘ (fun x : ↥(Tᶜ) => A x.1) := by
    ext x j
    have hx : x.1 ∉ T := Finset.mem_compl.mp x.2
    simp [N, rowSelectMatrix, hx, Matrix.mul_apply, fB]
  rw [hcomp] at hsub
  have hliA : LinearIndependent ℚ (fun x : ↥(Tᶜ) => A x.1) := hsub.of_comp fB
  have hcard := hliA.fintype_card_le_finrank
  have hcompl_card : (Tᶜ).card = n - T.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [Module.finrank_fin_fun, Fintype.card_coe, hcompl_card] at hcard
  omega

/-- 若多项式 `P : Polynomial R` 的前 `m` 个低次系数均为 `0`，则 `X ^ m ∣ P`。 -/
theorem X_pow_dvd_of_coeff_lt_eq_zero {R : Type*} [CommRing R] {P : Polynomial R} {m : ℕ}
    (h0 : ∀ k < m, P.coeff k = 0) :
    (Polynomial.X : Polynomial R) ^ m ∣ P := by
  let Q : Polynomial R :=
    ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j (P.coeff (j + m))
  refine ⟨Q, ?_⟩
  have hXm : (Polynomial.X : Polynomial R) ^ m = Polynomial.monomial m (1 : R) := by
    ext k
    rw [Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hkm : k = m
    · subst hkm; simp
    · have hmk : m ≠ k := Ne.symm hkm
      simp [hkm, hmk]
  ext i
  rw [hXm, Finset.mul_sum, Polynomial.finsetSum_coeff]
  by_cases him : i < m
  · rw [h0 i him, eq_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Polynomial.monomial_mul_monomial, one_mul, Polynomial.coeff_monomial, if_neg (by omega)]
  · have hmi : m ≤ i := le_of_not_gt him
    by_cases hdeg : i - m < P.natDegree + 1
    · rw [Finset.sum_eq_single (i - m)]
      · rw [Polynomial.monomial_mul_monomial, one_mul, Polynomial.coeff_monomial,
          if_pos (by omega), Nat.sub_add_cancel hmi]
      · intro j _ hjne
        rw [Polynomial.monomial_mul_monomial, one_mul, Polynomial.coeff_monomial,
          if_neg (by omega)]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hdeg) hnot
    · have hgt : P.natDegree < i := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, eq_comm]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.monomial_mul_monomial, one_mul, Polynomial.coeff_monomial,
        if_neg (by omega)]

/-- **普适整矩阵分解扰动高幂次整除定理（任意整数因子 `d : ℤ` 形式）**：
设 `A₀ : Matrix (Fin n) (Fin s) ℤ`、`B₀ : Matrix (Fin s) (Fin n) ℤ`、`R : Matrix (Fin n) (Fin n) ℤ`
满足 `s ≤ n` 且 `M = A₀ * B₀ + d • R`，则 `d ^ (n - s) ∣ M.det`！ -/
theorem pow_sub_rank_dvd_det_of_int_decomp {n s : ℕ} (hs : s ≤ n) (d : ℤ)
    {M : Matrix (Fin n) (Fin n) ℤ}
    (A₀ : Matrix (Fin n) (Fin s) ℤ) (B₀ : Matrix (Fin s) (Fin n) ℤ)
    (R : Matrix (Fin n) (Fin n) ℤ)
    (hM : M = A₀ * B₀ + d • R) :
    d ^ (n - s) ∣ M.det := by
  let L : Matrix (Fin n) (Fin n) ℤ := A₀ * B₀
  let U_Z : Matrix (Fin n) (Fin n) (Polynomial ℤ) := L.map Polynomial.C
  let V_Z : Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
    Matrix.of fun i j => Polynomial.X * Polynomial.C (R i j)
  let P : Polynomial ℤ := (U_Z + V_Z).det
  -- 1. 在 X = d 处求值即得 M.det
  have heval : P.eval d = M.det := by
    dsimp [P]
    have hmap := RingHom.map_det (Polynomial.evalRingHom d) (U_Z + V_Z)
    change P.eval d = ((Polynomial.evalRingHom d).mapMatrix (U_Z + V_Z)).det at hmap
    rw [hmap, hM]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, U_Z, V_Z]
    rfl
  -- 2. 转到 ℚ[X] 上利用行展开证明 ∀ k < n - s, P.coeff k = 0
  have hcoeff_zero : ∀ k < n - s, P.coeff k = 0 := by
    intro k hk
    let A_Q : Matrix (Fin n) (Fin s) ℚ := A₀.map (Int.cast : ℤ → ℚ)
    let B_Q : Matrix (Fin s) (Fin n) ℚ := B₀.map (Int.cast : ℤ → ℚ)
    let R_Q : Matrix (Fin n) (Fin n) ℚ := R.map (Int.cast : ℤ → ℚ)
    let L_Q : Matrix (Fin n) (Fin n) ℚ := A_Q * B_Q
    let U_Q : Matrix (Fin n) (Fin n) (Polynomial ℚ) := L_Q.map Polynomial.C
    let V_Q : Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
      Matrix.of fun i j => Polynomial.X * Polynomial.C (R_Q i j)
    have hL_map : ∀ i j : Fin n, ((L i j : ℤ) : ℚ) = L_Q i j := by
      intro i j
      simp [L, L_Q, A_Q, B_Q, Matrix.mul_apply]
    have hP_map : P.map (Int.castRingHom ℚ) = (U_Q + V_Q).det := by
      dsimp [P]
      have h1 := RingHom.map_det (Polynomial.mapRingHom (Int.castRingHom ℚ)) (U_Z + V_Z)
      change P.map (Int.castRingHom ℚ) =
        ((Polynomial.mapRingHom (Int.castRingHom ℚ)).mapMatrix (U_Z + V_Z)).det at h1
      rw [h1]
      congr 1
      ext i j
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, U_Z, V_Z, U_Q, V_Q, R_Q, ← hL_map i j]
    suffices hQ : ((U_Q + V_Q).det).coeff k = 0 by
      rw [← hP_map, Polynomial.coeff_map] at hQ
      exact Int.cast_eq_zero.mp hQ
    rw [det_add_eq_sum_rowSelectMatrix U_Q V_Q, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro T _
    let N_T : Matrix (Fin n) (Fin n) ℚ := rowSelectMatrix L_Q R_Q T
    let w : Fin n → Polynomial ℚ := fun i => if i ∈ T then Polynomial.X else 1
    have hrow_eq :
        rowSelectMatrix U_Q V_Q T =
          Matrix.of (fun i j => w i * (Polynomial.C.mapMatrix N_T) i j) := by
      ext i j
      by_cases hi : i ∈ T <;> simp [rowSelectMatrix, U_Q, V_Q, N_T, w, hi]
    have hprod_w : (∏ i : Fin n, w i) = (Polynomial.X : Polynomial ℚ) ^ T.card := by
      dsimp [w]
      rw [← Finset.prod_filter]
      have hfilt_eq : Finset.univ.filter (fun i : Fin n => i ∈ T) = T := by
        ext i; simp
      rw [hfilt_eq, Finset.prod_const]
    have hdet_T :
        (rowSelectMatrix U_Q V_Q T).det =
          (Polynomial.X : Polynomial ℚ) ^ T.card * Polynomial.C N_T.det := by
      rw [hrow_eq, Matrix.det_mul_column, hprod_w, ← RingHom.map_det Polynomial.C N_T]
    rw [hdet_T, mul_comm, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    by_cases hTk : T.card = k
    · rw [if_pos hTk]
      exact det_rowSelectMatrix_mul_eq_zero_of_card_lt hs A_Q B_Q R_Q (by omega)
    · rw [if_neg hTk]
  -- 3. 由 X^(n - s) ∣ P 代入 X = d 即得 d^(n - s) ∣ M.det
  rcases X_pow_dvd_of_coeff_lt_eq_zero hcoeff_zero with ⟨Q, hPQ⟩
  refine ⟨Q.eval d, ?_⟩
  rw [← heval, hPQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

/-- **核心基石定理 3A (`pow_sub_rank_dvd_det_of_mod_factor`)**：
设 `p : ℕ` 为任意模数（特别是一切素数）、`M : Matrix (Fin n) (Fin n) ℤ`，
若存在 `A : Matrix (Fin n) (Fin s) (ZMod p)` 与 `B : Matrix (Fin s) (Fin n) (ZMod p)`（`s ≤ n`）
使得 `M.map (Int.castRingHom (ZMod p)) = A * B`，则无条件有 `(p : ℤ) ^ (n - s) ∣ M.det`！ -/
theorem pow_sub_rank_dvd_det_of_mod_factor {p n s : ℕ} (hs : s ≤ n)
    (M : Matrix (Fin n) (Fin n) ℤ)
    (A : Matrix (Fin n) (Fin s) (ZMod p)) (B : Matrix (Fin s) (Fin n) (ZMod p))
    (hfac : M.map (Int.castRingHom (ZMod p)) = A * B) :
    (p : ℤ) ^ (n - s) ∣ M.det := by
  cases p with
  | zero =>
      let A₀ : Matrix (Fin n) (Fin s) ℤ := A
      let B₀ : Matrix (Fin s) (Fin n) ℤ := B
      have hM : M = A₀ * B₀ + (0 : ℤ) • (0 : Matrix (Fin n) (Fin n) ℤ) := by
        rw [zero_smul, add_zero]
        ext i j
        have hij := congrFun (congrFun hfac i) j
        simp only [Matrix.map_apply, Int.coe_castRingHom] at hij
        change M i j = (A₀ * B₀) i j at hij
        exact hij
      simpa using pow_sub_rank_dvd_det_of_int_decomp hs 0 A₀ B₀ 0 hM
  | succ p' =>
      let p := p' + 1
      have : NeZero p := ⟨Nat.succ_ne_zero p'⟩
      let A₀ : Matrix (Fin n) (Fin s) ℤ := A.map (fun x => (x.val : ℤ))
      let B₀ : Matrix (Fin s) (Fin n) ℤ := B.map (fun x => (x.val : ℤ))
      have hdvd_entry : ∀ i j : Fin n, (p : ℤ) ∣ (M i j - (A₀ * B₀) i j) := by
        intro i j
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hij := congrFun (congrFun hfac i) j
        simp only [Matrix.map_apply, Int.coe_castRingHom, Matrix.mul_apply] at hij
        rw [Matrix.mul_apply, Int.cast_sub, Int.cast_sum, hij]
        have hsum :
            (∑ l : Fin s, (((A₀ i l * B₀ l j : ℤ) : ZMod p))) =
              ∑ l : Fin s, A i l * B l j := by
          apply Finset.sum_congr rfl
          intro l _
          simp [A₀, B₀]
        rw [hsum, sub_self]
      let R : Matrix (Fin n) (Fin n) ℤ :=
        Matrix.of fun i j => (M i j - (A₀ * B₀) i j) / (p : ℤ)
      have hM : M = A₀ * B₀ + (p : ℤ) • R := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, R, Matrix.of_apply]
        have hmul := Int.mul_ediv_cancel' (hdvd_entry i j)
        linarith
      exact pow_sub_rank_dvd_det_of_int_decomp hs (p : ℤ) A₀ B₀ R hM

/-- 偶有理基函数 `E_{a,r}(t) = (t + a)^(-r) + (-1)^r (t - a)^(-r)` 在 `ZMod p` 中的求值。 -/
def evenBasisMod (p a r : ℕ) (t : ZMod p) : ZMod p :=
  ((t + (a : ZMod p)) ^ r)⁻¹ + (-1 : ZMod p) ^ r * ((t - (a : ZMod p)) ^ r)⁻¹

/-- 奇有理基函数 `O_{b,s}(t) = (t + b)^(-s) - (-1)^s (t - b)^(-s)` 在 `ZMod p` 中的求值。 -/
def oddBasisMod (p b s : ℕ) (t : ZMod p) : ZMod p :=
  ((t + (b : ZMod p)) ^ s)⁻¹ - (-1 : ZMod p) ^ s * ((t - (b : ZMod p)) ^ s)⁻¹

/-- 单区间采样集 `S_p p` 的严格递增自然数枚举 `Fin (S_p p).card ↪o ℕ`。 -/
noncomputable def S_p_enum (p : ℕ) (k : Fin (S_p p).card) : ℕ :=
  (S_p p).orderEmbOfFin rfl k

theorem S_p_enum_mem (p : ℕ) (k : Fin (S_p p).card) :
    S_p_enum p k ∈ S_p p :=
  Finset.orderEmbOfFin_mem (S_p p) rfl k

theorem S_p_enum_injective (p : ℕ) : Function.Injective (S_p_enum p) :=
  ((S_p p).orderEmbOfFin rfl).injective

/-- 列基 `{O_{b,1}, O_{b,2}}_{b≤m1} ∪ {O_{c,1}}_{m1<c≤m2}` 在 `S_p p` 上的 `(m1 + m2) × #(S_p)` 求值矩阵。 -/
noncomputable def VEval (p m1 m2 : ℕ) :
    Matrix (Fin (m1 + m2)) (Fin (S_p p).card) (ZMod p) :=
  Matrix.of fun j k =>
    oddBasisMod p (colSpec m1 j).1 (colSpec m1 j).2 (S_p_enum p k : ZMod p)

/-- 低阶辅助偶行基在 `S_p p` 上的求值矩阵。 -/
noncomputable def ELowEval (p m1 m2 : ℕ) :
    Matrix (Fin (m1 + m2)) (Fin (S_p p).card) (ZMod p) :=
  Matrix.of fun i k =>
    evenBasisMod p (lowRowSpec m1 i).1 (lowRowSpec m1 i).2 (S_p_enum p k : ZMod p)

/-- 主原始偶行基在 `S_p p` 上的求值矩阵。 -/
noncomputable def EMainEval (p m1 m2 : ℕ) :
    Matrix (Fin (m1 + m2)) (Fin (S_p p).card) (ZMod p) :=
  Matrix.of fun i k =>
    evenBasisMod p (mainRowSpec m1 i).1 (mainRowSpec m1 i).2 (S_p_enum p k : ZMod p)

/-- 混合核行基 `U^mix` 在 `S_p p` 上的 `(m1 + m2) × #(S_p)` 模 `p` 求值矩阵。 -/
noncomputable def UMixEval (p m1 m2 : ℕ) :
    Matrix (Fin (m1 + m2)) (Fin (S_p p).card) (ZMod p) :=
  UMixCombine m1 m2 (ratModP p) (EMainEval p m1 m2) (ELowEval p m1 m2)

/-- 五阶留数矩阵 `C5Mix` 在 `ZMod p` 中的约化矩阵。 -/
def C5MixMod (p m1 m2 : ℕ) : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) (ZMod p) :=
  (C5Mix m1 m2).map (ratModP p)

/-- **核心基石定理 3B (`pow_sub_card_S_p_dvd_det_of_dvd_bernoulli_sub_five`)**：
结合基石定理 1、2 与 3A：设素数 `p ≥ 7` 满足 `p ∈ W_5`（即 `(p : ℤ) ∣ (bernoulli (p - 5)).num`，
无需假设 `p ∣ (bernoulli (p - 3)).num`！）且 `(S_p p).card ≤ m1 + m2`。
则任何模 `p` 同余于 `UMixEval p m1 m2 * (VEval p m1 m2)ᵀ - (2 : ZMod p) * H5Mod p • C5MixMod p m1 m2`
的整化方阵 `M : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℤ`，其行列式必被
`(p : ℤ) ^ ((m1 + m2) - (S_p p).card)` 整除！ -/
theorem pow_sub_card_S_p_dvd_det_of_dvd_bernoulli_sub_five
    {p m1 m2 : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hdvd : (p : ℤ) ∣ (bernoulli (p - 5)).num)
    (hcard : (S_p p).card ≤ m1 + m2)
    (M : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) ℤ)
    (hcong : M.map (Int.castRingHom (ZMod p)) =
      UMixEval p m1 m2 * (VEval p m1 m2)ᵀ -
        ((2 : ZMod p) * H5Mod p) • C5MixMod p m1 m2) :
    (p : ℤ) ^ ((m1 + m2) - (S_p p).card) ∣ M.det := by
  have hH5 : H5Mod p = 0 :=
    (H5Mod_eq_zero_iff_dvd_bernoulli_sub_five hp hp7).mpr hdvd
  rw [hH5, mul_zero, zero_smul, sub_zero] at hcong
  exact pow_sub_rank_dvd_det_of_mod_factor hcard M (UMixEval p m1 m2) (VEval p m1 m2)ᵀ hcong

/- ## 4. 临界尺度 `#(S_q) = n` 处奇有理列求值方阵 `VEval` 的无条件可逆定理（定理 2.1(4)） -/

/-- 对任意素数 `q ≥ 5`，采样集 `S_p q` 中的每个元素 `t` 自动满足 `0 < t ∧ 2 * t < q`。 -/
theorem S_p_pos_and_two_mul_lt {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    ∀ t ∈ S_p q, 0 < t ∧ 2 * t < q := by
  intro t ht
  rw [mem_S_p_iff_of_prime_ge_five hq hq5] at ht
  omega

/-- 当 `∀ t ∈ S_p q, 0 < t ∧ 2 * t < q` 时，`S_p q`、`- S_p q` 与 `{0}` 在 `ZMod q` 中
恰给出 `2 * (S_p q).card + 1` 个互异元素！ -/
def signedSampleRoots (q : ℕ) : Finset (ZMod q) :=
  insert (0 : ZMod q)
    ((S_p q).image (Nat.cast : ℕ → ZMod q) ∪
      (S_p q).image (fun t : ℕ => - (t : ZMod q)))

theorem card_signedSampleRoots {q : ℕ} [NeZero q]
    (hbounds : ∀ t ∈ S_p q, 0 < t ∧ 2 * t < q) :
    (signedSampleRoots q).card = 2 * (S_p q).card + 1 := by
  let posSet : Finset (ZMod q) := (S_p q).image (Nat.cast : ℕ → ZMod q)
  let negSet : Finset (ZMod q) := (S_p q).image (fun t : ℕ => - (t : ZMod q))
  have hval_pos : ∀ t ∈ S_p q, ((t : ZMod q)).val = t := by
    intro t ht
    have h := hbounds t ht
    exact ZMod.val_natCast_of_lt (by omega)
  have hval_neg : ∀ t ∈ S_p q, ((- (t : ZMod q))).val = q - t := by
    intro t ht
    have h := hbounds t ht
    have ht_lt : t < q := by omega
    have hcast : ((q - t : ℕ) : ZMod q) = - (t : ZMod q) := by
      rw [Nat.cast_sub (le_of_lt ht_lt), ZMod.natCast_self, zero_sub]
    rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
  have hinj_pos : Set.InjOn (Nat.cast : ℕ → ZMod q) (S_p q : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    rw [Finset.mem_coe] at ht1 ht2
    rw [← hval_pos t1 ht1, ← hval_pos t2 ht2, heq]
  have hinj_neg : Set.InjOn (fun t : ℕ => - (t : ZMod q)) (S_p q : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    rw [Finset.mem_coe] at ht1 ht2
    have hv := congrArg ZMod.val heq
    rw [hval_neg t1 ht1, hval_neg t2 ht2] at hv
    have := hbounds t1 ht1; have := hbounds t2 ht2
    omega
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro x hx_pos hx_neg
    rcases Finset.mem_image.mp hx_pos with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp hx_neg with ⟨t2, ht2, heq⟩
    have hv := congrArg ZMod.val heq
    rw [hval_neg t2 ht2, hval_pos t1 ht1] at hv
    have := hbounds t1 ht1; have := hbounds t2 ht2
    omega
  have h0_not_mem : (0 : ZMod q) ∉ posSet ∪ negSet := by
    rw [Finset.mem_union, not_or]
    constructor
    · intro h0
      rcases Finset.mem_image.mp h0 with ⟨t, ht, heq⟩
      have hv := congrArg ZMod.val heq
      rw [hval_pos t ht, ZMod.val_zero] at hv
      have := hbounds t ht; omega
    · intro h0
      rcases Finset.mem_image.mp h0 with ⟨t, ht, heq⟩
      have hv := congrArg ZMod.val heq
      rw [hval_neg t ht, ZMod.val_zero] at hv
      have := hbounds t ht; omega
  unfold signedSampleRoots
  change (insert (0 : ZMod q) (posSet ∪ negSet)).card = 2 * (S_p q).card + 1
  rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj_pos, Finset.card_image_of_injOn hinj_neg]
  omega

/-- 当 `(S_p q).card = m1 + m2` 时，列基在 `S_p q` 上的 `(m1 + m2) × (m1 + m2)` 求值方阵。 -/
noncomputable def VEvalSquare (q m1 m2 : ℕ) (hcard : (S_p q).card = m1 + m2) :
    Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) (ZMod q) :=
  (VEval q m1 m2).submatrix id (finCongr hcard.symm)

/-- 奇基函数一阶与二阶在非极点处的通分有理恒等式。 -/
theorem oddBasisMod_one_eq {q u : ℕ} [Fact q.Prime] {x : ZMod q}
    (hplus : x + (u : ZMod q) ≠ 0) (hminus : x - (u : ZMod q) ≠ 0) :
    oddBasisMod q u 1 x = (2 * x) * (x ^ 2 - (u : ZMod q) ^ 2)⁻¹ := by
  have hprod : (x + (u : ZMod q)) * (x - (u : ZMod q)) = x ^ 2 - (u : ZMod q) ^ 2 := by ring
  have hsq_ne : x ^ 2 - (u : ZMod q) ^ 2 ≠ 0 := by
    rw [← hprod]; exact mul_ne_zero hplus hminus
  unfold oddBasisMod
  simp only [pow_one, neg_one_mul, sub_neg_eq_add]
  apply mul_right_cancel₀ hsq_ne
  rw [inv_mul_cancel_right₀ hsq_ne, ← hprod]
  calc
    ((x + (u : ZMod q))⁻¹ + (x - (u : ZMod q))⁻¹) * ((x + (u : ZMod q)) * (x - (u : ZMod q)))
        = ((x + (u : ZMod q))⁻¹ * (x + (u : ZMod q))) * (x - (u : ZMod q)) +
            ((x - (u : ZMod q))⁻¹ * (x - (u : ZMod q))) * (x + (u : ZMod q)) := by ring
    _ = (x - (u : ZMod q)) + (x + (u : ZMod q)) := by
          rw [inv_mul_cancel₀ hplus, inv_mul_cancel₀ hminus, one_mul, one_mul]
    _ = 2 * x := by ring

theorem oddBasisMod_two_eq {q u : ℕ} [Fact q.Prime] {x : ZMod q}
    (hplus : x + (u : ZMod q) ≠ 0) (hminus : x - (u : ZMod q) ≠ 0) :
    oddBasisMod q u 2 x = (-4 * (u : ZMod q) * x) * ((x ^ 2 - (u : ZMod q) ^ 2) ^ 2)⁻¹ := by
  have hprod : (x + (u : ZMod q)) * (x - (u : ZMod q)) = x ^ 2 - (u : ZMod q) ^ 2 := by ring
  have hsq_ne : (x ^ 2 - (u : ZMod q) ^ 2) ^ 2 ≠ 0 := by
    apply pow_ne_zero 2
    rw [← hprod]; exact mul_ne_zero hplus hminus
  unfold oddBasisMod
  have hm1 : (-1 : ZMod q) ^ 2 = 1 := by norm_num
  rw [hm1, one_mul]
  apply mul_right_cancel₀ hsq_ne
  rw [inv_mul_cancel_right₀ hsq_ne, ← hprod, mul_pow]
  calc
    (((x + (u : ZMod q)) ^ 2)⁻¹ - ((x - (u : ZMod q)) ^ 2)⁻¹) *
        ((x + (u : ZMod q)) ^ 2 * (x - (u : ZMod q)) ^ 2)
        = (((x + (u : ZMod q)) ^ 2)⁻¹ * (x + (u : ZMod q)) ^ 2) * (x - (u : ZMod q)) ^ 2 -
            (((x - (u : ZMod q)) ^ 2)⁻¹ * (x - (u : ZMod q)) ^ 2) * (x + (u : ZMod q)) ^ 2 := by
          ring
    _ = (x - (u : ZMod q)) ^ 2 - (x + (u : ZMod q)) ^ 2 := by
          rw [inv_mul_cancel₀ (pow_ne_zero 2 hplus), inv_mul_cancel₀ (pow_ne_zero 2 hminus),
            one_mul, one_mul]
    _ = -4 * (u : ZMod q) * x := by ring

/-- 多项式有限和与有限积的 `natDegree` 初等上界引理。 -/
private theorem natDegree_sum_le_of_forall_le {R ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → Polynomial R) (d : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (hf a (Finset.mem_insert_self a s))
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

private theorem natDegree_prod_le_of_forall_le {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Polynomial R) (c : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ c) :
    (∏ i ∈ s, f i).natDegree ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
      exact (Polynomial.natDegree_mul_le).trans
        (Nat.add_le_add (hf a (Finset.mem_insert_self a s))
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

/-- 二次极点因子 `X^2 - u^2 ∈ (ZMod q)[X]`。 -/
noncomputable def quadFactor (q u : ℕ) : Polynomial (ZMod q) :=
  Polynomial.X ^ 2 - Polynomial.C ((u : ZMod q) ^ 2)

theorem quadFactor_eval (q u : ℕ) (x : ZMod q) :
    (quadFactor q u).eval x = x ^ 2 - (u : ZMod q) ^ 2 := by
  simp [quadFactor]

theorem quadFactor_ne_zero (q u : ℕ) [Fact q.Prime] :
    quadFactor q u ≠ 0 := by
  intro h0
  have hc := congrArg (fun P : Polynomial (ZMod q) => P.coeff 2) h0
  rw [quadFactor, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_pos rfl,
    Polynomial.coeff_C, if_neg (by norm_num), sub_zero, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

theorem natDegree_quadFactor_le (q u : ℕ) :
    (quadFactor q u).natDegree ≤ 2 := by
  unfold quadFactor
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le 2) ?_)
  rw [Polynomial.natDegree_C]
  omega

/-- **核心基石定理 4A (`isUnit_det_VEvalSquare`)**：
对任意 `1 ≤ m1 ≤ m2`（`n = m1 + m2`）与素数 `q > 4 * m2` 且 `hcard : (S_p q).card = m1 + m2`，
列基 `{O_{b,1}, O_{b,2}}_{b≤m1} ∪ {O_{c,1}}_{m1<c≤m2}` 在 `S_p q` 上的 `n × n` 求值方阵
`VEvalSquare q m1 m2 hcard` 在 `ZMod q` 上无条件非奇异：`IsUnit (VEvalSquare q m1 m2 hcard).det`！ -/
theorem isUnit_det_VEvalSquare {q m1 m2 : ℕ} (hq : q.Prime)
    (hm1 : 1 ≤ m1) (hm : m1 ≤ m2) (hq_gt : 4 * m2 < q)
    (hcard : (S_p q).card = m1 + m2) :
    IsUnit (VEvalSquare q m1 m2 hcard).det := by
  have : Fact q.Prime := ⟨hq⟩
  have hq5 : 5 ≤ q := by omega
  let V := VEvalSquare q m1 m2 hcard
  -- 1. 只需证明行线性组合为零蕴含系数全为零：∀ lam, V.vecMul lam = 0 → lam = 0
  suffices hker : ∀ lam : Fin (m1 + m2) → ZMod q, V.vecMul lam = 0 → lam = 0 by
    have hinj : Function.Injective V.vecMulLinear := by
      intro u v huv
      have hdiff : V.vecMul (u - v) = 0 := by
        change V.vecMulLinear (u - v) = 0
        rw [map_sub, huv, sub_self]
      exact sub_eq_zero.mp (hker (u - v) hdiff)
    have hsurj : Function.Surjective V.vecMulLinear :=
      Finite.injective_iff_surjective.mp hinj
    let L : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) (ZMod q) :=
      Matrix.of fun i =>
        Classical.choose (hsurj ((1 : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) (ZMod q)) i))
    have hLV : L * V = 1 := by
      ext i k
      have hi :=
        Classical.choose_spec (hsurj ((1 : Matrix (Fin (m1 + m2)) (Fin (m1 + m2)) (ZMod q)) i))
      have hik := congrFun hi k
      simpa [L, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hik
    exact Matrix.isUnit_det_of_left_inverse hLV
  -- 2. 设 V.vecMul lam = 0，拆分为核心系数 α, β 与外围系数 γ，构造通分奇多项式 P(X)
  intro lam hlam
  let bPole : Fin m1 → ℕ := fun b => b.1 + 1
  let cPole : Fin (m2 - m1) → ℕ := fun c => m1 + c.1 + 1
  let α : Fin m1 → ZMod q := fun b => lam ⟨2 * b.1, by omega⟩
  let β : Fin m1 → ZMod q := fun b => lam ⟨2 * b.1 + 1, by omega⟩
  let γ : Fin (m2 - m1) → ZMod q := fun c => lam ⟨2 * m1 + c.1, by omega⟩
  have heval_sum_zero : ∀ t ∈ S_p q,
      (∑ b : Fin m1,
          (α b * oddBasisMod q (bPole b) 1 (t : ZMod q) +
            β b * oddBasisMod q (bPole b) 2 (t : ZMod q))) +
        (∑ c : Fin (m2 - m1), γ c * oddBasisMod q (cPole c) 1 (t : ZMod q)) = 0 := by
    intro t ht
    have hrange : Set.range (S_p_enum q) = (S_p q : Set ℕ) :=
      Finset.range_orderEmbOfFin (S_p q) rfl
    have hmem_range : t ∈ Set.range (S_p_enum q) := by
      rw [hrange]; exact ht
    rcases hmem_range with ⟨k₀, rfl⟩
    let k_sq : Fin (m1 + m2) := finCongr hcard k₀
    have hcol := congrFun hlam k_sq
    simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, V, VEvalSquare,
      Matrix.submatrix_apply, id_eq, VEval, Matrix.of_apply] at hcol
    have hsplit := (Equiv.sum_comp (blockIndexEquiv hm)
      (fun j => lam j * oddBasisMod q (colSpec m1 j).1 (colSpec m1 j).2
        (S_p_enum q (finCongr hcard.symm k_sq) : ZMod q))).symm
    have hk_eq : finCongr hcard.symm k_sq = k₀ := by
      dsimp [k_sq]; simp
    rw [hk_eq] at hcol hsplit
    rw [hcol] at hsplit
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two] at hsplit
    rw [Finset.sum_add_distrib, hsplit]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl
        intro b _
        have hb := b.2
        have h0 : colSpec m1 (blockIndexEquiv hm (Sum.inl (0, b))) = (bPole b, 1) := by
          dsimp [colSpec, blockIndexEquiv, bPole]
          rw [if_pos (by omega)]
          exact Prod.ext (by dsimp; omega) (by dsimp; omega)
        rw [h0]
        rfl
      · apply Finset.sum_congr rfl
        intro b _
        have hb := b.2
        have h1 : colSpec m1 (blockIndexEquiv hm (Sum.inl (1, b))) = (bPole b, 2) := by
          dsimp [colSpec, blockIndexEquiv, bPole]
          rw [if_pos (by omega)]
          exact Prod.ext (by dsimp; omega) (by dsimp; omega)
        rw [h1]
        rfl
    · apply Finset.sum_congr rfl
      intro c _
      have hc := c.2
      have hc_spec : colSpec m1 (blockIndexEquiv hm (Sum.inr c)) = (cPole c, 1) := by
        dsimp [colSpec, blockIndexEquiv, cPole]
        rw [if_neg (by omega)]
        exact Prod.ext (by dsimp; omega) rfl
      rw [hc_spec]
      rfl
  -- 3. 构造通分分子多项式 P(X) ∈ (ZMod q)[X]
  let DCore : Fin m1 → Polynomial (ZMod q) := fun b =>
    (∏ b' ∈ Finset.univ.erase b, (quadFactor q (bPole b')) ^ 2) *
      (∏ c : Fin (m2 - m1), quadFactor q (cPole c))
  let DOut : Fin (m2 - m1) → Polynomial (ZMod q) := fun c =>
    (∏ b : Fin m1, (quadFactor q (bPole b)) ^ 2) *
      (∏ c' ∈ Finset.univ.erase c, quadFactor q (cPole c'))
  let Q_inner : Polynomial (ZMod q) :=
    (∑ b : Fin m1,
        (Polynomial.C (2 * α b) * quadFactor q (bPole b) -
          Polynomial.C (4 * (bPole b : ZMod q) * β b)) * DCore b) +
      (∑ c : Fin (m2 - m1), Polynomial.C (2 * γ c) * DOut c)
  let P : Polynomial (ZMod q) := Polynomial.X * Q_inner
  -- 4. 证明 P.natDegree ≤ 2 * (m1 + m2) - 1
  have hQ_sq_deg : ∀ u : ℕ, ((quadFactor q u) ^ 2).natDegree ≤ 4 := by
    intro u
    rw [sq]
    exact (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add (natDegree_quadFactor_le q u) (natDegree_quadFactor_le q u))
  have hP_deg : P.natDegree ≤ 2 * (m1 + m2) - 1 := by
    have hcore_deg :
        (∑ b : Fin m1,
            (Polynomial.C (2 * α b) * quadFactor q (bPole b) -
              Polynomial.C (4 * (bPole b : ZMod q) * β b)) * DCore b).natDegree ≤
          2 * (m1 + m2) - 2 := by
      apply natDegree_sum_le_of_forall_le
      intro b _
      have hDCore_b : (DCore b).natDegree ≤ 2 * (m1 + m2) - 4 := by
        dsimp [DCore]
        have h1 : (∏ b' ∈ Finset.univ.erase b, (quadFactor q (bPole b')) ^ 2).natDegree ≤
            (Finset.univ.erase b).card * 4 :=
          natDegree_prod_le_of_forall_le _ _ 4 (fun b' _ => hQ_sq_deg _)
        have h2 : (∏ c : Fin (m2 - m1), quadFactor q (cPole c)).natDegree ≤
            (Finset.univ : Finset (Fin (m2 - m1))).card * 2 :=
          natDegree_prod_le_of_forall_le _ _ 2 (fun c _ => natDegree_quadFactor_le _ _)
        rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin] at h1
        rw [Finset.card_univ, Fintype.card_fin] at h2
        calc
          ((∏ b' ∈ Finset.univ.erase b, (quadFactor q (bPole b')) ^ 2) *
              (∏ c : Fin (m2 - m1), quadFactor q (cPole c))).natDegree
              ≤ (m1 - 1) * 4 + (m2 - m1) * 2 :=
                (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)
          _ = 2 * (m1 + m2) - 4 := by omega
      have hfac_b :
          (Polynomial.C (2 * α b) * quadFactor q (bPole b) -
            Polynomial.C (4 * (bPole b : ZMod q) * β b)).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_quadFactor_le _ _)
        · rw [Polynomial.natDegree_C]; omega
      calc
        ((Polynomial.C (2 * α b) * quadFactor q (bPole b) -
            Polynomial.C (4 * (bPole b : ZMod q) * β b)) * DCore b).natDegree
            ≤ 2 + (2 * (m1 + m2) - 4) :=
              (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hfac_b hDCore_b)
        _ = 2 * (m1 + m2) - 2 := by omega
    have hout_deg :
        (∑ c : Fin (m2 - m1), Polynomial.C (2 * γ c) * DOut c).natDegree ≤ 2 * (m1 + m2) - 2 := by
      apply natDegree_sum_le_of_forall_le
      intro c _
      have hc_pos : 1 ≤ m2 - m1 := lt_of_le_of_lt (Nat.zero_le _) c.2
      have hDOut_c : (DOut c).natDegree ≤ 2 * (m1 + m2) - 2 := by
        dsimp [DOut]
        have h1 : (∏ b : Fin m1, (quadFactor q (bPole b)) ^ 2).natDegree ≤
            (Finset.univ : Finset (Fin m1)).card * 4 :=
          natDegree_prod_le_of_forall_le _ _ 4 (fun b _ => hQ_sq_deg _)
        have h2 : (∏ c' ∈ Finset.univ.erase c, quadFactor q (cPole c')).natDegree ≤
            (Finset.univ.erase c).card * 2 :=
          natDegree_prod_le_of_forall_le _ _ 2 (fun c' _ => natDegree_quadFactor_le _ _)
        rw [Finset.card_univ, Fintype.card_fin] at h1
        rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin] at h2
        calc
          ((∏ b : Fin m1, (quadFactor q (bPole b)) ^ 2) *
              (∏ c' ∈ Finset.univ.erase c, quadFactor q (cPole c'))).natDegree
              ≤ m1 * 4 + (m2 - m1 - 1) * 2 :=
                (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)
          _ = 2 * (m1 + m2) - 2 := by omega
      exact (Polynomial.natDegree_C_mul_le _ _).trans hDOut_c
    have hQ_deg : Q_inner.natDegree ≤ 2 * (m1 + m2) - 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hcore_deg hout_deg)
    dsimp [P]
    calc
      (Polynomial.X * Q_inner).natDegree
          ≤ Polynomial.X.natDegree + Q_inner.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + (2 * (m1 + m2) - 2) := Nat.add_le_add Polynomial.natDegree_X_le hQ_deg
      _ = 2 * (m1 + m2) - 1 := by omega
  -- 5. 证明 P 在 signedSampleRoots q（共 2 * (m1 + m2) + 1 个点）上处处为 0，从而 P = 0
  have hQ_even : ∀ x : ZMod q, Q_inner.eval (-x) = Q_inner.eval x := by
    intro x
    have hqf_ev : ∀ u : ℕ, (quadFactor q u).eval (-x) = (quadFactor q u).eval x := by
      intro u; simp [quadFactor]
    have hDC_ev : ∀ b : Fin m1, (DCore b).eval (-x) = (DCore b).eval x := by
      intro b
      simp [DCore, Polynomial.eval_prod, hqf_ev]
    have hDO_ev : ∀ c : Fin (m2 - m1), (DOut c).eval (-x) = (DOut c).eval x := by
      intro c
      simp [DOut, Polynomial.eval_prod, hqf_ev]
    simp [Q_inner, Polynomial.eval_finsetSum, hqf_ev, hDC_ev, hDO_ev]
  have hP_odd : ∀ x : ZMod q, P.eval (-x) = - P.eval x := by
    intro x
    simp [P, hQ_even x]
  let D_all : Polynomial (ZMod q) :=
    (∏ b : Fin m1, (quadFactor q (bPole b)) ^ 2) *
      (∏ c : Fin (m2 - m1), quadFactor q (cPole c))
  have hP_on_Sp : ∀ t ∈ S_p q, P.eval (t : ZMod q) = 0 := by
    intro t ht
    have htb := mem_S_p_iff_of_prime_ge_five hq hq5 |>.mp ht
    have hpole_ne : ∀ u : ℕ, 1 ≤ u → u ≤ m2 →
        (t : ZMod q) + (u : ZMod q) ≠ 0 ∧ (t : ZMod q) - (u : ZMod q) ≠ 0 := by
      intro u hu1 hum2
      constructor
      · have hcast : (t : ZMod q) + (u : ZMod q) = ((t + u : ℕ) : ZMod q) := by push_cast; rfl
        rw [hcast]
        intro h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (t + u) q).mp h0)
        omega
      · have htu_lt : u < t := by omega
        have hcast : (t : ZMod q) - (u : ZMod q) = ((t - u : ℕ) : ZMod q) := by
          rw [Nat.cast_sub (le_of_lt htu_lt)]
        rw [hcast]
        intro h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (t - u) q).mp h0)
        omega
    let x : ZMod q := (t : ZMod q)
    have hD_eval_eq :
        P.eval x =
          D_all.eval x *
            ((∑ b : Fin m1,
                (α b * oddBasisMod q (bPole b) 1 x +
                  β b * oddBasisMod q (bPole b) 2 x)) +
              (∑ c : Fin (m2 - m1), γ c * oddBasisMod q (cPole c) 1 x)) := by
      dsimp [P, Q_inner]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_C]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro b _
        have hne := hpole_ne (bPole b) (by dsimp [bPole]; omega) (by dsimp [bPole]; have := b.2; omega)
        have hQb_ne : (quadFactor q (bPole b)).eval x ≠ 0 := by
          rw [quadFactor_eval]
          have : x ^ 2 - (bPole b : ZMod q) ^ 2 = (x + (bPole b : ZMod q)) * (x - (bPole b : ZMod q)) := by
            ring
          rw [this]
          exact mul_ne_zero hne.1 hne.2
        have hD_split : D_all.eval x = ((quadFactor q (bPole b)).eval x) ^ 2 * (DCore b).eval x := by
          dsimp [D_all, DCore]
          simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow]
          rw [← Finset.mul_prod_erase Finset.univ
            (fun b' : Fin m1 => ((quadFactor q (bPole b')).eval x) ^ 2) (Finset.mem_univ b)]
          ring
        rw [oddBasisMod_one_eq hne.1 hne.2, oddBasisMod_two_eq hne.1 hne.2, hD_split,
          ← quadFactor_eval q (bPole b) x]
        field_simp [hQb_ne]
        ring
      · apply Finset.sum_congr rfl
        intro c _
        have hne := hpole_ne (cPole c) (by dsimp [cPole]; omega) (by dsimp [cPole]; have := c.2; omega)
        have hQc_ne : (quadFactor q (cPole c)).eval x ≠ 0 := by
          rw [quadFactor_eval]
          have : x ^ 2 - (cPole c : ZMod q) ^ 2 = (x + (cPole c : ZMod q)) * (x - (cPole c : ZMod q)) := by
            ring
          rw [this]
          exact mul_ne_zero hne.1 hne.2
        have hD_split : D_all.eval x = (quadFactor q (cPole c)).eval x * (DOut c).eval x := by
          dsimp [D_all, DOut]
          simp only [Polynomial.eval_mul, Polynomial.eval_prod]
          rw [← Finset.mul_prod_erase Finset.univ
            (fun c' : Fin (m2 - m1) => (quadFactor q (cPole c')).eval x) (Finset.mem_univ c)]
          ring
        rw [oddBasisMod_one_eq hne.1 hne.2, hD_split, ← quadFactor_eval q (cPole c) x]
        field_simp [hQc_ne]
        ring
    rw [hD_eval_eq, heval_sum_zero t ht, mul_zero]
  have hP_zero : P = 0 := by
    apply eq_zero_of_card_roots_gt (signedSampleRoots q)
    · intro z hz
      unfold signedSampleRoots at hz
      rcases Finset.mem_insert.mp hz with rfl | hrest
      · simp [P]
      · rcases Finset.mem_union.mp hrest with hpos | hneg
        · rcases Finset.mem_image.mp hpos with ⟨t, ht, rfl⟩
          exact hP_on_Sp t ht
        · rcases Finset.mem_image.mp hneg with ⟨t, ht, rfl⟩
          rw [hP_odd, hP_on_Sp t ht, neg_zero]
    · rw [card_signedSampleRoots (S_p_pos_and_two_mul_lt hq hq5), hcard]
      omega
  -- 6. 由 P = 0 逐个极点代入解出 γ = 0, β = 0, α = 0
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have : q ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0))
    omega
  have h4_ne : (4 : ZMod q) ≠ 0 := by
    have : (4 : ZMod q) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2_ne h2_ne
  have hpole_cast_ne : ∀ u : ℕ, 1 ≤ u → u ≤ m2 → (u : ZMod q) ≠ 0 := by
    intro u hu1 hum2 h0
    have := Nat.le_of_dvd hu1 ((ZMod.natCast_eq_zero_iff u q).mp h0)
    omega
  have hquad_ne_of_ne : ∀ u v : ℕ, 1 ≤ u → u ≤ m2 → 1 ≤ v → v ≤ m2 → u ≠ v →
      (quadFactor q v).eval (u : ZMod q) ≠ 0 := by
    intro u v hu1 hum2 hv1 hvm2 huv
    rw [quadFactor_eval]
    have hfac : (u : ZMod q) ^ 2 - (v : ZMod q) ^ 2 =
        ((u : ZMod q) + (v : ZMod q)) * ((u : ZMod q) - (v : ZMod q)) := by ring
    rw [hfac]
    apply mul_ne_zero
    · have hcast : (u : ZMod q) + (v : ZMod q) = ((u + v : ℕ) : ZMod q) := by push_cast; rfl
      rw [hcast]
      intro h0
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (u + v) q).mp h0)
      omega
    · rcases lt_or_gt_of_ne huv with hlt | hgt
      · intro h0
        have hvu : (v : ZMod q) - (u : ZMod q) = 0 := by linear_combination -h0
        rw [← Nat.cast_sub (le_of_lt hlt)] at hvu
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (v - u) q).mp hvu)
        omega
      · rw [← Nat.cast_sub (le_of_lt hgt)]
        intro h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (u - v) q).mp h0)
        omega
  -- 6a. 对每个外围极点 c 代入 x = cPole c，得出 γ c = 0
  have hγ_zero : ∀ c : Fin (m2 - m1), γ c = 0 := by
    intro c
    let xc : ZMod q := (cPole c : ZMod q)
    have hev0 : P.eval xc = 0 := by rw [hP_zero, Polynomial.eval_zero]
    dsimp [P, Q_inner] at hev0
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_finsetSum, Polynomial.eval_finsetSum] at hev0
    have hcore_vanish :
        (∑ b : Fin m1,
            ((Polynomial.C (2 * α b) * quadFactor q (bPole b) -
              Polynomial.C (4 * (bPole b : ZMod q) * β b)) * DCore b).eval xc) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      rw [Polynomial.eval_mul]
      suffices (DCore b).eval xc = 0 by rw [this, mul_zero]
      dsimp [DCore]
      rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
      suffices (∏ c' : Fin (m2 - m1), (quadFactor q (cPole c')).eval xc) = 0 by
        rw [this, mul_zero]
      apply Finset.prod_eq_zero (Finset.mem_univ c)
      rw [quadFactor_eval]; dsimp [xc]; ring
    have hout_single :
        (∑ c' : Fin (m2 - m1), (Polynomial.C (2 * γ c') * DOut c').eval xc) =
          2 * γ c * (DOut c).eval xc := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hcne
        rw [Polynomial.eval_mul]
        suffices (DOut c').eval xc = 0 by rw [this, mul_zero]
        dsimp [DOut]
        rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
        suffices (∏ c'' ∈ Finset.univ.erase c', (quadFactor q (cPole c'')).eval xc) = 0 by
          rw [this, mul_zero]
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hcne.symm, Finset.mem_univ c⟩)
        rw [quadFactor_eval]; dsimp [xc]; ring
      · intro hnot; exact absurd (Finset.mem_univ c) hnot
    rw [hcore_vanish, zero_add, hout_single] at hev0
    have hxc_ne : xc ≠ 0 :=
      hpole_cast_ne (cPole c) (by dsimp [cPole]; omega) (by dsimp [cPole]; have := c.2; omega)
    have hDOut_ne : (DOut c).eval xc ≠ 0 := by
      dsimp [DOut]
      rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
      apply mul_ne_zero
      · rw [Finset.prod_ne_zero_iff]
        intro b _
        rw [Polynomial.eval_pow]
        apply pow_ne_zero 2
        exact hquad_ne_of_ne (cPole c) (bPole b)
          (by dsimp [cPole]; omega) (by dsimp [cPole]; have := c.2; omega)
          (by dsimp [bPole]; omega) (by dsimp [bPole]; have := b.2; omega)
          (by dsimp [cPole, bPole]; have := b.2; omega)
      · rw [Finset.prod_ne_zero_iff]
        intro c' hc'
        have hcne : c ≠ c' := fun h => (Finset.mem_erase.mp hc').1 h.symm
        exact hquad_ne_of_ne (cPole c) (cPole c')
          (by dsimp [cPole]; omega) (by dsimp [cPole]; have := c.2; omega)
          (by dsimp [cPole]; omega) (by dsimp [cPole]; have := c'.2; omega)
          (by dsimp [cPole]; intro h; apply hcne; ext; omega)
    have h1 := (mul_eq_zero.mp hev0).resolve_left hxc_ne
    have h2 := (mul_eq_zero.mp h1).resolve_right hDOut_ne
    exact (mul_eq_zero.mp h2).resolve_left h2_ne
  -- 6b. 对每个核心极点 b 代入 x = bPole b，得出 β b = 0
  have hβ_zero : ∀ b : Fin m1, β b = 0 := by
    intro b
    let xb : ZMod q := (bPole b : ZMod q)
    have hev0 : P.eval xb = 0 := by rw [hP_zero, Polynomial.eval_zero]
    dsimp [P, Q_inner] at hev0
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_finsetSum, Polynomial.eval_finsetSum] at hev0
    have hout_vanish :
        (∑ c : Fin (m2 - m1), (Polynomial.C (2 * γ c) * DOut c).eval xb) = 0 := by
      apply Finset.sum_eq_zero
      intro c _; simp [hγ_zero c]
    have hcore_single :
        (∑ b' : Fin m1,
            ((Polynomial.C (2 * α b') * quadFactor q (bPole b') -
              Polynomial.C (4 * (bPole b' : ZMod q) * β b')) * DCore b').eval xb) =
          (- (4 * xb * β b)) * (DCore b).eval xb := by
      rw [Finset.sum_eq_single b]
      · simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
          quadFactor_eval]
        dsimp [xb]
        ring
      · intro b' _ hbne
        rw [Polynomial.eval_mul]
        suffices (DCore b').eval xb = 0 by rw [this, mul_zero]
        dsimp [DCore]
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        suffices (∏ b'' ∈ Finset.univ.erase b', ((quadFactor q (bPole b'')) ^ 2).eval xb) = 0 by
          rw [this, zero_mul]
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hbne.symm, Finset.mem_univ b⟩)
        rw [Polynomial.eval_pow, quadFactor_eval]; dsimp [xb]; ring
      · intro hnot; exact absurd (Finset.mem_univ b) hnot
    rw [hout_vanish, add_zero, hcore_single] at hev0
    have hxb_ne : xb ≠ 0 :=
      hpole_cast_ne (bPole b) (by dsimp [bPole]; omega) (by dsimp [bPole]; have := b.2; omega)
    have hDCore_ne : (DCore b).eval xb ≠ 0 := by
      dsimp [DCore]
      rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
      apply mul_ne_zero
      · rw [Finset.prod_ne_zero_iff]
        intro b' hb'
        have hbne : b ≠ b' := fun h => (Finset.mem_erase.mp hb').1 h.symm
        rw [Polynomial.eval_pow]
        apply pow_ne_zero 2
        exact hquad_ne_of_ne (bPole b) (bPole b')
          (by dsimp [bPole]; omega) (by dsimp [bPole]; have := b.2; omega)
          (by dsimp [bPole]; omega) (by dsimp [bPole]; have := b'.2; omega)
          (by dsimp [bPole]; intro h; apply hbne; ext; omega)
      · rw [Finset.prod_ne_zero_iff]
        intro c _
        exact hquad_ne_of_ne (bPole b) (cPole c)
          (by dsimp [bPole]; omega) (by dsimp [bPole]; have := b.2; omega)
          (by dsimp [cPole]; omega) (by dsimp [cPole]; have := c.2; omega)
          (by dsimp [bPole, cPole]; have := b.2; omega)
    have h1 := (mul_eq_zero.mp hev0).resolve_left hxb_ne
    have h2 := neg_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hDCore_ne)
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero h4_ne hxb_ne)
  -- 6c. 将 γ = 0, β = 0 代回 P = 0，消去公因子 X * ∏_b Q_b(X) 后代入 x = bPole b 得出 α b = 0
  have hα_zero : ∀ b : Fin m1, α b = 0 := by
    let P_tilde : Polynomial (ZMod q) :=
      ∑ b' : Fin m1,
        Polynomial.C (2 * α b') *
          (∏ b'' ∈ Finset.univ.erase b', quadFactor q (bPole b'')) *
          (∏ c : Fin (m2 - m1), quadFactor q (cPole c))
    let G : Polynomial (ZMod q) :=
      Polynomial.X * ∏ b' : Fin m1, quadFactor q (bPole b')
    have hP_fac : P = G * P_tilde := by
      dsimp [P, Q_inner, G, P_tilde]
      have hout0 : (∑ c : Fin (m2 - m1), Polynomial.C (2 * γ c) * DOut c) = 0 := by
        apply Finset.sum_eq_zero; intro c _; simp [hγ_zero c]
      rw [hout0, add_zero, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b' _
      rw [hβ_zero b', mul_zero, map_zero, sub_zero]
      dsimp [DCore]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun b'' : Fin m1 => quadFactor q (bPole b'')) (Finset.mem_univ b')]
      have hsq_prod :
          (∏ b'' ∈ Finset.univ.erase b', quadFactor q (bPole b'')) *
            (∏ b'' ∈ Finset.univ.erase b', quadFactor q (bPole b'')) =
            ∏ b'' ∈ Finset.univ.erase b', (quadFactor q (bPole b'')) ^ 2 := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro b'' _; rw [sq]
      calc
        Polynomial.C (2 * α b') * quadFactor q (bPole b') *
            ((∏ b'' ∈ Finset.univ.erase b', (quadFactor q (bPole b'')) ^ 2) *
              (∏ c : Fin (m2 - m1), quadFactor q (cPole c)))
            = Polynomial.C (2 * α b') * quadFactor q (bPole b') *
                (((∏ b'' ∈ Finset.univ.erase b', quadFactor q (bPole b'')) *
                  (∏ b'' ∈ Finset.univ.erase b', quadFactor q (bPole b''))) *
                  (∏ c : Fin (m2 - m1), quadFactor q (cPole c))) := by
              rw [hsq_prod]
        _ = (quadFactor q (bPole b') *
              ∏ b'' ∈ Finset.univ.erase b', quadFactor q (bPole b'')) *
            (Polynomial.C (2 * α b') *
              (∏ b'' ∈ Finset.univ.erase b', quadFactor q (bPole b'')) *
              (∏ c : Fin (m2 - m1), quadFactor q (cPole c))) := by ring
    have hG_ne : G ≠ 0 := by
      dsimp [G]
      apply mul_ne_zero Polynomial.X_ne_zero
      rw [Finset.prod_ne_zero_iff]
      intro b' _
      exact quadFactor_ne_zero q (bPole b')
    have hP_tilde_zero : P_tilde = 0 := by
      rw [hP_fac] at hP_zero
      exact (mul_eq_zero.mp hP_zero).resolve_left hG_ne
    intro b
    let xb : ZMod q := (bPole b : ZMod q)
    have hev0 : P_tilde.eval xb = 0 := by rw [hP_tilde_zero, Polynomial.eval_zero]
    dsimp [P_tilde] at hev0
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single b] at hev0
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev0
      have hprod1_ne :
          (∏ b'' ∈ Finset.univ.erase b, (quadFactor q (bPole b'')).eval xb) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro b' hb'
        have hbne : b ≠ b' := fun h => (Finset.mem_erase.mp hb').1 h.symm
        exact hquad_ne_of_ne (bPole b) (bPole b')
          (by dsimp [bPole]; omega) (by dsimp [bPole]; have := b.2; omega)
          (by dsimp [bPole]; omega) (by dsimp [bPole]; have := b'.2; omega)
          (by dsimp [bPole]; intro h; apply hbne; ext; omega)
      have hprod2_ne :
          (∏ c : Fin (m2 - m1), (quadFactor q (cPole c)).eval xb) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro c _
        exact hquad_ne_of_ne (bPole b) (cPole c)
          (by dsimp [bPole]; omega) (by dsimp [bPole]; have := b.2; omega)
          (by dsimp [cPole]; omega) (by dsimp [cPole]; have := c.2; omega)
          (by dsimp [bPole, cPole]; have := b.2; omega)
      have h1 := (mul_eq_zero.mp hev0).resolve_right hprod2_ne
      have h2 := (mul_eq_zero.mp h1).resolve_right hprod1_ne
      exact (mul_eq_zero.mp h2).resolve_left h2_ne
    · intro b' _ hbne
      simp only [Polynomial.eval_mul, Polynomial.eval_prod]
      suffices (∏ b'' ∈ Finset.univ.erase b', (quadFactor q (bPole b'')).eval xb) = 0 by
        rw [this, mul_zero, zero_mul]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hbne.symm, Finset.mem_univ b⟩)
      rw [quadFactor_eval]; dsimp [xb]; ring
    · intro hnot; exact absurd (Finset.mem_univ b) hnot
  -- 7. 合并 α = 0, β = 0, γ = 0 推出 lam = 0
  ext j
  rw [Pi.zero_apply]
  by_cases hj : j.1 < 2 * m1
  · let b0 : Fin m1 := ⟨j.1 / 2, by omega⟩
    by_cases hev : j.1 % 2 = 0
    · have hj_eq : j = ⟨2 * b0.1, by omega⟩ := by ext; dsimp [b0]; omega
      rw [hj_eq]
      exact hα_zero b0
    · have hj_eq : j = ⟨2 * b0.1 + 1, by omega⟩ := by ext; dsimp [b0]; omega
      rw [hj_eq]
      exact hβ_zero b0
  · let c0 : Fin (m2 - m1) := ⟨j.1 - 2 * m1, by omega⟩
    have hj_eq : j = ⟨2 * m1 + c0.1, by omega⟩ := by ext; dsimp [c0]; omega
    rw [hj_eq]
    exact hγ_zero c0

theorem det_VEvalSquare_ne_zero {q m1 m2 : ℕ} (hq : q.Prime)
    (hm1 : 1 ≤ m1) (hm : m1 ≤ m2) (hq_gt : 4 * m2 < q)
    (hcard : (S_p q).card = m1 + m2) :
    (VEvalSquare q m1 m2 hcard).det ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  exact (isUnit_det_VEvalSquare hq hm1 hm hq_gt hcard).ne_zero

/-- **核心基石定理 4B (`isUnit_det_VEval_critical_prime`)**：
在临界算术级数尺度 `q = 12 * (m1 + m2) + 1` 为素数时，自动满足 `#(S_p q) = m1 + m2` 且 `4 * m2 < q`，
列求值方阵 `VEvalSquare` 在 `ZMod q` 上无条件可逆！ -/
theorem isUnit_det_VEval_critical_prime {m1 m2 : ℕ}
    (hm1 : 1 ≤ m1) (hm : m1 ≤ m2)
    (hq : (12 * (m1 + m2) + 1).Prime) :
    IsUnit (VEvalSquare (12 * (m1 + m2) + 1) m1 m2
      (card_S_p_twelve_mul_add_one (m1 + m2))).det :=
  isUnit_det_VEvalSquare hq hm1 hm (by omega) (card_S_p_twelve_mul_add_one (m1 + m2))

/- ## 5. 公理白名单全量审计 (`#print axioms`) -/

#print axioms bernoulli_poly_raabe_eval
#print axioms HOddMod_eq_bernoulli
#print axioms H3Mod_eq_five_bernoulli
#print axioms H5Mod_eq_seventyFive_bernoulli
#print axioms H5Mod_eq_zero_iff_dvd_bernoulli_sub_five
#print axioms lowC3Matrix_mul_self
#print axioms det_lowC3Matrix
#print axioms abs_det_lowC3Matrix
#print axioms C3Mix_eq_zero
#print axioms CkMix_eq_zero_of_ge_seven
#print axioms C5MixCore_mul_self
#print axioms det_C5MixCore
#print axioms isUnit_det_C5MixCore
#print axioms pow_sub_rank_dvd_det_of_int_decomp
#print axioms pow_sub_rank_dvd_det_of_mod_factor
#print axioms pow_sub_card_S_p_dvd_det_of_dvd_bernoulli_sub_five
#print axioms card_signedSampleRoots
#print axioms isUnit_det_VEvalSquare
#print axioms isUnit_det_VEval_critical_prime

end SingleChannelBp5Kernel
