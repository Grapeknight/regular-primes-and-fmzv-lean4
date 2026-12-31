/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import ArithmeticJetBernoulli

/-!
# 指数归一化伯努利 Hankel 超阶乘闭合公式与加强版连续游程硬禁戒定理 (`HankelRunLengthRigidity`)

本模块依据 `notes/09_Nonlinear_Product_and_RunLength.md` §1.2–1.3 的纯代数分块矩阵拉链蓝图，
在零微积分依赖、零超几何黑盒、纯 `PowerSeries` 与 `Matrix.fromBlocks` 框架下无条件形式化证明：

1. **通用倒数形式幂级数的 Hankel 拉链双引理（引理 1.4，任意交换环 `R` 通用）**：
   设 `A, B : PowerSeries R` 满足常数项为 `1` 且 `A * B = 1`，则对一切 `d : ℕ`：
   - 等维翻转恒等式：`det (fun i k : Fin d => coeff (i + k + 1) A) = (-1) ^ d * det (fun i k : Fin d => coeff (i + k + 1) B)`；
   - 降维剥壳恒等式：`det (fun i k : Fin (d + 1) => coeff (i + k) A) = (-1) ^ d * det (fun i k : Fin d => coeff (i + k + 2) B)`。

2. **双曲 Lambert 级数三项递推与指数归一化伯努利 Hankel 超阶乘闭合公式（引理 1.5 & 定理 1.6(1)）**：
   对 `c n := bernoulli (2 * n) / ((2 * n).factorial : ℚ)`，无条件证明 `det (fun i j : Fin d => c (i + j + 1))`
   与 `det (fun i j : Fin d => c (i + j + 2))` 的精确非零超阶乘倒数闭合公式（式 1.9 与 1.10），
   并证明其倒数为非零整数且全部素因子不超过 `max 5 (4 * d + 1)`（当 `d ≥ 1` 时不超过 `4 * d + 1`）。

3. **加强版不规则指标连续游程硬禁戒定理（定理 1.7）**：
   - 对任意奇素数 `p ≥ 7` 及满足 `2 ≤ a`、`4 * a - 3 < p`（特别地一切 `2 ≤ a ≤ ((p - 1) / 2 + 1) / 2`）的起点 `a`，
     不可能对所有 `0 ≤ j < a - 1` 同时有 `(p : ℤ) ∣ (bernoulli (2 * (a + j))).num`（即连续不规则指标游程至多为 `a - 2`）！
   - **全素数无条件推论**：对一切素数 `p`，不可能同时有 `(p : ℤ) ∣ (bernoulli 6).num` 且 `(p : ℤ) ∣ (bernoulli 8).num`。
-/

open Finset Matrix
open IndependentTargets WeightedRadicalReduction EulerBernoulliRigidity

namespace HankelRunLengthRigidity

/- ## 1. 通用倒数形式幂级数的 Hankel 拉链双引理（引理 1.4） -/

section ReciprocalHankelZipper

/-- 形式幂级数生成的 `n × n` 下三角 Toeplitz 矩阵 `(coeff (r - c) F)`。 -/
noncomputable def lowerToeplitz {R : Type*} [CommRing R] (n : ℕ) (F : PowerSeries R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c => if c.1 ≤ r.1 then PowerSeries.coeff (r.1 - c.1) F else 0

@[simp]
theorem lowerToeplitz_apply {R : Type*} [CommRing R] (n : ℕ) (F : PowerSeries R)
    (r c : Fin n) :
    lowerToeplitz n F r c = if c.1 ≤ r.1 then PowerSeries.coeff (r.1 - c.1) F else 0 :=
  rfl

/-- 常数项为 `1` 的形式幂级数生成的下三角 Toeplitz 矩阵是单位下三角阵，其行列式恒为 `1`。 -/
theorem det_lowerToeplitz {R : Type*} [CommRing R] (n : ℕ) (F : PowerSeries R)
    (hF0 : PowerSeries.coeff 0 F = 1) :
    (lowerToeplitz n F).det = 1 := by
  have htri : (lowerToeplitz n F).IsLowerTriangular := by
    intro r c hlt
    have hcr : r.1 < c.1 := hlt
    simp only [lowerToeplitz_apply]
    rw [if_neg (by omega)]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  simp [lowerToeplitz_apply, hF0]

/-- 若 `A * B = 1`，则对应的 `n × n` 下三角 Toeplitz 矩阵互为逆矩阵：`lowerToeplitz n A * lowerToeplitz n B = 1`。 -/
theorem lowerToeplitz_mul_eq_one {R : Type*} [CommRing R] (n : ℕ) (A B : PowerSeries R)
    (hAB : A * B = 1) :
    lowerToeplitz n A * lowerToeplitz n B = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hcr : c.1 ≤ r.1
  · have hsum_sub :
        (∑ s : Fin n, lowerToeplitz n A r s * lowerToeplitz n B s c) =
          ∑ k ∈ Finset.range (r.1 - c.1 + 1),
            PowerSeries.coeff (r.1 - c.1 - k) A * PowerSeries.coeff k B := by
      have hfilter :
          (∑ s : Fin n, lowerToeplitz n A r s * lowerToeplitz n B s c) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin n => c.1 ≤ s.1 ∧ s.1 ≤ r.1),
              PowerSeries.coeff (r.1 - s.1) A * PowerSeries.coeff (s.1 - c.1) B := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro s _
        simp only [lowerToeplitz_apply]
        by_cases h1 : s.1 ≤ r.1 <;> by_cases h2 : c.1 ≤ s.1 <;> simp [h1, h2]
      rw [hfilter]
      have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) r.2
      refine Finset.sum_nbij'
        (fun s => s.1 - c.1)
        (fun k => ⟨(c.1 + k) % n, Nat.mod_lt _ hn_pos⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [Finset.mem_range]
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        have hlt : c.1 + k < n := by have := r.2; omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.mod_eq_of_lt hlt]
        omega
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        ext
        have hlt : c.1 + (s.1 - c.1) < n := by have := r.2; omega
        simp only [Nat.mod_eq_of_lt hlt]
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        have hlt : c.1 + k < n := by have := r.2; omega
        simp only [Nat.mod_eq_of_lt hlt]
        omega
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hsub : r.1 - s.1 = r.1 - c.1 - (s.1 - c.1) := by omega
        rw [hsub]
    rw [hsum_sub]
    have hcoeff_prod :
        (∑ k ∈ Finset.range (r.1 - c.1 + 1),
          PowerSeries.coeff (r.1 - c.1 - k) A * PowerSeries.coeff k B) =
          PowerSeries.coeff (r.1 - c.1) (B * A) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hcoeff_prod, mul_comm B A, hAB]
    by_cases hrc : r = c
    · subst hrc
      simp
    · have hne_val : r.1 ≠ c.1 := fun h => hrc (Fin.ext h)
      have hpos : r.1 - c.1 ≠ 0 := by omega
      rw [if_neg hrc, PowerSeries.coeff_one, if_neg hpos]
  · have hrc : r ≠ c := fun h => hcr (by rw [h])
    rw [if_neg hrc]
    apply Finset.sum_eq_zero
    intro s _
    simp only [lowerToeplitz_apply]
    by_cases h1 : s.1 ≤ r.1
    · have h2 : ¬ c.1 ≤ s.1 := by omega
      simp [h1, h2]
    · simp [h1]

/-- `d × d` 反对角翻转矩阵 `J_d`。 -/
def revMatrix (R : Type*) [CommRing R] (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun j k => if j.1 + k.1 + 1 = d then 1 else 0

/-- 右乘反对角翻转矩阵 `revMatrix R d` 等价于将列号 `k` 翻转为 `d - 1 - k`。 -/
theorem mul_revMatrix_apply {R : Type*} [CommRing R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (i k : Fin d) :
    (M * revMatrix R d) i k = M i ⟨d - 1 - k.1, by omega⟩ := by
  rw [Matrix.mul_apply]
  let j₀ : Fin d := ⟨d - 1 - k.1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · have hj₀ : j₀.1 + k.1 + 1 = d := by dsimp [j₀]; have := k.2; omega
    simp [revMatrix, hj₀, j₀]
  · intro j _ hne
    have hj : j.1 + k.1 + 1 ≠ d := by
      intro heq
      apply hne
      ext
      dsimp [j₀]
      omega
    simp [revMatrix, hj]
  · intro hnot
    exact absurd (Finset.mem_univ j₀) hnot

/-- `revMatrix R d` 是对合矩阵：`(revMatrix R d) ^ 2 = 1`，故其行列式的平方为 `1`。 -/
theorem revMatrix_mul_self (R : Type*) [CommRing R] (d : ℕ) :
    revMatrix R d * revMatrix R d = 1 := by
  ext i k
  rw [mul_revMatrix_apply, Matrix.one_apply]
  simp only [revMatrix, Matrix.of_apply]
  by_cases hik : i = k
  · subst hik
    have h1 : i.1 + (d - 1 - i.1) + 1 = d := by have := i.2; omega
    simp [h1]
  · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
    have h1 : i.1 + (d - 1 - k.1) + 1 ≠ d := by have := i.2; have := k.2; omega
    simp [hik, h1]

theorem det_revMatrix_mul_self (R : Type*) [CommRing R] (d : ℕ) :
    (revMatrix R d).det * (revMatrix R d).det = 1 := by
  rw [← Matrix.det_mul, revMatrix_mul_self, Matrix.det_one]

theorem revMatrix_map_intCast (R : Type*) [CommRing R] (d : ℕ) :
    (revMatrix ℤ d).map (Int.castRingHom R) = revMatrix R d := by
  ext j k
  simp only [Matrix.map_apply, revMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- **引理 1.4(1)（通用倒数幂级数的等维翻转 Hankel 拉链恒等式）**：
对任意交换环 `R` 上满足常数项为 `1` 且 `A * B = 1` 的 `A, B : PowerSeries R` 及一切 `d : ℕ`，有
`det (fun i k : Fin d => coeff (i + k + 1) A) = (-1) ^ d * det (fun i k : Fin d => coeff (i + k + 1) B)`。 -/
theorem det_hankel_shift_one_eq {R : Type*} [CommRing R] (A B : PowerSeries R)
    (hA0 : PowerSeries.coeff 0 A = 1) (hB0 : PowerSeries.coeff 0 B = 1)
    (hAB : A * B = 1) (d : ℕ) :
    (Matrix.of fun i k : Fin d => PowerSeries.coeff (i.1 + k.1 + 1) A).det =
      (-1 : R) ^ d *
        (Matrix.of fun i k : Fin d => PowerSeries.coeff (i.1 + k.1 + 1) B).det := by
  -- 将 (d + d) 阶下三角 Toeplitz 矩阵通过 finSumFinEquiv 拉回 Fin d ⊕ Fin d
  let e : Fin d ⊕ Fin d ≃ Fin (d + d) := finSumFinEquiv
  let LA := lowerToeplitz d A
  let LB := lowerToeplitz d B
  let XA : Matrix (Fin d) (Fin d) R :=
    Matrix.of fun i j => PowerSeries.coeff (d + i.1 - j.1) A
  let XB : Matrix (Fin d) (Fin d) R :=
    Matrix.of fun i j => PowerSeries.coeff (d + i.1 - j.1) B
  have hTA_block : (lowerToeplitz (d + d) A).submatrix e e =
      Matrix.fromBlocks LA 0 XA LA := by
    ext (i | i) (j | j)
    · simp [e, LA, lowerToeplitz_apply, Fin.val_castAdd]
    · simp only [Matrix.submatrix_apply, e, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
        lowerToeplitz_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hi := i.2
      rw [if_neg (by omega)]
    · simp only [Matrix.submatrix_apply, e, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
        lowerToeplitz_apply, Matrix.fromBlocks_apply₂₁, XA, Matrix.of_apply]
      have hj := j.2
      rw [if_pos (by omega)]
    · simp only [Matrix.submatrix_apply, e, finSumFinEquiv_apply_right,
        Fin.val_natAdd, lowerToeplitz_apply, Matrix.fromBlocks_apply₂₂, LA]
      by_cases hji : j.1 ≤ i.1
      · rw [if_pos (by omega), if_pos hji]
        have hidx : d + i.1 - (d + j.1) = i.1 - j.1 := by omega
        rw [hidx]
      · rw [if_neg (by omega), if_neg hji]
  have hTB_block : (lowerToeplitz (d + d) B).submatrix e e =
      Matrix.fromBlocks LB 0 XB LB := by
    ext (i | i) (j | j)
    · simp [e, LB, lowerToeplitz_apply, Fin.val_castAdd]
    · simp only [Matrix.submatrix_apply, e, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
        lowerToeplitz_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hi := i.2
      rw [if_neg (by omega)]
    · simp only [Matrix.submatrix_apply, e, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
        lowerToeplitz_apply, Matrix.fromBlocks_apply₂₁, XB, Matrix.of_apply]
      have hj := j.2
      rw [if_pos (by omega)]
    · simp only [Matrix.submatrix_apply, e, finSumFinEquiv_apply_right,
        Fin.val_natAdd, lowerToeplitz_apply, Matrix.fromBlocks_apply₂₂, LB]
      by_cases hji : j.1 ≤ i.1
      · rw [if_pos (by omega), if_pos hji]
        have hidx : d + i.1 - (d + j.1) = i.1 - j.1 := by omega
        rw [hidx]
      · rw [if_neg (by omega), if_neg hji]
  -- 由 T_A * T_B = 1 提取左下块：XA * LB + LA * XB = 0
  have hprod_block : Matrix.fromBlocks LA 0 XA LA * Matrix.fromBlocks LB 0 XB LB = 1 := by
    rw [← hTA_block, ← hTB_block]
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.submatrix_apply]
    have hbij : (∑ s : Fin d ⊕ Fin d,
        lowerToeplitz (d + d) A (e u) (e s) * lowerToeplitz (d + d) B (e s) (e v)) =
        (lowerToeplitz (d + d) A * lowerToeplitz (d + d) B) (e u) (e v) := by
      rw [Matrix.mul_apply]
      exact Equiv.sum_comp e (fun t => lowerToeplitz (d + d) A (e u) t *
        lowerToeplitz (d + d) B t (e v))
    rw [hbij, lowerToeplitz_mul_eq_one (d + d) A B hAB, Matrix.one_apply]
    simp [e.injective.eq_iff]
  rw [Matrix.fromBlocks_multiply] at hprod_block
  have h21 : XA * LB + LA * XB = 0 := by
    ext i j
    have h := congrFun (congrFun hprod_block (Sum.inr i)) (Sum.inl j)
    simpa [Matrix.fromBlocks_apply₂₁, Matrix.one_apply] using h
  have hneg : XA * LB = -(LA * XB) := eq_neg_of_add_eq_zero_left h21
  have hdet_X : XA.det = (-1 : R) ^ d * XB.det := by
    have hd := congrArg Matrix.det hneg
    rw [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, Matrix.det_mul,
      det_lowerToeplitz d A hA0, det_lowerToeplitz d B hB0, mul_one, one_mul] at hd
    exact hd
  -- 右乘反对角翻转阵 revMatrix R d 转化为 Hankel 矩阵
  have hHA : XA * revMatrix R d =
      Matrix.of (fun i k : Fin d => PowerSeries.coeff (i.1 + k.1 + 1) A) := by
    ext i k
    rw [mul_revMatrix_apply]
    simp only [XA, Matrix.of_apply]
    have hidx : d + i.1 - (d - 1 - k.1) = i.1 + k.1 + 1 := by have := k.2; omega
    rw [hidx]
  have hHB : XB * revMatrix R d =
      Matrix.of (fun i k : Fin d => PowerSeries.coeff (i.1 + k.1 + 1) B) := by
    ext i k
    rw [mul_revMatrix_apply]
    simp only [XB, Matrix.of_apply]
    have hidx : d + i.1 - (d - 1 - k.1) = i.1 + k.1 + 1 := by have := k.2; omega
    rw [hidx]
  rw [← hHA, ← hHB, Matrix.det_mul, Matrix.det_mul, hdet_X, mul_assoc]

/-- 置换对应的显式 `0-1` 列重排矩阵。 -/
def permMatrix (R : Type*) [CommRing R] {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) :
    Matrix α α R :=
  Matrix.of fun i j => if i = σ j then 1 else 0

theorem mul_permMatrix {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α R) (σ : Equiv.Perm α) :
    M * permMatrix R σ = M.submatrix id σ := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [permMatrix]
  · intro b _ hne
    simp [permMatrix, hne]
  · intro hnot
    exact absurd (Finset.mem_univ (σ j)) hnot

theorem permMatrix_map_intCast (R : Type*) [CommRing R] {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) :
    (permMatrix ℤ σ).map (Int.castRingHom R) = permMatrix R σ := by
  ext i j
  simp only [Matrix.map_apply, permMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- 降维剥壳引理中的普适组合置换（定义在 `Fin (d + (d + 1))` 上，只依赖维数 `d`）。 -/
def peelPerm (d : ℕ) : Equiv.Perm (Fin (d + (d + 1))) :=
  (finSumFinEquiv : Fin d ⊕ Fin (d + 1) ≃ Fin (d + (d + 1))).symm.trans
    ((Equiv.sumComm (Fin d) (Fin (d + 1))).trans
      ((finSumFinEquiv : Fin (d + 1) ⊕ Fin d ≃ Fin ((d + 1) + d)).trans
        (finCongr (Nat.add_comm (d + 1) d))))

/-- 降维剥壳引理中的普适整数符号常数 `ε_ℤ(d) ∈ {±1}`。 -/
def peelSignInt (d : ℕ) : ℤ :=
  (permMatrix ℤ (peelPerm d)).det * (revMatrix ℤ (d + 1)).det * (revMatrix ℤ d).det

/-- 任意交换环 `R` 上降维剥壳恒等式的普适符号形式（系数为 `(peelSignInt d : R)`）。 -/
theorem det_hankel_peel_with_sign {R : Type*} [CommRing R] (A B : PowerSeries R)
    (hA0 : PowerSeries.coeff 0 A = 1) (_hB0 : PowerSeries.coeff 0 B = 1)
    (hAB : A * B = 1) (d : ℕ) :
    (Matrix.of fun i k : Fin (d + 1) => PowerSeries.coeff (i.1 + k.1) A).det =
      (peelSignInt d : R) *
        (Matrix.of fun i k : Fin d => PowerSeries.coeff (i.1 + k.1 + 2) B).det := by
  let N := d + (d + 1)
  let e1 : Fin d ⊕ Fin (d + 1) ≃ Fin N := finSumFinEquiv
  let e2 : Fin (d + 1) ⊕ Fin d ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm (d + 1) d))
  let TA := lowerToeplitz N A
  let TB := lowerToeplitz N B
  let A11 : Matrix (Fin d) (Fin (d + 1)) R :=
    Matrix.of fun i j => (TA.submatrix e1 e2) (Sum.inl i) (Sum.inl j)
  let A21 : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    Matrix.of fun i j => (TA.submatrix e1 e2) (Sum.inr i) (Sum.inl j)
  let A22 : Matrix (Fin (d + 1)) (Fin d) R :=
    Matrix.of fun i j => (TA.submatrix e1 e2) (Sum.inr i) (Sum.inr j)
  -- 验证 TA.submatrix e1 e2 的右上 d × d 块恒为 0（因行号 < d < d + 1 ≤ 列号）
  have hMA_eq : TA.submatrix e1 e2 = Matrix.fromBlocks A11 0 A21 A22 := by
    ext (i | i) (j | j)
    · rfl
    · simp only [Matrix.submatrix_apply, TA, lowerToeplitz_apply, e1, e2, N,
        Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd, finCongr_apply, Fin.val_cast,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hi := i.2
      rw [if_neg (by omega)]
    · rfl
    · rfl
  let B11 : Matrix (Fin (d + 1)) (Fin d) R :=
    Matrix.of fun i j => (TB.submatrix e2 e1) (Sum.inl i) (Sum.inl j)
  let B21 : Matrix (Fin d) (Fin d) R :=
    Matrix.of fun i j => (TB.submatrix e2 e1) (Sum.inr i) (Sum.inl j)
  -- 由 TA * TB = 1 提取左半列块关系：A11 * B11 = 1 且 A21 * B11 + A22 * B21 = 0
  have hmul_sub : (TA.submatrix e1 e2) * (TB.submatrix e2 e1) = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.submatrix_apply]
    have hbij : (∑ s : Fin (d + 1) ⊕ Fin d,
        TA (e1 u) (e2 s) * TB (e2 s) (e1 v)) = (TA * TB) (e1 u) (e1 v) := by
      rw [Matrix.mul_apply]
      exact Equiv.sum_comp e2 (fun t => TA (e1 u) t * TB t (e1 v))
    rw [hbij, lowerToeplitz_mul_eq_one N A B hAB, Matrix.one_apply]
    simp [e1.injective.eq_iff]
  have h11 : A11 * B11 = 1 := by
    ext i j
    have h := congrFun (congrFun hmul_sub (Sum.inl i)) (Sum.inl j)
    rw [hMA_eq] at h
    have hrew : (Matrix.fromBlocks A11 0 A21 A22 * TB.submatrix e2 e1)
        (Sum.inl i) (Sum.inl j) = (A11 * B11) i j := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply]
      simp [B11]
    rw [hrew] at h
    simpa [Matrix.one_apply] using h
  have h21 : A21 * B11 + A22 * B21 = 0 := by
    ext i j
    have h := congrFun (congrFun hmul_sub (Sum.inr i)) (Sum.inl j)
    rw [hMA_eq] at h
    have hrew : (Matrix.fromBlocks A11 0 A21 A22 * TB.submatrix e2 e1)
        (Sum.inr i) (Sum.inl j) = (A21 * B11 + A22 * B21) i j := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply,
        Matrix.mul_apply, Matrix.mul_apply]
      simp [B11, B21]
    rw [hrew] at h
    simpa [Matrix.one_apply] using h
  -- 构造核心分块矩阵乘法：(TA.submatrix e1 e2) * NB = fromBlocks 1 A11 0 A21
  let NB : Matrix (Fin (d + 1) ⊕ Fin d) (Fin d ⊕ Fin (d + 1)) R :=
    Matrix.fromBlocks B11 1 B21 0
  have hkey_mul : (TA.submatrix e1 e2) * NB = Matrix.fromBlocks 1 A11 0 A21 := by
    rw [hMA_eq]
    dsimp [NB]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, h11, h21]
  -- 转回 Fin N 计算行列式：det A21 = det (NB.submatrix e2.symm e1.symm)
  have hdet_A21 : A21.det = (NB.submatrix e2.symm e1.symm).det := by
    have hright : (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) R) A11 0 A21).det =
        A21.det := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    rw [← hright, ← hkey_mul]
    have hpull : (TA.submatrix e1 e2) * NB =
        (TA * (NB.submatrix e2.symm e1.symm)).submatrix e1 e1 := by
      ext u v
      rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      simp only [Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e2 (fun t => TA (e1 u) t * NB (e2.symm t) (e1.symm (e1 v)))]
      simp only [e2.symm_apply_apply, e1.symm_apply_apply]
    rw [hpull, Matrix.det_submatrix_equiv_self e1, Matrix.det_mul,
      det_lowerToeplitz N A hA0, one_mul]
  -- 将 NB 与分块上三角阵 UB := fromBlocks 1 B11 0 B21 通过 peelPerm 联系起来
  let UB : Matrix (Fin (d + 1) ⊕ Fin d) (Fin (d + 1) ⊕ Fin d) R :=
    Matrix.fromBlocks 1 B11 0 B21
  have hNB_UB : NB.submatrix e2.symm e1.symm =
      (UB.submatrix e2.symm e2.symm) * permMatrix R (peelPerm d) := by
    rw [mul_permMatrix]
    ext x y
    simp only [Matrix.submatrix_apply, id_eq]
    have hpeel_eq : e2.symm (peelPerm d y) =
        Equiv.sumComm (Fin d) (Fin (d + 1)) (e1.symm y) := by
      change e2.symm (e2 (Equiv.sumComm (Fin d) (Fin (d + 1)) (e1.symm y))) = _
      exact e2.symm_apply_apply _
    rw [hpeel_eq]
    rcases e2.symm x with (r | r) <;> rcases e1.symm y with (c | c) <;> rfl
  have hdet_UB : UB.det = B21.det := by
    dsimp [UB]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hp_det : (permMatrix R (peelPerm d)).det = ((permMatrix ℤ (peelPerm d)).det : R) := by
    rw [← permMatrix_map_intCast R (peelPerm d), ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hdet_A21_B21 : A21.det = B21.det * ((permMatrix ℤ (peelPerm d)).det : R) := by
    rw [hdet_A21, hNB_UB, Matrix.det_mul, Matrix.det_submatrix_equiv_self e2.symm,
      hdet_UB, hp_det]
  -- 右乘翻转阵将 A21 与 B21 转化为目标 Hankel 矩阵
  have hHA : A21 * revMatrix R (d + 1) =
      Matrix.of (fun i k : Fin (d + 1) => PowerSeries.coeff (i.1 + k.1) A) := by
    ext i k
    rw [mul_revMatrix_apply]
    simp only [A21, Matrix.of_apply, Matrix.submatrix_apply, TA, lowerToeplitz_apply,
      e1, e2, N, Equiv.trans_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      Fin.val_castAdd, Fin.val_natAdd, finCongr_apply, Fin.val_cast]
    have hi := i.2
    have hk := k.2
    have hle : d + 1 - 1 - k.1 ≤ d + i.1 := by omega
    rw [if_pos hle]
    have hidx : d + i.1 - (d + 1 - 1 - k.1) = i.1 + k.1 := by omega
    rw [hidx]
  have hHB : B21 * revMatrix R d =
      Matrix.of (fun i k : Fin d => PowerSeries.coeff (i.1 + k.1 + 2) B) := by
    ext i k
    rw [mul_revMatrix_apply]
    simp only [B21, Matrix.of_apply, Matrix.submatrix_apply, TB, lowerToeplitz_apply,
      e1, e2, N, Equiv.trans_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      Fin.val_castAdd, Fin.val_natAdd, finCongr_apply, Fin.val_cast]
    have hi := i.2
    have hk := k.2
    have hle : d - 1 - k.1 ≤ (d + 1) + i.1 := by omega
    rw [if_pos hle]
    have hidx : d + 1 + i.1 - (d - 1 - k.1) = i.1 + k.1 + 2 := by omega
    rw [hidx]
  have hr1 : (revMatrix R (d + 1)).det = ((revMatrix ℤ (d + 1)).det : R) := by
    rw [← revMatrix_map_intCast R (d + 1), ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hr2 : (revMatrix R d).det = ((revMatrix ℤ d).det : R) := by
    rw [← revMatrix_map_intCast R d, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hr2_sq : ((revMatrix ℤ d).det : R) * ((revMatrix ℤ d).det : R) = 1 := by
    rw [← hr2]
    exact det_revMatrix_mul_self R d
  rw [← hHA, ← hHB, Matrix.det_mul, Matrix.det_mul, hdet_A21_B21, hr1, hr2]
  have hsign_cast : (peelSignInt d : R) =
      ((permMatrix ℤ (peelPerm d)).det : R) *
        ((revMatrix ℤ (d + 1)).det : R) * ((revMatrix ℤ d).det : R) := by
    unfold peelSignInt
    push_cast
    rfl
  rw [hsign_cast]
  calc
    B21.det * ((permMatrix ℤ (peelPerm d)).det : R) * ((revMatrix ℤ (d + 1)).det : R)
        = B21.det * ((permMatrix ℤ (peelPerm d)).det : R) *
            ((revMatrix ℤ (d + 1)).det : R) *
            (((revMatrix ℤ d).det : R) * ((revMatrix ℤ d).det : R)) := by
          rw [hr2_sq, mul_one]
    _ = (((permMatrix ℤ (peelPerm d)).det : R) *
          ((revMatrix ℤ (d + 1)).det : R) * ((revMatrix ℤ d).det : R)) *
          (B21.det * ((revMatrix ℤ d).det : R)) := by
          ring

/-- 在 `ℤ` 上利用测试对 `B₀(u) = 1 + u^(d+1)` 与 `A₀(u) = ∑_{m≥0} (-1)^m u^(m(d+1))` 精确锁定 `peelSignInt d = (-1)^d`。 -/
theorem peelSignInt_eq_neg_one_pow (d : ℕ) :
    peelSignInt d = (-1 : ℤ) ^ d := by
  let B0 : PowerSeries ℤ :=
    PowerSeries.mk fun n => if n = 0 ∨ n = d + 1 then 1 else 0
  let A0 : PowerSeries ℤ :=
    PowerSeries.mk fun n =>
      if n % (d + 1) = 0 then (-1 : ℤ) ^ (n / (d + 1)) else 0
  have hA0_const : PowerSeries.coeff 0 A0 = 1 := by simp [A0]
  have hB0_const : PowerSeries.coeff 0 B0 = 1 := by simp [B0]
  have hA0B0 : A0 * B0 = 1 := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one]
    by_cases hn0 : n = 0
    · subst hn0
      simp [A0, B0]
    · rw [if_neg hn0]
      by_cases hnd : n < d + 1
      · -- 仅 i = n (即 n - i = 0) 可能非零，而 0 < n < d + 1 时 n % (d + 1) = n ≠ 0
        rw [Finset.sum_eq_single n]
        · have hmod : n % (d + 1) = n := Nat.mod_eq_of_lt hnd
          simp [A0, B0, hmod, hn0]
        · intro i hi hne
          rw [Finset.mem_range] at hi
          have hsub0 : n - i ≠ 0 := by omega
          have hsubd : n - i ≠ d + 1 := by omega
          simp [B0, hsub0, hsubd]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
      · -- n ≥ d + 1 时，仅有 i = n 与 i = n - (d + 1) 两项的 B0 系数非零，且符号相反精确抵消
        have hle : d + 1 ≤ n := by omega
        let i1 := n
        let i2 := n - (d + 1)
        have hi1_ne_i2 : i1 ≠ i2 := by omega
        have hpair_sub : ({i1, i2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]
          rcases hx with rfl | rfl <;> omega
        rw [← Finset.sum_subset hpair_sub]
        · rw [Finset.sum_pair hi1_ne_i2]
          have hsub1 : n - i1 = 0 := by omega
          have hsub2 : n - i2 = d + 1 := by omega
          have hd_ne : d + 1 ≠ 0 := by omega
          simp only [B0, PowerSeries.coeff_mk, hsub1, true_or, if_true, mul_one,
            hsub2, or_true]
          simp only [A0, PowerSeries.coeff_mk]
          have hmod_eq : i1 % (d + 1) = i2 % (d + 1) := by
            have hn_eq : i1 = i2 + 1 * (d + 1) := by omega
            rw [hn_eq, Nat.add_mul_mod_self_right]
          rw [← hmod_eq]
          by_cases hm0 : i1 % (d + 1) = 0
          · rw [if_pos hm0, if_pos hm0]
            have hdiv : i1 / (d + 1) = i2 / (d + 1) + 1 := by
              have hn_eq : i1 = i2 + (d + 1) := by omega
              rw [hn_eq, Nat.add_div_right i2 (by omega)]
            rw [hdiv, pow_succ]
            ring
          · rw [if_neg hm0, if_neg hm0, add_zero]
        · intro i hi hnot_mem
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_mem
          rw [Finset.mem_range] at hi
          have hsub0 : n - i ≠ 0 := by omega
          have hsubd : n - i ≠ d + 1 := by omega
          simp [B0, hsub0, hsubd]
  have hpeel := det_hankel_peel_with_sign A0 B0 hA0_const hB0_const hA0B0 d
  -- 右端矩阵恰为 revMatrix ℤ d
  have hMR : (Matrix.of fun i k : Fin d => PowerSeries.coeff (i.1 + k.1 + 2) B0) =
      revMatrix ℤ d := by
    ext i k
    simp only [Matrix.of_apply, B0, PowerSeries.coeff_mk, revMatrix]
    have heq_iff : i.1 + k.1 + 2 = d + 1 ↔ i.1 + k.1 + 1 = d := by omega
    simp [heq_iff]
  -- 左端矩阵按 1 + d 展开恰为 fromBlocks 1 0 0 (-revMatrix ℤ d)
  let e0 : Fin 1 ⊕ Fin d ≃ Fin (d + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))
  have hML : (Matrix.of fun i k : Fin (d + 1) => PowerSeries.coeff (i.1 + k.1) A0).submatrix
      e0 e0 = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 (-revMatrix ℤ d) := by
    ext (i | i) (k | k)
    · have hi0 : i.1 = 0 := by have := i.2; omega
      have hk0 : k.1 = 0 := by have := k.2; omega
      have hi_eq : i = 0 := Fin.ext hi0
      have hk_eq : k = 0 := Fin.ext hk0
      subst hi_eq hk_eq
      simp [e0, A0, Fin.val_castAdd]
    · have hi0 : i.1 = 0 := by have := i.2; omega
      simp only [Matrix.submatrix_apply, Matrix.of_apply, e0, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd, finCongr_apply, Fin.val_cast, A0, PowerSeries.coeff_mk,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [hi0, zero_add]
      have hk := k.2
      have hlt : 1 + k.1 < d + 1 := by omega
      have hmod : (1 + k.1) % (d + 1) = 1 + k.1 := Nat.mod_eq_of_lt hlt
      rw [hmod, if_neg (by omega)]
    · have hk0 : k.1 = 0 := by have := k.2; omega
      simp only [Matrix.submatrix_apply, Matrix.of_apply, e0, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd, finCongr_apply, Fin.val_cast, A0, PowerSeries.coeff_mk,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [hk0, add_zero]
      have hi := i.2
      have hlt : 1 + i.1 < d + 1 := by omega
      have hmod : (1 + i.1) % (d + 1) = 1 + i.1 := Nat.mod_eq_of_lt hlt
      rw [hmod, if_neg (by omega)]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, e0, Equiv.trans_apply,
        finSumFinEquiv_apply_right, Fin.val_natAdd, finCongr_apply, Fin.val_cast, A0,
        PowerSeries.coeff_mk, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, revMatrix]
      have hi := i.2
      have hk := k.2
      by_cases hsum : i.1 + k.1 + 1 = d
      · have heq : (1 + i.1) + (1 + k.1) = d + 1 := by omega
        rw [heq, Nat.mod_self, if_pos rfl, Nat.div_self (by omega), pow_one, if_pos hsum]
      · have hpos : 0 < (1 + i.1) + (1 + k.1) := by omega
        have hlt2 : (1 + i.1) + (1 + k.1) < 2 * (d + 1) := by omega
        have hne_d1 : (1 + i.1) + (1 + k.1) ≠ d + 1 := by omega
        have hmod_ne : ((1 + i.1) + (1 + k.1)) % (d + 1) ≠ 0 := by
          intro hm0
          rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨q, hq⟩
          have hq_not0 : q ≠ 0 := by intro h0; simp [h0] at hq
          have hq_lt2 : q < 2 := by nlinarith
          have hq1 : q = 1 := by omega
          subst hq1
          omega
        rw [if_neg hmod_ne, if_neg hsum, neg_zero]
  have hdet_L : (Matrix.of fun i k : Fin (d + 1) => PowerSeries.coeff (i.1 + k.1) A0).det =
      (-1 : ℤ) ^ d * (revMatrix ℤ d).det := by
    rw [← Matrix.det_submatrix_equiv_self e0, hML, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, Matrix.det_neg, Fintype.card_fin]
  rw [hMR, hdet_L, Int.cast_id] at hpeel
  -- 两边同乘 (revMatrix ℤ d).det（利用其平方为 1）消去非零因子
  have hsq := det_revMatrix_mul_self ℤ d
  calc
    peelSignInt d = peelSignInt d * ((revMatrix ℤ d).det * (revMatrix ℤ d).det) := by
        rw [hsq, mul_one]
    _ = (peelSignInt d * (revMatrix ℤ d).det) * (revMatrix ℤ d).det := by ring
    _ = ((-1 : ℤ) ^ d * (revMatrix ℤ d).det) * (revMatrix ℤ d).det := by rw [← hpeel]
    _ = (-1 : ℤ) ^ d * ((revMatrix ℤ d).det * (revMatrix ℤ d).det) := by ring
    _ = (-1 : ℤ) ^ d := by rw [hsq, mul_one]

/-- **引理 1.4(2)（通用倒数幂级数的降维剥壳 Hankel 拉链恒等式）**：
对任意交换环 `R` 上满足常数项为 `1` 且 `A * B = 1` 的 `A, B : PowerSeries R` 及一切 `d : ℕ`，有
`det (fun i k : Fin (d + 1) => coeff (i + k) A) = (-1) ^ d * det (fun i k : Fin d => coeff (i + k + 2) B)`。 -/
theorem det_hankel_shift_zero_eq_shift_two {R : Type*} [CommRing R] (A B : PowerSeries R)
    (hA0 : PowerSeries.coeff 0 A = 1) (hB0 : PowerSeries.coeff 0 B = 1)
    (hAB : A * B = 1) (d : ℕ) :
    (Matrix.of fun i k : Fin (d + 1) => PowerSeries.coeff (i.1 + k.1) A).det =
      (-1 : R) ^ d *
        (Matrix.of fun i k : Fin d => PowerSeries.coeff (i.1 + k.1 + 2) B).det := by
  rw [det_hankel_peel_with_sign A B hA0 hB0 hAB d, peelSignInt_eq_neg_one_pow]
  push_cast
  rfl

end ReciprocalHankelZipper

/- ## 2. 双曲 Lambert 形式幂级数三项递推与偶伯努利分解（引理 1.5） -/

/-- 指数归一化偶伯努利系数：`c n = B_{2n} / (2n)!`。 -/
def bernoulliEvenCoeff (n : ℕ) : ℚ :=
  bernoulli (2 * n) / ((2 * n).factorial : ℚ)

@[simp]
theorem bernoulliEvenCoeff_zero : bernoulliEvenCoeff 0 = 1 := by
  simp [bernoulliEvenCoeff]

/-- 偶伯努利系数生成函数 `∑_{n≥0} (B_{2n} / (2n)!) u^n`。 -/
noncomputable def evenBernoulliPS : PowerSeries ℚ :=
  PowerSeries.mk bernoulliEvenCoeff

/-- Lambert 连分式参数：`q_m = 1 / (4 (2m - 1) (2m + 1))`。 -/
def lambertQ (m : ℕ) : ℚ :=
  1 / (4 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 1))

/-- 奇数阶乘升幂积：`∏_{j=0}^{n-1} (2m + 2j + 1) = ∏_{j=1}^n (2m + 2j - 1)`。 -/
def lambertOddProd (m n : ℕ) : ℚ :=
  ∏ j ∈ Finset.range n, (2 * (m : ℚ) + 2 * (j : ℚ) + 1)

theorem lambertOddProd_pos (m n : ℕ) : 0 < lambertOddProd m n := by
  unfold lambertOddProd
  apply Finset.prod_pos
  intro j _
  positivity

theorem lambertOddProd_ne_zero (m n : ℕ) : lambertOddProd m n ≠ 0 :=
  ne_of_gt (lambertOddProd_pos m n)

theorem lambertOddProd_succ_left (m n : ℕ) :
    lambertOddProd m (n + 1) = (2 * (m : ℚ) + 1) * lambertOddProd (m + 1) n := by
  unfold lambertOddProd
  rw [Finset.prod_range_succ']
  push_cast
  have hprod : (∏ k ∈ Finset.range n, (2 * (m : ℚ) + 2 * ((k : ℚ) + 1) + 1)) =
      ∏ k ∈ Finset.range n, (2 * ((m : ℚ) + 1) + 2 * (k : ℚ) + 1) := by
    apply Finset.prod_congr rfl
    intro k _
    ring
  rw [hprod]
  ring

theorem lambertOddProd_succ_right (m n : ℕ) :
    lambertOddProd m (n + 1) =
      lambertOddProd m n * (2 * (m : ℚ) + 2 * (n : ℚ) + 1) := by
  unfold lambertOddProd
  rw [Finset.prod_range_succ]

/-- 双曲形式幂级数族 `A_m(u) = ∑_{n≥0} u^n / (8^n n! ∏_{j=1}^n (2m + 2j - 1))`。 -/
noncomputable def lambertA (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => 1 / (8 ^ n * (n.factorial : ℚ) * lambertOddProd m n)

@[simp]
theorem constantCoeff_lambertA (m : ℕ) :
    PowerSeries.constantCoeff (lambertA m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [lambertA, lambertOddProd]

theorem coeff_zero_lambertA (m : ℕ) :
    PowerSeries.coeff 0 (lambertA m) = 1 := by
  simp [lambertA, lambertOddProd]

/-- **引理 1.5(1)（双曲幂级数族三项递推，无减法偏移版）**：
对一切 `m : ℕ`，`A_m(u) - A_{m+1}(u) = q_{m+1} * u * A_{m+2}(u)`。 -/
theorem lambertA_sub_succ (m : ℕ) :
    lambertA m - lambertA (m + 1) =
      PowerSeries.C (lambertQ (m + 1)) * PowerSeries.X * lambertA (m + 2) := by
  ext n
  cases n with
  | zero =>
      simp [lambertA, lambertOddProd]
  | succ n =>
      rw [map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp only [lambertA, PowerSeries.coeff_mk, lambertQ]
      have hP1 := lambertOddProd_succ_left m n
      have hP2 := lambertOddProd_succ_right (m + 1) n
      have hP3 := lambertOddProd_succ_left (m + 1) n
      have hM_ne : lambertOddProd (m + 1) n ≠ 0 := lambertOddProd_ne_zero (m + 1) n
      have hP2_ne : lambertOddProd (m + 2) n ≠ 0 := lambertOddProd_ne_zero (m + 2) n
      have hfac_ne : (n.factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
      have h8_ne : (8 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hm1_ne : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
      have hm3_ne : 2 * (m : ℚ) + 3 ≠ 0 := by positivity
      have hmn_ne : 2 * ((m + 1 : ℕ) : ℚ) + 2 * (n : ℚ) + 1 ≠ 0 := by positivity
      rw [hP1, hP2, Nat.factorial_succ, pow_succ]
      push_cast at hP2 hP3 ⊢
      have hrel : lambertOddProd (m + 1) n * (2 * ((m : ℚ) + 1) + 2 * (n : ℚ) + 1) =
          (2 * ((m : ℚ) + 1) + 1) * lambertOddProd (m + 2) n := by
        have h23 : lambertOddProd (m + 1) n * (2 * ((m + 1 : ℕ) : ℚ) + 2 * (n : ℚ) + 1) =
            (2 * ((m + 1 : ℕ) : ℚ) + 1) * lambertOddProd (m + 2) n := by
          rw [← lambertOddProd_succ_right (m + 1) n, lambertOddProd_succ_left (m + 1) n]
        push_cast at h23
        exact h23
      have hm3_ne' : 2 * ((m : ℚ) + 1) + 1 ≠ 0 := by linarith
      have hmn_ne' : 2 * ((m : ℚ) + 1) + 2 * (n : ℚ) + 1 ≠ 0 := by positivity
      have hsub1 : 2 * ((m : ℚ) + 1) - 1 = 2 * (m : ℚ) + 1 := by ring
      rw [hsub1]
      field_simp [hM_ne, hP2_ne, hfac_ne, hn1_ne, h8_ne, hm1_ne, hm3_ne', hmn_ne']
      calc
        (2 * ((m : ℚ) + 1 + (n : ℚ)) + 1 - (2 * (m : ℚ) + 1)) *
            4 * (2 * ((m : ℚ) + 1) + 1) * lambertOddProd (m + 2) n
            = (2 * ((m : ℚ) + 1 + (n : ℚ)) + 1 - (2 * (m : ℚ) + 1)) *
                4 * ((2 * ((m : ℚ) + 1) + 1) * lambertOddProd (m + 2) n) := by ring
        _ = (2 * ((m : ℚ) + 1 + (n : ℚ)) + 1 - (2 * (m : ℚ) + 1)) *
                4 * (lambertOddProd (m + 1) n * (2 * ((m : ℚ) + 1) + 2 * (n : ℚ) + 1)) := by
              rw [← hrel]
        _ = _ := by ring

/-- **引理 1.5(1')（与笔记完全对应的 `m ≥ 1` 签名版）**：`A_{m-1} - A_m = q_m u A_{m+1}`。 -/
theorem lambertA_sub_of_pos {m : ℕ} (hm : 1 ≤ m) :
    lambertA (m - 1) - lambertA m =
      PowerSeries.C (lambertQ m) * PowerSeries.X * lambertA (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using lambertA_sub_succ k

theorem eight_pow_mul_fac_mul_oddProd_zero (n : ℕ) :
    (8 : ℚ) ^ n * (n.factorial : ℚ) * lambertOddProd 0 n =
      (4 : ℚ) ^ n * ((2 * n).factorial : ℚ) := by
  induction n with
  | zero => simp [lambertOddProd]
  | succ n ih =>
      rw [lambertOddProd_succ_right, pow_succ, Nat.factorial_succ]
      have h2n : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [h2n, Nat.factorial_succ, Nat.factorial_succ, pow_succ (4 : ℚ) n]
      push_cast
      calc
        (8 : ℚ) ^ n * 8 * (((n : ℚ) + 1) * (n.factorial : ℚ)) *
            (lambertOddProd 0 n * (2 * 0 + 2 * (n : ℚ) + 1))
            = ((8 : ℚ) ^ n * (n.factorial : ℚ) * lambertOddProd 0 n) *
                (8 * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1)) := by ring
        _ = ((4 : ℚ) ^ n * ((2 * n).factorial : ℚ)) *
                (8 * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1)) := by rw [ih]
        _ = (4 : ℚ) ^ n * 4 *
            (((2 * (n : ℚ) + 1 + 1) * ((2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ)))) := by
            ring

theorem eight_pow_mul_fac_mul_oddProd_one (n : ℕ) :
    (8 : ℚ) ^ n * (n.factorial : ℚ) * lambertOddProd 1 n =
      (4 : ℚ) ^ n * ((2 * n + 1).factorial : ℚ) := by
  induction n with
  | zero => simp [lambertOddProd]
  | succ n ih =>
      rw [lambertOddProd_succ_right, pow_succ, Nat.factorial_succ]
      have h2n1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
      rw [h2n1, Nat.factorial_succ, Nat.factorial_succ, pow_succ (4 : ℚ) n]
      push_cast
      calc
        (8 : ℚ) ^ n * 8 * (((n : ℚ) + 1) * (n.factorial : ℚ)) *
            (lambertOddProd 1 n * (2 * 1 + 2 * (n : ℚ) + 1))
            = ((8 : ℚ) ^ n * (n.factorial : ℚ) * lambertOddProd 1 n) *
                (8 * ((n : ℚ) + 1) * (2 * (n : ℚ) + 3)) := by ring
        _ = ((4 : ℚ) ^ n * ((2 * n + 1).factorial : ℚ)) *
                (8 * ((n : ℚ) + 1) * (2 * (n : ℚ) + 3)) := by rw [ih]
        _ = (4 : ℚ) ^ n * 4 *
            (((2 * (n : ℚ) + 2 + 1) *
              ((2 * (n : ℚ) + 1 + 1) * ((2 * n + 1).factorial : ℚ)))) := by
            ring

/-- 将形式幂级数 `f(u)` 偶次嵌入为 `f(t^2)`。 -/
noncomputable def embedEvenPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if Even k then PowerSeries.coeff (k / 2) f else 0

theorem coeff_two_mul_embedEvenPS_mul (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (2 * n) (embedEvenPS f * embedEvenPS g) =
      PowerSeries.coeff n (f * g) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hvanish : ∀ k ∈ Finset.range (2 * n + 1), ¬ Even k →
      PowerSeries.coeff k (embedEvenPS f) *
        PowerSeries.coeff (2 * n - k) (embedEvenPS g) = 0 := by
    intro k _ hnot
    simp [embedEvenPS, hnot]
  rw [← Finset.sum_filter_of_ne (p := Even)
    (fun k hk hne => by by_contra hnot; exact hne (hvanish k hk hnot))]
  refine Finset.sum_nbij' (fun k => k / 2) (fun j => 2 * j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    rcases hk.2 with ⟨r, hr⟩
    omega
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
    exact ⟨by omega, ⟨j, by ring⟩⟩
  · intro k hk
    simp only [Finset.mem_filter] at hk
    rcases hk.2 with ⟨r, hr⟩
    omega
  · intro j _
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hk_lt, heven⟩
    have heven_sub : Even (2 * n - k) := by
      rcases heven with ⟨r, hr⟩
      exact ⟨n - r, by omega⟩
    have hdiv_sub : (2 * n - k) / 2 = n - k / 2 := by
      rcases heven with ⟨r, hr⟩
      omega
    simp [embedEvenPS, heven, heven_sub, hdiv_sub]

/-- **引理 1.5(2)（偶伯努利生成函数的双曲 Lambert 分解）**：`lambertA 1 * evenBernoulliPS = lambertA 0`。 -/
theorem lambertA_one_mul_evenBernoulliPS :
    lambertA 1 * evenBernoulliPS = lambertA 0 := by
  let Ep : PowerSeries ℚ := PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)
  let Em : PowerSeries ℚ := PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)
  let G : PowerSeries ℚ := bernoulliPowerSeries ℚ + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X
  -- 1. 核对 G = embedEvenPS evenBernoulliPS
  have hG_eq : G = embedEvenPS evenBernoulliPS := by
    ext k
    simp only [G, embedEvenPS, evenBernoulliPS, bernoulliPowerSeries,
      map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply]
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | hodd
    · have hk_ne1 : n + n ≠ 1 := by omega
      have hdiv : (n + n) / 2 = n := by omega
      have h2n : n + n = 2 * n := by ring
      rw [if_neg hk_ne1, mul_zero, add_zero, if_pos ⟨n, rfl⟩, hdiv, h2n]
      rfl
    · rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
      by_cases hk1 : k = 1
      · subst hk1
        norm_num [bernoulli_one]
      · have hgt1 : 1 < k := by
          rcases hodd with ⟨n, rfl⟩
          omega
        rw [if_neg hk1, mul_zero, add_zero, bernoulli_eq_zero_of_odd hodd hgt1, zero_div]
  -- 2. 核对 X * embedEvenPS (lambertA 1) = Ep - Em 以及 embedEvenPS (lambertA 0) = 1/2 * (Ep + Em)
  have hhalf_even : ∀ r : ℕ, (1 / 2 : ℚ) ^ (2 * r) = 1 / (4 : ℚ) ^ r := by
    intro r
    rw [pow_mul]
    have hsq : (1 / 2 : ℚ) ^ 2 = (4 : ℚ)⁻¹ := by norm_num
    rw [hsq, inv_pow, one_div]
  have hhalf_odd : ∀ r : ℕ, (1 / 2 : ℚ) ^ (2 * r + 1) = 1 / (2 * (4 : ℚ) ^ r) := by
    intro r
    rw [pow_succ, hhalf_even r]
    ring
  have hnhalf_even : ∀ r : ℕ, (-1 / 2 : ℚ) ^ (2 * r) = (1 / 2 : ℚ) ^ (2 * r) := by
    intro r
    rw [pow_mul, pow_mul]
    norm_num
  have hnhalf_odd : ∀ r : ℕ, (-1 / 2 : ℚ) ^ (2 * r + 1) = -((1 / 2 : ℚ) ^ (2 * r + 1)) := by
    intro r
    rw [pow_succ, pow_succ, hnhalf_even r]
    ring
  have hA1_eq : PowerSeries.X * embedEvenPS (lambertA 1) = Ep - Em := by
    ext k
    cases k with
    | zero =>
        simp only [PowerSeries.coeff_zero_X_mul, map_sub, Ep, Em, PowerSeries.coeff_rescale,
          pow_zero, one_mul, sub_self]
    | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, map_sub]
        simp only [embedEvenPS, lambertA, Ep, Em, PowerSeries.coeff_rescale,
          PowerSeries.coeff_exp, PowerSeries.coeff_mk, Algebra.algebraMap_self,
          RingHom.id_apply]
        rcases Nat.even_or_odd k with ⟨n, rfl⟩ | hodd
        · have hdiv : (n + n) / 2 = n := by omega
          have h2n1 : n + n + 1 = 2 * n + 1 := by omega
          rw [if_pos ⟨n, rfl⟩, hdiv, h2n1, eight_pow_mul_fac_mul_oddProd_one n,
            hnhalf_odd n, hhalf_odd n]
          have hf_ne : ((2 * n + 1).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have h4_ne : (4 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
          field_simp [hf_ne, h4_ne]
          ring
        · rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
          rcases hodd with ⟨n, rfl⟩
          have hev : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
          rw [hev, hnhalf_even (n + 1), sub_self]
  have hA0_eq : embedEvenPS (lambertA 0) = PowerSeries.C (1 / 2 : ℚ) * (Ep + Em) := by
    ext k
    rw [PowerSeries.coeff_C_mul, map_add]
    simp only [embedEvenPS, lambertA, Ep, Em, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, PowerSeries.coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply]
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | hodd
    · have hdiv : (n + n) / 2 = n := by omega
      have h2n : n + n = 2 * n := by ring
      rw [if_pos ⟨n, rfl⟩, hdiv, h2n, eight_pow_mul_fac_mul_oddProd_zero n,
        hnhalf_even n, hhalf_even n]
      have hf_ne : ((2 * n).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h4_ne : (4 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [hf_ne, h4_ne]
      ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
      rcases hodd with ⟨n, rfl⟩
      rw [hnhalf_odd n]
      ring
  -- 3. 利用指数加法定理 Ep * Ep = exp ℚ 与 Ep * Em = 1 完成纯代数消去
  have hEp_sq : Ep * Ep = PowerSeries.exp ℚ := by
    dsimp [Ep]
    rw [PowerSeries.exp_mul_exp_eq_exp_add]
    norm_num
  have hEp_Em : Ep * Em = 1 := by
    dsimp [Ep, Em]
    rw [PowerSeries.exp_mul_exp_eq_exp_add]
    norm_num
  have hG_exp : G * (PowerSeries.exp ℚ - 1) =
      PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * (PowerSeries.exp ℚ + 1) := by
    dsimp [G]
    rw [add_mul, bernoulliPowerSeries_mul_exp_sub_one ℚ]
    ext k
    simp only [map_add, mul_add, mul_sub, mul_one, map_sub, PowerSeries.coeff_C_mul]
    ring
  have hmain_even : PowerSeries.X * (embedEvenPS (lambertA 1) * embedEvenPS evenBernoulliPS) =
      PowerSeries.X * embedEvenPS (lambertA 0) := by
    calc
      PowerSeries.X * (embedEvenPS (lambertA 1) * embedEvenPS evenBernoulliPS)
          = G * (PowerSeries.X * embedEvenPS (lambertA 1)) := by
            rw [← hG_eq]
            ring
      _ = G * (Ep - Em) := by rw [hA1_eq]
      _ = G * ((PowerSeries.exp ℚ - 1) * Em) := by
            have hexp_diff : (PowerSeries.exp ℚ - 1) * Em = Ep - Em := by
              rw [ ← hEp_sq, sub_mul, mul_assoc, hEp_Em, mul_one, one_mul]
            rw [hexp_diff]
      _ = (G * (PowerSeries.exp ℚ - 1)) * Em := by ring
      _ = (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * (PowerSeries.exp ℚ + 1)) * Em := by
            rw [hG_exp]
      _ = PowerSeries.X * (PowerSeries.C (1 / 2 : ℚ) * ((PowerSeries.exp ℚ + 1) * Em)) := by
            ring
      _ = PowerSeries.X * (PowerSeries.C (1 / 2 : ℚ) * (Ep + Em)) := by
            have hexp_sum : (PowerSeries.exp ℚ + 1) * Em = Ep + Em := by
              rw [← hEp_sq, add_mul, mul_assoc, hEp_Em, mul_one, one_mul]
            rw [hexp_sum]
      _ = PowerSeries.X * embedEvenPS (lambertA 0) := by rw [← hA0_eq]
  -- 4. 提取第 2n + 1 项系数即得原幂级数恒等式
  ext n
  have hc := congrArg (PowerSeries.coeff (2 * n + 1)) hmain_even
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
    coeff_two_mul_embedEvenPS_mul] at hc
  simpa [embedEvenPS] using hc

/- ## 3. 指数归一化伯努利 Hankel 行列式的超阶乘闭合公式与素因子界（定理 1.6(1)） -/

/-- 归一化 Lambert 比值幂级数 `U_m(u) = A_{m+2}(u) / A_{m+1}(u)`（常数项恒为 `1`）。 -/
noncomputable def lambertRatioU (m : ℕ) : PowerSeries ℚ :=
  lambertA (m + 2) * PowerSeries.invOfUnit (lambertA (m + 1)) 1

theorem coeff_zero_lambertRatioU (m : ℕ) :
    PowerSeries.coeff 0 (lambertRatioU m) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  simp [lambertRatioU]

/-- `c_{r+1}` 与 `U_0` 系数的精确连接：`bernoulliEvenCoeff (r + 1) = (1 / 12) * coeff r (U_0)`。 -/
theorem bernoulliEvenCoeff_succ_eq (r : ℕ) :
    bernoulliEvenCoeff (r + 1) = (1 / 12 : ℚ) * PowerSeries.coeff r (lambertRatioU 0) := by
  have hinv := PowerSeries.mul_invOfUnit (lambertA 1) 1 (by simp)
  have hG : evenBernoulliPS = lambertA 0 * PowerSeries.invOfUnit (lambertA 1) 1 := by
    calc
      evenBernoulliPS = evenBernoulliPS * (lambertA 1 * PowerSeries.invOfUnit (lambertA 1) 1) := by
          rw [hinv, mul_one]
      _ = (lambertA 1 * evenBernoulliPS) * PowerSeries.invOfUnit (lambertA 1) 1 := by ring
      _ = lambertA 0 * PowerSeries.invOfUnit (lambertA 1) 1 := by
          rw [lambertA_one_mul_evenBernoulliPS]
  have hdiff : evenBernoulliPS - 1 =
      PowerSeries.C (lambertQ 1) * PowerSeries.X * lambertRatioU 0 := by
    calc
      evenBernoulliPS - 1
          = (lambertA 0 - lambertA 1) * PowerSeries.invOfUnit (lambertA 1) 1 := by
            rw [sub_mul, ← hG, hinv]
      _ = (PowerSeries.C (lambertQ 1) * PowerSeries.X * lambertA 2) *
            PowerSeries.invOfUnit (lambertA 1) 1 := by
            rw [lambertA_sub_succ 0]
      _ = PowerSeries.C (lambertQ 1) * PowerSeries.X * lambertRatioU 0 := by
            dsimp [lambertRatioU]
            ring
  have hc := congrArg (PowerSeries.coeff (r + 1)) hdiff
  rw [map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero r), sub_zero,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at hc
  have hq1 : lambertQ 1 = (1 / 12 : ℚ) := by norm_num [lambertQ]
  rw [hq1] at hc
  simpa [evenBernoulliPS] using hc

/-- 连分式倒数拉链关系：`U_m * (1 + q_{m+2} * X * U_{m+1}) = 1`。 -/
theorem lambertRatioU_mul_partner_eq_one (m : ℕ) :
    lambertRatioU m *
      (1 + PowerSeries.C (lambertQ (m + 2)) * PowerSeries.X * lambertRatioU (m + 1)) = 1 := by
  have hinv1 := PowerSeries.invOfUnit_mul (lambertA (m + 1)) 1 (by simp)
  have hinv2 := PowerSeries.mul_invOfUnit (lambertA (m + 2)) 1 (by simp)
  have hrec : lambertA (m + 2) +
      PowerSeries.C (lambertQ (m + 2)) * PowerSeries.X * lambertA (m + 3) =
      lambertA (m + 1) := by
    have h := lambertA_sub_succ (m + 1)
    calc
      lambertA (m + 2) + PowerSeries.C (lambertQ (m + 2)) * PowerSeries.X * lambertA (m + 3)
          = lambertA (m + 2) + (lambertA (m + 1) - lambertA (m + 2)) := by rw [← h]
      _ = lambertA (m + 1) := by ring
  calc
    lambertRatioU m *
        (1 + PowerSeries.C (lambertQ (m + 2)) * PowerSeries.X * lambertRatioU (m + 1))
        = PowerSeries.invOfUnit (lambertA (m + 1)) 1 *
            (lambertA (m + 2) + PowerSeries.C (lambertQ (m + 2)) * PowerSeries.X *
              lambertA (m + 3) *
              (lambertA (m + 2) * PowerSeries.invOfUnit (lambertA (m + 2)) 1)) := by
          dsimp [lambertRatioU]
          ring
    _ = PowerSeries.invOfUnit (lambertA (m + 1)) 1 * lambertA (m + 1) := by
          rw [hinv2, mul_one, hrec]
    _ = 1 := hinv1

/-- 形式幂级数的 `0`-阶与 `1`-阶移位 Hankel 行列式缩写。 -/
noncomputable def hankelDet0 (d : ℕ) (f : PowerSeries ℚ) : ℚ :=
  (Matrix.of fun i j : Fin d => PowerSeries.coeff (i.1 + j.1) f).det

noncomputable def hankelDet1 (d : ℕ) (f : PowerSeries ℚ) : ℚ :=
  (Matrix.of fun i j : Fin d => PowerSeries.coeff (i.1 + j.1 + 1) f).det

/-- 拉链递推第一式：`H_d^(1)(U_m) = (-1)^d * q_{m+2}^d * H_d^(0)(U_{m+1})`。 -/
theorem hankelDet1_lambertRatioU (d m : ℕ) :
    hankelDet1 d (lambertRatioU m) =
      (-1 : ℚ) ^ d * (lambertQ (m + 2)) ^ d * hankelDet0 d (lambertRatioU (m + 1)) := by
  let B := 1 + PowerSeries.C (lambertQ (m + 2)) * PowerSeries.X * lambertRatioU (m + 1)
  have hB0 : PowerSeries.coeff 0 B = 1 := by simp [B]
  have h1 := det_hankel_shift_one_eq (lambertRatioU m) B
    (coeff_zero_lambertRatioU m) hB0 (lambertRatioU_mul_partner_eq_one m) d
  have hB_mat : (Matrix.of fun i k : Fin d => PowerSeries.coeff (i.1 + k.1 + 1) B) =
      lambertQ (m + 2) •
        (Matrix.of fun i k : Fin d => PowerSeries.coeff (i.1 + k.1) (lambertRatioU (m + 1))) := by
    ext i k
    simp only [B, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero _), zero_add, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  unfold hankelDet1 hankelDet0
  rw [h1, hB_mat, Matrix.det_smul, Fintype.card_fin]
  ring

/-- 拉链递推第二式：`H_{d+1}^(0)(U_m) = (-1)^d * q_{m+2}^d * H_d^(1)(U_{m+1})`。 -/
theorem hankelDet0_succ_lambertRatioU (d m : ℕ) :
    hankelDet0 (d + 1) (lambertRatioU m) =
      (-1 : ℚ) ^ d * (lambertQ (m + 2)) ^ d * hankelDet1 d (lambertRatioU (m + 1)) := by
  let B := 1 + PowerSeries.C (lambertQ (m + 2)) * PowerSeries.X * lambertRatioU (m + 1)
  have hB0 : PowerSeries.coeff 0 B = 1 := by simp [B]
  have h2 := det_hankel_shift_zero_eq_shift_two (lambertRatioU m) B
    (coeff_zero_lambertRatioU m) hB0 (lambertRatioU_mul_partner_eq_one m) d
  have hB_mat : (Matrix.of fun i k : Fin d => PowerSeries.coeff (i.1 + k.1 + 2) B) =
      lambertQ (m + 2) •
        (Matrix.of fun i k : Fin d =>
          PowerSeries.coeff (i.1 + k.1 + 1) (lambertRatioU (m + 1))) := by
    ext i k
    have hrew : i.1 + k.1 + 2 = (i.1 + k.1 + 1) + 1 := by omega
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hrew]
    simp only [B, map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero _), zero_add,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  unfold hankelDet0 hankelDet1
  rw [h2, hB_mat, Matrix.det_smul, Fintype.card_fin]
  ring

/-- 双步合并降维递推：`H_{d+1}^(0)(U_m) = (q_{m+2} * q_{m+3})^d * H_d^(0)(U_{m+2})`。 -/
theorem hankelDet0_step_two (d m : ℕ) :
    hankelDet0 (d + 1) (lambertRatioU m) =
      (lambertQ (m + 2) * lambertQ (m + 3)) ^ d * hankelDet0 d (lambertRatioU (m + 2)) := by
  rw [hankelDet0_succ_lambertRatioU, hankelDet1_lambertRatioU]
  have hsign : (-1 : ℚ) ^ d * (-1 : ℚ) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℚ) ^ d * lambertQ (m + 2) ^ d *
        ((-1 : ℚ) ^ d * lambertQ (m + 1 + 2) ^ d * hankelDet0 d (lambertRatioU (m + 1 + 1)))
        = ((-1 : ℚ) ^ d * (-1 : ℚ) ^ d) *
            ((lambertQ (m + 2) * lambertQ (m + 3)) ^ d *
              hankelDet0 d (lambertRatioU (m + 2))) := by
          rw [mul_pow]
          ring
    _ = (lambertQ (m + 2) * lambertQ (m + 3)) ^ d * hankelDet0 d (lambertRatioU (m + 2)) := by
          rw [hsign, one_mul]

/-- 任意偏移 `m` 下 `H_d^(0)(U_m)` 的精确闭合乘积公式。 -/
theorem hankelDet0_lambertRatioU_closed :
    ∀ (d m : ℕ), hankelDet0 d (lambertRatioU m) =
      ∏ k ∈ Finset.Ico 1 d,
        (lambertQ (m + 2 * k) * lambertQ (m + 2 * k + 1)) ^ (d - k)
  | 0, _ => by
      simp [hankelDet0]
  | d + 1, m => by
      rw [hankelDet0_step_two d m, hankelDet0_lambertRatioU_closed d (m + 2)]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have hsplit : Finset.Ico 1 (d + 1) = insert 1 (Finset.Ico 2 (d + 1)) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hsplit, Finset.prod_insert (by simp)]
        simp only [Nat.add_sub_cancel_right, mul_one]
        congr 1
        refine Finset.prod_nbij' (fun k => k + 1) (fun r => r - 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
        · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; omega
        · intro r hr; rw [Finset.mem_Ico] at hr; omega
        · intro k hk
          rw [Finset.mem_Ico] at hk
          have h1 : m + 2 + 2 * k = m + 2 * (k + 1) := by omega
          have h3 : d - k = d + 1 - (k + 1) := by omega
          rw [h1, h3]

/-- 相邻偏移比值恒等式：`q_{m+2}^d * H_d^(0)(U_{m+1}) = H_d^(0)(U_m) * ∏_{k=1}^d q_{m+2k}`。 -/
theorem hankelDet0_shift_ratio :
    ∀ (d m : ℕ), (lambertQ (m + 2)) ^ d * hankelDet0 d (lambertRatioU (m + 1)) =
      hankelDet0 d (lambertRatioU m) * ∏ k ∈ Finset.Ico 1 (d + 1), lambertQ (m + 2 * k)
  | 0, _ => by simp [hankelDet0]
  | d + 1, m => by
      rw [hankelDet0_step_two d (m + 1), hankelDet0_step_two d m]
      have ih := hankelDet0_shift_ratio d (m + 2)
      have hsplit : Finset.Ico 1 (d + 2) = insert 1 (Finset.Ico 2 (d + 2)) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit, Finset.prod_insert (by simp)]
      have hshift_prod : (∏ k ∈ Finset.Ico 2 (d + 2), lambertQ (m + 2 * k)) =
          ∏ k ∈ Finset.Ico 1 (d + 1), lambertQ (m + 2 + 2 * k) := by
        refine Finset.prod_nbij' (fun r => r - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
        · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
        · intro r hr; rw [Finset.mem_Ico] at hr; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; omega
        · intro r hr
          rw [Finset.mem_Ico] at hr
          have heq : m + 2 * r = m + 2 + 2 * (r - 1) := by omega
          rw [heq]
      rw [hshift_prod]
      calc
        lambertQ (m + 2) ^ (d + 1) *
            ((lambertQ (m + 1 + 2) * lambertQ (m + 1 + 3)) ^ d *
              hankelDet0 d (lambertRatioU (m + 1 + 2)))
            = lambertQ (m + 2) * (lambertQ (m + 2) * lambertQ (m + 3)) ^ d *
                (lambertQ (m + 2 + 2) ^ d * hankelDet0 d (lambertRatioU (m + 2 + 1))) := by
              rw [pow_succ, mul_pow]
              ring
        _ = lambertQ (m + 2) * (lambertQ (m + 2) * lambertQ (m + 3)) ^ d *
                (hankelDet0 d (lambertRatioU (m + 2)) *
                  ∏ k ∈ Finset.Ico 1 (d + 1), lambertQ (m + 2 + 2 * k)) := by
              rw [ih]
        _ = (lambertQ (m + 2) * lambertQ (m + 3)) ^ d * hankelDet0 d (lambertRatioU (m + 2)) *
              (lambertQ (m + 2 * 1) * ∏ k ∈ Finset.Ico 1 (d + 1), lambertQ (m + 2 + 2 * k)) := by
              ring

/-- **定理 1.6(1) 式 (1.9)（`s = 1` 指数归一化伯努利 Hankel 行列式超阶乘闭合公式）**：
对一切 `d : ℕ`，有
`det (fun i j : Fin d => c (i + j + 1)) = (1 / 12 ^ d) * ∏ k ∈ Ico 1 d, (1 / (16 * (4k - 1) * (4k + 1)^2 * (4k + 3))) ^ (d - k)`。 -/
theorem det_bernoulliEvenCoeff_shift_one (d : ℕ) :
    (Matrix.of fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 1)).det =
      (1 / (12 : ℚ) ^ d) *
        ∏ k ∈ Finset.Ico 1 d,
          (1 / (16 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) ^ 2 * (4 * (k : ℚ) + 3))) ^
            (d - k) := by
  have hmat : (Matrix.of fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 1)) =
      (1 / 12 : ℚ) •
        (Matrix.of fun i j : Fin d => PowerSeries.coeff (i.1 + j.1) (lambertRatioU 0)) := by
    ext i j
    simp [bernoulliEvenCoeff_succ_eq]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  change (1 / 12 : ℚ) ^ d * hankelDet0 d (lambertRatioU 0) = _
  rw [hankelDet0_lambertRatioU_closed d 0, _root_.one_div_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  congr 1
  simp only [lambertQ, zero_add]
  rw [one_div_mul_one_div]
  congr 1
  push_cast
  ring

/-- **定理 1.6(1) 式 (1.10)（`s = 2` 指数归一化伯努利 Hankel 行列式超阶乘闭合公式）**：
对一切 `d : ℕ`，有
`det (fun i j : Fin d => c (i + j + 2)) = (-1)^d * det (fun i j : Fin d => c (i + j + 1)) * ∏ k ∈ Ico 1 (d + 1), (1 / (4 * (4k - 1) * (4k + 1)))`。 -/
theorem det_bernoulliEvenCoeff_shift_two (d : ℕ) :
    (Matrix.of fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 2)).det =
      (-1 : ℚ) ^ d *
        (Matrix.of fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 1)).det *
        ∏ k ∈ Finset.Ico 1 (d + 1),
          (1 / (4 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1))) := by
  have hmat2 : (Matrix.of fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 2)) =
      (1 / 12 : ℚ) •
        (Matrix.of fun i j : Fin d => PowerSeries.coeff (i.1 + j.1 + 1) (lambertRatioU 0)) := by
    ext i j
    have hrew : i.1 + j.1 + 2 = (i.1 + j.1 + 1) + 1 := by omega
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hrew, bernoulliEvenCoeff_succ_eq]
  have hmat1 : (Matrix.of fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 1)) =
      (1 / 12 : ℚ) •
        (Matrix.of fun i j : Fin d => PowerSeries.coeff (i.1 + j.1) (lambertRatioU 0)) := by
    ext i j
    simp [bernoulliEvenCoeff_succ_eq]
  rw [hmat2, hmat1, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin]
  change (1 / 12 : ℚ) ^ d * hankelDet1 d (lambertRatioU 0) =
    (-1 : ℚ) ^ d * ((1 / 12 : ℚ) ^ d * hankelDet0 d (lambertRatioU 0)) * _
  rw [hankelDet1_lambertRatioU d 0]
  have hratio := hankelDet0_shift_ratio d 0
  have hprod_eq : (∏ k ∈ Finset.Ico 1 (d + 1), lambertQ (0 + 2 * k)) =
      ∏ k ∈ Finset.Ico 1 (d + 1), (1 / (4 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1))) := by
    apply Finset.prod_congr rfl
    intro k _
    simp only [lambertQ, zero_add]
    push_cast
    ring
  calc
    (1 / 12 : ℚ) ^ d * ((-1 : ℚ) ^ d * lambertQ 2 ^ d * hankelDet0 d (lambertRatioU 1))
        = (-1 : ℚ) ^ d * (1 / 12 : ℚ) ^ d *
            (lambertQ (0 + 2) ^ d * hankelDet0 d (lambertRatioU (0 + 1))) := by ring
    _ = (-1 : ℚ) ^ d * (1 / 12 : ℚ) ^ d *
            (hankelDet0 d (lambertRatioU 0) *
              ∏ k ∈ Finset.Ico 1 (d + 1), lambertQ (0 + 2 * k)) := by rw [hratio]
    _ = (-1 : ℚ) ^ d * ((1 / 12 : ℚ) ^ d * hankelDet0 d (lambertRatioU 0)) *
            ∏ k ∈ Finset.Ico 1 (d + 1),
              (1 / (4 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1))) := by
          rw [hprod_eq]
          ring

/-- `s = 1` 指数归一化伯努利 Hankel 行列式倒数的精确正自然数表达式。 -/
def invDetShift1Nat (d : ℕ) : ℕ :=
  12 ^ d * ∏ k ∈ Finset.Ico 1 d,
    (16 * (4 * k - 1) * (4 * k + 1) ^ 2 * (4 * k + 3)) ^ (d - k)

/-- `s = 2` 指数归一化伯努利 Hankel 行列式倒数绝对值的精确正自然数表达式。 -/
def invDetShift2Nat (d : ℕ) : ℕ :=
  invDetShift1Nat d * ∏ k ∈ Finset.Ico 1 (d + 1), (4 * (4 * k - 1) * (4 * k + 1))

theorem invDetShift1Nat_pos (d : ℕ) : 0 < invDetShift1Nat d := by
  unfold invDetShift1Nat
  apply Nat.mul_pos (Nat.pow_pos (by norm_num))
  apply Finset.prod_pos
  intro k hk
  rw [Finset.mem_Ico] at hk
  apply Nat.pow_pos
  have : 1 ≤ 4 * k - 1 := by omega
  positivity

theorem invDetShift2Nat_pos (d : ℕ) : 0 < invDetShift2Nat d := by
  unfold invDetShift2Nat
  apply Nat.mul_pos (invDetShift1Nat_pos d)
  apply Finset.prod_pos
  intro k hk
  rw [Finset.mem_Ico] at hk
  have : 1 ≤ 4 * k - 1 := by omega
  positivity

/-- `det (c_{i+j+1})` 与正整数 `invDetShift1Nat d` 的精确互逆恒等式。 -/
theorem det_shift_one_mul_invDetShift1Nat (d : ℕ) :
    (Matrix.of fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 1)).det *
      (invDetShift1Nat d : ℚ) = 1 := by
  rw [det_bernoulliEvenCoeff_shift_one]
  unfold invDetShift1Nat
  push_cast
  have hcast_prod :
      (∏ k ∈ Finset.Ico 1 d,
        (16 * (((4 * k - 1 : ℕ) : ℚ)) * (4 * (k : ℚ) + 1) ^ 2 * (4 * (k : ℚ) + 3)) ^ (d - k)) =
      ∏ k ∈ Finset.Ico 1 d,
        (16 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) ^ 2 * (4 * (k : ℚ) + 3)) ^ (d - k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsub : ((4 * k - 1 : ℕ) : ℚ) = 4 * (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [hsub]
  rw [hcast_prod]
  have h12_ne : (12 : ℚ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  calc
    (1 / (12 : ℚ) ^ d *
        ∏ k ∈ Finset.Ico 1 d,
          (1 / (16 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) ^ 2 * (4 * (k : ℚ) + 3))) ^ (d - k)) *
        ((12 : ℚ) ^ d *
          ∏ k ∈ Finset.Ico 1 d,
            (16 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) ^ 2 * (4 * (k : ℚ) + 3)) ^ (d - k))
        = ((1 / (12 : ℚ) ^ d) * (12 : ℚ) ^ d) *
            ((∏ k ∈ Finset.Ico 1 d,
              (1 / (16 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) ^ 2 * (4 * (k : ℚ) + 3))) ^ (d - k)) *
              (∏ k ∈ Finset.Ico 1 d,
                (16 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) ^ 2 * (4 * (k : ℚ) + 3)) ^ (d - k))) := by
          ring
    _ = 1 * 1 := by
          congr 1
          · exact one_div_mul_cancel h12_ne
          · rw [← Finset.prod_mul_distrib]
            apply Finset.prod_eq_one
            intro k hk
            rw [Finset.mem_Ico] at hk
            have hk1 : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr hk.1
            have h4k1 : (0 : ℚ) < 4 * (k : ℚ) - 1 := by linarith
            have hbase_ne :
                (16 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1) ^ 2 * (4 * (k : ℚ) + 3)) ≠ 0 := by
              positivity
            rw [← mul_pow, one_div_mul_cancel hbase_ne, one_pow]
    _ = 1 := mul_one 1

/-- `det (c_{i+j+2})` 与非零整数 `(-1)^d * invDetShift2Nat d` 的精确互逆恒等式。 -/
theorem det_shift_two_mul_invDetShift2Int (d : ℕ) :
    (Matrix.of fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 2)).det *
      (((-1 : ℤ) ^ d * (invDetShift2Nat d : ℤ) : ℤ) : ℚ) = 1 := by
  rw [det_bernoulliEvenCoeff_shift_two]
  unfold invDetShift2Nat
  push_cast
  have hcast_prod :
      (∏ k ∈ Finset.Ico 1 (d + 1), (4 * (((4 * k - 1 : ℕ) : ℚ)) * (4 * (k : ℚ) + 1))) =
        ∏ k ∈ Finset.Ico 1 (d + 1), (4 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1)) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsub : ((4 * k - 1 : ℕ) : ℚ) = 4 * (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [hsub]
  rw [hcast_prod]
  have hsign : (-1 : ℚ) ^ d * (-1 : ℚ) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  have h1 := det_shift_one_mul_invDetShift1Nat d
  calc
    (-1 : ℚ) ^ d * (Matrix.of fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 1)).det *
        (∏ k ∈ Finset.Ico 1 (d + 1), (1 / (4 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1)))) *
        ((-1 : ℚ) ^ d *
          ((invDetShift1Nat d : ℚ) *
            ∏ k ∈ Finset.Ico 1 (d + 1), (4 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1))))
        = ((-1 : ℚ) ^ d * (-1 : ℚ) ^ d) *
            ((Matrix.of fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 1)).det *
              (invDetShift1Nat d : ℚ)) *
            ((∏ k ∈ Finset.Ico 1 (d + 1),
                (1 / (4 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1)))) *
              (∏ k ∈ Finset.Ico 1 (d + 1),
                (4 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1)))) := by
          ring
    _ = 1 * 1 * 1 := by
          rw [hsign, h1]
          congr 1
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_eq_one
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hk1 : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr hk.1
          have h4k1 : (0 : ℚ) < 4 * (k : ℚ) - 1 := by linarith
          have hne : (4 * (4 * (k : ℚ) - 1) * (4 * (k : ℚ) + 1)) ≠ 0 := by positivity
          exact one_div_mul_cancel hne
    _ = 1 := by ring

/-- **素因子上界定理**：`s = 2` 指数归一化伯努利 Hankel 行列式的倒数为非零整数，
且其全部素因子不超过 `max 5 (4 * d + 1)`！ -/
theorem prime_le_max_five_of_dvd_invDetShift2Nat {p d : ℕ} (hp : p.Prime)
    (hdvd : p ∣ invDetShift2Nat d) :
    p ≤ max 5 (4 * d + 1) := by
  have hdvd_prod_iff : ∀ {s : Finset ℕ} {f : ℕ → ℕ},
      p ∣ (∏ x ∈ s, f x) → ∃ x ∈ s, p ∣ f x := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty =>
        intro h1
        exfalso
        exact hp.not_dvd_one h1
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        intro hmul
        rcases hp.dvd_mul.mp hmul with hpa | hps
        · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
        · rcases ih hps with ⟨x, hx, hpx⟩
          exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩
  unfold invDetShift2Nat invDetShift1Nat at hdvd
  rcases hp.dvd_mul.mp hdvd with hdvd1 | hdvd2
  · rcases hp.dvd_mul.mp hdvd1 with hdvd12 | hdvd_p1
    · have hp12 : p ∣ 12 := hp.dvd_of_dvd_pow hdvd12
      have hle12 : p ≤ 12 := Nat.le_of_dvd (by norm_num) hp12
      -- 12 的素因子只能是 2 或 3 ≤ 5
      have hp3 : p ≤ 3 := by
        have : p ∣ 4 * 3 := hp12
        rcases hp.dvd_mul.mp this with h4 | h3
        · have hp2 : p ∣ 2 ^ 2 := h4
          have hpd2 : p ∣ 2 := hp.dvd_of_dvd_pow hp2
          exact le_trans (Nat.le_of_dvd (by norm_num) hpd2) (by norm_num)
        · exact Nat.le_of_dvd (by norm_num) h3
      omega
    · rcases hdvd_prod_iff hdvd_p1 with ⟨k, hk, hpk⟩
      rw [Finset.mem_Ico] at hk
      have hk_base := hp.dvd_of_dvd_pow hpk
      rcases hp.dvd_mul.mp hk_base with hleft | h4k3
      · rcases hp.dvd_mul.mp hleft with hleft2 | h4k1_sq
        · rcases hp.dvd_mul.mp hleft2 with h16 | h4km1
          · have hp2 : p ∣ 2 ^ 4 := h16
            have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hp2)
            omega
          · have : p ≤ 4 * k - 1 := Nat.le_of_dvd (by omega) h4km1
            omega
        · have : p ≤ 4 * k + 1 :=
            Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow h4k1_sq)
          omega
      · have : p ≤ 4 * k + 3 := Nat.le_of_dvd (by omega) h4k3
        omega
  · rcases hdvd_prod_iff hdvd2 with ⟨k, hk, hpk⟩
    rw [Finset.mem_Ico] at hk
    rcases hp.dvd_mul.mp hpk with hleft | h4k1
    · rcases hp.dvd_mul.mp hleft with h4 | h4km1
      · have hp2 : p ∣ 2 ^ 2 := h4
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hp2)
        omega
      · have : p ≤ 4 * k - 1 := Nat.le_of_dvd (by omega) h4km1
        omega
    · have : p ≤ 4 * k + 1 := Nat.le_of_dvd (by omega) h4k1
      omega

/- ## 4. `p`-局部整子环同态与加强版不规则指标连续游程硬禁戒定理（定理 1.7） -/

/-- `ℚ` 中分母不被素数 `p` 整除的有理数构成的局部化子环 `ℤ_{(p)}`。 -/
def localSubring {p : ℕ} (hp : p.Prime) : Subring ℚ where
  carrier := { q : ℚ | IsLocalInt p q }
  mul_mem' hx hy := isLocalInt_mul hp hx hy
  one_mem' := isLocalInt_intCast hp 1
  add_mem' hx hy := isLocalInt_add hp hx hy
  zero_mem' := isLocalInt_intCast hp 0
  neg_mem' hx := isLocalInt_neg hx

/-- 局部整有理数按任意与 `p` 互素分母写为 `a / b` 时，在 `ZMod p` 中的像一致等于 `a * b⁻¹`。 -/
theorem modP_val_eq_of_eq_div {p : ℕ} (hp : p.Prime) {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    letI : Fact p.Prime := ⟨hp⟩
    (q.num : ZMod p) * ((q.den : ZMod p))⁻¹ = (a : ZMod p) * ((b : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hq_int : IsLocalInt p q := isLocalInt_of_eq_div hp hb hq
  have hb_zmod : (b : ZMod p) ≠ 0 :=
    fun h0 => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
  have hden_zmod : (q.den : ZMod p) ≠ 0 :=
    fun h0 => hq_int ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  have hb_rat : (b : ℚ) ≠ 0 := by
    intro h0
    exact hb (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _)
  have hden_rat : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcross_rat : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    exact (div_eq_div_iff hden_rat hb_rat).mp h1
  have hcross_int : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hcross_rat
  have hcross_zmod : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have := congrArg (Int.cast : ℤ → ZMod p) hcross_int
    simpa using this
  field_simp [hb_zmod, hden_zmod]
  rw [hcross_zmod]
  ring

/-- 标准模 `p` 剩余域环同态 `π_p : ℤ_{(p)} →+* ZMod p`。 -/
noncomputable def localModPHom {p : ℕ} (hp : p.Prime) :
    letI : Fact p.Prime := ⟨hp⟩
    localSubring hp →+* ZMod p := by
  letI : Fact p.Prime := ⟨hp⟩
  refine
    { toFun := fun x => (x.1.num : ZMod p) * ((x.1.den : ZMod p))⁻¹
      map_one' := by simp
      map_zero' := by simp
      map_mul' := ?_
      map_add' := ?_ }
  · intro x y
    have hbx : ¬ (p : ℤ) ∣ (x.1.den : ℤ) := by exact_mod_cast x.2
    have hby : ¬ (p : ℤ) ∣ (y.1.den : ℤ) := by exact_mod_cast y.2
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hbxy : ¬ (p : ℤ) ∣ (x.1.den : ℤ) * (y.1.den : ℤ) :=
      fun h => (hp_int.dvd_or_dvd h).elim hbx hby
    have hxy : (x * y).1 = ((x.1.num * y.1.num : ℤ) : ℚ) /
        (((x.1.den : ℤ) * (y.1.den : ℤ) : ℤ) : ℚ) := by
      change x.1 * y.1 = _
      conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
      push_cast
      ring
    have hval := modP_val_eq_of_eq_div hp hbxy hxy
    dsimp at hval
    change ((x * y).1.num : ZMod p) * (((x * y).1.den : ZMod p))⁻¹ = _ at hval ⊢
    rw [hval]
    push_cast
    rw [_root_.mul_inv_rev]
    ring
  · intro x y
    have hbx : ¬ (p : ℤ) ∣ (x.1.den : ℤ) := by exact_mod_cast x.2
    have hby : ¬ (p : ℤ) ∣ (y.1.den : ℤ) := by exact_mod_cast y.2
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hbxy : ¬ (p : ℤ) ∣ (x.1.den : ℤ) * (y.1.den : ℤ) :=
      fun h => (hp_int.dvd_or_dvd h).elim hbx hby
    have hx0 : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
    have hy0 : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
    have hxy : (x + y).1 =
        ((x.1.num * (y.1.den : ℤ) + y.1.num * (x.1.den : ℤ) : ℤ) : ℚ) /
          (((x.1.den : ℤ) * (y.1.den : ℤ) : ℤ) : ℚ) := by
      change x.1 + y.1 = _
      conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
      push_cast
      field_simp [hx0, hy0]
    have hval := modP_val_eq_of_eq_div hp hbxy hxy
    dsimp at hval
    change ((x + y).1.num : ZMod p) * (((x + y).1.den : ZMod p))⁻¹ = _ at hval ⊢
    rw [hval]
    have hdx_ne : (x.1.den : ZMod p) ≠ 0 :=
      fun h0 => x.2 ((ZMod.natCast_eq_zero_iff x.1.den p).mp h0)
    have hdy_ne : (y.1.den : ZMod p) ≠ 0 :=
      fun h0 => y.2 ((ZMod.natCast_eq_zero_iff y.1.den p).mp h0)
    push_cast
    field_simp [hdx_ne, hdy_ne]

/-- **定理 1.7（加强版不规则指标连续游程硬禁戒定理 — 通用界 `4 * a - 3 < p` 版）**：
对任意素数 `p` 及满足 `2 ≤ a`、`4 * a - 3 < p` 的整数起点 `a`，
不可能对所有 `j ∈ Finset.range (a - 1)` 同时有 `(p : ℤ) ∣ (bernoulli (2 * (a + j))).num`！ -/
theorem not_forall_dvd_bernoulli_run_of_lt {p a : ℕ} (hp : p.Prime)
    (ha2 : 2 ≤ a) (ha_lt : 4 * a - 3 < p) :
    ¬ (∀ j < a - 1, (p : ℤ) ∣ (bernoulli (2 * (a + j))).num) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hrun
  have hp6 : 6 ≤ p := by omega
  have hp_ne6 : p ≠ 6 := by
    rintro rfl
    exact absurd hp (by decide)
  have hp7 : 7 ≤ p := by omega
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  let d : ℕ := a - 1
  have hd_pos : 1 ≤ d := by omega
  have ha_eq : a = d + 1 := by omega
  -- 因 p 与 4d + 1 均为奇数且 4d + 1 = 4a - 3 < p，必有 4d ≤ p - 3 < p - 1
  have h4d_le : 4 * d ≤ p - 3 := by
    rcases hodd_p with ⟨s, hs⟩
    omega
  -- 1. 构造局部整子环上的 d × d 矩阵 M = (c_{i + j + 2})
  have hc_int : ∀ n : ℕ, 1 ≤ n → 2 * n < p - 1 → IsLocalInt p (bernoulliEvenCoeff n) := by
    intro n hn1 hn_lt
    have hB_int : IsLocalInt p (bernoulli (2 * n)) :=
      isLocalInt_bernoulli_of_lt hp hn1 hn_lt
    have hfac_not_dvd : ¬ (p : ℤ) ∣ ((2 * n).factorial : ℤ) := by
      intro hdvd_int
      have hdvd_nat : p ∣ (2 * n).factorial := Int.natCast_dvd_natCast.mp hdvd_int
      have hle : p ≤ 2 * n := hp.dvd_factorial.mp hdvd_nat
      omega
    have hinv_fac_int : IsLocalInt p (1 / ((2 * n).factorial : ℚ)) :=
      isLocalInt_of_eq_div hp (a := 1) (b := ((2 * n).factorial : ℤ)) hfac_not_dvd (by simp)
    unfold bernoulliEvenCoeff
    rw [div_eq_mul_one_div]
    exact isLocalInt_mul hp hB_int hinv_fac_int
  let M : Matrix (Fin d) (Fin d) (localSubring hp) :=
    Matrix.of fun i j =>
      ⟨bernoulliEvenCoeff (i.1 + j.1 + 2),
        hc_int (i.1 + j.1 + 2) (by omega) (by omega)⟩
  -- 2. 在 localSubring hp 中应用定理 1.6(1) 的精确整数逆行列式公式：M.det * u = 1
  let zInv : ℤ := (-1 : ℤ) ^ d * (invDetShift2Nat d : ℤ)
  let u : localSubring hp := ⟨(zInv : ℚ), isLocalInt_intCast hp zInv⟩
  have hdet_unit : M.det * u = 1 := by
    ext
    push_cast
    have hmap : M.map (localSubring hp).subtype =
        Matrix.of (fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 2)) := rfl
    have hdet_coe : (M.det : ℚ) =
        (Matrix.of fun i j : Fin d => bernoulliEvenCoeff (i.1 + j.1 + 2)).det := by
      rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [hdet_coe]
    exact det_shift_two_mul_invDetShift2Int d
  -- 3. 作用模 p 环同态 π_p：因 M.map π_p 的末行 i₀ = d - 1 全为 0，行列式必为 0，与可逆矛盾！
  let π := localModPHom hp
  have hdet_mod_unit : (M.map π).det * π u = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, hdet_unit, map_one]
  let i₀ : Fin d := ⟨d - 1, by omega⟩
  have hlast_row_zero : ∀ j : Fin d, (M.map π) i₀ j = 0 := by
    intro j
    have hidx : i₀.1 + j.1 + 2 = a + j.1 := by dsimp [i₀]; omega
    have hj_lt : j.1 < a - 1 := by have := j.2; omega
    have hdvd_num : (p : ℤ) ∣ (bernoulli (2 * (a + j.1))).num := hrun j.1 hj_lt
    -- 在 localSubring hp 中将 c_{a+j} 拆为 bernoulli * (1 / factorial)
    have h2aj_lt : 2 * (a + j.1) < p - 1 := by omega
    let bElem : localSubring hp :=
      ⟨bernoulli (2 * (a + j.1)), isLocalInt_bernoulli_of_lt hp (by omega) h2aj_lt⟩
    have hfac_not_dvd : ¬ (p : ℤ) ∣ ((2 * (a + j.1)).factorial : ℤ) := by
      intro hdvd_int
      have hle : p ≤ 2 * (a + j.1) :=
        hp.dvd_factorial.mp (Int.natCast_dvd_natCast.mp hdvd_int)
      omega
    let fElem : localSubring hp :=
      ⟨1 / ((2 * (a + j.1)).factorial : ℚ),
        isLocalInt_of_eq_div hp (a := 1) (b := ((2 * (a + j.1)).factorial : ℤ))
          hfac_not_dvd (by simp)⟩
    have hMelem : M i₀ j = bElem * fElem := by
      ext
      dsimp only [M, Matrix.of_apply, Subring.coe_mul, bElem, fElem, bernoulliEvenCoeff]
      rw [hidx, div_eq_mul_one_div]
    simp only [Matrix.map_apply, hMelem, map_mul]
    have hb_zero : π bElem = 0 := by
      have hnum0 : ((bernoulli (2 * (a + j.1))).num : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_num
      change ((bernoulli (2 * (a + j.1))).num : ZMod p) * _ = 0
      rw [hnum0, zero_mul]
    rw [hb_zero, zero_mul]
  have hdet_zero : (M.map π).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero i₀ hlast_row_zero
  rw [hdet_zero, zero_mul] at hdet_mod_unit
  exact zero_ne_one hdet_mod_unit

/-- **定理 1.7（标准区间形式）**：对任意奇素数 `p ≥ 7` 及 `2 ≤ a ≤ ((p - 1) / 2 + 1) / 2`，
不可能对所有 `0 ≤ j < a - 1` 同时有 `(p : ℤ) ∣ (bernoulli (2 * (a + j))).num`！ -/
theorem not_forall_dvd_bernoulli_run_of_le_quarter {p a : ℕ} (hp : p.Prime)
    (hp7 : 7 ≤ p) (ha2 : 2 ≤ a) (ha_le : a ≤ ((p - 1) / 2 + 1) / 2) :
    ¬ (∀ j < a - 1, (p : ℤ) ∣ (bernoulli (2 * (a + j))).num) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have ha_lt : 4 * a - 3 < p := by
    rcases hodd with ⟨s, hs⟩
    omega
  exact not_forall_dvd_bernoulli_run_of_lt hp ha2 ha_lt

/-- 辅助精确计算：`bernoulli 6 = 1 / 42`（由 `sum_bernoulli 7` 递归导出，零 `native_decide`）。 -/
theorem bernoulli_six_eq : bernoulli 6 = (1 / 42 : ℚ) := by
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, by ring⟩ (by omega)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, by ring⟩ (by omega)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), bernoulli'_four]
  have hs7 := sum_bernoulli 7
  rw [if_neg (by omega)] at hs7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs7
  have hc0 : Nat.choose 7 0 = 1 := by decide
  have hc1 : Nat.choose 7 1 = 7 := by decide
  have hc2 : Nat.choose 7 2 = 21 := by decide
  have hc3 : Nat.choose 7 3 = 35 := by decide
  have hc4 : Nat.choose 7 4 = 35 := by decide
  have hc5 : Nat.choose 7 5 = 21 := by decide
  have hc6 : Nat.choose 7 6 = 7 := by decide
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, bernoulli_zero, bernoulli_one, bernoulli_two,
    hb3, hb4, hb5] at hs7
  push_cast at hs7
  linarith

/-- **全宇宙全素数无条件硬禁戒推论**：
对一切素数 `p`（无论大小），绝不可能同时有 `(p : ℤ) ∣ (bernoulli 6).num` 且 `(p : ℤ) ∣ (bernoulli 8).num`！
（对 `p ≥ 11` 直接由定理 1.7 在 `a = 3` 处的通用游程禁戒定理导出，对 `p < 11` 由 `B_6 = 1 / 42` 闭合。） -/
theorem not_prime_dvd_bernoulli_six_and_eight {p : ℕ} (hp : p.Prime) :
    ¬ ((p : ℤ) ∣ (bernoulli 6).num ∧ (p : ℤ) ∣ (bernoulli 8).num) := by
  by_cases hp11 : 11 ≤ p
  · rintro ⟨hd6, hd8⟩
    apply not_forall_dvd_bernoulli_run_of_lt (p := p) (a := 3) hp (by omega) (by omega)
    intro j hj
    interval_cases j
    · simpa using hd6
    · simpa using hd8
  · rintro ⟨hd6, -⟩
    have hnum42 : ((1 / 42 : ℚ).num) = 1 := by norm_num
    rw [bernoulli_six_eq, hnum42] at hd6
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd6)

end HankelRunLengthRigidity

/- ## 5. 公理依赖审计 (`#print axioms`) -/

#print axioms HankelRunLengthRigidity.det_hankel_shift_one_eq
#print axioms HankelRunLengthRigidity.det_hankel_shift_zero_eq_shift_two
#print axioms HankelRunLengthRigidity.lambertA_sub_of_pos
#print axioms HankelRunLengthRigidity.lambertA_one_mul_evenBernoulliPS
#print axioms HankelRunLengthRigidity.det_bernoulliEvenCoeff_shift_one
#print axioms HankelRunLengthRigidity.det_bernoulliEvenCoeff_shift_two
#print axioms HankelRunLengthRigidity.prime_le_max_five_of_dvd_invDetShift2Nat
#print axioms HankelRunLengthRigidity.not_forall_dvd_bernoulli_run_of_lt
#print axioms HankelRunLengthRigidity.not_forall_dvd_bernoulli_run_of_le_quarter
#print axioms HankelRunLengthRigidity.not_prime_dvd_bernoulli_six_and_eight
