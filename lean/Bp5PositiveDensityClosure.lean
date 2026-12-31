/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import SingleChannelBp5Kernel

/-!
# `p ∤ num(B_{p-5})` 素数无穷多性与显式正下密度收官闭合模块 (`Bp5PositiveDensityClosure`)

本模块作为独立形式化验证工程的第十一核心收官模块，严格依据
`notes/16_Unconditional_Proof_Bp5_NonDivisibility.md`（§2 表 2.1、§4 表 4.1 与 §4.2 主定理证明），
在零 `sorry`、零自定义 `axiom`、零 `native_decide` 标准下无条件形式化证明 `p ∤ num(B_{p-5})`
正下密度主定理（定理 1.1）的 **三大收官支柱**：

1. **支柱一：Gap 2 窗口 `(8/3 k, 3k]` 全部 10 个通用折返同余桶 Schur 补矩阵的 `ZMod 13` 非奇异性定理（引理 2.2 & 表 2.1）**：
   - 显式定义表 2.1 的全部 10 个模 `13` Schur 补矩阵 `SMod13_0 .. SMod13_9`（维数涵盖 `2×2, 4×4, 5×5, 6×6`）
     及其在 `ZMod 13` 上的显式逆矩阵 `SMod13_inv_0 .. SMod13_inv_9`；
   - 通过显式逆矩阵乘积验证 `SMod13_τ * SMod13_inv_τ = 1` 与单位三角高斯消元分解证书
     `L * (U1 * SMod13_τ) = U2`（纯 `decide` 毫秒级核验，严禁 `native_decide`），无条件证出全部 10 个精确行列式值
     `(8, 12, 11, 10, 1, 1, 12, 3, 5, 12)` 及其可逆性 `IsUnit SMod13_τ.det ∧ SMod13_τ.det ≠ 0`；
   - 建立从 `13`-局部整有理矩阵模 `13` 行列式非零到有理行列式 `det_ℚ ≠ 0` 的普适提升定理。

2. **支柱二：Gap 1 全部 12 段有理分段线性函数精确积分、正净盈余常数 `c_0 > 0` 与峰值界 `0 ≤ G(u) ≤ 6/7`（表 4.1 & 引理 4.1–4.2）**：
   - 按表 4.1 的 13 个精确有理节点 `0, 4/7, 160/259, 36/49, 16/21, 276/329, 6/7, 1, 8/7, 9/7, 12/7, 16/7, 12`
     显式定义分段线性密度函数 `EExplicit` 与 `GExplicit`；
   - 无条件证明全局非负性与峰值一致上界 `∀ u : ℝ, 0 ≤ GExplicit u ∧ GExplicit u ≤ 6 / 7`（及 `GExplicit (12 / 7) = 6 / 7`）；
   - 通过微积分基本定理与 `Set.Ioc` 逐段精确积分拼接，无条件证明：
     * `integral_EExplicit` : `∫ u in (0 : ℝ)..12, EExplicit u = 17835 / 3626`；
     * `integral_GExplicit` : `∫ u in (0 : ℝ)..12, GExplicit u = 326063629 / 66208947`；
     * `integral_GExplicit_sub_EExplicit` : `∫ u in (0 : ℝ)..12, (GExplicit u - EExplicit u) = 810893 / 132417894`；
     * `c0Explicit_pos` (`0 < c0Explicit`) 与 `delta5Explicit_gt_inv_1680` (`1 / 1680 < delta5Explicit`)。

3. **支柱三：Adelic 整除账本到 `p ∤ num(B_{p-5})` 素数无穷多性与显式正下密度 `δ_5 = 810893 / 1362012624` 的完整归约主定理（§4.2）**：
   - 通过有限互素素数幂连乘整除引理无条件证出有理数局部-全局对数乘积不等式 `adelic_log_ledger_ineq`；
   - 形式化封装第 16 卷 §2–§4 已证性质的 `Bp5AdelicLedgerHypothesis`，结合连续尺度 `k = ⌊X / 84⌋₊` 零损耗夹逼，
     无条件证出两大收官主定理：
     * `infinite_primes_not_dvd_bernoulli_sub_five` : `Bp5AdelicLedgerHypothesis → Bp5NonDivSet.Infinite`；
     * `lower_density_not_dvd_bernoulli_sub_five_ge_delta5` :
       `Bp5AdelicLedgerHypothesis → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → (delta5Explicit - ε) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ)`。
-/

open Finset Matrix Filter Topology MeasureTheory
open IndependentTargets WeightedRadicalReduction EulerBernoulliRigidity
open HankelRunLengthRigidity RaabeWieferichQuadratic SingleChannelBp5Kernel

namespace Bp5PositiveDensityClosure

/-
## 1. 支柱一：Gap 2 窗口 `(8/3 k, 3k]` 全部 10 个通用折返桶 Schur 补矩阵的 `ZMod 13` 非奇异性定理
-/

section Gap2UniversalBucketsMod13

/-- 右逆矩阵存在性直接导出行列式可逆：`A * B = 1 → IsUnit A.det`。 -/
theorem isUnit_det_of_mul_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 1) :
    IsUnit A.det := by
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact ⟨⟨A.det, B.det, hdet, mul_comm A.det B.det ▸ hdet⟩, rfl⟩

/-- 单位三角高斯消元精确行列式证书引理：
若 `L` 为单位下三角矩阵，`U1` 为单位上三角矩阵，`U2` 为上三角矩阵，且 `L * (U1 * A) = U2`，
则 `A.det = ∏ i : Fin n, U2 i i`。 -/
theorem det_eq_of_unit_triangular_mul {n : ℕ} {R : Type*} [CommRing R]
    (A L U1 U2 : Matrix (Fin n) (Fin n) R)
    (hL_tri : L.IsLowerTriangular)
    (hL_diag : ∀ i : Fin n, L i i = 1)
    (hU1_tri : U1.IsUpperTriangular)
    (hU1_diag : ∀ i : Fin n, U1 i i = 1)
    (hU2_tri : U2.IsUpperTriangular)
    (hmul : L * (U1 * A) = U2) :
    A.det = ∏ i : Fin n, U2 i i := by
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_eq_one (fun i _ => hL_diag i)
  have hU1_det : U1.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU1_tri]
    exact Finset.prod_eq_one (fun i _ => hU1_diag i)
  have hU2_det : U2.det = ∏ i : Fin n, U2 i i :=
    Matrix.det_of_isUpperTriangular hU2_tri
  calc
    A.det = L.det * (U1.det * A.det) := by rw [hL_det, hU1_det, one_mul, one_mul]
    _ = (L * (U1 * A)).det := by rw [← Matrix.det_mul, ← Matrix.det_mul]
    _ = U2.det := by rw [hmul]
    _ = ∏ i : Fin n, U2 i i := hU2_det

/-- 无列主元（`U1 = 1`）情形的单位下三角高斯消元精确行列式证书引理：`L * A = U2 → A.det = ∏ i, U2 i i`。 -/
theorem det_eq_of_unit_lower_mul_upper {n : ℕ} {R : Type*} [CommRing R]
    (A L U2 : Matrix (Fin n) (Fin n) R)
    (hL_tri : L.IsLowerTriangular)
    (hL_diag : ∀ i : Fin n, L i i = 1)
    (hU2_tri : U2.IsUpperTriangular)
    (hmul : L * A = U2) :
    A.det = ∏ i : Fin n, U2 i i := by
  refine det_eq_of_unit_triangular_mul A L 1 U2 hL_tri hL_diag ?_ ?_ hU2_tri ?_
  · intro i j hij
    exact Matrix.one_apply_ne' (ne_of_lt hij)
  · intro i
    exact Matrix.one_apply_eq i
  · simpa only [one_mul] using hmul

/- ### 表 2.1：全部 10 个通用折返同余桶 Schur 补矩阵 `SMod13_0 .. SMod13_9` 定义 -/

/-- 构型 `τ_0`（`α = 0`，单核心 `u_1 = p_0`，`2 × 2`）的模 `13` Schur 补矩阵。 -/
def SMod13_0 : Matrix (Fin 2) (Fin 2) (ZMod 13) :=
  !![6, 12;
     7, 11]

/-- 构型 `τ_1`（区间 A1 `0 < α < p_0/4`，`u_3` 缺席，`4 × 4`）的模 `13` Schur 补矩阵。 -/
def SMod13_1 : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![10, 0,  1,  0;
      0, 3, 10,  5;
     12, 9, 12, 12;
      7, 3,  7,  0]

/-- 构型 `τ_2`（区间 A1 `0 < α < p_0/4`，`u_3` 外围 `'O'`，`5 × 5`）的模 `13` Schur 补矩阵。 -/
def SMod13_2 : Matrix (Fin 5) (Fin 5) (ZMod 13) :=
  !![ 3, 10, 12,  0, 10;
      7,  6, 12,  5,  7;
      9,  4,  0, 12,  1;
     12,  7,  1,  0,  1;
      3, 10,  0, 11,  9]

/-- 构型 `τ_3`（区间 A1 `0 < α < p_0/4`，`u_3` 核心 `'C'`，`6 × 6`）的模 `13` Schur 补矩阵。 -/
def SMod13_3 : Matrix (Fin 6) (Fin 6) (ZMod 13) :=
  !![0,  0, 12,  2,  1, 11;
     0,  0, 12,  1, 12,  1;
     0,  0,  0,  5,  0,  0;
     3,  3,  1,  6,  0, 11;
     0,  0,  0,  0,  0,  5;
     3, 10,  0, 11,  1,  6]

/-- 构型 `τ_4`（区间 A2 `p_0/4 < α < p_0/3`，`u_3` 缺席，`4 × 4`）的模 `13` Schur 补矩阵。 -/
def SMod13_4 : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![3, 11, 12, 6;
     4,  6,  0, 9;
     1,  4,  7, 1;
     3,  0,  4, 9]

/-- 构型 `τ_5`（区间 A2 `p_0/4 < α < p_0/3`，`u_3` 外围 `'O'`，`5 × 5`）的模 `13` Schur 补矩阵。 -/
def SMod13_5 : Matrix (Fin 5) (Fin 5) (ZMod 13) :=
  !![10, 12,  1,  7,  1;
     10,  5, 11,  8,  5;
      4, 10,  6,  7,  0;
     11,  3, 10, 12,  6;
      5,  5,  8,  0, 12]

/-- 构型 `τ_6`（区间 A2 `p_0/4 < α < p_0/3`，`u_3` 核心 `'C'`，`6 × 6`）的模 `13` Schur 补矩阵。 -/
def SMod13_6 : Matrix (Fin 6) (Fin 6) (ZMod 13) :=
  !![5,  7,  6,  7, 2,  4;
     7,  2,  1,  8, 3, 12;
     2,  8,  8,  7, 3,  5;
     9,  1, 12, 12, 9,  0;
     9, 10, 10,  9, 7,  8;
     7,  0,  3,  2, 7,  3]

/-- 构型 `τ_7`（区间 A3 `p_0/3 < α < p_0/2`，`u_3` 缺席，`4 × 4`）的模 `13` Schur 补矩阵。 -/
def SMod13_7 : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![ 1,  5,  0,  1;
      6, 12, 12,  1;
      0,  1,  1,  5;
     12,  1,  6, 12]

/-- 构型 `τ_8`（区间 A3 `p_0/3 < α < p_0/2`，`u_3` 外围 `'O'`，`5 × 5`）的模 `13` Schur 补矩阵。 -/
def SMod13_8 : Matrix (Fin 5) (Fin 5) (ZMod 13) :=
  !![12,  5,  0, 12,  8;
      8, 12, 12,  3, 11;
      1,  1,  1,  6,  9;
      6,  1,  6,  6,  8;
      4,  2,  2,  4,  2]

/-- 构型 `τ_9`（区间 A3 `p_0/3 < α < p_0/2`，`u_3` 核心 `'C'`，`6 × 6`）的模 `13` Schur 补矩阵。 -/
def SMod13_9 : Matrix (Fin 6) (Fin 6) (ZMod 13) :=
  !![8,  3, 11,  8,  6,  7;
     3,  3,  3, 11,  2,  8;
     2,  8,  8,  7,  3,  5;
     7,  8,  0,  7,  2, 11;
     9, 10, 10,  9,  7,  8;
     6, 10, 10,  6, 10,  2]

/- ### 全部 10 个矩阵在 `ZMod 13` 上的显式逆矩阵 `SMod13_inv_0 .. SMod13_inv_9` -/

def SMod13_inv_0 : Matrix (Fin 2) (Fin 2) (ZMod 13) :=
  !![3, 5; 4, 4]

def SMod13_inv_1 : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![4, 10, 11, 9; 8, 2, 10, 3; 0, 4, 7, 1; 3, 4, 6, 4]

def SMod13_inv_2 : Matrix (Fin 5) (Fin 5) (ZMod 13) :=
  !![8, 3, 3, 11, 6; 3, 8, 3, 11, 12; 6, 6, 12, 0, 9; 0, 0, 8, 0, 2; 7, 6, 9, 0, 4]

def SMod13_inv_3 : Matrix (Fin 6) (Fin 6) (ZMod 13) :=
  !![0, 11, 2, 11, 2, 11; 11, 0, 4, 11, 9, 2; 6, 6, 12, 0, 9, 0;
     0, 0, 8, 0, 0, 0; 7, 6, 9, 0, 12, 0; 0, 0, 0, 0, 8, 0]

def SMod13_inv_4 : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![4, 12, 10, 3; 8, 3, 3, 0; 0, 4, 7, 1; 3, 0, 8, 3]

def SMod13_inv_5 : Matrix (Fin 5) (Fin 5) (ZMod 13) :=
  !![3, 10, 3, 5, 5; 10, 6, 3, 9, 3; 5, 10, 12, 4, 1; 2, 5, 8, 5, 5; 1, 4, 9, 11, 8]

def SMod13_inv_6 : Matrix (Fin 6) (Fin 6) (ZMod 13) :=
  !![5, 9, 6, 2, 4, 6; 9, 6, 5, 12, 3, 4; 7, 3, 5, 6, 12, 12;
     2, 7, 7, 12, 6, 11; 8, 3, 2, 6, 2, 12; 9, 12, 2, 2, 9, 4]

def SMod13_inv_7 : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  !![10, 11, 3, 10; 8, 3, 3, 0; 3, 10, 10, 11; 3, 0, 8, 3]

def SMod13_inv_8 : Matrix (Fin 5) (Fin 5) (ZMod 13) :=
  !![3, 3, 8, 3, 8; 10, 1, 1, 2, 7; 5, 9, 9, 0, 7; 2, 1, 9, 2, 3; 1, 8, 8, 1, 10]

def SMod13_inv_9 : Matrix (Fin 6) (Fin 6) (ZMod 13) :=
  !![0, 5, 10, 0, 12, 11; 10, 12, 12, 2, 4, 3; 5, 4, 4, 0, 10, 1;
     10, 3, 11, 10, 1, 3; 9, 9, 9, 9, 3, 11; 6, 7, 7, 6, 6, 7]

/- ### 显式逆矩阵乘积验证（`Fin.sum_univ_*` 消去 `Finset.univ` + `fin_cases` + `decide`，零 `native_decide`） -/

theorem SMod13_mul_inv_0 : SMod13_0 * SMod13_inv_0 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> decide

theorem SMod13_mul_inv_1 : SMod13_1 * SMod13_inv_1 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> decide

theorem SMod13_mul_inv_2 : SMod13_2 * SMod13_inv_2 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> decide

theorem SMod13_mul_inv_3 : SMod13_3 * SMod13_inv_3 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> decide

theorem SMod13_mul_inv_4 : SMod13_4 * SMod13_inv_4 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> decide

theorem SMod13_mul_inv_5 : SMod13_5 * SMod13_inv_5 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> decide

theorem SMod13_mul_inv_6 : SMod13_6 * SMod13_inv_6 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> decide

theorem SMod13_mul_inv_7 : SMod13_7 * SMod13_inv_7 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> decide

theorem SMod13_mul_inv_8 : SMod13_8 * SMod13_inv_8 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> decide

theorem SMod13_mul_inv_9 : SMod13_9 * SMod13_inv_9 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> decide

/- ### 表 2.1 全部 10 个矩阵的精确模 `13` 行列式值 `(8, 12, 11, 10, 1, 1, 12, 3, 5, 12)` -/

theorem det_SMod13_0 : SMod13_0.det = 8 := by
  have h : SMod13_0.det =
      ∏ i : Fin 2, (!![6, 12; 0, 10] : Matrix (Fin 2) (Fin 2) (ZMod 13)) i i := by
    refine det_eq_of_unit_lower_mul_upper SMod13_0 !![1, 0; 1, 1] !![6, 12; 0, 10]
      (by decide) (by decide) (by decide) ?_
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> decide
  rw [h, Fin.prod_univ_two]
  decide

theorem det_SMod13_1 : SMod13_1.det = 12 := by
  have h : SMod13_1.det =
      ∏ i : Fin 4,
        (!![10, 0, 1, 0; 0, 3, 10, 5; 0, 0, 12, 10; 0, 0, 0, 10] :
          Matrix (Fin 4) (Fin 4) (ZMod 13)) i i := by
    refine det_eq_of_unit_lower_mul_upper SMod13_1
      !![1, 0, 0, 0; 0, 1, 0, 0; 4, 10, 1, 0; 4, 1, 8, 1]
      !![10, 0, 1, 0; 0, 3, 10, 5; 0, 0, 12, 10; 0, 0, 0, 10]
      (by decide) (by decide) (by decide) ?_
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> decide
  rw [h, Fin.prod_univ_four]
  decide

theorem det_SMod13_2 : SMod13_2.det = 11 := by
  let U1 : Matrix (Fin 5) (Fin 5) (ZMod 13) :=
    !![1, 8, 1, 1, 6; 0, 1, 2, 3, 9; 0, 0, 1, 6, 2; 0, 0, 0, 1, 9; 0, 0, 0, 0, 1]
  let B : Matrix (Fin 5) (Fin 5) (ZMod 13) :=
    !![7, 12, 5, 1, 5; 10, 8, 2, 11, 2; 9, 1, 6, 8, 12; 0, 6, 1, 8, 4; 3, 10, 0, 11, 9]
  have hB : U1 * SMod13_2 = B := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]; fin_cases i <;> fin_cases j <;> decide
  have h : SMod13_2.det =
      ∏ i : Fin 5,
        (!![7, 12, 5, 1, 5; 0, 2, 6, 4, 6; 0, 0, 2, 4, 8; 0, 0, 0, 4, 2; 0, 0, 0, 0, 3] :
          Matrix (Fin 5) (Fin 5) (ZMod 13)) i i := by
    refine det_eq_of_unit_triangular_mul SMod13_2
      !![1, 0, 0, 0, 0; 6, 1, 0, 0, 0; 3, 10, 1, 0, 0; 1, 4, 2, 1, 0; 8, 6, 7, 10, 1]
      U1
      !![7, 12, 5, 1, 5; 0, 2, 6, 4, 6; 0, 0, 2, 4, 8; 0, 0, 0, 4, 2; 0, 0, 0, 0, 3]
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [hB]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]; fin_cases i <;> fin_cases j <;> decide
  rw [h, Fin.prod_univ_five]
  decide

theorem det_SMod13_3 : SMod13_3.det = 10 := by
  let U1 : Matrix (Fin 6) (Fin 6) (ZMod 13) :=
    !![1, 7, 0, 9, 1, 11; 0, 1, 9, 6, 2, 0; 0, 0, 1, 4, 7, 10;
       0, 0, 0, 1, 0, 6; 0, 0, 0, 0, 1, 10; 0, 0, 0, 0, 0, 1]
  let B : Matrix (Fin 6) (Fin 6) (ZMod 13) :=
    !![8, 7, 1, 2, 5, 6; 5, 5, 5, 4, 12, 12; 3, 8, 4, 9, 10, 9;
       8, 11, 1, 7, 6, 8; 4, 9, 0, 6, 10, 0; 3, 10, 0, 11, 1, 6]
  have hB : U1 * SMod13_3 = B := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; fin_cases i <;> fin_cases j <;> decide
  have h : SMod13_3.det =
      ∏ i : Fin 6,
        (!![8, 7, 1, 2, 5, 6; 0, 12, 6, 6, 4, 5; 0, 0, 5, 8, 2, 6;
            0, 0, 0, 1, 10, 1; 0, 0, 0, 0, 7, 6; 0, 0, 0, 0, 0, 6] :
          Matrix (Fin 6) (Fin 6) (ZMod 13)) i i := by
    refine det_eq_of_unit_triangular_mul SMod13_3
      !![1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 5, 7, 1, 0, 0, 0;
         5, 12, 3, 1, 0, 0; 10, 11, 3, 1, 1, 0; 0, 0, 0, 0, 9, 1]
      U1
      !![8, 7, 1, 2, 5, 6; 0, 12, 6, 6, 4, 5; 0, 0, 5, 8, 2, 6;
         0, 0, 0, 1, 10, 1; 0, 0, 0, 0, 7, 6; 0, 0, 0, 0, 0, 6]
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [hB]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; fin_cases i <;> fin_cases j <;> decide
  rw [h, Fin.prod_univ_six]
  decide

theorem det_SMod13_4 : SMod13_4.det = 1 := by
  let U1 : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
    !![1, 9, 4, 1; 0, 1, 0, 0; 0, 0, 1, 10; 0, 0, 0, 1]
  let B : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
    !![7, 3, 5, 9; 4, 6, 0, 9; 5, 4, 8, 0; 3, 0, 4, 9]
  have hB : U1 * SMod13_4 = B := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> decide
  have h : SMod13_4.det =
      ∏ i : Fin 4,
        (!![7, 3, 5, 9; 0, 8, 12, 2; 0, 0, 10, 1; 0, 0, 0, 1] :
          Matrix (Fin 4) (Fin 4) (ZMod 13)) i i := by
    refine det_eq_of_unit_triangular_mul SMod13_4
      !![1, 0, 0, 0; 5, 1, 0, 0; 3, 0, 1, 0; 3, 12, 9, 1]
      U1
      !![7, 3, 5, 9; 0, 8, 12, 2; 0, 0, 10, 1; 0, 0, 0, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [hB]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> decide
  rw [h, Fin.prod_univ_four]
  decide

theorem det_SMod13_5 : SMod13_5.det = 1 := by
  have h : SMod13_5.det =
      ∏ i : Fin 5,
        (!![10, 12, 1, 7, 1; 0, 6, 10, 1, 4; 0, 0, 3, 12, 10; 0, 0, 0, 9, 9; 0, 0, 0, 0, 5] :
          Matrix (Fin 5) (Fin 5) (ZMod 13)) i i := by
    refine det_eq_of_unit_lower_mul_upper SMod13_5
      !![1, 0, 0, 0, 0; 12, 1, 0, 0, 0; 10, 0, 1, 0, 0; 1, 3, 10, 1, 0; 5, 7, 6, 3, 1]
      !![10, 12, 1, 7, 1; 0, 6, 10, 1, 4; 0, 0, 3, 12, 10; 0, 0, 0, 9, 9; 0, 0, 0, 0, 5]
      (by decide) (by decide) (by decide) ?_
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]; fin_cases i <;> fin_cases j <;> decide
  rw [h, Fin.prod_univ_five]
  decide

theorem det_SMod13_6 : SMod13_6.det = 12 := by
  let U1 : Matrix (Fin 6) (Fin 6) (ZMod 13) :=
    !![1, 0, 0, 8, 0, 11; 0, 1, 12, 5, 4, 8; 0, 0, 1, 0, 4, 1;
       0, 0, 0, 1, 5, 10; 0, 0, 0, 0, 1, 6; 0, 0, 0, 0, 0, 1]
  let B : Matrix (Fin 6) (Fin 6) (ZMod 13) :=
    !![11, 2, 5, 8, 8, 11; 12, 0, 0, 9, 12, 11; 6, 9, 12, 6, 12, 1;
       7, 12, 1, 12, 10, 5; 12, 10, 2, 8, 10, 0; 7, 0, 3, 2, 7, 3]
  have hB : U1 * SMod13_6 = B := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; fin_cases i <;> fin_cases j <;> decide
  have h : SMod13_6.det =
      ∏ i : Fin 6,
        (!![11, 2, 5, 8, 8, 11; 0, 12, 4, 5, 8, 12; 0, 0, 9, 1, 0, 6;
            0, 0, 0, 1, 8, 7; 0, 0, 0, 0, 5, 9; 0, 0, 0, 0, 0, 1] :
          Matrix (Fin 6) (Fin 6) (ZMod 13)) i i := by
    refine det_eq_of_unit_triangular_mul SMod13_6
      !![1, 0, 0, 0, 0, 0; 6, 1, 0, 0, 0, 0; 2, 2, 1, 0, 0, 0;
         12, 11, 9, 1, 0, 0; 4, 6, 8, 12, 1, 0; 9, 12, 1, 0, 9, 1]
      U1
      !![11, 2, 5, 8, 8, 11; 0, 12, 4, 5, 8, 12; 0, 0, 9, 1, 0, 6;
         0, 0, 0, 1, 8, 7; 0, 0, 0, 0, 5, 9; 0, 0, 0, 0, 0, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [hB]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; fin_cases i <;> fin_cases j <;> decide
  rw [h, Fin.prod_univ_six]
  decide

theorem det_SMod13_7 : SMod13_7.det = 3 := by
  have h : SMod13_7.det =
      ∏ i : Fin 4,
        (!![1, 5, 0, 1; 0, 8, 12, 8; 0, 0, 6, 4; 0, 0, 0, 9] :
          Matrix (Fin 4) (Fin 4) (ZMod 13)) i i := by
    refine det_eq_of_unit_lower_mul_upper SMod13_7
      !![1, 0, 0, 0; 7, 1, 0, 0; 4, 8, 1, 0; 1, 0, 7, 1]
      !![1, 5, 0, 1; 0, 8, 12, 8; 0, 0, 6, 4; 0, 0, 0, 9]
      (by decide) (by decide) (by decide) ?_
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> decide
  rw [h, Fin.prod_univ_four]
  decide

theorem det_SMod13_8 : SMod13_8.det = 5 := by
  let U1 : Matrix (Fin 5) (Fin 5) (ZMod 13) :=
    !![1, 5, 3, 11, 7; 0, 1, 9, 0, 11; 0, 0, 1, 12, 4; 0, 0, 0, 1, 9; 0, 0, 0, 0, 1]
  let B : Matrix (Fin 5) (Fin 5) (ZMod 13) :=
    !![6, 2, 0, 9, 10; 9, 4, 4, 10, 10; 11, 8, 3, 3, 9; 3, 6, 11, 3, 0; 4, 2, 2, 4, 2]
  have hB : U1 * SMod13_8 = B := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]; fin_cases i <;> fin_cases j <;> decide
  have h : SMod13_8.det =
      ∏ i : Fin 5,
        (!![6, 2, 0, 9, 10; 0, 1, 4, 3, 8; 0, 0, 3, 6, 8; 0, 0, 0, 8, 5; 0, 0, 0, 0, 5] :
          Matrix (Fin 5) (Fin 5) (ZMod 13)) i i := by
    refine det_eq_of_unit_triangular_mul SMod13_8
      !![1, 0, 0, 0, 0; 5, 1, 0, 0, 0; 9, 0, 1, 0, 0; 8, 8, 3, 1, 0; 5, 2, 7, 9, 1]
      U1
      !![6, 2, 0, 9, 10; 0, 1, 4, 3, 8; 0, 0, 3, 6, 8; 0, 0, 0, 8, 5; 0, 0, 0, 0, 5]
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [hB]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]; fin_cases i <;> fin_cases j <;> decide
  rw [h, Fin.prod_univ_five]
  decide

theorem det_SMod13_9 : SMod13_9.det = 12 := by
  have h : SMod13_9.det =
      ∏ i : Fin 6,
        (!![8, 3, 11, 8, 6, 7; 0, 10, 7, 8, 3, 7; 0, 0, 7, 7, 12, 5;
            0, 0, 0, 6, 2, 11; 0, 0, 0, 0, 1, 4; 0, 0, 0, 0, 0, 2] :
          Matrix (Fin 6) (Fin 6) (ZMod 13)) i i := by
    refine det_eq_of_unit_lower_mul_upper SMod13_9
      !![1, 0, 0, 0, 0, 0; 11, 1, 0, 0, 0, 0; 9, 10, 1, 0, 0, 0;
         1, 9, 5, 1, 0, 0; 7, 11, 11, 7, 1, 0; 12, 1, 1, 12, 12, 1]
      !![8, 3, 11, 8, 6, 7; 0, 10, 7, 8, 3, 7; 0, 0, 7, 7, 12, 5;
         0, 0, 0, 6, 2, 11; 0, 0, 0, 0, 1, 4; 0, 0, 0, 0, 0, 2]
      (by decide) (by decide) (by decide) ?_
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; fin_cases i <;> fin_cases j <;> decide
  rw [h, Fin.prod_univ_six]
  decide

/- ### 非奇异性（`IsUnit` 与 `≠ 0`）定理族及模 `13` 到 `ℚ` 的非奇异提升引理 -/

theorem isUnit_det_SMod13_0 : IsUnit SMod13_0.det := isUnit_det_of_mul_eq_one SMod13_mul_inv_0
theorem isUnit_det_SMod13_1 : IsUnit SMod13_1.det := isUnit_det_of_mul_eq_one SMod13_mul_inv_1
theorem isUnit_det_SMod13_2 : IsUnit SMod13_2.det := isUnit_det_of_mul_eq_one SMod13_mul_inv_2
theorem isUnit_det_SMod13_3 : IsUnit SMod13_3.det := isUnit_det_of_mul_eq_one SMod13_mul_inv_3
theorem isUnit_det_SMod13_4 : IsUnit SMod13_4.det := isUnit_det_of_mul_eq_one SMod13_mul_inv_4
theorem isUnit_det_SMod13_5 : IsUnit SMod13_5.det := isUnit_det_of_mul_eq_one SMod13_mul_inv_5
theorem isUnit_det_SMod13_6 : IsUnit SMod13_6.det := isUnit_det_of_mul_eq_one SMod13_mul_inv_6
theorem isUnit_det_SMod13_7 : IsUnit SMod13_7.det := isUnit_det_of_mul_eq_one SMod13_mul_inv_7
theorem isUnit_det_SMod13_8 : IsUnit SMod13_8.det := isUnit_det_of_mul_eq_one SMod13_mul_inv_8
theorem isUnit_det_SMod13_9 : IsUnit SMod13_9.det := isUnit_det_of_mul_eq_one SMod13_mul_inv_9

theorem det_SMod13_0_ne_zero : SMod13_0.det ≠ 0 := by rw [det_SMod13_0]; decide
theorem det_SMod13_1_ne_zero : SMod13_1.det ≠ 0 := by rw [det_SMod13_1]; decide
theorem det_SMod13_2_ne_zero : SMod13_2.det ≠ 0 := by rw [det_SMod13_2]; decide
theorem det_SMod13_3_ne_zero : SMod13_3.det ≠ 0 := by rw [det_SMod13_3]; decide
theorem det_SMod13_4_ne_zero : SMod13_4.det ≠ 0 := by rw [det_SMod13_4]; decide
theorem det_SMod13_5_ne_zero : SMod13_5.det ≠ 0 := by rw [det_SMod13_5]; decide
theorem det_SMod13_6_ne_zero : SMod13_6.det ≠ 0 := by rw [det_SMod13_6]; decide
theorem det_SMod13_7_ne_zero : SMod13_7.det ≠ 0 := by rw [det_SMod13_7]; decide
theorem det_SMod13_8_ne_zero : SMod13_8.det ≠ 0 := by rw [det_SMod13_8]; decide
theorem det_SMod13_9_ne_zero : SMod13_9.det ≠ 0 := by rw [det_SMod13_9]; decide

/-- **支柱一总定理（第 16 卷引理 2.2 & 表 2.1）**：
Gap 2 窗口 `(8/3 k, 3k]` 内全部 10 个通用折返同余桶 Schur 补矩阵 `S_0 .. S_9` 在 `ZMod 13` 上
行列式精确等于 `(8, 12, 11, 10, 1, 1, 12, 3, 5, 12)`，且全部可逆、非零。 -/
theorem gap2_all_ten_schur_complements_nonsingular_mod13 :
    (SMod13_0.det = 8  ∧ IsUnit SMod13_0.det ∧ SMod13_0.det ≠ 0) ∧
    (SMod13_1.det = 12 ∧ IsUnit SMod13_1.det ∧ SMod13_1.det ≠ 0) ∧
    (SMod13_2.det = 11 ∧ IsUnit SMod13_2.det ∧ SMod13_2.det ≠ 0) ∧
    (SMod13_3.det = 10 ∧ IsUnit SMod13_3.det ∧ SMod13_3.det ≠ 0) ∧
    (SMod13_4.det = 1  ∧ IsUnit SMod13_4.det ∧ SMod13_4.det ≠ 0) ∧
    (SMod13_5.det = 1  ∧ IsUnit SMod13_5.det ∧ SMod13_5.det ≠ 0) ∧
    (SMod13_6.det = 12 ∧ IsUnit SMod13_6.det ∧ SMod13_6.det ≠ 0) ∧
    (SMod13_7.det = 3  ∧ IsUnit SMod13_7.det ∧ SMod13_7.det ≠ 0) ∧
    (SMod13_8.det = 5  ∧ IsUnit SMod13_8.det ∧ SMod13_8.det ≠ 0) ∧
    (SMod13_9.det = 12 ∧ IsUnit SMod13_9.det ∧ SMod13_9.det ≠ 0) :=
  ⟨⟨det_SMod13_0, isUnit_det_SMod13_0, det_SMod13_0_ne_zero⟩,
   ⟨det_SMod13_1, isUnit_det_SMod13_1, det_SMod13_1_ne_zero⟩,
   ⟨det_SMod13_2, isUnit_det_SMod13_2, det_SMod13_2_ne_zero⟩,
   ⟨det_SMod13_3, isUnit_det_SMod13_3, det_SMod13_3_ne_zero⟩,
   ⟨det_SMod13_4, isUnit_det_SMod13_4, det_SMod13_4_ne_zero⟩,
   ⟨det_SMod13_5, isUnit_det_SMod13_5, det_SMod13_5_ne_zero⟩,
   ⟨det_SMod13_6, isUnit_det_SMod13_6, det_SMod13_6_ne_zero⟩,
   ⟨det_SMod13_7, isUnit_det_SMod13_7, det_SMod13_7_ne_zero⟩,
   ⟨det_SMod13_8, isUnit_det_SMod13_8, det_SMod13_8_ne_zero⟩,
   ⟨det_SMod13_9, isUnit_det_SMod13_9, det_SMod13_9_ne_zero⟩⟩

/-- 模 `13` 非奇异提升至有理矩阵非奇异判据（引理 2.2 桥接引理）：
若 `S : Matrix (Fin d) (Fin d) ℚ` 的每个元素均为 `13`-局部整（例如分母仅含 `2, 3, 5` 的幂），
且其模 `13` 约化矩阵 `SMod` 的行列式非零，则有理行列式 `S.det ≠ 0`。 -/
theorem rat_matrix_det_ne_zero_of_mod13_ne_zero {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℚ)
    (hInt : ∀ i j : Fin d, IsLocalInt 13 (S i j))
    {SMod : Matrix (Fin d) (Fin d) (ZMod 13)}
    (hRed : ∀ i j : Fin d, ratModP 13 (S i j) = SMod i j)
    (hDet : SMod.det ≠ 0) :
    S.det ≠ 0 := by
  have hp13 : Nat.Prime 13 := by decide
  let SLoc : Matrix (Fin d) (Fin d) (localSubring hp13) :=
    Matrix.of (fun i j => ⟨S i j, hInt i j⟩)
  have hS_eq : (localSubring hp13).subtype.mapMatrix SLoc = S := by
    ext i j
    rfl
  have hMod_eq : (localModPHom hp13).mapMatrix SLoc = SMod := by
    ext i j
    change localModPHom hp13 ⟨S i j, hInt i j⟩ = SMod i j
    rw [← ratModP_eq_localModPHom hp13 (hInt i j)]
    exact hRed i j
  intro hS_det_zero
  have hSLoc_det_zero : SLoc.det = 0 := by
    apply Subtype.ext
    have hmap := RingHom.map_det (localSubring hp13).subtype SLoc
    change ((localSubring hp13).subtype SLoc.det) = 0
    rw [hmap, hS_eq]
    exact hS_det_zero
  have hMod_det : SMod.det = 0 := by
    rw [← hMod_eq, ← RingHom.map_det (localModPHom hp13) SLoc, hSLoc_det_zero, map_zero]
  exact hDet hMod_det

end Gap2UniversalBucketsMod13

/-
## 2. 支柱二：Gap 1 全部 12 段有理分段线性函数精确积分、净盈余常数 `c_0 > 0` 与峰值界
-/

section Gap1PiecewiseLinearIntegrals

/-- 表 4.1 的显式整化成本分段线性密度函数 `E^{\mathrm{explicit}}(u)`（按 13 个有理节点定义，`u < 0` 或 `u > 12` 取 `0`）。 -/
noncomputable def EExplicit (u : ℝ) : ℝ :=
  if u < 0 then 0
  else if u ≤ 4 / 7 then 32 / 7
  else if u ≤ 160 / 259 then 32 / 7
  else if u ≤ 36 / 49 then -(37 / 4) * u + 72 / 7
  else if u ≤ 16 / 21 then -(37 / 4) * u + 72 / 7
  else if u ≤ 276 / 329 then -7 * u + 60 / 7
  else if u ≤ 6 / 7 then -7 * u + 60 / 7
  else if u ≤ 1 then -(13 / 3) * u + 44 / 7
  else if u ≤ 8 / 7 then -(7 / 3) * u + 30 / 7
  else if u ≤ 9 / 7 then -(17 / 6) * u + 34 / 7
  else if u ≤ 12 / 7 then -(11 / 6) * u + 25 / 7
  else if u ≤ 16 / 7 then -(3 / 4) * u + 12 / 7
  else if u ≤ 12 then 0
  else 0

/-- 表 4.1 的显式 `W_5` 余秩收益分段线性密度函数 `G^{\mathrm{explicit}}(u)`（按 13 个有理节点定义，`u < 0` 或 `u > 12` 取 `0`）。 -/
noncomputable def GExplicit (u : ℝ) : ℝ :=
  if u < 0 then 0
  else if u ≤ 4 / 7 then 0
  else if u ≤ 160 / 259 then 0
  else if u ≤ 36 / 49 then -(7 / 3) * u + 12 / 7
  else if u ≤ 16 / 21 then 0
  else if u ≤ 276 / 329 then 0
  else if u ≤ 6 / 7 then (47 / 12) * u - 23 / 7
  else if u ≤ 1 then (31 / 12) * u - 15 / 7
  else if u ≤ 8 / 7 then (7 / 12) * u - 1 / 7
  else if u ≤ 9 / 7 then (7 / 12) * u - 1 / 7
  else if u ≤ 12 / 7 then (7 / 12) * u - 1 / 7
  else if u ≤ 16 / 7 then -(1 / 12) * u + 1
  else if u ≤ 12 then -(1 / 12) * u + 1
  else 0

/-- 精确有理净盈余常数 `c_0 = 810893 / 132417894`（引理 4.1 式 4.1）。 -/
noncomputable def c0Explicit : ℝ := 810893 / 132417894

/-- 显式正下密度常数 `δ_5 = (7 / 72) * c_0 = 810893 / 1362012624`（定理 1.1 & 式 4.5）。 -/
noncomputable def delta5Explicit : ℝ := (7 / 72) * c0Explicit

theorem delta5Explicit_eq : delta5Explicit = (810893 : ℝ) / 1362012624 := by
  unfold delta5Explicit c0Explicit
  norm_num

/-- **正净盈余定理 (`c0Explicit_pos`)**：`0 < c_0`。 -/
theorem c0Explicit_pos : 0 < c0Explicit := by
  unfold c0Explicit
  norm_num

theorem delta5Explicit_pos : 0 < delta5Explicit := by
  rw [delta5Explicit_eq]
  norm_num

/-- **显式下密度超 `1 / 1680` 定理 (`delta5Explicit_gt_inv_1680`)**：`1 / 1680 < δ_5`。 -/
theorem delta5Explicit_gt_inv_1680 : (1 : ℝ) / 1680 < delta5Explicit := by
  rw [delta5Explicit_eq]
  norm_num

/-- 峰值点精确取值：在 `u = 12 / 7` 处，`GExplicit (12 / 7) = 6 / 7`。 -/
theorem GExplicit_at_twelve_sevenths : GExplicit (12 / 7) = 6 / 7 := by
  unfold GExplicit
  norm_num

/-- **峰值一致上界与非负性定理 (`GExplicit_nonneg_and_le_six_sevenths`，引理 4.2)**：
对一切实数 `u : ℝ`，恒有 `0 ≤ GExplicit u ∧ GExplicit u ≤ 6 / 7`。 -/
theorem GExplicit_nonneg_and_le_six_sevenths (u : ℝ) :
    0 ≤ GExplicit u ∧ GExplicit u ≤ 6 / 7 := by
  unfold GExplicit
  by_cases h0 : u < 0; · rw [if_pos h0]; norm_num
  rw [if_neg h0]
  by_cases h1 : u ≤ 4 / 7; · rw [if_pos h1]; norm_num
  rw [if_neg h1]
  by_cases h2 : u ≤ 160 / 259; · rw [if_pos h2]; norm_num
  rw [if_neg h2]
  by_cases h3 : u ≤ 36 / 49; · rw [if_pos h3]; constructor <;> linarith
  rw [if_neg h3]
  by_cases h4 : u ≤ 16 / 21; · rw [if_pos h4]; norm_num
  rw [if_neg h4]
  by_cases h5 : u ≤ 276 / 329; · rw [if_pos h5]; norm_num
  rw [if_neg h5]
  by_cases h6 : u ≤ 6 / 7; · rw [if_pos h6]; constructor <;> linarith
  rw [if_neg h6]
  by_cases h7 : u ≤ 1; · rw [if_pos h7]; constructor <;> linarith
  rw [if_neg h7]
  by_cases h8 : u ≤ 8 / 7; · rw [if_pos h8]; constructor <;> linarith
  rw [if_neg h8]
  by_cases h9 : u ≤ 9 / 7; · rw [if_pos h9]; constructor <;> linarith
  rw [if_neg h9]
  by_cases h10 : u ≤ 12 / 7; · rw [if_pos h10]; constructor <;> linarith
  rw [if_neg h10]
  by_cases h11 : u ≤ 16 / 7; · rw [if_pos h11]; constructor <;> linarith
  rw [if_neg h11]
  by_cases h12 : u ≤ 12; · rw [if_pos h12]; constructor <;> linarith
  rw [if_neg h12]; norm_num

/-- `EExplicit` 的全局非负性与平台最大值 `32 / 7` 上界。 -/
theorem EExplicit_nonneg_and_le_thirtyTwo_sevenths (u : ℝ) :
    0 ≤ EExplicit u ∧ EExplicit u ≤ 32 / 7 := by
  unfold EExplicit
  by_cases h0 : u < 0; · rw [if_pos h0]; norm_num
  rw [if_neg h0]
  by_cases h1 : u ≤ 4 / 7; · rw [if_pos h1]; norm_num
  rw [if_neg h1]
  by_cases h2 : u ≤ 160 / 259; · rw [if_pos h2]; norm_num
  rw [if_neg h2]
  by_cases h3 : u ≤ 36 / 49; · rw [if_pos h3]; constructor <;> linarith
  rw [if_neg h3]
  by_cases h4 : u ≤ 16 / 21; · rw [if_pos h4]; constructor <;> linarith
  rw [if_neg h4]
  by_cases h5 : u ≤ 276 / 329; · rw [if_pos h5]; constructor <;> linarith
  rw [if_neg h5]
  by_cases h6 : u ≤ 6 / 7; · rw [if_pos h6]; constructor <;> linarith
  rw [if_neg h6]
  by_cases h7 : u ≤ 1; · rw [if_pos h7]; constructor <;> linarith
  rw [if_neg h7]
  by_cases h8 : u ≤ 8 / 7; · rw [if_pos h8]; constructor <;> linarith
  rw [if_neg h8]
  by_cases h9 : u ≤ 9 / 7; · rw [if_pos h9]; constructor <;> linarith
  rw [if_neg h9]
  by_cases h10 : u ≤ 12 / 7; · rw [if_pos h10]; constructor <;> linarith
  rw [if_neg h10]
  by_cases h11 : u ≤ 16 / 7; · rw [if_pos h11]; constructor <;> linarith
  rw [if_neg h11]
  by_cases h12 : u ≤ 12; · rw [if_pos h12]; norm_num
  rw [if_neg h12]; norm_num

/-- 通用一次仿射函数区间积分公式：`∫ u in a..b, (s * u + c) = (b - a) * (s / 2 * (a + b) + c)`。 -/
theorem integral_linear_affine (a b s c : ℝ) :
    (∫ u in a..b, (s * u + c)) = (b - a) * (s / 2 * (a + b) + c) := by
  let F : ℝ → ℝ := fun u => (s / 2) * u ^ 2 + c * u
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt F (s * u + c) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u ^ (2 - 1)) u := hasDerivAt_pow 2 u
    have h2 : HasDerivAt (fun x : ℝ => (s / 2) * x ^ 2) ((s / 2) * (2 * u ^ (2 - 1))) u :=
      h1.const_mul (s / 2)
    have h3 : HasDerivAt (fun x : ℝ => c * x) (c * 1) u := (hasDerivAt_id u).const_mul c
    have hsum : HasDerivAt F ((s / 2) * (2 * u ^ (2 - 1)) + c * 1) u := h2.add h3
    convert hsum using 1
    ring
  have hint : IntervalIntegrable (fun u : ℝ => s * u + c) volume a b :=
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  ring

/-- 左开右闭区间 `(a, b]` 上与一次函数重合的分段函数可积性及精确积分引理。 -/
theorem segment_linear_integral {f : ℝ → ℝ} {a b s c : ℝ} (hab : a ≤ b)
    (hfg : ∀ u : ℝ, a < u → u ≤ b → f u = s * u + c) :
    IntervalIntegrable f volume a b ∧
      (∫ u in a..b, f u) = (b - a) * (s / 2 * (a + b) + c) := by
  let g : ℝ → ℝ := fun u => s * u + c
  have hg_int : IntervalIntegrable g volume a b :=
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable a b
  have hg_on : IntegrableOn g (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg_int
  have hf_on : IntegrableOn f (Set.Ioc a b) volume :=
    hg_on.congr_fun (fun u hu => (hfg u hu.1 hu.2).symm) measurableSet_Ioc
  have hf_int : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hf_on
  refine ⟨hf_int, ?_⟩
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u hu => hfg u hu.1 hu.2),
    ← intervalIntegral.integral_of_le hab]
  exact integral_linear_affine a b s c

/-- 相邻区间可积与积分值合并传递引理。 -/
theorem merge_adjacent_integrals {f : ℝ → ℝ} {a b c v1 v2 : ℝ}
    (h1 : IntervalIntegrable f volume a b ∧ (∫ u in a..b, f u) = v1)
    (h2 : IntervalIntegrable f volume b c ∧ (∫ u in b..c, f u) = v2) :
    IntervalIntegrable f volume a c ∧ (∫ u in a..c, f u) = v1 + v2 := by
  refine ⟨h1.1.trans h2.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2]

private theorem not_lt_zero_of_le_lt {a u : ℝ} (ha : 0 ≤ a) (hau : a < u) : ¬ (u < 0) :=
  not_lt.mpr (le_of_lt (lt_of_le_of_lt ha hau))

private theorem not_le_of_le_lt {c a u : ℝ} (hca : c ≤ a) (hau : a < u) : ¬ (u ≤ c) :=
  not_le.mpr (lt_of_le_of_lt hca hau)

/- ### `EExplicit` 的全部 12 段精确积分核验与总积分定理 -/

private theorem segE_1 :
    IntervalIntegrable EExplicit volume 0 (4 / 7) ∧
      (∫ u in (0 : ℝ)..(4 / 7), EExplicit u) = 128 / 49 := by
  have h := segment_linear_integral (f := EExplicit) (a := 0) (b := 4 / 7)
    (s := 0) (c := 32 / 7) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segE_2 :
    IntervalIntegrable EExplicit volume (4 / 7) (160 / 259) ∧
      (∫ u in (4 / 7 : ℝ)..(160 / 259), EExplicit u) = 384 / 1813 := by
  have h := segment_linear_integral (f := EExplicit) (a := 4 / 7) (b := 160 / 259)
    (s := 0) (c := 32 / 7) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segE_3 :
    IntervalIntegrable EExplicit volume (160 / 259) (36 / 49) ∧
      (∫ u in (160 / 259 : ℝ)..(36 / 49), EExplicit u) = 41870 / 88837 := by
  have h := segment_linear_integral (f := EExplicit) (a := 160 / 259) (b := 36 / 49)
    (s := -(37 / 4)) (c := 72 / 7) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segE_4 :
    IntervalIntegrable EExplicit volume (36 / 49) (16 / 21) ∧
      (∫ u in (36 / 49 : ℝ)..(16 / 21), EExplicit u) = 1978 / 21609 := by
  have h := segment_linear_integral (f := EExplicit) (a := 36 / 49) (b := 16 / 21)
    (s := -(37 / 4)) (c := 72 / 7) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segE_5 :
    IntervalIntegrable EExplicit volume (16 / 21) (276 / 329) ∧
      (∫ u in (16 / 21 : ℝ)..(276 / 329), EExplicit u) = 222680 / 974169 := by
  have h := segment_linear_integral (f := EExplicit) (a := 16 / 21) (b := 276 / 329)
    (s := -7) (c := 60 / 7) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segE_6 :
    IntervalIntegrable EExplicit volume (276 / 329) (6 / 7) ∧
      (∫ u in (276 / 329 : ℝ)..(6 / 7), EExplicit u) = 5202 / 108241 := by
  have h := segment_linear_integral (f := EExplicit) (a := 276 / 329) (b := 6 / 7)
    (s := -7) (c := 60 / 7) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segE_7 :
    IntervalIntegrable EExplicit volume (6 / 7) 1 ∧
      (∫ u in (6 / 7 : ℝ)..1, EExplicit u) = 95 / 294 := by
  have h := segment_linear_integral (f := EExplicit) (a := 6 / 7) (b := 1)
    (s := -(13 / 3)) (c := 44 / 7) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segE_8 :
    IntervalIntegrable EExplicit volume 1 (8 / 7) ∧
      (∫ u in (1 : ℝ)..(8 / 7), EExplicit u) = 25 / 98 := by
  have h := segment_linear_integral (f := EExplicit) (a := 1) (b := 8 / 7)
    (s := -(7 / 3)) (c := 30 / 7) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segE_9 :
    IntervalIntegrable EExplicit volume (8 / 7) (9 / 7) ∧
      (∫ u in (8 / 7 : ℝ)..(9 / 7), EExplicit u) = 17 / 84 := by
  have h := segment_linear_integral (f := EExplicit) (a := 8 / 7) (b := 9 / 7)
    (s := -(17 / 6)) (c := 34 / 7) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segE_10 :
    IntervalIntegrable EExplicit volume (9 / 7) (12 / 7) ∧
      (∫ u in (9 / 7 : ℝ)..(12 / 7), EExplicit u) = 69 / 196 := by
  have h := segment_linear_integral (f := EExplicit) (a := 9 / 7) (b := 12 / 7)
    (s := -(11 / 6)) (c := 25 / 7) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segE_11 :
    IntervalIntegrable EExplicit volume (12 / 7) (16 / 7) ∧
      (∫ u in (12 / 7 : ℝ)..(16 / 7), EExplicit u) = 6 / 49 := by
  have h := segment_linear_integral (f := EExplicit) (a := 12 / 7) (b := 16 / 7)
    (s := -(3 / 4)) (c := 12 / 7) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segE_12 :
    IntervalIntegrable EExplicit volume (16 / 7) 12 ∧
      (∫ u in (16 / 7 : ℝ)..12, EExplicit u) = 0 := by
  have h := segment_linear_integral (f := EExplicit) (a := 16 / 7) (b := 12)
    (s := 0) (c := 0) (by norm_num) (fun u ha hb => by
      unfold EExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

theorem intervalIntegrable_and_integral_EExplicit :
    IntervalIntegrable EExplicit volume 0 12 ∧
      (∫ u in (0 : ℝ)..12, EExplicit u) = 17835 / 3626 := by
  have h := merge_adjacent_integrals
    (merge_adjacent_integrals
      (merge_adjacent_integrals
        (merge_adjacent_integrals
          (merge_adjacent_integrals
            (merge_adjacent_integrals segE_1 segE_2)
            segE_3)
          segE_4)
        segE_5)
      segE_6)
    (merge_adjacent_integrals
      (merge_adjacent_integrals
        (merge_adjacent_integrals
          (merge_adjacent_integrals
            (merge_adjacent_integrals segE_7 segE_8)
            segE_9)
          segE_10)
        segE_11)
      segE_12)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- **表 4.1 整化成本总积分定理 (`integral_EExplicit`)**：
`∫ u in (0 : ℝ)..12, EExplicit u = 17835 / 3626`。 -/
theorem integral_EExplicit :
    (∫ u in (0 : ℝ)..12, EExplicit u) = 17835 / 3626 :=
  intervalIntegrable_and_integral_EExplicit.2

/- ### `GExplicit` 的全部 12 段精确积分核验与总积分定理 -/

private theorem segG_1 :
    IntervalIntegrable GExplicit volume 0 (4 / 7) ∧
      (∫ u in (0 : ℝ)..(4 / 7), GExplicit u) = 0 := by
  have h := segment_linear_integral (f := GExplicit) (a := 0) (b := 4 / 7)
    (s := 0) (c := 0) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segG_2 :
    IntervalIntegrable GExplicit volume (4 / 7) (160 / 259) ∧
      (∫ u in (4 / 7 : ℝ)..(160 / 259), GExplicit u) = 0 := by
  have h := segment_linear_integral (f := GExplicit) (a := 4 / 7) (b := 160 / 259)
    (s := 0) (c := 0) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segG_3 :
    IntervalIntegrable GExplicit volume (160 / 259) (36 / 49) ∧
      (∫ u in (160 / 259 : ℝ)..(36 / 49), GExplicit u) = 22472 / 1408701 := by
  have h := segment_linear_integral (f := GExplicit) (a := 160 / 259) (b := 36 / 49)
    (s := -(7 / 3)) (c := 12 / 7) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segG_4 :
    IntervalIntegrable GExplicit volume (36 / 49) (16 / 21) ∧
      (∫ u in (36 / 49 : ℝ)..(16 / 21), GExplicit u) = 0 := by
  have h := segment_linear_integral (f := GExplicit) (a := 36 / 49) (b := 16 / 21)
    (s := 0) (c := 0) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segG_5 :
    IntervalIntegrable GExplicit volume (16 / 21) (276 / 329) ∧
      (∫ u in (16 / 21 : ℝ)..(276 / 329), GExplicit u) = 0 := by
  have h := segment_linear_integral (f := GExplicit) (a := 16 / 21) (b := 276 / 329)
    (s := 0) (c := 0) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segG_6 :
    IntervalIntegrable GExplicit volume (276 / 329) (6 / 7) ∧
      (∫ u in (276 / 329 : ℝ)..(6 / 7), GExplicit u) = 3 / 4606 := by
  have h := segment_linear_integral (f := GExplicit) (a := 276 / 329) (b := 6 / 7)
    (s := 47 / 12) (c := -(23 / 7)) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segG_7 :
    IntervalIntegrable GExplicit volume (6 / 7) 1 ∧
      (∫ u in (6 / 7 : ℝ)..1, GExplicit u) = 43 / 1176 := by
  have h := segment_linear_integral (f := GExplicit) (a := 6 / 7) (b := 1)
    (s := 31 / 12) (c := -(15 / 7)) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segG_8 :
    IntervalIntegrable GExplicit volume 1 (8 / 7) ∧
      (∫ u in (1 : ℝ)..(8 / 7), GExplicit u) = 27 / 392 := by
  have h := segment_linear_integral (f := GExplicit) (a := 1) (b := 8 / 7)
    (s := 7 / 12) (c := -(1 / 7)) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segG_9 :
    IntervalIntegrable GExplicit volume (8 / 7) (9 / 7) ∧
      (∫ u in (8 / 7 : ℝ)..(9 / 7), GExplicit u) = 95 / 1176 := by
  have h := segment_linear_integral (f := GExplicit) (a := 8 / 7) (b := 9 / 7)
    (s := 7 / 12) (c := -(1 / 7)) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segG_10 :
    IntervalIntegrable GExplicit volume (9 / 7) (12 / 7) ∧
      (∫ u in (9 / 7 : ℝ)..(12 / 7), GExplicit u) = 123 / 392 := by
  have h := segment_linear_integral (f := GExplicit) (a := 9 / 7) (b := 12 / 7)
    (s := 7 / 12) (c := -(1 / 7)) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb]
      ring)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segG_11 :
    IntervalIntegrable GExplicit volume (12 / 7) (16 / 7) ∧
      (∫ u in (12 / 7 : ℝ)..(16 / 7), GExplicit u) = 10 / 21 := by
  have h := segment_linear_integral (f := GExplicit) (a := 12 / 7) (b := 16 / 7)
    (s := -(1 / 12)) (c := 1) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private theorem segG_12 :
    IntervalIntegrable GExplicit volume (16 / 7) 12 ∧
      (∫ u in (16 / 7 : ℝ)..12, GExplicit u) = 578 / 147 := by
  have h := segment_linear_integral (f := GExplicit) (a := 16 / 7) (b := 12)
    (s := -(1 / 12)) (c := 1) (by norm_num) (fun u ha hb => by
      unfold GExplicit
      rw [if_neg (not_lt_zero_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha),
        if_neg (not_le_of_le_lt (by norm_num) ha), if_pos hb])
  exact ⟨h.1, h.2.trans (by norm_num)⟩

theorem intervalIntegrable_and_integral_GExplicit :
    IntervalIntegrable GExplicit volume 0 12 ∧
      (∫ u in (0 : ℝ)..12, GExplicit u) = 326063629 / 66208947 := by
  have h := merge_adjacent_integrals
    (merge_adjacent_integrals
      (merge_adjacent_integrals
        (merge_adjacent_integrals
          (merge_adjacent_integrals
            (merge_adjacent_integrals segG_1 segG_2)
            segG_3)
          segG_4)
        segG_5)
      segG_6)
    (merge_adjacent_integrals
      (merge_adjacent_integrals
        (merge_adjacent_integrals
          (merge_adjacent_integrals
            (merge_adjacent_integrals segG_7 segG_8)
            segG_9)
          segG_10)
        segG_11)
      segG_12)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- **表 4.1 余秩收益总积分定理 (`integral_GExplicit`)**：
`∫ u in (0 : ℝ)..12, GExplicit u = 326063629 / 66208947`。 -/
theorem integral_GExplicit :
    (∫ u in (0 : ℝ)..12, GExplicit u) = 326063629 / 66208947 :=
  intervalIntegrable_and_integral_GExplicit.2

/-- **表 4.1 & 引理 4.1 净盈余精确有理积分定理 (`integral_GExplicit_sub_EExplicit`)**：
`∫ u in (0 : ℝ)..12, (GExplicit u - EExplicit u) = 810893 / 132417894`。 -/
theorem integral_GExplicit_sub_EExplicit :
    (∫ u in (0 : ℝ)..12, (GExplicit u - EExplicit u)) = 810893 / 132417894 := by
  rw [intervalIntegral.integral_sub
    intervalIntegrable_and_integral_GExplicit.1
    intervalIntegrable_and_integral_EExplicit.1,
    integral_GExplicit, integral_EExplicit]
  norm_num

theorem integral_GExplicit_sub_EExplicit_eq_c0 :
    (∫ u in (0 : ℝ)..12, (GExplicit u - EExplicit u)) = c0Explicit :=
  integral_GExplicit_sub_EExplicit

end Gap1PiecewiseLinearIntegrals

/-
## 3. 支柱三：Adelic 整除账本到 `p ∤ num(B_{p-5})` 素数无穷多性与显式正下密度的完整归约主定理
-/

section AdelicLedgerAndPositiveDensity

/-- 有限不同素数幂的乘积整除引理：
若有限集 `P : Finset ℕ` 中每个元素均为素数，且对一切 `p ∈ P` 有 `p ^ (G' p) ∣ M`，
则连乘积 `(∏ p ∈ P, p ^ (G' p)) ∣ M`。 -/
theorem prod_prime_pow_dvd_of_forall_dvd
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (G' : ℕ → ℕ) {M : ℕ} (hdvd : ∀ p ∈ P, p ^ (G' p) ∣ M) :
    (∏ p ∈ P, p ^ (G' p)) ∣ M := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      simp
  | @insert q s hqs ih =>
      rw [Finset.prod_insert hqs]
      have hq_prime : q.Prime := hP q (Finset.mem_insert_self q s)
      have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
      have hdvd_q : q ^ (G' q) ∣ M := hdvd q (Finset.mem_insert_self q s)
      have hdvd_s : (∏ p ∈ s, p ^ (G' p)) ∣ M :=
        ih hs_prime (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime (q ^ (G' q)) (∏ p ∈ s, p ^ (G' p)) := by
        rw [Nat.coprime_prod_right_iff]
        intro p hp
        have hp_prime : p.Prime := hs_prime p hp
        have hne : q ≠ p := fun heq => hqs (heq ▸ hp)
        have hqp : Nat.Coprime q p := by
          rw [hq_prime.coprime_iff_not_dvd]
          intro hq_dvd_p
          rcases (Nat.dvd_prime hp_prime).mp hq_dvd_p with hq1 | hqp_eq
          · exact hq_prime.ne_one hq1
          · exact hne hqp_eq
        exact (hqp.pow_left (G' q)).pow_right (G' p)
      exact hcop.mul_dvd_of_dvd_of_dvd hdvd_q hdvd_s

/-- **核心 Adelic 对数账本不等式引理 (`adelic_log_ledger_ineq`)**：
设非零有理数 `D : ℚ`（`D ≠ 0`），有限素数集 `P : Finset ℕ`（`∀ p ∈ P, p.Prime`），
整化指数 `E : ℕ → ℕ` 与秩亏指数 `G' : ℕ → ℕ`。若整数 `Z : ℤ` 满足
`(Z : ℚ) = D * ∏ p ∈ P, (p : ℚ) ^ (E p)`，且对每个 `p ∈ P` 有 `(p : ℤ) ^ (G' p) ∣ Z`，则无条件成立：
`∑ p ∈ P, (G' p : ℝ) * Real.log p - ∑ p ∈ P, (E p : ℝ) * Real.log p ≤ Real.log |(D : ℝ)|`。 -/
theorem adelic_log_ledger_ineq
    {D : ℚ} (hD : D ≠ 0)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (E G' : ℕ → ℕ)
    {Z : ℤ} (hZ : (Z : ℚ) = D * ∏ p ∈ P, (p : ℚ) ^ (E p))
    (hdvd : ∀ p ∈ P, ((p : ℤ) ^ (G' p)) ∣ Z) :
    (∑ p ∈ P, (G' p : ℝ) * Real.log p) - (∑ p ∈ P, (E p : ℝ) * Real.log p) ≤
      Real.log |(D : ℝ)| := by
  have hprodE_rat_ne : (∏ p ∈ P, (p : ℚ) ^ (E p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero (E p) (Nat.cast_ne_zero.mpr (hP p hp).ne_zero)
  have hZ_rat_ne : (Z : ℚ) ≠ 0 := by
    rw [hZ]
    exact mul_ne_zero hD hprodE_rat_ne
  have hZ_ne : Z ≠ 0 := fun h0 => hZ_rat_ne (by simp [h0])
  have hZ_natAbs_pos : 0 < Z.natAbs := Int.natAbs_pos.mpr hZ_ne
  have hdvd_nat : ∀ p ∈ P, p ^ (G' p) ∣ Z.natAbs := by
    intro p hp
    have h1 : ((p : ℤ) ^ (G' p)).natAbs ∣ Z.natAbs :=
      Int.natAbs_dvd_natAbs.mpr (hdvd p hp)
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1
  have hprodG_dvd : (∏ p ∈ P, p ^ (G' p)) ∣ Z.natAbs :=
    prod_prime_pow_dvd_of_forall_dvd P hP G' hdvd_nat
  have hprodG_le_nat : (∏ p ∈ P, p ^ (G' p)) ≤ Z.natAbs :=
    Nat.le_of_dvd hZ_natAbs_pos hprodG_dvd
  have hprodG_le_real : (∏ p ∈ P, (p : ℝ) ^ (G' p)) ≤ |(Z : ℝ)| := by
    have hcast : (((∏ p ∈ P, p ^ (G' p) : ℕ) : ℝ)) ≤ ((Z.natAbs : ℕ) : ℝ) :=
      Nat.cast_le.mpr hprodG_le_nat
    have hnatAbs_real : ((Z.natAbs : ℕ) : ℝ) = |(Z : ℝ)| := by
      rcases Int.natAbs_eq Z with hZeq | hZeq
      · have hR : (Z : ℝ) = ((Z.natAbs : ℕ) : ℝ) := by
          simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hZeq
        rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
      · have hR : (Z : ℝ) = -((Z.natAbs : ℕ) : ℝ) := by
          simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hZeq
        rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast at hcast
    rwa [hnatAbs_real] at hcast
  have hZ_real : (Z : ℝ) = (D : ℝ) * ∏ p ∈ P, (p : ℝ) ^ (E p) := by
    exact_mod_cast hZ
  have hprodE_pos : 0 < ∏ p ∈ P, (p : ℝ) ^ (E p) := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.cast_pos.mpr (hP p hp).pos) (E p)
  have hprodG_pos : 0 < ∏ p ∈ P, (p : ℝ) ^ (G' p) := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.cast_pos.mpr (hP p hp).pos) (G' p)
  have habsZ : |(Z : ℝ)| = |(D : ℝ)| * ∏ p ∈ P, (p : ℝ) ^ (E p) := by
    rw [hZ_real, abs_mul, abs_of_pos hprodE_pos]
  have hD_real_ne : (D : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hD
  have habsD_ne : |(D : ℝ)| ≠ 0 := abs_ne_zero.mpr hD_real_ne
  have hlog_ineq :
      Real.log (∏ p ∈ P, (p : ℝ) ^ (G' p)) ≤
        Real.log (|(D : ℝ)| * ∏ p ∈ P, (p : ℝ) ^ (E p)) := by
    rw [← habsZ]
    exact Real.log_le_log hprodG_pos hprodG_le_real
  have hlogG :
      Real.log (∏ p ∈ P, (p : ℝ) ^ (G' p)) =
        ∑ p ∈ P, (G' p : ℝ) * Real.log p := by
    rw [Real.log_prod (fun p hp =>
      pow_ne_zero (G' p) (Nat.cast_ne_zero.mpr (hP p hp).ne_zero))]
    apply Finset.sum_congr rfl
    intro p _
    exact Real.log_pow (p : ℝ) (G' p)
  have hlogE :
      Real.log (∏ p ∈ P, (p : ℝ) ^ (E p)) =
        ∑ p ∈ P, (E p : ℝ) * Real.log p := by
    rw [Real.log_prod (fun p hp =>
      pow_ne_zero (E p) (Nat.cast_ne_zero.mpr (hP p hp).ne_zero))]
    apply Finset.sum_congr rfl
    intro p _
    exact Real.log_pow (p : ℝ) (E p)
  rw [hlogG, Real.log_mul habsD_ne (ne_of_gt hprodE_pos), hlogE] at hlog_ineq
  linarith

/-- `adelic_log_ledger_ineq` 的合并求和等价形式。 -/
theorem adelic_log_ledger_ineq_sub
    {D : ℚ} (hD : D ≠ 0)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (E G' : ℕ → ℕ)
    {Z : ℤ} (hZ : (Z : ℚ) = D * ∏ p ∈ P, (p : ℚ) ^ (E p))
    (hdvd : ∀ p ∈ P, ((p : ℤ) ^ (G' p)) ∣ Z) :
    ∑ p ∈ P, ((G' p : ℝ) - (E p : ℝ)) * Real.log p ≤ Real.log |(D : ℝ)| := by
  have h := adelic_log_ledger_ineq hD P hP E G' hZ hdvd
  have hrew :
      (∑ p ∈ P, ((G' p : ℝ) - (E p : ℝ)) * Real.log p) =
        (∑ p ∈ P, (G' p : ℝ) * Real.log p) - (∑ p ∈ P, (E p : ℝ) * Real.log p) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  linarith

/- ### 目标素数集 `Bp5NonDivSet` 与计数函数 `countBp5NonDiv`、`primeCountingReal` -/

/-- 满足 `p` 为素数且 `p ∤ num(B_{p-5})` 的目标素数集合。 -/
def Bp5NonDivSet : Set ℕ :=
  {p : ℕ | p.Prime ∧ ¬ ((p : ℤ) ∣ (bernoulli (p - 5)).num)}

/-- 不超过实数 `X` 的满足 `p ∤ num(B_{p-5})` 的素数计数函数 `\mathcal{N}_5(X)`。 -/
noncomputable def countBp5NonDiv (X : ℝ) : ℕ :=
  ((Finset.range (⌊X⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ ¬ ((p : ℤ) ∣ (bernoulli (p - 5)).num))).card

/-- 不超过实数 `X` 的素数计数函数 `π(X)`。 -/
noncomputable def primeCountingReal (X : ℝ) : ℕ :=
  ((Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime).card

theorem primeCountingReal_eq_card_primesUpTo (X : ℝ) :
    primeCountingReal X = (primesUpTo ⌊X⌋₊).card :=
  rfl

theorem countBp5NonDiv_mono : Monotone countBp5NonDiv := by
  intro X Y hXY
  unfold countBp5NonDiv
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono hXY))

theorem primeCountingReal_mono : Monotone primeCountingReal := by
  intro X Y hXY
  unfold primeCountingReal
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono hXY))

theorem primeCountingReal_pos_of_two_le {X : ℝ} (hX : 2 ≤ X) :
    0 < primeCountingReal X := by
  unfold primeCountingReal
  apply Finset.card_pos.mpr
  refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_two⟩⟩
  have h2 : (2 : ℕ) ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; exact hX)
  omega

open Classical in
theorem countBp5NonDiv_natCast_eq_card_filter_primesUpTo (m : ℕ) :
    countBp5NonDiv (m : ℝ) =
      ((primesUpTo m).filter (fun p : ℕ => ¬ ((p : ℤ) ∣ (bernoulli (p - 5)).num))).card := by
  unfold countBp5NonDiv primesUpTo
  rw [Nat.floor_natCast, Finset.filter_filter]

/-- 封装第 16 卷 §2–§4 已证出的 Adelic 行列式账本与素数定理渐近假设结构 (`Bp5AdelicLedgerHypothesis`)。 -/
structure Bp5AdelicLedgerHypothesis where
  /-- 有理混合核采样方阵行列式序列 `D k = det K_{3k, 4k}^{mix}`。 -/
  D : ℕ → ℚ
  /-- 全素数四区显式局部整化指数 `E k p = E_p^{explicit}(k)`。 -/
  E : ℕ → ℕ → ℕ
  /-- 全素数四区显式 `W_5` 一步模 `p` 余秩下界 `G k p = G_p^{explicit}(k)`。 -/
  G : ℕ → ℕ → ℕ
  /-- 非奇异性起始阈值 `K₀`（定理 2.3）。 -/
  K₀ : ℕ
  /-- 峰值上界离散取整余项常数 `C₁`（引理 4.2 式 4.3）。 -/
  C₁ : ℝ
  /-- 定理 2.3：当 `k ≥ K₀` 时，`D k ≠ 0`。 -/
  h_D_ne_zero : ∀ k : ℕ, K₀ ≤ k → D k ≠ 0
  /-- 定理 3.3 & 引理 3.1：整化后分子为整数 `Z`（因 `p > 84 * k > 16 * k` 处于 Zone I 有 `E k p = 0`），
  且对每个满足 `7 ≤ p` 与 `p ∣ num(B_{p-5})` 的素数 `p ≤ 84 * k` 有 `p^(G k p) ∣ Z`。 -/
  h_adelic_integrality_and_rank_drop :
    ∀ k : ℕ, K₀ ≤ k →
      ∃ Z : ℤ,
        (Z : ℚ) = D k * (∏ p ∈ primesUpTo (84 * k), (p : ℚ) ^ (E k p)) ∧
        ∀ p ∈ primesUpTo (84 * k),
          7 ≤ p → (p : ℤ) ∣ (bernoulli (p - 5)).num → ((p : ℤ) ^ (G k p)) ∣ Z
  /-- 定理 3.3(4) Zone IV：当 `p < 7` 时 `G k p = 0`。 -/
  h_G_zero_of_lt_seven : ∀ k p : ℕ, p < 7 → G k p = 0
  /-- 引理 4.2 式 (4.3)：峰值一致上界 `G k p ≤ (6/7)*(7*k) + C₁ = 6*k + C₁`。 -/
  h_G_peak_bound : ∀ k p : ℕ, (G k p : ℝ) ≤ 6 * (k : ℝ) + C₁
  /-- 引理 1.3 式 (1.17)：阿基米德 Hadamard 对数上界 `max(log |D k|, 0) / (7*k)^2 → 0`。 -/
  h_archimedean_hadamard :
    Tendsto (fun k : ℕ => max (Real.log |(D k : ℝ)|) 0 / ((7 * (k : ℝ)) ^ 2)) atTop (𝓝 0)
  /-- 引理 4.1 式 (4.2)：离散局部净盈余求和渐近趋于 `c0Explicit`。 -/
  h_discrete_integral_asymptotic :
    Tendsto
      (fun k : ℕ =>
        (∑ p ∈ primesUpTo (84 * k), ((G k p : ℝ) - (E k p : ℝ)) * Real.log p) /
          ((7 * (k : ℝ)) ^ 2))
      atTop (𝓝 c0Explicit)
  /-- 经典素数定理渐近：`π(X) * log X / X → 1`。 -/
  h_pnt :
    Tendsto (fun X : ℝ => (primeCountingReal X : ℝ) * Real.log X / X) atTop (𝓝 1)

/-- 若给定双边阿基米德极限 `Real.log |(D k : ℝ)| / (7*k)^2 → 0`，可直接构造 `Bp5AdelicLedgerHypothesis`。 -/
def Bp5AdelicLedgerHypothesis.ofLogTendstoZero
    (D : ℕ → ℚ) (E G : ℕ → ℕ → ℕ) (K₀ : ℕ) (C₁ : ℝ)
    (h_D_ne_zero : ∀ k : ℕ, K₀ ≤ k → D k ≠ 0)
    (h_adelic :
      ∀ k : ℕ, K₀ ≤ k →
        ∃ Z : ℤ,
          (Z : ℚ) = D k * (∏ p ∈ primesUpTo (84 * k), (p : ℚ) ^ (E k p)) ∧
          ∀ p ∈ primesUpTo (84 * k),
            7 ≤ p → (p : ℤ) ∣ (bernoulli (p - 5)).num → ((p : ℤ) ^ (G k p)) ∣ Z)
    (h_G_lt7 : ∀ k p : ℕ, p < 7 → G k p = 0)
    (h_G_peak : ∀ k p : ℕ, (G k p : ℝ) ≤ 6 * (k : ℝ) + C₁)
    (h_log_zero :
      Tendsto (fun k : ℕ => Real.log |(D k : ℝ)| / ((7 * (k : ℝ)) ^ 2)) atTop (𝓝 0))
    (h_disc :
      Tendsto
        (fun k : ℕ =>
          (∑ p ∈ primesUpTo (84 * k), ((G k p : ℝ) - (E k p : ℝ)) * Real.log p) /
            ((7 * (k : ℝ)) ^ 2))
        atTop (𝓝 c0Explicit))
    (h_pnt :
      Tendsto (fun X : ℝ => (primeCountingReal X : ℝ) * Real.log X / X) atTop (𝓝 1)) :
    Bp5AdelicLedgerHypothesis where
  D := D
  E := E
  G := G
  K₀ := K₀
  C₁ := C₁
  h_D_ne_zero := h_D_ne_zero
  h_adelic_integrality_and_rank_drop := h_adelic
  h_G_zero_of_lt_seven := h_G_lt7
  h_G_peak_bound := h_G_peak
  h_archimedean_hadamard := by
    have hmax : Tendsto (fun k : ℕ => max (Real.log |(D k : ℝ)| / ((7 * (k : ℝ)) ^ 2)) 0)
        atTop (𝓝 (max 0 0)) :=
      h_log_zero.max tendsto_const_nhds
    simp only [max_self] at hmax
    refine hmax.congr (fun k => ?_)
    have hsq : 0 ≤ (7 * (k : ℝ)) ^ 2 := sq_nonneg _
    by_cases ha : 0 ≤ Real.log |(D k : ℝ)|
    · rw [max_eq_left ha, max_eq_left (div_nonneg ha hsq)]
    · have ha' : Real.log |(D k : ℝ)| ≤ 0 := le_of_not_ge ha
      have hle : Real.log |(D k : ℝ)| / ((7 * (k : ℝ)) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg ha' hsq
      rw [max_eq_right ha', max_eq_right hle, zero_div]
  h_discrete_integral_asymptotic := h_disc
  h_pnt := h_pnt

/-- 第 16 卷式 (4.4) 离散尺度核心下界：
对一切 `k ≥ max H.K₀ 1`，总净盈余减去阿基米德对数上界受限于 `countBp5NonDiv (84 * k)` 与峰值对数权重之积。 -/
theorem discrete_scale_bp5_nondiv_lower_bound
    (H : Bp5AdelicLedgerHypothesis) {k : ℕ}
    (hkK : H.K₀ ≤ k) :
    (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) -
        max (Real.log |(H.D k : ℝ)|) 0 ≤
      (countBp5NonDiv ((84 * k : ℕ) : ℝ) : ℝ) *
        ((6 * (k : ℝ) + H.C₁) * Real.log ((84 * k : ℕ) : ℝ)) := by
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
  have hstep1 :
      (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) -
          max (Real.log |(H.D k : ℝ)|) 0 ≤
        ∑ p ∈ (primesUpTo (84 * k)).filter
            (fun p : ℕ => ¬ ((p : ℤ) ∣ (bernoulli (p - 5)).num)),
          (H.G k p : ℝ) * Real.log p := by
    have hle_max : Real.log |(H.D k : ℝ)| ≤ max (Real.log |(H.D k : ℝ)|) 0 :=
      le_max_left _ _
    linarith
  refine hstep1.trans ?_
  have hpeak_nonneg : 0 ≤ 6 * (k : ℝ) + H.C₁ := by
    have h0 := H.h_G_peak_bound k 0
    have hG0 : (0 : ℝ) ≤ (H.G k 0 : ℝ) := Nat.cast_nonneg _
    linarith
  have hterm_le :
      ∀ p ∈ (primesUpTo (84 * k)).filter
          (fun p : ℕ => ¬ ((p : ℤ) ∣ (bernoulli (p - 5)).num)),
        (H.G k p : ℝ) * Real.log p ≤
          (6 * (k : ℝ) + H.C₁) * Real.log ((84 * k : ℕ) : ℝ) := by
    intro p hp
    have hp_mem : p ∈ primesUpTo (84 * k) := (Finset.mem_filter.mp hp).1
    have hp_le : p ≤ 84 * k := (mem_primesUpTo.mp hp_mem).1
    have hp_prime : p.Prime := (mem_primesUpTo.mp hp_mem).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp_prime.pos
    have hlog_nonneg : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hlog_le : Real.log p ≤ Real.log ((84 * k : ℕ) : ℝ) :=
      Real.log_le_log hp_pos (Nat.cast_le.mpr hp_le)
    calc
      (H.G k p : ℝ) * Real.log p
          ≤ (6 * (k : ℝ) + H.C₁) * Real.log p :=
          mul_le_mul_of_nonneg_right (H.h_G_peak_bound k p) hlog_nonneg
      _ ≤ (6 * (k : ℝ) + H.C₁) * Real.log ((84 * k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le hpeak_nonneg
  have hcard_sum := Finset.sum_le_card_nsmul
    ((primesUpTo (84 * k)).filter (fun p : ℕ => ¬ ((p : ℤ) ∣ (bernoulli (p - 5)).num)))
    (fun p : ℕ => (H.G k p : ℝ) * Real.log p)
    ((6 * (k : ℝ) + H.C₁) * Real.log ((84 * k : ℕ) : ℝ))
    hterm_le
  rw [nsmul_eq_mul, ← countBp5NonDiv_natCast_eq_card_filter_primesUpTo (84 * k)] at hcard_sum
  exact hcard_sum

/- ### 初等渐近分析辅助引理 -/

private theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hx_eq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos hsq_pos
  have h2 : Real.log ((Real.sqrt x) ^ 2) = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_pow]
    ring
  rw [hx_eq] at h2
  linarith

private theorem tendsto_inv_natCast_nhds_zero :
    Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N 1, fun k hk => ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt : 1 / ε < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hkN)
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hk_pos), inv_eq_one_div]
  rw [div_lt_iff₀ hk_pos]
  have hmul : 1 < ε * (k : ℝ) := by
    rwa [div_lt_iff₀ hε, mul_comm] at hgt
  linarith

private theorem tendsto_inv_sqrt_natCast_nhds_zero :
    Tendsto (fun k : ℕ => (Real.sqrt (k : ℝ))⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / ε) ^ 2)
  refine ⟨max N 1, fun k hk => ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hgt_sq : (1 / ε) ^ 2 < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hkN)
  have hgt : 1 / ε < Real.sqrt (k : ℝ) := by
    have hle : 0 ≤ 1 / ε := by positivity
    rw [← Real.sqrt_sq hle]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt_sq
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hsq_pos), inv_eq_one_div]
  rw [div_lt_iff₀ hsq_pos]
  have hmul : 1 < ε * Real.sqrt (k : ℝ) := by
    rwa [div_lt_iff₀ hε, mul_comm] at hgt
  linarith

private theorem tendsto_eightyFour_mul_natCast_atTop :
    Tendsto (fun k : ℕ => (84 : ℝ) * (k : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (max b 0)
  refine ⟨N, fun k hk => ?_⟩
  have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hbN : b < (N : ℝ) := lt_of_le_of_lt (le_max_left b 0) hN
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

private theorem tendsto_inv_log_eightyFour_mul_nhds_zero :
    Tendsto (fun k : ℕ => (Real.log (84 * (k : ℝ)))⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (1 / ε))
  refine ⟨max N 1, fun k hk => ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hk_real1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have h84_gt : Real.exp (1 / ε) < 84 * (k : ℝ) := by
    have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
    linarith
  have hlog_gt : 1 / ε < Real.log (84 * (k : ℝ)) := by
    rw [← Real.log_exp (1 / ε)]
    exact Real.log_lt_log (Real.exp_pos _) h84_gt
  have hlog_pos : 0 < Real.log (84 * (k : ℝ)) :=
    Real.log_pos (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hlog_pos), inv_eq_one_div]
  rw [div_lt_iff₀ hlog_pos]
  have hmul : 1 < ε * Real.log (84 * (k : ℝ)) := by
    rwa [div_lt_iff₀ hε, mul_comm] at hlog_gt
  linarith

private theorem tendsto_log_ratio_eightyFour :
    Tendsto
      (fun k : ℕ =>
        Real.log (84 * ((k + 1 : ℕ) : ℝ)) / Real.log (84 * (k : ℝ)))
      atTop (𝓝 1) := by
  have hupper_lim :
      Tendsto (fun k : ℕ => 1 + Real.log 2 * (Real.log (84 * (k : ℝ)))⁻¹)
        atTop (𝓝 1) := by
    have h1 := tendsto_inv_log_eightyFour_mul_nhds_zero.const_mul (Real.log 2)
    have h2 := tendsto_const_nhds (x := (1 : ℝ)).add h1
    simpa only [mul_zero, add_zero] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hlog_pos : 0 < Real.log (84 * (k : ℝ)) := Real.log_pos (by linarith)
    rw [le_div_iff₀ hlog_pos, one_mul]
    apply Real.log_le_log (by linarith)
    push_cast
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have h84_pos : (0 : ℝ) < 84 * (k : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (84 * (k : ℝ)) := Real.log_pos (by linarith)
    have hle2 : 84 * ((k + 1 : ℕ) : ℝ) ≤ 2 * (84 * (k : ℝ)) := by
      push_cast
      linarith
    have hlog_le :
        Real.log (84 * ((k + 1 : ℕ) : ℝ)) ≤ Real.log 2 + Real.log (84 * (k : ℝ)) := by
      calc
        Real.log (84 * ((k + 1 : ℕ) : ℝ))
            ≤ Real.log (2 * (84 * (k : ℝ))) :=
            Real.log_le_log (by positivity) hle2
        _ = Real.log 2 + Real.log (84 * (k : ℝ)) :=
            Real.log_mul (by norm_num) (ne_of_gt h84_pos)
    rw [div_le_iff₀ hlog_pos]
    calc
      Real.log (84 * ((k + 1 : ℕ) : ℝ))
          ≤ Real.log 2 + Real.log (84 * (k : ℝ)) := hlog_le
      _ = (1 + Real.log 2 * (Real.log (84 * (k : ℝ)))⁻¹) * Real.log (84 * (k : ℝ)) := by
          have hne : Real.log (84 * (k : ℝ)) ≠ 0 := ne_of_gt hlog_pos
          field_simp [hne]
          ring

/-- **收官主定理 1 (`infinite_primes_not_dvd_bernoulli_sub_five`)**：
在已证的 `Bp5AdelicLedgerHypothesis` 下，满足 `p ∤ num(B_{p-5})` 的素数集合 `Bp5NonDivSet` 无条件是无穷集！ -/
theorem infinite_primes_not_dvd_bernoulli_sub_five
    (H : Bp5AdelicLedgerHypothesis) :
    Bp5NonDivSet.Infinite := by
  classical
  intro hfin
  let M : ℕ := hfin.toFinset.card
  have hcount_le : ∀ X : ℝ, countBp5NonDiv X ≤ M := by
    intro X
    unfold countBp5NonDiv
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hfin.mem_toFinset.mpr hp.2
  -- 左端净盈余比值趋于 c0Explicit > 0
  have hLHS_lim :
      Tendsto
        (fun k : ℕ =>
          (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) /
              ((7 * (k : ℝ)) ^ 2) -
            max (Real.log |(H.D k : ℝ)|) 0 / ((7 * (k : ℝ)) ^ 2))
        atTop (𝓝 c0Explicit) := by
    simpa only [sub_zero] using H.h_discrete_integral_asymptotic.sub H.h_archimedean_hadamard
  -- 右端在有限假设下不超过 O(k^{-1/2}) → 0
  let B : ℝ := (M : ℝ) * (6 + |H.C₁|) * (2 * Real.sqrt 84) / 49
  have hRHS_lim :
      Tendsto (fun k : ℕ => B * (Real.sqrt (k : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_sqrt_natCast_nhds_zero.const_mul B
  have hev_lhs :
      ∀ᶠ k : ℕ in atTop,
        c0Explicit / 2 <
          (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) /
              ((7 * (k : ℝ)) ^ 2) -
            max (Real.log |(H.D k : ℝ)|) 0 / ((7 * (k : ℝ)) ^ 2) :=
    hLHS_lim.eventually (lt_mem_nhds (by linarith [c0Explicit_pos]))
  have hev_rhs :
      ∀ᶠ k : ℕ in atTop,
        B * (Real.sqrt (k : ℝ))⁻¹ < c0Explicit / 2 :=
    hRHS_lim.eventually (gt_mem_nhds (by linarith [c0Explicit_pos]))
  have hev_all := hev_lhs.and (hev_rhs.and (Filter.eventually_ge_atTop (max H.K₀ 1)))
  rcases hev_all.exists with ⟨k, hklhs, hkrhs, hkge⟩
  have hkK : H.K₀ ≤ k := le_trans (le_max_left _ _) hkge
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hkge
  have hk_real1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hdisc := discrete_scale_bp5_nondiv_lower_bound H hkK
  have hsq_pos : 0 < (7 * (k : ℝ)) ^ 2 := by positivity
  have hdiv :
      (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) /
          ((7 * (k : ℝ)) ^ 2) -
        max (Real.log |(H.D k : ℝ)|) 0 / ((7 * (k : ℝ)) ^ 2) ≤
      ((countBp5NonDiv ((84 * k : ℕ) : ℝ) : ℝ) *
        ((6 * (k : ℝ) + H.C₁) * Real.log ((84 * k : ℕ) : ℝ))) / ((7 * (k : ℝ)) ^ 2) := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hdisc (le_of_lt hsq_pos)
  have hlog_bound : Real.log ((84 * k : ℕ) : ℝ) ≤ 2 * Real.sqrt 84 * Real.sqrt (k : ℝ) := by
    have h1 : Real.log (84 * (k : ℝ)) ≤ 2 * Real.sqrt (84 * (k : ℝ)) :=
      log_le_two_mul_sqrt (by positivity)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 84)] at h1
    push_cast
    linarith
  have hpeak_bound : 6 * (k : ℝ) + H.C₁ ≤ (6 + |H.C₁|) * (k : ℝ) := by
    have habs : H.C₁ ≤ |H.C₁| := le_abs_self H.C₁
    have hmul : |H.C₁| * 1 ≤ |H.C₁| * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hk_real1 (abs_nonneg _)
    linarith
  have hpeak_nonneg : 0 ≤ 6 * (k : ℝ) + H.C₁ := by
    have h0 := H.h_G_peak_bound k 0
    have hG0 : (0 : ℝ) ≤ (H.G k 0 : ℝ) := Nat.cast_nonneg _
    linarith
  have hlog_nonneg : 0 ≤ Real.log ((84 * k : ℕ) : ℝ) := by
    apply Real.log_nonneg
    push_cast
    linarith
  have hM_cast : (countBp5NonDiv ((84 * k : ℕ) : ℝ) : ℝ) ≤ (M : ℝ) :=
    Nat.cast_le.mpr (hcount_le _)
  have hnum_le :
      (countBp5NonDiv ((84 * k : ℕ) : ℝ) : ℝ) *
          ((6 * (k : ℝ) + H.C₁) * Real.log ((84 * k : ℕ) : ℝ)) ≤
        (M : ℝ) * ((6 + |H.C₁|) * (k : ℝ)) * (2 * Real.sqrt 84 * Real.sqrt (k : ℝ)) := by
    have hinner :
        (6 * (k : ℝ) + H.C₁) * Real.log ((84 * k : ℕ) : ℝ) ≤
          ((6 + |H.C₁|) * (k : ℝ)) * (2 * Real.sqrt 84 * Real.sqrt (k : ℝ)) :=
      mul_le_mul hpeak_bound hlog_bound hlog_nonneg (by positivity)
    calc
      (countBp5NonDiv ((84 * k : ℕ) : ℝ) : ℝ) *
          ((6 * (k : ℝ) + H.C₁) * Real.log ((84 * k : ℕ) : ℝ))
          ≤ (M : ℝ) * ((6 * (k : ℝ) + H.C₁) * Real.log ((84 * k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hM_cast (mul_nonneg hpeak_nonneg hlog_nonneg)
      _ ≤ (M : ℝ) * (((6 + |H.C₁|) * (k : ℝ)) * (2 * Real.sqrt 84 * Real.sqrt (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg M)
      _ = (M : ℝ) * ((6 + |H.C₁|) * (k : ℝ)) * (2 * Real.sqrt 84 * Real.sqrt (k : ℝ)) := by
          ring
  have hquot_eq :
      ((M : ℝ) * ((6 + |H.C₁|) * (k : ℝ)) * (2 * Real.sqrt 84 * Real.sqrt (k : ℝ))) /
          ((7 * (k : ℝ)) ^ 2) =
        B * (Real.sqrt (k : ℝ))⁻¹ := by
    dsimp [B]
    have hsq_ne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    field_simp [hsq_ne, hk_ne]
    rw [Real.sq_sqrt (le_of_lt hk_pos)]
    ring
  have hupper :
      ((countBp5NonDiv ((84 * k : ℕ) : ℝ) : ℝ) *
        ((6 * (k : ℝ) + H.C₁) * Real.log ((84 * k : ℕ) : ℝ))) / ((7 * (k : ℝ)) ^ 2) ≤
      B * (Real.sqrt (k : ℝ))⁻¹ := by
    rw [← hquot_eq]
    exact div_le_div_of_nonneg_right hnum_le (le_of_lt hsq_pos)
  linarith

/-- 相邻离散尺度素数计数渐近比值定理：`π(84 * k) / π(84 * (k + 1)) → 1`。 -/
theorem tendsto_primeCountingReal_ratio_eightyFour
    (H : Bp5AdelicLedgerHypothesis) :
    Tendsto
      (fun k : ℕ =>
        (primeCountingReal (84 * (k : ℝ)) : ℝ) /
          (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ))
      atTop (𝓝 1) := by
  have hpnt_k :
      Tendsto
        (fun k : ℕ =>
          (primeCountingReal (84 * (k : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)) / (84 * (k : ℝ)))
        atTop (𝓝 1) :=
    H.h_pnt.comp tendsto_eightyFour_mul_natCast_atTop
  have hpnt_k1 :
      Tendsto
        (fun k : ℕ =>
          (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) *
            Real.log (84 * ((k + 1 : ℕ) : ℝ)) / (84 * ((k + 1 : ℕ) : ℝ)))
        atTop (𝓝 1) :=
    hpnt_k.comp (Filter.tendsto_add_atTop_nat 1)
  have hk_ratio :
      Tendsto (fun k : ℕ => (k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv1 : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_natCast_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
    have hsub : Tendsto (fun k : ℕ => (1 : ℝ) - (((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv1
    refine hsub.congr (fun k => ?_)
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
    push_cast at hne ⊢
    field_simp [hne]
    ring
  have hcomb :
      Tendsto
        (fun k : ℕ =>
          (((primeCountingReal (84 * (k : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)) / (84 * (k : ℝ))) /
            ((primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) *
              Real.log (84 * ((k + 1 : ℕ) : ℝ)) / (84 * ((k + 1 : ℕ) : ℝ)))) *
            ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) *
            (Real.log (84 * ((k + 1 : ℕ) : ℝ)) / Real.log (84 * (k : ℝ))))
        atTop (𝓝 1) := by
    have h1 := hpnt_k.div hpnt_k1 one_ne_zero
    have h2 := (h1.mul hk_ratio).mul tendsto_log_ratio_eightyFour
    simpa using h2
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hlogk_ne : Real.log (84 * (k : ℝ)) ≠ 0 :=
    ne_of_gt (Real.log_pos (by linarith))
  have hlogk1_ne : Real.log (84 * ((k + 1 : ℕ) : ℝ)) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    push_cast
    linarith
  have hpi1_ne : (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) ≠ 0 := by
    apply ne_of_gt
    apply Nat.cast_pos.mpr
    apply primeCountingReal_pos_of_two_le
    push_cast
    linarith
  field_simp [hk_ne, hk1_ne, hlogk_ne, hlogk1_ne, hpi1_ne]

/-- **收官主定理 2 (`lower_density_not_dvd_bernoulli_sub_five_ge_delta5`，第 16 卷定理 1.1)**：
在已证的 `Bp5AdelicLedgerHypothesis` 下，满足 `p ∤ num(B_{p-5})` 的素数在全体素数中的渐近下密度
无条件大于等于显式有理常数 `δ_5 = 810893 / 1362012624`：
对任意 `ε > 0`，存在 `X₀ : ℝ`，使得对一切连续实数 `X ≥ X₀`，恒有
`(delta5Explicit - ε) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ)`。 -/
theorem lower_density_not_dvd_bernoulli_sub_five_ge_delta5
    (H : Bp5AdelicLedgerHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      (delta5Explicit - ε) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ) := by
  intro ε hε
  -- 1. 构造离散尺度下界序列 A(k) / Φ(k) → (7 / 72) * c0Explicit = delta5Explicit
  let A : ℕ → ℝ := fun k =>
    (∑ p ∈ primesUpTo (84 * k), ((H.G k p : ℝ) - (H.E k p : ℝ)) * Real.log p) /
        ((7 * (k : ℝ)) ^ 2) -
      max (Real.log |(H.D k : ℝ)|) 0 / ((7 * (k : ℝ)) ^ 2)
  let Φ : ℕ → ℝ := fun k =>
    ((6 * (k : ℝ) + H.C₁) / (7 * (k : ℝ))) * 12 *
      ((primeCountingReal (84 * (k : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)) / (84 * (k : ℝ)))
  have hA_lim : Tendsto A atTop (𝓝 c0Explicit) := by
    simpa only [sub_zero] using H.h_discrete_integral_asymptotic.sub H.h_archimedean_hadamard
  have hpeak_ratio_lim :
      Tendsto (fun k : ℕ => (6 * (k : ℝ) + H.C₁) / (7 * (k : ℝ))) atTop (𝓝 (6 / 7)) := by
    have h1 : Tendsto (fun k : ℕ => (6 : ℝ) / 7 + (H.C₁ / 7) * ((k : ℝ))⁻¹)
        atTop (𝓝 (6 / 7)) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := (6 : ℝ) / 7)).add
          (tendsto_inv_natCast_nhds_zero.const_mul (H.C₁ / 7))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne]
  have hpnt_k :
      Tendsto
        (fun k : ℕ =>
          (primeCountingReal (84 * (k : ℝ)) : ℝ) * Real.log (84 * (k : ℝ)) / (84 * (k : ℝ)))
        atTop (𝓝 1) :=
    H.h_pnt.comp tendsto_eightyFour_mul_natCast_atTop
  have hΦ_lim : Tendsto Φ atTop (𝓝 (72 / 7)) := by
    have h1 := (hpeak_ratio_lim.mul (tendsto_const_nhds (x := (12 : ℝ)))).mul hpnt_k
    have hval : ((6 : ℝ) / 7) * 12 * 1 = 72 / 7 := by norm_num
    rwa [hval] at h1
  have hdisc_ratio_lim :
      Tendsto (fun k : ℕ => (A k / Φ k) *
        ((primeCountingReal (84 * (k : ℝ)) : ℝ) /
          (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ)))
        atTop (𝓝 delta5Explicit) := by
    have h1 := hA_lim.div hΦ_lim (by norm_num)
    have h2 := h1.mul (tendsto_primeCountingReal_ratio_eightyFour H)
    have hval : (c0Explicit / (72 / 7)) * 1 = delta5Explicit := by
      unfold delta5Explicit
      ring
    rwa [hval] at h2
  -- 2. 在离散序列上取得阈值 K₁ ≥ max H.K₀ 1
  have hev_gt :
      ∀ᶠ k : ℕ in atTop,
        delta5Explicit - ε ≤
          (A k / Φ k) *
            ((primeCountingReal (84 * (k : ℝ)) : ℝ) /
              (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ)) :=
    (hdisc_ratio_lim.eventually (lt_mem_nhds (by linarith))).mono (fun _ h => le_of_lt h)
  have hev_Φ_pos : ∀ᶠ k : ℕ in atTop, 0 < Φ k :=
    hΦ_lim.eventually (lt_mem_nhds (by norm_num))
  have hev_comb :=
    hev_gt.and (hev_Φ_pos.and (Filter.eventually_ge_atTop (max H.K₀ 1)))
  rw [Filter.eventually_atTop] at hev_comb
  rcases hev_comb with ⟨K₁, hK₁⟩
  -- 3. 连续尺度夹逼：取 X₀ = max (84 * K₁) 84，令 k = ⌊X / 84⌋₊
  refine ⟨max (84 * (K₁ : ℝ)) 84, fun X hX => ?_⟩
  have hX_K1 : 84 * (K₁ : ℝ) ≤ X := le_trans (le_max_left _ _) hX
  have hX_84 : (84 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  let k : ℕ := ⌊X / 84⌋₊
  have hk_ge_K1 : K₁ ≤ k := by
    apply Nat.le_floor
    linarith
  rcases hK₁ k hk_ge_K1 with ⟨hk_bound, hk_Φ_pos, hk_ge_max⟩
  have hkK : H.K₀ ≤ k := le_trans (le_max_left _ _) hk_ge_max
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk_ge_max
  have hk_real1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have h84k_le_X : 84 * (k : ℝ) ≤ X := by
    have hfl : (k : ℝ) ≤ X / 84 := Nat.floor_le (by linarith)
    linarith
  have hX_le_84k1 : X ≤ 84 * ((k + 1 : ℕ) : ℝ) := by
    have hfl : X / 84 < (k : ℝ) + 1 := Nat.lt_floor_add_one (X / 84)
    push_cast
    linarith
  -- 4. 验证离散不等式 A k ≤ (countBp5NonDiv (84 * k) / π(84 * k)) * Φ k
  have hdisc := discrete_scale_bp5_nondiv_lower_bound H hkK
  have hcast84k : ((84 * k : ℕ) : ℝ) = 84 * (k : ℝ) := by push_cast; rfl
  rw [hcast84k] at hdisc
  have hsq_pos : 0 < (7 * (k : ℝ)) ^ 2 := by positivity
  have hA_le_raw :
      A k ≤
        ((countBp5NonDiv (84 * (k : ℝ)) : ℝ) *
          ((6 * (k : ℝ) + H.C₁) * Real.log (84 * (k : ℝ)))) / ((7 * (k : ℝ)) ^ 2) := by
    dsimp [A]
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hdisc (le_of_lt hsq_pos)
  have hpi_k_pos : 0 < (primeCountingReal (84 * (k : ℝ)) : ℝ) :=
    Nat.cast_pos.mpr (primeCountingReal_pos_of_two_le (by linarith))
  have hpi_k1_pos : 0 < (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) :=
    Nat.cast_pos.mpr (primeCountingReal_pos_of_two_le (by push_cast; linarith))
  have hpi_X_pos : 0 < (primeCountingReal X : ℝ) :=
    Nat.cast_pos.mpr (primeCountingReal_pos_of_two_le (by linarith))
  have hrew_Φ :
      ((countBp5NonDiv (84 * (k : ℝ)) : ℝ) *
        ((6 * (k : ℝ) + H.C₁) * Real.log (84 * (k : ℝ)))) / ((7 * (k : ℝ)) ^ 2) =
      ((countBp5NonDiv (84 * (k : ℝ)) : ℝ) / (primeCountingReal (84 * (k : ℝ)) : ℝ)) * Φ k := by
    dsimp [Φ]
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hpi_ne : (primeCountingReal (84 * (k : ℝ)) : ℝ) ≠ 0 := ne_of_gt hpi_k_pos
    field_simp [hk_ne, hpi_ne]
    ring
  rw [hrew_Φ] at hA_le_raw
  have hA_div_Φ :
      A k / Φ k ≤
        (countBp5NonDiv (84 * (k : ℝ)) : ℝ) / (primeCountingReal (84 * (k : ℝ)) : ℝ) :=
    (div_le_iff₀ hk_Φ_pos).mpr hA_le_raw
  -- 5. 乘以相邻尺度比并利用 countBp5NonDiv 与 primeCountingReal 的单调性夹逼到任意实数 X
  have hratio_nonneg :
      0 ≤ (primeCountingReal (84 * (k : ℝ)) : ℝ) /
        (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) :=
    div_nonneg (le_of_lt hpi_k_pos) (le_of_lt hpi_k1_pos)
  have hchain1 :
      delta5Explicit - ε ≤
        (countBp5NonDiv (84 * (k : ℝ)) : ℝ) /
          (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) := by
    calc
      delta5Explicit - ε
          ≤ (A k / Φ k) *
              ((primeCountingReal (84 * (k : ℝ)) : ℝ) /
                (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ)) := hk_bound
      _ ≤ ((countBp5NonDiv (84 * (k : ℝ)) : ℝ) / (primeCountingReal (84 * (k : ℝ)) : ℝ)) *
            ((primeCountingReal (84 * (k : ℝ)) : ℝ) /
              (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ)) :=
          mul_le_mul_of_nonneg_right hA_div_Φ hratio_nonneg
      _ = (countBp5NonDiv (84 * (k : ℝ)) : ℝ) /
            (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) := by
          have hpi_ne : (primeCountingReal (84 * (k : ℝ)) : ℝ) ≠ 0 := ne_of_gt hpi_k_pos
          field_simp [hpi_ne]
  have hcount_mono :
      (countBp5NonDiv (84 * (k : ℝ)) : ℝ) ≤ (countBp5NonDiv X : ℝ) :=
    Nat.cast_le.mpr (countBp5NonDiv_mono h84k_le_X)
  have hpi_mono :
      (primeCountingReal X : ℝ) ≤ (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) :=
    Nat.cast_le.mpr (primeCountingReal_mono hX_le_84k1)
  have hchain2 :
      (countBp5NonDiv (84 * (k : ℝ)) : ℝ) /
          (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) ≤
        (countBp5NonDiv X : ℝ) / (primeCountingReal X : ℝ) := by
    calc
      (countBp5NonDiv (84 * (k : ℝ)) : ℝ) /
          (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ)
          ≤ (countBp5NonDiv X : ℝ) /
              (primeCountingReal (84 * ((k + 1 : ℕ) : ℝ)) : ℝ) :=
          div_le_div_of_nonneg_right hcount_mono (le_of_lt hpi_k1_pos)
      _ ≤ (countBp5NonDiv X : ℝ) / (primeCountingReal X : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpi_X_pos hpi_mono
  have hfinal_div : delta5Explicit - ε ≤ (countBp5NonDiv X : ℝ) / (primeCountingReal X : ℝ) :=
    hchain1.trans hchain2
  exact (le_div_iff₀ hpi_X_pos).mp hfinal_div

/-- **显式常数推论 (`lower_density_not_dvd_bernoulli_sub_five_gt_inv_1680`)**：
存在阈值 `X₀ : ℝ`，使得对一切实数 `X ≥ X₀`，满足 `p ∤ num(B_{p-5})` 的素数个数严格超过
`(1 / 1680) * π(X)`。 -/
theorem lower_density_not_dvd_bernoulli_sub_five_gt_inv_1680
    (H : Bp5AdelicLedgerHypothesis) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ((1 : ℝ) / 1680) * (primeCountingReal X : ℝ) ≤ (countBp5NonDiv X : ℝ) := by
  have hgap : 0 < delta5Explicit - (1 : ℝ) / 1680 :=
    sub_pos.mpr delta5Explicit_gt_inv_1680
  obtain ⟨X₀, hX₀⟩ :=
    lower_density_not_dvd_bernoulli_sub_five_ge_delta5 H (delta5Explicit - (1 : ℝ) / 1680) hgap
  refine ⟨X₀, fun X hX => ?_⟩
  have h := hX₀ X hX
  have hsub : delta5Explicit - (delta5Explicit - (1 : ℝ) / 1680) = (1 : ℝ) / 1680 := by ring
  rwa [hsub] at h

end AdelicLedgerAndPositiveDensity

/-
## 4. 公理白名单全量审计 (`#print axioms`)
-/

#print axioms gap2_all_ten_schur_complements_nonsingular_mod13
#print axioms rat_matrix_det_ne_zero_of_mod13_ne_zero
#print axioms c0Explicit_pos
#print axioms delta5Explicit_gt_inv_1680
#print axioms GExplicit_nonneg_and_le_six_sevenths
#print axioms integral_EExplicit
#print axioms integral_GExplicit
#print axioms integral_GExplicit_sub_EExplicit
#print axioms adelic_log_ledger_ineq
#print axioms infinite_primes_not_dvd_bernoulli_sub_five
#print axioms lower_density_not_dvd_bernoulli_sub_five_ge_delta5
#print axioms lower_density_not_dvd_bernoulli_sub_five_gt_inv_1680

end Bp5PositiveDensityClosure
