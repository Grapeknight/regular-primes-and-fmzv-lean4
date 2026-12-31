/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import IndependentTargets

/-!
# Pell 平方吸收定理：从单重素因子谱高下界到无穷多 non-Wall–Sun–Sun 素数 (`PellAbsorptionWallSunSun`)

本模块无条件形式化证明 `notes/10_Kummer_1Motive_Intersection_and_SecondOrder.md` §3.2
与 `notes/11_PeerReview_WallSunSun_and_NonSeparable_Seki.md` §1 中的 Pell 平方吸收归约定理
（严格零 `sorry`、零自定义 `axiom`、零 `native_decide`）：

1. **显式谱高假设框架 (`simplePrimeProd` & `EMWSpectralBound`)**：
   - 定义正整数单重素因子乘积
     `simplePrimeProd n := ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p`；
   - 将 `openai/math` Family 385 (`EMW` Theorem 1.2(ii)) 表述为纯 Mathlib 命题定义 `EMWSpectralBound χ C`（绝不使用自定义 `axiom`）。

2. **Lucas–Fibonacci Pell 平方吸收恒等式**：
   - 定义 Lucas 序列 `lucas n := 2 * Nat.fib (n + 1) - Nat.fib n`（满足 `n ≥ 1` 时 `lucas n = Nat.fib (n - 1) + Nat.fib (n + 1)`）；
   - 证明对一切 `m ≥ 1`：
     `lucas (6 * m) ^ 2 - 4 = 5 * (Nat.fib (6 * m)) ^ 2`、
     `2 ∣ lucas (6 * m)`、`4 ∣ Nat.fib (6 * m)`；
   - 定义 `pellLucasHalf m := lucas (6 * m) / 2`，无条件证明：
     `9 ≤ pellLucasHalf m`（且 `9 * m ≤ pellLucasHalf m`）、`Odd (pellLucasHalf m)`、
     `pellLucasHalf m ^ 2 - 1 = 5 * (Nat.fib (6 * m) / 2) ^ 2`，
     从而 **`simplePrimeProd (pellLucasHalf m ^ 2 - 1) ≤ 5`**！

3. **单重素因子蕴含经典精确 non-Wall–Sun–Sun 性质**：
   - 层级 (a)：若素数 `p ∈ (pellLucasHalf m).primeFactors` 且 `(pellLucasHalf m).factorization p = 1`（`m ≥ 1`），
     则无条件有 `7 ≤ p`（`p ≠ 2, 3, 5`），且 `p ∣ Nat.fib (12 * m)` 但 `¬ (p ^ 2 ∣ Nat.fib (12 * m))`；
   - 层级 (b)：结合 Fibonacci 模 `p^2` 升降幂引理（LTE）、强整除序列 GCD 闭包与模 `p` 欧拉判别准则
     `p ∣ Nat.fib (Int.toNat ((p : ℤ) - jacobiSym 5 p))`，无条件证明 `p` 满足经典精确 non-Wall–Sun–Sun 素数定义：
     `IsNonWallSunSunPrime p`（即 `p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ ¬ (p ^ 2 ∣ Nat.fib (Int.toNat ((p : ℤ) - jacobiSym 5 p)))`）！

4. **无平方因子乘积上界反证无穷性**：
   - 无条件证明主蕴涵定理：
     `infinite_nonWallSunSunPrimes_of_EMW : EMWSpectralBound χ C → { p : ℕ | IsNonWallSunSunPrime p }.Infinite`！
-/

open Finset

namespace PellAbsorptionWallSunSun

/- ## 1. 单重素因子乘积与显式 EMW 谱高命题定义 -/

/-- 正整数 `n` 的单重素因子乘积（即 `p ∥ n` 的全体素数之积）：
`simplePrimeProd n = ∏_{p ∥ n} p`。 -/
def simplePrimeProd (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p

/-- `openai/math` Family 385 (`EMW` Theorem 1.2(ii)) 的显式命题定义（零自定义 `axiom`）：
存在正指数 `χ > 0` 与正常数 `C > 0`，使得对一切 `N ≥ 2`，`N` 与 `N^2 - 1` 的单重素因子乘积至少为 `N^χ / C`。 -/
def EMWSpectralBound (χ C : ℝ) : Prop :=
  0 < χ ∧ 0 < C ∧
    ∀ N : ℕ, 2 ≤ N →
      (simplePrimeProd N : ℝ) * (simplePrimeProd (N ^ 2 - 1) : ℝ) ≥ (N : ℝ) ^ χ / C

/-- 经典精确 non-Wall–Sun–Sun 素数定义：
奇素数 `p ≠ 5` 满足 `p^2` 不整除 `F_{p - (5/p)}`。 -/
def IsNonWallSunSunPrime (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    ¬ (p ^ 2 ∣ Nat.fib (Int.toNat ((p : ℤ) - jacobiSym 5 p)))

/- ## 2. Lucas 序列代数体系与 Pell 平方吸收恒等式 -/

/-- Lucas 数列 `L_n = 2 * F_{n+1} - F_n`（满足 `L_0 = 2, L_1 = 1, L_{n+2} = L_n + L_{n+1}`）。 -/
def lucas (n : ℕ) : ℕ :=
  2 * Nat.fib (n + 1) - Nat.fib n

@[simp]
theorem lucas_zero : lucas 0 = 2 := rfl

@[simp]
theorem lucas_one : lucas 1 = 1 := rfl

/-- 当 `n ≥ 1` 时，`lucas n = Nat.fib (n - 1) + Nat.fib (n + 1)`。 -/
theorem lucas_eq_fib_sub_add_fib_add {n : ℕ} (hn : 1 ≤ n) :
    lucas n = Nat.fib (n - 1) + Nat.fib (n + 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  dsimp [lucas]
  have h1 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h2 : k + 1 - 1 = k := by omega
  omega

/-- 一阶耦合恒等式 1：`2 * F_{n+1} = L_n + F_n`。 -/
theorem two_mul_fib_succ (n : ℕ) : 2 * Nat.fib (n + 1) = lucas n + Nat.fib n := by
  dsimp [lucas]
  have hle : Nat.fib n ≤ 2 * Nat.fib (n + 1) := by
    have := Nat.fib_le_fib_succ (n := n)
    omega
  omega

/-- 无减法表示：`L_{n+1} = 2 * F_n + F_{n+1}`。 -/
theorem lucas_succ_eq (n : ℕ) : lucas (n + 1) = 2 * Nat.fib n + Nat.fib (n + 1) := by
  change 2 * Nat.fib (n + 2) - Nat.fib (n + 1) = 2 * Nat.fib n + Nat.fib (n + 1)
  have h : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

/-- 一阶耦合恒等式 2：`2 * L_{n+1} = L_n + 5 * F_n`。 -/
theorem two_mul_lucas_succ (n : ℕ) : 2 * lucas (n + 1) = lucas n + 5 * Nat.fib n := by
  have h1 := lucas_succ_eq n
  have h2 := two_mul_fib_succ n
  omega

/-- Lucas 二阶递推：`L_{n+2} = L_n + L_{n+1}`。 -/
theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := by
  change lucas ((n + 1) + 1) = lucas n + lucas (n + 1)
  have h1 := lucas_succ_eq (n + 1)
  have h2 := lucas_succ_eq n
  have h3 := two_mul_fib_succ n
  have h4 : Nat.fib ((n + 1) + 1) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

/-- Fibonacci 二倍角公式：`F_{2n} = F_n * L_n`。 -/
theorem fib_two_mul_eq_mul_lucas (n : ℕ) : Nat.fib (2 * n) = Nat.fib n * lucas n :=
  Nat.fib_two_mul n

/-- 对一切 `n : ℕ`，有 `1 ≤ lucas n`。 -/
theorem lucas_pos (n : ℕ) : 1 ≤ lucas n := by
  cases n with
  | zero => decide
  | succ k =>
      rw [lucas_succ_eq]
      have : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
      omega

/-- Lucas–Fibonacci 联立加法定理：
`2 * L_{k+n} = L_k * L_n + 5 * F_k * F_n` 且 `2 * F_{k+n} = F_k * L_n + L_k * F_n`。 -/
theorem two_mul_lucas_and_fib_add (k : ℕ) :
    ∀ n : ℕ,
      (2 * lucas (k + n) = lucas k * lucas n + 5 * Nat.fib k * Nat.fib n) ∧
        (2 * Nat.fib (k + n) = Nat.fib k * lucas n + lucas k * Nat.fib n)
  | 0 => by
      simp [lucas_zero]
      ring_nf
      exact ⟨trivial, trivial⟩
  | n + 1 => by
      rcases two_mul_lucas_and_fib_add k n with ⟨ihL, ihF⟩
      have hLk1 := two_mul_lucas_succ (k + n)
      have hFk1 := two_mul_fib_succ (k + n)
      have hLn1 := two_mul_lucas_succ n
      have hFn1 := two_mul_fib_succ n
      have hadd : k + (n + 1) = (k + n) + 1 := by omega
      rw [hadd]
      constructor
      · apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
        calc
          2 * (2 * lucas (k + n + 1))
              = 2 * (lucas (k + n) + 5 * Nat.fib (k + n)) := by rw [hLk1]
          _ = (2 * lucas (k + n)) + 5 * (2 * Nat.fib (k + n)) := by ring
          _ = (lucas k * lucas n + 5 * Nat.fib k * Nat.fib n) +
                5 * (Nat.fib k * lucas n + lucas k * Nat.fib n) := by rw [ihL, ihF]
          _ = lucas k * (lucas n + 5 * Nat.fib n) +
                5 * Nat.fib k * (lucas n + Nat.fib n) := by ring
          _ = lucas k * (2 * lucas (n + 1)) +
                5 * Nat.fib k * (2 * Nat.fib (n + 1)) := by rw [← hLn1, ← hFn1]
          _ = 2 * (lucas k * lucas (n + 1) + 5 * Nat.fib k * Nat.fib (n + 1)) := by ring
      · apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
        calc
          2 * (2 * Nat.fib (k + n + 1))
              = 2 * (lucas (k + n) + Nat.fib (k + n)) := by rw [hFk1]
          _ = (2 * lucas (k + n)) + (2 * Nat.fib (k + n)) := by ring
          _ = (lucas k * lucas n + 5 * Nat.fib k * Nat.fib n) +
                (Nat.fib k * lucas n + lucas k * Nat.fib n) := by rw [ihL, ihF]
          _ = Nat.fib k * (lucas n + 5 * Nat.fib n) +
                lucas k * (lucas n + Nat.fib n) := by ring
          _ = Nat.fib k * (2 * lucas (n + 1)) +
                lucas k * (2 * Nat.fib (n + 1)) := by rw [← hLn1, ← hFn1]
          _ = 2 * (Nat.fib k * lucas (n + 1) + lucas k * Nat.fib (n + 1)) := by ring

theorem two_mul_lucas_add (k n : ℕ) :
    2 * lucas (k + n) = lucas k * lucas n + 5 * Nat.fib k * Nat.fib n :=
  (two_mul_lucas_and_fib_add k n).1

theorem two_mul_fib_add (k n : ℕ) :
    2 * Nat.fib (k + n) = Nat.fib k * lucas n + lucas k * Nat.fib n :=
  (two_mul_lucas_and_fib_add k n).2

/-- 整数 Pell–Lucas 恒等式：`L_n^2 - 5 * F_n^2 = 4 * (-1)^n`。 -/
theorem lucas_sq_sub_five_fib_sq_int :
    ∀ n : ℕ, (lucas n : ℤ) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := lucas_sq_sub_five_fib_sq_int n
      have hL : 2 * (lucas (n + 1) : ℤ) = (lucas n : ℤ) + 5 * (Nat.fib n : ℤ) := by
        exact_mod_cast two_mul_lucas_succ n
      have hF : 2 * (Nat.fib (n + 1) : ℤ) = (lucas n : ℤ) + (Nat.fib n : ℤ) := by
        exact_mod_cast two_mul_fib_succ n
      have h4 : 4 * ((lucas (n + 1) : ℤ) ^ 2 - 5 * (Nat.fib (n + 1) : ℤ) ^ 2) =
          4 * (4 * (-1 : ℤ) ^ (n + 1)) := by
        calc
          4 * ((lucas (n + 1) : ℤ) ^ 2 - 5 * (Nat.fib (n + 1) : ℤ) ^ 2)
              = (2 * (lucas (n + 1) : ℤ)) ^ 2 - 5 * (2 * (Nat.fib (n + 1) : ℤ)) ^ 2 := by ring
          _ = ((lucas n : ℤ) + 5 * (Nat.fib n : ℤ)) ^ 2 -
                5 * ((lucas n : ℤ) + (Nat.fib n : ℤ)) ^ 2 := by rw [hL, hF]
          _ = -4 * ((lucas n : ℤ) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2) := by ring
          _ = -4 * (4 * (-1 : ℤ) ^ n) := by rw [ih]
          _ = 4 * (4 * ((-1 : ℤ) ^ n * (-1 : ℤ))) := by ring
          _ = 4 * (4 * (-1 : ℤ) ^ (n + 1)) := by rw [pow_succ]
      linarith

/-- **Pell 恒等式 (1a)**：对任意 `m : ℕ`，`lucas (6 * m) ^ 2 - 4 = 5 * (Nat.fib (6 * m)) ^ 2`。 -/
theorem lucas_six_mul_sq_sub_four (m : ℕ) :
    lucas (6 * m) ^ 2 - 4 = 5 * (Nat.fib (6 * m)) ^ 2 := by
  have hint := lucas_sq_sub_five_fib_sq_int (6 * m)
  have hpow : (-1 : ℤ) ^ (6 * m) = 1 := by
    have h6 : 6 * m = 2 * (3 * m) := by ring
    rw [h6, pow_mul]
    norm_num
  rw [hpow, mul_one] at hint
  have hge4 : 4 ≤ lucas (6 * m) ^ 2 := by
    have hIntGe : (4 : ℤ) ≤ (lucas (6 * m) : ℤ) ^ 2 := by
      have : (0 : ℤ) ≤ 5 * (Nat.fib (6 * m) : ℤ) ^ 2 := by positivity
      linarith
    exact_mod_cast hIntGe
  zify [hge4]
  linarith

/-- `6 * m` 步长的 Pell 矩阵线性递推：
`L_{6(m+1)} = 9 * L_{6m} + 20 * F_{6m}` 且 `F_{6(m+1)} = 4 * L_{6m} + 9 * F_{6m}`。 -/
theorem lucas_and_fib_six_mul_succ (m : ℕ) :
    lucas (6 * (m + 1)) = 9 * lucas (6 * m) + 20 * Nat.fib (6 * m) ∧
      Nat.fib (6 * (m + 1)) = 4 * lucas (6 * m) + 9 * Nat.fib (6 * m) := by
  have hF6 : Nat.fib 6 = 8 := by decide
  have hL6 : lucas 6 = 18 := by decide
  have hsplit : 6 * (m + 1) = 6 * m + 6 := by ring
  rw [hsplit]
  have hL := two_mul_lucas_add (6 * m) 6
  have hF := two_mul_fib_add (6 * m) 6
  rw [hL6, hF6] at hL hF
  omega

/-- 模 4 与模 8 精确奇偶结构：`lucas (6 * m) % 4 = 2` 且 `Nat.fib (6 * m) % 8 = 0`。 -/
theorem lucas_mod_four_and_fib_mod_eight (m : ℕ) :
    lucas (6 * m) % 4 = 2 ∧ Nat.fib (6 * m) % 8 = 0 := by
  induction m with
  | zero => decide
  | succ k ih =>
      rcases lucas_and_fib_six_mul_succ k with ⟨hL, hF⟩
      omega

/-- **整除性质 (1b)**：`2 ∣ lucas (6 * m)`。 -/
theorem two_dvd_lucas_six_mul (m : ℕ) : 2 ∣ lucas (6 * m) := by
  have h := (lucas_mod_four_and_fib_mod_eight m).1
  omega

/-- **整除性质 (1c)**：`4 ∣ Nat.fib (6 * m)`。 -/
theorem four_dvd_fib_six_mul (m : ℕ) : 4 ∣ Nat.fib (6 * m) := by
  have h := (lucas_mod_four_and_fib_mod_eight m).2
  omega

/-- Pell 半 Lucas 序列：`N_m = L_{6m} / 2`。 -/
def pellLucasHalf (m : ℕ) : ℕ :=
  lucas (6 * m) / 2

theorem lucas_six_mul_eq_two_mul_pellLucasHalf (m : ℕ) :
    lucas (6 * m) = 2 * pellLucasHalf m := by
  dsimp [pellLucasHalf]
  exact (Nat.mul_div_cancel' (two_dvd_lucas_six_mul m)).symm

/-- `pellLucasHalf` 与 `Nat.fib (6 * m) / 2` 的耦合整线性递推。 -/
theorem pellLucasHalf_and_halfFib_succ (m : ℕ) :
    pellLucasHalf (m + 1) = 9 * pellLucasHalf m + 20 * (Nat.fib (6 * m) / 2) ∧
      Nat.fib (6 * (m + 1)) / 2 = 4 * pellLucasHalf m + 9 * (Nat.fib (6 * m) / 2) := by
  rcases lucas_and_fib_six_mul_succ m with ⟨hL, hF⟩
  have h2L := lucas_six_mul_eq_two_mul_pellLucasHalf m
  have h2L1 := lucas_six_mul_eq_two_mul_pellLucasHalf (m + 1)
  have h4F := four_dvd_fib_six_mul m
  have h4F1 := four_dvd_fib_six_mul (m + 1)
  omega

/-- 线性无界下界：对一切 `m ≥ 1`，有 `9 * m ≤ pellLucasHalf m`。 -/
theorem nine_mul_le_pellLucasHalf : ∀ {m : ℕ}, 1 ≤ m → 9 * m ≤ pellLucasHalf m
  | 0, hm => by omega
  | 1, _ => by decide
  | k + 2, _ => by
      change 9 * (k + 2) ≤ pellLucasHalf ((k + 1) + 1)
      have ih := nine_mul_le_pellLucasHalf (m := k + 1) (by omega)
      have hrec := (pellLucasHalf_and_halfFib_succ (k + 1)).1
      omega

/-- **下界性质 (1d)**：对一切 `m ≥ 1`，`9 ≤ pellLucasHalf m`。 -/
theorem nine_le_pellLucasHalf {m : ℕ} (hm : 1 ≤ m) : 9 ≤ pellLucasHalf m := by
  have h := nine_mul_le_pellLucasHalf hm
  omega

theorem pellLucasHalf_pos (m : ℕ) : 1 ≤ pellLucasHalf m := by
  cases m with
  | zero => decide
  | succ k =>
      have := nine_le_pellLucasHalf (m := k + 1) (by omega)
      omega

/-- **奇偶性质 (1e)**：对任意 `m : ℕ`，`Odd (pellLucasHalf m)`。 -/
theorem odd_pellLucasHalf (m : ℕ) : Odd (pellLucasHalf m) := by
  have hmod := (lucas_mod_four_and_fib_mod_eight m).1
  have h2 := lucas_six_mul_eq_two_mul_pellLucasHalf m
  refine ⟨pellLucasHalf m / 2, ?_⟩
  omega

/-- **Pell 平方吸收恒等式 (1f)**：`pellLucasHalf m ^ 2 - 1 = 5 * (Nat.fib (6 * m) / 2) ^ 2`。 -/
theorem pellLucasHalf_sq_sub_one (m : ℕ) :
    pellLucasHalf m ^ 2 - 1 = 5 * (Nat.fib (6 * m) / 2) ^ 2 := by
  have hpell := lucas_six_mul_sq_sub_four m
  have h2L := lucas_six_mul_eq_two_mul_pellLucasHalf m
  have h2F : Nat.fib (6 * m) = 2 * (Nat.fib (6 * m) / 2) :=
    (Nat.mul_div_cancel' (dvd_trans (by decide : 2 ∣ 4) (four_dvd_fib_six_mul m))).symm
  rw [h2L, h2F] at hpell
  generalize Nat.fib (6 * m) / 2 = Fh at hpell ⊢
  have hge1 : 1 ≤ pellLucasHalf m ^ 2 := by
    have := pellLucasHalf_pos m
    nlinarith
  have hge4 : 4 ≤ (2 * pellLucasHalf m) ^ 2 := by nlinarith
  have h4 : (4 : ℤ) * ((pellLucasHalf m : ℤ) ^ 2 - 1) = 4 * (5 * (Fh : ℤ) ^ 2) := by
    have hpell_int : ((2 * pellLucasHalf m : ℕ) : ℤ) ^ 2 - 4 =
        5 * ((2 * Fh : ℕ) : ℤ) ^ 2 := by
      zify [hge4] at hpell
      exact hpell
    push_cast at hpell_int
    linarith
  have h4_nat : 4 * (pellLucasHalf m ^ 2 - 1) = 4 * (5 * Fh ^ 2) := by
    zify [hge1]
    exact h4
  omega

/-- 有限集乘积单调性辅助引理：若 `A ⊆ B` 且 `B` 中元素均 `≥ 1`，则 `∏_{x ∈ A} x ≤ ∏_{x ∈ B} x`。 -/
theorem prod_le_prod_of_subset_one_le {A B : Finset ℕ} (hsub : A ⊆ B)
    (hone : ∀ x ∈ B, 1 ≤ x) :
    (∏ x ∈ A, x) ≤ ∏ x ∈ B, x := by
  rw [← Finset.prod_sdiff hsub]
  have h1 : 1 ≤ ∏ x ∈ B \ A, x := by
    exact Finset.one_le_prod' (fun x hx => hone x (Finset.sdiff_subset hx))
  calc
    (∏ x ∈ A, x) = 1 * (∏ x ∈ A, x) := (one_mul _).symm
    _ ≤ (∏ x ∈ B \ A, x) * (∏ x ∈ A, x) := Nat.mul_le_mul_right _ h1

/-- **平方吸收核心上界 (1g)**：对一切 `m ≥ 1`，`simplePrimeProd (pellLucasHalf m ^ 2 - 1) ≤ 5`！ -/
theorem simplePrimeProd_pellLucasHalf_sq_sub_one_le_five {m : ℕ} (hm : 1 ≤ m) :
    simplePrimeProd (pellLucasHalf m ^ 2 - 1) ≤ 5 := by
  let X := pellLucasHalf m ^ 2 - 1
  let M := Nat.fib (6 * m) / 2
  have hX_eq : X = 5 * M ^ 2 := pellLucasHalf_sq_sub_one m
  have hN9 : 9 ≤ pellLucasHalf m := nine_le_pellLucasHalf hm
  have hX_pos : 0 < X := by
    have : 81 ≤ pellLucasHalf m ^ 2 := by nlinarith
    dsimp [X]; omega
  have hM2_ne : M ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hX_eq
    omega
  have hsub : X.primeFactors.filter (fun p => X.factorization p = 1) ⊆ ({5} : Finset ℕ) := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton] at hp ⊢
    rcases hp with ⟨⟨hp_prime, _, _⟩, hfac1⟩
    by_contra hp5
    rw [hX_eq, Nat.factorization_mul (by norm_num) hM2_ne, Nat.factorization_pow] at hfac1
    have h50 : (5 : ℕ).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
        hp5 ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp hdvd))
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, h50, zero_add] at hfac1
    omega
  calc
    simplePrimeProd X
        = ∏ p ∈ X.primeFactors.filter (fun p => X.factorization p = 1), p := rfl
    _ ≤ ∏ p ∈ ({5} : Finset ℕ), p :=
        prod_le_prod_of_subset_one_le hsub (fun x hx => by
          rw [Finset.mem_singleton] at hx; omega)
    _ = 5 := by simp

/- ## 3. 单重素因子的排他下界 `p ≥ 7` 与 `F_{12m}` 的精确一阶整除 -/

/-- `(pellLucasHalf m, Nat.fib (6 * m) / 2)` 模 9 的四步周期轨道：`pellLucasHalf m % 9 ∈ {0, 1, 8}`，
绝不可能同余于 `3` 或 `6`（即 `3` 绝不可能是 `pellLucasHalf m` 的单重素因子）！ -/
theorem pellLucasHalf_mod_nine_orbit (m : ℕ) :
    let N := pellLucasHalf m
    let M := Nat.fib (6 * m) / 2
    (N % 9 = 1 ∧ M % 9 = 0) ∨
      (N % 9 = 0 ∧ M % 9 = 4) ∨
      (N % 9 = 8 ∧ M % 9 = 0) ∨
      (N % 9 = 0 ∧ M % 9 = 5) := by
  induction m with
  | zero =>
      left
      decide
  | succ k ih =>
      rcases pellLucasHalf_and_halfFib_succ k with ⟨hN, hM⟩
      dsimp only at ih ⊢
      rw [hN, hM]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; omega
      · right; right; left; omega
      · right; right; right; omega
      · left; omega

/-- 对任意 `m : ℕ`，`(pellLucasHalf m).factorization 3 ≠ 1`。 -/
theorem pellLucasHalf_factorization_three_ne_one (m : ℕ) :
    (pellLucasHalf m).factorization 3 ≠ 1 := by
  have hN_ne : pellLucasHalf m ≠ 0 := by
    have := pellLucasHalf_pos m; omega
  have hp3 : Nat.Prime 3 := by norm_num
  rcases pellLucasHalf_mod_nine_orbit m with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · have hnot : ¬ 3 ∣ pellLucasHalf m := by omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnot]; norm_num
  · have hdvd9 : 3 ^ 2 ∣ pellLucasHalf m := by omega
    have hge2 : 2 ≤ (pellLucasHalf m).factorization 3 :=
      (hp3.pow_dvd_iff_le_factorization hN_ne).mp hdvd9
    omega
  · have hnot : ¬ 3 ∣ pellLucasHalf m := by omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnot]; norm_num
  · have hdvd9 : 3 ^ 2 ∣ pellLucasHalf m := by omega
    have hge2 : 2 ≤ (pellLucasHalf m).factorization 3 :=
      (hp3.pow_dvd_iff_le_factorization hN_ne).mp hdvd9
    omega

/-- **定理 2(a)（`pellLucasHalf m` 的单重素因子满足 `p ≥ 7` 且精确一阶整除 `F_{12m}`）**：
若 `m ≥ 1`，`p ∈ (pellLucasHalf m).primeFactors` 且 `(pellLucasHalf m).factorization p = 1`，
则 `7 ≤ p`（特别地 `p ≠ 2, 3, 5`），且 `p ∣ Nat.fib (12 * m)` 但 `¬ (p ^ 2 ∣ Nat.fib (12 * m))`！ -/
theorem simple_factor_pellLucasHalf_fib_twelve {m p : ℕ} (_hm : 1 ≤ m)
    (hp_mem : p ∈ (pellLucasHalf m).primeFactors)
    (hp_fac : (pellLucasHalf m).factorization p = 1) :
    p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.fib (12 * m) ∧ ¬ (p ^ 2 ∣ Nat.fib (12 * m)) := by
  rw [Nat.mem_primeFactors] at hp_mem
  rcases hp_mem with ⟨hp, hp_dvd_N, hN_ne⟩
  -- 1. 排除 p = 2, 3, 5，从而 7 ≤ p
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    rcases odd_pellLucasHalf m with ⟨k, hk⟩
    omega
  have hp_ne3 : p ≠ 3 := by
    rintro rfl
    exact pellLucasHalf_factorization_three_ne_one m hp_fac
  have hp_ne5 : p ≠ 5 := by
    rintro rfl
    have hsq := pellLucasHalf_sq_sub_one m
    have hge1 : 1 ≤ pellLucasHalf m ^ 2 := by
      have := pellLucasHalf_pos m; nlinarith
    have hdvd_sq : 5 ∣ pellLucasHalf m ^ 2 := dvd_trans hp_dvd_N (dvd_pow_self _ (by norm_num))
    rcases hdvd_sq with ⟨t, ht⟩
    omega
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_cases : p = 4 ∨ p = 6 := by omega
    rcases hp_cases with rfl | rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  -- 2. F_{12m} = 2 * F_{6m} * pellLucasHalf m，故 p ∣ F_{12m}
  have hF12 : Nat.fib (12 * m) = (2 * Nat.fib (6 * m)) * pellLucasHalf m := by
    have h12 : 12 * m = 2 * (6 * m) := by ring
    rw [h12, fib_two_mul_eq_mul_lucas, lucas_six_mul_eq_two_mul_pellLucasHalf]
    ring
  have hp_dvd_F12 : p ∣ Nat.fib (12 * m) := by
    rw [hF12]
    exact dvd_mul_of_dvd_right hp_dvd_N _
  -- 3. 证明 ¬ p ∣ (2 * F_{6m})，从而 ¬ (p^2 ∣ F_{12m})
  have hnot_p_F6 : ¬ p ∣ Nat.fib (6 * m) := by
    intro hdvd_F6
    have hdvd_L6 : p ∣ lucas (6 * m) := by
      rw [lucas_six_mul_eq_two_mul_pellLucasHalf]
      exact dvd_mul_of_dvd_right hp_dvd_N 2
    have hpell := lucas_six_mul_sq_sub_four m
    have hdvd_Lsq : p ∣ lucas (6 * m) ^ 2 := dvd_trans hdvd_L6 (dvd_pow_self _ (by norm_num))
    have hdvd_5Fsq : p ∣ 5 * Nat.fib (6 * m) ^ 2 :=
      dvd_mul_of_dvd_right (dvd_trans hdvd_F6 (dvd_pow_self _ (by norm_num))) 5
    have hge4 : 4 ≤ lucas (6 * m) ^ 2 := by
      have h1 : (p : ℕ) ^ 2 ≤ lucas (6 * m) ^ 2 := by
        have hpos : 0 < lucas (6 * m) := by have := lucas_pos (6 * m); omega
        exact Nat.pow_le_pow_left (Nat.le_of_dvd hpos hdvd_L6) 2
      nlinarith
    have hdvd4 : p ∣ 4 := by
      have hsub := Nat.dvd_sub hdvd_Lsq hdvd_5Fsq
      have heq4 : lucas (6 * m) ^ 2 - 5 * Nat.fib (6 * m) ^ 2 = 4 := by omega
      rwa [heq4] at hsub
    have : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
    omega
  have hnot_p_2F6 : ¬ p ∣ 2 * Nat.fib (6 * m) := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | hF6
    · have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      omega
    · exact hnot_p_F6 hF6
  have hnot_sq : ¬ (p ^ 2 ∣ Nat.fib (12 * m)) := by
    intro hsq
    rw [hF12] at hsq
    have hcop : (p ^ 2).Coprime (2 * Nat.fib (6 * m)) :=
      (hp.coprime_iff_not_dvd.mpr hnot_p_2F6).pow_left 2
    have hsq_N : p ^ 2 ∣ pellLucasHalf m := hcop.dvd_of_dvd_mul_left hsq
    have hge2 : 2 ≤ (pellLucasHalf m).factorization p :=
      (hp.pow_dvd_iff_le_factorization hN_ne).mp hsq_N
    omega
  exact ⟨hp, hp7, hp_dvd_F12, hnot_sq⟩

/- ## 4. Fibonacci 模 `p^2` 升降幂引理（LTE）、欧拉判别与经典 non-Wall–Sun–Sun 定理 -/

/-- 当 `p ∣ Nat.fib k` 时，对任意 `r ≥ 1`，有模 `p^2` Lucas 幂次同余（特别地模 `p` 同余）：
`(p : ℤ) ^ 2 ∣ (2 ^ (r - 1) * (lucas (k * r) : ℤ) - (lucas k : ℤ) ^ r)`。 -/
theorem sq_dvd_lucas_mul_sub_pow {p k : ℕ} (hpk : p ∣ Nat.fib k) :
    ∀ {r : ℕ}, 1 ≤ r →
      (p : ℤ) ^ 2 ∣ (2 ^ (r - 1) * (lucas (k * r) : ℤ) - (lucas k : ℤ) ^ r)
  | 0, hr => by omega
  | 1, _ => by simp
  | r + 2, _ => by
      have ih := sq_dvd_lucas_mul_sub_pow hpk (r := r + 1) (by omega)
      have hsplit : k * (r + 2) = k * (r + 1) + k := by ring
      have hadd : 2 * (lucas (k * (r + 2)) : ℤ) =
          (lucas (k * (r + 1)) : ℤ) * (lucas k : ℤ) +
            5 * (Nat.fib (k * (r + 1)) : ℤ) * (Nat.fib k : ℤ) := by
        rw [hsplit]
        exact_mod_cast two_mul_lucas_add (k * (r + 1)) k
      have hdvd_Fk : (p : ℤ) ∣ (Nat.fib k : ℤ) := Int.natCast_dvd_natCast.mpr hpk
      have hdvd_Fkr : (p : ℤ) ∣ (Nat.fib (k * (r + 1)) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_trans hpk (Nat.fib_dvd k (k * (r + 1)) ⟨r + 1, rfl⟩))
      have hrew : (2 : ℤ) ^ (r + 1) * (lucas (k * (r + 2)) : ℤ) - (lucas k : ℤ) ^ (r + 2) =
          (2 ^ r * (lucas (k * (r + 1)) : ℤ) - (lucas k : ℤ) ^ (r + 1)) * (lucas k : ℤ) +
            5 * 2 ^ r * ((Nat.fib (k * (r + 1)) : ℤ) * (Nat.fib k : ℤ)) := by
        calc
          (2 : ℤ) ^ (r + 1) * (lucas (k * (r + 2)) : ℤ) - (lucas k : ℤ) ^ (r + 2)
              = 2 ^ r * (2 * (lucas (k * (r + 2)) : ℤ)) -
                  (lucas k : ℤ) ^ (r + 1) * (lucas k : ℤ) := by
                rw [pow_succ, pow_succ]; ring
          _ = 2 ^ r * ((lucas (k * (r + 1)) : ℤ) * (lucas k : ℤ) +
                5 * (Nat.fib (k * (r + 1)) : ℤ) * (Nat.fib k : ℤ)) -
                (lucas k : ℤ) ^ (r + 1) * (lucas k : ℤ) := by rw [hadd]
          _ = (2 ^ r * (lucas (k * (r + 1)) : ℤ) - (lucas k : ℤ) ^ (r + 1)) * (lucas k : ℤ) +
                5 * 2 ^ r * ((Nat.fib (k * (r + 1)) : ℤ) * (Nat.fib k : ℤ)) := by ring
      have hsub1 : r + 2 - 1 = r + 1 := by omega
      have hsub0 : r + 1 - 1 = r := by omega
      rw [hsub0] at ih
      rw [hsub1, hrew]
      apply dvd_add
      · exact dvd_mul_of_dvd_left ih _
      · rw [sq]
        exact dvd_mul_of_dvd_right (mul_dvd_mul hdvd_Fkr hdvd_Fk) _

/-- **Fibonacci 模 `p^2` 升降幂引理（LTE）**：
若 `p ∣ Nat.fib k`，则对一切 `r ≥ 1`，有
`(p : ℤ) ^ 2 ∣ (2 ^ (r - 1) * (Nat.fib (k * r) : ℤ) - (r : ℤ) * (lucas k : ℤ) ^ (r - 1) * (Nat.fib k : ℤ))`！ -/
theorem sq_dvd_fib_mul_sub_lte {p k : ℕ} (hpk : p ∣ Nat.fib k) :
    ∀ {r : ℕ}, 1 ≤ r →
      (p : ℤ) ^ 2 ∣
        (2 ^ (r - 1) * (Nat.fib (k * r) : ℤ) -
          (r : ℤ) * (lucas k : ℤ) ^ (r - 1) * (Nat.fib k : ℤ))
  | 0, hr => by omega
  | 1, _ => by simp
  | r + 2, _ => by
      have ih := sq_dvd_fib_mul_sub_lte hpk (r := r + 1) (by omega)
      have hL_mod := sq_dvd_lucas_mul_sub_pow hpk (r := r + 1) (by omega)
      have hsplit : k * (r + 2) = k * (r + 1) + k := by ring
      have hadd : 2 * (Nat.fib (k * (r + 2)) : ℤ) =
          (Nat.fib (k * (r + 1)) : ℤ) * (lucas k : ℤ) +
            (lucas (k * (r + 1)) : ℤ) * (Nat.fib k : ℤ) := by
        rw [hsplit]
        exact_mod_cast two_mul_fib_add (k * (r + 1)) k
      have hsub1 : r + 2 - 1 = r + 1 := by omega
      have hsub0 : r + 1 - 1 = r := by omega
      rw [hsub0] at ih hL_mod
      have hrew : (2 : ℤ) ^ (r + 1) * (Nat.fib (k * (r + 2)) : ℤ) -
            ((r + 2 : ℕ) : ℤ) * (lucas k : ℤ) ^ (r + 1) * (Nat.fib k : ℤ) =
          (2 ^ r * (Nat.fib (k * (r + 1)) : ℤ) -
            ((r + 1 : ℕ) : ℤ) * (lucas k : ℤ) ^ r * (Nat.fib k : ℤ)) * (lucas k : ℤ) +
          (2 ^ r * (lucas (k * (r + 1)) : ℤ) - (lucas k : ℤ) ^ (r + 1)) * (Nat.fib k : ℤ) := by
        calc
          (2 : ℤ) ^ (r + 1) * (Nat.fib (k * (r + 2)) : ℤ) -
              ((r + 2 : ℕ) : ℤ) * (lucas k : ℤ) ^ (r + 1) * (Nat.fib k : ℤ)
              = 2 ^ r * (2 * (Nat.fib (k * (r + 2)) : ℤ)) -
                  (((r + 1 : ℕ) : ℤ) + 1) * ((lucas k : ℤ) ^ r * (lucas k : ℤ)) *
                    (Nat.fib k : ℤ) := by
                push_cast; rw [pow_succ, pow_succ]; ring
          _ = 2 ^ r * ((Nat.fib (k * (r + 1)) : ℤ) * (lucas k : ℤ) +
                (lucas (k * (r + 1)) : ℤ) * (Nat.fib k : ℤ)) -
                (((r + 1 : ℕ) : ℤ) + 1) * ((lucas k : ℤ) ^ r * (lucas k : ℤ)) *
                  (Nat.fib k : ℤ) := by rw [hadd]
          _ = (2 ^ r * (Nat.fib (k * (r + 1)) : ℤ) -
                ((r + 1 : ℕ) : ℤ) * (lucas k : ℤ) ^ r * (Nat.fib k : ℤ)) * (lucas k : ℤ) +
              (2 ^ r * (lucas (k * (r + 1)) : ℤ) -
                (lucas k : ℤ) ^ (r + 1)) * (Nat.fib k : ℤ) := by
                rw [pow_succ]; push_cast; ring
      rw [hsub1, hrew]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_left hL_mod _)

/-- 偶指标二项式 `5`-幂加权和（用于给出 `L_n` 的纯自然数 Binet 展开）。 -/
def binomEvenSum (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), if j % 2 = 0 then Nat.choose n j * 5 ^ (j / 2) else 0

/-- 奇指标二项式 `5`-幂加权和（用于给出 `F_n` 的纯自然数 Binet 展开）。 -/
def binomOddSum (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), if j % 2 = 1 then Nat.choose n j * 5 ^ (j / 2) else 0

/-- `binomEvenSum` 与 `binomOddSum` 满足与 `(L_n, F_n)` 完全一致的一阶 Pascal 递推。 -/
theorem binomEvenOdd_succ (n : ℕ) :
    binomEvenSum (n + 1) = binomEvenSum n + 5 * binomOddSum n ∧
      binomOddSum (n + 1) = binomEvenSum n + binomOddSum n := by
  constructor
  · unfold binomEvenSum binomOddSum
    conv_lhs => rw [Finset.sum_range_succ']
    simp only [Nat.zero_mod, ↓reduceIte, Nat.choose_zero_right,
      Nat.zero_div, pow_zero, mul_one, Nat.choose_succ_succ]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
            if (k + 1) % 2 = 0 then (Nat.choose n k + Nat.choose n (k + 1)) * 5 ^ ((k + 1) / 2)
            else 0) =
          (∑ k ∈ Finset.range (n + 1),
            if (k + 1) % 2 = 0 then Nat.choose n (k + 1) * 5 ^ ((k + 1) / 2) else 0) +
          5 * (∑ k ∈ Finset.range (n + 1),
            if k % 2 = 1 then Nat.choose n k * 5 ^ (k / 2) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : (k + 1) % 2 = 0
      · have hk1 : k % 2 = 1 := by omega
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        simp only [hk, hk1, ↓reduceIte, hdiv, pow_succ]
        ring
      · have hk1 : k % 2 ≠ 1 := by omega
        simp [hk, hk1]
    rw [hsplit]
    have hreass :
        (∑ k ∈ Finset.range (n + 1),
            if (k + 1) % 2 = 0 then Nat.choose n (k + 1) * 5 ^ ((k + 1) / 2) else 0) + 1 =
          ∑ j ∈ Finset.range (n + 1),
            if j % 2 = 0 then Nat.choose n j * 5 ^ (j / 2) else 0 := by
      conv_lhs =>
        lhs
        rw [Finset.sum_range_succ]
      have htop : (if (n + 1) % 2 = 0 then Nat.choose n (n + 1) * 5 ^ ((n + 1) / 2) else 0) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, ite_self]
      rw [htop, add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      simp
    linarith
  · unfold binomOddSum binomEvenSum
    conv_lhs => rw [Finset.sum_range_succ']
    have h0 : (if 0 % 2 = 1 then Nat.choose (n + 1) 0 * 5 ^ (0 / 2) else 0) = 0 := by simp
    rw [h0, add_zero]
    simp only [Nat.choose_succ_succ]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
            if (k + 1) % 2 = 1 then (Nat.choose n k + Nat.choose n (k + 1)) * 5 ^ ((k + 1) / 2)
            else 0) =
          (∑ k ∈ Finset.range (n + 1),
            if k % 2 = 0 then Nat.choose n k * 5 ^ (k / 2) else 0) +
          (∑ k ∈ Finset.range (n + 1),
            if (k + 1) % 2 = 1 then Nat.choose n (k + 1) * 5 ^ ((k + 1) / 2) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : (k + 1) % 2 = 1
      · have hk0 : k % 2 = 0 := by omega
        have hdiv : (k + 1) / 2 = k / 2 := by omega
        simp only [hk, hk0, ↓reduceIte, hdiv]
        ring
      · have hk0 : k % 2 ≠ 0 := by omega
        simp [hk, hk0]
    rw [hsplit]
    have hreass :
        (∑ k ∈ Finset.range (n + 1),
            if (k + 1) % 2 = 1 then Nat.choose n (k + 1) * 5 ^ ((k + 1) / 2) else 0) =
          ∑ j ∈ Finset.range (n + 1),
            if j % 2 = 1 then Nat.choose n j * 5 ^ (j / 2) else 0 := by
      conv_lhs => rw [Finset.sum_range_succ]
      have htop : (if (n + 1) % 2 = 1 then Nat.choose n (n + 1) * 5 ^ ((n + 1) / 2) else 0) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, ite_self]
      rw [htop, add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      simp
    rw [hreass]

/-- 纯自然数无根号 Binet 恒等式：
`2^n * lucas n = 2 * binomEvenSum n` 且 `2^n * Nat.fib n = 2 * binomOddSum n`。 -/
theorem pow_two_mul_lucas_and_fib_eq_binom :
    ∀ n : ℕ,
      2 ^ n * lucas n = 2 * binomEvenSum n ∧
        2 ^ n * Nat.fib n = 2 * binomOddSum n
  | 0 => by decide
  | n + 1 => by
      rcases pow_two_mul_lucas_and_fib_eq_binom n with ⟨ihL, ihF⟩
      rcases binomEvenOdd_succ n with ⟨hE, hO⟩
      have hL1 := two_mul_lucas_succ n
      have hF1 := two_mul_fib_succ n
      constructor
      · calc
          2 ^ (n + 1) * lucas (n + 1)
              = 2 ^ n * (2 * lucas (n + 1)) := by rw [pow_succ]; ring
          _ = 2 ^ n * (lucas n + 5 * Nat.fib n) := by rw [hL1]
          _ = (2 ^ n * lucas n) + 5 * (2 ^ n * Nat.fib n) := by ring
          _ = 2 * binomEvenSum n + 5 * (2 * binomOddSum n) := by rw [ihL, ihF]
          _ = 2 * (binomEvenSum n + 5 * binomOddSum n) := by ring
          _ = 2 * binomEvenSum (n + 1) := by rw [hE]
      · calc
          2 ^ (n + 1) * Nat.fib (n + 1)
              = 2 ^ n * (2 * Nat.fib (n + 1)) := by rw [pow_succ]; ring
          _ = 2 ^ n * (lucas n + Nat.fib n) := by rw [hF1]
          _ = (2 ^ n * lucas n) + (2 ^ n * Nat.fib n) := by ring
          _ = 2 * binomEvenSum n + 2 * binomOddSum n := by rw [ihL, ihF]
          _ = 2 * (binomEvenSum n + binomOddSum n) := by ring
          _ = 2 * binomOddSum (n + 1) := by rw [hO]

/-- 对奇素数 `p ≥ 7`，在 `ZMod p` 中有 `(lucas p : ZMod p) = 1` 且 `(Nat.fib p : ZMod p) = (jacobiSym 5 p : ZMod p)`。 -/
theorem lucas_and_fib_prime_zmod {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (lucas p : ZMod p) = 1 ∧ (Nat.fib p : ZMod p) = (jacobiSym 5 p : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_mod2 : p % 2 = 1 := by
    rcases hp.odd_of_ne_two (by omega) with ⟨k, hk⟩
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have h2_pow : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
  rcases pow_two_mul_lucas_and_fib_eq_binom p with ⟨hL_nat, hF_nat⟩
  -- 计算 (binomEvenSum p : ZMod p) = 1
  have hEven_zmod : (binomEvenSum p : ZMod p) = 1 := by
    unfold binomEvenSum
    rw [Finset.sum_range_succ']
    have h0_nat : (if 0 % 2 = 0 then Nat.choose p 0 * 5 ^ (0 / 2) else 0) = 1 := by simp
    rw [h0_nat]
    push_cast
    have hrest_zero : (∑ k ∈ Finset.range p,
        (if (k + 1) % 2 = 0 then (Nat.choose p (k + 1) : ZMod p) * 5 ^ ((k + 1) / 2) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      by_cases hkp : k + 1 = p
      · rw [hkp]
        have hp_even_false : p % 2 ≠ 0 := by omega
        simp [hp_even_false]
      · split_ifs
        · have h0 : (Nat.choose p (k + 1) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr (hp.dvd_choose_self (by omega) (by omega))
          rw [h0, zero_mul]
        · rfl
    rw [hrest_zero, zero_add]
  -- 计算 (binomOddSum p : ZMod p) = (jacobiSym 5 p : ZMod p)
  have hOdd_zmod : (binomOddSum p : ZMod p) = (jacobiSym 5 p : ZMod p) := by
    unfold binomOddSum
    rw [Finset.sum_range_succ]
    simp only [hp_mod2, ↓reduceIte, Nat.choose_self, one_mul]
    push_cast
    have hrest_zero : (∑ x ∈ Finset.range p,
        (if x % 2 = 1 then (Nat.choose p x : ZMod p) * 5 ^ (x / 2) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      by_cases hx0 : x = 0
      · subst hx0; simp
      · split_ifs
        · have h0 : (Nat.choose p x : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr (hp.dvd_choose_self hx0 hx)
          rw [h0, zero_mul]
        · rfl
    rw [hrest_zero, zero_add]
    rw [← jacobiSym.legendreSym.to_jacobiSym p 5, legendreSym.eq_pow p 5]
    norm_cast
  constructor
  · have hLz := congrArg (Nat.cast : ℕ → ZMod p) hL_nat
    push_cast at hLz
    rw [h2_pow, hEven_zmod] at hLz
    exact mul_left_cancel₀ h2_ne hLz
  · have hFz := congrArg (Nat.cast : ℕ → ZMod p) hF_nat
    push_cast at hFz
    rw [h2_pow, hOdd_zmod] at hFz
    exact mul_left_cancel₀ h2_ne hFz

/-- **经典 Fibonacci 整除定律**：对任意素数 `p ≥ 7`，有
`p ∣ Nat.fib (Int.toNat ((p : ℤ) - jacobiSym 5 p))`！ -/
theorem prime_dvd_fib_sub_jacobi_five {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    p ∣ Nat.fib (Int.toNat ((p : ℤ) - jacobiSym 5 p)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases lucas_and_fib_prime_zmod hp hp7 with ⟨hLp, hFp⟩
  have h5_ne : ((5 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
    have : p ≤ 5 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hdich := legendreSym.eq_one_or_neg_one p h5_ne
  rw [jacobiSym.legendreSym.to_jacobiSym p 5] at hdich
  rcases hdich with h1 | hm1
  · -- 情形 1：jacobiSym 5 p = 1，指标为 p - 1
    rw [h1]
    have htoNat : Int.toNat ((p : ℤ) - 1) = p - 1 := by omega
    rw [htoNat, ← ZMod.natCast_eq_zero_iff]
    have hp_eq : p = (p - 1) + 1 := by omega
    have hL_step := congrArg (Nat.cast : ℕ → ZMod p) (two_mul_lucas_succ (p - 1))
    have hF_step := congrArg (Nat.cast : ℕ → ZMod p) (two_mul_fib_succ (p - 1))
    rw [← hp_eq] at hL_step hF_step
    push_cast at hL_step hF_step
    rw [hLp] at hL_step
    rw [h1] at hFp
    push_cast at hFp
    rw [hFp] at hF_step
    have h4F : (4 : ZMod p) * (Nat.fib (p - 1) : ZMod p) = 0 := by
      calc
        (4 : ZMod p) * (Nat.fib (p - 1) : ZMod p)
            = ((lucas (p - 1) : ZMod p) + 5 * (Nat.fib (p - 1) : ZMod p)) -
                ((lucas (p - 1) : ZMod p) + (Nat.fib (p - 1) : ZMod p)) := by ring
        _ = 2 * 1 - 2 * 1 := by rw [← hL_step, ← hF_step]
        _ = 0 := by ring
    have h4_ne : (4 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
      have : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    exact (mul_eq_zero.mp h4F).resolve_left h4_ne
  · -- 情形 2：jacobiSym 5 p = -1，指标为 p + 1
    rw [hm1]
    have htoNat : Int.toNat ((p : ℤ) - (-1)) = p + 1 := by omega
    rw [htoNat, ← ZMod.natCast_eq_zero_iff]
    have hF_step := congrArg (Nat.cast : ℕ → ZMod p) (two_mul_fib_succ p)
    push_cast at hF_step
    rw [hLp, hFp, hm1] at hF_step
    push_cast at hF_step
    rw [add_neg_cancel] at hF_step
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      omega
    exact (mul_eq_zero.mp hF_step).resolve_left h2_ne

/-- **定理 2(b)（`pellLucasHalf m` 的每个单重素因子均满足经典精确 non-Wall–Sun–Sun 性质）**：
若 `m ≥ 1`，`p ∈ (pellLucasHalf m).primeFactors` 且 `(pellLucasHalf m).factorization p = 1`，
则 `IsNonWallSunSunPrime p` 无条件成立！ -/
theorem isNonWallSunSunPrime_of_simple_factor_pellLucasHalf {m p : ℕ} (hm : 1 ≤ m)
    (hp_mem : p ∈ (pellLucasHalf m).primeFactors)
    (hp_fac : (pellLucasHalf m).factorization p = 1) :
    IsNonWallSunSunPrime p := by
  rcases simple_factor_pellLucasHalf_fib_twelve hm hp_mem hp_fac with
    ⟨hp, hp7, hp_dvd_F12, hnot_sq_F12⟩
  refine ⟨hp, by omega, by omega, ?_⟩
  let K : ℕ := Int.toNat ((p : ℤ) - jacobiSym 5 p)
  intro hsq_FK
  -- 1. K ∈ {p - 1, p + 1}，故 1 ≤ K ≤ p + 1，且 p ∣ Nat.fib K
  have hK_bounds : 1 ≤ K ∧ K ≤ p + 1 := by
    rcases jacobiSym.trichotomy 5 p with h0 | h1 | hm1 <;>
      dsimp [K] <;> omega
  have hp_dvd_FK : p ∣ Nat.fib K := prime_dvd_fib_sub_jacobi_five hp hp7
  -- 2. 取 g = gcd(12m, K)，由强整除性 Nat.fib_gcd 得 p ∣ Nat.fib g，从而 3 ≤ g
  let g : ℕ := Nat.gcd (12 * m) K
  have hp_dvd_Fg : p ∣ Nat.fib g := by
    dsimp [g]
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hp_dvd_F12 hp_dvd_FK
  have hg3 : 3 ≤ g := by
    by_contra hlt
    have hg_cases : g = 0 ∨ g = 1 ∨ g = 2 := by omega
    rcases hg_cases with h0 | h1 | h2
    · have : K = 0 := Nat.eq_zero_of_gcd_eq_zero_right h0
      omega
    · rw [h1, Nat.fib_one] at hp_dvd_Fg
      have : p ≤ 1 := Nat.le_of_dvd (by norm_num) hp_dvd_Fg
      omega
    · rw [h2, Nat.fib_two] at hp_dvd_Fg
      have : p ≤ 1 := Nat.le_of_dvd (by norm_num) hp_dvd_Fg
      omega
  -- 3. 令 r = K / g，则 K = g * r 且 1 ≤ r < p，故 p ∤ r 且 p ∤ lucas g
  let r : ℕ := K / g
  have hg_dvd_K : g ∣ K := Nat.gcd_dvd_right (12 * m) K
  have hK_eq : K = g * r := (Nat.mul_div_cancel' hg_dvd_K).symm
  have hr_bounds : 1 ≤ r ∧ r < p := by
    have hr_ge1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0, mul_zero] at hK_eq
        have hK1 := hK_bounds.1
        linarith
      · exact hr_pos
    have h3r : 3 * r ≤ p + 1 :=
      calc
        3 * r ≤ g * r := Nat.mul_le_mul_right r hg3
        _ = K := hK_eq.symm
        _ ≤ p + 1 := hK_bounds.2
    exact ⟨hr_ge1, by linarith⟩
  have hnot_p_r : ¬ (p : ℤ) ∣ (r : ℤ) := by
    intro hdvd
    have hr_pos : 0 < r := hr_bounds.1
    have hr_lt : r < p := hr_bounds.2
    have hple : p ≤ r := Nat.le_of_dvd hr_pos (Int.natCast_dvd_natCast.mp hdvd)
    linarith
  have hnot_p_Lg : ¬ (p : ℤ) ∣ (lucas g : ℤ) := by
    intro hdvd_Lg
    have hpell_g := lucas_sq_sub_five_fib_sq_int g
    have hdvd_Lsq : (p : ℤ) ∣ (lucas g : ℤ) ^ 2 :=
      dvd_trans hdvd_Lg (dvd_pow_self _ (by norm_num))
    have hdvd_5Fsq : (p : ℤ) ∣ 5 * (Nat.fib g : ℤ) ^ 2 :=
      dvd_mul_of_dvd_right
        (dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd_Fg) (dvd_pow_self _ (by norm_num))) 5
    have hdvd_rhs : (p : ℤ) ∣ 4 * (-1 : ℤ) ^ g := by
      rw [← hpell_g]
      exact dvd_sub hdvd_Lsq hdvd_5Fsq
    have hdvd4 : (p : ℤ) ∣ 4 := by
      rcases Nat.even_or_odd g with ⟨s, hg_eq⟩ | ⟨s, hg_eq⟩
      · rw [hg_eq] at hdvd_rhs
        have h1 : (-1 : ℤ) ^ (s + s) = 1 := by
          have : s + s = 2 * s := by ring
          rw [this, pow_mul]; norm_num
        rw [h1, mul_one] at hdvd_rhs
        exact hdvd_rhs
      · rw [hg_eq] at hdvd_rhs
        have hm1 : (-1 : ℤ) ^ (2 * s + 1) = -1 := by
          rw [pow_add, pow_mul]; norm_num
        rw [hm1] at hdvd_rhs
        exact dvd_neg.mp (by simpa using hdvd_rhs)
    have : p ≤ 4 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd4)
    omega
  -- 4. 应用 LTE 引理得 p^2 ∣ Nat.fib g，进而 p^2 ∣ Nat.fib (12 * m)，矛盾！
  have hlte := sq_dvd_fib_mul_sub_lte hp_dvd_Fg hr_bounds.1
  rw [← hK_eq] at hlte
  have hsq_FK_int : (p : ℤ) ^ 2 ∣ 2 ^ (r - 1) * (Nat.fib K : ℤ) := by
    have : (p : ℤ) ^ 2 ∣ (Nat.fib K : ℤ) := by exact_mod_cast hsq_FK
    exact dvd_mul_of_dvd_right this _
  have hsq_prod : (p : ℤ) ^ 2 ∣ ((r : ℤ) * (lucas g : ℤ) ^ (r - 1)) * (Nat.fib g : ℤ) := by
    have hsub := dvd_sub hsq_FK_int hlte
    have halg : 2 ^ (r - 1) * (Nat.fib K : ℤ) -
        (2 ^ (r - 1) * (Nat.fib K : ℤ) -
          (r : ℤ) * (lucas g : ℤ) ^ (r - 1) * (Nat.fib g : ℤ)) =
        ((r : ℤ) * (lucas g : ℤ) ^ (r - 1)) * (Nat.fib g : ℤ) := by ring
    rwa [halg] at hsub
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_p_coeff : ¬ (p : ℤ) ∣ ((r : ℤ) * (lucas g : ℤ) ^ (r - 1)) := by
    intro hdvd
    rcases hp_int.dvd_or_dvd hdvd with hr_dvd | hL_pow
    · exact hnot_p_r hr_dvd
    · exact hnot_p_Lg (hp_int.dvd_of_dvd_pow hL_pow)
  rcases hsq_prod with ⟨u, hu⟩
  have hdvd_Fg1 : (p : ℤ) ∣ (Nat.fib g : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd_Fg
  rcases hdvd_Fg1 with ⟨v, hv⟩
  have hcancel : ((r : ℤ) * (lucas g : ℤ) ^ (r - 1)) * v = (p : ℤ) * u := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
    calc
      (p : ℤ) * (((r : ℤ) * (lucas g : ℤ) ^ (r - 1)) * v)
          = ((r : ℤ) * (lucas g : ℤ) ^ (r - 1)) * (Nat.fib g : ℤ) := by rw [hv]; ring
      _ = (p : ℤ) * ((p : ℤ) * u) := by rw [hu]; ring
  have hdvd_v : (p : ℤ) ∣ v :=
    (hp_int.dvd_or_dvd ⟨u, hcancel⟩).resolve_left hnot_p_coeff
  rcases hdvd_v with ⟨w, hw⟩
  have hsq_Fg_int : (p : ℤ) ^ 2 ∣ (Nat.fib g : ℤ) := ⟨w, by rw [hv, hw]; ring⟩
  have hsq_Fg : p ^ 2 ∣ Nat.fib g := by exact_mod_cast hsq_Fg_int
  have hg_dvd_12m : g ∣ 12 * m := Nat.gcd_dvd_left (12 * m) K
  exact hnot_sq_F12 (dvd_trans hsq_Fg (Nat.fib_dvd g (12 * m) hg_dvd_12m))

/- ## 5. 主定理：EMW 谱高下界无条件蕴含无穷多 non-Wall–Sun–Sun 素数 -/

/-- **核心主定理 (`infinite_nonWallSunSunPrimes_of_EMW`)**：
若 `EMWSpectralBound χ C` 成立，则经典 non-Wall–Sun–Sun 素数集合 `{ p : ℕ | IsNonWallSunSunPrime p }` 无穷！ -/
theorem infinite_nonWallSunSunPrimes_of_EMW {χ C : ℝ} (hEMW : EMWSpectralBound χ C) :
    { p : ℕ | IsNonWallSunSunPrime p }.Infinite := by
  rcases hEMW with ⟨hχ, hC, hspec⟩
  intro hfin
  -- 若 non-Wall–Sun–Sun 素数集有限，记其有限集为 F，所有元素乘积为 M_prod ≥ 1
  let F : Finset ℕ := hfin.toFinset
  let M_prod : ℕ := ∏ q ∈ F, q
  have hF_one_le : ∀ q ∈ F, 1 ≤ q := by
    intro q hq
    have hq_mem : IsNonWallSunSunPrime q := (hfin.mem_toFinset.mp hq)
    exact hq_mem.1.pos
  have hM_pos : 1 ≤ M_prod := Finset.one_le_prod' hF_one_le
  -- 对一切 m ≥ 1，simplePrimeProd (pellLucasHalf m) ≤ M_prod
  have hN_prod_le : ∀ {m : ℕ}, 1 ≤ m → simplePrimeProd (pellLucasHalf m) ≤ M_prod := by
    intro m hm
    apply prod_le_prod_of_subset_one_le _ hF_one_le
    intro p hp_mem
    simp only [Finset.mem_filter] at hp_mem
    rw [hfin.mem_toFinset]
    exact isNonWallSunSunPrime_of_simple_factor_pellLucasHalf hm hp_mem.1 hp_mem.2
  -- 结合 simplePrimeProd (pellLucasHalf m ^ 2 - 1) ≤ 5 与 EMWSpectralBound 导出关于 m 的一致上界矛盾
  let B : ℝ := max 1 (5 * (M_prod : ℝ) * C)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let L : ℝ := Real.exp (Real.log B / χ)
  let m₀ : ℕ := Nat.ceil L + 1
  have hm₀_ge1 : 1 ≤ m₀ := by omega
  have hNm₀_ge9 : 9 ≤ pellLucasHalf m₀ := nine_le_pellLucasHalf hm₀_ge1
  have hNm₀_ge2 : 2 ≤ pellLucasHalf m₀ := by omega
  -- 1. 来自 EMW 的下界：(pellLucasHalf m₀ : ℝ) ^ χ ≤ B
  have hspec_m₀ := hspec (pellLucasHalf m₀) hNm₀_ge2
  have hupper_prod :
      (simplePrimeProd (pellLucasHalf m₀) : ℝ) *
          (simplePrimeProd (pellLucasHalf m₀ ^ 2 - 1) : ℝ) ≤
        5 * (M_prod : ℝ) := by
    have h1 : (simplePrimeProd (pellLucasHalf m₀) : ℝ) ≤ (M_prod : ℝ) := by
      exact_mod_cast hN_prod_le hm₀_ge1
    have h2 : (simplePrimeProd (pellLucasHalf m₀ ^ 2 - 1) : ℝ) ≤ 5 := by
      exact_mod_cast simplePrimeProd_pellLucasHalf_sq_sub_one_le_five hm₀_ge1
    have h1_nn : 0 ≤ (simplePrimeProd (pellLucasHalf m₀) : ℝ) := Nat.cast_nonneg _
    have hM_nn : 0 ≤ (M_prod : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hrpow_le_B : ((pellLucasHalf m₀ : ℕ) : ℝ) ^ χ ≤ B := by
    have hdiv : ((pellLucasHalf m₀ : ℕ) : ℝ) ^ χ / C ≤ 5 * (M_prod : ℝ) :=
      le_trans hspec_m₀ hupper_prod
    have hmul : ((pellLucasHalf m₀ : ℕ) : ℝ) ^ χ ≤ 5 * (M_prod : ℝ) * C :=
      (div_le_iff₀ hC).mp hdiv
    exact le_trans hmul (le_max_right _ _)
  -- 2. 取对数再取指数得 (pellLucasHalf m₀ : ℝ) ≤ L，与 9 * m₀ > L 矛盾！
  have hN_pos_real : 0 < ((pellLucasHalf m₀ : ℕ) : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hN_pos_real] at hrpow_le_B
  have hlog_mul : Real.log ((pellLucasHalf m₀ : ℕ) : ℝ) * χ ≤ Real.log B := by
    have := Real.log_le_log (Real.exp_pos _) hrpow_le_B
    rwa [Real.log_exp] at this
  have hlog_le : Real.log ((pellLucasHalf m₀ : ℕ) : ℝ) ≤ Real.log B / χ :=
    (le_div_iff₀ hχ).mpr hlog_mul
  have hN_le_L : ((pellLucasHalf m₀ : ℕ) : ℝ) ≤ L := by
    rw [← Real.exp_log hN_pos_real]
    exact Real.exp_le_exp.mpr hlog_le
  have h9m₀_le : 9 * (m₀ : ℝ) ≤ ((pellLucasHalf m₀ : ℕ) : ℝ) := by
    exact_mod_cast nine_mul_le_pellLucasHalf hm₀_ge1
  have hm₀_gt_L : L < (m₀ : ℝ) := by
    have hceil : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have hcast : (m₀ : ℝ) = (Nat.ceil L : ℝ) + 1 := by
      dsimp [m₀]; push_cast; rfl
    linarith
  have hL_pos : 0 < L := Real.exp_pos _
  linarith

end PellAbsorptionWallSunSun

/- ## 6. 公理依赖审计 (`#print axioms`) -/

#print axioms PellAbsorptionWallSunSun.lucas_six_mul_sq_sub_four
#print axioms PellAbsorptionWallSunSun.two_dvd_lucas_six_mul
#print axioms PellAbsorptionWallSunSun.four_dvd_fib_six_mul
#print axioms PellAbsorptionWallSunSun.nine_le_pellLucasHalf
#print axioms PellAbsorptionWallSunSun.odd_pellLucasHalf
#print axioms PellAbsorptionWallSunSun.pellLucasHalf_sq_sub_one
#print axioms PellAbsorptionWallSunSun.simplePrimeProd_pellLucasHalf_sq_sub_one_le_five
#print axioms PellAbsorptionWallSunSun.simple_factor_pellLucasHalf_fib_twelve
#print axioms PellAbsorptionWallSunSun.sq_dvd_fib_mul_sub_lte
#print axioms PellAbsorptionWallSunSun.prime_dvd_fib_sub_jacobi_five
#print axioms PellAbsorptionWallSunSun.isNonWallSunSunPrime_of_simple_factor_pellLucasHalf
#print axioms PellAbsorptionWallSunSun.infinite_nonWallSunSunPrimes_of_EMW
