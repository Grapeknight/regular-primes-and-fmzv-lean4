# 正则素数独立研究 — Lean 4 形式化验证代码库 (`lean/`)

> **AI 形式化引擎标注**：本目录下全部 **15 个纯 Mathlib 核心模块**（共 **22,319 行** Lean 4 源码，**225 条** `#print axioms` 审计定理）均使用 **Gemini Carbon** 构建并通过内核级验证。

## 1. 设计原则与严苛证明红线

- **100% 纯 `Mathlib` 跨平台可移植性**：全部 15 个核心模块与总入口 `RegularPrimesIndependent.lean` 仅依赖标准 `Mathlib`（`v4.33.1`，见仓库根目录 [`../lakefile.toml`](../lakefile.toml) 与 [`../lean-toolchain`](../lean-toolchain)），支持在任意操作系统上通过 `lake exe cache get && lake build` 一键编译（与本地 `FormalConjectures` / `OMAStatements` 的可选 `rfl` 对齐核验已解耦至伴随文件 `UpstreamAlignment.lean`）。
- **零外部写入污染**：本地快速审计脚本 `verify_lean.ps1` 仅通过 `LEAN_PATH` 只读挂载预编译 `.olean` 缓存，并将自有编译缓存统一封闭输出至 `lean/build/`。
- **严格证明红线**：
  - 编译器强制开启 `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`；
  - 静态扫描拒绝 `sorry`、`admit`、`native_decide` 与自定义 `axiom`；
  - 动态解析 `#print axioms` 输出，仅允许依赖标准公理集 `{propext, Classical.choice, Quot.sound}`。

## 2. 使用方法（支持标准 Lake 与独立审计脚本双模式）

### 方式一：标准跨平台 Lake 编译（推荐 GitHub 克隆用户使用）

在仓库根目录执行：

```bash
# 拉取预编译 Mathlib4 v4.33.1 缓存
lake exe cache get

# 编译全部 15 个核心模块及总入口 RegularPrimesIndependent
lake build
```

### 方式二：静态零 `sorry` 扫描与 `#print axioms` 动态公理白名单审计脚本（PowerShell 7+）

```powershell
# 默认按依赖顺序全量编译并审计全部 15 个核心模块 + 总入口 RegularPrimesIndependent.lean
pwsh -NoProfile -ExecutionPolicy Bypass -File ./lean/verify_lean.ps1

# 验证指定模块（支持单个或多个文件，按依赖顺序传入）
pwsh -NoProfile -ExecutionPolicy Bypass -File ./lean/verify_lean.ps1 IndependentTargets.lean RegularPrimesIndependent.lean

# 仅做内存类型检查与公理审计，不输出 .olean 文件
pwsh -NoProfile -ExecutionPolicy Bypass -File ./lean/verify_lean.ps1 -NoOlean IndependentTargets.lean
```

## 3. 模块清单（15 大核心模块 + 总入口 `RegularPrimesIndependent.lean`）

### `IndependentTargets.lean` — 纯 Mathlib 核心目标定义与基础桥接模块

1. **纯 Mathlib 核心目标定义**（与上游 `FormalConjectures.Wikipedia.RegularPrimes` 及 OEIS `A000928` 声明的编译期 `rfl` 对齐见可选伴随模块 `UpstreamAlignment.lean`）：
   - 定义类群版 `IsRegularPrime`、`regularPrimes`、`irregularPrimes`、`RegularPrimeConjecture` 以及伯努利判别版 `IsIrregular`、`bernoulliRegularPrimes`、`regularCount`、`RegularPrimeDensityConjecture`（目标渐近密度 `Real.exp (-1 / 2)`）。
2. **无条件基础引理与桥接定理（零 `sorry`）**：
   - `bernoulli_eq_bernoulli'_of_even`：偶数指标下 `bernoulli k = bernoulli' k`；
   - `not_isIrregular_iff_bernoulli'_criterion`：桥接 `¬ IsIrregular p` 与 Kummer 判别准则中的 `bernoulli'` 条件；
   - `infinite_bernoulliRegularPrimes_of_tendsto_ne_zero` / `infinite_bernoulliRegularPrimes_of_density`：无条件证明若正则素数比例趋于非零极限（特别地 `Real.exp (-1 / 2)`），则伯努利正则素数有无穷多个；
   - `regularPrimeConjecture_of_kummer_and_density`：在 Kummer 判别准则下，由渐近密度猜想直接推出无穷多正则素数猜想；
   - `two_mem_bernoulliRegularPrimes`、`three_mem_bernoulliRegularPrimes`、`five_mem_bernoulliRegularPrimes`：小素数 `2, 3, 5` 的无条件伯努利正则性证明。

### `WeightedRadicalReduction.lean` — 对数加权不规则度归约与一阶算术射流模块

1. **局部命中计数与正则素数刻画**：
   - `irregularIndices`、`irregIndex` 与 `primesUpTo` 定义；
   - `mem_bernoulliRegularPrimes_iff_irregIndex_eq_zero`：`p ∈ bernoulliRegularPrimes ↔ p.Prime ∧ irregIndex p = 0`。
2. **对数权重分解与素数对数倒数和发散性（纯初等自包含证明）**：
   - `indicator_irregIndex_zero_ge`：逐点不等式 `(if irregIndex p = 0 then (1 : ℝ) else 0) ≥ 1 - (irregIndex p : ℝ)`；
   - `regular_log_div_p_sum_ge` / `regular_log_div_pred_sum_ge`：`Real.log p / p` 与 `Real.log p / (p - 1)` 两种口径下的截断正则素数对数加权和下界；
   - `factorization_factorial_rec`、`pred_mul_factorization_factorial_le`、`tendsto_sum_log_div_p_atTop`、`tendsto_sum_log_div_pred_atTop`：通过阶乘素因数分解与 Legendre 赋值上界 `(p - 1) * v_p(y!) ≤ y` 无条件证明 `∑_{p ≤ y} log p / p → +∞` 及 `∑_{p ≤ y} log p / (p - 1) → +∞`；
   - `infinite_bernoulliRegularPrimes_of_unbounded_regular_sum`、`infinite_bernoulliRegularPrimes_of_unbounded_diff`、`infinite_bernoulliRegularPrimes_of_frequently_irreg_le_mul`（斜率 `c < 1`）、`infinite_bernoulliRegularPrimes_of_frequently_two_irreg_div_pred_le_mul`（归一化斜率 `C < 2`）：无条件推出 `bernoulliRegularPrimes.Infinite` 的核心归约判据族。
3. **一阶算术射流模 `p^2` 二项展开代数引理**：
   - `sq_dvd_pow_sub_first_jet_gen`、`sq_dvd_even_pow_sub_first_jet`、`prime_sq_dvd_even_pow_sub_first_jet`：对 `a = w + p * u` 与 `m ≥ 1`，无条件证明 `(p : ℤ) ^ 2 ∣ (a ^ (2 * m) - w ^ (2 * m) - 2 * m * p * w ^ (2 * m - 1) * u)`；
   - `sq_dvd_weighted_sum_even_pow_sub_first_jet`：加权线性组合的模 `p^2` 一阶射流求和同余引理。

### `EulerBernoulliRigidity.lean` — Euler 伯努利二次卷积非线性刚性与模 `p` 对称非零配对模块

1. **Euler 偶伯努利二次卷积恒等式（有理数精确恒等式）**：
   - `psTheta`、`bernoulliPowerSeries_riccati`：形式幂级数欧拉算子与二次 Riccati 微分代数方程 `X * (Θ B - B + X * B + B ^ 2) = 0`；
   - `euler_bernoulli_quadratic_convolution`：对一切 `n ≥ 2` 无条件证明
     `-(2 * n + 1 : ℚ) * bernoulli (2 * n) = ∑ j ∈ Finset.Ico 1 n, (Nat.choose (2 * n) (2 * j) : ℚ) * bernoulli (2 * j) * bernoulli (2 * (n - j))`。
2. **模素数 `p` 极点边界二次闭合同余定理**：
   - `IsLocalInt`、`IsLocalZeroMod`、`isLocalInt_bernoulli_of_lt`、`isLocalZeroMod_neg_mul_bernoulli_sub_one`：基于 `Bernoulli.vonStaudt_clausen` 导出的内部指标 `p`-局部整性与极点残数 `-(p : ℚ) * bernoulli (p - 1) ≡ 1 (mod p)`；
   - `dvd_choose_pred_sub_neg_one_pow`、`dvd_choose_pred_even_sub_one`：二项式系数同余 `Nat.choose (p - 1) (2 * j) ≡ 1 [ZMOD p]`；
   - `isLocalZeroMod_boundary_quadratic_closure`、`dvd_num_boundary_quadratic_closure`、`coprime_den_boundary_quadratic_closure`：对素数 `p ≥ 5`，`∑ j ∈ Finset.Ico 1 ((p - 1) / 2), bernoulli (2 * j) * bernoulli (p - 1 - 2 * j) - 1` 分母与 `p` 互素且既约分子被 `(p : ℤ)` 整除。
3. **对称非零配对存在定理与不规则度刚性上界**：
   - `exists_symmetric_nondivisible_bernoulli_pair`：对素数 `p ≥ 5`，必存在 `j ∈ Finset.Ico 1 ((p - 1) / 2)` 使 `B_{2j}` 与 `B_{p - 1 - 2j}` 的分子均不被 `p` 整除；
   - `irregIndex_add_one_le_of_ge_five`：对一切素数 `p ≥ 5` 有 `irregIndex p + 1 ≤ (p - 3) / 2`；
   - `irregIndex_add_two_le_of_mod_four_eq_three`、`irregIndex_le_sub_two_of_mod_four_eq_three`：当 `p ≡ 3 [MOD 4]` 且 `p ≥ 7` 时无条件有 `irregIndex p + 2 ≤ (p - 3) / 2` 及 `irregIndex p ≤ (p - 3) / 2 - 2`。

### `ArithmeticJetBernoulli.lean` — 一阶算术射流（Fermat/Witt 商）与平移周期块伯努利幂矩模块

1. **特征 0 无分支一阶算术射流与模 `p^2` 逐点展开**：
   - `fermatJet`、`dvd_sub_pow_prime`、`eq_pow_add_mul_fermatJet`：对一切整数 `a : ℤ` 建立无分支恒等式 `a = a ^ p + (p : ℤ) * fermatJet p a`；
   - `sq_dvd_even_pow_sub_pow_prime_raw`、`sq_dvd_jet_derivative_replacement`、`sq_dvd_even_pow_sub_pow_two_mul_prime_sub_jet`：对 `k ≥ 1` 无条件证明 `(p : ℤ) ^ 2 ∣ (a ^ (2 * k) - a ^ (2 * k * p) - 2 * (k : ℤ) * (p : ℤ) * a ^ (2 * k - 1) * fermatJet p a)`。
2. **任意平移周期块 `[m * p + 1, (m + 1) * p]` 上的射流伯努利幂矩定理**：
   - `sq_dvd_sum_Ico_pow_two_mul_prime`、`sq_dvd_block_sum_pow_two_mul_prime`：模 `p^2` Teichmüller `2 * k * p` 次幂和在任意平移周期块上精确消失；
   - `sq_dvd_block_even_pow_sum_sub_range_sum`：任意平移块偶次幂和模 `p^2` 关于 `m : ℤ` 的平移不变性；
   - `isLocalZeroMod_faulhaber_range_div_prime`：Kummer 范围 `2 * k ≤ p - 3` 内的 Faulhaber 局部整展开；
   - `isLocalZeroMod_fermatJet_moment_sub_bernoulli_div`：对任意素数 `p ≥ 5`、`1 ≤ k` 且 `2 * k ≤ p - 3` 及任意 `m : ℤ`，证明平移周期块射流矩模 `p` 精确等于 `bernoulli (2 * k) / (2 * k)`。
3. **特征 0 算术射流正则素数判别准则**：
   - `dvd_fermatJet_moment_iff_dvd_bernoulli_num`、`mem_bernoulliRegularPrimes_iff_fermatJet_moment_not_dvd`、`mem_bernoulliRegularPrimes_iff_forall_block_fermatJet_moment_not_dvd`：奇素数 `p ≥ 5` 是伯努利正则素数当且仅当任一（或一切）平移块上的所有整数射流矩均不被 `(p : ℤ)` 整除。

### `HankelRunLengthRigidity.lean` — 指数归一化伯努利 Hankel 超阶乘闭合公式与连续游程硬禁戒模块

1. **通用倒数形式幂级数的 Hankel 拉链双引理（引理 1.4，任意交换环 `R` 通用）**：
   - `lowerToeplitz`、`det_lowerToeplitz`、`lowerToeplitz_mul_eq_one`：单位下三角 Toeplitz 矩阵求逆与行列式；
   - `det_hankel_shift_one_eq`：等维翻转恒等式 `det (coeff (i + k + 1) A) = (-1)^d * det (coeff (i + k + 1) B)`；
   - `det_hankel_shift_zero_eq_shift_two`：降维剥壳恒等式 `det (coeff (i + k) A) = (-1)^d * det (coeff (i + k + 2) B)`。
2. **双曲 Lambert 级数三项递推与指数归一化伯努利 Hankel 超阶乘闭合公式（引理 1.5 & 定理 1.6(1)）**：
   - `lambertA_sub_succ`、`lambertA_sub_of_pos`、`lambertA_one_mul_evenBernoulliPS`：双曲形式幂级数族三项递推与偶伯努利生成函数分解；
   - `det_bernoulliEvenCoeff_shift_one`（式 1.9）与 `det_bernoulliEvenCoeff_shift_two`（式 1.10）：`s = 1` 与 `s = 2` 指数归一化伯努利 Hankel 行列式的超阶乘闭合公式；
   - `det_shift_one_mul_invDetShift1Nat`、`det_shift_two_mul_invDetShift2Int`、`prime_le_max_five_of_dvd_invDetShift2Nat`：其倒数为精确非零整数且全部素因子不超过 `max 5 (4 * d + 1)`。
3. **加强版不规则指标连续游程硬禁戒定理（定理 1.7）**：
   - `localSubring`、`localModPHom`：`ℚ` 的 `p`-局部整子环 `ℤ_{(p)}` 与剩余域环同态 `π_p : ℤ_{(p)} →+* ZMod p`；
   - `not_forall_dvd_bernoulli_run_of_lt` 与 `not_forall_dvd_bernoulli_run_of_le_quarter`：对奇素数 `p ≥ 7` 及 `2 ≤ a ≤ ((p - 1) / 2 + 1) / 2`（或 `4 * a - 3 < p`），从 `2a` 起的连续不规则偶指标游程不可能达到 `a - 1`（即至多为 `a - 2`）；
   - `not_prime_dvd_bernoulli_six_and_eight`：对一切素数 `p`，`B_6` 与 `B_8` 的分子不可能同时被 `p` 整除。

### `DoublePrimePoleReciprocity.lean` — 双素数粘合指标 `2n = p + q - 2` 的 Euler 极点互反耦合模块

1. **粘合二项式系数精确一阶双整除（定理 3.1(1a)）**：
   - `mul_primes_dvd_choose_glue`：对满足 `5 ≤ p < q < 2 * p - 1` 的素数对 `p, q`，`p * q ∣ Nat.choose (p + q - 2) (p - 1)`；
   - `not_prime_sq_left_dvd_choose_glue`、`not_prime_sq_right_dvd_choose_glue`：`¬ (p ^ 2 ∣ Nat.choose (p + q - 2) (p - 1))` 且 `¬ (q ^ 2 ∣ Nat.choose (p + q - 2) (p - 1))`。
2. **核心互素商 `poleKernel p q` 的双模闭合残数定理（定理 3.1(1b) 式 3.1）**：
   - `dvd_poleKernel_mod_left`：`(p : ℤ) ∣ (((q : ℤ) - p) * ((q : ℤ) - p - 1) * (poleKernel p q : ℤ) - 2)`；
   - `dvd_poleKernel_mod_right`：`(q : ℤ) ∣ ((p : ℤ) * ((p : ℤ) - 1) * (poleKernel p q : ℤ) - 1)`。
3. **Euler 二次卷积极点剥离、跨周期 Kummer 同余与双模互反测试（定理 3.1(2) 式 3.2 & 3.3）**：
   - `isLocalInt_left_poleCoupling`、`isLocalInt_right_poleCoupling`、`isLocalInt_nonpole_euler_summand`、`euler_convolution_glue_split`：极点耦合项 `poleCoupling p q` 与非极点余项和 `nonPoleEulerSum p q` 均同时为 `p`-局部整与 `q`-局部整（涵盖 `2j = 2(p - 1)` 处次级边界二项式系数贡献因子 `p` 抵消一阶极点的临界情形）；
   - `isLocalZeroMod_right_poleCoupling_sub`、`isLocalZeroMod_right_poleCoupling_quot`、`isLocalZeroMod_right_mul_p_poleCoupling`：`poleCoupling p q` 模 `q` 精确编码 `-2 * B_{p - 1} / (p - 1)`；
   - `isLocalZeroMod_left_poleCoupling_bernoulli_right`、`isLocalZeroMod_left_mul_qp_poleCoupling`、`isLocalZeroMod_kummer_glue_shift`、`isLocalZeroMod_left_poleCoupling_quot`：结合一阶算术射流无条件证出跨周期 Kummer 同余 `B_{q - 1} / (q - 1) ≡ B_{q - p} / (q - p) (mod p)`，闭合 `poleCoupling p q` 模 `p` 精确编码 `-4 * B_{q - p} / (q - p)`。

### `PellAbsorptionWallSunSun.lean` — Pell 平方吸收定理：从单重素因子谱高下界到无穷多 non-Wall–Sun–Sun 素数模块

1. **显式谱高假设框架（零自定义 `axiom`）**：
   - `simplePrimeProd`：正整数单重素因子乘积 `∏_{p ∥ n} p`；
   - `EMWSpectralBound`：`openai/math` Family 385 (`EMW` Theorem 1.2(ii)) 的纯 Mathlib 命题定义；
   - `IsNonWallSunSunPrime`：奇素数 `p ≠ 5` 满足 `¬ (p ^ 2 ∣ Nat.fib (Int.toNat ((p : ℤ) - jacobiSym 5 p)))` 的经典精确定义。
2. **Lucas–Fibonacci Pell 平方吸收恒等式**：
   - `lucas_six_mul_sq_sub_four`、`two_dvd_lucas_six_mul`、`four_dvd_fib_six_mul`：`lucas (6 * m) ^ 2 - 4 = 5 * (Nat.fib (6 * m)) ^ 2`、`2 ∣ lucas (6 * m)`、`4 ∣ Nat.fib (6 * m)`；
   - `nine_le_pellLucasHalf`、`odd_pellLucasHalf`、`pellLucasHalf_sq_sub_one`、`simplePrimeProd_pellLucasHalf_sq_sub_one_le_five`：对 `pellLucasHalf m := lucas (6 * m) / 2`（`m ≥ 1`），无条件证明 `9 ≤ pellLucasHalf m`、`Odd (pellLucasHalf m)`、`pellLucasHalf m ^ 2 - 1 = 5 * (Nat.fib (6 * m) / 2) ^ 2` 及 `simplePrimeProd (pellLucasHalf m ^ 2 - 1) ≤ 5`。
3. **单重素因子蕴含经典精确 non-Wall–Sun–Sun 性质与主无穷性定理**：
   - `simple_factor_pellLucasHalf_fib_twelve`：`pellLucasHalf m` 的每个单重素因子 `p` 满足 `7 ≤ p`、`p ∣ Nat.fib (12 * m)` 且 `¬ (p ^ 2 ∣ Nat.fib (12 * m))`；
   - `sq_dvd_fib_mul_sub_lte`、`prime_dvd_fib_sub_jacobi_five`、`isNonWallSunSunPrime_of_simple_factor_pellLucasHalf`：经由 Fibonacci 模 `p^2` 升降幂引理（LTE）与纯自然数 Binet 欧拉判别准则证明每个单重素因子均满足 `IsNonWallSunSunPrime p`；
   - `infinite_nonWallSunSunPrimes_of_EMW`：无条件证明 `EMWSpectralBound χ C → { p : ℕ | IsNonWallSunSunPrime p }.Infinite`。

### `SmoothRiccatiAndHalfOrbit.lean` — 平滑伯努利/正切序列的特征 0 无分母 Riccati 卷积与广义伯努利偶素理想半整性模块

1. **平滑伯努利与正切序列的无分母二项式 Riccati 二次卷积定理（`06` 号报告定理 2.2(1)，纯形式幂级数代数证明）**：
   - `psScale`、`psScale_two_exp`、`tanhHalfPS_mul_exp_add_one`、`tanhHalfPS_riccati`：形式幂级数倍角同态与双曲正切半角级数的常系数 Riccati 微分代数方程 `2 * Θ F₂ = X * (1 - F₂ ^ 2)`；
   - `smoothBernoulli_one`（`1 / 4`）、`tangentNum_one`（`1`）；
   - `smoothBernoulli_riccati_convolution`、`tangentNum_riccati_convolution`：对一切 `k ≥ 2` 无条件证明
     `smoothBernoulli k = - ∑ i ∈ Finset.Ico 1 k, (Nat.choose (2 * k - 2) (2 * i - 1) : ℚ) * smoothBernoulli i * smoothBernoulli (k - i)` 与对应的 `tangentNum` 无分母整数二项式卷积递推。
2. **Sylvester–Lipschitz 正切数纯整性定理与奇素数极点全局清零性质（零 von Staudt–Clausen 依赖）**：
   - `exists_int_eq_tangentNum`、`exists_int_eq_mersenne_bernoulli_scaled`、`tangentNum_den_eq_one`：对一切 `k ≥ 1`，`tangentNum k` 恒为有理整数（分母恒等于 `1`）；
   - `exists_even_int_eq_tangentNum`（`k ≥ 2` 时 `2 ∣ T`）、`exists_four_dvd_int_eq_two_mul_tangentNum`（`k ≥ 2` 时偶 Genocchi 数 `4 ∣ 2 * T`）、`exists_four_dvd_int_eq_tangentNum`（`k ≥ 3` 时 `4 ∣ T`）；
   - `isLocalInt_smoothBernoulli`：对任意奇素数 `p`（`p ≠ 2`）及任意 `k ≥ 1`（即使 `(p - 1) ∣ 2 * k` 或 `p ∣ k`），`IsLocalInt p (smoothBernoulli k)` 无条件恒成立。
3. **广义伯努利和 `B_{1, χ}` 偶素理想半整性核心代数配对引理（`08` 号报告引理 2.1(2) 支撑定理）**：
   - `div_add_div_reflect_eq_pred`、`prime_div_add_div_reflect_eq_pred`、`two_dvd_div_sub_div_reflect_of_coprime_two_mul`：对奇素数 `p ≥ 3`、满足 `Nat.Coprime c (2 * p)` 的正奇数 `c` 及 `1 ≤ a ≤ (p - 1) / 2`（乃至 `1 ≤ a < p`），`c * a / p + c * (p - a) / p = c - 1` 且 `(2 : ℤ) ∣ ((c * a / p : ℤ) - (c * (p - a) / p : ℤ))`；
   - `voronoi_quotient_sum_eq_two_nsmul`、`voronoi_quotient_sum_mem_two_smul_top`、`voronoi_bernoulli_first_sum_eq_two_mul`：对取值于任意加法交换群/交换环 `R` 的模 `p` 奇映射 `χ : ℕ → R`，Voronoi 商和 `∑ a ∈ Finset.Ico 1 p, ((c * a / p : ℕ) : ℤ) • χ a` 恒等于 `(2 : ℕ) • y`（属于 `(2 : R) • ⊤`），并闭合一阶广义伯努利和 `((c : R) * χ c - 1) * ∑_{a=1}^{p-1} a χ(a) = 2 * (p * χ c * y)`。

### `RaabeWieferichQuadratic.lean` — Raabe–Parseval–Wieferich 极点二次闭合同余与 Wieferich 素数纯模 `p` 充要判据模块

1. **Eisenstein 半调和数模 `p` 同余引理（`eisenstein_half_harmonic_zmod`）**：
   - `choose_div_prime_mul_eq_choose_pred`、`choose_div_prime_zmod`：纯自然数吸收恒等式 `(Nat.choose p k / p) * k = Nat.choose (p - 1) (k - 1)` 及其 `ZMod p` 同余 `(-1)^(k - 1) * k⁻¹`；
   - `eisenstein_half_harmonic_zmod`：对任意奇素数 `p ≥ 3`，在 `ZMod p` 中无条件证明 `∑ a ∈ Finset.Icc 1 ((p - 1) / 2), ((a : ZMod p))⁻¹ = -2 * (fermatQuotTwo p : ZMod p)`。
2. **一阶除指标伯努利向量的离散傅里叶展开与消 `w_p` 倍角平移差公式（`12` 号报告式 1.8）**：
   - `bMod`、`bHat`、`ratModP_eq_localModPHom`、`bMod_eq_zero_iff_dvd_bernoulli_num`：除指标偶伯努利数 `B_{2j} / (2j)` 的局部模 `p` 约化及其不规则零点刻画；
   - `bHat_eq_fermatQuot_add_inv_add_wMod`：对素数 `p ≥ 5` 和 `1 ≤ a ≤ p - 1`，`bHat p a = q_p(a) + (2a)⁻¹ + w_p - 1`；
   - `bHat_double_sub_of_le_half` & `bHat_double_sub_of_gt_half`：左半区间 `1 ≤ a ≤ (p - 1) / 2` 上 `bHat p (2a) - bHat p a = q_p(2) - (4a)⁻¹`，右半区间 `(p - 1) / 2 + 1 ≤ a ≤ p - 1` 上 `bHat p (2a) - bHat p a = q_p(2) + (4a)⁻¹`。
3. **Raabe–Parseval–Wieferich 极点二次闭合主定理（`12` 号报告定理 1.3 式 1.7）与 Wieferich 素数判据**：
   - `raabe_parseval_wieferich_quadratic` & `raabe_parseval_wieferich_symmetric_sq`：对一切素数 `p ≥ 5`，无条件证明 `∑ j ∈ Finset.Ico 1 ((p - 1) / 2), (1 - ((2 : ZMod p) ^ (2 * j))⁻¹) * bMod p j * bMod p ((p - 1) / 2 - j) = - ((2 : ZMod p))⁻¹ * (fermatQuotTwo p : ZMod p) ^ 2`；
   - `wieferich_iff_bernoulli_quadratic_eq_zero`：对任意素数 `p ≥ 5`，`(p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ (p - 1) - 1)` **当且仅当** 上述纯模 `p` 偶伯努利二次和在 `ZMod p` 中等于 `0`；
   - `exists_second_symmetric_pair_of_wieferich`：Wieferich 素数非单对孤立刚性推论。

### `SingleChannelBp5Kernel.lean` — 单区间 `{3, 4}` 单通道幺模左零空间混合核与 `B_{p-5}` 秩亏代数基石模块

1. **单区间 `(p/4, p/3)` 的 Raabe–Faulhaber 模 `p` 精确约化定理（覆盖一切素数 `p ≥ 7`）**：
   - `S_p`（`Finset.Ioc (p / 4) (p / 3)`）、`mem_S_p_iff`、`mem_S_p_iff_of_prime_ge_five`、`card_S_p_twelve_mul_add_one`：对不被 `3, 4` 整除的素数精确等价于实数开区间 `(p/4, p/3)` 内的整数条件 `p < 4 * t ∧ 3 * t < p`，且在 `q = 12 * n + 1` 处基数恒为 `n`；
   - `bernoulli_poly_raabe_eval`、`HOddMod_eq_bernoulli`：通过形式导数降阶在 `ℚ[X]` 中无条件证明伯努利多项式的 Raabe 倍乘公式，导出单区间任意负奇次幂和 `HOddMod p k` 的模 `p` 伯努利闭合通项；
   - `H3Mod_eq_five_bernoulli`、`H5Mod_eq_seventyFive_bernoulli`、`H5Mod_eq_zero_iff_dvd_bernoulli_sub_five`、`H3Mod_eq_zero_iff_dvd_bernoulli_sub_three`：对一切素数 `p ≥ 7` 无条件证明 `H3Mod p = 5 * ratModP p (bernoulli (p - 3))`、`H5Mod p = 75 * ratModP p (bernoulli (p - 5))` 及 `H5Mod p = 0 ↔ (p : ℤ) ∣ (bernoulli (p - 5)).num`。
2. **非对称阶池 `{1,2,3,4} × {1,2}` 的幺模对合消-`C_3` 与满核心秩-`C_5` 定理（`13` 号报告定理 2.1(1)）**：
   - `lowC3Matrix`、`lowC3Matrix_core_block`、`lowC3Matrix_outer_apply`、`lowC3Matrix_mul_self`、`det_lowC3Matrix`、`abs_det_lowC3Matrix`、`isUnit_det_lowC3Matrix`：低阶 `C_3` 留数矩阵自逆（`M * M = 1`）且行列式恒等于 `(-1)^m1`（`|M.det| = 1`）；
   - `residueCk`、`residueCk_of_lt`、`C3Low_eq_lowC3MatrixQ`、`PhiMatrix`、`PhiMatrix_outer_eq_zero`、`UMixCombine`：真实有理部分分式总留数算子与零求逆分母的左零空间混合核行组合；
   - `C3Mix_eq_zero`、`CkMix_eq_zero_of_ge_seven`、`C5Mix_eq_zero_outside_core`、`C5MixCore_mul_self`、`det_C5MixCore`、`isUnit_det_C5MixCore`：无条件证明混合核总三阶留数矩阵 `C3Mix m1 m2 = 0`、一切 `k ≥ 7` 留数矩阵为 `0`，且五阶留数矩阵核心 `2 * m1 × 2 * m1` 子块自逆、行列式为 `(-1)^m1 ≠ 0`（满核心秩 `2 * m1`）。
3. **单通道（`κ = 1`）模 `p` 秩坍缩高幂次整除引理（`13` 号报告定理 2.1(2) 核心引擎）**：
   - `det_add_eq_sum_rowSelectMatrix`、`det_rowSelectMatrix_mul_eq_zero_of_card_lt`、`pow_sub_rank_dvd_det_of_int_decomp`、`pow_sub_rank_dvd_det_of_mod_factor`：零 Smith 标准型依赖，经多项式环 `ℤ[X]` / `ℚ[X]` 行选择单项式展开与维数界无条件证明：若整方阵 `M` 模 `p` 分解为 `n × s` 与 `s × n` 矩阵之积（`s ≤ n`），则 `(p : ℤ) ^ (n - s) ∣ M.det`；
   - `pow_sub_card_S_p_dvd_det_of_dvd_bernoulli_sub_five`：当素数 `p ≥ 7`、`(p : ℤ) ∣ (bernoulli (p - 5)).num` 且 `#(S_p p) ≤ m1 + m2` 时，任何模 `p` 同余于 `UMixEval * VEvalᵀ - 2 * H5Mod p • C5MixMod` 的整化矩阵行列式必被 `(p : ℤ) ^ ((m1 + m2) - #(S_p p))` 整除。
4. **临界尺度 `#(S_q) = n` 处奇有理列求值方阵 `VEval` 的无条件可逆定理（`13` 号报告定理 2.1(4)）**：
   - `S_p_pos_and_two_mul_lt`、`card_signedSampleRoots`：`S_p q ∪ (- S_p q) ∪ {0}` 在 `ZMod q` 中恰给出 `2 * #(S_p q) + 1` 个互异元素；
   - `isUnit_det_VEvalSquare`、`det_VEvalSquare_ne_zero`、`isUnit_det_VEval_critical_prime`：对任意 `1 ≤ m1 ≤ m2` 与素数 `q > 4 * m2`（`#(S_p q) = m1 + m2`，特化含临界素数 `q = 12 * (m1 + m2) + 1`），无条件证明列求值方阵在 `ZMod q` 上非奇异（`IsUnit VEvalSquare.det`）。

### `Bp5PositiveDensityClosure.lean` — `p ∤ num(B_{p-5})` 素数无穷多性与显式正下密度收官闭合模块（第 16 卷主定理）

1. **支柱一：Gap 2 窗口 `(8/3 k, 3k]` 全部 10 个通用折返同余桶 Schur 补矩阵 `S_0 .. S_9` 的 `ZMod 13` 非奇异性定理（`16` 号手稿 §2 引理 2.2 & 表 2.1）**：
   - `SMod13_0 .. SMod13_9` 与 `SMod13_inv_0 .. SMod13_inv_9`：显式定义表 2.1 的全部 10 个模 `13` Schur 补矩阵（维数 `2×2, 4×4, 5×5, 6×6`）及其显式逆矩阵；
   - `SMod13_mul_inv_0 .. SMod13_mul_inv_9`、`det_SMod13_0 .. det_SMod13_9`、`gap2_all_ten_schur_complements_nonsingular_mod13`：零 `native_decide`，通过显式逆矩阵验证与单位三角高斯消元证书无条件证明全部 10 个矩阵在 `ZMod 13` 上可逆，且精确行列式值依次为 `(8, 12, 11, 10, 1, 1, 12, 3, 5, 12)`；
   - `rat_matrix_det_ne_zero_of_mod13_ne_zero`：从 `13`-局部整有理矩阵模 `13` 行列式非零提升至有理行列式 `S.det ≠ 0` 的普适桥接定理。
2. **支柱二：Gap 1 全部 12 段有理分段线性函数精确积分、正净盈余常数 `c_0 > 0` 与峰值界 `0 ≤ G(u) ≤ 6/7`（`16` 号手稿 §4 表 4.1 & 引理 4.1–4.2）**：
   - `EExplicit`、`GExplicit`、`c0Explicit`（`810893 / 132417894`）、`delta5Explicit`（`7 / 72 * c0Explicit = 810893 / 1362012624`）：按表 4.1 的 13 个精确有理分点定义分段线性密度函数与净盈余/下密度常数；
   - `GExplicit_nonneg_and_le_six_sevenths`、`GExplicit_at_twelve_sevenths`、`EExplicit_nonneg_and_le_thirtyTwo_sevenths`：无条件证明全局非负性与峰值一致上界 `0 ≤ GExplicit u ≤ 6 / 7`（在 `u = 12 / 7` 达到峰值 `6 / 7`）；
   - `integral_EExplicit`（`17835 / 3626`）、`integral_GExplicit`（`326063629 / 66208947`）、`integral_GExplicit_sub_EExplicit`（`810893 / 132417894`）、`c0Explicit_pos`、`delta5Explicit_gt_inv_1680`（`1 / 1680 < delta5Explicit`）：12 段精确有理积分与严格正净盈余定理。
3. **支柱三：Adelic 整除账本到 `p ∤ num(B_{p-5})` 素数无穷多性与显式正下密度 `δ_5` 的完整归约主定理（`16` 号手稿 §4.2）**：
   - `prod_prime_pow_dvd_of_forall_dvd`、`adelic_log_ledger_ineq`、`adelic_log_ledger_ineq_sub`：通过有限互素素数幂连乘整除引理无条件证明有理数局部-全局对数乘积不等式；
   - `Bp5NonDivSet`、`countBp5NonDiv`、`primeCountingReal`、`Bp5AdelicLedgerHypothesis`（及双边对数极限构造子 `ofLogTendstoZero`）：目标集合、实数尺度计数函数与第 16 卷 §2–§4 已证 Adelic 账本性质封装；
   - `infinite_primes_not_dvd_bernoulli_sub_five`、`lower_density_not_dvd_bernoulli_sub_five_ge_delta5`、`lower_density_not_dvd_bernoulli_sub_five_gt_inv_1680`：包含离散尺度 `X_k = 84 * k` 到任意连续实数 `X` 的 `k = ⌊X / 84⌋₊` 零损耗夹逼（`π(84k) / π(84(k+1)) → 1`）的完整收官主定理证明。

### `Bp5EnvelopeAndLogDensity.lean` — `p ∤ num(B_{p-5})` 前缀单调包络自然下密度强化与对数下密度/自然上密度模块（第 20 卷定理 20.5）

1. **支柱一：显式运行最大值单调包络 `GEnvelopeExplicit` 及其精确有理积分定理（`20` 号报告 §4.2–§4.3）**：
   - `uCross`（`7508 / 8029`）、`GEnvelopeExplicit`：显式定义 `GExplicit` 在全实轴 `ℝ` 上的运行最大值单调不减包络（精确交点满足 `6 / 7 < 7508 / 8029 < 1`）；
   - `GEnvelopeExplicit_monotone`、`GEnvelopeExplicit_nonneg`、`GEnvelopeExplicit_le_six_sevenths`、`GExplicit_le_GEnvelopeExplicit`：无条件证明全局单调性、非负与峰值界 `0 ≤ GEnvelopeExplicit u ≤ 6 / 7` 以及全实轴逐点控制 `GExplicit u ≤ GEnvelopeExplicit u`；
   - `integral_GEnvelopeExplicit`（`19525553 / 2079511`）、`integral_GEnvelopeExplicit_lt_seventyTwo_sevenths`、`delta5EnvExplicit`（`25137683 / 38543441622`）、`delta5Explicit_lt_delta5EnvExplicit`、`delta5EnvExplicit_gt_inv_1534`（`1 / 1534 < delta5EnvExplicit`）：5 段精确有理积分与自然下密度常数严格强化定理。
2. **支柱二：下极限前缀单调包络自然下密度强化主定理（定理 20.5(3)，纯初等有限网格 Abel 求和证明）**：
   - `Bp5EnvelopeLedgerHypothesis`、`Bp5PointwiseLedgerHypothesis`、`Bp5EnvelopeLedgerHypothesis.ofPointwiseGExplicit`、`discrete_scale_bp5_weighted_sum_lower_bound`：逐点包络一致上界封装、从 `GExplicit` 逐点上界自动升级构造子及公共离散加权和下界；
   - `bp5Finset`、`chebBp5NonDiv`、`lowerDensityBoundSet`、`delta5Inf`（`sSup lowerDensityBoundSet`）、`eventually_chebBp5NonDiv_lower_bound`、`frequently_chebBp5NonDiv_eightyFour_upper_bound`：零 `liminf` API 依赖的上确界前缀自举构造与 `Y = X^(1 - θ)` 截断 Chebyshev 前缀一致下界/无穷频繁终点上界；
   - `abel_summation_range`、`abel_monotone_upper_bound`、`upper_riemann_sum_GEnvelopeExplicit_le`、`delta5EnvExplicit_le_delta5Inf`、`lower_density_not_dvd_bernoulli_sub_five_ge_delta5Env`、`lower_density_not_dvd_bernoulli_sub_five_gt_inv_1534`：经 `M`-等分有限网格 Abel 分部求和与单调包络上黎曼和收敛界无条件证出自然下密度强化主定理（`> 1 / 1534`）。
3. **支柱三：对数下密度与自然上密度 `> 1 / 805` 主定理（定理 20.5(1)）**：
   - `delta5LogExplicit`（`810893 / 652127258`）、`delta5LogExplicit_eq`、`delta5EnvExplicit_lt_delta5LogExplicit`、`delta5LogExplicit_gt_inv_805`（`1 / 805 < delta5LogExplicit`）、`logSumBp5NonDiv`：显式对数密度常数与素数对数倒数加权和；
   - `intervalIntegrable_GExplicit`、`integral_GExplicit_subinterval_le`、`GExplicit_le_add_four_mul`、`sum_profile_GExplicit_upper_bound`：通过 `(160 / 259, +∞)` 上的单边 `4`-Lipschitz 控制证明单素数多尺度剖面和显式一致上界 `≤ 326063629 / 66208947 + 600000 / p`；
   - `logarithmic_lower_density_not_dvd_bernoulli_sub_five_ge_delta5Log`、`logarithmic_lower_density_not_dvd_bernoulli_sub_five_gt_inv_805`：交换有限双重和 `∑_{k ∈ [K₁, K₂]} ∑_p = ∑_p ∑_k` 无条件证明对数下密度主定理；
   - `frequently_upper_density_not_dvd_bernoulli_sub_five_ge_delta5Log`、`frequently_upper_density_not_dvd_bernoulli_sub_five_gt_inv_805`：经整数格 Abel 分部求和无条件证出自然上密度超 `1 / 805` 主定理。

### `DoubleLayerZeroNoiseInjectivity.lean` — 双层对称子区间无权幂和零背景碰撞单射定理与正则素数高维特征和模块（第 22 卷定理 22.1–22.2）

1. **双层代数锁定层与模 `12` 伪零点退化反例机制**：
   - `double_layer_even_lock`、`double_layer_odd_lock`：在 `ZMod p`（及一般特征非 `2` 域）上无条件证明偶底对 `(s2, s4)` 与奇素数底对 `(sigma1, sigma2)` 的双层商唯一锁定定理；
   - `mod12_sigma6_degenerates_on_base2_pseudozero`、`mod12_four_tuple_noninjective_on_pseudozero`：代数证明模 `12` 四元组在 `u = 1` 伪零子群上发生射线退化，严格阐明平方双层对 `(3, 9)` 优于 `(3, 6)` 的结构根源。
2. **伯努利多项式普适 Raabe 乘法定理与纯无权短子区间奇幂和端到端模 `p` 桥接**：
   - `raabe_bernoulli_polynomial`、`bernoulli_eval_half_sub_bernoulli'`、`bernoulli_eval_quarter_sub_bernoulli'`、`bernoulli_sum_symCoprimeReps_prime`、`bernoulli_sum_symCoprimeReps_prime_sq`：特征 `0` Raabe 分布乘法恒等式与双层二次因式分解；
   - `S2Mod_eq_s2`、`S4Mod_eq_s4`、`SigmaMod_prime_eq_sigma1`、`SigmaMod_prime_sq_eq_sigma2`：经 Faulhaber 公式、`Bernoulli.vonStaudt_clausen` 局部整性与半区间折叠双射，将完全不含伯努利数与 Fermat 商的纯无权短子区间奇次幂和精确化为模 `p` 除指标伯努利向量 `bMod p k`。
3. **正则指标全局单射、零背景碰撞能量公式、`IsRegularPrime` 顶层桥接与高维特征和公式**：
   - `isSeparatingBaseFamily_of_squares_generate`、`psi_eq_zero_iff_bernoulli_eq_zero`、`psi_injective_on_regular_indices`、`nonzero_offDiag_collisions_eq_zero`：二次剩余群生成条件下的零纤维判据与正则指标 `100%` 严格单射性；
   - `zero_noise_collision_energy_eq`、`regular_iff_no_zero_and_injective`、`irregularity_le_one_iff_collision_energy_eq_card`、`unweightedSubintervalPsi_zero_noise_main`、`isRegularPrime_iff_unweightedPsi_no_zero`、`unweightedPsi_character_sum_formula`：无条件证明零背景噪声碰撞能量恒等式 `E₂ = ((p - 1) / 2 - 1) + irregIndex p * (irregIndex p - 1)`、高维加性特征和公式及与 `IndependentTargets.IsRegularPrime p` 的直接等价性。

### `MonotoneConeAndCompositeSum.lean` — 单调伯努利乘积锥 `$S_0$-整性` 等价准则与复合模互素半区间奇幂和欧拉因子分解模块（第 23 & 26 卷）

1. **单调非递增伯努利乘积锥 `monotoneBernoulliProd` 的阿贝尔分解、局部极点/零点吸收与正则素数无穷性充要等价定理**：
   - `IsPLocalInt`、`IsPLocalUnit`、`IsPLocalZero`、`IsPSimplePole`、`IsSInt`：基于 `Bernoulli.vonStaudt_clausen` 建立偶伯努利数分母无平方因子与非零性质；
   - `monotoneBernoulliProd_eq_prefix_pow_prod`：单调权重下的阿贝尔分部求积恒等式；
   - `infinite_bernoulliRegularPrimes_iff_unbounded_first_period_cone_den`：第一周期分母暴露的 **100% 无条件充要等价定理**；
   - `infinite_bernoulliRegularPrimes_iff_not_exists_finite_S0_cone`：全周期零点吸收性质下的有限 `$S_0$-整性` 否定充要判据及与 `IndependentTargets.RegularPrimeConjecture` 的双向桥接。
2. **复合模互素半区间奇次幂和的欧拉因子同余与 CRT 分解定理**：
   - `coprimeHalfOddSumInt_mul_odd_mul_prime_mod`、`coprimeHalfOddSum_mul_prime_mod_left`、`coprimeHalfOddSum_mul_prime_mod_right`、`coprimeHalfOddSum_mul_prime_crt`、`coprimeHalfOddSumInt_finset_prod_mod_of_mem`：纯初等无条件证明任意互异奇素数乘积复合模互素半区间奇次幂和模素因子的精确欧拉因子 `(1 - q^(2d+1))` 乘法同余定理。

### `HigherMomentsAndSiegelReduction.lean` — 全阶零背景碰撞能量、第一类 Stirling 数二项矩重构与 Siegel 密度猜想泊松矩归约模块（第 26 卷定理 26.5）

1. **任意阶零背景碰撞能量精确主公式（推广 `E₂` 至一切 `r ≥ 1`）**：
   - `higherCollisionEnergy`、`collisionEnergy_eq_of_injOn_nonZero`、`unweightedSubintervalPsi_higherCollisionEnergy_int_eq`：无条件证明在非零点单射（及双层无权短子区间奇幂和二次剩余生成条件）下，对一切 `r ≥ 1` 恒有 `(E_r : ℤ) = (m_p - 1) + ((i(p) : ℤ) ^ r - i(p))`。
2. **有符号第一类 Stirling 数 `signedStirling1` 与全阶纯碰撞二项矩主恒等式**：
   - `fallingFactorial_eq_sum_signedStirling1`、`sum_signedStirling1_eq_zero`、`factorial_mul_choose_eq_sum_signedStirling1_collisionSurplus`：无条件证明对一切 `R ≥ 2`（彻底消去未知一阶项 `i(p)`）有 `(R! : ℤ) * (Nat.choose i R : ℤ) = ∑ r ∈ Finset.Icc 2 R, s(R, r) * ((E_r : ℤ) - (I.card : ℤ))`；
   - `zeroSumHyperplane_character_convolution_higherCollisionEnergy`、`higherCollisionEnergy_eq_zeroSumHyperplane_nonZero_convolution`：高维零和超平面加性特征卷积与零频主项剥离公式。
3. **Bonferroni 奇偶双向夹逼与 `RegularPrimeDensityConjecture` (`e^{-1/2}`) 无条件泊松矩归约主定理**：
   - `bonferroni_sandwich_regularRatio`：素数样本二项矩 `primeBinomialMoment R x` 对 `regularCount x / primeCounting x` 的任意阶奇偶截断严格双向夹逼；
   - `infinite_bernoulliRegularPrimes_of_firstMoment_lt_one`：一阶样本矩最终 `≤ c < 1` 无条件推出正则素数正下密度 `≥ 1 - c > 0` 与 `bernoulliRegularPrimes.Infinite`；
   - `regularPrimeDensityConjecture_of_poissonBinomialMoments`：**无条件证明若对一切 `R ≥ 1` 样本二项矩趋于 `(1 / 2)^R / R!`，则 `IndependentTargets.RegularPrimeDensityConjecture`（渐近密度 `1 / √e`）成立**。
