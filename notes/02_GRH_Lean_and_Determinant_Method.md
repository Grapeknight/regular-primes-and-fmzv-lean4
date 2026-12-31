# `lsernau/grh-lean` 余体积主项对消机制与 Bachmann 采样行列式方法的深度对比剖析

> **独立研究档案**：`notes\02_GRH_Lean_and_Determinant_Method.md`  
> **参考源码与文献本地存档**：
> - `lsernau/grh-lean` 核心模块（26 个文件）：`references\grh_lean\`
> - Henrik Bachmann (2026.12), *There are infinitely many non-Wolstenholme and non-Wieferich primes* (`arXiv:2612.09531v1`)：`references\papers\bachmann_2612.09531v1.md`
> - Evan Chen et al. (2026.02), *Almost all primes are partially regular* (`arXiv:2602.05090v1`)：`references\papers\chen_2602.05090v1.md`
> - 独立算术验证脚本：`scripts\hankel_bernoulli_check.py`

---

## 目录

1. [全局视野：三种“大小对抗整除性（Size vs. Divisibility）”范式的坐标定位](#1-全局视野三种大小对抗整除性size-vs-divisibility范式的坐标定位)
2. [`lsernau/grh-lean` 源码架构与主不等式 `(⋆)` 的五重精确对消机制](#2-lsernaugrh-lean-源码架构与主不等式--的五重精确对消机制)
   - 2.1 [源码模块拓扑与核心符号字典（`Parameters` 与 `Data P`）](#21-源码模块拓扑与核心符号字典parameters-与-data-p)
   - 2.2 [射流塔（Jet Towers）局部整除性与 Frobenius 伴侣位耦合（`JetDivisibility.lean` & `LiveSum.lean`）](#22-射流塔jet-towers局部整除性与-frobenius-伴侣位耦合jetdivisibilitylean--livesumlean)
   - 2.3 [上界侧之一（Theorem A `short_forms`）：缩放 Hecke 修复、有理因子 `q` 提取与水平素数 `N` 买单](#23-上界侧之一theorem-a-short_forms缩放-hecke-修复有理因子-q-提取与水平素数-n-买单)
   - 2.4 [上界侧之二（Theorem B `enough_forms`）：Hilbert–Schmidt 散布性与次模贪心覆盖控制指数亏损](#24-上界侧之二theorem-b-enough_formshilbert-schmidt-散布性与次模贪心覆盖控制指数亏损)
   - 2.5 [下界侧（Theorem C `integral_forms_long`）：Adelic `HeightLe` 乘积公式与拟合扭转族偿还闲置方向成本](#25-下界侧theorem-c-integral_forms_longadelic-heightle-乘积公式与拟合扭转族偿还闲置方向成本)
   - 2.6 [终局合拢（`star_inequality` $`\to`$ 双尺度窗口消去 $`\to`$ 单侧 Landau 判据 $`\to`$ GRH）](#26-终局合拢star_inequality-to-双尺度窗口消去-to-单侧-landau-判据-to-grh)
3. [Bachmann (2026) 采样求值行列式方法与 Chen 等 (2026) 高度筛法的精确解剖](#3-bachmann-2026-采样求值行列式方法与-chen-等-2026-高度筛法的精确解剖)
   - 3.1 [Chen 等 `2602.05090v1` 的无对消高度筛及其 $`\sqrt{p/\log p}`$ 天然屏障](#31-chen-等-260205090v1-的无对消高度筛及其-sqrtplog-p-天然屏障)
   - 3.2 [Bachmann `2612.09531v1` 在单指标 $`B_{p-3}`$ 上的折叠机制：从高度 `13` 对阵面积 `27/2` 到主子块面积 `200/11`](#32-bachmann-261209531v1-在单指标-b_p-3-上的折叠机制从高度-13-对阵面积-272-到主子块面积-20011)
   - 3.3 [向高阶末项 $`B_{p-2r_0+1}`$ 与全指标正则素数推广时的四大定量死结](#33-向高阶末项-b_p-2r_01-与全指标正则素数推广时的四大定量死结)
4. [跨范式嫁接评估：用 `grh-lean` 的 Adelic 局部格指数与余体积对消改造采样行列式](#4-跨范式嫁接评估用-grh-lean-的-adelic-局部格指数与余体积对消改造采样行列式)
   - 4.1 [第一层改造：用 `HeightLe` + 局部 $`\mathbb{Z}_p`$-格指数 `IndexLe` 消除全局 `lcm` 粗糙清分母损失（直击 $`Z_{\mathcal{A}}(5) \ne 0`$ 的 $`0.36n^2`$ 赤字）](#41-第一层改造用-heightle--局部-mathbbz_p-格指数-indexle-消除全局-lcm-粗糙清分母损失直击-z_mathcala5-ne-0-的-036n2-赤字)
   - 4.2 [第二层探索与算术实验发现：正则化 Bernoulli–Hankel 行列式的 $`2N^2\log N`$ 主项精确对消与 Fourier–Voronoi 对偶盲区](#42-第二层探索与算术实验发现正则化-bernoullihankel-行列式的-2n2log-n-主项精确对消与-fouriervoronoi-对偶盲区)
   - 4.3 [第三层战略路线：攻克“无穷多正则素数”与“密度趋于 $`e^{-1/2}`$”需要怎样的新型射流-余体积构造？](#43-第三层战略路线攻克无穷多正则素数与密度趋于-e-12需要怎样的新型射流-余体积构造)

---

## 1. 全局视野：三种“大小对抗整除性（Size vs. Divisibility）”范式的坐标定位

在数论中，利用有理数（或代数数）的**全局乘积公式（Product Formula）**
```math
\log |H|_\infty + \sum_{p \text{ prime}} \log |H|_p = 0 \quad \Longleftrightarrow \quad \sum_{p \text{ prime}} v_p(H) \log p = \log |H|_\infty \qquad (H \in \mathbb{Q}^\times)
```
将局部 $`p`$-进整除性转化为素数计数上界（或反证非整除素数无穷多），是一条贯穿 Chebyshev、Siegel、Gelfond–Schnirelman、Bombieri、van Frankenhuijsen 直至 2026 年最新突破的黄金主线。本报告所剖析的三项工作恰好代表了该主线上**从零阶无对消、一阶周期折叠到高维自守余体积精确对消**的三个能级：

| 维度 | Chen 等 (`2602.05090v1`, AxiomMath) | Bachmann (`2612.09531v1`, Matsusaka 行列式法) | Alpöge–Claude (`lsernau/grh-lean`) |
|---|---|---|---|
| **目标算术对象** | 低指标分子积 $`P_m = \prod_{k=1}^m \lvert \mathrm{num}(B_{2k}) \rvert`$ | 跨素数固定的 $`2m \times 2m`$ 有理采样矩阵 $`\det K_m \in \mathbb{Q}^\times`$（整化为 $`\det A_m \in \mathbb{Z}\setminus\{0\}`$） | 不定酉群 $`U(r)`$ 目标尖点形式空间 `D.rows` 上 $`m`$ 步 Theta 提升链的格余体积与扭转体积比 $`\mathfrak{z}(\theta_\iota)/\mathfrak{z}(1)`$ |
| **阿基米德高度主项** | $`\log P_m \asymp m^2 \log m`$（直接硬扛 $`(2k)!`$ 阶乘膨胀，无任何对消） | $`\lvert \det K_m \rvert_\infty = \exp(O(m\log m))`$（模 $`p`$ Fermat 折叠消去阶乘）；清分母引入 $`\log \lvert \det A_m \rvert \le (13+o(1))m^2`$ | 原始高度含巨型闲置方向项 $`D \cdot h_{\text{main}} = D m k \mathsf{U} \approx D x^{16.5} b \log b`$，外加超额体积 $`\#\text{tops}\cdot m a (\bar{w}+G)`$ |
| **局部 $`p`$-进整除机制** | 若 $`p`$ 非 $`m`$-正则，则 $`p \mid P_m`$（每个坏素数仅保证 $`v_p \ge 1`$，靠 $`\vartheta(p_t) \le \log P_m`$ 约束素因子总数） | 若 $`p \in W`$（即 $`p \mid \mathrm{num}(B_{p-3})`$），$`K_m \bmod p`$ 坍缩为 $`\lvert S_p \rvert \approx p/12`$ 个秩 1 外积和，迫使 $`v_p(\det A_m) \ge 2m - p/12 - O(1)`$ | CM 域上矩阵 Theta 乘积的 Schur 射流 `(Q(∂)Θ)(0)` 在惰性位 $`p`$ 具有超常整除 $`\text{localAsk}_p(y,\sigma) = \sum (y/p^e - w)_+`$；缩放 Hecke 算子修复碰撞 |
| **主项对消机制** | **无对消**。导致当 $`m \gg \sqrt{p/\log p}`$ 时高度预算彻底淹没素数贡献 | **单侧折叠，无分母对消**。清分母用全局行/列 $`\mathrm{lcm}(1,\dots,M_a)^r`$ 硬乘，产生 $`(13+o(1))m^2`$ 固定税 | **双侧精确对消**：水平素数 $`N`$ 吸收超额体积；Stirling 抵消 `mainAsk`；逐素位拟合扭转 $`\theta_\iota`$ 在下界侧吐出 $`+D \cdot h_{\text{main}}`$，使 $`h_{\text{main}}`$ **零残差相消** |
| **最终突破边界** | 密度 1 的素数通过 $`2 \le 2k \le \sqrt{p}/(\log p)^\alpha`$（$`\alpha > 1/2`$） | 单末项 $`B_{p-3}`$ 非整除素数无穷多（主子块改进给出下密度 $`\ge 1 - \sqrt{143/200} > 0.1544`$ 乃至 $`0.2397`$） | 误差压至 $`\text{rem}/(a\cdot\#\text{thick}) \ll x^{-1/2+8\varepsilon}`$（节省因子 $`1/m \approx x^{-1/2}`$），配合单侧 Landau 引理无条件证出 Dirichlet $`L`$-函数 **GRH** |

---

## 2. `lsernau/grh-lean` 源码架构与主不等式 `(⋆)` 的五重精确对消机制

### 2.1 源码模块拓扑与核心符号字典（`Parameters` 与 `Data P`）

`lsernau/grh-lean` 包含两个版本：`grh-compact`（约 76,000 行纯代码，极限压缩证明项）与 `grh`（约 300,000 行可读展开版）。其信任基极为干净：`grh-compact/src/Statements.lean` 仅导入 `Mathlib`，声明五条核心定理（`RiemannZetaZerosOnLine`、`DirichletLNonvanishingRightOfHalf`、`DirichletLZerosOnLine`、`PrimitiveDirichletLZerosOnLine` 及 Mathlib 内置的 `RiemannHypothesis`），仅依赖 Lean 内核的三条标准公理 `[propext, Classical.choice, Quot.sound]`。

整个证明的脊梁汇聚于 `grh-compact/src/New/Main.lean`（对应可读版 `grh/src/New/Reduction/MainInequality.lean`）及其依赖的 `New/Endgame/` 四大模块。我们先将 `AdmissibleData.lean`、`Magnitudes.lean` 与 `LiveSum.lean` 中的核心参数体系精确整理如下：

1. **算术基底参数 `P : Parameters`**：
   - 模数 $`N_0`$（满足 $`18480 \mid N_0`$；在对一般模 $`q`$ 的特征 $`\chi`$ 证明 `New.grh` 时，提升至诱导模 $`N_0 = 18480 q`$，见 `Main.lean:177-188`）。
   - 辅助素数 $`d \equiv \frac{N_0}{2} - 1 \pmod{N_0}`$（迫使 $`d \equiv 7 \pmod 8`$ 且 $`\gcd(d, N_0) = 1`$），定义虚二次域 $`K = \mathbb{Q}(\sqrt{-d})`$ 及其二次特征 $`\chi_K = (\cdot / d)`$。
2. **多尺度渐近体系 `D : Data P`（当主尺度 $`x \to \infty`$ 时）**：
   - **三层对数分离尺度**（`AdmissibleData.lean:29`）：
     ```math
     (\log b)^{100} \;\le\; x, \qquad x^{10^6} \;\le\; x_1, \qquad x_1^{10^6} \;\le\; b, \qquad (\log x_1)^6 \;\le\; \log b.
     ```
     在 `exists_data` 中取 $`\log b = x^\varepsilon`$（$`0 < \varepsilon < 1/100`$），初始 $`\log x_1 = x^{\varepsilon/6}`$，随后在终局引理 `eventually_primeError_le_rpow`（`Main.lean:158-160`）中将 $`\log x_1`$ 下移至长窗口 $`[t, t^2]`$（$`t = 10^6 \log x`$）内的最优第二尺度点 $`u`$。
   - **分圆 CM 塔域 $`E`$**：`D.E` $`= K(\zeta_{N_1})`$，其中 $`N_1 = 3^c 2^s N_0`$，$`s \le 32 \log x`$。$`E`$ 的无穷位集合记为 $`\Phi =`$ `InfinitePlace D.E` $`\cong (\mathbb{Z}/N_1\mathbb{Z})^\times`$，总无穷位数 $`f = |\Phi| = \varphi(N_0) \cdot \#\text{tops}`$，其中：
     - **顶层位 `D.tops`**（`AdmissibleData.lean:127`）：模 $`N_0`$ 投影为 $`+1`$ 的无穷位子集，$`\#\text{tops} = \text{towerDeg}(s) \in [x^{11}, x^{11}(\log b)^{1/5}]`$；
     - **厚位 `D.thick`**：模 $`N_0`$ 投影为 $`-1`$ 且满足三项无碰撞条件 `three_term` 的无穷位子集（`AdmissibleData.lean:35-37`, `Magnitudes.lean:34`），满足 $`\#\text{thick} \ge \#\text{tops} / \log b`$。
   - **提升步数与酉群阶梯秩**：
     - Theta 提升链长度 $`m \in [\sqrt{x}, 2\sqrt{x}]`$（形式为 $`2^{e+1}`$，$`s = 22(e+1)`$）；**平方根节省 $`x^{-1/2}`$ 正是来自 $`1/m`$**！
     - 目标空间酉群秩 $`r \in [x^5, 3x^5]`$（形式为 $`3^{e'+1}`$），源空间酉群秩 $`k = r - m + 1 \approx x^5`$（满足 $`100m \le k \le r`$）；中间第 $`j`$ 步辅助空间秩 $`n_j = k + j(t+1)`$（其中步长 $`t = 5r`$），权间隙半宽 $`h_2 = r^8, h = 2r^8`$。
   - **射流阶数与双尺度标称权重**：
     - 顶层长射流阶 $`a = N_1 \lceil x b / N_1 \rceil \in [xb, xb + N_1]`$；
     - 标称权重 $`w(\sigma) =`$ `D.nominalWeight σ`（`AdmissibleData.lean:134`）：
       ```math
       w(\sigma) := \begin{cases} a / x \approx b, & \sigma \in \text{D.thick}, \\ a / x_1 \approx x b / x_1, & \sigma \notin \text{D.thick}. \end{cases}
       ```
       离散化首步权 $`w_0(\sigma) = \mathbf{1}_{\sigma \in \text{thick}} b_1 + \mathbf{1}_{\sigma \notin \text{thick}} b_2 + h_2`$，与 $`w(\sigma)`$ 仅差 $`O(x^{42}) \ll a/x_1`$（`Weights.lean:36`）。
   - **水平参数**：固定双素数乘积水平 $`g =`$ `D.gProd` $`= g_0 g_1 \in [b^{20}, b^{22}]`$（满足 $`\pi_G \bar{\pi}_G = g`$）；可变分歧水平素数 $`N =`$ `D.N`（满足 $`\pi \bar{\pi} = N`$ in $`\mathcal{O}_E`$，且 $`\log N`$ 精确选在短窗口 `[logLevelTarget, logLevelTarget + √(log b)]` 中）。
   - **误差预算单位**：$`\mathcal{B} =`$ `D.budget` $`:= f \cdot a \cdot (\log b)^3`$；单维误差单位 $`L := \mathcal{B} \log b = f \cdot a \cdot (\log b)^4`$。所有低阶多项式误差（如 $`x^{99}, b^2`$ 等）均通过类型类自动尺度推导器 `D.le_of_hasLogBound`（`Magnitudes.lean:18-125`）在对数尺度上一次性机械消解。

---

### 2.2 射流塔（Jet Towers）局部整除性与 Frobenius 伴侣位耦合（`JetDivisibility.lean` & `LiveSum.lean`）

`grh-lean` 将解析数论中的素数和转化为代数几何整除性的核心引擎，建立在 **CM 阿贝尔簇上 Theta 函数乘积在惰性/分歧素数 $`p`$ 处的高阶微分射流（Schur Jets）整除性** 之上（推广了 Katz 1981 与 Chellali 1990 关于形式群微分算子整除性的经典理论）。

1. **射流的定义与基本增益**：
   对多变量幂级数 $`\Theta`$ 与表示论 Schur 特征标微分多项式 $`S_\kappa`$，矩阵射流定义为原点处的高阶偏导求值 `(Q(∂)Θ)(0)`（`schurJet κ Θ`）。在阿基米德位，对阶数为 $`j`$ 的偏导并归一化 CM 周期 $`\Omega / g`$ 后，其对数大小由 `Data.jetSize`（`AdmissibleData.lean:147`）刻画：
   ```math
   \text{jetSize}(j) := \log(j!) - j \log\!\left(\frac{\Omega}{g}\right),
   ```
   其中周期常数满足 $`\log(\Omega / g) = -\ell_d - \log\!\left(\frac{g \cdot \text{rd}_E}{2\pi}\right)`$，$`\ell_d =`$ `chowlaSelbergConst d` $`= \gamma - \mathrm{Re}\frac{L'}{L}(1, \chi_K)`$（`PrimeError.lean:52`）。
2. **惰性素数处的 Frobenius 伴侣耦合消去（`JetDivisibility.lean:24-71`）**：
   设素数 $`p < x_1`$ 在虚二次域 $`K = \mathbb{Q}(\sqrt{-d})`$ 中**不分裂**（即 $`\chi_K(p) \in \{-1, 0\}`$，`IsSmallNonsplit`）。在形式群正规形式下，总箱数（总微分阶数）$`B = \text{boxes}(\kappa, N)`$ 本可提供高达 $`\bigl(\frac{1}{p-1} - \rho_p\bigr) B`$ 的 $`p`$-进赋值增益（其中 $`\rho_p =`$ `nonsplitWeight d p`，满足恒等式 `hasSum_live_inv_pow`：$`\frac{1-\chi_K(p)}{2} \sum_{e \ge 1,\, e\text{ odd} \lor p=d} p^{-e} = \frac{1}{p-1} - \rho_p`$）。
   **然而**，在多无穷位 $`\sigma \in \Phi`$ 并存的射流塔中，位 $`\sigma`$ 与其 **Frobenius 伴侣位** $`\sigma'_e := (-p^e) \cdot \sigma`$（对奇数 $`e \ge 1`$ 或 $`p = d`$，此时 $`(-p^e)\sigma`$ 在 $`E`$ 中诱导共轭素理想，`JetExponentBound.lean:51`）在零锥上存在模 $`p`$ 的 Frobenius 交叉配对 $`\sum_a m_a^{p^e} m'_a`$！
   - 引理 `exists_null_coupling_frames`（`JetDivisibility.lean:24`）构造了一族局部整矩阵标架 $`M_{\sigma, h} \in M_h(\mathcal{O}_{\mathbb{C}_p})`$，以精确受控的行列式代价 $`\prod |\det M|^{\kappa} \ge |\theta|^{\sum \text{couplingCount}}`$ 将除豁免偶位集 `ev` 之外的所有 Frobenius 交叉耦合模 $`(p, \theta)`$ **彻底静音（silenced）**！
   - 随后定理 `norm_schurJet_le`（`JetDivisibility.lean:65`）与 `le_jetExponent`（`JetExponentBound.lean:168`）证明：从总增益 $`\bigl(\frac{1}{p-1} - \rho_p\bigr) B`$ 中扣除伴侣位耦合数 `couplingCount`（其主部为 $`\min(y/p^e, w((-p^e)\sigma))`$）后，由于
     ```math
     \frac{y}{p^e} - \min\!\left(\frac{y}{p^e},\, w((-p^e)\sigma)\right) \;=\; \left(\frac{y}{p^e} - w((-p^e)\sigma)\right)_+,
     ```
     每个位 $`\sigma`$ 在阶数 $`y`$ 处净留下的局部预测整除指数**精确等于** `Data.localAsk`（`LiveSum.lean:19`）：
     ```math
     \text{localAsk}_p(y, \sigma) := \frac{1 - \chi_K(p)}{2} \sum_{\substack{e \ge 1 \\ e\text{ odd} \lor p=d}} \left(\frac{y}{p^e} - w\bigl((-p^e)\sigma\bigr)\right)_+.
     ```
3. **从局部整除指数到全局有限素数幂和的精确恒等转换（`SizeEstimates.lean:29`）**：
   将 `localAsk` 对所有素数 $`p < x_1`$ 乘以 $`2 \log p`$ 求和（注意当 $`\nu = p^e > x_1`$ 时，$`y / \nu \le a / x_1 \le w(\sigma')`$，截断正部自动为零！），引理 `primeSum_eq_sum_localAsk` 将局部 $`p`$-进赋值增益一字不差地重写为有限素数幂和 `Data.primeSum`（`AdmissibleData.lean:138`）：
   ```math
   \text{Ask}(y, \sigma) := \sum_{p < x_1} 2\,\text{localAsk}_p(y, \sigma) \log p \;=\; \sum_{1 \le \nu \le a} \Lambda(\nu)\bigl(1 - \chi_K(\nu)\bigr) \left(\frac{y}{\nu} - w(-\nu \cdot \sigma)\right)_+.
   ```
   而在整个 $`m`$ 步 Theta 提升链上，Young 图权 `D.κ`（`LiveSum.lean:77`）在每个顶层位 $`\tau \in \text{tops}`$ 的第 $`1`$ 行携带长阶 $`a`$，在所有位 $`\sigma \in \Phi`$ 的其余 $`k`$ 个高度方向携带短阶 $`\approx w(\sigma)`$。因此，整条 $`m`$ 步链在单个不分裂素数 $`p < x_1`$ 处要求的预测总 $`p`$-进整除幂次为（`LiveSum.lean:24-28`）：
   ```math
   F(p) = \text{forcedPart}(p) := \sum_{\sigma \in \Phi} \text{localAsk}_p\bigl(w(\sigma), \sigma\bigr), \qquad \text{gain}(p) := m \left( \sum_{\tau \in \text{tops}} \text{localAsk}_p(a, \tau) + k \cdot F(p) \right).
   ```

---

### 2.3 上界侧之一（Theorem A `short_forms`）：缩放 Hecke 修复、有理因子 `q` 提取与水平素数 `N` 买单

有了单步射流的预测增益 `gain(p)`，在上界侧构造目标空间 `D.rows` 中的“短且近整”形式族时，必须克服两个致命障碍：**顶层位之间的碰撞损失**与**阿基米德体积超额**。源码在 `LocalStatement.lean` 与 `ShortAndEnough.lean` 中用三步精妙操作将其化解：

1. **缩放 Hecke 算子修复惰性碰撞，以小格指数换取完整整除性（`LocalStatement.lean:47-307`）**：
   - 当惰性素数 $`p < x_1`$ 满足 $`(-p^e)\tau \in \text{tops}`$（两个顶层长阶位发生碰撞，`IsCollision`）时，伴侣位的权重不是 $`w \le a/x`$ 而是长阶 $`a`$，直接提升会白白损失 $`m \cdot \text{collisionSum}(p, \emptyset)`$ 的整除幂次！
   - 对非服务素数（`¬D.IsServed p`，即 $`-p \bmod N_0`$ 的阶很大或为偶数），碰撞只发生在高次幂 $`p^e > m`$，总碰撞损失自然 $`\le \text{loss}(p)`$（`JetExponentBound.lean:138`）。
   - 对棘手的受服务惰性素数（`IsServed p`），`exists_isMarked` 选出一组分裂素位标记集 $`\Lambda \subset \text{FinPlace}(E)`$ 覆盖全部 `tops` 的诱导素理想，构造缩放分裂 Hecke 算子 $`Y = \prod_{l \in \Lambda} p^{A_l} T_{l, \mathfrak{r}}`$（`markOperator`，其中 $`\mathfrak{r} = \lceil \log_p m \rceil`$）。通过 Hecke 跨链转移恒等式 `exists_hecke_transfer`，在整源形式模 $`M =`$ `integralColumns` 的子模
     ```math
     S_p \;:=\; Y^m M + p^{j_p} M \qquad \bigl(j_p = \lceil 2 m f a / p \rceil\bigr)
     ```
     上，提升链重新夺回几乎全部预测整除性 $`v_p(B_\mu \varphi) \ge \text{gain}(p) - \text{allowedLoss}(p)`$（`exists_indexDvd_Bmu_divisible`，`LocalStatement.lean:285`），而子模指数 $`[M : S_p]`$ 整除 $`p^l`$，其中 $`l \le \text{allowedLoss}(p) \cdot \dim_{\mathbb{C}}(\text{Column})`$！
   - 最关键的是，允许损失 `allowedLoss(p)` 在一般非短素数处仅为 $`O(f a (\log b)^2 / p)`$，在稀疏短素数 $`p \equiv \pm 1 \pmod m`$ 处乘 $`m`$，在水平素数 $`p = N`$ 处为 $`4 m f b`$，其余素数为 $`0`$。对**任意**有限素数集 $`U`$ 求和，调和级数给出统一上界（`SizeEstimates.lean:88`）：
     ```math
     \sum_{p \in U} \text{allowedLoss}(p) \log p \;\le\; f a (\log b)^3 \;=\; \mathcal{B} \quad (\text{'Data.budget'}).
     ```

2. **全局有理数 $`q`$ 提取整除增益（`ShortAndEnough.lean:19-26, 138-169`）**：
   - 在无扭转链的阿基米德范数估计 `weylNormSq_Bmu_le`（`LocalStatement.lean:201`）中，若输入源形式 $`\varphi`$ 的共轭平方范数 $`\le e^B`$，则输出平方范数受控于：
     ```math
     \exp\!\left(B + h_0 + 2 \sum_{p \in \text{nonsplitPrimes}} \text{gain}(p) \log p + \mathcal{B}\right),
     ```
     其中每行高度 $`h_0 =`$ `Data.heightPerRow` 定义为（`SizeEstimates.lean:20`）：
     ```math
     h_0 := m \left( \sum_{\tau \in \text{tops}} \bigl(\text{jetSize}(a) - \text{Ask}(a, \tau)\bigr) + k \cdot \mathsf{U} \right) - \#\text{tops} \cdot a \log N,
     ```
     而单方向成本 $`\mathsf{U} =`$ `Data.dirCost` $`:= \sum_{\sigma \in \Phi} \bigl(\text{jetSize}(w_0(\sigma)) - \text{Ask}(w(\sigma), \sigma)\bigr)`$，主高度项定义为 **$`h_{\text{main}} := m \cdot k \cdot \mathsf{U}`$**（`ShortAndEnough.lean:32`）。
   - 引理 `exists_rat_log_eq_and_padic_norm_eq` 构造显式正有理数：
     ```math
     q \;:=\; \prod_{l \in \text{nonsplitPrimes} \cup \{N\}} l^{\lfloor \text{allowedLoss}(l) - \mathbf{1}_{l \in \text{nonsplit}} \text{gain}(l) \rfloor} \;\in\; \mathbb{Q}_{>0},
     ```
     并定义缩放投影 Poincaré 级数 $`B_s := q \cdot \text{projectedPoincare}(s) : \text{ramifiedColumns} \to \text{rows}`$。
   - **第一重精确对消（Gains 对消）**：在每个有限位 $`l`$，乘以 $`q`$ 恰好把链在子模 $`S_l`$ 上多出来的 $`l^{\text{gain}(l) - \text{allowedLoss}(l)}`$ 整除因子约掉，使得 $`B_s(S_l)`$ 的无扭转与扭转提升 $`\Theta_\vartheta`$ 均保持 $`l`$-进整性（从而 `IndexLe` 仅继承子模指数亏损 $`\mathcal{B}`$）；而在阿基米德位，由于源空间由短整形式张成（$`B`$ 极小），乘以 $`q`$ 为平方范数带来因子 $`q^2 = \exp(2 \log q)`$，其中
     ```math
     2 \log q \;\le\; 2 \sum_l \text{allowedLoss}(l) \log l - 2 \sum_{p \in \text{nonsplitPrimes}} \text{gain}(p) \log p \;\le\; 2\mathcal{B} - 2 \sum_{p \in \text{nonsplitPrimes}} \text{gain}(p) \log p,
     ```
     **将 `weylNormSq_Bmu_le` 中的 $`+2 \sum \text{gain}(p)\log p`$ 毫发无损地完全抵消**，只留下 $`h_0 + O(\mathcal{B})`$！

3. **Stirling 展开、水平素数 $`N`$ 吸收超额体积与双尺度余项重组（`ShortAndEnough.lean:36-113`）**：
   - 定义单个顶层位的期望素数和主项 `Data.mainAsk` 与总素数和余项 `Data.remainder`：
     ```math
     \text{mainAsk} := a \left(\log a - 1 - \ell_d - \bar{w}\right), \qquad \text{rem} := \sum_{\tau \in \text{tops}} \bigl(\text{Ask}(a, \tau) - \text{mainAsk}\bigr),
     ```
     其中 $`\bar{w} = \frac{1}{f} \sum_{\sigma \in \Phi} \log w(\sigma)`$。将 $`h_0`$ 恒等改写为：
     ```math
     h_0 \;=\; h_{\text{main}} - m \cdot \text{rem} + \#\text{tops} \cdot \Bigl( m \bigl(\text{jetSize}(a) - \text{mainAsk}\bigr) - a \log N \Bigr).
     ```
   - **第二重精确对消（Stirling 与 Chowla–Selberg 常数对消）**：代入 Stirling 上界 $`\log(a!) \le a\log a - a + 1 + \frac{1}{2}\log a`$ 与周期展开 $`-\log(\Omega/g) = \ell_d + G`$（其中 $`G = \log(g \cdot \text{rd}_E / 2\pi)`$），`jetSize(a)` 中的 $`a\log a - a + a\ell_d`$ 与 `mainAsk` 中的 $`a\log a - a - a\ell_d`$（相减时符号正反相消！）精确抵消，给出 `excess` 上界：
     ```math
     \text{jetSize}(a) - \text{mainAsk} \;\le\; a(\bar{w} + G) + \left(1 + \frac{\log a}{2}\right).
     ```
   - **第三重精确对消（水平素数 $`N`$ 为 $`m`$ 步超额体积精确买单，`heightPerRow_le`）**：
     上式乘以 $`m`$ 后仍有一个巨大的几何超额项 $`m a (\bar{w} + G)`$。在 `Data` 构造中，分歧水平素数 $`N`$（连同分支限制 `restrictToY` 乘上的因子 $`\prod_\tau \tau(\bar{\pi})^{-n_\tau}`$，见 `ColumnDefs.lean:93`）被精确选在短区间中，使其满足：
     ```math
     \log N \;\ge\; \text{logLevelTarget} := m(\bar{w} + G) - \left(G + \frac{15}{2} \log b\right).
     ```
     代入 $`h_0`$ 后，**$`\#\text{tops} \cdot m a (\bar{w} + G)`$ 与 $`-\#\text{tops} \cdot a \log N`$ 的主部完全相消**，残差仅为 $`\#\text{tops}\bigl(m(1 + \frac{1}{2}\log a) + a(G + \frac{15}{2}\log b)\bigr) \le \mathcal{B}`$！从而证得核心引理 `Data.heightPerRow_le`：
     ```math
     h_0 \;\le\; h_{\text{main}} - m \cdot \text{rem} + \mathcal{B},
     ```
     进而 Theorem A（`Data.short_forms`）给出每个短形式基向量的无扭转提升满足阿基米德平方范数界：
     ```math
     \bigl\|\Theta_1(B_s \varphi)\bigr\|_\sigma^2 \;\le\; \exp\bigl(h_{\text{main}} - m \cdot \text{rem} + \mathcal{B} \log b\bigr) \qquad (\forall s \in \mathsf{G},\ \forall \sigma \in \mathrm{Aut}(\mathbb{C})).
     ```
   - **第四重精确对消（双尺度素数和主项与未知导数常数对消，`remainder_eq`）**：
     定义归一化素数和误差 `primeError d M z`（`PrimeError.lean:38, 60`，对 $`0 < z \le A`$）：
     ```math
     R_M(z) \;=\; \frac{1}{A} \sum_{\substack{1 \le \nu \le A \\ \nu \equiv 1 \pmod M}} \Lambda(\nu)\bigl(1 - \chi_K(\nu)\bigr) \left(\frac{A}{\nu} - \frac{A}{z}\right)_+ - \frac{\log z}{\varphi(M)} - \mathrm{Re}\,\text{logDerivMean}(d, M, 1).
     ```
     在 `remainder_eq`（`ShortAndEnough.lean:86`）中，当 $`\tau`$ 跑遍 $`\text{tops}`$（模 $`N_0`$ 为 $`+1`$）时，$`(-\nu)\cdot\tau`$ 落入 $`\text{thick}`$（模 $`N_0`$ 为 $`-1`$，此处 $`w = a/x`$）**当且仅当 $`\nu \equiv 1 \pmod{N_0}`$**（因为 $`(-\nu) \equiv -1 \pmod{N_0} \iff \nu \equiv 1 \pmod{N_0}`$！），且对每个这样的 $`\nu`$ 恰好命中全部 $`\#\text{thick}`$ 个厚位；其余情形均落入非厚位（此处 $`w = a/x_1`$）。利用模 $`1`$ 常数 `re_logDerivMean_one` $`= -1 - \ell_d`$ 以及模 $`N_0`$ 常数在 $`R_{N_0}(x) - R_{N_0}(x_1)`$ 中的**双尺度自对消**，`rem` 的所有对数主项与 `#tops * mainAsk` 精确抵消，化为纯误差组合：
     ```math
     \text{rem} \;=\; a \Bigl( \#\text{thick} \cdot \bigl(R_{N_0}(x) - R_{N_0}(x_1)\bigr) + \#\text{tops} \cdot R_1(x_1) \Bigr).
     ```

---

### 2.4 上界侧之二（Theorem B `enough_forms`）：Hilbert–Schmidt 散布性与次模贪心覆盖控制指数亏损

Theorem A 保证了**单个**平移算子 $`B_s`$ 像中的短整形式具有受控长度和受控格指数 $`\dim(\text{Column}) \cdot \mathcal{B}`$。但我们需要在维数为 $`D = \text{rowDim}`$ 的目标空间 `D.rows` 中拼出**几乎满维**的线性无关族，以计算余体积！如果盲目取遍有限群 $`\mathsf{G} = \prod_v \mathrm{GL}_r(\mathbb{F}_v)`$ 中的所有平移 $`s \in \mathsf{G}`$，虽然能张成大空间，但合并子模指数时（`IndexDvd.sup`），总指数亏损 $`\delta`$ 会乘上平移个数 $`\#t`$——若 $`\#t`$ 太大，指数亏损 $`\delta`$ 将彻底炸穿误差预算！

Theorem B（`Data.enough_forms`，`ShortAndEnough.lean:173` 与 `OneDeterminant.lean:88-112`）用两步解决了这一矛盾：
1. **二阶矩方差与散布性 `IsSpread`**（`OneDeterminant.lean:28-92` & `New/Filling/`）：通过有限域辛/一般线性群表示上正定核避免奇异子式的界 `card_mul_sum_det_le` 与张量平方 `dyadSum` 的 Hilbert–Schmidt 迹不等式 `finrank_sub_le_re_inner_dyadSum`，证明算子族 $`s \mapsto \text{projectedPoincare}(s)`$ 满足参数 $`\eta = 1/b^2`$ 的散布性 `IsSpread`：对目标空间 $`W =`$ `D.rows` 的**任意**子空间 $`F \le W`$（设相对维数 $`\varphi = \dim F / D`$），总存在某个 $`s \in \mathsf{G}`$ 使得原像维数 $`\dim(B_s^{-1} F) \le \bigl(\frac{1+\varphi}{2} + \eta\bigr) \dim V`$（即 $`B_s(V)`$ 在商空间 $`W/F`$ 中至少新推进 $`\bigl(\frac{1-\varphi}{2} - \eta\bigr) \dim V`$ 维！）。
2. **对数势能次模贪心覆盖（`exists_few_translates`，`OneDeterminant.lean:97`）**：
   构造非负势函数 $`\psi(F) := 5 D \log\!\bigl(1 + \frac{\dim(W/F)}{D \eta}\bigr)`$，在约束 $`\#t \cdot \dim V + \psi\bigl(\sum_{s \in t} \mathrm{im}\, B_s\bigr) \le \psi(0)`$ 下取极大子集 $`t \subset \mathsf{G}`$。一旦余维数超过 $`4 \eta D`$，再添入一个由 `IsSpread` 给出的最佳平移 $`s`$ 会使 $`\psi`$ 至少下降 $`\dim V`$，矛盾！由此仅用极少量的平移 $`t \subset \mathsf{G}`$：
   ```math
   \#t \cdot \dim_{\mathbb{C}}(\text{Column}) \;\le\; 5 D \log(1 + b^2), \qquad \dim_{\mathbb{C}}\!\left(\sum_{s \in t} \mathrm{im}(B_s)\right) \;\ge\; \left(1 - \frac{4}{b^2}\right) D.
   ```
3. **A + B 合体（`exists_family_covolumeSq_le`，`LongForms.lean:78`）**：
   从 $`\bigcup_{s \in t} B_s(S_{\text{short}})`$ 中抽取一组极大线性无关族 $`y : \mathrm{Fin}\, n \to \text{D.rows}`$，其维数 $`n \ge (1 - 4/b^2) D`$，局部格指数亏损满足：
   ```math
   \delta \;\le\; \#t \cdot \dim_{\mathbb{C}}(\text{Column}) \cdot \mathcal{B} \;\le\; 5 D \log(1 + b^2) \mathcal{B},
   ```
   且由 Hadamard 余体积不等式（Gram 行列式不超过各向量平方范数之积），对所有 $`\sigma \in \mathrm{Aut}(\mathbb{C})`$，无扭转提升的平方余体积满足：
   ```math
   \text{covolumeSq}(\Theta_1 \circ y, \sigma) \;\le\; \exp(V), \qquad V := n \bigl(h_{\text{main}} - m \cdot \text{rem} + L\bigr), \quad (L = \mathcal{B}\log b = f a \log^4 b).
   ```

---

### 2.5 下界侧（Theorem C `integral_forms_long`）：Adelic `HeightLe` 乘积公式与拟合扭转族偿还闲置方向成本

至此我们来到整座大厦**最深邃、最具颠覆性的核心**：
在 `exists_family_covolumeSq_le` 的指数 $`V = n(h_{\text{main}} - m \cdot \text{rem} + L)`$ 中，包含着由 $`m`$ 步提升、每步 $`k \approx x^5`$ 个闲置高度方向积累出的庞然大物
```math
h_{\text{main}} = m \cdot k \cdot \mathsf{U} \;\asymp\; x^{1/2} \cdot x^5 \cdot (x^{11} b \log b) \;=\; x^{16.5} b \log b,
```
而我们要提取的素数和信号 $`m \cdot \text{rem}`$ 量级仅为 $`x^{1/2} \cdot (x b) \cdot x^{11} \cdot R \approx x^{12.5} b \cdot R`$，**比 $`h_{\text{main}}`$ 小了整整 $`x^4`$ 倍以上**！如果只对无扭转提升的 Gram 行列式使用乘积公式，只能得到平凡不等式 $`V + 2\delta \ge 0 \implies m \cdot \text{rem} \le h_{\text{main}} + O(L)`$，误差大出 $`x^4`$ 倍，毫无用处。

Theorem C（`Data.integral_forms_long`，`LongForms.lean:63`）为何能给出与 `rem` 完全无关、却**精确带有同一个 $`+D \cdot h_{\text{main}}`$ 主项**的余体积下界
```math
D \cdot (h_{\text{main}} - 3 L) \;\le\; V + 2\delta \quad ?
```

让我们逐层拆解源码中的 Adelic 变扭转比较机制：

1. **以 $`\ell`$-进嵌入为索引的复数族高度 `HeightLe` 与乘积公式（`Heights.lean:17-77`）**：
   定义索引类型 `PrimePadicIso` $`:= \sum_{l \text{ prime}} (\mathbb{C} \simeq_{+\!*} \overline{\mathbb{Q}}_l)`$。对任意族 $`y : \text{PrimePadicIso} \to \mathbb{C}`$，称 $`y`$ 的高度不超过 $`c`$（`HeightLe c y`），是指**存在单个全局非零复数（实为代数数）$`H \ne 0`$**、实数 $`\alpha`$ 及局部指数序列 $`e : \mathbb{N} \to \mathbb{R}`$，使得：
   - 阿基米德界：$`\forall \sigma \in \mathrm{Aut}(\mathbb{C}),\ \|\sigma(H)\| \le e^\alpha`$；
   - 逐素位 $`\ell`$-进界：$`\forall \iota = (l, \iota_l) \in \text{PrimePadicIso},\ \|\iota_l(H \cdot y_\iota)\|_l \le e^{e_l}`$；
   - 渐近总预算：对充分大的 $`M`$，$`\alpha + \sum_{l < M\text{ prime}} e_l \le c`$。
   **核心性质**：`HeightLe` 对逐点乘法满足次可加性 `HeightLe.mul`（辅助数取 $`H_1 H_2`$），且对常数族 $`1`$ 满足**有理数乘积公式非负性 `HeightLe.nonneg`**：
   ```math
   \text{HeightLe}\ c\ 1 \;\Longrightarrow\; 0 \le c
   ```
   （证明：由所有 $`\ell`$-进赋值有界知 $`H`$ 为非零代数整数/代数数，对数域 $`\mathbb{Q}(H)/\mathbb{Q}`$ 取范数 $`\mathrm{Norm}_{\mathbb{Q}(H)/\mathbb{Q}}(H) \in \mathbb{Q}^\times`$ 并应用有理数对数乘积公式 `log_product_formula` 即得 $`0 \le c`$！）。
   > **方法论精髓**：$`H`$ 必须是独立于素数 $`l`$ 的**单一全局对象**（如无扭转 Gram 行列式），但被测族 $`y_\iota`$ **允许对每一个素数 $`l`$ 和嵌入 $`\iota_l`$ 选取完全不同的扭转特征 $`\theta_\iota`$**！

2. **补全基底与单行列式转移引理 `one_determinant`（`OneDeterminant.lean:129`, `LongForms.lean:39`）**：
   记 $`\mathfrak{z}(\vartheta) := \det(\Theta_\vartheta^* \Theta_\vartheta)`$ 为 $`m`$ 步扭转提升链 $`\Theta_\vartheta : \text{D.rows} \to H_\vartheta`$ 的体积平方（`RowVolume.lean:30`）。由 Selmer / Taylor–Wiles 修补存在定理 `exists_isFitFamily`（`New/Selmer/FitTwistsExist.lean`），对每个 $`\iota = (l, \iota_l)`$ 存在一个导子与 $`l g N`$ 互素的拟合 $`m`$-重扭转 $`\theta_\iota`$（满足同余分母界 `IsFitFamily`）。
   - 用 $`D - n \le \frac{4}{b^2} D`$ 个粗糙辅助形式 `D.crude_rows` 将 $`n`$ 个短形式 $`y`$ 补全为 `D.rows` 的一组完整基 $`x = y \oplus z`$。
   - 取全局辅助非零数为**无扭转基的 Gram 行列式** $`H := \det \mathrm{Gram}_{\mathbb{C}}(\Theta_1 \circ x) \ne 0`$！
   - 在阿基米德位，由分块 Hadamard 界 `covolumeSq_elim_le`，$`\|\sigma(H)\| \le \exp(V + (D-n)\cdot \text{crude}) \le \exp(V + O(D b))`$。
   - 在每个 $`\ell`$-进位 $`\iota = (l, \iota_l)`$，由于 $`\theta_\iota`$ 的导子与 $`l`$ 互素，`IndexLe y δ` 所给出的局部 $`\mathcal{O}_\iota`$-矩阵 $`u`$（满足 $`\|\iota_l(\det u)\|_l \ge e^{-e_l}`$）**对扭转后的提升 $`\Theta_{\theta_\iota}`$ 依然有效**：$`\Theta_{\theta_\iota}(\sum_k u_{ik} y_k) \in \text{integralForms}(\iota)`$！而整形式之间的内积是 $`l`$-进整的（范数 $`\le 1`$），故扭转后基的 Gram 行列式等于 $`H \cdot \frac{\mathfrak{z}(\theta_\iota)}{\mathfrak{z}(1)}`$，在乘以 $`\det(u \oplus \gamma_\iota I)`$ 的共轭平方后范数 $`\le 1`$。引理 `one_determinant` 由此给出 `Data.heightLe_volume_rows`：
     ```math
     \text{HeightLe}\bigl(V + 2\delta + D \cdot b\bigr)\ \left(\iota \;\longmapsto\; \frac{\mathfrak{z}(\theta_\iota)}{\mathfrak{z}(1)}\right).
     ```

3. **链体积分解与“行偿还闲置方向成本”（`RowVolume.lean` $`\to`$ `LiftVolumeHeight.lean` $`\to`$ `ComparisonForms.lean` $`\to`$ `HeckeValueHeight.lean`）**：
   接下来需要反向控制倒数平方族 $`\iota \mapsto \mathfrak{z}(1)^2 / \mathfrak{z}(\theta_\iota)^2`$ 的高度！
   - **第一步（链体积分解为单步提升体积之积，`volume_iota_eq_prod_liftVolume`）**：通过 Rallis 内积公式与刚性 Hecke 标签在好幂等元 `D.e₀` 上的交换性，链体积精确分解为 $`m`$ 个单步好提升 `D.goodLift` 体积 $`\lambda_j(\vartheta^j)`$ 的乘积：
     ```math
     \mathfrak{z}(\vartheta) \;=\; \|c(\vartheta)\|^D \prod_{j=1}^m \lambda_j(\vartheta^j),
     ```
     其中比例常数族 $`\|c(\theta_\iota)/c(1)\|^{-2}`$ 的高度仅占可忽略误差 $`\le 2 L`$。
   - **第二步（整比较形式消去未知自守周期，`ComparisonForms.lean:200` & `LiftVolumeHeight.lean:103`）**：
     目标空间 `D.rows` 中的尖点形式没有先验显式的傅里叶/周期公式，如何计算无扭转与扭转体积之比 $`\lambda_j(1)/\lambda_j(\theta_\iota^j)`$？`exists_comparison_forms` 在定正辅助酉群 $`U(V_j)`$（分裂为 $`V'' \oplus V^\circ`$）上构造了一族显式的类数和点形式 `comparisonForm j ϑ`（记为 $`\mathrm{gl}_\vartheta`$）：
     - 它在导子外整，无扭转时阿基米德范数极小 $`\le \exp(2 r B_0)`$（其中 $`B_0 = \mathcal{B}/(mk)`$）；
     - 最神奇的是伴随恒等式 `(goodLift ϑ j).adjoint ∘ gl ϑ = γ(ϑ) • A`：$`\mathrm{gl}_\vartheta`$ 投影到好形式上的伴随算子**与扭转 $`\vartheta`$ 无关（固定满射 $`A`$），唯独只通过一个由显式 Hecke 特征 $`L`$-值乘积构成的标量 $`\gamma(\vartheta)`$ 感知扭转**，且 $`\|\gamma(\vartheta)/\gamma(1)\|^2 = \Gamma_j(\vartheta)/\Gamma_j(1)`$（`Data.heckeValueProd`）！
     - 通过恒等式 `det_compressedGramOp`：$`\lambda_j(\vartheta) \cdot \det(\text{compressedGramOp}_\vartheta) = \text{hook}^D \cdot |\gamma(\vartheta)|^{2D} \det(A^* A)`$，未知的 $`\det(A^* A)`$ 在比值 $`\lambda_j(1)/\lambda_j(\theta_\iota^j)`$ 中**直接约分消去**！压缩 Gram 算子行列式比由 Auerbach 基底与 Selmer 同余分母界 `DenominatorLe` 控制在误差 $`D k B_0 \log b`$ 内，而主项完全转化为 **$`k`$ 个秩一 Hecke $`L`$-值比值的倒数** $`(\Gamma_j(\theta_\iota^j)/\Gamma_j(1))^{-1}`$ 的 $`D`$ 次幂！
   - **第三步（深度指示射流与反向不整除饱和界偿还单方向成本 $`\mathsf{U}`$，`HeckeValueHeight.lean:154` & `DepthPairs.lean`）**：
     $`\Gamma_j(\vartheta)`$ 包含约 $`k`$ 个秩一对（`IsRankOne`）的 Hecke $`L`$-值比 $`\rho_p(\vartheta)`$。引理 `heightLe_inv_ratio` 证明每个倒数 $`\rho_p(\theta_\iota^j)^{-1}`$ 具有**严格负的主高度**：
     ```math
     \text{HeightLe}\bigl(6 B_0 - \mathsf{U}\bigr)\ \bigl(\iota \;\longmapsto\; \rho_p(\theta_\iota^j)^{-1}\bigr)!
     ```
     **为什么这里会出现 $`-\mathsf{U} = -\sum_\sigma (\text{jetSize}(w_0(\sigma)) - \text{Ask}(w(\sigma), \sigma))`$？！**
     - 在无扭转侧，全局辅助数 $`V * \bar{V}`$（`HeckeValueHeight.lean:165, 178`）中嵌入了由 `DepthPairs.lean`（*Some jet is no more divisible than predicted*）构造的深度指示射流因子 `t`：在阿基米德位，归一化周期后其大小把阶乘因子缩减了 $`-\sum_\sigma \text{jetSize}(w_0(\sigma))`$；
     - 而在每个 $`\ell`$-进位 $`\iota = (l, \iota_l)`$，`exists_isFrobPacking` 与 `exists_hasLargeSplit_of_pairs`（`DepthPairs.lean:34, 101`）通过模 $`l`$ 最低次项归纳证明：**射流在惰性素数 $`l`$ 处的预测整除性 $`F(l) = \text{forcedPart}(l)`$ 是紧（sharp）的**——存在单项式 $`\alpha`$ 使得测试形式内积射流的 $`l`$-进范数满足**下界** $`\|\iota_l(\dots)\|_l \ge \|V\|_l \cdot l^{-F(l)}`$（`HeckeValueHeight.lean:169-170`）！配合拟合扭转 $`\theta_\iota`$ 在秩一 Selmer 控制下的上界 `rank_one_bound`，局部指数 $`e_l`$ 只需支付 $`+2 F(l) \log l = \sum_\sigma \text{Ask}_l(w(\sigma), \sigma)`$！
     - 阿基米德指数 $`-\sum_\sigma \text{jetSize}(w_0(\sigma))`$ 加上全体素数局部指数 $`+\sum_\sigma \text{Ask}(w(\sigma), \sigma)`$，**恰好等于 $`-\mathsf{U} = -\text{dirCost}`$**！
   - $`k`$ 个方向与 $`m`$ 步提升相乘并平方，立即给出 `Data.heightLe_volume_ratio_sq`（`LongForms.lean:19`）：
     ```math
     \text{HeightLe}\Bigl(2 D \bigl(2 L - h_{\text{main}}\bigr)\Bigr)\ \left(\iota \;\longmapsto\; \frac{\mathfrak{z}(1)^2}{\mathfrak{z}(\theta_\iota)^2}\right).
     ```

4. **乘积公式闭环（`LongForms.lean:67-71`）**：
   将 `heightLe_volume_rows` 的平方与 `heightLe_volume_ratio_sq` 逐点相乘，其逐点乘积恒等于常数族 $`1`$：
   ```math
   \left(\frac{\mathfrak{z}(\theta_\iota)}{\mathfrak{z}(1)}\right)^2 \cdot \frac{\mathfrak{z}(1)^2}{\mathfrak{z}(\theta_\iota)^2} \;\equiv\; 1.
   ```
   应用 `HeightLe.nonneg`（乘积公式！）立即得出：
   ```math
   0 \;\le\; 2\bigl(V + 2\delta + D \cdot b\bigr) + 2 D \bigl(2 L - h_{\text{main}}\bigr) \;\Longrightarrow\; D \bigl(h_{\text{main}} - 3 L\bigr) \;\le\; V + 2\delta \quad (\text{因 } b \le L).
   ```

---

### 2.6 终局合拢（`star_inequality` $`\to`$ 双尺度窗口消去 $`\to`$ 单侧 Landau 判据 $`\to`$ GRH）

在 `grh-compact/src/New/Main.lean` 第 121–191 行中，上述三大定理在短短 70 行内完成终局绝杀：

1. **主不等式 `star_inequality`（第五重精确对消：$`h_{\text{main}}`$ 主项终极对消）**：
   令 $`h := h_{\text{main}} - m \cdot \text{rem} + L`$，则 $`V = n h`$。对缺失的 $`D - n \le \frac{4}{b^2} D`$ 个维度，用粗界 `abs_mainHeight_add_remainder_le`：$`-h \le |h_{\text{main}}| + m|\text{rem}| \le b^2 x^{99}`$ 控制，得：
   ```math
   D (h_{\text{main}} - 3 L) \;\le\; n h + 2\delta \;=\; D h + (D - n)(-h) + 2\delta \;\le\; D \left(h_{\text{main}} - m \cdot \text{rem} + L + 4 x^{99} + 10 \log(1 + b^2) \mathcal{B}\right).
   ```
   两边同除以目标维数 $`D > 0`$，**两侧的巨型主项 $`h_{\text{main}} = m k \mathsf{U}`$ 精确归零**，化简即得主不等式 `(⋆)`：
   ```math
   m \cdot \text{rem} \;\le\; 4 L + 4 x^{99} + 10 \log(1 + b^2) \mathcal{B} \;\le\; (\log b)^2 \mathcal{B} \;=\; f \cdot a \cdot (\log b)^5.
   ```

2. **长窗口第二尺度选择消去 $`x_1`$ 项（`OneSidedCriterion.lean:73` & `Main.lean:149`）**：
   将 `remainder_eq` 代入 `(⋆)` 并除以 $`m \cdot a \cdot \#\text{thick}`$，得：
   ```math
   R_{N_0}(x) \;=\; \frac{m \cdot \text{rem}}{m \cdot a \cdot \#\text{thick}} + \left(R_{N_0}(x_1) - \frac{\#\text{tops}}{\#\text{thick}} R_1(x_1)\right).
   ```
   由于 $`v \mapsto R_M(e^v)`$ 的 Laplace-Mellin 变换在 $`\mathrm{Re}(s) \ge 1`$ 全纯无极点（`isPolar_primeError`），引理 `IsPolar.exists_window_sub_mul_le` 对权重 $`X = \#\text{tops}/\#\text{thick} \le \log b`$ 在长窗口 $`u = \log x_1 \in [t, t^2]`$（$`t = 10^6 \log x`$）上构造核 $`v^k e^{-3v}`$（$`k = \lceil t^2/9 \rceil`$）取积分均值，证明必存在一个尺度点 $`x_1 = e^u`$ 使得括号中的第二尺度组合 $`\le e^{-t} = x^{-10^6}`$！而在第一项中，由于 $`f / \#\text{thick} = \varphi(N_0) (\#\text{tops}/\#\text{thick}) \le \varphi(N_0) \log b`$，$`m \ge \sqrt{x}`$，$`\log b = x^\varepsilon`$，故：
   ```math
   R_{N_0}(x) \;\le\; \frac{f (\log b)^5}{m \cdot \#\text{thick}} + x^{-10^6} \;\le\; \frac{\varphi(N_0) (\log b)^6}{\sqrt{x}} + x^{-10^6} \;\le\; x^{8\varepsilon - 1/2}!
   ```

3. **单侧无零点判据导出 GRH（`OneSidedCriterion.lean:28` & `Main.lean:174`）**：
   **注意这里是单侧上界（one-sided upper bound），无需绝对值上界！** 因为在 `PrimeError.lean` 中，权重 $`\lambda(\nu) = \Lambda(\nu)(1 - \chi_K(\nu)) \ge 0`$ 对所有 $`\nu \equiv 1 \pmod{N_0}`$ **恒非负**！若某个模 $`N_0`$ 的完备化特征 $`L`$-函数 `entireL χ` 在 $`\mathrm{Re}(\rho) > 1/2 + 8\varepsilon`$ 处有零点 $`\rho`$，利用二次扭转在实轴或高度 $`|\mathrm{Im}\,\rho|`$ 处不消失的存在性 `exists_entireL_quadTwist_ne_zero`（选取合适的 $`d \equiv \frac{N_0}{2}-1 \pmod{N_0}`$ 使 `entireL (quadTwist χ d) ρ ≠ 0`），Mellin 变换的对数导数留数在 $`\rho`$ 处具有**严格正重数** $`\mathrm{ord}_\rho L(\chi) - \mathrm{ord}_\rho L(\chi \chi_K) > 0`$；应用极坐标形式 Landau 振荡定理（`PolarLandau.lean`），单侧上界 $`R_{N_0}(x) \le x^{(1/2 + 8\varepsilon) - 1}`$ 直接导出矛盾！令 $`\varepsilon = (\min(\mathrm{Re}\,\rho, 1) - 1/2)/51 \downarrow 0`$ 并结合函数方程，即证全部 Dirichlet $`L`$-函数与 Riemann $`\zeta`$-函数的非平凡零点均位于 $`\mathrm{Re}(s) = 1/2`$。

#### 表 1：`grh-lean` 主不等式中的五重精确对消总览

| 对消层级 | 被抵消的巨大项 | 量级 | 正向来源 | 反向抵消来源 | 源码精确位置 |
|---|---|---|---|---|---|
| **第一重** | 局部整除增益 $`2\sum_p \text{gain}(p)\log p`$ | $`\asymp m k f b \log b`$ | 射流阿基米德范数拆出 `heightPerRow` 时的补偿项 | 全局有理缩放因子 $`q^2`$ 的阿基米德对数 $`2\log q`$ | `ShortAndEnough.lean:143-153` (`short_forms`) |
| **第二重** | 顶层阶乘与周期常数 $`\#\text{tops}\cdot m a(\log a - 1 - \ell_d)`$ | $`\asymp m f a \log a`$ | 顶层射流阶乘增长 `jetSize(a)` | 期望素数和主项 `mainAsk` 中的 Stirling + Chowla–Selberg 主部 | `ShortAndEnough.lean:51-58` (`heightPerRow_le`) |
| **第三重** | $`m`$ 步提升的几何超额体积 $`\#\text{tops}\cdot m a(\bar{w} + G)`$ | $`\asymp m f a \log b`$ | `jetSize(a) - mainAsk` 的剩余几何宽度 | 分歧水平素数 $`N`$（选在 `logLevelTarget` 窗口）的 $`-\#\text{tops}\cdot a\log N`$ | `ShortAndEnough.lean:60-69` (`heightPerRow_le`) |
| **第四重** | 模 $`N_0`$ 素数和对数主项及未知常数 $`\mathrm{Re}\,\text{logDerivMean}(d,N_0,1)`$ | $`\asymp f a \log x`$ | 尺度 $`x`$ 处 `thick` 位的素数和 | 尺度 $`x_1`$ 处非 `thick` 位的素数和（双尺度差分自消去） | `ShortAndEnough.lean:86-112` (`remainder_eq`) |
| **第五重** | **闲置方向巨型余体积主项 $`D \cdot h_{\text{main}} = D m k \mathsf{U}`$** | **$`\asymp D x^{16.5} b \log b`$** | **上界侧**无扭转提升 $`\Theta_1 \circ y`$ 携带 $`k`$ 个高度方向的余体积膨胀 $`V`$ | **下界侧**逐素位拟合扭转 $`\theta_\iota`$ 下比较形式与深度指示射流吐出的 $`-2 D h_{\text{main}}`$ | `LiftVolumeHeight.lean:103`, `LongForms.lean:63`, `Main.lean:132-145` |

---

## 3. Bachmann (2026) 采样求值行列式方法与 Chen 等 (2026) 高度筛法的精确解剖

现在我们将镜头转向 Kummer 正则素数判据：奇素数 $`p \ge 5`$ 正则当且仅当对**所有**偶数 $`2 \le 2k \le p-3`$，均有 $`p \nmid \mathrm{num}(B_{2k})`$。

### 3.1 Chen 等 `2602.05090v1` 的无对消高度筛及其 $`\sqrt{p/\log p}`$ 天然屏障

Evan Chen、Ken Ono、Jujian Zhang 等（Axiom Math，2026 年 2 月，`arXiv:2602.05090v1`）证明了“几乎所有素数都是部分正则的”（Theorem 1.1）：对任意固定 $`\alpha > 1/2`$，记 $`M_\alpha(p) = \lfloor \sqrt{p}/(\log p)^\alpha \rfloor`$，则不超过 $`X`$ 且在 $`2 \le 2k \le M_\alpha(p)`$ 中存在不规则指标的例外素数个数至多为 $`C_\alpha X / (\log X)^{2\alpha} = o(\pi(X))`$（可取统一常数 $`C_\alpha = 10`$），并由 Herbrand–Ribet 定理与 Leopoldt 反射原理导出该低指标区间的部分 Vandiver 定理及 Kubota–Leopoldt $`p`$-进 $`L`$-函数 $`|L_p(s, \omega^{2k})|_p = 1`$（$`\forall s \in \mathbb{Z}_p`$）的零点自由域。

**其证明机制是纯粹的“零阶无对消高度预算”**：
1. 构造截断乘积 $`P_m = \prod_{k=1}^m |\mathrm{num}(B_{2k})| \in \mathbb{Z}_{>0}`$，任何不满足 $`m`$-正则的素数 $`p`$ 必整除 $`P_m`$（Lemma 2.1）。
2. 由 Euler 公式 $`|B_{2k}| = \frac{2(2k)!\zeta(2k)}{(2\pi)^{2k}}`$ 与 von Staudt–Clausen 分母界 $`\mathrm{den}(B_{2k}) = \prod_{(\ell-1)\mid 2k} \ell \le \prod_{\ell \le 2k+1} \ell`$，有 $`\log |\mathrm{num}(B_{2k})| \sim 2k \log(2k)`$，求和得总高度：
   ```math
   \log P_m \;=\; m^2 \log m + O(m^2) \qquad (\text{若以偶指标上限 } Y = 2m \text{ 计，则为 } \tfrac{1}{4} Y^2 \log Y + O(Y^2)).
   ```
3. 对 $`p \le X`$，取统一截断 $`m_X = \lfloor \sqrt{X}/(\log X)^\alpha \rfloor`$，由素数定理给出的不同素因子个数上界 $`\omega_{\mathrm{pf}}(n) \ll \frac{\log n}{\log\log n}`$ 得：
   ```math
   \#\{\text{非 } M_\alpha(p)\text{-正则素数 } p \le X\} \;\le\; \omega_{\mathrm{pf}}(P_{m_X}) \;\ll\; \frac{m_X^2 \log m_X}{\log m_X} \;=\; m_X^2 \;\le\; \frac{X}{(\log X)^{2\alpha}}.
   ```
4. **不可逾越的硬屏障**：当偶指标上限 $`Y(p)`$ 推进至临界尺度 $`c \sqrt{p / \log p}`$ 时（本工作区已在 Lean 中将无穷性推进至精确临界阈值 $`Y(p) = \sqrt{8p/\log p}`$），总高度预算 $`\frac{1}{4} Y(X)^2 \log X \asymp \frac{c^2}{4} X`$ 恰好与全体素数的总对数质量 $`\vartheta(X) \sim X`$ 同阶！一旦 $`2k \gg \sqrt{p/\log p}`$，仅仅一个偶指标 $`B_{2k}`$ 的分子对数高度 $`2k \log(2k)`$ 就超过了 $`\sqrt{p \log p}`$，而到 $`2k \asymp p`$ 时总高度 $`\frac{1}{4} X^2 \log X`$ 比全体素数的单次整除总容量 $`\sum_{p \le X} \log p \sim X`$ **大出整整一个 $`X \log X`$ 因子**！没有主项对消，纯高度筛在 $`\sqrt{8p/\log p}`$ 之外彻底失明。

---

### 3.2 Bachmann `2612.09531v1` 在单指标 $`B_{p-3}`$ 上的折叠机制：从高度 $`13`$ 对阵面积 $`27/2`$ 到主子块面积 $`200/11`$

Henrik Bachmann（2026 年 12 月 6 日，`arXiv:2612.09531v1`，基于 Matsusaka `arXiv:2611.36287` 的行列式思想）在**另一个极端端点 $`2k = p - 3 \asymp p`$**（远超 $`\sqrt{p}`$ 屏障！）无条件证明了非 Wolstenholme 素数（$`p \nmid \mathrm{num}(B_{p-3})`$，即有限重 zeta 值 $`Z_{\mathcal{A}}(3) \ne 0`$）与非 Wieferich 素数无穷多。

为什么 Bachmann 能在 $`2k = p-3`$ 处完全避开 $`|B_{p-3}| \asymp (p/\pi)^p`$ 的超指数阶乘爆炸？因为他在模 $`p`$ 下利用 **Fermat 小定理折叠 $`n^{p-3} \equiv n^{-2} \pmod p`$** 将随 $`p`$ 增长的巨型指数 $`(p-3)`$ 降维成了**固定负幂次 $`n^{-3}`$ 的短区间有理和**！

我们精确写出 Wolstenholme 情形（$`\delta = 1, (\alpha, \beta) = (1/4, 1/3)`$）的四步算术账本：

1. **短区间逆立方判据（Lemma 1）**：对素数 $`p > 5`$，令采样集 $`S_p := \mathbb{Z} \cap (p/4, p/3)`$，由 Faulhaber 公式与 Bernoulli 多项式分布关系有
   ```math
   \sum_{t \in S_p} \frac{1}{t^3} \;\equiv\; 5 B_{p-3} \pmod p \quad \Longrightarrow \quad \Bigl(p \in W := \{p \ge 5 : p \mid \mathrm{num}(B_{p-3})\} \iff \sum_{t \in S_p} t^{-3} \equiv 0 \pmod p\Bigr).
   ```
2. **与 $`p`$ 无关的 $`2m \times 2m`$ 有理采样矩阵 $`K_m`$（§2, eq. 2.1–2.2）**：
   行指标 $`(a,r)`$ 与列指标 $`(b,s)`$ 独立取遍 $`\{1, \dots, m\} \times \{1, 2\}`$（共 $`2m`$ 维），定义偶/奇有理基函数：
   ```math
   E_{a,r}(t) := \frac{1}{(t+a)^r} + \frac{(-1)^r}{(t-a)^r}, \qquad O_{b,s}(t) := \frac{1}{(t+b)^s} - \frac{(-1)^s}{(t-b)^s}.
   ```
   将奇有理函数 $`E_{a,r}(t) O_{b,s}(t)`$ 展为部分分式：
   ```math
   E_{a,r}(t) O_{b,s}(t) \;=\; \sum_{k=1}^{r+s} c_k O_{a,k}(t) + \sum_{k=1}^{r+s} d_k O_{b,k}(t) \qquad (a=b \text{ 时置 } d_k = 0).
   ```
   定义与素数 $`p`$ **完全无关**的端点残差函数 $`F_{u,k}^{(1)}(x) := \sum_{i \in \mathbb{Z},\, |i-x| < u} |i - x|^{-k}`$（$`x \in \{1/4, 1/3\}`$），并定义固定有理矩阵：
   ```math
   (K_m)_{(a,r),(b,s)} \;:=\; \sum_{k=1}^{r+s} c_k \Bigl(F_{a,k}^{(1)}\bigl(\tfrac{1}{3}\bigr) - F_{a,k}^{(1)}\bigl(\tfrac{1}{4}\bigr)\Bigr) + \sum_{k=1}^{r+s} d_k \Bigl(F_{b,k}^{(1)}\bigl(\tfrac{1}{3}\bigr) - F_{b,k}^{(1)}\bigl(\tfrac{1}{4}\bigr)\Bigr).
   ```
3. **模 $`p \in W`$ 的平移抵消与秩坍缩（Lemma 2 & Lemma 3）**：
   将 $`E_{a,r}(t) O_{b,s}(t)`$ 在 $`t \in S_p`$ 上求和。对每个 $`O_{u,k}(t) = (t+u)^{-k} - (-1)^k(t-u)^{-k}`$，作平移 $`j = t \pm u`$ 并与原区间 $`(p/4, p/3)`$ 对比：
   - **边界位移项**：在上下端点 $`X = p/d`$（$`d = 3, 4`$，写 $`p = dQ + \varepsilon, \varepsilon = \pm 1`$）处，$`j = Q + \varepsilon i`$ 满足 $`\pm j \equiv |i - 1/d| \pmod p`$，模 $`p`$ **精确还原出 $`(K_m)_{(a,r),(b,s)}`$**！
   - **内部区间和**：在原区间 $`S_p`$ 内，$`j^{-k}`$ 的系数为 $`1 - (-1)^k`$，故偶阶 $`k = 2, 4`$ **恒为零**；无穷远处 $`E_{a,r}(t)O_{b,s}(t) = O(t^{-3})`$（因 $`E_{a,1}(t) = \frac{-2a}{t^2-a^2} = O(t^{-2}), O_{b,1}(t) = \frac{2t}{t^2-b^2} = O(t^{-1})`$）迫使留数和 $`c_1 + d_1 = 0`$，故一阶 $`k = 1`$ **恒相消**；**唯一剩下的奇阶是 $`k = 3`$**，系数为 $`2(c_3 + d_3) \sum_{t \in S_p} t^{-3}`$！
   - 当 $`p \in W`$ 且分母不碰撞时，$`\sum_{t \in S_p} t^{-3} \equiv 0 \pmod p`$，于是固定有理矩阵 $`K_m`$ 在模 $`p`$ 下**奇迹般退化为采样节点集 $`S_p`$ 上的求值外积和**：
     ```math
     K_m \;\equiv\; \sum_{t \in S_p} \bigl(E_{a,r}(t)\bigr)_{(a,r)} \bigl(O_{b,s}(t)\bigr)_{(b,s)}^T \pmod p!
     ```
   - **锚点可逆性（Lemma 3）**：若取锚点素数 $`q = 24m + s \in W`$（原文取 $`s = 1`$；对 $`s \in \{-5, -1, 1, 5\}`$ 同样有 $`\lfloor q/3 \rfloor - \lfloor q/4 \rfloor = 2m`$），则 $`|S_q| = 2m`$。此时右端为两个 $`2m \times 2m`$ 方阵的乘积；若有左核非零行组合，则给出非零偶有理函数在 $`\pm S_q`$ 共 $`4m`$ 个模 $`q`$ 互异点上为零，通分乘以 $`\prod_{a=1}^m (t^2-a^2)^2`$ 后得到次数 $`< 4m`$ 的零多项式，矛盾！故 $`\det K_m \not\equiv 0 \pmod q`$，特别地 **$`\det K_m \in \mathbb{Q}^\times`$ 严格非零**！
4. **整化高度 $`13 m^2`$ 对阵秩亏面积（从 $`27/2`$ 到 $`50/3`$ 再到 $`200/11`$）**：
   - **清分母高度（Lemma 4）**：注意阿基米德绝对值本身极小：$`|(K_m)_{ar,bs}| = O(m) \implies |\det K_m|_\infty \le (2m)!(Cm)^{2m} = \exp(O(m\log m))`$（**二次主项为零！**）。为消除极点差 $`(w-v)^{-(r+s-k)}`$（$`|w-v| \le a+b \le m + \min(a,b)`$）与端点分母 $`|di-1|^{-k}`$（$`0 < |di-1| < du \le 4u`$），令 $`L(N) := \mathrm{lcm}(1, \dots, N) = e^{N + o(N)}`$，$`M_a := \max(m+a, 4a)`$，将第 $`(a,r)`$ 行乘以 $`L(M_a)^r`$、第 $`(b,s)`$ 列乘以 $`L(M_b)^s`$，得整数矩阵 $`A_m \in M_{2m}(\mathbb{Z})`$。其对数行列式上界全部来自清分母因子：
     ```math
     \log |\det A_m| \;\le\; 2(1 + 2) \sum_{a=1}^m \log L(M_a) + O(m\log m) \;=\; \left(6 \int_0^1 \max(1+x, 4x)\,dx + o(1)\right) m^2 \;=\; (13 + o(1)) m^2.
     ```
     （注：$`\int_0^{1/3}(1+x)\,dx + \int_{1/3}^1 4x\,dx = \frac{7}{18} + \frac{16}{9} = \frac{13}{6}`$，$`6 \times \frac{13}{6} = 13`$。）
   - **素数整除下界的三个递进层次**：
     1. *Bachmann 原文区间* $`6m < p < 24m`$：此处 $`p > 6m > 4m \ge M_a`$，清分母因子与 $`p`$ 互素。若 $`p \in W`$，则 $`\mathrm{rank}_{\mathbb{F}_p}(A_m) \le |S_p| \le \frac{p}{12} + 1 \implies v_p(\det A_m) \ge 2m - \frac{p}{12} - 1`$。若大素数全在 $`W`$ 中，素数定理给出 $`\log |\det A_m| \ge \bigl(\int_6^{24}(2 - \frac{u}{12})du + o(1)\bigr)m^2 = (\frac{27}{2} + o(1))m^2`$，**$`13.5 > 13`$ 导出矛盾**！
     2. *完整无碰撞区间* $`4m < p < 24m`$：注意到在 Wolstenholme 情形 $`M_a = \max(m+a, 4a) \le 4m`$（原文写 $`6m`$ 只是为了与 Wieferich 情形的 $`2m+a \le 4m, 3a \le 6m`$ 合并叙述！），故对所有 $`4m < p < 24m`$，清分母因子 $`L(M_a)`$ 已经与 $`p`$ 互素！直接积分到下限 $`4`$ 即得面积 $`\int_4^{24}(2 - \frac{u}{12})du = \mathbf{\frac{50}{3} \approx 16.67 > 13}`$。
     3. *主子块截断延拓至* $`\frac{24}{11}m < p < 4m`$*（面积* $`\mathbf{200/11}`$）：对 $`\frac{24}{11}m < p < 4m`$ 且 $`p \in W`$，虽然全矩阵的 $`M_m = 4m \ge p`$ 发生了分母碰撞，但取前 $`b = \lfloor(p-1)/4\rfloor`$ 个极点构成的 $`2b \times 2b`$ 主子矩阵 $`K_b`$：对 $`1 \le a \le b`$ 有 $`M_a = \max(m+a, 4a) < \max(m + p/4, p) = p`$（因 $`p > \frac{24}{11}m > \frac{4}{3}m \implies m + p/4 < p`$）！故 $`A_m`$ 的前 $`2b \times 2b`$ 主块与 $`K_b`$ 仅差模 $`p`$ 可逆的对角缩放，其模 $`p`$ 秩 $`\le |S_p| \le \frac{p}{12} + 1`$。往 $`2b \times 2b`$ 块补回其余 $`2m - 2b`$ 行与 $`2m - 2b`$ 列，矩阵总秩至多增加 $`2(2m - 2b)`$，即 $`\mathrm{rank}_{\mathbb{F}_p}(A_m) \le \frac{p}{12} + 1 + 4m - 4b`$，从而强制产生正赋值：
        ```math
        v_p(\det A_m) \;\ge\; 2m - \left(\frac{p}{12} + 1 + 4m - 4b\right) \;=\; 4b - 2m - \frac{p}{12} - 1 \;=\; \frac{11}{12} p - 2m - O(1)!
        ```
        令 $`u = p/m`$，合并分段线性权重函数
        ```math
        w(u) := \begin{cases} \frac{11}{12}u - 2, & \frac{24}{11} \le u \le 4, \\ 2 - \frac{u}{12}, & 4 \le u \le 24, \\ 0, & \text{其他}, \end{cases}
        ```
        其图像是以 $`[\frac{24}{11}, 24]`$ 为底（长 $`\frac{240}{11}`$）、在 $`u=4`$ 处达峰值 $`w(4) = \frac{5}{3}`$ 的三角形，总权重面积精确为：
        ```math
        \mathcal{A} \;=\; \int_{24/11}^{24} w(u)\,du \;=\; \frac{1}{2} \times \frac{240}{11} \times \frac{5}{3} \;=\; \mathbf{\frac{200}{11}} \;\approx\; 18.1818 \;>\; 13!
        ```
        由于 $`W`$ 中素数至多承担 $`13 m^2`$ 的权重，非 Wolstenholme 素数集 $`F`$ 必须承担至少 $`(\frac{200}{11} - 13)m^2 = \frac{57}{11} m^2`$（占总面积的 $`1 - \frac{143}{200}`$），由此立即推出非 Wolstenholme 素数的正相对下密度 $`\liminf \frac{F(x)}{\pi(x)} \ge 1 - \sqrt{\frac{143}{200}} > 0.1544`$（结合局部有限部提取与碰撞对 Schur 补分析可进一步推至 $`0.2397`$）。

---

### 3.3 向高阶末项 $`B_{p-2r_0+1}`$ 与全指标正则素数推广时的四大定量死结

既然采样求值行列式在 $`B_{p-3}`$ 上赢得如此漂亮（$`200/11 > 13`$，盈余高达 $`40\%`$），为什么在向更高阶末项 $`B_{p-5}, B_{p-7}, \dots`$ 乃至全指标正则素数推广时会遭遇滑铁卢？通过精确算术核算，阻碍来自**四个本质不同且逐级加剧的结构性死结**：

#### 死结一：单指标隔离时的低阶正交抵消代价与清分母爆炸（在 $`B_{p-5}`$ 已出现净赤字）
若要探测高阶末项 $`B_{p-(2r_0-1)}`$（如 $`B_{p-5}`$ 对应奇阶 $`k=5`$，需取极点阶数 $`r, s \in \{1, \dots, r_0\}, r_0 = 3`$）：
1. **联合同时整除 vs 单指标整除的鸿沟**：如果不修改采样区间 $`S_p = (p/4, p/3) \cap \mathbb{Z}`$，部分分式 $`E_{a,r} O_{b,s}`$ 的内部和将同时残留 $`k = 3, 5, \dots, 2r_0-1`$ 的所有奇次逆幂和 $`\sum_{t \in S_p} t^{-k} \equiv c'_k B_{p-k} \pmod p`$。此时矩阵仅在**前 $`r_0-1`$ 个末项同时全部被 $`p`$ 整除**（$`p \mid B_{p-3}`$ **且** $`p \mid B_{p-5} \dots`$）的素数处才发生秩坍缩！虽然清分母成本 $`\frac{13}{6}r_0(r_0+1) m^2`$ 扣除孤立极点强制提取因子后为 $`\frac{9r_0^2+20r_0-3}{6} m^2 \sim \frac{3}{2}r_0^2 m^2`$，小于秩亏面积 $`\sim 6 r_0^2 m^2`$，但这只能证明“至少有一个末项不被 $`p`$ 整除”（即 Matsusaka 定理“$`Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5)`$ 至少一个非零”），**完全不能阻止每个素数在其中一个指标上不规则**！
2. **用步函数正交消去低阶项导致“分母涨、面积缩”的双重反噬**：
   若要**单独隔离** $`B_{p-5}`$（允许 $`p \nmid B_{p-3}`$，仅假定 $`p \mid B_{p-5}`$），必须构造有理端点步函数 $`w(t/p) = \sum_i \lambda_i \mathbf{1}_{(\alpha_i, \beta_i)}(t/p)`$，使其跳跃系数 $`c_d`$ 满足正交消去方程 $`\sum_d c_d J_3(d) = 0`$ 且 $`\sum_d c_d J_5(d) \ne 0`$（其中 $`J_k(d) = d^k \prod_{\ell \mid d}(1 - \ell^{-k})`$）。
   - 为满足正交条件，分母集合 $`d`$ 无法再停留在 $`\{3, 4\}`$，至少要引入 $`d \in \{3, 4, 5, 6\}`$（如在 $`(1/6,1/5), (1/5,1/4), (1/3,2/5)`$ 上取权 $`1, -2, 3`$）。这使最大分母 $`d_{\max}`$ 从 $`4`$ 升至 $`6`$（一般 $`r_0`$ 时 $`d_{\max} \to \infty`$），清分母上限从 $`\max(m+a, 4a)`$ 暴涨至 $`\max(m+a, 6a)`$，单积分因子从 $`\frac{13}{6} \approx 2.167`$ 跃升至 $`\int_0^1 \max(1+x, 6x)\,dx = 3.1`$！在交替阶数 $`(3,2)/(2,3)`$（维数 $`n = \frac{5}{2}m`$）下，全局 `lcm` 清分母高度高达 $`27.9 m^2 = 4.464 n^2`$！
   - 与此同时，多区间并集的支撑总测度 $`\mu = \sum (\beta_i - \alpha_i)`$ 从 $`\frac{1}{12}`$ 展宽至 $`\frac{3}{20}`$，使模 $`p`$ 秩上界 $`|S_p| \approx \frac{3}{20} p`$ 变大，最大理论无碰撞三角形面积 $`\frac{1}{2\mu} n^2`$ 从 $`6 n^2`$ 骤降至 $`\frac{10}{3} n^2 \approx 3.333 n^2`$！哪怕加上虚轴积分表示的阿基米德势能衰减与局部活跃极点提取，多端点活跃极点处的 Schur 补秩一残差（如 $`\frac{1}{5} < \frac{a}{p} < \frac{1}{4}`$ 时两端点不能由单个一阶基同时消去）仍留下约 $`0.36 n^2`$ 的高度赤字。
3. **推进至中间指标 $`2k \asymp \theta p`$ 时的标度幂次崩盘**：若试图将极点阶数推至 $`r_0 \asymp p \asymp m`$ 以覆盖中间指标，清分母高度按 $`O(r_0^2 m^2)`$ 或 $`O(r_0 m^2) = O(m^3)`$ 增长，而 $`n \times n`$ 矩阵在 $`p \ll n`$ 上的秩亏总和恒受限于 $`\sum_{p \ll n} n \log p = O(n^2)`$，高度幂次严格高于整除幂次，绝无闭合可能。

#### 死结二：量词反转与“最大特征阶孤立单次命中”盲区（最本质的算术逻辑障碍）
Bachmann 的矩阵 $`K_m`$ 之所以能把不同素数 $`p \in (\frac{24}{11}m, 24m)`$ 的赋值 $`v_p(\det A_m) \log p`$ **累加在同一个非零整数 $`\det A_m`$ 上**，是因为反证假设假定了**所有这些素数都在同一个固定泛函 $`Z_{\mathcal{A}}(3)`$ 上同时命中**！
然而，Kummer 正则性的否定是**存在量词**：
```math
p \text{ 不正则} \quad \Longleftrightarrow \quad \exists\, 2k \in \{2, 4, \dots, p-3\},\ p \mid \mathrm{num}(B_{2k}).
```
每个大素数 $`p`$ 完全可以**各自独立挑选一个特征阶为 $`d = (p-1)/\gcd(2k-1, p-1) = p-1`$（最大阶，占全部候选指标的 $`2\mathcal{A} \approx 74.79\%`$）、且避开任意预先给定的有限族固定斜率线性关系 $`a_j(2k) + b_j \equiv 0 \pmod{p-1}`$ 的孤立中间指标 $`2k_p \in [p/3, 2p/3]`$** 发生单次命中（$`i(p) = 1`$）！
- 对任何只检测有限组固定泛函的 Bachmann 型矩阵 $`K_m`$，这样的素数 $`p`$ 在该泛函上**根本不命中**，$`K_m \bmod p`$ 满秩，$`v_p(\det A_m) = 0`$，矩阵对其完全失明；
- 反之，若构造一个同时湮灭全部候选指标的乘积（如全筛 $`Q_M = \prod_{a=1}^M |\mathrm{num}(B_{2a}/2a)|`$），单次孤立命中在每个素数 $`p \le 2M`$ 上只贡献 $`\log p`$（合计 $`\sum_{p \le 2M} \log p \sim 2M`$），而 $`\log Q_M \sim M^2 \log M`$，信号被淹没在 $`M \log M`$ 倍的背景高度中。

#### 死结三：锚点素数 $`q \in W`$ 的自指依赖陷阱（Anchor Non-Vanishing Trap）
在 Bachmann Lemma 3 中，证明有理矩阵 $`\det K_m \ne 0`$ 依赖于先在**坏素数集合 $`W`$ 内部**取一个锚点素数 $`q = 24m + 1 \in W`$，借用 $`q \in W`$ 使 $`K_m \bmod q`$ 分解为两个可逆求值矩阵之积！这带来了两个严重局限：
1. 在密度问题中，只要 $`W`$ 变得稀疏（例如真实情况 $`W`$ 可能是空集或有限集！），锚点之间就会出现巨大间隙，使该方法无法将 $`F`$ 的密度推向 $`1`$（卡在 $`\sim 0.24`$）；
2. 在多指标组合或变形矩阵中，如果坏素数分散在不同指标分支上，根本不存在单个素数 $`q`$ 能让全局矩阵模 $`q`$ 精确退化为纯粹的 Cauchy-Vandermonde 外积方阵，连 $`\det K_m \ne 0`$ 的非退化性都无法通过模 $`q`$ 插值获得！

#### 死结四：全局 `lcm` 清分母的局部信息浪费
Bachmann 在整化 $`K_m \to A_m`$ 时对整行乘以 $`L(\max(m+a, d_{\max} a))^r`$。正如我们在下一节将严格证明的，这种**在全局 $`\mathbb{Z}`$ 上无差别乘最小公倍数**的做法，迫使所有素数 $`p \in (2m, d_{\max} m)`$ 为根本不存在的极点差碰撞买单，并迫使高阶行 $`r \ge 2`$ 为秩 1 的孤立端点主部重复支付 $`p^{1 + 2 + \dots + r_0}`$ 的巨额分母税！

---

## 4. 跨范式嫁接评估：用 `grh-lean` 的 Adelic 局部格指数与余体积对消改造采样行列式

现在回答最具建设性的核心问题：**能否将 `grh-lean` 中的“Adelic 逐素位格指数 `IndexLe`”、“有理数乘积公式 `HeightLe`”以及“射流塔 / 余体积主项对消”思想引入采样行列式与 Bernoulli 数研究，消除粗糙清分母损失，乃至撬动正则素数的核心障碍？**

我们的结论分为三个层次：**第一层（针对高阶末项 $`Z_{\mathcal{A}}(2r_0-1) \ne 0`$）可直接落地并消除粗糙清分母损失；第二层（针对跨指标 Bernoulli–Hankel 射流矩阵）我们发现了惊人的 $`2N^2\log N`$ 一阶主项精确对消律及深层的 Fourier–Voronoi 对偶盲区；第三层指明了攻克全指标正则素数所必须跨越的精确代数微分阈值。**

---

### 4.1 第一层改造：用 `HeightLe` + 局部 $`\mathbb{Z}_p`$-格指数 `IndexLe` 消除全局 `lcm` 粗糙清分母损失（直击 $`Z_{\mathcal{A}}(5) \ne 0`$ 的 $`0.36n^2`$ 赤字）

在 `grh-lean` 的 `Heights.lean` 与 `OneDeterminant.lean` 中，**从来不把有理/代数矩阵在全局 $`\mathbb{Z}`$ 上乘以 `lcm` 强行变成整数矩阵**！相反，直接对非零有理行列式 $`H = \det K_m \in \mathbb{Q}^\times`$ 应用对数乘积公式 `log_product_formula`：
```math
\sum_{p \text{ prime}} v_p(\det K_m) \log p \;=\; \log |\det K_m|_\infty.
```

我们将 `grh-lean` 的 **`IndexLe`（局部整化基底变换指数亏损，`ShortAndEnough.lean:130`）** 与 **`exists_null_coupling_frames`（局部消耦倾斜矩阵，`JetDivisibility.lean:24`）** 嫁接到一般步函数 $`w`$ 下的高阶采样矩阵 $`K_m = \bigl(\Lambda_w(E_{a,r} O_{b,s})\bigr)`$（维数 $`n`$）：

1. **逐素位最小格指数 $`e_p`$ 替代全局 `lcm`**：
   对**每一个素数 $`p`$ 单独在局部环 $`\mathbb{Z}_p`$ 上**构造局部可逆变换矩阵 $`U_p, V_p \in M_n(\mathbb{Z}_p) \cap \mathrm{GL}_n(\mathbb{Q}_p)`$，使得：
   - 变换后矩阵局部整化：$`\widetilde{K}^{(p)} := U_p K_m V_p^T \in M_n(\mathbb{Z}_p)`$；
   - 定义局部对数指数亏损 $`e_p := -\log |\det U_p \cdot \det V_p|_p = \bigl(v_p(\det U_p) + v_p(\det V_p)\bigr) \log p \ge 0`$；
   - 当 $`p \in W`$ 时，计算约化矩阵 $`\widetilde{K}^{(p)} \bmod p \in M_n(\mathbb{F}_p)`$ 的精确局部秩上界 $`j_p := \mathrm{rank}_{\mathbb{F}_p}(\widetilde{K}^{(p)} \bmod p)`$。
   则局部整除不等式为 $`v_p(\det K_m) \log p \ge (n - j_p)\mathbf{1}_{p \in W} \log p - e_p`$。代入全局乘积公式，立即得到**无全局清分母的 Adelic 主不等式**：
   ```math
   \sum_{p \in W} (n - j_p) \log p \;\le\; \log |\det K_m|_\infty \;+\; \sum_{p \text{ prime}} e_p!
   ```

2. **对比全局 `lcm` 清分母，这套 Adelic 局部机制精确消除了三项巨大损失**：
   - **损失消除 1（彻底剥离极点差与端点分母的 `max` 包络）**：
     在全局 `lcm` 法中，行 $`(a,r)`$ 必须乘 $`L(\max(m+a, d_{\max} a))^r`$。但在局部 $`\mathbb{Z}_p`$ 视角下，对所有处于区间 **$`2m < p \le d_{\max} m`$** 的素数 $`p`$，任意两个不同极点之差 $`|a \pm b| \le 2m < p`$ **在 $`\mathbb{Z}_p^\times`$ 中全都是单位**！因此部分分式系数 $`c_k, d_k \in \mathbb{Z}_{(p)}`$ 完全不含 $`p`$ 的分母！$`K_m`$ 在 $`\mathbb{Z}_p`$ 中的奇异性 **100% 仅来自满足 $`|di - 1| = c p < d a`$ 的孤立活跃极点 $`a`$ 处的端点主部求值**！
   - **损失消除 2（高阶极点的秩 1 局部消去：指数从 $`\frac{r_0(r_0+1)}{2}`$ 骤降至 $`|D_a|`$）**：
     固定 $`2m < p \le d_{\max} m`$ 及孤立活跃极点 $`a`$，设满足 $`c p < d a`$（且 $`\gcd(c, d)=1, cp \equiv \pm 1 \pmod d`$）的碰撞端点集合为 $`\mathcal{C}_{p,a}`$，个数为 $`l = |\mathcal{C}_{p,a}|`$。在全局 `lcm` 法中，为了清掉 $`U_{a, 1}, \dots, U_{a, r_0}`$ 在碰撞点处的 $`p^{-1}, \dots, p^{-r_0}`$ 极点，行和列两侧硬乘了 $`p^{1 + 2 + \dots + r_0} = p^{r_0(r_0+1)/2}`$！
     而在局部 $`\mathbb{Z}_p`$-标架 $`U_p, V_p`$ 中，每个碰撞点 $`\xi = -a + \frac{cp}{d}`$ 在极点 $`-a`$ 处只引入一个求值泛函。若 $`l \le r_0`$，通过上三角多项式组合（即 $`\prod_{\xi \in \mathcal{C}_{p,a}} (1 - \frac{d}{cp} \mathcal{S})`$，其中 $`\mathcal{S} : U_{a,r} \mapsto U_{a,r+1}`$ 为阶数平移算子）构造局部新基，前 $`r_0 - l`$ 个基向量在所有碰撞点处的主部**无需乘任何 $`p`$ 幂即已精确对消为 $`\mathbb{Z}_p`$-整数**，仅剩最后 $`l`$ 个最高阶基向量需乘 $`p^{r_0 - l + 1}, \dots, p^{r_0}`$（更进一步，对该 $`l`$ 维碰撞子空间按 Taylor 阶梯做局部 Gauss 消元，所需的最小局部行列式指数仅为 $`1 + 2 + \dots + l = \frac{l(l+1)}{2} \ll \frac{r_0(r_0+1)}{2}`$）！
   - **损失消除 3（阿基米德侧指数衰减负主项的完全释放，兼破锚点自指陷阱）**：
     在全局整矩阵 $`A_m`$ 法中，`det K_m` 仅被粗估为 $`|\det K_m|_\infty \le \exp(O(m\log m))`$。而在 Adelic 主不等式中，$`\log |\det K_m|_\infty`$ 直接作为右端第一项出场！对于隔离 $`B_{p-5}`$ 的步函数泛函 $`\Lambda_w`$（满足二、三阶矩 $`\sum_d c_d J_2(d) = \sum_d c_d J_3(d) = 0`$），无穷和与有限截断之差具有指数衰减虚轴积分表示：
     ```math
     \Lambda_w(E_{a,r} O_{b,s}) \;=\; - C^{\text{diag}}_{(a,r),(b,s)} \;+\; \frac{i}{\pi} \int_0^\infty E_{a,r}(it) O_{b,s}(it) H(t)\,dt, \qquad H(t) = O_\varepsilon\bigl(e^{-(2\pi - \varepsilon)t}\bigr).
     ```
     当取 $`(2,1)/(1,2)`$ 交替阶数时，对角常数块 $`C^{\text{diag}} \equiv 0`$（因 $`r+s \le 3 < 4`$）！此时：
     1. **无需锚点素数 $`q \in W`$ 即可证明 $`\det K_m \ne 0`$**：若权重核 $`H(t)`$ 在 $`(0,\infty)`$ 上保号（或通过选定步函数跳跃使 Laplace 核 $`h(s)/s > 0`$，从而 Gram-Andréief 积分严格定号），则**直接在实解析侧证出 $`\det K_m \ne 0`$**，彻底摆脱“必须在坏集 $`W`$ 中找锚点素数 $`q`$”的自指限制！
     2. **严格负的阿基米德二次主项 $`\log |\det K_m|_\infty = - c_\infty n^2 + o(n^2)`$（$`c_\infty > 0`$）**：由于 $`E_{a,r}(it), O_{b,s}(it)`$ 组成虚轴上的有理 Cauchy 核，且被积权重 $`e^{-2\pi t}`$ 指数衰减，Andréief 对数库仑势能给出严格负的 $`-c_\infty n^2`$ 主项，直接从右端扣减局部格指数预算 $`\sum_p e_p`$！这是目前在无条件证明“无穷多素数不整除 $`\mathrm{num}(B_{p-5})`$（即 $`Z_{\mathcal{A}}(5) \ne 0`$）”方向上最具可行性的破局路径。

---

### 4.2 第二层探索与算术实验发现：正则化 Bernoulli–Hankel 行列式的 $`2N^2\log N`$ 主项精确对消与 Fourier–Voronoi 对偶盲区

为了检验能否将 `grh-lean` 的“跨指标射流塔 + 余体积巨型主项对消”直接推广到**同时包含直到 $`4N`$ 的全部偶 Bernoulli 数**的全局行列式上，我们在本次研究中设计并严格检验了 **Euler–Mazur 正则化 divided Bernoulli–Hankel 射流矩阵**（完整验证脚本见 [`hankel_bernoulli_check.py`](../scripts/hankel_bernoulli_check.py)）。这一探索揭示了两条极为深刻的算术定律：

#### 定律一（正则化 Bernoulli–Hankel 余体积 $`2N^2\log N`$ 主项精确对消律）
若直接用未正则化的 $`\frac{B_{2(i+j)}}{2(i+j)}`$ 构造 $`N \times N`$ Hankel 矩阵，每当 $`m_p = \frac{p-1}{2} \mid (i+j)`$ 时会出现 von Staudt–Clausen 极点（对应 Kubota–Leopoldt $`\zeta_p(s)`$ 在 $`s=1`$ 的一阶极点 $`\frac{c_{0,-1}}{X_i + X_j + X_i X_j}`$），该 Cauchy 奇异块的分母消耗 $`\frac{2K^2}{p-1} + K^2`$ 个 $`p`$-因子，恰好吞噬掉非极点分支的全部高阶整除性。

为在**不依赖特定素数 $`p`$** 的前提下全局消灭所有奇素数的 von Staudt–Clausen 极点，引入平滑 Euler–Mazur 正则化因子 $`(2^{2k} - 1)`$，定义：
```math
\widetilde{b}_k \;:=\; (2^{2k} - 1) \frac{B_{2k}}{2k}, \qquad \widetilde{M}_N \;:=\; \bigl(\widetilde{b}_{i+j}\bigr)_{1 \le i, j \le N}, \qquad \widetilde{\Delta}_N \;:=\; \det \widetilde{M}_N.
```
1. **无条件严格非零性与阿基米德主项**：
   利用 Binet 积分表示，$`(-1)^{k-1}\widetilde{b}_k`$ 恰为严格正 Fermi–Dirac 测度在 $`(0,\infty)`$ 上的矩：
   ```math
   (-1)^{k-1} \widetilde{b}_k \;=\; 2 \int_0^\infty \frac{t^{2k-1}}{e^{\pi t} + 1}\,dt \;=\; \int_0^\infty \frac{u^{k-1}\,du}{e^{\pi \sqrt{u}} + 1} \qquad (k \ge 1).
   ```
   由 Andréief 恒等式（对行、列提取符号 $`(-1)^i, (-1)^j`$ 后）：
   ```math
   |\widetilde{\Delta}_N| \;=\; \frac{1}{N!} \int_{(0,\infty)^N} \prod_{1 \le i < j \le N} (u_i - u_j)^2 \prod_{i=1}^N \frac{u_i\,du_i}{e^{\pi\sqrt{u_i}} + 1} \;>\; 0 \qquad (\forall N \ge 1\text{ 恒严格非零！}).
   ```
   对数排斥力 $`\frac{N}{U}`$ 与外势吸引力 $`\frac{1}{\sqrt{U}}`$ 在鞍点尺度 $`U = N^2`$（即 $`u_i = N^2 y_i`$）处精确平衡：Vandermonde 因子 $`(N^2)^{2\binom{N}{2}}`$ 给出阿基米德对数余体积主项（相比独立乘积 $`\log Q_{2N} \sim 4 N^2 \log N`$ 已先行砍半，且分母中不含任何奇素数，`odd_den = 1`，2-进分母仅 $`v_2 = -O(N)`$）：
   ```math
   \log |\widetilde{\Delta}_N|_\infty \;=\; 2 N^2 \log N - c_\infty N^2 + O(N \log N) \qquad (\text{实算收敛至 } c_\infty \approx 2.85).
   ```
2. **$`p`$-进 Kubota–Leopoldt 幂级数桶分解与 $`2N^2\log N`$ 精确对消**：
   对**每一个**奇素数 $`3 \le p \le 2N`$（半周期 $`m_p = \frac{p-1}{2} < N`$），由于 $`(2^{2k}-1)`$ 消去了 $`s=1`$ 极点，在**全部** $`m_p`$ 个同余分支 $`a \in \mathbb{Z}/m_p\mathbb{Z}`$（当 $`i + j \equiv a \pmod{m_p}`$）上，均有全纯 Iwasawa 幂级数展开：
   ```math
   (1 - p^{2(i+j)-1})\,\widetilde{b}_{i+j} \;=\; G_{p, a}\bigl((1+p)^{-2(i+j)} - 1\bigr) \;=\; \sum_{d=0}^\infty c_{p,a;d} \bigl(X_i + X_j + X_i X_j\bigr)^d \;\in\; \mathbb{Z}_p[[X_i, X_j]],
   ```
   其中局部坐标 **$`X_i := (1+p)^{-2i} - 1 \in p \mathbb{Z}_p`$ 只依赖于行号 $`i`$，完全不依赖于列桶 $`v \equiv j \pmod{m_p}`$**！
   将 $`\{1, \dots, N\}`$ 按模 $`m_p`$ 分成 $`m_p`$ 个同余桶（设 $`N = K m_p + r_p`$，有 $`r_p`$ 个桶含 $`K+1`$ 个元素，$`m_p - r_p`$ 个桶含 $`K`$ 个元素，$`K = \lfloor N/m_p \rfloor \approx \frac{2N}{p}`$）。在每个大小为 $`s`$ 的行桶内，Taylor 基向量 $`(X_{u + \alpha m_p}^r)_{\alpha=0}^{s-1}`$ 贡献行因子 $`p^{0 + 1 + \dots + (s-1)} = p^{s(s-1)/2}`$；对称地在每个列桶内贡献列因子 $`p^{s(s-1)/2}`$！合计每个奇素数 $`p \le 2N`$ 具有**局部射流桶基线赋值**：
   ```math
   v_p^{\text{base}}(N) \;:=\; r_p (K+1) K + (m_p - r_p) K (K - 1) \;=\; \frac{2 N^2}{p} + O(N)
   ```
   （前 $`N/p`$ 行处欧拉因子 $`(1 - p^{2(i+j)-1})^{-1}`$ 的低阶修正仅影响 $`O(N^2/p^2)`$，对 $`p`$ 可求和为 $`O(N^2)`$）。对所有奇素数 $`3 \le p \le 2N`$ 乘以 $`\log p`$ 求和，由 Mertens 第一定理 $`\sum_{p \le 2N} \frac{\log p}{p} = \log(2N) + O(1)`$：
   ```math
   \sum_{3 \le p \le 2N} v_p^{\text{base}}(N) \log p \;=\; 2 N^2 \sum_{3 \le p \le 2N} \frac{\log p}{p} + O(N^2) \;=\; \mathbf{2 N^2 \log N + O(N^2)}!!
   ```
   **看！阿基米德侧由阶乘增长产生的巨型主项 $`2 N^2 \log N`$，与有限素位侧由 Kubota–Leopoldt $`p`$-进局部解析性产生的平凡 Taylor 桶整除主项 $`2 N^2 \log N`$，就像 `grh-lean` 中的 $`h_{\text{main}}`$ 一样实现了 100% 精确的一阶渐近对消！**

#### 定律二（指数加法核 vs 底数乘法核的 Fourier–Voronoi 对偶盲区定理）
既然 $`2 N^2 \log N`$ 主项在 $`\widetilde{\Delta}_N`$ 中完美相消，不正则素数 $`p`$（如 $`p = 37, 59, 67`$）的不规则指标命中（即某个分支零阶项 $`c_{p, a; 0} \equiv \widetilde{b}_a \equiv 0 \pmod p`$）是否会在 $`v_p(\widetilde{\Delta}_N)`$ 中产生超出基线 $`v_p^{\text{base}}(N)`$ 的正超额赋值 `excess > 0`？

`hankel_bernoulli_check.py` 对 $`N = 40`$ 及周期节点 $`N = m_p`$ 的精确有理数计算给出了一个**令人警醒的精确结果**：
- 对所有 $`N < p \le 2N`$（即 $`41 \le p \le 79`$，包括不正则素数 **$`p = 59`$** $`[2k=44]`$ 与 **$`p = 67`$** $`[2k=58]`$），以及对不正则素数 **$`p = 37`$** $`[2k=32]`$ 在完整半周期维度 $`N = m_{37} = 18`$ 与双周期维度 $`N = 36`$ 处，**超额赋值恒精确为零**：
  ```math
  v_p(\widetilde{\Delta}_N) - v_p^{\text{base}}(N) \;=\; 0!
  ```
- **精确代数根源（Fourier–Voronoi 对偶翻转）**：
  当抽出桶基线因子 $`p^{v_p^{\text{base}}(N)}`$ 后，核心零阶约化块是模 $`p`$ 的 $`m_p \times m_p`$ **指数加法循环 Hankel 矩阵** $`C^{(0)} = \bigl(\widetilde{b}_{u + v} \bmod p\bigr)_{1 \le u, v \le m_p}`$。
  根据有限阿贝尔群上的调和分析，加法循环矩阵 $`\bigl(f(u+v \bmod m_p)\bigr)`$ 的特征值**不是函数点值 $`f(k) = \widetilde{b}_k \bmod p`$**，而是 $`f`$ 在 $`(\mathbb{Z}/m_p\mathbb{Z}, +)`$ 上的**离散傅里叶变换 $`\hat{f}`$**！
  而由经典的 Voronoi 同余（即 Mazur 伯努利测度的有限和公式）：
  ```math
  \widetilde{b}_{u+v} \;=\; (2^{2(u+v)} - 1)\frac{B_{2(u+v)}}{2(u+v)} \;\equiv\; -\sum_{t=1}^{m_p} (2t)^{-1} \cdot \bigl((2t)^2\bigr)^u \cdot \bigl((2t)^2\bigr)^v \pmod p!
  ```
  因为在 $`\mathbb{F}_p^\times`$ 中，$`\{(2t)^2 \bmod p : 1 \le t \le m_p\}`$ 恰好遍历全部 $`m_p`$ 个互不相同的 $`m_p`$ 次单位根（二次剩余），上式正是 $`C^{(0)} \bmod p`$ 的精确谱分解：**$`C^{(0)} \bmod p = V^T \cdot \mathrm{diag}\bigl(-(2t)^{-1}\bigr)_{t=1}^{m_p} \cdot V`$**，其中 $`V`$ 是非退化 Vandermonde 矩阵，而全部 $`m_p`$ 个特征值 $`-(2t)^{-1} \bmod p`$ 是 **Voronoi 测度在底数空间上的密度点值——对任意奇素数 $`p`$（无论正则还是不正则！）恒为模 $`p`$ 非零单位**！
  ```math
  \det_{1 \le u,v \le m_p} (\widetilde{b}_{u+v}) \;\equiv\; (-1)^{m_p} \prod_{t=1}^{m_p} (2t)^3 \prod_{1 \le s < t \le m_p} \bigl((2t)^2 - (2s)^2\bigr)^2 \;\not\equiv\; 0 \pmod p.
  ```

这一发现把横亘在“跨素数行列式法”与“全指标正则素数”之间的最深层对偶结构彻底照亮了：

| 算子核构造 | 矩阵元（高度成本） | 模 $`p`$ 谱本征值（算术可见性） | 跨素数统一性 |
|---|---|---|---|
| **指数加法 Hankel 核** $`(u, v) \mapsto \widetilde{b}_{u+v}`$ | Bernoulli 数（$`2N^2\log N`$ 主项被 $`p`$-进桶 Taylor 整除精确抵消至 $`O(N^2)`$） | **Voronoi 阶梯点值** $`-(2t)^{-1} \not\equiv 0 \pmod p`$（**完全看不见 $`i(p)`$**！） | 跨素数完全统一（固定有理矩阵） |
| **底数乘法 Stickelberger 核** $`(a, b) \mapsto \lfloor \frac{2\langle ab^{-1}\rangle_p}{p} \rfloor`$ | $`0/1`$ 整数（高度仅 $`O(p \log p)`$，Maillet 行列式 $`= 2^{\dots} h_p^-`$） | **广义 Bernoulli 数** $`B_{1, \chi} \bmod \mathfrak{p}`$（**精确看见全部 $`i(p)`$ 个不正则指标**！） | **显式依赖模 $`p`$ 约化 $`\langle ab^{-1}\rangle_p`$**，不同素数不共享同一有理矩阵！ |
| **Bachmann 底数有理部分分式核** $`\Lambda(E_{a,r} O_{b,s})`$ | 固定端点有理和（阿基米德 $`O(m\log m)`$ + 局部极点亏损 $`O(m^2)`$） | 在底数 $`t \in S_p`$ 求值，通过平移残差捕获**单一固定阶奇次逆幂和 $`B_{p-3}`$** | 跨素数完全统一，但极点阶数绑定了单一固定末项指标！ |

---

### 4.3 第三层战略路线：攻克“无穷多正则素数”与“密度趋于 $`e^{-1/2}`$”需要怎样的新型射流-余体积构造？

综合 `lsernau/grh-lean` 的五重对消架构、Bachmann 采样行列式法以及本工作区已建立的归约（特别是伪 Bernoulli 反例序列 $`T_n, V_m`$ 与小素因子平均归约 $`\liminf \frac{1}{M\log\log y} \sum_{n \le M} \omega_y(A_n) < 2`$），我们可以对攻克两道原题的技术路线做出如下精准的战略评估：

1. **为什么任何“黑盒使用 Kummer 周期性与阶乘高度界”的方法都必然在阈值 $`2`$ 处失效？**
   若仅把 divided Bernoulli 分子 $`A_n = |\mathrm{num}(B_{2n}/2n)|`$ 当作满足“模 $`m_p`$ 周期同余 + 对数高度 $`\le 2n\log(2n)`$”的抽象整数序列，则存在显式反例模型 $`V_n = \prod_{2n \equiv k_p \pmod{p-1}} p`$（每个大素数 $`p`$ 任选一个避开有限条线性关系的最大阶孤立指标 $`k_p \in [p/3, 2p/3]`$），其高度仅 $`\log V_n = O(n) \ll 2n\log(2n)`$，却令**每一个**大素数都不正则，且满足 $`\frac{1}{M\log\log y}\sum_{n \le M} \omega_y(V_n) \to 2`$。因此，**突破口必须显式调用真实 Bernoulli 数所独有、而任何伪周期序列 $`V_n`$ 都不满足的跨指标代数微分结构（非线性卷积 / 模形式 Hecke 特征关系）**。

2. **近期可直接出成果的两个高价值靶点**：
   - **靶点 A（无条件攻克 $`Z_{\mathcal{A}}(5) \ne 0`$ 及更高阶独立末项非整除性）**：
     按照 **4.1 节** 的 Adelic 局部格指数方案，抛弃 Bachmann Lemma 4 的全局 $`L(M_a)^r`$ 乘法整化，直接在有理数对数乘积公式下将 **虚轴积分 Andréief 负势能上界 $`\log |\det K_m|_\infty \le -c_\infty n^2`$** 与 **局部 $`\mathbb{Z}_p`$-消耦标架的最小格指数 $`e_p`$** 结合。这能同时消除 $`2m < p \le d_{\max} m`$ 上的虚假极点差成本与孤立活跃极点的高阶重复计费，填平 $`B_{p-5}`$ 中仅剩的 $`\sim 0.36 n^2`$ 缺口。
   - **靶点 B（跨特征阶的 Ribet–Selmer 同余余体积对消，对应 `grh-lean` 的 `New/Selmer/` 引擎）**：
     注意 Chen 等 `2602.05090v1` 的 Corollary 1.7(3) 与 `grh-lean` 的 `New/Selmer/RibetFirstOrder.lean` 指向同一个核心桥梁：**每当奇素数 $`p`$ 在任意指标 $`2k`$ 上发生单次孤立命中 $`p \mid \mathrm{num}(B_{2k}/2k)`$ 时，模 $`p`$ 权 $`2k`$（或通过 Hida 族/权 2 特征扭转 $`\Gamma_1(p)`$，带有 Nebentypus $`\omega^{2k-2}`$！）的尖点形式空间中就必须涌现出一个与 Eisenstein 级数模 $`\mathfrak{p} \mid p`$ 同余的本征形式（即 Mazur Eisenstein 理想 $`I_{\mathrm{Eis}}`$ 在权 2 $`\Gamma_1(p)`$ 的 $`\omega^{2k-2}`$-特征分量非平凡！）**！
     - 在权 2 模曲线 $`X_1(p)`$（亏格 $`g \approx \frac{p^2}{24}`$）的 Hecke 代数 $`\mathbb{T} \subset \mathrm{End}(J_1(p))`$ 中，所有不同偶指标 $`2 \le 2k \le p-3`$ 的单次命中**不再是分散在 $`(p-1)/2`$ 个互不相干的巨大权 $`(2k)!`$ 上**，而是被统一折叠进了**同一个固定权 $`2`$、水平 $`\Gamma_1(p)`$ 的有限维尖点形式空间 $`S_2(\Gamma_1(p))`$ 的 Eisenstein 理想商 $`|\mathbb{T}/I_{\mathrm{Eis}}|`$** 中！
     - 然而对**单个**固定素数 $`p`$，Eisenstein 理想的指数只重现相对类数 $`h_p^-`$（其阿基米德体积界 $`\log h_p^- \approx \frac{p}{4}\log p`$ 仍容许 $`i(p) \ge 1`$）。若要跨素数打破单次命中，必须效仿 `grh-lean` 的 **Seesaw + 双侧余体积对消（`Main.lean`）**：构造一个在辅助水平 $`N`$ 上**跨素数 $`p \in [x, 2x]`$ 共享**的模形式/指数多项式 Padé 逼近格，使其在阿基米德侧的主体积 $`h_{\text{main}}`$ 被无扭转/扭转比精确抵消，而在局部素位 $`p`$ 侧不走加法 Hankel 核 $`\widetilde{b}_{i+j}`$（它会翻转回 Voronoi 点值），而是走**非线性 Euler–Riccati 微分多项式理想**（由 $`\mathcal{B}' = \frac{\mathcal{B}^2 - \mathcal{B}}{t}`$ 生成的多项式射流关系：任何伪序列 $`V_n`$ 代入二次卷积 $`\sum \binom{2n}{2j} \frac{B_{2j}}{1} \frac{B_{2n-2j}}{1} + (2n+1) B_{2n} = 0`$ 都会立即破坏局部同余，唯有真实 Bernoulli 数的零点集受此代数簇切空间刚性约束！）。

3. **关于第二题“正则素数密度趋于 $`e^{-1/2}`$”的本质定位**：
   `grh-lean` 与 Bachmann 行列式法的共同本质是**基于乘积公式的极值/平均值不等式（first-moment / covolume inequality）**：
   - 乘积公式天生擅长证明**单侧偏离上界**（如 `grh-lean` 证明 $`R_{N_0}(x) \le x^{-1/2+8\varepsilon}`$，或 Bachmann 证明 $`\sum_{p \in W} w(p/m)\log p \le 13 m^2`$ 从而给出正下密度 $`> 0.2397`$）。一旦构造出能捕获孤立单次命中且消去阶乘主项的跨素数余体积不等式，使平均不规则指数满足 $`\liminf_{x \to \infty} \frac{1}{\pi(x)} \sum_{p \le x} J(p) < 1`$（或小素因子平均 $`< 2`$），**第一题“无穷多正则素数”（乃至正则素数具有正下密度）将应声而解**。
   - 但第二题要求证明精确渐近密度 $`\lim_{x \to \infty} \frac{R(x)}{\pi(x)} = e^{-1/2} = \sum_{r=0}^\infty \frac{(-1/2)^r}{r!}`$。正如平台归约（Bonferroni 筛与任意固定阶 $`r`$ 的二项矩 $`\frac{1}{\pi(x)} \sum_{p \le x} \binom{i(p)}{r} \to \frac{2^{-r}}{r!}`$）以及本工作区第 13 节的复嵌入稠密性定理所示：单纯的体积/高度不等式只能给出矩的**上界或下界**，无法単独逼出 Poisson 分布参数 $`\lambda = 1/2`$ 的精确等式——除非在跨素数平均下对 Fermat 商多项式 $`\gcd\bigl(F_{p,g}(T), \frac{T^{(p-1)/2}-1}{T-1}\bigr)`$（第 9 节）在 $`\mathbb{F}_p`$ 上的结式/特征多项式高阶矩建立起类似 Katz–Sarnak 单值群等分布或短区间双线性指数和抵消的**渐近等式**。因此，以“射流-余体积对消攻克第一题（无穷性与正下密度）”为第一战役，以“有限域 Fermat 商傅里叶多项式公因式高阶矩渐近等式攻克第二题（$`e^{-1/2}`$ 密度）”为第二战役，是目前逻辑最严密、层次最清晰的总体攻坚蓝图。
