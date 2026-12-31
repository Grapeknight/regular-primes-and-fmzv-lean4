# 05. 算术相交理论与射影直线上的绝对谱高不等式：公式提取与正则素数转化测试

> **研究范围与参考源码定位**
> 本报告基于 `openai/math` 仓库（2026年12月发布）最新攻克的三大算术几何与超越数论成果簇，对原始论文与 Lean 4 形式化源码进行了逐行精读、公式提取与针对**正则素数无穷多 / 跨素数不规则指标总数 $`\sum_{p \le x} i(p)`$ 上界**的严格数学转化测试。
> - **Family 385**：
>   - 核心论文 1：`Absolute spectral height inequalities on the projective line` (Dec 14, 2026, 207 pp.) — 本地存档：[385_Absolute_spectral_height_P1.pdf](../references/openai_math/pdfs/385_Absolute_spectral_height_P1.pdf)
>   - 核心论文 2：`Simultaneous adelic comparison and arithmetic tensor geometry` (Dec 14, 2026, 162 pp.) — 本地存档：[385_Simultaneous_adelic_comparison.pdf](../references/openai_math/pdfs/385_Simultaneous_adelic_comparison.pdf)
>   - 应用论文 3 & 4：`The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions` (187 pp., 含 non-Wieferich 素数下界 Corollary 15.16) & `Beal's conjecture and primes of order three` (45 pp.)
>   - Lean 4 源码：[Spectral.lean](../references/openai_math/lean/Spectral.lean)、[SpectralBound_Inequality.lean](../references/openai_math/lean/SpectralBound_Inequality.lean)、[Beal_Main.lean](../references/openai_math/lean/Beal_Main.lean)
> - **Family 386**：
>   - 核心论文：`The Riemann hypothesis for elliptic curves over Q and their symmetric powers` (Dec 19, 2026, 988 pp.) — 本地存档：[386_RH_elliptic_curves_Frobenius_intersection.pdf](../references/openai_math/pdfs/386_RH_elliptic_curves_Frobenius_intersection.pdf)
>   - Lean 4 文档与接口：[386.md](../references/openai_math/docs/386.md)、[BSD.lean](../references/openai_math/lean/BSD.lean)
> - **Family 382**：
>   - 核心论文：`The conjectures of Leopoldt and Gross–Kuz'min` (Dec 11, 2026, 83 pp.) — 本地存档：[382_Leopoldt_Gross_Kuzmin.pdf](../references/openai_math/pdfs/382_Leopoldt_Gross_Kuzmin.pdf)
>   - Lean 4 源码：[PadicLogarithms.lean](../references/openai_math/lean/PadicLogarithms.lean)
> - **定量实算验证脚本**：[verify_spectral_and_smith.py](../scripts/verify_spectral_and_smith.py)

---

## 一、 核心问题背景：为什么“无次数误差”对正则素数是生死攸关的？

设 $`p \ge 3`$ 为奇素数，$`i(p) = \#\{2k : 2 \le 2k \le p-3,\; p \mid B_{2k}\}`$ 为 $`p`$ 的不规则指标个数。
1. **从跨素数一阶矩到正则素数正密度**：
   由于对每个素数 $`p`$ 均有 $`i(p) \in \mathbb{Z}_{\ge 0}`$，故非正则素数（满足 $`i(p) \ge 1`$）的计数满足初等马尔可夫不等式：
   ```math
   \#\{p \le x : p \text{ irregular}\} \le \sum_{p \le x} i(p).
   ```
   根据 Siegel 启发式（Poisson($`1/2`$) 模型），$`\lim_{x \to \infty} \frac{1}{\pi(x)} \sum_{p \le x} i(p) = \frac{1}{2} < 1`$。因此，**只要能在不产生 $`O(p)`$ 误差的前提下证明存在常数 $`c < 1`$（理想值为 $`1/2 + \varepsilon`$），使得 $`\sum_{p \le x} i(p) \le c\, \pi(x)`$ 对充分大的 $`x`$ 成立，就立刻无条件推出正则素数具有正下密度 $`\ge 1 - c > 0`$（从而无穷多）！**
2. **传统丢番图方法的“最大阶特征次数爆炸”死穴**：
   通过广义 Bernoulli 数 $`B_{1, \chi}`$（其中 $`\chi = \omega^{2k-1}`$ 为模 $`p`$ 奇特征），约 $`74.8\%`$（精确比例对应 $`\sum_{d \mid p-1}`$ 中大因子 $`d`$，平均而言 $`\varphi(p-1)/(p-1)`$ 占主导）的候选指标具有极大特征阶 $`d \asymp p-1`$，其代数数域 $`E = \mathbb{Q}(\zeta_d)`$ 的次数 $`[E : \mathbb{Q}] = \varphi(d) \to \infty`$，对数根判别式 $`D_E = \frac{\log |\mathrm{disc}\, E|}{[E:\mathbb{Q}]} \asymp \log p`$。任何带有多出 $`[E:\mathbb{Q}]`$ 倍放大或未抵消判别式误差的经典数域 Vojta / Roth / Subspace 高度界都会退化为 $`i(p) \ll p^2`$ 或平凡的 $`i(p) \ll p`$，无法跨素数累积。
3. **测试切入点**：
   - 单位根 $`\zeta_{(p-1)/2}^k \in \mathbb{P}^1(\overline{\mathbb{Q}})`$ 的绝对对数 Weil 高度**恒等于 $`0`$**（$`h(\zeta) = 0`$），尽管其代数次数随 $`p \to \infty`$ 趋于无穷；
   - 分圆单位 $`\eta_a = \frac{\zeta_p^a - 1}{\zeta_p - 1} \in \mathcal{O}_{\mathbb{Q}(\zeta_p)}^\times`$ 的绝对对数 Weil 高度**一致有界**（实算与解析积分严格证明：对一切 $`p`$ 和 $`1 \le a \le p-1`$，$`h(\eta_a) \le \frac{2 G_{\mathrm{Catalan}}}{\pi} \approx 0.583122 < \log 2`$；对 $`\gcd(a,p)=1`$ 甚至收敛于 $`\frac{7\zeta(3)}{2\pi^2} \approx 0.426278`$！）；
   - Family 385 与 Family 386 恰好分别提供了**完全不依赖点代数次数 $`[E:\mathbb{Q}]`$ 的 $`\mathbb{P}^1`$ 绝对谱高不等式**与**跨素数加权求和一致有界 $`O(1)`$ 的合成算术 Frobenius 相交理论**。

下面我们先精确提取三套理论的完整定理公式与成立条件，随后对每一种转化方案给出等式/不等式级别的收支核算。

---

## 二、 精确定理与公式提取

### 2.1 Family 385：射影直线 $`\mathbb{P}^1`$ 上的无次数误差绝对谱高不等式

#### (1) 基本度量、高度与频率区间测度（Section 2.1）
- 设 $`E/\mathbb{Q}`$ 为有限 Galois 扩张，次数 $`e = [E : \mathbb{Q}]`$。对有限位 $`v \mid p`$，归一化估值与局部权重为：
  ```math
  \nu_v = -\log |\cdot|_v, \qquad \nu_v(p) = \log p, \qquad n_v = \frac{[E_v : \mathbb{Q}_p]}{[E : \mathbb{Q}]}, \qquad \sum_{v \mid p} n_v = 1.
  ```
- 固定阿基米德度量矩阵 $`L \in SL_2(\mathbb{R})`$，非零行向量 $`x = (x_0, x_1) \in E^2`$ 对应的射影点 $`[x] \in \mathbb{P}^1(E)`$ 的绝对对数高度为：
  ```math
  h_L([x]) = \frac{1}{e} \sum_{\tau : E \hookrightarrow \mathbb{C}} \log \|\tau(x) L\|_2 - \sum_{v} n_v \min_{i \in \{0,1\}} \nu_v(x_i).
  ```
  当 $`L = I_2`$ 且 $`x = (1, z)`$ 时，这正是标准 $`L^2`$-射影绝对高度 $`h_2(z) = \frac{1}{2e}\sum_\tau \log(1 + |\tau z|^2) + \sum_v n_v \max\{0, -\nu_v(z)\}`$（满足 $`|h_2(z) - h_{\mathrm{Weil}}(z)| \le \frac{1}{2}\log 2`$）。
- 在正实频率半轴 $`u \in (0, \infty)`$ 上定义两个尺度测度：
  ```math
  dB(u) = \frac{du}{u}, \qquad dR(u) = \frac{du}{u^2}, \qquad B(f) = \int_0^\infty f(u)\, \frac{du}{u}, \qquad R(f) = \int_0^\infty f(u)\, \frac{du}{u^2}.
  ```
  在倒数频率 $`s = 1/u`$ 下，$`dR`$ 变为普通 Lebesgue 长度测度 $`ds`$。

#### (2) 平衡条件 / 稳定性判据（Balance / Stability Condition，Section 2.1 & Theorem 3.1）
- **输入数据**：
  1. 在每个有限位 $`v`$ 处选取一个有理目标旗基（flag basis）$`(\alpha_v, \beta_v) \in GL_2(\mathbb{Z})`$（第一行 $`\alpha_v`$ 张成有理目标直线 $`[\alpha_v] \in \mathbb{P}^1(\mathbb{Q})`$），并赋予权重 $`w_v \ge 0`$（仅有限多个 $`w_v > 0`$）；
  2. 选取紧支集非负整数阶梯函数 $`a : (0, \infty) \to \mathbb{Z}_{\ge 0}`$（逼近阶剖面 order profile），并在 $`a(u) > 0`$ 处分段常值地指定被测代数点（mark）$`P(u) \in \mathbb{P}^1(E)`$。
- **质量分配与平衡（半稳定）条件**：
  - 每个有限位 $`v`$ 在目标直线 $`[\alpha_v]`$ 上放置质量 $`n_v w_v`$；
  - 在每个频率微元上，将质量 $`a(u)\, dR(u)`$ **平均分配给 $`P(u)`$ 在 $`\mathbb{P}^1(E)`$ 中的所有 Galois 共轭点**（若 $`P(u)`$ 在 $`\mathbb{Q}`$ 上的本原次数为 $`k`$，则每个共轭点分得 $`\frac{1}{k} a(u)\, dR(u)`$）；
  - 总质量为 $`M = \sum_v n_v w_v + R(a)`$。
  - **平衡条件（Stability）**：$`\mathbb{P}^1(E)`$ 上的**每一条直线**所累积的总质量均不超过总质量的一半（允许取等号）：
    ```math
    \forall L_0 \in \mathbb{P}^1(E), \qquad M(L_0) := \sum_{v : [\alpha_v] = L_0} n_v w_v + \int_0^\infty \frac{\mathbf{1}_{\{L_0 \in \mathrm{Gal}(E/\mathbb{Q})\cdot P(u)\}}}{\#(\mathrm{Gal}(E/\mathbb{Q})\cdot P(u))} a(u)\, dR(u) \le \frac{1}{2}\left(\sum_v n_v w_v + R(a)\right).
    ```
  - **Theorem 3.1（最优阿基米德度量存在性充要条件）**：$`\inf_{L \in SL_2(\mathbb{R})} \mathcal{H}(L) > -\infty`$ **当且仅当**上述平衡条件成立！一旦平衡条件满足，最优度量下界由行列式配对公式精确给出：
    ```math
    \inf_{L \in SL_2(\mathbb{R})} \left( \int a\, h_L(P)\, dR + \sum_v n_v w_v h_L(\alpha_v) \right) = \frac{M}{4} \max_{q} \sum_{i,j} q_{ij} \log \frac{4 p_i p_j |\det(z_i, z_j)|^2}{q_{ij}}, \quad \left(\sum_j q_{ij} = 2p_i\right).
    ```

#### (3) Fontaine $`A_{\mathrm{inf}}`$ 环上的多槽局部增益 $`G_v`$ 与前两层公式（Section 2.1–2.3）
- 设 $`v \mid p`$，固定诱导 $`v`$ 的嵌入 $`E \hookrightarrow \mathbb{C}_p`$。令 $`A = A_{\mathrm{inf}} = W(\mathcal{O}_{\mathbb{C}_p^\flat})`$ 为 Fontaine 周期环，$`\varphi`$ 为其 Frobenius，$`\theta : A \to \mathcal{O}_{\mathbb{C}_p}`$ 为满同态，$`\ker \theta = (\xi)`$，$`\xi = p - \langle p \rangle`$（其中 $`\langle t \rangle = [t^\flat]`$ 为乘法 Teichmüller 提升）。
- 对整数槽指标 $`s \in \mathbb{Z}`$，令 $`\theta_s = \theta \circ \varphi^s`$，$`\xi_s = \varphi^{-s}(\xi)`$，$`\ker \theta_s = \xi_s A`$，加厚商环为 $`H_{s, b} = A[1/p]/(\xi_s^b)`$。不同槽之间的标量接触度（contact）为 $`\kappa_{st} = p^{-s}\nu(\theta_s(\xi_t)) = p^{-\max(s,t)} \log p`$（$`s \neq t`$）。
- 将任意正实频率唯一写成 $`z = p^s u`$（基频 $`u \in [1, p)`$，$`s \in \mathbb{Z}`$）。在初始位移格 $`\Lambda_u = \{y \in \mathrm{Frac}(A)^2 : \alpha_v y \in T_{u w_v/2} A,\; \beta_v y \in T_{-u w_v/2} A\}`$ 上，对每个有效槽 $`s`$（$`a_s = a(p^s u) > 0`$）取 $`P(p^s u)`$ 的 $`v`$-本原代表行 $`\lambda_s \in E^2`$ 在 $`H_{s, a_s}`$ 中的**唯一 $`\overline{\mathbb{Q}}_p`$-代数提升** $`\tilde{\lambda}_s`$，按层 $`j = 0, 1, \dots, a_s - 1`$ 依次限制在先前所有层的公共核上，读取映射 $`y \mapsto \theta_s(\tilde{\lambda}_s y / \xi_s^j)`$ 非零像的最小估值（主元 pivot $`m_{s,j}(u)`$）。
- 定义局部总增益 $`G_v`$（扣除同一标量输入在不同倍频槽之间的半接触重叠）：
  ```math
  D_v^0 = \int_1^p \sum_{s \in \mathbb{Z}} p^{-s} \sum_{0 \le j < a(p^s u)} m_{s,j}(u)\, \frac{du}{u^2}, \qquad C_p^0(a) = (\log p) \sum_{k \ge 1} \int_0^\infty a(z) a(z/p^k)\, \frac{dz}{z^2}, \qquad G_v = D_v^0 - \frac{1}{2} C_p^0(a).
  ```
- **一阶算术导数 $`\partial t`$ 与孤立槽前两层增益（Lemma 2.4）**：
  对局部整数 $`t \in \overline{\mathbb{Q}}_p \cap \mathcal{O}_{\mathbb{C}_p}`$，令 $`e_t \in H_{0,2} = A_{\mathrm{inf}}[1/p]/(\xi^2)`$ 为 $`t`$ 的极小多项式唯一根（代数提升），定义一阶提升差（算术导数）：
  ```math
  \partial t := \theta\left(\frac{e_t - \langle t \rangle}{\xi}\right) \in \mathbb{C}_p.
  ```
  若在频率 $`z`$ 处 $`P(z) = [\alpha_v + t \beta_v]`$，令 $`c = \nu_v(t) \ge 0`$，$`d = \min\{c, \nu_v(\partial t)\} \le c`$，$`x = z w_v`$，则孤立槽在阶 $`a=1`$ 和 $`a=2`$ 时对 $`D_v^0`$（关于测度 $`dR(z) = dz/z^2`$）的贡献密度精确为：
  ```math
  I_1(x) = \min\left\{\frac{x}{2},\; c - \frac{x}{2}\right\}, \qquad I_2(x) = \min\{x,\; d,\; 2c - x\}.
  ```
  - **关键性质（Section 1.1）**：在**未分歧位**处，写 $`t_v = p^m u`$（$`u`$ 为局部单位，$`m \in \mathbb{Z}_{\ge 0}`$），因单位的代数提升整性有 $`\nu_v(\partial u) \ge 0`$，取 $`\langle t_v \rangle = \langle p \rangle^m \langle u \rangle`$ 得 $`\partial t_v = m p^{m-1} u + p^m \partial u`$，从而：
    ```math
    d_v = \begin{cases} 0 & m = 0, \\ (m - 1)\log p & m \ge 1,\; p \nmid m, \\ m \log p & m \ge 1,\; p \mid m. \end{cases}
    ```
    **特别地，未分歧单重零点（$`m=1`$）满足 $`c_v = \log p`$ 但 $`d_v = 0`$！只有重数 $`m \ge 2`$ 的高阶零点才具有严格正的第二层增益 $`d_v \ge \log p > 0`$！**

#### (4) 阿基米德二次型 $`C_P(a), D_P(a)`$ 与三大主定理（Theorem 2.1, Theorem 3.3, Theorem 1.1）
将支集划分为 $`a_I, P_I`$ 常值的不交区间 $`I`$，设 $`T_I = \frac{\sup I}{\inf I}`$，$`\Gamma_0 = \gamma_{\mathrm{Euler}} + \log(2\pi)`$，$`H(T) = \frac{T \log T - (T-1)\log(T-1)}{T-1}`$。令 $`\epsilon_{IJ} = +1`$（若 $`P_I = P_J`$）或 $`-1`$（若 $`P_I \neq P_J`$）；反射符号 $`\eta(u, u') = -1`$（若对 $`E`$ 上**所有**复共轭 $`c`$ 均有 $`P(u') = c P(u)`$）或 $`+1`$（其他情形）：
```math
C_P(a) = \frac{1}{2}\sum_I a_I^2 R(I)\big(H(T_I) - \Gamma_0\big) - \frac{1}{2}\sum_{\{I, J\}} \epsilon_{IJ} a_I a_J \iint_{I \times J} \frac{du\, du'}{u u' |u - u'|},
```
```math
D_P(a) = \frac{1}{4}\iint_{(0,\infty)^2} \frac{\eta(u, u') a(u) a(u')}{u + u'}\, \frac{du}{u}\frac{du'}{u'}.
```

- **Theorem 2.1（平衡条件下的绝对谱高主不等式）**：对任意有限 Galois 扩张 $`E/\mathbb{Q}`$、任意 $`L \in SL_2(\mathbb{R})`$ 及任意满足平衡条件的数据：
  ```math
  \sum_{v} n_v \big(G_v - w_v h_L(\alpha_v)\big) \le \int_0^\infty a(u) h_L(P(u))\, \frac{du}{u^2} + \frac{1}{2}\big(C_P(a) + D_P(a)\big).
  ```
  **无次数依赖性**：不等式两端及平衡条件在扩张 $`E`$ 时完全不变，**没有任何依赖 $`[E:\mathbb{Q}]`$、共轭点个数或 $`\mathrm{disc}(E)`$ 的误差项**。
- **Theorem 3.3（非有理点去除平衡条件）**：若所有被测点均为非有理点（$`P(u) \notin \mathbb{P}^1(\mathbb{Q})`$），则对**任意**非负有限支集权重 $`\{w_v\}`$（无需满足半质量平衡条件！）：
  ```math
  \sum_v n_v G_v \le \int_0^\infty a(u) h_L(P(u))\, \frac{du}{u^2} + \frac{1}{2}\big(C_P(a) + D_P(a)\big) + \sum_v n_v w_v \max\left\{h_L(\alpha_v),\; -\frac{1}{2} B(a)\right\}.
  ```
- **Theorem 1.1（单点在 $`[1, T)`$ 上对 $`0, \infty`$ 的二层显式推论）**：对任意 $`x \in \overline{\mathbb{Q}} \setminus \mathbb{Q}`$，$`c_v = |\nu_v(x)|`$，$`d_v = \min\{c_v, \nu_v(\partial t_v)\}`$，$`b_T(c, d) = d - \frac{(\sqrt{T d_+} - \sqrt{2c - d})_+^2}{T - 1}`$，恒有：
  ```math
  \sum_v n_v b_2(c_v, d_v) < 2 h_2(x) - 0.8588 \quad (\forall x \in \overline{\mathbb{Q}}\setminus\mathbb{Q}), \qquad \sum_v n_v b_3(c_v, d_v) < 2 h_2(x) - 1.3753 \quad (x \text{ 全实}).
  ```
- **Section 10（代数目标旗 $`\alpha_v \in \mathbb{P}^1(F)`$、局部不同修正项与 CM 型反射消除）**：
  - 当目标旗取在系数数域 $`F \subset E`$（$`[F:\mathbb{Q}] = m`$）中时，在系数框架 $`S_F = A \otimes_{\mathbb{Z}} \mathcal{O}_F`$ 下，局部增益定义必须扣除局部不同（different）$`\delta_{v,\sigma} = \nu_v(\mathcal{D}_{K_\sigma/\mathbb{Q}_p})`$ 的二次阶项（式 (10.7)）：
    ```math
    G_v^F = \frac{1}{m}\left( V_v^F - \frac{1}{2} C_v^F(a_F) - \frac{1}{4}\sum_{\sigma \in \mathrm{Hom}(F,E)} \delta_{v,\sigma} \int a_\sigma^2\, dR \right).
    ```
    若省略该不同扣除项，则右端会重新冒出系数域 $`F`$（**而非**被测点所在大域 $`E`$！）的对数根判别式 $`\frac{D_F}{4m}\sum_\sigma \int a_\sigma^2 dR`$，$`D_F = \frac{\log |\mathrm{disc}\, F|}{m}`$。
  - **Corollary 10.7**：若被测点与所有正权重代数目标旗均非有理点（$`\notin \mathbb{P}^1(\mathbb{Q})`$），通过将每个目标旗质量均匀分布在其 Galois 共轭轨道上，**完全无需平衡条件且目标旗高度无需截断修正**。
  - **Corollary 10.10（CM 型消除反射核）**：若系数域 $`F`$ 为 CM 域（如分圆域 $`\mathbb{Q}(\zeta_d)`$），从每对复共轭嵌入中仅选取一个嵌入（组成一个 CM type），则在稳定性条件下**反射核 $`D_+(a)`$ 完全恒等于零**：
    ```math
    \sum_v n_v \big(G_v^F - w_v h(\alpha_v)\big) \le \frac{1}{2}\int a\, h(P)\, dR + \frac{1}{4} C_P(a).
    ```

---

### 2.2 Family 386：算术平方 $`\mathrm{Spec}\,\mathbb{Z} \times_{\mathbb{F}_1} \mathrm{Spec}\,\mathbb{Z}`$ 上的 Frobenius 图合成算术相交理论

- **相空间与剖面三次数（Definitions 1.7–1.8, Section 10.1）**：
  在 $`Z = \mathbb{R} \times G`$（$`t \in \mathbb{R}`$ 为对数频率，对应频率 $`e^t`$；$`\gamma \in G \subseteq SU(2)`$ 为紧群相位；测度 $`d\kappa = dt\, d\gamma`$，$`d\gamma`$ 为 Haar 概率测度）上，对紧支集非负下半连续剖面 $`P : \mathbb{R} \times G \to [0, \infty)`$，定义其质量（mass）$`\mu`$、余质量（comass）$`\nu`$、四元数混合次数 $`q(P)`$ 及反转剖面 $`\check{P}`$：
  ```math
  \mu(P) = \int P\, d\kappa, \qquad \nu(P) = \int e^t P\, d\kappa, \qquad q(P) = \int e^{t/2} \gamma P\, d\kappa, \qquad \check{P}(-t, \gamma^{-1}) = e^t P(t, \gamma).
  ```
- **合成算术向量丛与求值核（Chapters 5–6, Definition 6.25）**：
  在由格图（diagrams of lattices）完备化构造的相干算术范畴中，源对象（tape）$`T(w)`$ 是归一化秩为 $`w`$、算术次数 $`d(T(w)) = 0`$ 的中性向量丛（neutral bundle，斜率 $`0`$ 半稳定）。施加剖面 $`P`$ 指定的消失阶数后得到求值核 $`K_w(P) \subseteq T(w)`$（当 $`w > \mu(P)`$ 时归一化秩为 $`w - \mu(P)`$），其限制代价为 $`h_w(P) := -d(K_w(P))`$。
- **全局高度/对称性下界（算术 Hodge 指标不等式，Theorem 10.19(iii), 式 (1.5)）**：
  利用两个投影因子互换下的截面空间秩对称恒等式 $`H(K_w(P), v) = H(K_v(\check{P}), w)`$（其中 $`H(K, v) = \max_{X \subseteq K}\{d(X) + v|X|\}`$），令 $`v \to +\infty`$ 严格导出能量非负性：
  ```math
  E(P, w - \mu) := -d(K_w(P)) - (w - \mu(P))\nu(P) \ge 0 \implies -d(K_w(P)) \ge (w - \mu(P))\nu(P).
  ```
- **各素数 $`p`$ 处局部 Frobenius 相交上界（Proposition 9.46 & Lemma 11.9, 式 (1.6)）**：
  在好素数 $`p \in \mathcal{P}`$ 的特殊纤维上，对数频率平移 $`t \mapsto t + j\log p`$ 将全局二进挠点求值标签按算术 Frobenius 配对为 $`(t, \gamma) \leftrightarrow (t + j\log p, \gamma h_p^j)`$（对椭圆曲线 $`E`$，$`2\Re(h_p^j) = b(p^j) = p^{-j/2}(p^j + 1 - \# E(\mathbb{F}_{p^j}))`$）。多频带联合限制的局部余核长度给出算术次数节省量下界 $`R(P)`$：
  ```math
  R(P) = \sum_{p \in \mathcal{P}} \sum_{j \ge 1} \omega_p (\log p) \int_{\mathbb{R} \times G} e^t P(t, \gamma)\, \mathbb{E}_p\big[P(t + j\log p, \gamma h_p^j)\big]\, dt\, d\gamma, \qquad (1 - p^{-1} \le \omega_p \le 1).
  ```
  将 $`P`$ 分解为不交短频带上的正则剖面之和 $`P = \sum_I P_I`$，有上界：
  ```math
  -d(K_w(P)) \le w \nu(P) + \sum_I \xi(P_I) - R(P), \qquad \xi(P_I) := \lim_{u \to \infty} \big(-d(K_u(P_I)) - u\nu(P_I)\big).
  ```
- **主抵消不等式与双短区间跨素数界（式 (1.6) & Lemma 11.15）**：
  上下界联立消去 $`w \nu(P)`$，得无宽度依赖的核心算术相交不等式：
  ```math
  R(P) - \mu(P)\nu(P) \le \sum_I \xi(P_I).
  ```
  对任意两个长度 $`\le h < \log 2`$、相距任意远的不交开区间 $`I = (0, h), J = (d, d+h)`$，取双符号剖面 $`e^{t/2} Q_{\pm}(t, \gamma) = \mathbf{1}_I(t)(2 + u(\gamma)) + \mathbf{1}_J(t)(2 \pm v(\gamma))`$（其中 $`\int_G u\, d\gamma = \int_G v\, d\gamma = 0`$，$`|u|, |v| \le 1`$），标量主项由 $`\zeta(s)`$ 显式公式一致有界，相位相关项变号夹逼导出**一致关于间隔 $`d`$ 有界的跨素数抵消**：
  ```math
  \left| \sum_{p \in \mathcal{P}} \sum_{j \ge 1} \omega_p \frac{\log p}{p^{j/2}} (h - |d - j\log p|)_+ \int_G u(\gamma)\, \mathbb{E}_p\big[v(\gamma h_p^j)\big]\, d\gamma \right| \le C_{E, n, h} = O(1).
  ```

---

### 2.3 Family 382 & 385(II)：同时 Adelic 张量比较与 $`p`$-进对数定量代数无关性

1. **同时 Adelic 张量比较与跨素数矩阵 Smith 因子不等式（`385_Simultaneous_adelic_comparison` Theorem 1.3）**：
   存在 $`\overline{\mathbb{Q}}`$ 上的几何张量泛函 $`H`$ 及每个素数 $`p`$ 处的局部泛函概率律 $`(v, P_\lambda)`$（尺度 $`\lambda > 0`$），使得对**任意**代数整数系数的非零平面放置张量 $`T`$ 和**任意** $`\lambda > 0`$：
   ```math
   P_\lambda(T) \le H(T), \qquad \sum_{p} \mathbb{E}_{\lambda, p}\big[H(T) - P_\lambda(T)\big] \le \lambda h_\infty(T), \quad h_\infty(T) = \frac{1}{[K:\mathbb{Q}]}\sum_{\sigma : K \hookrightarrow \mathbb{C}} \log \|\sigma T\|_F.
   ```
   当 $`T`$ 为秩 $`q > 0`$ 的整数矩阵（两端点距离为 $`1`$），非零 Smith 不变因子为 $`d_1, \dots, d_q`$ 时，$`H(T) = \log q`$，$`P_\lambda(T) = \log \sum_{j=1}^q |d_j|_p^\lambda`$，化为精确跨素数秩亏损不等式：
   ```math
   \sum_{p} \log \frac{q}{\sum_{j=1}^q |d_j|_p^\lambda} \le \lambda \log \|T\|_F \qquad (\forall \lambda > 0).
   ```
2. **弱 $`p`$-进 Schanuel 定理与定量多项式下界（`382_Leopoldt_Gross_Kuzmin` Theorem 1.1 & Theorem 3.5 / `PadicLogarithms.lean`）**：
   - **Theorem 1.1**：固定素数 $`p`$、嵌入 $`\iota_p : \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}_p`$ 及归一化 $`\log_p(p) = 0`$。若非零代数数的 $`p`$-进对数 $`L_1, \dots, L_s`$ 在 $`\mathbb{Q}`$ 上线性无关，则它们在 $`\iota_p(\overline{\mathbb{Q}})`$ 上**代数无关**；一般情形下，$`\overline{\mathbb{Q}}`$ 上的全部多项式关系理想由 $`\mathbb{Q}`$-线性关系生成。由此无条件证明一切数域和素数的 Leopoldt 猜想与 Gross–Kuz'min 猜想。
   - **Theorem 3.5（`logarithmMeasure`）**：固定 $`p, \iota_p`$、$`\mathbb{Q}`$-线性无关的代数数 $`p`$-进对数元组 $`L = (L_1, \dots, L_s)`$、多项式总次数上界 $`k \ge 2`$ 及系数数域次数上界 $`r_0 \ge 1`$。存在常数 $`C > 0`$ 与**非有效阈值（ineffective threshold）$`H_0`$**，使得对所有 $`H \ge H_0`$ 及系数绝对乘法 Weil 高度 $`\le H`$ 的非零多项式 $`A_0`$：
     ```math
     -\log_2 |A_0(L)|_p \le 2^{(\log_2 H)^C}.
     ```

---

## 三、 核心数学转化测试：单位根、分圆单位与伯努利插值点的严格收支检验

现在我们将不规则素数指标计数 $`i(p)`$ 的三种核心代数实现逐一代入上述精确定理，核算**是否消除了 $`O(p)`$ 次数爆炸**以及**左端局部增益 vs 右端高度与二次型的精确系数比**。

### 测试 1：单位根 $`\zeta_{p-1}^r`$（$`h(\zeta) = 0`$）与 Voronoï–伯努利奇特征和插值点

#### 1.1 精确代数转化
对奇素数 $`p`$ 和偶指标 $`2 \le 2k \le p-3`$，取底数 $`b = 2`$ 的 Voronoï 同余：
```math
(2^{2k} - 1)\frac{B_{2k}}{2k} \equiv \sum_{a = (p+1)/2}^{p-1} a^{2k-1} \pmod p.
```
令 $`E = \mathbb{Q}(\zeta_{p-1})`$（次数 $`e = [E : \mathbb{Q}] = \varphi(p-1)`$），固定模 $`p`$ 原根 $`g`$ 对应的抽象本原特征 $`\omega_0 : (\mathbb{Z}/p\mathbb{Z})^\times \to \mu_{p-1}(E)`$，构造代数整数（本原奇特征半区间和）：
```math
w_1 := \sum_{a = (p+1)/2}^{p-1} \omega_0(a) \in \mathcal{O}_E.
```
由于 $`p \equiv 1 \pmod{p-1}`$，**有理素数 $`p`$ 在 $`E = \mathbb{Q}(\zeta_{p-1})`$ 中完全分裂为 $`e = \varphi(p-1)`$ 个一阶未分歧素理想 $`v_u \mid p`$**（由 $`\gcd(u, p-1)=1`$ 参数化，满足 $`\omega_0(a) \equiv a^u \pmod{v_u}`$）。
- 当 $`2k-1 = u`$（本原奇特征层，囊括约 $`74.8\%`$ 的高阶候选指标）为不规则指标（$`p \mid B_{2k}`$）时，必有 $`v_u \mid w_1`$，即 $`\nu_{v_u}(w_1) \ge \log p`$！
- 记本原层上的不规则指标个数为 $`i_{\mathrm{prim}}(p) = \#\{u \in (\mathbb{Z}/(p-1)\mathbb{Z})^\times \text{ odd} : p \mid B_{u+1}\}`$，则在 $`p`$ 之上的 $`\varphi(p-1)`$ 个素理想中，至少有 $`i_{\mathrm{prim}}(p)`$ 个位满足 $`c_{v_u} = \nu_{v_u}(w_1) \ge \log p`$。

#### 1.2 代入 Family 385 绝对谱高不等式的定量对账
1. **次数爆炸确实被彻底消除**：
   将 $`P = [1 : w_1] \in \mathbb{P}^1(\mathbb{Q}(\zeta_{p-1}))`$ 代入 `Theorem 2.1` / `Theorem 3.3` / `Theorem 1.1`。不等式右端**完全没有** $`[E:\mathbb{Q}] = \varphi(p-1)`$ 或 $`\log|\mathrm{disc}\, E| \asymp \varphi(p-1)\log p`$ 的误差项！
   右端绝对高度 $`h_2(w_1)`$ 由 Parseval 恒等式（$`\frac{1}{\varphi(p-1)}\sum_{\chi \text{ prim}} |\sum_{a>p/2} \chi(a)|^2 \asymp p`$）控制为：
   ```math
   h_2(w_1) = \frac{1}{2\varphi(p-1)} \sum_{\tau : E \hookrightarrow \mathbb{C}} \log\big(1 + |\tau(w_1)|^2\big) = \frac{1}{2}\log p + O(1).
   ```
   （由脚本 `verify_spectral_and_smith.py` 实算验证：对 $`p = 37, 101, 157, 593`$，$`h_2(w_1)`$ 分别为 $`1.4230, 1.8861, 2.1173, 2.7457`$，始终严格低于 $`\frac{1}{2}\log p`$ 约 $`0.42`$ 个单位！）
2. **揭示的三大刚性瓶颈**：
   - **瓶颈 1A（局部权重稀释 $`n_v = 1/\varphi(p-1)`$）**：
     因为 $`p`$ 在 $`E = \mathbb{Q}(\zeta_{p-1})`$ 中完全分裂，$`E_{v_u} = \mathbb{Q}_p`$，故每个位 $`v_u \mid p`$ 的局部权重精确为：
     ```math
     n_{v_u} = \frac{[E_{v_u} : \mathbb{Q}_p]}{[E : \mathbb{Q}]} = \frac{1}{\varphi(p-1)}.
     ```
     在一阶层（Order 1）上，所有命中位贡献之和为 $`\sum_{v \mid p} n_v G_v \le \sum_{v \mid p} n_v c_v = \frac{i_{\mathrm{prim}}(p)}{\varphi(p-1)}\log p`$（当所有命中均为一阶零点 $`p \parallel B_{2k}`$ 时）。与右端 $`2 h_2(w_1) \approx \log p`$ 比较，消去 $`\log p`$ 得到：
     ```math
     i_{\mathrm{prim}}(p) \le (1 + o(1))\varphi(p-1).
     ```
     虽然彻底避免了传统高度界的 $`O(p^2)`$ 次数爆炸，但因 $`n_v = 1/\varphi(p-1)`$ 的稀释，单素数一阶界恰好停在平凡量级 $`O(p)`$（与直接对范数 $`|N_{E/\mathbb{Q}}(w_1)| \le (C\sqrt{p})^{\varphi(p-1)}`$ 应用乘积公式一致）。
   - **瓶颈 1B（一阶单重零点对第二层导数 $`\partial t`$ 的盲区 $`d_v = 0`$）**：
     若试图动用 Family 385 真正超越乘积公式的第二层（`Theorem 1.1` 中的 $`b_T(c_v, d_v)`$）：由于 $`p`$ 在 $`\mathbb{Q}(\zeta_{p-1})`$ 中**未分歧**，由 `Section 1.1` 精确公式，在普通不规则指标（**$`p \parallel B_{2k}`$，即单重零点 $`m = 1`$**）处：
     ```math
     c_{v_u} = \log p, \quad\text{但}\quad d_{v_u} = (1 - 1)\log p = 0 \implies b_T(c_{v_u}, d_{v_u}) = 0 !
     ```
     **重要推论**：`Theorem 1.1` 的二层谱高不等式仅对**二阶及以上不规则指标（$`p^2 \mid B_{2k}`$，$`m \ge 2`$，此时 $`d_{v_u} \ge \log p > 0`$）**敏感，对单重不规则指标（$`p \parallel B_{2k}`$）在未分歧特征域中第二层增益恒为零！
   - **瓶颈 1C（若直接以单位根 $`P(u) = [1 : \zeta_d]`$ 作被测点以利用 $`h(\zeta_d) = 0`$：目标旗高度转移刚性）**：
     若令被测点本身为单位根 $`P(u) = [1 : \zeta_d]`$，则右端被测点高度项确实恒为 $`\int a(u) h(\zeta_d) dR = 0`$！但要在位 $`v \mid p`$ 处通过局部逼近 $`\nu_v(\det(\alpha_v, P))`$ **区分**不规则指标与正则指标，局部目标旗 $`\alpha_v`$ 必须满足“$`v \mid \det(\alpha_v, P) \iff p \mid B_{2k}`$”。由 `385` 第 17 页式 (3.5) 的行列式乘积公式恒等式：
     ```math
     \Delta_{\alpha_v}(P) = \sum_{w} n_w c_w(\alpha_v, P) \le h_L(\alpha_v) + h_L(P) = h_L(\alpha_v) + 0,
     ```
     算术条件所必需的复杂度将丝毫不差地转移到右端的目标旗高度惩罚项 $`\sum_v n_v w_v h_L(\alpha_v)`$ 上，无法“空手套白狼”白嫖 $`h(\zeta_d) = 0`$。

---

### 测试 2：分圆单位 $`\eta_a = \frac{\zeta_p^a - 1}{\zeta_p - 1}`$（$`h(\eta_a) < \log 2`$ 恒有界）在 Family 385 与 Family 382 下的检验

#### 2.1 绝对高度一致有界性与 $`\mathfrak{p}`$-进对数导数展开
设 $`E = \mathbb{Q}(\zeta_p)`$（$`[E:\mathbb{Q}] = p-1`$），唯一 $`p`$-进位 $`\mathfrak{p} = (1 - \zeta_p)`$ **完全分歧**（分歧指数 $`e_{\mathfrak{p}} = p-1`$，局部权重 $`n_{\mathfrak{p}} = \frac{[E_{\mathfrak{p}}:\mathbb{Q}_p]}{[E:\mathbb{Q}]} = \frac{p-1}{p-1} = 1`$！注意：**这里 $`n_{\mathfrak{p}} = 1`$，完全没有测试 1 中的 $`1/\varphi(p-1)`$ 局部权重稀释！**）。
1. **绝对高度一致有界**：$`\eta_a = \frac{\zeta_p^a - 1}{\zeta_p - 1}`$ 是全局单位，且对一切 $`p`$ 和 $`1 \le a \le p-1`$：
   ```math
   h_{\mathrm{Weil}}(\eta_a) = \frac{1}{p-1}\sum_{r=1}^{p-1} \log^+ \left|\frac{\sin(\pi a r / p)}{\sin(\pi r / p)}\right| < \log 2 \approx 0.693147
   ```
   （当 $`\gcd(a, p) = 1, p \to \infty`$ 时，平均高度极限为 $`\frac{7\zeta(3)}{2\pi^2} \approx 0.426278`$）。
2. **与 $`i(p)`$ 的精确联系（Coleman / Kummer 对数导数展开）**：
   记一致化子 $`\pi = 1 - \zeta_p`$（$`\nu_{\mathfrak{p}}(\pi) = \frac{\log p}{p-1}`$），$`Z = \log(\zeta_p) \equiv -\pi \pmod{\pi^2}`$。分圆单位满足：
   ```math
   \eta_a \cdot \omega(a)^{-1} \equiv \exp\left( q_p(a) p + \frac{a-1}{2} Z + \sum_{2k=2}^{p-3} (a^{2k} - 1)\frac{B_{2k}}{(2k)!} Z^{2k} \right) \pmod{\pi^{p-1}}.
   ```
   因此，不规则指标 $`2k`$（$`p \mid B_{2k}`$）恰好表现为分圆单位在局部主单位模 $`p`$ 滤过 $`(U_1/U_1^p)^+`$ 的**第 $`2k`$ 阶 $`\pi^{2k}`$-喷流层（jet layer）**上系数恒为零！

#### 2.2 在 Family 385 高阶喷流（Order $`q \sim 2k`$）下的精确检验
能否利用 $`n_{\mathfrak{p}} = 1`$ 且 $`h(\eta_a) = O(1)`$，在 `Theorem 2.1` 或 `Section 10` 中取阶数 $`a(u) = q = 2k + 1`$（直达 $`\pi^{2k}`$ 层）来捕获 $`p \mid B_{2k}`$？
- **情况 A（使用有理框架 $`A_{\mathrm{inf}}`$，`Theorem 2.1`）**：
  在 $`A_{\mathrm{inf}}`$ 中，层除数参数是 $`\xi = p - \langle p \rangle`$（估值步长为 $`\log p = (p-1)\nu_{\mathfrak{p}}(\pi)`$），而非一致化子 $`\pi`$ 的步长 $`\frac{\log p}{p-1}`$。对有理目标旗 $`\alpha_{\mathfrak{p}} = [1 : a]`$（如 $`a=2`$，$`h([1:2]) = \log 2`$），$`\nu_{\mathfrak{p}}(\eta_2 - 2) = \nu_{\mathfrak{p}}(\zeta_p - 1) = \frac{\log p}{p-1}`$。由 `Lemma 3.2` 式 (3.6)，$`q`$ 层总增益至多为 $`O\big(q \frac{\log p}{p-1}\big)`$，根本无法跳出第一个 $`\xi`$-层。
- **情况 B（使用代数系数框架 $`S_E = A \otimes_{\mathbb{Z}} \mathcal{O}_E`$ 以 $`\pi`$ 为一致化子步长，`Section 10, Definition 10.1 & Theorem 10.5`）**：
  在 $`S_E`$ 框架中，层参数 $`\xi_\tau`$ 确实具有步长 $`\frac{\log p}{p-1}`$，第 $`2k`$ 层恰好读取 $`\pi^{2k}`$ 系数！**但是**，检查式 (10.11)–(10.12) 的精确收支：
  1. **局部不同二次惩罚项（Different Penalty）**：$`E_{\mathfrak{p}} = \mathbb{Q}_p(\zeta_p)/\mathbb{Q}_p`$ 的不同为 $`\mathcal{D}_{E_{\mathfrak{p}}/\mathbb{Q}_p} = (p/\pi)`$，估值 $`\delta_{\mathfrak{p}} = \frac{p-2}{p-1}\log p`$。在式 (10.11) 中：
     ```math
     G_{\mathfrak{p}}^E = \frac{V_{\mathfrak{p}}^E}{p-1} - \frac{1}{2} C_p^0(a) - \frac{p-2}{2(p-1)}(\log p) \int a(u)^2\, dR(u).
     ```
     `Lemma 10.3` 严格证明了：当目标旗定义在 $`\mathbb{Q}`$ 上时，$`S_E`$ 中多出来的全部体积增益 $`\frac{V_{\mathfrak{p}}^E}{p-1} - V_{\mathfrak{p}}^{\mathbb{Q}}`$ **恒等于** $`\frac{\delta_{\mathfrak{p}}}{2}\int a^2 dR`$，即被局部不同项一分不差地精确抵消（$`G_{\mathfrak{p}}^E \equiv G_{\mathfrak{p}}^{\mathbb{Q}}`$）！
  2. **阿基米德二次型阶数爆炸（$`\Theta(q^2)`$）**：即使目标旗取在 $`E`$ 中（如 $`\alpha_{\mathfrak{p}} = [1 : \omega(a)]`$），当逼近阶数 $`a(u) = q \asymp 2k \asymp p`$ 时，右端高度项虽仅为 $`q \cdot h(\eta_a) R(I) = O(p)`$，但右端**阿基米德二次型 $`\frac{1}{2} C_P(a) = \frac{1}{4} q^2 R(I)(H(T_I) - \Gamma_0) = \Theta(p^2)`$** 呈 $`q^2`$ 二次增长，而单个不规则指标在 $`\pi^{2k}`$ 层跳过一次仅能多提供 $`\frac{\log p}{p-1}`$ 的估值增量，量级相差 $`p^3 / \log p`$ 倍！
- **情况 C（组合多个分圆单位构造特征投影幂积 $`u_{2k} = \prod_{a=1}^{(p-1)/2} \varepsilon_a^{c_a}`$，其中 $`|c_a| \le p/2`$，使得仅需一阶/二阶层即可检测 $`u_{2k} \in (E_{\mathfrak{p}}^\times)^p`$）**：
  一旦取指数 $`|c_a| \asymp p`$ 的乘积，$`u_{2k}`$ 的绝对高度从 $`O(1)`$ 暴涨至 $`h(u_{2k}) \asymp \sum_a |c_a| h(\varepsilon_a) \asymp p^2`$，再次超过局部增益 $`\log p`$。

#### 2.3 在 Family 382（弱 $`p`$-进 Schanuel 与定量对数测度 `Theorem 3.5`）下的精确检验
由 Leopoldt $`p`$-进 $`L`$-函数公式与 Kummer 同余，对 $`2 \le 2k \le p-3`$：
```math
L_p(1, \omega^{2k}) = -\left(1 - \frac{1}{p}\right)\frac{\tau(\omega^{2k})}{p}\sum_{a=1}^{p-1} \omega^{-2k}(a) \log_p(1 - \zeta_p^a), \qquad p \mid B_{2k} \iff |L_p(1, \omega^{2k})|_p \le p^{-1}.
```
- **Family 382 能保证什么**：`Theorem 1.1` 无条件证明了 $`L_p(1, \omega^{2k}) \neq 0`$（甚至不同偶特征对应的分圆 $`p`$-进对数线性型在 $`\overline{\mathbb{Q}}`$ 上代数无关），彻底排除了 $`L_p(1, \omega^{2k}) = 0`$ 的极端退化。
- **为什么 `Theorem 3.5` 不能排除 $`|L_p(1, \omega^{2k})|_p \le p^{-1}`$**：
  1. **非有效性**：`Theorem 3.5` 的高度阈值 $`H_0 = H_0(p, L, r_0)`$ 对素数 $`p`$ 和维数 $`s = (p-3)/2`$ 的对数元组 $`L`$ 是**非有效的（ineffective）**，而此处线性型的系数 $`\omega^{-2k}(a)`$ 为单位根，乘法 Weil 高度恒为 $`H = 1`$（固定常数，不满足 $`H \ge H_0(p)`$）；
  2. **系数域取范数导致次数爆炸**：在 `Theorem 3.5` 证明末尾（p. 19），处理次数 $`r_0 = \varphi(p-1)`$ 的代数系数时需对全部 $`r_0`$ 个共轭取乘积化为整系数多项式 $`B(Z)`$，使多项式总次数升至 $`r_0 = \varphi(p-1)`$；
  3. **客观反例约束**：不规则素数（如 $`p = 37, |L_{37}(1, \omega^{32})|_{37} \le 37^{-1}`$）真实存在，故**任何单素数局部超越数论下界在逻辑上都不可能排除 $`|L_p(1, \omega^{2k})|_p \le p^{-1}`$**；必须在跨素数层面上结合算术平均。

---

### 测试 3：Family 386（Frobenius 图合成算术相交理论）跨素数限制 $`\sum_{p \le x} i(p)`$ 的检验

这是唯一直接在结构上输出**跨素数和一致有界 $`O(1)`$** 的机器。我们检验能否在 `386` 的相干算术范畴中将椭圆曲线替换为单位根 / 分圆 / Fermat 商系统：

#### 3.1 尺度与量纲相容性检验（Scaling Check）
在 `386` 的双短区间主不等式（`Lemma 11.15`, 式 (11.11)）中，为使高频区间 $`J = (d, d+h)`$（$`e^d = x`$）的局部槽常数代价 $`\xi(Q_J) = O_h(1)`$ 不随 $`d \to \infty`$ 呈 $`e^d`$ 增长，剖面必须取归一化缩放 $`Q(t, \gamma) = e^{-t/2}\tilde{Q}(t, \gamma)`$。这导致每个素数 $`p \in [x, e^h x]`$ 在局部相交和 $`R(Q)`$ 中的自然权重**唯一确定为** $`w_{p,1} = \frac{\log p}{\sqrt{p}}`$：
```math
\left| \sum_{p \in \mathcal{P}} \frac{\log p}{\sqrt{p}} (h - |d - \log p|)_+\, \beta_p \right| \le C_h = O(1), \qquad \beta_p := \int_G u(\gamma)\, \mathbb{E}_p[v(\gamma h_p)]\, d\gamma.
```
- 因为在窗口 $`p \in [x, e^h x]`$ 上 $`\sum \frac{\log p}{\sqrt{p}} \asymp h \sqrt{x} \to \infty`$：
  - **重要判据**：只有当局部相关量 $`\beta_p`$ 是**中心化振荡量或带 $`p^{-1/2}`$ 归一化的偏差量**（例如 $`\beta_p \propto \frac{i(p) - 1/2}{1}`$ 或 $`\beta_p \propto \frac{i(p) - 1/2}{\sqrt{p}}`$）时，该不等式才在数学上自洽！特别地，若能构造出 $`\beta_p = c_0 (i(p) - 1/2)`$（$`c_0 \neq 0`$），上式甚至将直接给出 $`\sum_{p \le x} i(p) = \frac{1}{2}\pi(x) + O(\sqrt{x})`$（即带平方根误差项的渐近均值 $`1/2`$，从而立即推出至少 $`(1/2 - o(1))\pi(x)`$ 的素数为正则素数！）；而无中心化的非负量 $`\beta_p = c_0 i(p) \ge 0`$ 不可能作为均值零函数 $`u, v`$ 的 Haar 相关积分出现。

#### 3.2 全局几何母体与阶数检验（为什么直接把 $`E`$ 换成 $`\mathbb{G}_m`$ 看不到 $`i(p)`$？）
1. **全局同一截面空间要求**：`386` 的全局对称性下界 $`H(K_w(P), v) = H(K_v(\check{P}), w)`$ 绝对依赖于**所有素数 $`p`$ 的限制映射作用在同一个全局源向量丛 $`T(w)`$ 上**（Section 1.2, p. 12: *"If we prescribed the coincidences separately at each prime, we would have no common space of sections on which to interchange the factors."*）。因此不能为每个素数 $`p`$ 单独选用特征 $`p`$ 的 Fermat 曲线 $`X^p + Y^p = Z^p`$ 或模曲线 $`X_1(p)`$。
2. **直接替换 $`E[2^\infty] \mapsto \mathbb{G}_m[2^\infty] = \mu_{2^\infty}`$（全局二进单位根塔）的结果**：
   $`\mathbb{G}_m/\mathbb{Q}`$ 是单一全局群簇，$`\mu_{2^\infty}`$ 对一切奇素数有限平展，在 $`p`$ 处约化精确落在 $`\mathbb{G}_{m,\mathbb{F}_p}^2`$ 的 Frobenius 图 $`x = y^p`$ 上。但在特殊纤维 $`\mathbb{P}^1_{\mathbb{F}_p}`$ 上亏格 $`g = 0`$，$`H^1_{\text{ét}}(\mathbb{P}^1_{\overline{\mathbb{F}}_p}, \mathbb{Q}_\ell) = 0`$：
   ```math
   -\Gamma_i^\circ \cdot \Gamma_{i+j}^\circ = p^i + p^{i+j} - p^i \#\mathbb{P}^1(\mathbb{F}_{p^j}) = p^i + p^{i+j} - p^i(p^j + 1) \equiv 0 !
   ```
   相位群退化为平凡群 $`G = \{1\}`$（`Proposition 10.14`），算术相交不等式退化为黎曼 $`\zeta(s)`$ 的标量显式公式界 `Lemma 11.13` 式 (11.8)，完全看不到 Fermat 商或 $`B_{2k} \bmod p`$。
3. **根本几何原因**：
   椭圆曲线的迹 $`a_p = p + 1 - \# E(\mathbb{F}_p)`$ 居住在**零阶特殊纤维 $`\mathrm{Spec}\,\mathbb{F}_p`$** 上；而 Fermat 商 $`q_p(a) = \frac{a^p - a}{p} \bmod p`$ 以及由 Lerch 公式决定的伯努利余数 $`-\frac{B_{2k}}{2k} \equiv \sum_{a=1}^{p-1} q_p(a) a^{2k-1} \pmod p`$ 居住在**一阶无穷小加厚 $`\mathrm{Spec}(\mathbb{Z}/p^2\mathbb{Z})`$（即 Buium 算术 $`p`$-喷流空间 / Fontaine 环 $`A_{\mathrm{inf}}/\xi^2`$）**上！

---

## 四、 破局之道：基于三大新理论的三条原创改造路线与精确判据

尽管将单位根、分圆单位或伯努利特征和**直接天真代入**单一定理会分别撞上局部权重稀释 $`n_v = 1/\varphi(p-1)`$、单零点一阶导数盲区 $`d_v = 0`$ 与零阶特殊纤维 $`H^1(\mathbb{P}^1) = 0`$，但将 Family 385、386、382 的底层机制**交叉嫁接**，浮现出三条精确、无次数爆炸的攻坚路线：

### 路线 I：利用 Family 385 二层导数与分歧覆盖攻克“二阶不规则指标 $`p^2 \mid B_{2k}`$”与广义非 Wieferich 素数

- **机制**：Family 385 在 `Erdős–Mollin–Walsh` Corollary 15.16 中已经示范了如何用 12 次分歧覆盖 $`z^6 - z^{-6} = 2i x`$ 配合第二层导数 $`d_v`$，在 $`x = a^r`$ 上区分“重数 $`m=1`$（$`p \parallel a^{2r}-1`$，即 $`q_p(a) \not\equiv 0 \pmod p`$）”与“重数 $`m \ge 2`$（Wieferich 素数）”，无条件证出：
  ```math
  \#\{p \le X : p \nmid 2a,\; q_p(a) \not\equiv 0 \pmod p\} > 0.119 \frac{\log X}{\log a} - 11.
  ```
- **向正则素数子问题的迁移**：
  1. **限制高阶不规则度 $`i_2(p) := \#\{2k : p^2 \mid B_{2k}\}`$**：对本原奇特征和 $`w_1 \in \mathbb{Q}(\zeta_{p-1})`$（或通过固定亏格覆盖提取根后），任何满足 $`p^2 \mid B_{2k}`$（且 $`2^{2k} \not\equiv 1 \pmod p`$）的二阶不规则指标在未分歧位 $`v_u \mid p`$ 处具有 $`c_{v_u} \ge 2\log p`$ 且**严格正的第二层导数估值 $`d_{v_u} \ge \log p > 0`$**，可直接激活 `Theorem 1.1` 的 $`b_T(c_v, d_v) > 0`$；
  2. **扭特征 / 分圆 Lucas 序列的非二阶同余**：将 Corollary 15.16 从有理幂 $`a^r`$ 推广到固定小分圆域 $`F = \mathbb{Q}(\zeta_d)`$ 中的代数单位（使用 `Section 10, Corollary 10.10` 的 CM 型谱高不等式消除反射核 $`D_+`$！），可无条件产生无穷多个素数 $`p`$，使其在指定分圆方向上的 Fermat 商线性组合非零（即满足局部正则判据的低维投影）。

### 路线 II：全局通用整数矩阵 / 平面张量判据（基于 `385_Simultaneous_adelic_comparison` Theorem 1.3）

单素数 Carlitz–Maillet 矩阵 $`\widetilde{M}_p`$（维数 $`m = (p-1)/2`$，$`\{0,1\}`$-元素，$`\mathrm{corank}_{\mathbb{F}_p}(\widetilde{M}_p) = i(p)`$，当 $`2^{p-1} \not\equiv 1 \pmod{p^2}`$）之所以只能给出单素数界 $`i(p) \le (\frac{1}{4}+o(1))p`$，是因为不同素数 $`p`$ 没有共享同一个全局张量。
利用 `Theorem 1.3` 的跨素数 Smith 因子不等式（在 $`\lambda \to 0^+`$ 一阶斜率极限或 $`\lambda = (\log X)^{-1}`$ 处），我们导出如下**无条件充分判据**：

> **命题 4.1（正则素数正密度的全局矩阵/张量压缩判据）**：
> 设对充分大的 $`X`$，存在一个定义在 $`\mathbb{Z}`$ 上的非零整数矩阵 $`T_X`$（秩为 $`q(X)`$）——或更一般地，存在一个平面三点放置整数张量 $`T_X`$（几何泛函值为 $`H(T_X)`$）——满足：
> 1. **局部核捕获性质**：对每个素数 $`p \in [X/2, X]`$，$`T_X \pmod p`$ 的秩亏损（或局部泛函亏损 $`H(T_X) - P_{\lambda, p}(T_X)`$）至少捕获 $`i(p)`$ 个独立方向（矩阵情形即 $`\mathrm{corank}_{\mathbb{F}_p}(T_X) \ge i(p)`$）；
> 2. **亚线性复杂度乘积**：在矩阵情形下满足
>    ```math
>    q(X) \cdot \log \|T_X\|_F \le c\, X \qquad \left(\text{其中常数 } c < \frac{1}{2}\right);
>    ```
>    或在三点平面张量情形下（如将多项式求值/卷积拆分为共享中间站点的张量网络，利用 `382` 中三角形半周长 $`3/2 > 1`$ 的放大效应使每个不规则零点产生 $`\ge \gamma \lambda \log p`$ 的局部泛函跌落）满足 $`h_\infty(T_X) \le c \gamma X`$。
>
> **结论**：则对充分大的 $`X`$，跨素数不规则指标总和满足
> ```math
> \sum_{p \in [X/2, X]} i(p) \le \big(c + o(1)\big)\frac{X}{\log X} \approx 2c\, \big(\pi(X) - \pi(X/2)\big),
> ```
> 特别地，当 $`2c < 1`$（即 $`c < 1/2`$）时，二进区间 $`[X/2, X]`$ 内至少有 $`(1 - 2c - o(1))\frac{X}{2\log X}`$ 个**正则素数**！

- **该判据的价值**：它将“证明正则素数无穷多”完全等价转化为了一个**显式算术电路/张量压缩问题**：直接把所有 $`p \in [X/2, X]`$ 的 Carlitz–Maillet 矩阵直和 $`\bigoplus_p \widetilde{M}_p`$ 会有 $`q(X) \asymp X^2/\log X`$（太大）；若使用公共截断幂和 / Bernoulli 生成函数 Toeplitz–Hankel 矩阵（因为所有素数 $`p`$ 的 $`p \mid B_{2k}`$ 都是**同一个全局有理序列 $`\{B_{2k}\}`$** 的分子模 $`p`$ 为零！），虽然 $`B_{2k}`$ 本身分子对数高度增长为 $`\Theta(k \log k)`$，但通过**双线性卷积分解**（利用 Bernoulli 数的二次递推或 Riemann $`\zeta`$ / Dirichlet 级数的有限截断近似张量网络）降低张量腿维数与 Frobenius 范数，是绕开单素数孤立性的最清晰代数路径。

### 路线 III：`Family 386` $`\times`$ `Family 385` $`\times`$ `Family 382` 三合一构想 —— Kummer 1-Motive 上的二阶加厚（$`A_{\mathrm{inf}}/\xi^2`$）Frobenius 相交理论

针对测试 3 中发现的“$`\mathbb{G}_m[2^\infty]`$ 在零阶特殊纤维 $`\mathbb{F}_p`$ 上相位平凡（$`H^1(\mathbb{P}^1)=0`$），而 Fermat 商居住在 $`\mathbb{Z}/p^2\mathbb{Z}`$ 上”这一核心矛盾，三篇论文的底层工具提示了一个极具威力的合成推广：
1. **全局几何母体**：不再取纯环面 $`\mathbb{G}_m`$，而是取**固定有理底数 $`a \in \mathbb{Q}^\times \setminus \{\pm 1\}`$ 的 Kummer 1-motive** $`M_a = [\mathbb{Z} \xrightarrow{1 \mapsto a} \mathbb{G}_m]`$（这正是 `Family 382` Section 1.4 用来构造 $`p`$-进对数代数插值网格的全局分裂点塔 $`y = a^{x/2^n}\zeta_{2^n}^z`$，对所有奇素数 $`p \nmid 2a`$ 完全有限平展！）；
2. **局部约化升级到二阶喷流**：将 `Family 386` Chapter 6 中的局部区间约化函子与 `Family 385` Section 6 的 **$`A_{\mathrm{inf}}/\xi^2`$ 算术喷流层（Arithmetic Jets）**融合。在素数 $`p \nmid 2a`$ 处，频率平移 $`t \mapsto t + \log p`$ 在一阶无穷小加厚上不再仅仅诱导幂映射 $`y \mapsto y^p \bmod p`$，而是携带了 $`e_a`$ 与 $`\langle a \rangle`$ 之间的提升偏差——即 **Fermat 商 $`q_p(a) \equiv \frac{a^{p-1}-1}{p} \pmod p`$**！
3. **待攻克的精确数学节点**：
   - 在椭圆曲线中，局部旋转 $`h_p \in SU(2)`$ 落在与 $`p`$ 无关的**紧李群**中；而 Fermat 商 $`q_p(a) \in \mathbb{F}_p`$ 是模 $`p`$ 加法群元素（随 $`p`$ 变化）。要将其嵌入与 $`p`$ 无关的紧相位群 $`G = U(1)`$，需要通过加法特征 $`e^{2\pi i q_p(a)/p}`$ 或归一化实部，但这只给出幅度 $`O(1/p)`$ 的无穷小旋转（除非在深度缩放 $`\delta_p = \frac{\log p}{p}`$ 下重整化）。
   - 更进一步，从有限个固定底数 $`a_1, \dots, a_r`$ 的 Fermat 商 $`q_p(a_j)`$ 过渡到全频谱奇特征变换 $`-\frac{B_{2k}}{2k} \equiv \sum_{a=1}^{p-1} q_p(a) a^{2k-1} \pmod p`$，还需要一个局部生成定理（判断前 $`r`$ 个小素数底的 Fermat 商与乘法关系在多大程度上约束整个模 $`p`$ 乘法群上的 Fermat 商核空间）。

---

## 五、 总结对照表：三大前沿工具对正则素数障碍的突破与边界

| 评估维度 | Family 385（$`\mathbb{P}^1`$ 绝对谱高不等式） | Family 386（Frobenius 图新算术相交） | Family 382（弱 $`p`$-进 Schanuel 与圆单位调节子） |
| :--- | :--- | :--- | :--- |
| **核心不等式** | $`\sum_v n_v (G_v - w_v h(\alpha_v)) \le \int a h(P) dR + \frac{1}{2}(C_P + D_P)`$ | $`(w-\mu)\nu \le -d(K_w(P)) \le w\nu + \sum_I \xi(P_I) - R(P)`$ | $`-\log_2 \lVert A_0(L) \rVert_p \le 2^{(\log_2 H)^C}`$ ($`H \ge H_0`$) |
| **对 $`\varphi(p-1) \to \infty`$ 次数爆炸的处理** | **彻底消除！** 两端在数域扩张下完全不变，局部不同抵消全局判别式 | 不依赖辅助插值域次数（在超积极限的相干算术范畴中取归一化秩与次数） | **未能消除**：代数系数需取全部 $`r_0 = \varphi(p-1)`$ 个共轭的范数多项式，且阈值 $`H_0`$ 对 $`p`$ 非有效 |
| **应用于单位根 $`\zeta_{p-1}^k`$ / 特征和 $`w_1`$** | 无爆炸导出 $`i_{\mathrm{prim}}(p) \le (1+o(1))\varphi(p-1)`$；受限于完全分裂权重稀释 $`n_v = 1/\varphi(p-1)`$ 及单零点 $`d_v = 0`$ | 直接换为 $`\mathbb{G}_m[2^\infty] = \mu_{2^\infty}`$ 时因 $`H^1(\mathbb{P}^1)=0`$ 退化为平凡相位 $`G=\{1\}`$（仅给出 $`\zeta(s)`$ 标量界） | 证明不同偶特征的 Leopoldt $`p`$-进对数线性型非零且代数无关，但不能排除 $`\lVert L_p(1,\omega^{2k}) \rVert_p \le p^{-1}`$ |
| **应用于分圆单位 $`\eta_a`$（$`h(\eta_a) < \log 2`$）** | 唯一位 $`\mathfrak{p}\mid p`$ 无权重稀释（$`n_{\mathfrak{p}}=1`$），但读取第 $`q=2k`$ 层时右端二次型 $`\Theta(q^2)`$ 与不同惩罚 $`-\frac{\delta_{\mathfrak{p}}}{2}q^2 R`$ 远超左端 | 需构造以分圆/Kummer 1-motive 为全局母体的二阶加厚（$`A_{\mathrm{inf}}/\xi^2`$）限制系统 | 无条件证出圆单位 $`p`$-进调节子满秩（Leopoldt）及局部范数对数超平面满秩（Gross–Kuz'min） |
| **已验证的直接正结果与最具潜力改造方向** | 1. 已无条件证出 non-Wieferich 素数无穷多（$`>0.119 \frac{\log X}{\log a} - 11`$）；<br>2. 可直接攻击**二阶不规则度 $`p^2 \mid B_{2k}`$** 及分圆 CM 型非二阶同余；<br>3. 底层 `Theorem 1.3` 给出跨素数全局张量压缩判据（命题 4.1） | 与 `385` 的 $`A_{\mathrm{inf}}/\xi^2`$ 算术喷流融合，在全局 Kummer 1-motive $`M_a[2^\infty]`$ 上构造捕获 Fermat 商的二阶合成算术相交理论 | 为 Iwasawa 主猜想 / $`p`$-进 $`L`$-函数在 $`s=0, 1`$ 处的零点阶与首项（Gross 猜想）提供彻底的超越数论非退化保证 |
