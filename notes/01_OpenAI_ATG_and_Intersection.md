# OpenAI 算术张量几何（ATG）、同步 Adelic 比较与新算术相交理论深度源码与论文剖析
## ——兼论突破正则素数“孤立命中障碍（Single-Hit Obstruction）”的可迁移性评估

**更新时间**：2026 年 12 月 22 日  
**独立研究目录**：``  
**本地归档文献与源码位置**：
- 映射文档：`references\openai_math\lean\docs\{379,382,383,384,385,386}.md`
- 形式化源码：`references\openai_math\lean\OAI\NumberTheory\...`
- 预印本原文及提取文本：`references\openai_math\preprints\{382_*,383_*,384_*,385_*,386_*}.{pdf,txt}`

---

## 目录

1. [全景概览与 `OPENAI_CONTENTS.md` 数论相关成果检索图谱](#1-全景概览与-openai_contentsmd-数论相关成果检索图谱)
2. [算术张量几何（ATG）与同步 Adelic 比较定理（Family 379, 382, 385）](#2-算术张量几何atg与同步-adelic-比较定理family-379-382-385)
3. [射影直线上的绝对谱高度不等式与 Lean 4 源码剖析（Family 385）](#3-射影直线上的绝对谱高度不等式与-lean-4-源码剖析family-385)
4. [有效截断 Vojta 高度不等式、有效 $`abc`$ 与合成算术相交理论（Family 383 & 386）](#4-有效截断-vojta-高度不等式有效-abc-与合成算术相交理论family-383--386)
5. [Dedekind Zeta 函数的扩展黎曼猜想（ERH, Family 384）与 $`p`$-进超越性理论（Family 382）](#5-dedekind-zeta-函数的扩展黎曼猜想erh-family-384与-p-进超越性理论family-382)
6. [核心攻坚评估：这套工具能否打破正则素数的“孤立命中障碍”？](#6-核心攻坚评估这套工具能否打破正则素数的孤立命中障碍)

---

## 1. 全景概览与 `OPENAI_CONTENTS.md` 数论相关成果检索图谱

### 1.1 仓库索引结构核查
1. `OPENAI_CONTENTS.md` 共收录了直到编号 **386** 的成果家族（其中 001–381 共 376 个早期编号加上近期新增的核心突破 **Family 382, 383, 384, 385, 386**，总计 381 个非空家族、750+ 篇预印本）。
2. `openai_math_tree.json` 是 GitHub Recursive Tree API 的快照（在 54,906 条记录处截断于 `lean/OAI/Analysis/...`），完整保留了 `lean/ComparatorChallenges/*.{lean,json}`。通过解析 Comparator JSON 的 `"solution_module"` 字段及模块顶部的 `import` 依赖图，我们精确定位并下载了 `lean/OAI/NumberTheory/` 下 382–386 家族的核心形式化源码，全部仅依赖 Lean 4 标准三条公理（`propext`, `Quot.sound`, `Classical.choice`）。

### 1.2 `OPENAI_CONTENTS.md` 四大主题全量检索结果

我们对整个 `OPENAI_CONTENTS.md` 进行了针对 **分圆域（cyclotomic）**、**类群/类数（class group / ideal class）**、**伯努利（Bernoulli / zeta values / $`p`$-adic $`L`$-functions）** 与 **算术相交/高度理论（arithmetic intersection / Vojta / ATG / spectral height）** 的全量扫描，结果分类如下：

| 检索维度 | 命中家族编号与标题 | 实际数学内容及与正则素数问题的关联度 |
| :--- | :--- | :--- |
| **1. 分圆域 (Cyclotomic)** | **031.** *Uchida's conjecture for open homomorphisms of Galois groups*<br>**382.** *The conjectures of Leopoldt and Gross–Kuz'min*<br>**011.** *Prime-factor statistics of* $`p-1`$<br>**384.** *ERH for Dedekind zeta functions* (`FormalConjectures.lean` §Cyclotomic) | • **031**：消除了可解闭伽罗瓦群同态中的独立分圆相容性假设。<br>• **382**：证明了任意数域与任意素数 $`p`$ 的 **Leopoldt 猜想** 与 **Gross–Kuz'min 猜想**（支配分圆 $`\mathbb{Z}_p`$-扩张类群逆极限的共不变量有限性）。<br>• **011**：证明 $`p-1`$ 的素因子归一化对数服从 Poisson–Dirichlet 律 $`\mathrm{PD}(1)`$，精确刻画了模 $`p`$ 特征阶 $`d \mid p-1`$ 的跨素数分布。<br>• **384**：在 Lean 中通过分圆域 $`\mathbb{Q}(\zeta_q)`$ 的 1 维 Artin 表示导出全部本原 Dirichlet $`L`$-函数的无条件 GRH。 |
| **2. 类群与理想类 (Class group / Ideal class)** | **015.** *Torus-packet equidistribution in prime, quartic, and sextic degrees*<br>**382.** *Gross–Kuz'min conjecture*<br>**384.** *ERH for Dedekind zeta functions* | • **015**：全实素数次域（次数 $`\ge 5`$）、本原四次域任意序的 Picard 包、本原六次域极大序的理想类包（ideal-class packets）在幺模格空间中的 Haar 均分布。<br>• **未收录项声明**：全库**没有任何一篇**论文直接解决分圆域相对类数 $`p \nmid h_p^-`$（正则素数）、实类数 $`p \nmid h_p^+`$（Vandiver 猜想）或 Cohen–Lenstra 类群分布猜想。 |
| **3. 伯努利与特殊 $`L`$-值 (Bernoulli / Zeta / $`p`$-adic $`L`$)** | **字面命中 `Bernoulli` 的非数论家族**：**153** (Bernoulli 卷积测度), **175** (Talagrand 离散凸性), **213 & 214** (Bernoulli 渗流), **239** (对称随机符号矩阵奇异率), **259** (无固定价格群的 Bernoulli 作用), **367** (一相 Bernoulli 自由边界问题)<br>**实质关联的数论家族**：<br>**382.** *Algebraic independence of odd zeta values* & *Leopoldt / Gross–Kuz'min*<br>**385.** *Erdős–Mollin–Walsh* (§15.7 *Non-Wieferich primes*) | • **关键事实**：OpenAI 的 386 个成果家族中**尚未直接研究经典伯努利数 $`B_{2n}`$ 的算术整除性或 Kummer 正则素数猜想**。<br>• **382**：证明了 $`\pi, \zeta(3), \zeta(5), \dots`$ 在 $`\overline{\mathbb{Q}}`$ 上代数无关（偶点 $`\zeta(2n)`$ 由 $`B_{2n}\pi^{2n}`$ 给出，且 $`\mu(\pi)=2`$）；同时证明了全实域上全奇 Artin 表示的 **$`p`$-进 $`L`$-函数 $`L_p(\rho \otimes \omega, s)`$ 在 $`s=0`$ 处的零点阶与 Gross 首项公式**（广义伯努利数的 Kubota–Leopoldt 插值正是其整数点特殊值）。<br>• **385 (§15.7)**：利用二层谱高度不等式无条件给出了 **Non-Wieferich 素数**（$`p^2 \nmid a^{p-1}-1`$，Fermat 商非零）的显式一致下界 $`M_a(X) > 0.119 \frac{\log X}{\log a} - 11`$，与 Fermat 商多项式编码的伯努利同余（进度笔记 §9）高度同源。 |
| **4. 算术相交与张量高度 (Arithmetic intersection / ATG / Vojta)** | **379.** *Euclidean tensor geometry*<br>**382.** *Arithmetic tensor geometry* & *Adelic comparison for tensors and Hodge filtrations*<br>**383.** *The abc conjecture* & *Vojta's conjecture and strong Bombieri–Lang*<br>**384.** *ERH for Dedekind zeta functions*<br>**385.** *Simultaneous adelic comparison and ATG* & *Absolute spectral height inequalities on* $`\mathbb{P}^1`$<br>**386.** *The Riemann hypothesis for elliptic curves over* $`\mathbb{Q}`$ *and their symmetric powers* | **构成统一的底层方法论革命**：<br>• **379/382/385**：建立算术张量几何（ATG）与跨所有素位的同步 Adelic 比较定理，导出射影直线上**完全无点次数误差**的绝对谱高度不等式。<br>• **383**：结合高阶 Witt 向量双权重射流、模拟素数同余替换与 ATG 四点未知位置检测，证明有效截断 Vojta 不等式与可计算有效 $`abc`$。<br>• **386**：在 $`\mathrm{Spec}\mathbb{Z} \times_{\mathbb{F}_1} \mathrm{Spec}\mathbb{Z}`$ 的单因子投射范畴 $`\mathrm{Fil}(A)`$ 上建立 Frobenius 图的**合成算术相交理论**与**相交乘积公式**。 |

---

## 2. 算术张量几何（ATG）与同步 Adelic 比较定理（Family 379, 382, 385）

本节综合提炼预印本 `379` (*Euclidean geometry in the asymptotic spectrum of tensors*)、`382_atg` (*Arithmetic tensor geometry*)、`382_adelic_hodge` (*Adelic comparison for tensors and Hodge filtrations*) 与 `385_simultaneous_adelic_atg` (*Simultaneous adelic comparison and arithmetic tensor geometry*) 的精确数学体系。

### 2.1 动机原型：整数矩阵的局部掉秩总和不等式

一个非零整数矩阵在模素数 $`p`$ 约化时可能损失秩。它在**所有素数处一共能损失多少秩**？
设 $`T \in \mathrm{Mat}_{r \times c}(\mathbb{Z})`$ 的秩为 $`q > 0`$，其非零 Smith 不变因子为 $`d_1, \dots, d_q \in \mathbb{Z}_{\ge 1}`$。记 $`|p|_p = p^{-1}`$，$`\|T\|_F = \bigl(\sum_{i,j} |T_{ij}|^2\bigr)^{1/2}`$ 为全体元素的欧氏（Frobenius）范数。则对任意正尺度参数 $`\lambda > 0`$，恒有（`385_simultaneous_adelic_atg` §1 开篇公式）：
```math
\sum_{p\text{ prime}} \log \left( \frac{q}{\sum_{j=1}^q |d_j|_p^\lambda} \right) \le \lambda \log \|T\|_F . \qquad (\text{2.1})
```
- 当 $`q = 1`$（标量 $`c \in \mathbb{Z}\setminus\{0\}`$）时，左端为 $`\sum_p \log(p^{\lambda v_p(c)}) = \lambda \log |c|`$，退化为经典乘积公式；
- 对给定素数 $`p`$，当 $`\lambda \to +\infty`$ 时，分母 $`\sum_{j=1}^q p^{-\lambda v_p(d_j)}`$ 收敛于模 $`p`$ 的秩 $`\mathrm{rank}_{\mathbb{F}_p}(T \bmod p)`$；在有限尺度 $`\lambda > 0`$ 下，即便矩阵元素整体互素（如 $`T = \mathrm{diag}(1, p^m)`$），只要有部分 Smith 因子被 $`p`$ 整除，就会产生正损失 $`\log\frac{2}{1 + p^{-m\lambda}} > 0`$。
- **三阶及以上张量的困境与破局**：当张量有 $`\ge 3`$ 个指标（legs）时，不存在一般的 Smith 标准形，且单纯把指标二分成矩阵看切割秩（cut ranks）会漏掉高阶共享结构（例如在单位等边三角形上，三方共享对角张量 $`D_S(d) = \sum_{j=1}^d e_j \otimes e_j \otimes e_j`$ 与小 Coppersmith–Winograd 张量 $`U = \sum_{j=2}^d (e_1\otimes e_j\otimes e_j + e_j\otimes e_1\otimes e_j + e_j\otimes e_j\otimes e_1)`$ 在所有非平凡二分切割下的矩阵秩均为 $`d`$，但前者的谱代价是 $`\frac{3}{2}\log d`$，后者仅为 $`\log(d-1) + \frac{3}{2}\log 3`$）。ATG 通过把张量的指标**放置在欧氏平面 $`\mathbb{R}^2`$ 的几何站点上**解决了这一问题。

### 2.2 精确数学定义：平面放置张量、凸包半周长与张量泛函

设 $`k`$ 为配备实可加非阿基米德赋值 $`\mathrm{val} : k \to \mathbb{R} \cup \{+\infty\}`$（允许平凡赋值 $`\mathrm{val}(x) = 0, x \neq 0`$）的域，“局部整（integral）”指 $`\mathrm{val}(c) \ge 0`$。

1. **放置张量（Placed Tensor）**：$`k`$ 上的有限多维数组 $`T`$，其每个指标（leg）被指派到欧氏平面 $`\mathbb{R}^2`$ 中的一个点（site）。同一点处的多个指标可在乘积基下合并，维数为 $`1`$ 的平凡腿可自由插入或移除；标量无腿；张量积保留所有腿的平面位置 $`(T_1; x_1) \otimes (T_2; x_2) = (T_1 \otimes T_2; (x_1, x_2))`$。
2. **局部限制与直和（Definition 1.1 of `385_simultaneous_adelic_atg`）**：设有限非空点集 $`S \subset \mathbb{R}^2`$ 包含所考察的全部非平凡腿的位置，将 $`T`$ 视为 $`\bigotimes_{x \in S} V_x`$ 的元素。
   - **限制（Restriction）**：形如 $`\bigl(\bigotimes_{x \in S} f_x\bigr) T`$ 的映射，其中每个线性映射 $`f_x : V_x \to W_x`$ **仅作用在站点 $`x`$ 自身的向量空间上**（同一点的两条腿可通过 $`e_i \otimes e_j \mapsto \delta_{ij}`$ 缩并，但不同站点的两条腿在维数 $`>1`$ 时无法通过局部限制完成缩并！）。若所有 $`f_x`$ 的矩阵元均满足 $`\mathrm{val} \ge 0`$，称为**整限制（integral restriction）**。
   - **$`S`$ 上的直和（Direct sum on $`S`$）**：有限非空张量族 $`\{T_j\}_{j=1}^m`$ 在每个站点 $`x \in S`$ 取空间直和 $`\bigoplus_{j=1}^m V_{j,x}`$ 后沿坐标包含映射求和，从而不同直和项在 $`S`$ 的每个点都占据互不相交的坐标块。
3. **归一化平均宽度 / 凸包半周长 $`W(S)`$ 与软最大值算子 $`\mathrm{soft}_w`$**：
   对单位方向向量 $`n(\theta) = (\cos\theta, \sin\theta)`$ 与有限非空集 $`S \subset \mathbb{R}^2`$，定义支撑函数 $`h_S(n) := \max_{x \in S} (n \cdot x)`$ 及归一化平均宽度：
   ```math
   W(S) := \frac{1}{2} \int_0^{2\pi} h_S(\cos\theta, \sin\theta)\,d\theta = \frac{1}{2}\mathrm{perim}\bigl(\mathrm{conv}(S)\bigr) . \qquad (\text{2.2})
   ```
   （注：退化线段计两边长度之和，故单点集 $`W(\{x\}) = 0`$，两点集 $`W(\{x, y\}) = \|x - y\|_2`$，三角形 $`W(\{x,y,z\}) = \frac{1}{2}(\|x-y\|+\|y-z\|+\|z-x\|)`$；等价的高斯期望表达为 $`W(S) = \sqrt{2\pi}\,\mathbb{E}_{g \sim \mathcal{N}(0, I_2)}[h_S(g)]`$，见 `384_erh_dedekind` §4.3）。  
   对 $`w \ge 0`$，定义软最大值：
   ```math
   \mathrm{soft}_w(a_1, \dots, a_m) := \begin{cases} w \log \left(\sum_{j=1}^m e^{a_j / w}\right), & w > 0, \\ \max_{1 \le j \le m} a_j, & w = 0. \end{cases} \qquad (\text{2.3})
   ```
4. **张量泛函三公理（Definition 1.2 of `385_simultaneous_adelic_atg`）**：泛函 $`\Pi`$ 将每个非零放置张量映为实数（零张量映为 $`-\infty`$），满足：
   - **(i) 乘积可加与标量定标**：$`\Pi(T_1 \otimes T_2) = \Pi(T_1) + \Pi(T_2)`$，且对标量 $`c \in k`$ 有 $`\Pi(c) = -\mathrm{val}(c)`$；
   - **(ii) 局部整映射单调性**：若 $`T'`$ 由 $`T`$ 经某站点的局部整线性映射得到，则 $`\Pi(T') \le \Pi(T)`$；
   - **(iii) 直和法则**：在有限非空点集 $`S`$ 上的直和满足 $`\Pi\bigl(\bigoplus_{j=1}^m T_j\bigr) = \mathrm{soft}_{W(S)}\bigl(\Pi(T_1), \dots, \Pi(T_m)\bigr)`$。

由公理立即推出：**共享标签张量** $`D_S(q) := \sum_{j=1}^q \bigotimes_{x \in S} e_j`$（$`q`$ 个标量 $`1`$ 在 $`S`$ 上的直和）对**一切**张量泛函恒有精确值：
```math
\Pi\bigl(D_S(q)\bigr) = W(S) \log q . \qquad (\text{2.4})
```
当 $`|S|=2`$ 时，$`D_{\{x,y\}}(q)`$ 称为一条**电线（wire）**，代价为 $`\|x - y\|_2 \log q`$。此外，将已在非空点集 $`A`$ 上记录的 $`q`$ 值经典标签拷贝到更大点集 $`A \cup B`$ 的泛函增量至多为（Reveal Lemma，`384_erh_dedekind` Lemma 6.1）：
```math
\Pi(T_{\text{copied}}) - \Pi(T) \le \bigl(W(A \cup B) - W(A)\bigr) \log q . \qquad (\text{2.5})
```

### 2.3 核心定理一：同步 Adelic 比较定理（Simultaneous Adelic Comparison）

固定代数闭包 $`\overline{\mathbb{Q}}`$。**几何张量泛函 $`H`$** 使用平凡赋值，且在站点正齐次缩放 $`x \mapsto t x`$ ($`t > 0`$) 下是一次齐次的：$`H(T; tx) = t H(T; x)`$。在素数 $`p`$ 上方的赋值位 $`v \mid p`$ 处，**尺度 $`\lambda > 0`$ 的局部张量泛函 $`P_{v,\lambda}`$** 使用赋值 $`-\lambda \log |\cdot|_v`$（归一化 $`|p|_v = p^{-1}`$）。

对任意数域 $`K \subset \overline{\mathbb{Q}}`$，记局部次数权重 $`n_w = [K_w : \mathbb{Q}_{v_0}] / [K : \mathbb{Q}]`$，定义非零张量 $`T`$ 在无穷远处的平均对数 Frobenius 高度（扩张数域 $`K`$ 时严格不变）：
```math
h_\infty(T) := \frac{1}{[K : \mathbb{Q}]} \sum_{\sigma : K \hookrightarrow \mathbb{C}} \log \|\sigma T\|_F . \qquad (\text{2.6})
```

> **Theorem 1.3 (`385_simultaneous_adelic_atg`, Simultaneous Adelic Comparison)**  
> 存在 $`\overline{\mathbb{Q}}`$ 上的一个全局几何张量泛函 $`H`$，以及对每个有理素数 $`p`$，在二元组 $`(v, P_1)`$（其中 $`v \mid p`$ 是 $`\overline{\mathbb{Q}}`$ 的赋值位，$`P_1`$ 是 $`v`$ 处尺度为 $`1`$ 的局部张量泛函）上的一个 Borel 概率律，使得其在任意数域 $`K`$ 上诱导的素位分布恰为 $`(n_w)_{w \mid p}`$。  
> 对该概率律支撑集中的任意样本 $`(v, P_1)`$，由透视缩放公式
> ```math
> P_\lambda(T; x) := \lambda P_1(T; x/\lambda) \qquad (\lambda > 0) \qquad (\text{2.7})
> ```
> 定义了 $`v`$ 处尺度为 $`\lambda`$ 的局部张量泛函（对逐点收敛关于 $`\lambda`$ 连续）。对**一切**代数整系数非零放置张量 $`T`$ 与**一切** $`\lambda > 0`$，**同步**成立：
> ```math
> P_\lambda(T) \le H(T) \quad (\text{在每个 } p \text{ 的整个支撑集上逐样本成立}), \qquad \sum_{p\text{ prime}} \mathbb{E}_{\lambda, p}\bigl[H(T) - P_\lambda(T)\bigr] \le \lambda h_\infty(T) . \qquad (\text{2.8})
> ```

**三大衍生比较机制**：
1. **带分母张量与 Newton 多项式切割不等式（Theorem 2.11 of `385_simultaneous_adelic_atg`）**：
   对任意数域 $`K`$ 上的非零张量 $`Y`$（允许有分母），记 $`\|Y\|_w`$ 在有限位为最大元素绝对值范数、在无穷位为 Frobenius 范数，则逐样本有 $`P_\lambda(Y) \le H(Y) + \lambda \log \|Y\|_w`$ ($`w \nmid \infty`$)，且全局期望损失满足：
   ```math
   \sum_{w \nmid \infty} n_w \mathbb{E}_w\bigl[H(Y) - P_\lambda(Y)\bigr] \le \lambda \sum_{w \mid \infty} n_w \log \|Y\|_w . \qquad (\text{2.9})
   ```
   更进一步，若 $`T(X) \in \mathcal{O}_K[X]`$ 是多项式张量，可在有限变形位集 $`B`$（含无穷位）的每个位 $`v \in B`$ **独立选择不同的辅助变量链式特化 $`S_i(X, U)`$ 与 Newton 指数线性切割** $`C_i + w_i \cdot (e/n) \le C - \delta`$，利用中国剩余定理与阿基米德格覆盖半径的同步逼近引理（Lemma 2.12）将不同素位的丢弃项缝合成单一有理张量，得到 $`\sum_{v \notin B} n_v \mathbb{E}_v[C - P_t(T)] \le \sum_{v \in B} n_v G_v`$。
2. **记录计算的偏差控制（Cost of a Record，式 (2.16) of `385_simultaneous_adelic_atg`）**：
   因为同一个概率样本 $`(v, P_1)`$ 同时作用于构造中的所有张量，若从 $`T = \sum_x S(x)`$ 通过在站点 $`a`$ 追加函数记录得到 $`T' = \sum_x S(x) \otimes [f(x)]_a`$，记增量 $`c_\Pi = \Pi(T') - \Pi(T) \ge 0`$，则跨所有素数的局部增量与几何增量之差的期望绝对值和受控于：
   ```math
   \sum_p \mathbb{E}_{\lambda, p}\bigl|c_{P_\lambda} - c_H\bigr| \le \lambda \bigl(h_\infty(T) + h_\infty(T')\bigr) . \qquad (\text{2.10})
   ```
   当既有经典记录已能区分所有赋值 $`x`$ 时，$`T'`$ 只是把非零元搬移到新坐标，故 $`h_\infty(T') = h_\infty(T)`$ **范数完全不膨胀**！
3. **双误差稳定性定理（Two-Error Bound，Theorem 1.1 of `382_atg`）**：
   对共享指标张量之积 $`Y = \bigotimes_\nu D_{I_\nu}(d_\nu)`$（总二进制谱代价 $`w(Y) = \sum_\nu \Delta(I_\nu)\log_2 d_\nu`$），若存在分解
   ```math
   Y = Z + G + L, \qquad Z \in 2^{-b}\mathbb{Z},\quad G \in 2^q \mathbb{Z} \quad (b \ge 0,\ q \ge 1), \qquad (\text{2.11})
   ```
   其中 $`G`$ 的范数可以任意巨大（仅受 $`2^q`$ 整除性约束），$`L`$ 的阿基米德范数很小（无需满足同余），记 $`\alpha = \log_2(1 + 3\|L\|_F / \|Y\|_F)`$，$`\beta = b / (b + q)`$，$`D_Y`$ 为 $`Y`$ 的总元素个数，则只要 $`\alpha + \beta < 1`$，就有：
   ```math
   (1 - \alpha - \beta)\bigl(P(Y) - P(Z)\bigr) \le (\alpha + \beta)\mathrm{diam}(S)\log_2 D_Y + \Delta(S)\log_2 3 . \qquad (\text{2.12})
   ```
   这使经典的“数域迹（field trace）产生非零整数下界”被彻底张量化：即便某些伽罗瓦共轭项在迹中带有巨大的乘子与巨大的矩阵元，只要这些共轭项能被低谱代价（$`\le w(Y) - g`$）的多项式证书逼近，取张量幂与晶格盒边界缩并后就会与 (2.12) 矛盾（`382_atg` Theorems 16.4 & 16.7）。

### 2.4 核心定理二：赋值域幂次的 Bose 定律与频率窗口上的多项式揭示公式

在 `385_simultaneous_adelic_atg` §§7–13 中，作者将离散的平面位置限制转化为**方向扇区 $`I`$ 与连续正频率 $`r \in (0, \infty)`$ 上的微积分**：
- 固定竖直单位向量 $`e \in \mathbb{R}^2`$ 及上半圆 $`n \cdot e > 0`$ 中的闭弧段扇区 $`I`$，角度测度为 $`d\omega(n) = \frac{1}{2}(n \cdot e)\,d\theta`$。将远方辅助指标减去公共基准，得到锥值（cone values），使向下拷贝代价为零，向上到高度 $`h e`$ 拷贝代价为 $`h_+ \omega(I) \log q`$。
- **Bose 定律（Theorem 7.12）**：在原点（floor $`0`$）记录局部整输入 $`x`$，在高度 $`h e`$ 处追加幂次探针 $`((u x)^i)_{i \ge 0}`$（其中 $`\mathrm{val}(u) = s > 0`$）。对角矩阵 $`\mathrm{diag}(u^i)`$ 的全方向极限值为 $`h \log \sum_{i \ge 0} e^{-i s / h} = -h \log(1 - e^{-s/h})`$。通过角度可加性（Theorem 5.3）证明其在扇区 $`I`$ 上的容量是对数频率积分 $`\int_I \int_0^\infty (h - s/\rho)_+ \, d\mu_{\text{Bose}}`$。
- **频率窗口与多项式揭示定理（Theorem 10.3 & Theorem 13.7）**：取双极限（环精度 $`N \to \infty`$，再令重标定 $`\rho = r/b, b \to \infty`$），紧支集有界高度窗口 $`F(n, r) \ge 0`$ 在新鲜环变量上的容量为 $`\int_I \int_0^\infty F(n, r)\frac{dr}{r}\,d\omega(n)`$。若改为在独立新鲜环变量上读取非常数多项式 $`Q(X) = \sum_\nu c_{\nu, b} X^\nu`$，令
  ```math
  \beta := \min_{\nu \neq 0} \lim_b b \mathrm{val}(c_{\nu, b}) \in [0, +\infty], \qquad (\text{2.13})
  ```
  则读取增量**仅通过非常数项系数的最小重标定赋值 $`\beta`$ 依赖于 $`Q`$**：
  ```math
  \mathrm{Inc}(F; Q) = \int_I \int_0^\infty \bigl(F(n, r) - \beta / r\bigr)_+ \frac{dr}{r}\,d\omega(n) . \qquad (\text{2.14})
  ```

---

## 3. 射影直线上的绝对谱高度不等式与 Lean 4 源码剖析（Family 385）

本节剖析预印本 `385_spectral_height_P1` (*Absolute spectral height inequalities on the projective line*)、`385_erdos_mollin_walsh` (*The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*)、`385_beal` (*Beal's conjecture and primes of order three*) 以及 Lean 4 源码 `OAI/NumberTheory/Beal/Spectral.lean`。

### 3.1 Fontaine $`A_{\mathrm{inf}}`$ 一阶算术射流与两层坐标线定理

普通 $`p`$-进距离在一阶幂零提升下未必保持。设 $`E/\mathbb{Q}`$ 为有限伽罗瓦扩张（次数 $`e = [E:\mathbb{Q}]`$），在每个有限位 $`v \mid p`$ 记 $`\nu_v = -\log |\cdot|_v`$（$`\nu_v(p) = \log p`$），$`n_v = [E_v : \mathbb{Q}_p]/e`$。
在 Fontaine 环 $`A_{\mathrm{inf}} = W(\mathcal{O}_{\mathbb{C}_p^\flat})`$ 中，$`\theta : A_{\mathrm{inf}} \to \mathcal{O}_{\mathbb{C}_p}`$ 的核由 $`\xi = p - \langle p \rangle`$ 生成。对局部整元 $`t \in \mathcal{O}_{E_v}`$，记 $`\langle t \rangle = [t^\flat]`$ 为相容 $`p^k`$-次根系的乘法 Teichmüller 提升，记 $`\tilde{t} \in A_{\mathrm{inf}}[1/p]/(\xi^2)`$ 为保持 $`t`$ 在 $`\mathbb{Q}_p`$ 上极小多项式的唯一代数提升，定义**一阶提升差商（一阶算术射流）**：
```math
\partial t := \theta\bigl((\tilde{t} - \langle t \rangle)/\xi\bigr) \in \mathcal{O}_{\mathbb{C}_p}[1/p] . \qquad (\text{3.1})
```
- **局部层检测机制（`385_spectral_height_P1` §1.1）**：
  - 在**未分歧素位**写 $`t_v = p^m u`$（$`u`$ 为单位，故 $`\nu_v(\partial u) \ge 0`$），取 $`\langle t_v \rangle = \langle p \rangle^m \langle u \rangle`$，由 $`\tilde{p}^m - \langle p \rangle^m \equiv m p^{m-1} \xi \pmod{\xi^2}`$ 得 $`\partial t_v = m p^{m-1} u + p^m \partial u`$，故截断第二层赋值 $`d_v := \min\{c_v, \nu_v(\partial t_v)\}`$（其中 $`c_v = |\nu_v(x)|`$）满足：
    ```math
    d_v = \begin{cases} 0, & m = 0, \\ (m - 1)\log p, & m \ge 1 \text{ 且 } p \nmid m, \\ m \log p, & m \ge 1 \text{ 且 } p \mid m. \end{cases} \qquad (\text{3.2})
    ```
    **关键特征**：在未分歧位，**一阶单零点（$`m=1`$）在第二层射流中贡献 $`d_v = 0`$**，而**二阶及以上零点（$`m \ge 2`$，即 powerful 因子）贡献 $`d_v \ge \log p`$**！
  - 在**分歧素位**（如 $`t_v^2 = p`$，$`p`$ 为奇素数），$`\tilde{t}_v^2 - \langle t_v \rangle^2 = \xi`$ 给出 $`\partial t_v = \frac{1}{2 t_v}`$，产生**负贡献** $`d_v = -\frac{1}{2}\log p`$（这正是 `385_erdos_mollin_walsh` 检测简单素因子 $`p \parallel n \pm d`$ 的核心信号！）。

> **Theorem 1.1 (`385_spectral_height_P1`, Two Layers at the Coordinate Lines)**  
> 对 $`x \in \overline{\mathbb{Q}} \setminus \mathbb{Q}`$，定义 $`L^2`$-射影高度 $`h_2(x) := \frac{1}{2[E:\mathbb{Q}]}\sum_{\tau:E\hookrightarrow\mathbb{C}}\log(1+|\tau x|^2) + \sum_v n_v \max\{0, -\nu_v(x)\}`$。令 $`t_v = x`$（若 $`\nu_v(x)\ge 0`$）或 $`1/x`$（否则），$`c_v = |\nu_v(x)|, d_v = \min\{c_v, \nu_v(\partial t_v)\}`$。对 $`T > 1`$ 定义局部增益核
> ```math
> b_T(c, d) := d - \frac{\bigl(\sqrt{T d_+} - \sqrt{2c - d}\bigr)_+^2}{T - 1} . \qquad (\text{3.3})
> ```
> 则无任何关于次数 $`[E:\mathbb{Q}]`$ 的误差项，恒有：
> ```math
> \sum_v n_v b_2(c_v, d_v) < 2 h_2(x) - 0.8588 \quad (\forall x \in \overline{\mathbb{Q}}\setminus\mathbb{Q}), \qquad \sum_v n_v b_3(c_v, d_v) < 2 h_2(x) - 1.3753 \quad (x\text{ 全实}). \qquad (\text{3.4})
> ```

### 3.2 一般绝对谱高度不等式（任意频率阶数与变目标点）

设在每个有限位 $`v \mid p`$ 给定有理目标旗基（Flag basis）$`\begin{pmatrix}\alpha_v \\ \beta_v\end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z})`$ 及权重 $`w_v \ge 0`$（有限支集）；在正频率 $`u \in (0, \infty)`$ 上给定紧支集非负整阶阶梯函数 $`a(u) \in \mathbb{Z}_{\ge 0}`$ 与代数标记点 $`P(u) \in \mathbb{P}^1(E)`$。记测度 $`dB(u) = \frac{du}{u}, dR(u) = \frac{du}{u^2}`$。

- **Frobenius 轨道同时测试与局部增益 $`G_v`$**：将频率唯一写为 $`z = p^s u`$ ($`1 \le u < p`$)。在 $`A_{\mathrm{inf}}`$ 分式域的平移晶格 $`\Lambda_{v, u} = \{y : \alpha_v y \in T_{u w_v / 2} A_{\mathrm{inf}},\ \beta_v y \in T_{-u w_v / 2} A_{\mathrm{inf}}\}`$ 上，通过商环 $`H_{s, a_s} = A_{\mathrm{inf}}[1/p]/(\xi_s^{a_s})`$ ($`\theta_s = \theta \circ \varphi^s, \xi_s = \varphi^{-s}\xi`$) 依次在前序读数核空间上读取射流层 $`y \mapsto \theta_s(\lambda_s y / \xi_s^j)`$ ($`0 \le j < a_s`$)，取非零输出最小赋值 $`m_{s,j}(u)`$（枢轴 pivot），扣除单标量输入在 $`u, pu, p^2u, \dots`$ 轨道上的自接触重叠的一半：
  ```math
  D_v^0 := \int_{[1,p)} \sum_{s \in \mathbb{Z}} p^{-s} \sum_{0 \le j < a(p^s u)} m_{s,j}(u)\,dR(u), \quad C_p^0(a) := (\log p)\sum_{k \ge 1}\int_0^\infty a(z)a(z/p^k)\,dR(z), \quad G_v := D_v^0 - \frac{1}{2}C_p^0(a) . \qquad (\text{3.5})
  ```
  单槽位（无跨轨道重叠）时，一阶与二阶被积函数关于 $`dR(z)`$ 精确为 $`I_1(z w_v) = \min\{z w_v / 2, c - z w_v / 2\}`$ 与 $`I_2(z w_v) = \min\{z w_v, d, 2c - z w_v\}`$（Lemma 2.4）。
- **半质量稳定性条件（Semistability）**：给每条有理目标线 $`[\alpha_v]`$ 赋质量 $`n_v w_v`$，将 $`a(u)dR(u)`$ 平分给 $`P(u)`$ 的所有伽罗瓦共轭线；要求 $`\mathbb{P}^1(E)`$ 上每条直线承载的总质量 $`\le \frac{1}{2}\bigl(\sum_v n_v w_v + R(a)\bigr)`$。

> **Theorem 2.1 & Theorem 3.3 (`385_spectral_height_P1`, Absolute Spectral Height Inequality)**  
> 固定无穷远幺模度量 $`L \in \mathrm{SL}_2(\mathbb{R})`$，记 $`h_L([x]) = \frac{1}{e}\sum_{\tau:E\hookrightarrow\mathbb{C}}\log\|\tau(x)L\|_2 - \sum_v n_v \min_i \nu_v(x_i)`$。将标记区间划分为常值子区间 $`I`$（阶 $`a_I`$，点 $`P_I`$，比值 $`T_I = \sup I / \inf I`$），令 $`\Gamma_0 = \gamma_{\mathrm{Euler}} + \log(2\pi)`$，$`H(T) = \frac{T\log T - (T-1)\log(T-1)}{T-1}`$，以及显式互作用二次型：
> ```math
> C_P(a) := \frac{1}{2}\sum_I a_I^2 R(I)\bigl(H(T_I) - \Gamma_0\bigr) - \frac{1}{2}\sum_{\{I, J\}} \epsilon_{IJ} a_I a_J \iint_{I \times J} \frac{dB(u)\,dB(u')}{|u - u'|}, \qquad (\text{3.6})
> ```
> ```math
> D_P(a) := \frac{1}{4}\iint_{(0,\infty)^2} \eta(u, u') \frac{a(u)a(u')}{u + u'}\,dB(u)\,dB(u'), \qquad (\text{3.7})
> ```
> （其中 $`\epsilon_{IJ} = +1`$ 当 $`P_I = P_J`$ 否则 $`-1`$；$`\eta(u,u') = -1`$ 当所有复共轭都将 $`P(u)`$ 映为 $`P(u')`$ 否则 $`+1`$）。  
> 1. **稳定情形（Theorem 2.1）**：若数据满足半质量稳定性，则
>    ```math
>    \sum_v n_v \bigl(G_v - w_v h_L(\alpha_v)\bigr) \le \int_0^\infty a(u) h_L(P(u))\,dR(u) + \frac{1}{2}\bigl(C_P(a) + D_P(a)\bigr) . \qquad (\text{3.8})
>    ```
> 2. **无约束权重情形（Theorem 3.3）**：若所有标记点 $`P(u)`$ 均非有理点（$`P(u) \notin \mathbb{P}^1(\mathbb{Q})`$），则移除稳定性条件，对**任意**有限支集权重 $`w_v \ge 0`$ 成立：
>    ```math
>    \sum_v n_v G_v \le \int_0^\infty a(u) h_L(P(u))\,dR(u) + \frac{1}{2}\bigl(C_P(a) + D_P(a)\bigr) + \sum_v n_v w_v \max\bigl\{h_L(\alpha_v), -\tfrac{1}{2}B(a)\bigr\} . \qquad (\text{3.9})
>    ```

### 3.3 消除点次数依赖的对称幂过滤技巧与 Lean 4 形式化源码对照

1. **为什么传统多共轭矩阵会带入 $`\frac{1}{2}\log [E:\mathbb{Q}]`$ 误差，以及如何彻底消去它（`385_spectral_height_P1` §1.4 & §9）**：
   - 在一阶段不等式（如 Lean 源码 `OAI/NumberTheory/Beal/Spectral.lean` 中的 `SpectralInequality`，对应 `385_erdos_mollin_walsh` Theorem 3.5）中，把代数点 $`x \in \mathcal{O}_K^2`$ 的全体伽罗瓦共轭行排成矩阵 $`L`$，使用图度量 $`\Xi(\sigma) = I_2 + T_\sigma^H T_\sigma`$：
     ```lean
     -- OAI/NumberTheory/Beal/Spectral.lean (L59-L125)
     def psi (band : Band) : ℝ :=
       ∫ u in band, min F.w (min (2 * F.c / u - F.w) (F.d / u)) ∂(volume.map exp)
     def theta (band : Band) : ℝ :=
       let q := band.hi / band.lo
       (1 - eulerMascheroniConstant + q / (q - 1) * log q - log (q - 1)) / 2 - log (2 * π * exp 1) / 2
     def Bound : Prop :=
       ∑ᶠ v, v.place.weight * ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
       s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)
     ```
     在 `Cyclic/Global.lean` (L59) 中，直接估计 $`T_\sigma^H T_\sigma`$ 的算子范数会产生一个依赖于纤维/共轭大小 $`|R|`$ 的附加项 $`\max\{0, \log(\frac{n |R|}{2}) + \mathrm{budget}(q)\}`$（对固定次数覆盖如 Beal 的 6 次和 12 次覆盖是常数，但对无界次数点会随 $`\log [E:\mathbb{Q}]`$ 发散）。
   - 在 `385_spectral_height_P1` §9 中，作者将二元行 $`\lambda`$ 补成幺模对 $`(\lambda, \mu)`$，取大偶数次对称幂张量单项式 $`\lambda^i \mu^{n-i}`$（$`0 \le i \le n`$），赋予中心化阶数 $`q_i(u) = n t(u) + a(u)(i - n/2)`$。在商度量正交化下，$`\log\|\lambda\|`$ 的残差对数长度系数为 $`2i - n`$，求和后**均值阶 $`n t(u)`$ 精确抵消**，主项被放大三次方倍 $`\sum_{i=0}^n q_i(2i-n) = a(u) \frac{n(n+1)(n+2)}{6} = a(u) J`$！而与次数相关的低阶对数开销及由 Nyman–Beurling 加法进位函数 $`\lfloor(U+V)u\rfloor - \lfloor U u\rfloor - \lfloor V u\rfloor`$（利用经典 $`\zeta/L`$ 无零点区使其二次型能量 $`o(1)`$）吸收的均值阶成本仅增长为 $`O(n^2)`$，**两边同除以三次方 $`J \asymp n^3`$ 后令 $`n \to \infty`$，所有依赖点次数 $`[E:\mathbb{Q}]`$ 的误差项全部归零**！

2. **案例剖析：如何用谱高度不等式无条件给出 Non-Wieferich 素数下界（`385_erdos_mollin_walsh` §15.7）**：
   - 取 12 次代数覆盖 $`z^6 - z^{-6} = 2 i x`$（即 $`z^6 = i x + \eta, \eta^2 = 1 - x^2`$），其中 $`x = N/D`$。在 $`x=0`$ 上方有 12 个互异的 12 次单位根，能够以几乎全重数捕获中心项 $`N`$ 的所有素因子（更对重数 $`\ge 3`$ 的素因子给出额外增益 $`W_*(N)/N`$）；在 $`x = \pm 1`$ 上方有 2 阶分歧（导数 $`2\eta`$），使得邻项 $`N^2 - D^2`$ 中重数 $`\ge 2`$ 的素因子在一阶射流 $`\partial \eta`$ 中保持局部整性（$`v_p(\partial \eta) \ge r/2 - 1 \ge 0`$），**唯独重数恰好为 $`1`$ 的简单素因子 $`P(N^2 - D^2) = \prod_{p \parallel N^2-D^2} p`$ 产生 $`-\frac{1}{2}\log p`$ 的射流亏损**！
   - 令 $`N = a^r, D = 1`$（$`a \ge 2`$）。此时 $`N = a^r`$ 的所有素因子重数均为 $`r v_p(a) \to \infty`$，谱高度不等式（取频带参数 $`b = \sqrt{3}`$）直接迫使邻项 $`a^{2r}-1`$ 含有指数级庞大的简单素因子乘积：
     ```math
     \log P(a^{2r} - 1) > (0.238 r - 9.84)\log a . \qquad (\text{3.10})
     ```
   - 而**每一个满足 $`p \parallel a^{2r}-1`$ 的奇素数 $`p`$ 必然是底 $`a`$ 的 Non-Wieferich 素数**（因为 $`d = \mathrm{ord}_p(a) \mid \gcd(2r, p-1) \implies p \parallel a^d - 1`$，且 $`\frac{a^{p-1}-1}{a^d-1} \equiv \frac{p-1}{d} \not\equiv 0 \pmod p`$，故 $`p^2 \nmid a^{p-1}-1`$）。按乘法阶 $`\mathrm{ord}_p(a^2)`$ 统计重复出现次数，即得对一切 $`a \ge 2, X \ge 2`$ 一致成立的无条件定理：
     ```math
     M_a(X) := \#\{p \le X\text{ odd prime} : p \nmid a,\ p^2 \nmid a^{p-1}-1\} > 0.119 \frac{\log X}{\log a} - 11 . \qquad (\text{3.11})
     ```

---

## 4. 有效截断 Vojta 高度不等式、有效 $`abc`$ 与合成算术相交理论（Family 383 & 386）

### 4.1 Family 383：有效截断 Vojta 不等式与可计算有效 $`abc`$

阅读 `383_abc.txt`、`383_vojta.txt` 及 Lean 源码 `OAI/NumberTheory/ABC/Effective/{Main,Criterion,OneTarget}.lean` 与 `OAI/NumberTheory/Vojta/Main.lean`，提取核心公式如下：

> **Theorem A (`383_vojta` & `Vojta/Main.lean` L45-L56, Effective Truncated Vojta Inequality)**  
> 设 $`X`$ 为数域 $`K`$ 上光滑真整概形，$`D`$ 为具有几何正规交叉（normal crossings）的约化除子，$`A`$ 为大线丛（big line bundle），$`S`$ 为包含无穷位的有限位集。记 $`d(F) := \frac{\log |\mathrm{Disc} F|}{[F:\mathbb{Q}]}`$ 为归一化对数根判别式，以及**一阶截断计数函数**（每个与边界 $`D`$ 接触的素位**至多计一次**，无论接触重数多高）：
> ```math
> N_S^{(1)}(D, x) := \frac{1}{[F : \mathbb{Q}]} \sum_{\substack{w \nmid S_0 \\ x \bmod w \in \mathcal{D}}} \log \#\kappa(w), \qquad F = K(x) . \qquad (\text{4.1})
> ```
> 给定整数次数上界 $`r \ge 1`$ 与有理容差 $`\varepsilon > 0`$，存在**算法可计算**的真闭子集 $`Z \subsetneq X`$（$`D \subseteq Z`$）与正整数常数 $`C`$，使得对所有 $`x \in (X \setminus Z)(\overline{K})`$ 满足 $`[K(x):K] \le r`$，有：
> ```math
> h_{K_X + D}(x) \le d(F) + N_S^{(1)}(D, x) + \varepsilon h_A(x) + C . \qquad (\text{4.2})
> ```
> 特化到三标记射影直线 $`(\mathbb{P}^1, [0]+[1]+[\infty])`$ 并结合显式维数估计（`383_abc` Theorem A & `ABC/Effective/Main.lean`）：记 $`\mathrm{tow}_0(t) = t, \mathrm{tow}_{j+1}(t) = 2^{\mathrm{tow}_j(t)}`$，对任意实数 $`\varepsilon > 0`$，$`N = 1 + \lceil 1/\varepsilon \rceil`$，一切互素正整数 $`a + b = c`$ 均满足：
> ```math
> c \le \max\Bigl\{\mathrm{tow}_6\bigl(10^{15} N\bigr),\ \mathrm{rad}(abc)^{1+\varepsilon}\Bigr\}, \qquad (\text{4.3})
> ```
> 且当 $`\varepsilon = p/q \in \mathbb{Q}_{>0}`$ 时，存在**原始递归函数**（`primrec_maximizers`, `primrec_optimum`）精确列出全部达到最小乘子 $`K_\varepsilon`$ 的三元组并计算 $`K_\varepsilon^q \in \mathbb{Q}`$！

**证明架构中的两大原创武器**：
1. **高阶 Witt 向量双权重与模拟素数同余探针（Witt Energy & Simulation Primes）**：
   - 将违反 $`abc`$/Vojta 不等式的一个高高度点（在紧致性反证模型或显式截断下）的过剩重数因子 $`G_{x,e}`$ 按基 $`\lceil\exp(H/k)\rceil`$ 展开为小整数数字元组 $`z_* \in \mathbb{Z}^f`$，构造具有不相交行支集的整数探针矩阵 $`S_1, S_2`$（在 `Criterion.lean` 中表述为 `z none` 与 `probe none`），满足局部最小范数和的严格负节省：
     ```math
     \sum_v n_v \min_{1 \le \ell \le b_0} \log \|S_\ell\|_v \le -\zeta T H . \qquad (\text{4.4})
     ```
   - 为了仅凭**单个反例**（而非无穷序列）导出矛盾，在一族“模拟素数（simulation primes）” $`\ell`$ 处用小高度整数元组 $`z_\ell \equiv z_* \pmod{\ell^s}`$（`z_congr : ℓ^s ∣ z none x - z (some ℓ) x`）及小高度同余矩阵复制 $`S_1 - S_2 \pmod{\ell^s}`$。
   - 在任意大的特征素数 $`p`$ 处，利用截断 Witt 向量概形 $`W_s(\mathbb{F}_p)`$ 的两个可加权重——**次数权 $`\mathrm{wt}(\Delta_j) = p^j`$** 与 **能量权 $`\mathrm{en}(\Delta_j) = j p^j`$**（把高次数字多项式代换引起的度数膨胀锁死在第 $`0`$ 槽位 $`\Delta_0`$ 上！），构造权度数 $`\le C_* T p^{s-1}`$ 的多项式解码矩阵 $`G`$，在所有辅助点处消灭探针差并在目标点 $`z_*`$ 处恢复恒等阵 $`G S_1 \equiv I`$（Witt 射流同余阶 $`\rho T p^{s-1}`$）。
2. **ATG 平面四点未知位置检测器（Four-Point Unknown Position Detector，`383_abc` §§1.6, 11–12 & `383_vojta` §1.6）**：
   - 在辅助欧氏平面上放置 **4 个站点**：将目标块 $`S_1`$ 插入 $`m`$ 重张量积的一个未知位置 $`k \in \{1, \dots, m\}`$ 中，但**仅在其中一个站点 $`M`$ 记录位置标签 $`k`$**。利用模拟素数的局部逼近与 Adelic 比较定理，插入 $`S_1`$ 带来的全局几何张量泛函增量被独立于 $`m`$ 的常数 $`O(1)`$ 控制：$`H(X_m) \le m H(U) + O(1)`$。
   - 约化到特征 $`p`$（通过 Lemma 4.3 的剩余域泛函 $`J_p \le H`$）：让另外两个站点共享一个猜测指标 $`j \in \{1, \dots, m\}`$（仅付出**两点距离** $`d_{12}\log m`$ 的电线成本），用解码器 $`G`$ 测试第 $`j`$ 个张量因子。由于 $`j \neq k`$ 的辅助块全被 $`G`$ 消灭、唯独 $`j = k`$ 存活为恒等映射，存活张量中**三个站点同时持有了同一指标 $`j = k`$**！再拷贝到第四个站点形成四点直和，由直和法则获得**四点凸包半周长** $`W(S_4)\log m`$ 的下界增益！精心布置四点几何位置使 $`\bigl(W(S_4) - d_{12} - c_{\text{copy}}\bigr) > 0`$，当 $`m = m_*`$ 足够大时，$`\Omega(\log m_*)`$ 的正增益击穿 $`O(1)`$ 上界，完成反证！

### 4.2 Family 386：$`\mathrm{Spec}\mathbb{Z} \times_{\mathbb{F}_1} \mathrm{Spec}\mathbb{Z}`$ 上的合成算术相交理论

在 `386_elliptic_rh_intersection.txt` 中，为了证明有理椭圆曲线 $`E/\mathbb{Q}`$ 及其任意对称幂 $`\mathrm{Sym}^m E`$ 的黎曼猜想（全体完备 $`L`$-函数零点位于 $`\mathrm{Re} s = \frac{m+1}{2}`$，无条件导出光滑素数幂迹和的根号全消去 $`\sum_{p, j} \frac{\log p}{p^j} a_{p,j}(h - |d - j\log p|)_+ = O_{E,h}(1)`$），OpenAI 建立了一套**合成算术相交理论（Synthetic Arithmetic Intersection Theory）**：
- 在函数域 $`B \times_{\mathbb{F}_q} B`$ 上，Frobenius 图 $`\Phi_i = (F^i y, y)`$ 与 $`\Phi_{i+n}`$ 的相交选出范数比 $`q^n`$ 的素点。向第二种因子投影时，两个图对应于丛求值映射 $`H^0(B, L) \otimes \mathcal{O}_B \to (F^n)^* L \oplus L`$ 的满射失效（核/余核长度）。
- 在 $`\mathbb{Q}`$ 上，保留单个 $`\mathrm{Spec}\mathbb{Z}`$，在带窗算术格范畴 $`\mathrm{Fil}(A)`$ 中用连续对数频率 $`t, t' \in \mathbb{R}`$ 替代离散次数：当 $`t' - t = j \log p`$（即频率比 $`e^{t'}/e^t = p^j`$）时，素数 $`p`$ 处的求值同余扮演“Frobenius 图在 $`p`$ 上方的局部相交”。
- **相交的乘积公式（Theorem 2.34 of `386_elliptic_rh_intersection`）**：对 $`A`$ 的子对象 $`U, V`$ 及每个位 $`v`$ 处的测量窗口 $`I_v`$（长度 $`|I_v|`$），定义**过剩相交长度（Excess Intersection Length）**
  ```math
  \Delta_v(U, V; I_v) := l_{\mathrm{cat}}\bigl(U[I_v] \cap V[I_v]\bigr) - |I_v|\,|U \cap V| = |I_v|\,|U + V| - l_{\mathrm{cat}}\bigl(U[I_v] + V[I_v]\bigr) \ge 0 . \qquad (\text{4.5})
  ```
  则全局高度 $`h(\cdot)`$ 与所有局部过剩相交满足精确的**增广次模不等式**：
  ```math
  h(U \cap V) + h(U + V) + \sum_v n_v \Delta_v(U, V; I_v) \le h(U) + h(V) . \qquad (\text{4.6})
  ```
  且多子对象和的局部挠损失 $`L_v(t) = t\bigl|\sum_i U_i\bigr| - l_{\mathrm{cat}}\bigl(\sum_i U_i[0, t]\bigr)`$ 关于深度 $`t \ge 0`$ 单调非减且凹（Proposition 2.36），满足 $`\sum_v n_v L_v(\infty) \le \sum_i h(U_i) - h(\sum_i U_i) - \sum_i h(U_i \cap C_{i-1})`$。

---

## 5. Dedekind Zeta 函数的扩展黎曼猜想（ERH, Family 384）与 $`p`$-进超越性理论（Family 382）

### 5.1 Family 384：从 Bombieri–Stepanov 点计数到张量重数放大证明 ERH

阅读 `384_erh_dedekind.txt` 及 Lean 源码 `OAI/NumberTheory/ExtendedRiemannHypothesis/{Main,FormalConjectures}.lean`、`Comparison/CriticalLine.lean`：

1. **为什么单行列式（2-leg）止步于 Mertens 上界而证不出 RH**：
   取 $`y_0, \dots, y_M \in [0, H]`$ 构造 Vandermonde 行列式 $`n = \det(y_i^j)_{0 \le i,j \le M}`$（总次数 $`d = \binom{M+1}{2}`$）。在每个素数 $`p \le M`$ 处单独做三角列变换 $`Y^{kp+s} \mapsto Y^s(Y^p - Y)^k`$，Fermat 同余 $`y^p \equiv y \pmod p`$ 给出局部整除 $`v_p(n) \ge \sum_{j=1}^M \lfloor j/p \rfloor`$，除以 $`d`$ 得：
   ```math
   \sum_{p \le M} \frac{1}{d}\sum_{j=1}^M \left\lfloor \frac{j}{p} \right\rfloor \log p \le \frac{\log |n|}{d} \le \log H \implies \sum_{p \le M} \frac{\log p}{p} \le \log M + O(1) . \qquad (\text{5.1})
   ```
   若 $`\zeta_K(s)`$ 在 $`0 < \mathrm{Re} s < 1`$ 内有偏离 $`\mathrm{Re} s = 1/2`$ 的零点，可在对数测度为 $`\log q`$ 的伸缩区间族 $`(X/s)E`$ 上找到持续的素数加权过剩 $`\sum_{p \in (X/s)E} \frac{\log p}{p} \ge \log q + \varepsilon`$。但为了装下 $`M > qX`$ 个不同整数，必须取 $`H = q^{m+A} > M`$（其中 $`m = q^u \asymp X^{1/2-\delta}`$），导致右端 $`\log H = (m + A)\log q`$ 比左端单次命中 $`\log q + \varepsilon`$ 大了 **$`m`$ 倍**！对行列式整体取 $`m`$ 次幂会把分子和次数分母同时乘以 $`m`$，毫无增益。

2. **双素数 Frobenius 解耦与 ATG 虚拟谱代数标签测试（`384_erh_dedekind` §§1.2.2 & 5）**：
   - 模仿 Bombieri 证明有限域曲线 RH 时两次使用特征 $`p`$ Frobenius（一次在有理点处消去，一次利用 $`r`$ 次幂可加性创造 $`r`$ 重零点），OpenAI 在数域 $`K`$ 上**将两次 Frobenius 拆给两个不同的素数**：
     1. 在被计数的变素数 $`p \ge X/m^{5\xi}`$（Frobenius 类 $`h^{-1} \in \mathrm{Gal}(K/\mathbb{Q})`$）处，用 $`h(x)^p \equiv x \pmod{\mathfrak{p}}`$ 产生零点；
     2. 选取一个固定的大**完全分裂辅助素数 $`q`$**（其上方有主素理想 $`(\alpha)`$），取 $`m = q^u`$ 为 $`q`$ 的幂！利用 $`q`$ 处的 Frobenius 影子 $`b^m \equiv b \pmod q`$，构造数字分解原型：
        ```math
        y = q^m(v - b^m) + (qb)^m . \qquad (\text{5.2})
        ```
        模 $`q^{m+1}`$ 观察第一项 $`w = q^m(v - b^m)`$ 只揭示差值 $`c = (v - b) \bmod q`$，完全不泄露自由数字 $`v \in \{0, \dots, q-1\}`$，同时第二项已是完美的 $`m`$ 次幂！
   - 为使展开后的 $`m`$ 个因子在每个变素数 $`p`$ 处都贡献重数而不在 $`\mathbb{F}_q`$ 中泄露自由数字，定义动量紧化空间 $`\mathcal{M}`$ 上的**虚拟谱代数（Virtual Spectral Algebra，Definition 5.1）**与 $`m`$ 级闭谱过滤 $`\mathrm{spec}_1(x) \subseteq \dots \subseteq \mathrm{spec}_m(x) \subseteq \mathcal{M}`$，满足卷积型标签乘积法则 $`\tau(xy, P) \ge \min\bigl\{m, \min_{P=P_1+P_2}(\tau(x,P_1) \oplus \tau(y,P_2))\bigr\}`$。
   - 固定全局几何泛函 $`H`$ 与 $`(\alpha) \mid q`$ 处的诱导剩余域几何张量泛函 $`J`$（满足 $`J(\overline{T}) \le H(T)`$，Lemma 4.3），定义每条输出通道的净过剩谱值：
     ```math
     e(T) := \frac{J(T^+) - H(T) - B_{\mathrm{low}}}{n}, \qquad B_{\mathrm{low}} := (\log q)\sum_i \int (V_i \cdot P - h_{K_i}(P))_+\,d\mu(P) . \qquad (\text{5.3})
     ```
   - **有限比较矛盾（Theorems 5.5 & 5.6，对应 Lean 中 `critical_line_of_comparison`）**：
     - **算术上界（Theorem 5.5 `ArithmeticBound`）**：若零点偏离临界线导致素数和过剩，在重数 $`m`$ 放大下过剩项贡献 $`\ge m^\xi \gg o(\log m)`$，压制一切容许族的净增长，迫使 $`e(T) \le o(1)`$；
     - **几何构造下界（Theorem 5.6 `GainLowerBound`）**：不依赖素数分布，纯用频带几何与 $`A = \lfloor\sqrt{\log m}\rfloor`$ 个额外独立基-$`q`$ 数字，构造出通过标签测试的容许族使得 $`e(T) \ge \frac{\Delta \log q}{100} A - o(A) \to +\infty`$（其中 $`\Delta = \frac{1}{2}\int_2^3 (1+t^2)^{-3/2}dt > 0`$）。两者直接矛盾，无条件证出全体数域 Dedekind $`\zeta_K(s)`$、有限阶 Hecke $`L`$-函数与 Artin $`L`$-函数在 $`0 < \mathrm{Re} s < 1`$ 内的零点（及 Artin 极点）全在 $`\mathrm{Re} s = 1/2`$ 上！

### 5.2 Family 382：弱 $`p`$-进 Schanuel、Leopoldt、Gross–Kuz'min 与 Gross $`p`$-进 $`L`$-函数公式

阅读 `382_leopoldt_gross_kuzmin.txt` 及 Lean 源码 `OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean`：
- **弱 $`p`$-进 Schanuel 定理（Theorem 1.1 & `algebraicIndependent_logarithms`, `logarithmRelationIdeal`）**：固定素数 $`p`$ 与嵌入 $`\iota_p : \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}_p`$，归一化 $`\log_p p = 0`$。对非零代数数 $`\alpha_1, \dots, \alpha_s \in \overline{\mathbb{Q}}^\times`$，其 $`p`$-进对数 $`L_i = \log_p \iota_p(\alpha_i)`$ 在 $`\iota_p(\overline{\mathbb{Q}})`$ 上的全部多项式关系理想**完全由它们的 $`\mathbb{Q}`$-线性关系生成**！若 $`L_1, \dots, L_s`$ 在 $`\mathbb{Q}`$ 上线性无关，则它们在 $`\overline{\mathbb{Q}}`$ 上代数无关，且对总次数 $`\le k`$、整数系数范数 $`\le H`$ 的任意非零整多项式 $`A \in \mathbb{Z}[X_1, \dots, X_s]`$，有显式超越性测度下界（`logarithmMeasure` L30-L37）：
  ```math
  -\log_2 \bigl\|A(L_1, \dots, L_s)\bigr\|_p \le 2^{(\log_2 H)^C} . \qquad (\text{5.4})
  ```
- **ATG 在证明中的角色**：假设存在非平凡多项式关系，则在复平面与 $`p`$-进位之间构造一个近似从输入向输出拷贝比特串并同时在中间节点记录比特的矩阵乘积网络（等边三角形共享比特代价 $`\frac{3}{2}`$），假想的 $`p`$-进对数多项式关系将充当“快速压缩捷径”，让部分比特绕过中间节点直接沿底边线段（代价 $`1`$）传输，从而违反 `382_atg` Theorem 1.1 的双误差平面谱下界！
- **三大数论推论**：
  1. **Leopoldt 猜想（Theorem 1.2(i) & `leopoldt`）**：任意数域 $`F`$（符号 $`(r_1, r_2)`$）与任意素数 $`p`$ 的 $`p`$-进单位调节子映射 $`\mathcal{O}_F^\times \otimes_{\mathbb{Z}} \mathbb{Q}_p \to \prod_{v \mid p} F_v`$ 单射，秩精确为 $`r_1 + r_2 - 1`$；
  2. **Gross–Kuz'min 猜想（Theorem 1.2(ii) & `grossKuzmin_localNormLog`）**：$`p`$-单位局部范数对数映射 $`\mathcal{O}_F[1/p]^\times \otimes_{\mathbb{Z}} \mathbb{Q}_p \to \mathbb{Q}_p^{S_p(F)}`$ 的像精确为和零超平面 $`\sum_{v \mid p} x_v = 0`$（秩 $`|S_p(F)| - 1`$）；
  3. **Gross 的 $`p`$-进 $`L`$-函数零点阶与首项猜想（§1.3.2 Corollary 13.4）**：对全实域 $`F`$ 上的全奇 Artin 表示 $`\rho`$，有 $`\mathrm{ord}_{s=0} L_p(\rho \otimes \omega, s) = \sum_{v \mid p} \dim \rho^{G_{F_v}}`$，且首项由 Gross $`p`$-进调节子给出。

---

## 6. 核心攻坚评估：这套工具能否打破正则素数的“孤立命中障碍”？

现在我们将上述全部新武器对准 `正则素数研究进度.md` 中定位的核心死结——**孤立命中障碍（Single-Hit Obstruction）**，进行严谨的尺度匹配诊断与新攻击路线设计。

### 6.1 孤立命中障碍的双重精确数学刻画

设 $`A_n := |\mathrm{num}(B_{2n}/(2n))|`$（先约分），奇素数 $`p = 2m_p + 1`$ 的不规则指数为 $`i(p) := \#\{1 \le a < m_p : p \mid A_a\}`$。Kummer 判据指出 $`p`$ 正则 $`\iff i(p) = 0 \iff p \nmid h_p^-`$。目前两条主攻路线卡在同一个本质障碍的两面上：

1. **分圆轨道嵌入侧（进度笔记 §§5–6, 10–13）**：
   对特征阶 $`d \mid p-1`$（$`(p-1)/d`$ 为奇数），$`p`$ 在 $`K_d = \mathbb{Q}(\zeta_d)`$ 中完全分裂为 $`\varphi(d)`$ 个素理想 $`\mathfrak{p}_a`$，广义伯努利数 $`b = B_{1,\chi_d}`$ 满足精确范数等式 $`|N_{K_d/\mathbb{Q}}(b)| = p^{\varphi(d)/2} \pi^{-\varphi(d)} \prod_{a \in A_d} |L(1,\chi_d^a)|^2`$（$`d=p-1`$ 乘以单极点修正因子 $`p`$）。当命中次数 $`r \ge h := \varphi(d)/2`$ 时，$`p^{-h}|N(b)| \in \mathbb{Z}_{\ge 1}`$ 迫使 $`\sum_{a \in A_d}\log|L(1,\chi_d^a)|`$ 落入固定离散集，已由短欧拉积无原子分布排除（对 $`d=4,6`$，$`h=1`$，故已排除全部命中）。但当 $`d \ge 8`$（尤其是占候选指标 $`2\mathcal{A} \approx 74.79\%`$ 的最大阶 $`d = p-1`$）时，**一次孤立命中（$`r=1`$）**仅提供 $`\log p`$ 的局部整除，而无穷远预算高达 $`\frac{\varphi(d)}{2}\log p`$。进度笔记 §13 更严格构造了**复嵌入稠密性反例**：在 $`\mathbb{C}^{\varphi(d)/2}`$ 的任意目标向量邻域 $`O_{K_d}(p^{1/\varphi(d)-1/2})`$ 内都存在恰好只在一个 $`\mathfrak{p}_1 \mid p`$ 处赋值为 $`1`$ 的模型代数整数 $`b' \in \mathcal{O}_{K_d}`$。
2. **跨指标素因子平均侧（进度笔记 §§15, 17, 20）**：
   对 $`M \ge y`$，有精确恒等式：
   ```math
   \frac{1}{M}\sum_{n \le M} \omega_y(A_n) = \bigl(1 + O(y/M)\bigr)\sum_{3 \le p \le y}\frac{2 i(p)}{p-1}, \qquad \omega_y(A_n) := \#\{3 \le p \le y : p \mid A_n\} . \qquad (\text{6.1})
   ```
   只要对 $`M = \lceil y \log y \rceil`$ 证出左端除以 $`\log\log y`$ 的下极限严格小于 $`2`$，即可推出 $`\sum_{p\text{ regular}} 1/p = \infty`$。然而进度笔记 §§17, 20 构造了伪整数序列 $`T_n = \prod_{p \ge 11,\ p-1 \mid 2(n+2)} p`$ 与 $`V_n = \prod_{p,\ 2n \equiv k_p \pmod{p-1}} p`$：它们满足 Kummer 周期性、最大特征阶、避开任意有限条线性关系且具有比真实伯努利数（$`\log A_n \sim 2n\log n`$）小得多的高度（$`\log V_n = O(n)`$），却使每个大素数都恰好发生 $`1`$ 次孤立命中，使 (6.1) 精确卡在阈值 $`2\log\log y`$！

**核心推论**：任何仅把 $`B_{1,\chi_d}`$ 或 $`A_n`$ 当作**孤立标量**并只使用其无穷远大小与 Kummer 周期性的方法，在数学逻辑上绝无可能跨过孤立命中障碍。

---

### 6.2 现成定理“黑盒直套”的推进效应与结构盲区诊断

我们先严格诊断直接套用 Family 382–385 的现成定理作为黑盒能得到什么、以及为何在黑盒层面撞墙：

#### (1) 黑盒注入无条件 ERH（Family 384）：大幅强化现有解析框架，但仍差孤立命中尺度
- **立即可得的无条件升级**：
  1. **消除短欧拉积例外集**：结合 Family 384 的无条件 Dirichlet GRH，Granville–Soundararajan (2003) 引理 2.1 对**每一个**素数 $`p`$ 和**每一个**模 $`p`$ 本原奇特征 $`\chi`$ 无例外成立：$`\log|L(1,\chi)| = -\sum_{\ell \le (\log p)^2}\mathrm{Re}\log(1 - \chi(\ell)\ell^{-1}) + O(1/\log\log p)`$。这彻底消除了进度笔记 §§3, 6, 12, 14 中大小为 $`O(X^{1/2})`$ 的例外特征集。
  2. **将“过半轨道排除定理”从固定阶 $`d`$ 推进到随 $`X`$ 增长的阶 $`d(X)`$**：结合 Dedekind $`\zeta_L`$ 的无条件 ERH，分圆 Kummer 扩张 $`L/K_d`$ 上的有效 Chebotarev 素理想计数误差从 Siegel–Walfisz 的 $`X e^{-c_d\sqrt{\log X}}`$ 跃升为 $`O\bigl(X^{1/2}(\log X)\log|\mathrm{Disc} L|\bigr)`$，允许同时把特征阶 $`d`$ 和短截断素数上限 $`Y`$ 随 $`X`$ 推高至对数级 $`d \le c\frac{\log X}{\log\log X}`$。
- **为何黑盒 ERH 仍不能消除孤立命中**：当 $`\varphi(d) \ge 4`$ 时，单次命中对应的范数离散网格间距为 $`p^{1 - \varphi(d)/2} \le p^{-1}`$，远远小于 GRH 短欧拉积截断误差 $`O(1/\log\log p)`$（甚至对最大阶 $`d=p-1`$ 网格间距是 $`p^{1 - (p-1)/4}`$，任何仅观测复值 $`L(1,\chi)`$ 的解析逼近都无法触及第 13 节的复稠密性屏障）。

#### (2) 黑盒直套有效 $`abc`$ / 截断 Vojta（Family 383）或二层谱高度不等式（Family 385）：出现“方向反转”与局部归一化稀释
1. **与 Non-Wieferich 素数（§3.3）的致命对偶方向反转**：
   - 在 `385_erdos_mollin_walsh` §15.7 中，辅助数 $`a^{2r}-1`$ 的**一阶简单素因子（$`p \parallel a^{2r}-1`$）自动是好素数（Non-Wieferich 素数，$`p^2 \nmid a^{p-1}-1`$）**，而二阶及以上因子才可能是坏素数；谱高度不等式压制了 powerful 部分，迫使简单素因子乘积 $`P(a^{2r}-1)`$ 很大，从而直接产出好素数！
   - 但在伯努利数分子 $`A_n`$ 中，**一阶简单素因子（$`p \parallel A_n`$）本身就已经是坏素数（不规则素数，$`p \mid A_n`$）**！对与 $`A_n`$ 相关的加法关系套用有效 $`abc`$ 或二层谱高度不等式，压制的是高次幂因子 $`p^2 \mid A_n`$（这可用于强化进度笔记 §§30–38 中“无高阶整除分支”及“$`A_n`$ 存在远超 $`\sqrt{n\log n}`$ 甚至更高阶的大不规则素因子”），给出的是 $`\log \mathrm{rad}(A_n)`$ 的**下界**而非 $`\omega_y(A_n)`$ 的**上界**！
2. **直接把单点 $`P = [B_{1,\chi_d} : 1] \in \mathbb{P}^1(K_d)`$ 代入绝对谱高度不等式（Theorem 3.3）的定量核算**：
   - 虽然 Theorem 3.3 完全消除了依赖次数 $`[K_d:\mathbb{Q}] = \varphi(d)`$ 的附加误差项，但其两端的高度和局部增益都是按局部次数权重 $`n_v = \frac{[K_{d,v}:\mathbb{Q}_p]}{[K_d:\mathbb{Q}]} = \frac{1}{\varphi(d)}`$（$`p`$ 完全分裂）归一化的！
   - 若 $`B_{1,\chi_d}`$ 仅在单个素理想 $`v_0 \mid p`$ 处发生一阶孤立命中（$`c_{v_0} = \log p, d_{v_0} = 0`$）：二层定理（Theorem 1.1）因 $`d_{v_0}=0`$ 增益为零；即便取一阶测试 $`a(u)=1`$，左端局部项 $`n_{v_0} G_{v_0} \ll \frac{\log p}{\varphi(d)}`$，而右端归一化高度 $`h([B_{1,\chi_d}:1]) = \frac{1}{2}\log p + O(\log\log p)`$。当 $`\varphi(d) > 2`$ 时，$`\frac{O(1)}{\varphi(d)}\log p \le \frac{1}{2}\log p`$ 恒成立，不产生矛盾。

---

### 6.3 破局之道：将 ATG 与合成算术相交深度改造用于正则素数的三条新路线

上述诊断揭示了最核心的指导原则：**必须构造多站点张量或带窗格相交系统，同时调用真实伯努利数超越第 13/17/20 节一切伪模型的三大深层代数刚性**——(i) Fermat 商的一阶 Witt 射流表示；(ii) 除以 $`(2n)!`$ 后的偶点 Zeta 秩 1 指数级数与 Euler 二次卷积方程；(iii) 移动区间乘积 $`\prod B_{2j}`$ 的局部极点-零点配对。由此导出三条精确的迁移与改造路线：

---

#### 路线一：一阶算术射流表示 $`\partial_p(a)`$ 与加权截断根的对数量级对齐（连接进度笔记 §9, §15 与 Family 384/385）

**第一步：将进度笔记 §9 的 Fermat 商多项式 $`F_{p,g}(T)`$ 识别为特征 $`0`$ 固定整数在 Fontaine/Witt 二层空间中的一阶算术射流！**
- 取任意**固定的特征 $`0`$ 正整数 $`a \in \mathbb{Z}_{\ge 1}`$**（完全不依赖素数 $`p`$！）。在任意不整除 $`a`$ 的奇素数 $`p`$ 处，考察二阶 Witt 环 $`W_2(\mathbb{F}_p) \cong \mathbb{Z}/p^2\mathbb{Z}`$（或 `385_spectral_height_P1` §2.1 的 $`H_{0,2} = A_{\mathrm{inf}}[1/p]/(\xi^2)`$）：$`a`$ 的代数提升就是整数 $`a`$，而 $`a \bmod p`$ 的乘法 Teichmüller 提升 $`[a]_p \equiv a^p \pmod{p^2}`$。因此，`385_spectral_height_P1` 定义的一阶射流算子 (3.1) 作用在普通整数 $`a`$ 上**同时在所有素数 $`p \nmid a`$ 处自动生成模 $`p`$ 的 Fermat 商 $`q_p(a) = \frac{a^{p-1}-1}{p} \bmod p`$**：
  ```math
  \partial_p(a) := \frac{a - [a]_p}{p} \equiv \frac{a - a^p}{p} = -a \, q_p(a) \pmod p . \qquad (\text{6.2})
  ```
- 对任意奇素数 $`p \ge 5`$ 和任意合法偶指标 $`2 \le 2k \le p-3`$，由于 $`\sum_{a=1}^{p-1} [a]_p^{2k} \equiv 0 \pmod{p^2}`$，将 $`a^{2k} = ([a]_p + p\,\partial_p(a))^{2k}`$ 展开至模 $`p^2`$ 并与 Faulhaber 公式 $`\sum_{a=1}^{p-1} a^{2k} \equiv p B_{2k} \pmod{p^2}`$ 比较（注意到 $`a = p`$ 项满足 $`p^{2k} - [0]^{2k} \equiv 0 \pmod{p^2}`$，故可无损并入完整周期 $`[1, p]`$！），两边除以 $`2k \cdot p`$ 得到**一阶算术射流幂矩恒等式**：
  ```math
  \sum_{a=1}^{p} a^{2k-1}\,\partial_p(a) \equiv \frac{B_{2k}}{2k} \pmod p \qquad (\forall\, 2 \le 2k \le p-3) ! \qquad (\text{6.3})
  ```
  更美妙的是：每平移一个周期 $`p`$，$`\partial_p(a + mp) \equiv \partial_p(a) + m \pmod p`$，而 $`\sum_{a=1}^p a^{2k-1} \equiv 0 \pmod p`$，因此**在任意完整周期块 $`\{mp+1, \dots, (m+1)p\}`$ 上求和，(6.3) 均严格不变地给出 $`\frac{B_{2k}}{2k} \bmod p`$**，且由于 $`[a]_p^{2k}`$ 以 $`p-1`$ 为周期，除以 $`2k`$ 后的射流项在**整个 Kummer 算术级数 $`k \equiv k_0 \pmod{\frac{p-1}{2}}`$**（$`p \nmid 2k`$）上同步模 $`p`$ 退化！

**第二步：加权截断根变换——将目标阈值从 $`\log\log y`$ 提升至与 Vandermonde 归一化高度同量级的 $`\Theta(\log M)`$！**
- 在进度笔记 §15 的 (6.1) 中，未加权的 $`\omega_y(A_n)`$ 目标和是 $`2\log\log y`$，与多变量行列式/张量的对数高度 $`\log M`$ 相差一个指数级，难以直接对消。
- 改取**截至 $`y`$ 的加权截断对数根** $`R_y(A_n) := \sum_{3 \le p \le y,\ p \mid A_n} \log p`$。对 $`M \ge y`$ 交换有限和，完全平行地得到精确恒等式：
  ```math
  \frac{1}{M}\sum_{n \le M} R_y(A_n) = \bigl(1 + O(y/M)\bigr)\sum_{3 \le p \le y} \frac{2 i(p) \log p}{p-1} . \qquad (\text{6.4})
  ```
  由 Mertens 第一定理 $`\sum_{3 \le p \le y} \frac{\log p}{p-1} = \log y + O(1)`$：
  - 若仅有有限多个正则素数（即充分大的 $`p`$ 均有 $`i(p) \ge 1`$，哪怕**全都是 $`i(p)=1`$ 的孤立命中**），右端也必须 $`\ge (2 - o(1))\log y`$！（泊松启发式 $`\mathbb{E}[i(p)] = 1/2`$ 预测真值为 $`1 \cdot \log y + O(1)`$）。
  - 取 $`M = \lceil y \log y \rceil`$，则 $`\log y = (1 - o(1))\log M`$——**这与 Family 384 式 (5.1) 中 $`(M+1)\times(M+1)`$ Vandermonde 行列式的归一化高度预算 $`\log M`$ 精确处于同一量级 $`\Theta(\log M)`$**！
  - 此外，若在一个 $`A \times M`$（$`A \asymp 2M`$）的双边射流探针结构中，左端由 $`\lfloor A/p \rfloor`$ 个周期块和约束、右端由 $`\frac{2M}{p}i(p)`$ 个不规则幂次列约束，其耦合秩亏损饱和于
    ```math
    \min\left(\left\lfloor\frac{2M}{p}\right\rfloor,\ \frac{2M}{p}i(p)\right) = \frac{2M}{p}\min\bigl(1, i(p)\bigr) = \frac{2M}{p}\mathbf{1}_{i(p) \ge 1}, \qquad (\text{6.5})
    ```
    自动实现了**“每个不规则素数恰好计权一次”的 Vojta 式截断**（启发式均值从 $`1/2`$ 进一步降至 $`1 - e^{-1/2} \approx 0.3935 < 1`$）！
- **精确技术缺口定位（下一步攻坚核心）**：
  在一阶模 $`p`$ Fermat 同余（如 Family 384 的 Vandermonde 矩阵）中，$`a^p \equiv a \pmod p`$ 在全部 $`M`$ 行与 $`\frac{M}{p}`$ 列上成立，给出 $`\asymp \frac{M^2}{2p}\log p`$ 的总赋值（除以 $`d \asymp M^2`$ 后得 $`\frac{\log p}{p}`$）；而在二阶模 $`p^2`$ 射流恒等式 (6.3) 中，退化仅发生在 $`\frac{M}{p}`$ 个周期块和与 $`\frac{2M}{p}`$ 个不规则列的交叉处，秩亏损为 $`\asymp \frac{M}{p}`$ 而非 $`\frac{M^2}{p}`$，相比 $`a^{2k}`$ 的朴素高度 $`M^2 \log M`$ 恰好少了一个维度因子 $`M`$（这正是为何 `385_erdos_mollin_walsh` §15.7 对同属二阶射流的 Non-Wieferich 素数必须用指数中心 $`N = a^r`$ 压缩高度，从而目前只得到 $`\Omega(\log X)`$ 个而非正密度）。要跨过这一个因子 $`M`$，必须结合**路线二**消去阶乘/幂次高度，或模仿 **Family 384 的辅助素数 $`q`$ 张量重数放大机制**在每个 $`p \le y`$ 处放大射流触发重数！

---

#### 路线二：偶点 Zeta 秩 1 指数级数 + Euler 二次卷积张量的 ATG 双误差界（彻底击碎第 17/20 节伪模型）

第 17 节与第 20 节的伪模型 $`T_n, V_n`$ 虽然模仿了 Kummer 周期性与单次命中，但完全不满足真实伯努利数的**全局双线性/多线性微分代数恒等式**（Euler 卷积 $`\sum_{j=1}^{n-1}\binom{2n}{2j}B_{2j}B_{2n-2j} = -(2n+1)B_{2n}`$ 及其高阶多指标推广）与**偶点黎曼 Zeta 展开**！

考察平面等边三角形 $`S = \{x_1, x_2, x_3\} \subset \mathbb{R}^2`$（$`W(S) = \frac{3}{2}`$）上的三指标数组，其无阶乘核由偶点 Zeta 公式给出（$`i, j, k \ge n_0`$）：
```math
\mathcal{Z}_{i, j, k} := \frac{(-1)^{i+j+k-1} B_{2(i+j+k)}}{2\,(2i+2j+2k)!} = \sum_{m=1}^\infty (2\pi m)^{-2i} \otimes (2\pi m)^{-2j} \otimes (2\pi m)^{-2k} . \qquad (\text{6.6})
```
请审视 (6.6) 在 **ATG 双误差界（`382_atg` Theorem 1.1）与带分母 Newton 切割不等式（`385_simultaneous_adelic_atg` Theorem 2.11）** 下的惊人几何性质：
1. **无穷远处（Archimedean 侧）的极端谱压缩**：右端每一项 $`v_m \otimes v_m \otimes v_m`$（其中 $`(v_m)_i = (2\pi m)^{-2i}`$）都是**纯秩 1 简单张量（谱代价 $`H = 0`$！）**，且随 $`m`$ 以 $`m^{-6 n_0}`$ 超高速衰减！截断前 $`R`$ 项的和 $`Z_R = \sum_{m=1}^R v_m^{\otimes 3}`$ 在三角形 $`S`$ 上的全局平面谱泛函至多仅为
   ```math
   H(Z_R) \le W(S)\log R = \frac{3}{2}\log R \qquad (\text{远小于维度上界 }\frac{3}{2}\log M\text{!}), \qquad (\text{6.7})
   ```
   同时尾项 $`L_R = \sum_{m > R} v_m^{\otimes 3}`$ 的相对欧氏范数误差指数级趋于零！
2. **有理插值核消去阶乘膨胀（从 Bachmann 2-leg 矩阵到 3-leg 张量网络）**：
   - 在进度笔记 §4 与 §21 续中，Bachmann 构造 $`B_{p-3}`$ 采样矩阵的本质，正是用有理分式插值核清去小线性分母（代价仅 $`O(m^2)`$，彻底消掉了 $`(2m)!`$ 中的 $`\log m`$ 因子！），同时在每个 $`p \mid B_{p-3}`$ 的素数处引发大规模模 $`p`$ 秩坍缩，无条件证出非 Wolstenholme 素数下密度 $`> 0.1544`$（本地加强候选 $`> 0.2327`$）。
   - 进度笔记 §25 指出：“单独处理 $`p-5`$ 时，三阶矩阵的高度成本还超过目前能证明的强制赋值”。利用 **ATG 3-leg 放置张量与 `385_spectral_height_P1` Theorem 8.4（过滤射流体积比较不等式 Volume comparison for filtered jets）**，可以在不把高阶极点硬压进单个 2-leg 行列式的前提下，直接在多个频率频带上对过滤行做中性代换（Neutral substitution），**这一工具可直接迁移用于攻克高阶末端指标族 $`B_{p-5}, B_{p-7}, \dots, B_{p-2r-1}`$ 的联合正下密度**！
3. **加法 Hankel 结构与 Kummer 乘法周期的谱冲突**：
   若使用两个乘数底 $`c_1, c_2`$ 构造无分母整平滑伯努利序列 $`\widetilde{B}_n = (c_1^{2n}-1)(c_2^{2n}-1)\frac{B_{2n}}{2n} \in \mathbb{Z}`$，则三指标加法张量 $`T_{i,j,k} = \widetilde{B}_{i+j+k}`$ 在模奇素数 $`p`$（设维度 $`M \ge m_p = \frac{p-1}{2}`$）下成为周期为 $`m_p`$ 的循环三线性形式（因 $`\gcd(p, m_p)=1`$，其模 $`p`$ 对角化基恰由素域 $`\mathbb{F}_p`$ 中的 $`m_p`$ 次单位根给出，展开系数为 $`\widetilde{B}_n \bmod p`$ 的离散 Fourier 变换，即平滑化的 Fermat 商；对偶地，在群环卷积下其特征值直接就是 $`\widetilde{B}_n \bmod p`$，每次不规则命中 $`p \mid A_a`$ 精确消灭一个本征通道）。如何将 (6.6) 的无阶乘低谱秩解析核与 $`\widetilde{B}_{i+j+k}`$ 的模 $`p`$ 周期坍缩通过有理分式差商（消去三项式耦合因子 $`\frac{(2i+2j+2k)!}{(2i)!(2j)!(2k)!}`$）嫁接在同一个 ATG 张量上，是打破孤立命中障碍最具潜力的代数构造方向。

---

#### 路线三：合成算术相交理论 $`\mathrm{Fil}(A)`$ 与移动区间分母 $`r_k`$ / 分圆单位导数的局部挠损失界（连接进度笔记 §26 与 Family 386/382）

1. **移动区间正则素数商的几何化（进度笔记 §§26, 28）**：
   进度笔记已在 Lean 中无条件证明：对不交二倍区间 $`I_k = (2^k+3, 2^{k+1}+3]`$，有理数
   ```math
   r_k := \bigl((2^k+3)!\bigr)^3 \prod_{j=1}^{2^k+1} B_{2j} \in \mathbb{Q} \qquad (\text{6.8})
   ```
   的既约分母精确等于 $`I_k`$ 内全体正则素数的乘积 $`\prod_{p \in I_k,\ p\text{ regular}} p`$！若正则素数仅有有限多个，则对一切充分大的 $`k`$，$`I_k`$ 内**每一个**素数 $`p`$ 都必须在某个 $`1 \le a_p < \frac{p-1}{2}`$ 处发生命中 $`p \mid B_{2a_p}`$，以抵消 $`2j = p-1`$ 处的 von Staudt–Clausen 极点 $`p^{-1}`$。
   - 如我们在第 2 节所分析，在**标量乘积**中，位于指标 $`a_p`$ 处的零点 $`p`$ 与位于指标 $`m_p`$ 处的极点 $`p^{-1}`$ 相乘即无痕抵消；但在 **ATG 分块放置张量**中，若将带单位参考通道的局部块 $`M_1 = \mathrm{diag}(1, p)`$ 与 $`M_2 = \mathrm{diag}(1, p^{-1})`$ 放置在平面的不同站点对上，清去极点分母后的整张量 $`\widetilde{T} = p(M_1 \otimes M_2)`$ 在 $`p`$ 处**依然保留严格的局部谱损失** $`H(\widetilde{T}) - P_\lambda(\widetilde{T}) = 2\log\frac{2}{1+p^{-\lambda}} > 0`$（空间分离的矩阵零点与极点不可抵消！）。
2. **嵌入 Family 386 的带窗格范畴 $`\mathrm{Fil}(A)`$ 与相交乘积公式（Theorem 2.34）**：
   - 利用分圆单位 $`c_b = \frac{\zeta_p^b - \zeta_p^{-b}}{\zeta_p - \zeta_p^{-1}}`$ 的 Coleman 幂级数对数导数连接实分圆单位与偶指标伯努利数：
     ```math
     \left.\left(u\frac{d}{du}\right)^{2k} \log \frac{e^{bu/2} - e^{-bu/2}}{e^{u/2} - e^{-u/2}}\right|_{u=0} = (b^{2k} - 1)\frac{B_{2k}}{2k} . \qquad (\text{6.9})
     ```
   - 在 Family 386 的范畴 $`\mathrm{Fil}(A)`$ 中，这启发我们构造两个全局有限高度子对象 $`U, V \subseteq A`$：$`U`$ 由特征 $`0`$ 截断指数差商包络生成（控制全局高度 $`h(U)`$），$`V`$ 由对数频率平移 $`t' - t = \log p`$ 触发的 Kummer/Teichmüller 周期核生成，使得泛型交 $`U \cap V = 0`$（$`h(U \cap V) = 0`$），而在每个不规则素数 $`p \in (X, 2X]`$ 处的窗口 $`I_p`$ 上，每一次孤立命中 $`p \mid \frac{B_{2k}}{2k}`$ 都贡献局部过剩相交长度 $`\Delta_p(U, V; I_p) \ge \log p`$。
   - 由 **Theorem 2.34（相交乘积公式 (4.6)）**：
     ```math
     \sum_{X < p \le 2X} \Delta_p(U, V; I_p) \le h(U) + h(V) - h(U + V) . \qquad (\text{6.10})
     ```
     一旦能使右端的全局高度亏损 $`h(U) + h(V) - h(U + V)`$ 严格低于 $`(1 - \delta)\sum_{X < p \le 2X}\log p \sim (1-\delta)X`$，则必有至少 $`\delta \frac{X}{\log X}`$ 个素数满足 $`\Delta_p = 0`$（即 $`i(p) = 0`$），从而一举证出正则素数具有正下密度！

---

### 6.4 综合评估总结表（行动路线优先级）

| 迁移方向 / 工具组合 | 目标问题 | 可行性与当前逻辑距离评估 | 建议优先级 |
| :--- | :--- | :--- | :--- |
| **1. Family 384 (无条件 ERH/GRH)** + 现有短欧拉积与有效 Chebotarev 框架 | 消除进度笔记 §§3, 6, 12, 14 的 $`Q^{1/2}`$ 例外特征集，将“过半轨道排除”从固定特征阶 $`d`$ 扩张到增长阶 $`d \le c \frac{\log X}{\log\log X}`$ | **立即可行（100% 严密闭环）**：无需额外猜想，直接把无条件 ERH/GRH 代入 Granville–Soundararajan 引理 2.1 与 Lagarias–Odlyzko 有效 Chebotarev 定理即可写出完整证明；虽未消除单次孤立命中，但极大压缩了剩余候选特征阶空间。 | **最高（立即可落地）** |
| **2. Family 385 (`SpectralInequality` / Filtered Jets Theorem 8.4)** + Bachmann 有理差商核 | 攻克高阶末端指标族 $`B_{p-5}, B_{p-7}, \dots, B_{p-2r-1}`$ 的联合通过正下密度（突破进度笔记 §25 三阶矩阵的高度瓶颈） | **高可行性（短期突破点）**：末端指标具有固定有理分式调和核（无未知位置障碍），ATG 过滤射流体积比较与中性代换专门用于在多频带上降低辅助行无穷远高度成本。 | **高（短期专项攻关）** |
| **3. 路线一 + 路线二**：一阶射流恒等式 $`\sum_{a=1}^p a^{2k-1}\partial_p(a) \equiv \frac{B_{2k}}{2k} \pmod p`$ + 加权截断根 $`\frac{1}{M}\sum R_y(A_n)`$ + Zeta 秩 1 级数/ATG 放大 | 证明 $`\liminf \frac{1}{M\log y}\sum_{n\le M} R_y(A_n) < 2`$，从而彻底打破孤立命中障碍，解决**正则素数无穷多**（乃至正对数下密度） | **核心决战方向（中高难度，直击命门）**：已将目标阈值从 $`\log\log y`$ 精确对齐到 Vandermonde 归一化高度量级 $`\log M`$，并找到特征 $`0`$ 整数到 Fermat 商多项式的典范射流桥梁；剩余唯一核心难题是跨过二阶射流与幂次高度之间的一个维度因子 $`M`$（需结合有理差商消阶乘核或辅助素数 $`q`$ 的 ATG 重数放大）。 | **最高（核心理论攻坚）** |
| **4. 路线三**：Family 386 合成算术相交乘积公式 (Theorem 2.34) + Coleman 对数导数 / 移动区间商 $`r_k`$ | 构造 $`\mathrm{Fil}(A)`$ 中泛型不交的解析包络与 Kummer 周期子对象对 $`(U, V)`$，直接上界控制 $`\sum_p \mathbf{1}_{i(p)\ge 1}\log p`$ | **高潜力中长期路线**：完美契合 Vojta 式“每素数计权一次”的过剩相交长度 $`\Delta_p`$，需将 `386_elliptic_rh_intersection` 第 2–4 章的带窗格范畴显式实例化到分圆对数导数级数上。 | **中高（结构性探索）** |
