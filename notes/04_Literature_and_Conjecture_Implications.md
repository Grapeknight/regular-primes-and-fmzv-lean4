# 04. 正则素数前沿文献全景综述与重大新定理（ERH / abc-Vojta / p-adic Schanuel）条件蕴含链深度检验报告

> **撰写日期**：2026-12-22  
> **研究范围**：2024–2026 年国际数论界关于正则素数（Regular Primes）、部分正则性（Partial Regularity）、非 Wolstenholme / 非 Wieferich 素数（Matsusaka–Bachmann 行列式法）、伯努利数分子素因子、Iwasawa 不变量与 Vandiver 猜想的最新文献源码剖析；以及基于 2026 年末 `lsernau/grh-lean` 与 `openai/math` 发布的 **ERH**、**统一数域/有效 `abc` 与截断 Vojta 不等式**、**`p-adic Schanuel`（含 Leopoldt 与 Gross–Kuz'min 定理）** 的严格逻辑蕴含链检验。  
> **本地核验源码归档**：`references\arxiv_papers\` 与 `references\openai_docs\`。

---

## 执行摘要与核心定论全景表（Executive Summary）

### 核心逻辑裁决（100% 严谨防伪结论）

1. **2026 年末三大无条件里程碑突破**：
   - **非 Wolstenholme 与非 Wieferich 素数无穷性已被无条件初等攻克**：Toshiki Matsusaka（2026 年 11 月，`arXiv:2611.36287`）首创有限重 zeta 值（FMZV）双项矩有理矩阵行列式法，无条件证明 $`Z_{\mathcal{A}}(3)`$ 与 $`Z_{\mathcal{A}}(5)`$ 至少有一个非零；随后 **Henrik Bachmann（2026 年 12 月，`arXiv:2612.09531`，附 Lean 4 形式化 `NonWolstenholmeWieferichLean`）** 精炼出部分分式外积矩阵与局部秩亏比较机制，**首次无条件证明存在无穷多非 Wolstenholme 素数（$`p \nmid \mathrm{num}(B_{p-3})`$）与无穷多非 Wieferich 素数（$`2^{p-1} \not\equiv 1 \pmod{p^2}`$）**，从而使 Silverman (1988) 著名的条件定理升级为无条件定理。
   - **小指标端“部分正则素数”密度为 $`1`$**：Evan Chen、Ken Ono 等（Axiom Math，2026 年 2 月，`arXiv:2602.05090`，附 Lean 4.26.0 形式化）无条件证明：对任意 $`\alpha > 1/2`$，**密度为 $`1`$ 的素数 $`p`$ 在区间 $`2 \le 2k \le \lfloor \sqrt{p}/(\log p)^\alpha \rfloor`$ 内满足 $`p \nmid \mathrm{num}(B_{2k})`$**，并由 Leopoldt 反射定理导出同范围内的密度 $`1`$ 部分 Vandiver 定理与 Kubota–Leopoldt $`p`$-进 $`L`$-函数在 $`\mathbb{Z}_p`$ 上的无零点单位性。
   - **大比例指标端类群特征块消失密度为 $`1`$**：Xuejun Guo 与 Zhengyu Tao（2026 年 9 月，`arXiv:2609.13932`）利用广义伯努利数范数整性与随机 Euler 乘积的无原子（atomless）极限分布，无条件证明对任意偶数 $`d \ge 4`$，在 $`p \equiv d+1 \pmod{2d}`$ 的相对密度 $`1`$ 素数集上，分式大指标 $`N=(p-1)/d`$ 的奇特征块 $`\bigoplus_{a\in U_d} A_{aN}`$ 阶 $`\le p^{\varphi(d)/2 - 1}`$（特别地 $`d=4,6`$ 时奇偶特征块在密度 $`1`$ 素数上恒为零），并对一切奇素数证明了 $`A_{34}=0`$（推进固定偶指标至 $`A_2=\dots=A_{34}=0`$）。

2. **三大新大定理（ERH + 有效/数域统一 `abc`-Vojta + `p-adic Schanuel`）对正则素数的蕴含链裁决**：
   - **【否定性铁律（严防伪证）】**：即使联合运用 `lsernau/grh-lean` 与 `openai/math`（Families `#382`, `#383`, `#384`）已证明并形式化的全部定理，**依然【不能】推出“存在无穷多正则素数”，【不能】推出 Siegel 的 $`e^{-1/2}`$ 渐近密度猜想，甚至【不能】控制伯努利数分子 $`\mathrm{num}(B_{2k})`$ 的无平方因子部分（squarefree part）**。
   - **精确数学根源**：
     1. *一阶素因子 vs 二阶平方因子与方向性错位*：Wieferich 条件检测二阶因子 $`p^2 \mid (2^{p-1}-1)`$ 且具备乘法群幂升阶（LTE）传递性 $`p \parallel (2^n-1) \implies p \parallel (2^{p-1}-1)`$；而 Wolstenholme（因 $`\binom{2p-1}{p-1}-1 \equiv -\frac{2}{3}p^3 B_{p-3} \pmod{p^4}`$ 平凡自带 $`p^3`$）与不规则素数检测的均是 $`\mathrm{num}(B_{2k})`$ 的**一阶素因子 $`p^1`$**，且 $`\mathrm{num}(B_{2k})`$ 缺乏低根基伴随三项式（von Staudt–Clausen 恒等式中的整数部分 $`I_{2k}`$ 自身高度 $`\asymp 2k\log k`$ 且根基不受控），Kummer 同余反而把 $`\mathrm{num}(B_{2k})`$ 的一阶素因子（$`p\nmid 2k`$）导向**不规则素数**而非正则素数。
     2. *变度数分圆域上的根判别式淹没与局部重数稀释*：在分圆域 $`K_p^+ = \mathbb{Q}(\zeta_p)^+`$（次数 $`\frac{p-1}{2} \to \infty`$）中将 Kummer–Vandiver 投影圆单位 $`\alpha = \widetilde{\varepsilon}_{2k}`$ 代入方程 $`(\alpha-1)+1=\alpha`$ 时，由于绝对对数高度带有归一化因子 $`\frac{2}{p-1}`$，不规则条件 $`p \mid B_{2k}`$ 在唯一分歧素理想 $`\mathfrak{p}_+ \mid p`$ 处多出的 $`\frac{p-1}{2}`$ 阶局部重数仅产生 $`\Delta h_{\mathfrak{p}_+} = \log p`$ 的高度差，恰好被 Vojta 不等式右侧的对数根判别式 $`d(K_p^+) = \frac{p-3}{p-1}\log p \approx \log p`$（及 `UnboundedVojta` 的基域代价 $`[K_p^+:\mathbb{Q}]^u(1+d(K_p^+))`$）完全吞没，且与辅助分裂素理想 $`\mathfrak{q} \nmid p`$ 的 $`q`$-正则性彻底解耦。
     3. $`p`$*-进超越性与* $`p`$*-进整除性的范畴鸿沟*：`p-adic Schanuel` 给出 $`(p-3)/2`$ 个非平凡偶特征值 $`\tau(\omega^{-2k})L_p(1,\omega^{2k})`$ 在 $`\overline{\mathbb{Q}}`$ 上联合代数无关（定性保证 $`v_p < +\infty`$），而正则性要求 $`v_p(L_p(1,\omega^{2k})) = 0`$（不落入开圆盘 $`p\mathbb{Z}_p`$）；同时 `PadicLogarithms.lean` 中的定量多项式逼近界 `logarithmMeasure` 的常数依赖于 $`(p, \mathbf{a}, k)`$，无法对随 $`p`$ 增长的行列式次数 $`k=(p-3)/2`$ 和固定系数 $`H=1`$ 提供一致 $`p`$-进赋值上界。
   - **【肯定性新界】**：**ERH + `p-adic Schanuel`** 确实给出了此前无条件遥不可及的一系列精确算术新界：彻底消除 Siegel 零点，将分圆相对类数 Kummer 比 $`R(p)`$ 锁定于 $`(e^{0.39}\log p)^{-1} < R(p) < e^{0.39}\log p`$，将奇特征广义伯努利数锁定于 $`\frac{\pi}{12e^\gamma}\frac{\sqrt{p}}{\log\log p} \lesssim |B_{1,\chi}| \lesssim \frac{2e^\gamma}{\pi}\sqrt{p}\log\log p`$，无例外地对一切 $`\varphi(d) \le \frac{(1-\varepsilon)\log p}{\log\log\log p}`$ 给出特征块一致界 $`|\bigoplus_{a\in U_d} A_{aN}| \le p^{\varphi(d)/2}`$，在**一切非阿贝尔数域**上清零 Leopoldt 缺陷与 Gross–Kuz'min 缺陷，并确立圆单位 $`p`$-进对数与偶特征 $`L_p(1,\omega^{2k})`$ 的满超越度 $`\frac{p-3}{2}`$。

### 国际研究现状总览矩阵（截至 2026 年 12 月）

| 核心问题 | 2024 年前经典基准 | 2024–2026 最新无条件最强结果 | 叠加 2026 末三大新定理（ERH / Vojta / $`p`$-adic Schanuel）后的最强边界 |
| :--- | :--- | :--- | :--- |
| **正则素数无穷性** | **未解决（Open）** | **仍未解决（Open）**（FLT 正则情形已在 Lean 4 完整形式化 `arXiv:2410.01466v3`） | **仍未解决（Open）**（三大定理均无法跨越变动模 $`p`$ 一阶因子筛法壁垒） |
| **Siegel 密度猜想** ($`\delta_{\mathrm{reg}} = e^{-1/2} \approx 0.60653`$) | **未解决**（仅启发式泊松模型） | **仍未解决** | **仍未解决** |
| **不规则素数无穷性与计数** | Jensen (1915), Metsänkylä (1976) 真子群外无穷多；LPMP (2015) $`\ge (1+o(1))\frac{\log\log x}{\log\log\log x}`$ | 同左；**$`p \equiv 1 \pmod 4`$ 内无穷性仍未解决** | 同左（`abc` 亦不能解决 $`p\equiv 1\pmod 4`$ 不规则素数无穷性） |
| **部分正则素数（小指标）** | 仅固定有限指标 | **Chen–Ono 等 (`arXiv:2602.05090`, 2026.02)**：对 $`\alpha>1/2`$，密度 $`1`$ 素数在 $`2k \le \frac{\sqrt{p}}{(\log p)^\alpha}`$ 内 $`p\nmid \mathrm{num}(B_{2k})`$ | 乘积对数体积硬极限位于 $`\sqrt{p/\log p}`$；三大定理不提供 $`\mathrm{num}(B_{2k})`$ 小素因子缺失上界 |
| **类群特征块消失（大比例指标）** | Thaine (1995/2002) 高斯周期限制但无密度定理 | **Guo–Tao (`arXiv:2609.13932`, 2026.09)**：固定偶 $`d\ge 4`$，$`N=\frac{p-1}{d}`$，在 $`p\equiv d+1\ (2d)`$ 密度 $`1`$ 集上 $`\lvert \bigoplus_{a\in U_d} A_{aN} \rvert \le p^{\varphi(d)/2-1}`$（$`d=4,6`$ 奇偶块皆为 $`0`$） | **ERH** 给出对**一切大素数 $`p`$ 无例外**的一致确定性界：对 $`\varphi(d) \le \frac{(1-\varepsilon)\log p}{\log\log\log p}`$ 有 $`\lvert \bigoplus_{a\in U_d} A_{aN} \rvert \le p^{\varphi(d)/2}`$；并允许将密度 $`1`$ 结果向增长阶 $`d(p)\to\infty`$ 拓展 |
| **Vandiver 猜想 ($`p \nmid h_p^+`$)** | 计算至 $`p < 2^{31}`$ (Hart–Harvey–Ong 2017)；$`A_{2i}=0\ (i\le 14)`$；Soulé (1999) $`A_{p-n}=0`$ ($`\log p > n^{224n^4}`$) | Qin (2024) + **Guo–Tao (2026.09)**：$`A_2=\dots=A_{34}=0`$（一切 $`p`$）；**Dutour Sikirić 等 (2026)**：$`K_8(\mathbb{Z})=0 \implies A_{p-5}=0`$；密度 $`1`$ 素数 $`A_{2k}=0\ (2k \le \frac{\sqrt{p}}{(\log p)^\alpha})`$ | 全域 Vandiver 猜想**仍未解决**；ERH 锁定实子域解析积 $`h_p^+ R_\infty(E_p^+) = p^{\frac{p-3}{4}} 2^{-\frac{p-3}{2}} (\log p)^{\pm O(1)}`$ |
| **非 Wolstenholme 素数无穷性** ($`p \nmid \mathrm{num}(B_{p-3})`$) | **未解决**（甚至无 `abc` 条件证明） | **已无条件解决！** Matsusaka (`2611.36287`) 证 $`Z_{\mathcal{A}}(3),Z_{\mathcal{A}}(5)`$ 之一非零；**Bachmann (`2612.09531`, 2026.12)** 证**无穷多非 Wolstenholme 素数** ($`Z_{\mathcal{A}}(3)\neq 0`$) | 已是**无条件定理**（且已在 Lean 4 中形式化验证） |
| **非 Wieferich 素数无穷性** ($`2^{p-1} \not\equiv 1 \pmod{p^2}`$) | 仅在 `abc` 下有条件成立 (Silverman 1988: $`\gg \log x`$) | **已无条件解决！** **Bachmann (`2612.09531`, 2026.12)** 用初等行列式法无条件证明无穷多非 Wieferich 素数 | 结合 `#383`（有效数域 `abc`），进一步在**任意数域任意容许基底及同余类**中获得无条件定量下界 $`\gg \log x`$（Ding 2019; Fellini–Murty `2508.08472`; Graves–Weiss `2503.19144`） |
| **Iwasawa 不变量与 Leopoldt 缺陷** | Ferrero–Washington ($`\mu=0`$, 阿贝尔域)；Brumer (阿贝尔域 Leopoldt)；Anglès $`\lambda_\theta < m^{\varphi(p-1)}`$ | **Jin–Lee (`arXiv:2612.21305`, 2026.12)**：改进为 $`\lambda_\theta < \bigl(\frac{m^2(1-\ell^{-2})}{\varphi(p-1)}\bigr)^{\varphi(p-1)/2}`$ | **`#382` ($`p`$-adic Schanuel)** 证明**任意数域与任意素数**的 Leopoldt 猜想与 Gross–Kuz'min 猜想，且 $`(p-3)/2`$ 个偶特征 $`L_p(1,\omega^{2k})`$（乘高斯和）在 $`\overline{\mathbb{Q}}`$ 上联合代数无关 |

---

## 第一部分：2024–2026 前沿文献全景综述与源码级机制剖析

### 1.1 正则素数与不规则素数的经典基准及同余类盲区

设 $`p \ge 3`$ 为奇素数，$`K_p = \mathbb{Q}(\zeta_p)`$ 为第 $`p`$ 分圆域，其类数分解为 $`h(K_p) = h_p^- h_p^+`$，其中 $`h_p^+ = h(K_p^+)`$ 为极大实子域 $`K_p^+ = \mathbb{Q}(\zeta_p + \zeta_p^{-1})`$ 的类数，$`h_p^- \in \mathbb{Z}_{>0}`$ 为相对类数（第一因子）。Kummer (1850) 证明了经典的等价判别准则：
```math
p \text{ 为正则素数（Regular Prime）} \iff p \nmid h(K_p) \iff p \nmid h_p^- \iff p \nmid \mathrm{num}(B_{2k}) \quad (\forall\, 2 \le 2k \le p-3).
```
定义**不规则指数（Index of Irregularity）** $`i(p) := \#\{2k \in \{2,4,\dots,p-3\} : p \mid \mathrm{num}(B_{2k})\}`$。Siegel (1964) 假设 $`B_{2k} \bmod p`$ 在 $`\mathbb{F}_p`$ 中渐近独立均匀分布，猜想 $`i(p)`$ 服从参数为 $`1/2`$ 的 Poisson 分布 $`\mathbb{P}(i(p) = r) \to \frac{(1/2)^r e^{-1/2}}{r!}`$，特别地**正则素数（$`i(p)=0`$）在全体素数中的渐近相对密度为 $`e^{-1/2} \approx 0.60653066`$**，不规则素数密度为 $`1 - e^{-1/2} \approx 0.39346934`$。

在无条件证明方面，呈现极端的“不对称性”：
- **不规则素数方向**：Jensen (1915) 证明存在无穷多 $`p \equiv 3 \pmod 4`$ 的不规则素数；Montgomery (1965) 与 Metsänkylä (1971, 1976) 证明：对任意整数 $`m > 2`$ 及 $`(\mathbb{Z}/m\mathbb{Z})^\times`$ 的任意**真子群** $`H \subsetneq (\mathbb{Z}/m\mathbb{Z})^\times`$，存在无穷多不规则素数 $`p`$ 满足 $`p \bmod m \notin H`$。
  - *群论盲区注记*：由于模 $`4`$ 为 $`-1`$ 的元素乘积变为 $`+1 \bmod 4`$，任何包含全体 $`x \equiv 3 \pmod 4`$ 剩余类的子群 $`H \le (\mathbb{Z}/m\mathbb{Z})^\times`$ 必然生成全群 $`(\mathbb{Z}/m\mathbb{Z})^\times`$；同时恒等元 $`1 \bmod m`$ 属于一切子群 $`H`$。因此真子群逃逸法无法捕获 $`p \equiv 1 \pmod m`$，**甚至连“是否存在无穷多 $`p \equiv 1 \pmod 4`$ 的不规则素数”至今仍是公开问题**。
  - 最强无条件定量下界仍为 Luca, Pizarro-Madariaga 与 Pomerance (2015, *Indag. Math.* 26, 147–161)：
    ```math
    \#\{p \le x : p \text{ irregular}\} \ge \bigl(1 + o(1)\bigr) \frac{\log\log x}{\log\log\log x} \qquad (x \to \infty).
    ```
- **形式化验证进展**：Best, Birkbeck, Brasca, Rodriguez Boidi 等（`flt-regular` 项目，`arXiv:2410.01466v3`，2024–2025）绕开现代类域论，利用 Hilbert 定理 90–94 在 Lean 4 / Mathlib 中完成了“正则素数指数费马大定理”的完整形式化证明。

---

### 1.2 部分正则素数（Partial Regularity）与类群特征子空间消失密度

设 $`A_p = \mathrm{Cl}(K_p)[p^\infty]`$ 为 $`p`$-主类群，$`\omega: (\mathbb{Z}/p\mathbb{Z})^\times \to \mathbb{Z}_p^\times`$ 为 Teichmüller 特征，幂等分解为 $`A_p = \bigoplus_{j=0}^{p-2} A_p(\omega^j)`$。由 Herbrand–Ribet 定理（1932/1976），对 $`2 \le 2k \le p-3`$ 有 $`A_p(\omega^{p-2k}) \neq 0 \iff p \mid \mathrm{num}(B_{2k})`$；由 Leopoldt 反射定理（*Spiegelungssatz*, 1958），$`r_p(A_p(\omega^{2k})) \le r_p(A_p(\omega^{p-2k}))`$，故 $`p \nmid \mathrm{num}(B_{2k}) \implies A_p(\omega^{2k}) = 0`$。2026 年出现了两项互补的重大无条件密度 $`1`$ 定理：

#### (A) 小指标区间：Chen–Ono 等人的部分正则性定理（`arXiv:2602.05090`, Feb 2026）
- **精确定义与主不等式**（本地核验源码：`references/arxiv_papers/2602.05090/main.tex`）：称奇素数 $`p`$ 为 **$`m`$-正则（$`m`$-regular）**，若对所有偶数 $`2 \le 2k \le \min(m, p-3)`$ 均有 $`p \nmid \mathrm{num}(B_{2k})`$。对任意固定 $`\alpha > 1/2`$，令
  ```math
  M_\alpha(p) := \left\lfloor \frac{\sqrt{p}}{(\log p)^\alpha} \right\rfloor.
  ```
  Theorem 1.1 & Remark 1.2 证明（并由 AxiomProver 在 Lean 4.26.0 中完整形式化，常数一致可取 $`C_\alpha = 10`$）：
  ```math
  \#\bigl\{p \le X \text{ prime} : p \text{ is not } M_\alpha(p)\text{-regular}\bigr\} \le 10\,\frac{X}{(\log X)^{2\alpha}} = o\bigl(\pi(X)\bigr).
  ```
- **证明核心机制与 $`\sqrt{p/\log p}`$ 乘积体积硬壁垒**：
  1. 利用 $`f(t) = \sqrt{t}/(\log t)^\alpha`$ 在 $`t > e^{2\alpha}`$ 上的单调递增性，将变动阈值 $`M_\alpha(p)`$ 放缩至统一上界 $`m_X = \lfloor \sqrt{X}/(\log X)^\alpha \rfloor`$，使得一切非 $`M_\alpha(p)`$-正则素数 $`p \in [e^{2\alpha}, X]`$ 必整除大乘积 $`P_{m_X} := \prod_{k=1}^{m_X} |\mathrm{num}(B_{2k})|`$。
  2. 由 Euler 公式 $`|B_{2k}| = \frac{2(2k)!\zeta(2k)}{(2\pi)^{2k}}`$ 与 von Staudt–Clausen 定理 $`\mathrm{den}(B_{2k}) = \prod_{(\ell-1)\mid 2k} \ell \le (2k+1)!`$，得 $`\log|\mathrm{num}(B_{2k})| \le C_1 k\log(2k)`$，求和得对数总体积 $`\log P_m \le C_2 m^2 \log m`$（且由 Stirling 下界有 $`\log\log P_m \ge \log m`$）。
  3. 应用素数定理给出的相异素因子个数上界 $`\omega(n) \le C_3 \frac{\log n}{\log\log n}`$，得异常素数个数 $`\le \omega(P_{m_X}) \le C_2 C_3 m_X^2 \le C_2 C_3 \frac{X}{(\log X)^{2\alpha}}`$。
  4. **硬壁垒剖析**：前 $`M/2`$ 个偶伯努利数分子的精确对数体积为 $`\sum_{2k \le M} \log|\mathrm{num}(B_{2k})| = (\frac{1}{4}+o(1)) M^2 \log M`$，而区间 $`[1, X]`$ 内全体素数的 Chebyshev 总对数容量为 $`\vartheta(X) = \sum_{p \le X} \log p \sim X`$。当 $`\alpha = 1/2`$（即 $`M \asymp \sqrt{X/\log X}`$）时，对数总体积 $`\frac{1}{4} M^2 \log M \asymp X`$ 恰好撞上全体素数总对数容量 $`\vartheta(X)`$！因此，**在不引入针对 $`\mathrm{num}(B_{2k})`$ 大素因子分布的筛法上界之前，$`M(p) = o(\sqrt{p/\log p})`$ 是乘积体积鸟巢原理的绝对极限**。
- **下游推论**：对密度 $`1`$ 的素数 $`p`$ 及一切 $`2 \le 2k \le M_\alpha(p)`$，同时成立：(i) 部分 Vandiver 定理 $`A_p(\omega^{2k}) = 0`$；(ii) 由 Mazur–Wiles 主猜想与 Nakayama 引理，Kubota–Leopoldt $`p`$-进 $`L`$-函数满足 $`|L_p(s, \omega^{2k})|_p = 1`$（$`\forall s \in \mathbb{Z}_p`$，即 $`\mathbb{Z}_p`$ 为零点自由区）；(iii) 级数 $`1`$ 权 $`2k`$ 正规化尖点 Hecke 特征形式与 Eisenstein 级数无模 $`p`$ 同余；(iv) 代数 $`K`$-群 $`K_{4k-2}(\mathbb{Z})`$ 无 $`p`$-挠。

#### (B) 大比例分式指标与固定边界指标：Guo–Tao 随机 Euler 乘积密度定理（`arXiv:2609.13932`, Sep 2026）
- **精确定义与主定理**（本地核验源码：`references/arxiv_papers/2609.13932/Vandiver911.tex`）：固定偶数 $`d \ge 4`$，考虑算术级数 $`\mathcal{P}_d = \{p \text{ prime} : p \equiv d+1 \pmod{2d}\}`$（此时 $`N = (p-1)/d`$ 为奇数），记 $`U_d = (\mathbb{Z}/d\mathbb{Z})^\times`$。Theorem 1.1 证明在 $`\mathcal{P}_d`$ 的**相对密度 $`1`$** 子集 $`S_d`$ 上：
  ```math
  \left|\bigoplus_{a \in U_d} A_p(\omega^{aN})\right| \le p^{\frac{\varphi(d)}{2} - 1}, \qquad r_p\!\left(\bigoplus_{a \in U_d} A_p(\omega^{p-aN})\right) \le \frac{\varphi(d)}{2} - 1.
  ```
  - 当 $`d \in \{4, 6\}`$ 时，$`\frac{\varphi(d)}{2} - 1 = 0`$，故奇偶两个特征块在相对密度 $`1`$ 的素数上**完全消失**（解决了 Thaine 1995/2002 用高斯周期未能完成的密度跨越）；
  - 当 $`d \in \{8, 10, 12\}`$ 时，$`\frac{\varphi(d)}{2} - 1 = 1`$，奇特征块阶 $`\le p`$，每个直和项 $`A_p(\omega^{aN})`$ 必为平凡群或 $`\mathbb{Z}/p\mathbb{Z}`$（验证了这些特征上的 Iwasawa 循环性猜想）。
- **局部-全局比较与概率消去机制**：
  1. 取模 $`p`$ 精确阶为 $`d`$ 的奇本原特征 $`\psi_p`$。因核阶 $`N > 1`$，存在 $`2 \le a \le p-1`$ 使 $`\psi_p(a)=1`$，结合 $`(a-1)B_{1,\psi_p^{-1}} \in \mathbb{Z}[\zeta_d]`$ 与 $`p B_{1,\psi_p^{-1}} \in \mathbb{Z}[\zeta_d]`$ 及 Bézout 恒等式，证得代数整性 $`B_{1,\psi_p^{-1}} \in \mathbb{Z}[\zeta_d]`$，故其范数 $`G_{d,p} := \mathrm{Nm}_{\mathbb{Q}(\zeta_d)/\mathbb{Q}}(B_{1,\psi_p^{-1}}) \in \mathbb{Z}_{>0}`$ 为**严格正整数**。
  2. 由相对类数公式沿子域格做 Möbius 反演，精确识别 $`p`$-进赋值：$`\bigl|\bigoplus_{a\in U_d} A_p(\omega^{aN})\bigr| = p^{v_p(G_{d,p})}`$；同时由解析函数方程配对共轭特征得
     ```math
     \frac{G_{d,p}}{p^{\varphi(d)/2}} = \frac{1}{\pi^{\varphi(d)}} \prod_{a \in U_d} L(1, \psi_p^a) =: \frac{W_p}{\pi^{\varphi(d)}}.
     ```
  3. 利用 Granville–Soundararajan (2003) 截断 Euler 乘积逼近（除去 $`\le X^{1/2}`$ 个例外导子，$`y=(\log X)^{64}`$）与 $`\mathbb{Q}(\zeta_d)`$ 上的 Hecke Siegel–Walfisz 定理，证明 $`W_p`$ 的经验分布弱收敛于随机 Euler 乘积 $`Y_d = \prod_\ell F_{d,\ell}(Z_{d,\ell})`$。
  4. **无原子性（Atomlessness）点质量消去**：将随机根拆为公平符号 $`\epsilon_i \in \{\pm 1\}`$ 与代表元 $`V_i`$，条件化后所有使 $`\log Y_d = x`$ 的正权重子集构成偏序集中的**反链（Antichain）**，由 Sperner 定理界于 $`2^{-K_n}\binom{K_n}{\lfloor K_n/2\rfloor} \ll K_n^{-1/2} \to 0`$，证得 $`Y_d/\pi^{\varphi(d)}`$ 无原子！于是闭集 $`\mathbb{Z}_{>0}`$ 测度为 $`0`$，由 Portmanteau 定理知 $`\mathbb{P}_X\bigl(v_p(G_{d,p}) \ge \varphi(d)/2\bigr) = \mathbb{P}_X\bigl(G_{d,p}/p^{\varphi(d)/2} \in \mathbb{Z}_{>0}\bigr) \to 0`$，强迫密度 $`1`$ 素数满足 $`v_p(G_{d,p}) \le \varphi(d)/2 - 1`$！
- **固定指标与余指标的全域（一切素数 $`p`$）消失最新边界**：
  - **小偶指标端**：继 Zhang–Sun (2022, $`i \le 14`$) 与 Qin (2024, $`i \le 16`$) 之后，Guo–Tao (`2609.13932` Theorem 1.3 & Appendix A) 对 $`B_{34} = \frac{17 \cdot 151628697551}{6}`$ 的唯一候选大素因子 $`p_0 = 151628697551`$（取素数 $`q = 12p_0+1`$）执行分圆单位倍增轨道检验，证明对**一切奇素数 $`p`$** 无条件有 **$`A_2 = A_4 = \dots = A_{34} = 0`$**。
  - **大偶指标端（余奇数 $`A_{p-n}`$）**：Kurihara (1992) 证得 $`A_{p-3}=0`$；**Dutour Sikirić, Elbaz-Vincent, Kupers 与 Martinet (*J. Inst. Math. Jussieu* 25, 2026, 565–590)** 通过高维 Voronoi 复形证明 $`K_8(\mathbb{Z}) = 0`$，无条件推出对一切奇素数有 **$`A_{p-5} = 0`$**；一般奇数 $`n \ge 5`$ 最强一致界仍为 Soulé (1999)：当 $`\log p > n^{224 n^4}`$ 时 $`A_{p-n} = 0`$。

---

### 1.3 Non-Wolstenholme 与 Non-Wieferich 素数的无条件突破：Matsusaka–Bachmann 行列式法深度剖析

在有限重 zeta 值（FMZV）环 $`\mathcal{A} := \bigl(\prod_p \mathbb{F}_p\bigr) / \bigl(\bigoplus_p \mathbb{F}_p\bigr)`$ 中，Kaneko 与 Zagier 引入元素 $`Z_{\mathcal{A}}(k) := \bigl(\frac{B_{p-k}}{k} \bmod p\bigr)_p`$（奇数 $`k \ge 3`$），Seki (`Integers` 24, 2024, A22; `arXiv:2310.06809v3`) 系统建立了“无穷多正则素数 $`\implies \forall k \notin \{1,2,4\},\, \mathcal{Z}_{\mathcal{A},k} \neq 0`$”以及“无穷多非 Wieferich 素数 $`\iff \log_{\mathcal{A}}(2) \neq 0 \implies \forall \text{偶 } N, \forall k,\, \mathcal{Z}_{\mathcal{A},k}(N) \neq 0`$”的蕴含网，并定义最小非消失余奇指标 $`\eth_p := \min\{k \ge 3 \text{ odd} : p \nmid \mathrm{num}(B_{p-k})\}`$。直到 2026 年 11 月前，甚至不知是否存在**任何一个**非零正权 FMZV，也不知是否有无穷多素数 $`p \nmid \mathrm{num}(B_{p-3})`$（非 Wolstenholme 素数）。

#### (A) Matsusaka 的双项矩有理矩阵构造（`arXiv:2611.36287`, Nov 2026）
- **矩阵与泛函定义**（本地核验源码：`references/arxiv_papers/2611.36287/FMZV.tex`）：对二项式基 $`b_j(X) = \binom{X}{j}`$，利用 Hoffman 对偶 $`\mathbf{k}^\vee`$ 定义线性泛函 $`\Lambda_{\mathbf{k}}(b_j(X)) := (-1)^{j+\mathrm{wt}(\mathbf{k})-1}\bigl(\zeta_{j+2}(\mathbf{k}^\vee) - \zeta_{j+1}(\mathbf{k}^\vee)\bigr)`$。取行集 $`\{0,\dots,2m-1\}\times\mathcal{I}_3`$（$`|\mathcal{I}_3|=8`$）与列集 $`\{0,\dots,m-1\}\times\mathcal{I}_4`$（$`|\mathcal{I}_4|=16`$），定义固定在 $`\mathbb{Q}`$ 上的 $`16m \times 16m`$ 矩阵：
  ```math
  (K_m)_{(i,\mathbf{u}),(j,\mathbf{v})} := \Lambda_{\mathbf{u}*\mathbf{v}}\bigl(b_i(X)b_j(X)\bigr),
  ```
  其中 $`*`$ 为调和（stuffle）积。
- **Adelic 三段式矛盾机制**：
  1. *17-进张量缩放锚定非零性*：对 $`m = 4q = 4 \cdot 17^r`$，行乘 $`q^{\mathrm{wt}(\mathbf{u})}`$、列乘 $`q^{\mathrm{wt}(\mathbf{v})}`$ 后，模 $`17`$ 退化为 Kronecker 张量积 $`K_4 \otimes (C_{st}^{q-1})_{0\le s,t < q}`$。直接计算 $`\det K_4 \equiv 6 \not\equiv 0 \pmod{17}`$，右因子为反对角元 $`\pm 1`$ 的反三角阵，故 $`\det K_m \in \mathbb{Q}^\times`$（严格非零！）。
  2. *阿基米德解析延拓上界*：生成函数 $`F_{\mathbf{k}}(t) = (-1)^{\mathrm{wt}(\mathbf{k})-1}\frac{\mathrm{Li}_{\mathbf{k}^\vee}(1-e^t)}{1-e^t}`$ 在带域 $`|\mathrm{Im} t| < 2\pi`$ 全纯。作 Cayley 型共形基变换 $`g(z) = 2\log\frac{1+z/4}{1-z/4}`$（将 $`|z|<4`$ 映入 $`|\mathrm{Im} g(z)| < \pi`$，保持行列式不变），在 $`|z|=|w|=R < 4`$ 上用 Cauchy 估计结合 Hadamard 不等式，令 $`R \uparrow 4`$ 得：
     ```math
     \log |\det K_m| \le \bigl(-24\log 4 + o(1)\bigr) m^2 \approx -33.27106\,m^2.
     ```
  3. *非阿基米德局部秩亏与分母估值下界*：反设 $`Z_{\mathcal{A}}(3) = Z_{\mathcal{A}}(5) = 0`$，则对一切充分大素数 $`p`$，所有权 $`1 \le \mathrm{wt}(\mathbf{k}) \le 6`$ 的 $`\zeta_p(\mathbf{k}) \equiv 0 \pmod p`$。由此 Sakugawa–Seki 有限多重多对数函数方程无修正项，使 $`(K_m) \equiv G_{p,m} \pmod p`$（当 $`i+j \le p-2`$），其中 $`G_{p,m} = \bigl(b_i(n-1)\zeta_n(\mathbf{u})\bigr)_{16m\times p} \bigl(b_j(n-1)\zeta_n(\mathbf{v})\bigr)_{p\times 16m}`$ 的模 $`p`$ 秩 $`\le p`$！同时利用消失条件精细消去 Hoffman 对偶分母中 $`b=\min J > 1`$ 的一阶 $`p`$ 极点，算得局部清分母总指数 $`\sum_p E_p \log p = (\frac{519}{4}+o(1))m^2`$，模 $`p`$ 秩亏整除贡献 $`\sum_p v_p(\det K_m^{(p)})\log p \ge (\frac{193}{2}+o(1))m^2`$。由有理数乘积公式得
     ```math
     \log |\det K_m| \ge \left(\frac{193}{2} - \frac{519}{4} + o(1)\right) m^2 = \left(-\frac{133}{4} + o(1)\right) m^2 = -33.25\,m^2.
     ```
     **$`-33.25 > -33.27106`$**（仅以 $`0.021 m^2`$ 的惊险裕度翻转！），导出矛盾，无条件证得 $`(Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5)) \neq (0,0)`$（即无穷多素数满足 $`\eth_p \le 5`$）！

#### (B) Bachmann 的部分分式外积矩阵精炼（`arXiv:2612.09531`, Dec 2026）
- **核心等价区间和与矩阵构造**（本地核验源码：`references/arxiv_papers/2612.09531/main.tex`，Lean 4 仓库 `henrik3141/NonWolstenholmeWieferichLean`）：
  - Lemma 1 将两个问题统一为短区间调和和模 $`p`$ 消失：
    ```math
    p > 5 \text{ 是 Wolstenholme 素数 } (p \mid \mathrm{num}(B_{p-3})) \iff \sum_{p/4 < n < p/3} \frac{1}{n^3} \equiv 0 \pmod p;
    ```
    ```math
    p > 5 \text{ 是 Wieferich 素数 } (2^{p-1} \equiv 1 \pmod{p^2}) \iff \sum_{p/3 < n < p/2} \frac{(-1)^{n-1}}{n} \equiv 0 \pmod p.
    ```
  - 定义偶有理函数 $`E_{a,r}(t) = \frac{1}{(t+a)^r} + \frac{(-1)^r}{(t-a)^r}`$ 与奇有理函数 $`O_{b,s}(t) = \frac{1}{(t+b)^s} - \frac{(-1)^s}{(t-b)^s}`$。将奇函数乘积展开为唯一部分分式：
    ```math
    E_{a,r}(t) O_{b,s}(t) = \sum_{k=1}^{r+s} c_k O_{a,k}(t) + \sum_{k=1}^{r+s} d_k O_{b,k}(t).
    ```
    因为 $`E_{a,r}(t) = O(t^{-2})`$ 且 $`O_{b,s}(t) = O(t^{-1})`$，乘积在 $`\infty`$ 处为 $`O(t^{-3})`$，故简单极点残数恒满足 **$`c_1 + d_1 = 0`$**！
  - 参数配置：
    - *Wolstenholme 矩阵*：$`a,b \in \{1,\dots,m\}`$，$`r,s \in \{1,2\}`$（阶数 $`2m\times 2m`$），步长 $`\delta=1`$，区间 $`(\alpha,\beta) = (\frac{1}{4},\frac{1}{3})`$；
    - *Wieferich 矩阵*：$`a,b \in \{1,\dots,2m\}`$，$`r=s=1`$（阶数 $`2m\times 2m`$），步长 $`\delta=2`$，区间 $`(\alpha,\beta) = (\frac{1}{3},\frac{1}{2})`$。
  - 定义**完全独立于 $`p`$** 的 $`2m \times 2m`$ 有理矩阵 $`(K_m)_{(a,r),(b,s)} := \sum_{k=1}^{r+s} c_k\bigl(F_{a,k}^{(\delta)}(\beta) - F_{a,k}^{(\delta)}(\alpha)\bigr) + \sum_{k=1}^{r+s} d_k\bigl(F_{b,k}^{(\delta)}(\beta) - F_{b,k}^{(\delta)}(\alpha)\bigr)`$，其中边界有理和 $`F_{u,k}^{(\delta)}(x) = \sum_{i\equiv u\,(\delta),\,|i-x|<u} |i-x|^{-k}`$。
- **望远镜移位与局部-全局秩亏击穿**：
  1. *局部低秩分解（Lemma 2）*：对任意 $`p > 6m`$，在采样集 $`S_p = \delta\mathbb{Z} \cap (\alpha p, \beta p)`$ 上对 $`E_{a,r}(t)O_{b,s}(t)`$ 求和。对每项 $`O_{u,k}(t) = (t+u)^{-k} - (-1)^k(t-u)^{-k}`$ 做指标平移 $`j = t \pm u`$：
     - 区间端点 $`X = p/d`$ 附近的溢出项中，$`j = Q + \varepsilon i \equiv \varepsilon(i - 1/d) \pmod p`$，**模 $`p`$ 后 $`p`$ 完全消去**，精确还原出有理常数 $`F_{u,k}^{(\delta)}(1/d)`$！
     - 区间内部主体和系数为 $`1 - (-1)^k`$：偶阶 $`k \in \{2,4\}`$ 自动恒等于 $`0`$；一阶 $`k=1`$ 在 Wolstenholme 情形因 $`c_1+d_1=0`$ 自动相消，在 Wieferich 情形当 $`a,b`$ 异奇偶时化为奇偶交错和，若 $`p`$ 为 Wieferich 素数则 $`\equiv 0 \pmod p`$；三阶 $`k=3`$（仅出现在 Wolstenholme 情形，因 $`r+s \le 4`$ 无 $`k \ge 5`$ 项！）若 $`p`$ 为 Wolstenholme 素数则 $`\equiv 0 \pmod p`$！
     - 于是对每个大于 $`6m`$ 的 Wolstenholme（或 Wieferich）素数 $`p`$，固定矩阵 $`K_m`$ 模 $`p`$ 分解为 $`|S_p|`$ 个秩 $`1`$ 外积之和：
       ```math
       K_m \equiv \sum_{t \in S_p} \bigl(E_{a,r}(t)\bigr)_{(a,r)} \cdot \bigl(O_{b,s}(t)\bigr)_{(b,s)}^T \pmod p.
       ```
  2. *素数锚点非奇异性（Lemma 3）*：反设所有大素数均为 Wolstenholme（或 Wieferich）素数。由 Dirichlet 算术级数素数定理取大素数 $`q = 24m + 1`$。此时 $`|S_q| = 2m`$ 恰好等于矩阵维数！若左因子行线性相关，则偶有理函数在 $`\pm S_q`$ 共 $`4m`$ 个模 $`q`$ 不同点上为零，通分后得次数 $`< 4m`$ 的非零多项式有 $`4m`$ 个根，矛盾！故 $`\det K_m \not\equiv 0 \pmod q`$，清分母后的整数矩阵 $`A_m`$（行乘 $`L(M_a)^r`$ 或 $`2L(M_a)`$，其中 $`L(N)=\mathrm{lcm}(1,\dots,N)`$，$`M_a \le 6m`$）满足 **$`\det A_m \in \mathbb{Z} \setminus \{0\}`$**！
  3. *阿基米德清分母上界 vs 区间素数秩亏乘积下界*：
     - 由素数定理 $`\log L(N) = N + o(N)`$，结合 $`|\det K_m| \le \exp(O(m\log m))`$，积分得全局上界：
       ```math
       \log |\det A_m| \le \left(6 \int_0^1 \max(1+x, 4x)\,dx + o(1)\right) m^2 = \bigl(13 + o(1)\bigr) m^2.
       ```
     - 对区间 $`6m < p < 24m`$ 内的**每一个**素数 $`p`$，清分母因子与 $`p`$ 互素，而 $`|S_p| \le \frac{p}{12} + 1 < 2m`$，故 $`\mathrm{rank}_{\mathbb{F}_p}(A_m) = j \le \frac{p}{12} + 1`$，整行消元强迫高次素幂整除 $`p^{2m - j} \mid \det A_m`$，其中 $`2m - j \ge \frac{24m - p}{12} - 1`$！对所有 $`6m < p < 24m`$ 聚合局部整除下界：
       ```math
       \log |\det A_m| \ge \frac{1}{12} \sum_{6m < p < 24m} (24m - p)\log p - O(m) = \left(\frac{1}{12}\cdot\frac{(24-6)^2}{2} + o(1)\right) m^2 = \left(\frac{27}{2} + o(1)\right) m^2 = 13.5\,m^2.
       ```
     - **$`13.5 > 13`$**！矛盾！一举无条件证明非 Wolstenholme 素数与非 Wieferich 素数皆有无穷多！

#### (C) 将 Matsusaka–Bachmann 行列式法迁移至高阶 $`B_{p-2j-1}`$ 与“无穷多正则素数”的精确障碍评估
1. **单独攻克高阶余指标 $`Z_{\mathcal{A}}(2j+1) \neq 0`$（如 $`p \nmid \mathrm{num}(B_{p-5})`$）的“低阶奇极点串扰障碍”**：
   - 若要探测 $`B_{p-5}`$（对应 $`\sum_{t\in S_p} t^{-5}`$），需取极点阶 $`r+s \ge 5`$（如 $`r,s \in \{1,2,3\}`$）。此时部分分式展开同时含有奇阶 $`k = 1, 3, 5`$。虽然 $`k=1`$ 仍因 $`c_1+d_1=0`$ 自动消失，但 **$`k=3`$ 的主体和系数 $`2\bigl(c_3(a,r;b,s) + d_3(a,r;b,s)\bigr)`$ 不为零**（注意在 $`\infty`$ 处 $`[t^{-3}](E_{a,r}O_{b,s}) = 2(c_1 a^2 + d_1 b^2) - 4(c_2 a + d_2 b) + 2(c_3 + d_3) = 0`$，故 $`c_3 + d_3 = 2(c_2 a + d_2 b) - (c_1 a^2 + d_1 b^2)`$ 含有 Cauchy 核 $`(a^2-b^2)^{-1}`$ 的高次幂，构成一个**秩为 $`\Theta(m)`$ 的满秩干扰矩阵** $`R_m^{(3)}`$）！
   - 一旦已知存在无穷多非 Wolstenholme 素数（在这些素数上 $`B_{p-3} \not\equiv 0 \pmod p`$），模 $`p`$ 约化变为 $`K_m \equiv \sum_{t\in S_p} E(t)O(t)^T + \kappa B_{p-3} R_m^{(3)} \pmod p`$，满秩干扰项 $`B_{p-3} R_m^{(3)}`$ 彻底破坏了 $`K_m \bmod p`$ 的低秩性！（*注：我们在第四部分指出，通过构造正交消去算子在函数空间预先投影到* $`c_3+d_3=0`$ *的子空间，这一单独指标问题极具希望被攻克！*）
2. **直接迁移至“无穷多正则素数”的“量词漂移与秩亏崩塌障碍”**：
   - 反设“所有充分大素数 $`p`$ 皆为不规则素数”，该假设的逻辑结构是 **$`\forall p \gg 1,\; \exists\, 2k_p \in \{2,\dots,p-3\}`$ 使得 $`p \mid B_{2k_p}`$**（存在量词依赖于 $`p`$！），而非 $`\exists k_0,\; \forall p \gg 1,\; p \mid B_{p-k_0}`$。
   - 对于任何固定阶数界 $`r,s \le R_0`$ 的有理矩阵 $`K_m`$，它仅耦合有限个余指标 $`B_{p-3}, B_{p-5}, \dots, B_{p-(2R_0-1)}`$；绝大多数不规则素数的不规则指标 $`2k_p`$ 并不落在这有限个余指标上，故在 $`(6m, 24m)`$ 的绝大多数素数处无任何消失和，矩阵满秩。
   - 若强行令极点阶随 $`m`$ 增长（$`r,s \le 12m`$）以囊括区间内素数的全部偶伯努利指标，则：(i) 清分母因子 $`\prod_{r=1}^{12m} L(M_a)^r`$ 使 $`\log|\det A_m|`$ 的阿基米德上界暴涨至 **$`\Theta(m^3)`$**；(ii) 对每个不规则素数 $`p`$，平均仅有 $`i(p) = O(1)`$ 个指标消失，其余 $`\frac{p-3}{2} - O(1)`$ 个指标均非零，单素数仅能提供 $`O(1)`$ 的秩亏（而非 $`\Theta(m)`$ 的秩亏！），总局部整除下界仅为 $`\sum_{p \asymp m} O(1)\log p = O(m)`$，与上界 $`\Theta(m^3)`$ **倒挂两个数量级**。

---

### 1.4 Iwasawa 不变量、伯努利分子与扭转类群的 2026 其他重要进展

1. **分圆 Iwasawa $`\lambda`$-不变量一致上界的 Fourier–Parseval 改进（Luke Jin & Jungwon Lee, `arXiv:2612.21305`, Dec 2026）**：
   - 本地核验源码：`references/arxiv_papers/2612.21305/rmk-angles-revised.tex`。对 $`F = \mathbb{Q}(\zeta_p)`$ ($`p \ge 5`$) 及非平凡偶特征 $`\theta \bmod p`$，设 $`m = (p-1)/2`$，$`n = p-1`$。Anglès (2005) 通过 Leopoldt $`p`$-进变换将 $`\lambda_\theta`$ 归结为小系数分圆多项式 $`\mathcal{P}_m = \{\sum_{i=0}^{m-1} c_i X^i : c_i \in \{-1,0,1\}\}`$ 在 $`K = \mathbb{Q}(\zeta_{p-1})`$ 中的最大 $`p`$-进赋值 $`\lambda_\theta < p^{n_p} \le \max_{P\in\mathcal{P}_m} |N_{K/\mathbb{Q}}(P(\zeta_{p-1}))|`$，并给出旧界 $`m^{\varphi(p-1)}`$。
   - Jin 与 Lee 利用 AM–GM 与 Cauchy–Schwarz 将范数化为本原根平方均值，注意到所有本原 $`2m`$ 次单位根皆位于 $`m`$ 个奇 Fourier 节点 $`\{\zeta^{2a+1}\}_{a=0}^{m-1}`$ 中，由奇节点离散 Fourier 正交性（Parseval 恒等式 $`\sum_{a=0}^{m-1} |P(\zeta^{2a+1})|^2 = m \sum_{i=0}^{m-1} |c_i|^2`$）直接省去因子 $`\varphi(p-1)^{\varphi(p-1)/2}`$；更进一步，当 $`m`$ 含最小奇素因子 $`\ell`$ 时，剔除非本原奇节点 $`\zeta^{\ell j}`$，利用平行四边形法则证明极值必在全非零系数 $`c_i \in \{\pm 1\}`$ 处取到，此时折叠和 $`d_r = \sum_{t=0}^{\ell-1} (-1)^t c_{r+m't} \equiv \ell \equiv 1 \pmod 2 \implies |d_r| \ge 1`$，严格扣除 $`\frac{m^2}{\ell^2}`$，得到目前**最强无条件一致界**：
     ```math
     \lambda_\theta < \left(\frac{m^2(1 - \ell^{-2})}{\varphi(p-1)}\right)^{\varphi(p-1)/2} \quad (\text{若 } m=2^s \text{ 则省去 } 1-\ell^{-2}).
     ```
2. **经典正则素数上不可见的扭转类群退化（Peter Chocian, `arXiv:2607.23177`, Jul 2026）**：
   - 本地核验源码：`references/arxiv_papers/2607.23177/explicit_twisted_hilbert_class_components.tex`。对 $`p \equiv 1 \pmod 6`$ 与 $`K_p = \mathbb{Q}(\zeta_{3p})`$，研究反射圆单位 $`\mu_p = \frac{1 - \zeta_3^2 \zeta_p}{1 + \zeta_3 \zeta_p}`$。定义独立于 $`p`$ 的普遍 Stirling 投影多项式 $`P_m(X) = \frac{1}{m!}\sum_{n=1}^m (-1)^{m+n}(n-1)! \left\{\begin{matrix}m\\n\end{matrix}\right\} X^n`$，证得精确局部反谱恒等式 $`P_{p-j}(h) - P_{p-j}(1-h) = -(2h-1)(j-1)!\, b_j \pmod p`$（其中 $`b_j`$ 为 $`\chi_{-3}\omega^j`$-扭转广义伯努利特征值）。对 $`p < 500`$ 的穷举发现共有 12 条消失特征线（均生成阶为 $`p`$ 的处处无分歧 Hilbert 类域分量），**其中 7 条发生在经典正则素数（$`139, 199, 241, 331, 337\times 2, 457`$）上**，证明导子 $`3p`$ 的扭转正则性与导子 $`p`$ 的经典正则性是统计正交的独立算术层。
3. **整群行列式与不规则素数对**：Panraksa (`arXiv:2610.15262v2`, Nov 2026) 建立了 $`C_p \times C_p`$ 整群行列式极小指数与伯努利数不规则对 $`(p, 2i)`$ 之间的精确控制关系。

---

## 第二部分：重大新定理条件蕴含链深度检验 I —— `abc` 猜想与有效截断 Vojta 不等式

### 2.1 `openai/math` Family `#383` 形式化定理的精确提取

根据本地核验源码 `references/openai_docs/383.md`、`EffectiveABC.lean`、`SharpHigherABC.lean`、`TruncatedVojta.lean` 与 `UnboundedVojta.lean`，`#383` 已在 Lean 4 中确立以下精确结果：
1. **有理整数有效 `abc` 定理（`EffectiveABC.lean` L67–70）**：对任意实数 $`\delta > 0`$ 及满足 $`a+b=c`$、$`\gcd(a,b)=1`$ 的正整数三元组，有显式可计算阈值 `cutoff δ` $`= 3^{\text{heightThreshold}(\delta/(1+2\delta))}`$，使得
   ```math
   c \le (\mathrm{cutoff} \delta) \cdot \mathrm{rad}(abc)^{1+\delta},
   ```
   且最优乘子 $`K_\delta = \sup \frac{c}{\mathrm{rad}(abc)^{1+\delta}}`$ 在有限集 $`c < \mathrm{cutoff} \delta`$ 内达到，对有理数 $`\delta = p/q > 0`$ 原始递归可计算。
2. **变动基域上的高维统一 `abc` 与相对截断 Vojta 不等式（`SharpHigherABC.lean` L50–64 & `UnboundedVojta.lean` L285–300）**：
   - 定义数域 $`F`$ 的**对数根判别式** $`d(F) := \frac{\log|\Delta_F|}{[F:\mathbb{Q}]}`$，**基域代价** $`\mathrm{cost}_u(F) := [F:\mathbb{Q}]^u \bigl(1 + d(F)\bigr)`$，扩域 $`E/F`$ 的**相对分歧项** $`\mathrm{charge}(F,E) := \frac{1}{[E:\mathbb{Q}]} \sum_{w \in M_E^0} (e(w|F) - 1)\log \mathrm{Nm}(w)`$。
   - **量词顺序（极其关键！）**：
     ```math
     \forall \varepsilon > 0,\; \forall b \ge 1,\; \forall u > 0,\; \exists C = C(\varepsilon, b, u) > 0,\; \forall E/F,\; \forall \mathbf{a} = (a_0,a_1,a_2) \in (E^\times)^3 \text{ with } a_0+a_1+a_2=0:
     ```
     若坐标比生成的中间域满足 $`[F(a_i/a_j) : F] \le b`$，则绝对对数射影高度满足
     ```math
     h_{\mathrm{proj}}(\mathbf{a}) \le (1+\varepsilon)\Bigl(\mathrm{rad}_E(\mathbf{a}) + \mathrm{charge}(F,E)\Bigr) + C \cdot [F:\mathbb{Q}]^u \bigl(1 + d(F)\bigr),
     ```
     其中 $`\mathrm{rad}_E(\mathbf{a}) := \frac{1}{[E:\mathbb{Q}]} \sum_{v \in M_E^0,\, \exists i,j:\, v(a_i)\neq v(a_j)} \log \mathrm{Nm}(v)`$ 每个接触素理想仅计重数 $`1`$。
   - 一般光滑真簇对 $`(X, D)`$（$`D`$ 为正常交叉边界）上有界相对次数 $`[F(P):F] \le b`$ 的点 $`P \in (X \setminus Z)(E)`$ 满足相对截断 Vojta 不等式：
     ```math
     h_{K_X(D)}(P) \le N^{(1)}_M(D, P) + \mathrm{charge}(F,E) + \eta h_L(P) + C \cdot [F:\mathbb{Q}]^u \bigl(1 + d(F)\bigr).
     ```

---

### 2.2 对照基准：为什么 Silverman (1988) 能从 `abc` 推出无穷多非 Wieferich 素数？

为了精准定位伯努利数与正则素数处的断裂点，我们先提炼 Silverman (1988)（以及 Graves–Murty 2013, Ding 2019, Fellini–Murty `arXiv:2508.08472`, Graves–Weiss `arXiv:2503.19144`）成功的**两个充要代数支点**：
1. **幂升阶（LTE）的一阶因子保真传递**：将 $`2^n - 1 = u_n v_n`$ 分解为无平方因子部分（或恰为一阶素因子的乘积）$`u_n = \prod_{v_p(2^n-1)=1} p`$ 与强幂部分（powerful part）$`v_n = \prod_{v_p(2^n-1)\ge 2} p^{v_p(2^n-1)}`$。对任意奇素数 $`p \mid u_n`$，记 $`d = \mathrm{ord}_p(2) \mid \gcd(n, p-1)`$。由 $`p`$-进对数在线性域 $`1+p\mathbb{Z}_p`$ 上的同构性，对任何正整数 $`m`$ 有 $`v_p(2^{dm} - 1) = v_p(2^d - 1) + v_p(m)`$。因 $`1 = v_p(2^n - 1) = v_p(2^d - 1) + v_p(n/d)`$，必有 $`v_p(2^d - 1) = 1`$；再取 $`m = (p-1)/d`$（显然 $`p \nmid m`$），立即传递出
   ```math
   v_p(2^{p-1} - 1) = v_p(2^d - 1) + v_p\left(\frac{p-1}{d}\right) = 1 + 0 = 1 \implies p \text{ 必为非 Wieferich 素数！}
   ```
2. **极低根基伴随三项式**：在恒等式 $`(2^n - 1) + 1 = 2^n`$ 中，另外两项 $`1`$ 与 $`2^n`$ 的根基为常数 $`\mathrm{rad}(1 \cdot 2^n) = 2 = O(1)`$！代入 `abc` 得 $`2^n \ll_\varepsilon \bigl(2 \mathrm{rad}(u_n v_n)\bigr)^{1+\varepsilon} \le 2^{1+\varepsilon} (u_n \sqrt{v_n})^{1+\varepsilon} = 2^{1+\varepsilon} \bigl(\frac{2^n-1}{\sqrt{v_n}}\bigr)^{1+\varepsilon}`$，迫使强幂部分 $`v_n \ll_\varepsilon 2^{2\varepsilon n}`$，从而**无平方因子部分 $`u_n \gg_\varepsilon 2^{(1-2\varepsilon)n} \to \infty`$ 指数爆炸**，其素因子给出无穷多非 Wieferich 素数（用分圆多项式 $`\Phi_n(2)`$ 细化即得 $`\ge c\log x`$ 个 $`p \le x`$）。

---

### 2.3 严格检验 A：`abc` / Vojta / Granville (1998) 能否控制伯努利数分子无平方因子部分、非 Wolstenholme 素数或正则素数？

**结论：完全不能！** 存在**三重不可逾越的数学障碍**，任何声称“由 `abc` 可仿照 Silverman 推出 $`\mathrm{num}(B_{2k})`$ 无平方因子部分趋于无穷，进而推出无穷多非 Wolstenholme 素数或正则素数”的论证均为**伪证**。严格证明如下：

#### 障碍一：伯努利数分子缺乏低根基伴随加法三项式（无法用 `abc` 压缩强幂部分）
设 $`B_{2k} = (-1)^{k-1} \frac{N_{2k}}{D_{2k}}`$（$`N_{2k} = |\mathrm{num}(B_{2k})|`$, $`D_{2k} = \mathrm{den}(B_{2k})`$, $`\gcd(N_{2k}, D_{2k})=1`$）。由 Stirling 公式与 von Staudt–Clausen 定理：
```math
\log N_{2k} = 2k \log k - 2k\log(\pi e) + \log D_{2k} + O(\log k) \asymp 2k \log k, \qquad \log D_{2k} = \sum_{(\ell-1)\mid 2k} \log \ell \le O(k).
```
考察伯努利数满足的所有基本算术恒等式：
1. **von Staudt–Clausen 整部恒等式**：$`B_{2k} + \sum_{(p-1)\mid 2k} \frac{1}{p} = I_{2k} \in \mathbb{Z}`$，通分得互素三项式
   ```math
   N_{2k} + (-1)^{k-1} \widetilde{D}_{2k} = (-1)^{k-1} I_{2k} D_{2k}, \qquad \widetilde{D}_{2k} := \sum_{(p-1)\mid 2k} \frac{D_{2k}}{p}.
   ```
   其中 $`|\widetilde{D}_{2k}| \le D_{2k} \log(2k) = \exp(O(k))`$，但右侧第三项中的**整数部分 $`|I_{2k}| \sim \frac{N_{2k}}{D_{2k}} = \exp\bigl(2k\log k + O(k)\bigr)`$ 是一个与 $`N_{2k}`$ 同量级的算术黑箱整数**！即便在最极端假想情形下 $`N_{2k} = p_0^{e_0}`$ 是一个纯粹的高次素幂（无平方因子部分为 $`1`$，$`\mathrm{rad}(N_{2k}) = p_0`$ 极小），只要 $`\mathrm{rad}(I_{2k})`$ 具有正常大小 $`\approx |I_{2k}|`$，总根基就满足
   ```math
   \mathrm{rad}\bigl(N_{2k} \cdot \widetilde{D}_{2k} \cdot I_{2k} D_{2k}\bigr) \ge \mathrm{rad}(I_{2k}) \approx \frac{N_{2k}}{D_{2k}} = N_{2k}^{1 - O(1/\log k)} = N_{2k}^{1 - o(1)},
   ```
   **无需 $`N_{2k}`$ 贡献任何无平方因子，`abc` 不等式 $`N_{2k} \ll_\varepsilon \mathrm{rad}(\cdots)^{1+\varepsilon}`$ 就已经被右端伴随整数 $`I_{2k}`$ 平凡满足！**
2. **Voronoï 同余与幂和恒等式**：对任意互素底数 $`a \ge 2`$，Voronoï 关系为 $`(a^{2k}-1) N_{2k} = (-1)^{k-1} 2k a^{2k-1} D_{2k} \sum_{m=1}^{a-1} m^{2k-1} \dots + M \cdot Q_{2k}`$，或 Faulhaber 幂和恒等式 $`\sum_{m=1}^{M-1} m^{2k} = \frac{B_{2k+1}(M)}{2k+1}`$。在所有此类等式中，凡使某一项仅含 $`N_{2k}`$ 与有界底幂因子（如 $`a^{2k}-1 = \exp(O(k))`$）的变形，另一侧必然包含阶乘增长高度 $`\exp(2k\log k)`$ 的商整数 $`Q_{2k}`$，其根基无法预控。
3. **Granville (1998, *IMRN*, "ABC allows us to count squarefrees") 的适用边界**：Granville 定理利用 Belyi 映射 $`\phi: \mathbb{P}^1 \to \mathbb{P}^1`$ 将无重根整系数多项式 $`f(x) \in \mathbb{Z}[x]`$ 的临界值与零点投射到 $`\{0,1,\infty\}`$，对自变量 $`n \to \infty`$ 应用 `abc` 控制 $`f(n)`$ 的无平方因子部分。在该机制中，**Belyi 映射的次数 $`D_\phi`$ 与 `abc` 常数指数依赖于 $`\deg f`$**，仅当多项式 $`f`$ **固定**而 $`n \to \infty`$（高度 $`O(\deg f \cdot \log n)`$）时有效；而序列 $`N_{2k}`$ 的下标 $`2k`$ 是**微分/递推阶数**而非固定多项式的求值点，其对数高度 $`\asymp 2k\log k`$ 随阶数超线性爆炸，不存在固定次数的 Belyi 投影。

#### 障碍二（更深层的致命断链）：一阶整除 vs 二阶整除 —— 即便假定所有 $`\mathrm{num}(B_{2k})`$ 完全无平方因子（Squarefree），也推不出非 Wolstenholme 素数或正则素数！
退一万步：假设我们拥有比 `abc` 强得多的神谕，直接告诉我们**每一个伯努利数分子 $`\mathrm{num}(B_{2k})`$ 都是完全无平方因子的（squarefree，即对一切 $`p, 2k`$ 有 $`v_p(\mathrm{num}(B_{2k})) \in \{0, 1\}`$；注：截至目前数学界确实从未发现过不规则素数平方因子 $`p^2 \mid \mathrm{num}(B_{2k}/(2k))`$，参见 Kellner 2007）**。这能否推出“无穷多非 Wolstenholme 素数”或“无穷多正则素数”？

**严格反证（模型相容性检验）**：**完全不能！**
1. **Wolstenholme 素数检测的是 $`\mathrm{num}(B_{p-3})`$ 的一阶素因子，而非平方因子！**
   尽管 Wolstenholme 素数定义为 $`\binom{2p-1}{p-1} \equiv 1 \pmod{p^4}`$，但经典的 Wolstenholme 展开式对一切素数 $`p \ge 5`$ 无条件恒成立：
   ```math
   \binom{2p-1}{p-1} - 1 \equiv -\frac{2}{3}\, p^3 B_{p-3} \pmod{p^4}.
   ```
   其中 $`p^3`$ 是组合结构对**一切**素数自带的平凡因子，模 $`p^4`$ 的第 4 个 $`p`$ 因子恰等价于 **$`v_p(\mathrm{num}(B_{p-3})) \ge 1`$（一阶整除！）**。因此，“$`\mathrm{num}(B_{p-3})`$ 无平方因子（即 $`v_p(\mathrm{num}(B_{p-3})) \le 1`$）”与“所有大素数 $`p`$ 均满足 $`v_p(\mathrm{num}(B_{p-3})) = 1`$（所有大素数皆为 Wolstenholme 素数）”在逻辑上**完全相容，毫无矛盾**！（注：在 $`\binom{2p-1}{p-1} - 1 + 1 = \binom{2p-1}{p-1}`$ 上直接用 `abc` 更是完全失效，因为右侧中心二项式系数 $`\binom{2p-1}{p-1} \asymp 4^p/\sqrt{p}`$ 由 Erdős–Granville–Ramaré–Sárközy 知含有几乎全部素数 $`p < 2p`$，其根基 $`\mathrm{rad}\binom{2p-1}{p-1} = \exp\bigl((2\log 2 + o(1))p\bigr) \approx \binom{2p-1}{p-1}`$ 本身已达最大高度，区区 $`p^4`$ 因子对高度仅改变 $`4\log p \ll 2p\log 2`$，远在 `abc` 误差 $`\varepsilon p`$ 之内！）
2. **Kummer 同余将 $`\mathrm{num}(B_{2k})`$ 的一阶素因子导向“不规则素数”而非“正则素数”！**
   取 $`\mathrm{num}(B_{2k})`$ 的任意一阶素因子 $`p \parallel \mathrm{num}(B_{2k})`$（即 $`v_p(\mathrm{num}(B_{2k})) = 1`$）：
   - 若 $`p > 2k + 3`$，则 $`2 \le 2k \le p-3`$ 且 $`p \mid \mathrm{num}(B_{2k})`$，**按定义 $`p`$ 直接就是不规则素数**！
   - 若 $`p \le 2k + 1`$，因 $`p \mid \mathrm{num}(B_{2k})`$，由 von Staudt–Clausen 定理知必有 $`(p-1) \nmid 2k`$。设 $`2k_0 \in \{2, 4, \dots, p-3\}`$ 满足 $`2k \equiv 2k_0 \pmod{p-1}`$。由 Kummer 同余：
     ```math
     \frac{B_{2k}}{2k} \equiv \frac{B_{2k_0}}{2k_0} \pmod{p\mathbb{Z}_{(p)}}.
     ```
     只要 $`p \nmid 2k`$（即 $`p`$ 不是下标 $`2k`$ 的素因子），$`v_p(B_{2k}/(2k)) = 1 > 0`$ 立即推出 $`v_p(B_{2k_0}/(2k_0)) \ge 1 \implies p \mid \mathrm{num}(B_{2k_0})`$，**$`p`$ 依然是不规则素数**！
   - 唯一满足 $`p \mid \mathrm{num}(B_{2k})`$ 却有 $`p \nmid \mathrm{num}(B_{2k_0})`$ 的情形是**重指标平凡因子 $`p \mid 2k`$ 且 $`v_p(\mathrm{num}(B_{2k})) = v_p(2k)`$**（此时 $`v_p(B_{2k}/(2k)) = 0 \implies p \nmid \mathrm{num}(B_{2k_0})`$）。然而：(i) 我们无法预先证明对任意素数 $`p`$ 都能构造 $`p \mid 2k`$ 使得 $`v_p(\mathrm{num}(B_{2k})) = v_p(2k)`$（因为恰当 $`p \mid \mathrm{num}(B_{2k_0})`$ 时，由基本阶升引理 $`v_p(B_{2k}) = v_p(2k) + v_p(B_{2k_0}/(2k_0)) \ge v_p(2k) + 1`$，此时 $`N_{2k}`$ 在 $`p`$ 处**自动出现高次幂 $`p^{v_p(2k)+1}`$**！）；(ii) 即便在某个指标 $`2k_0`$ 处排除了 $`p \mid \mathrm{num}(B_{2k_0})`$，也仅排除了 $`\frac{p-3}{2}`$ 个偶伯努利数中的**单独 1 个指标**，距离同时排除全部 $`\frac{p-3}{2}`$ 个指标相差万里！
3. **不等号方向性错位（Directional Mismatch）**：`abc` 猜想给出的是根基 $`\mathrm{rad}`$ 的**下界**（强迫整数拥有大量相异素因子），这对于构造不规则素数（寻找 $`p \mid \mathrm{num}(B_{2k})`$）是同向的；而证明正则素数无穷多需要证明存在无穷多素数 $`p`$ **避开**整除 $`\prod_{2k=2}^{p-3} \mathrm{num}(B_{2k})`$（限制落在特定区间内素因子的分布上界），与 `abc` 的控制方向完全相反。

---

### 2.4 严格检验 B：分圆单位恒等式或 $`p`$-有理域（$`p`$-Rationality）刻画能否借由数域统一 `abc` / 相对截断 Vojta 突破障碍？

这是代数数论中最具诱惑力的一条潜在迂回路线，必须给予 100% 严密的定量剖析：

#### 路线设想
1. **分圆域的 $`p`$-有理性刻画**：数域 $`F`$ 称为 $`p`$-有理域（$`p`$-rational，Movahhedi–Nguyen Quang Do 1990; Gras 2016），若其在 $`p`$ 外无分歧的极大 pro-$`p`$ 扩张群为自由 pro-$`p`$ 群。众所周知：
   - 对固定实二次域 $`F = \mathbb{Q}(\sqrt{d})`$，当 $`p \nmid 2d h_F`$ 且 $`p`$ 分裂/惰性时，$`F`$ 为 $`p`$-有理域等价于基本单位 $`\varepsilon_d`$ 满足 $`\varepsilon_d^{N(\mathfrak{p})-1} \not\equiv 1 \pmod{\mathfrak{p}^2}`$（**广义非 Wieferich 条件**！），故由数域 `abc`（Fellini–Murty `2508.08472` Theorem 1.2）立即无条件（在 `#383` 下）推出固定二次域对无穷多素数 $`p`$ 满足局部单位非 Wieferich 条件。
   - 对第 $`p`$ 分圆域 $`K_p = \mathbb{Q}(\zeta_p)`$（唯一素理想 $`\mathfrak{p}=(1-\zeta_p) \mid p`$），由于 Ax–Brumer（及 `#382`）保证 Leopoldt 猜想成立，**$`K_p`$ 为 $`p`$-有理域当且仅当 $`p \nmid h(K_p)`$，即 $`p`$ 为正则素数**！
2. **分圆单位的 Kummer–Vandiver 局部幂次判别法**：在 $`K_p^+ = \mathbb{Q}(\zeta_p)^+`$ 中，设 $`\eta_a = \zeta_p^{(1-a)/2}\frac{1-\zeta_p^a}{1-\zeta_p} \in \mathcal{O}_{K_p^+}^\times`$（$`2 \le a \le \frac{p-1}{2}`$）为基本圆单位。固定偶指标 $`2 \le 2k \le p-3`$，取整数代表元 $`c_a \in \{0,\dots,p-1\}`$ 满足 $`c_a \equiv a^{-2k} \pmod p`$，构造 $`\omega^{2k}`$-特征投影圆单位
   ```math
   \alpha_{p,2k} := \prod_{a=2}^{(p-1)/2} \eta_a^{c_a} \in \mathcal{O}_{K_p^+}^\times.
   ```
   设 $`\mathfrak{p}_+ = \mathfrak{p} \cap \mathcal{O}_{K_p^+} = (\pi_+)`$（其中 $`\pi_+ = (1-\zeta_p)(1-\zeta_p^{-1})`$，$`(p) = \mathfrak{p}_+^{(p-1)/2}`$，绝对范数 $`\mathrm{Nm}(\mathfrak{p}_+) = p`$）。由经典的局部对数展开（Washington Theorem 8.2 / Theorem 5.36；亦见 Chocian `2607.23177` Theorem 7.1）：
   - $`\alpha_{p,2k} \equiv 1 + \kappa_{2k} \frac{B_{2k}}{2k} \pi_+^k \pmod{\pi_+^{k+1}}`$（其中 $`\kappa_{2k} \in \mathbb{F}_p^\times`$ 为显式非零常数）；
   - **正则分支（$`p \nmid \mathrm{num}(B_{2k})`$）**：$`v_{\mathfrak{p}_+}(\alpha_{p,2k} - 1) = k`$；
   - **不规则分支（$`p \mid \mathrm{num}(B_{2k})`$）**：首项消失，$`\alpha_{p,2k}`$ 在完备化域 $`\mathbb{Q}_p(\zeta_p)^+`$ 中成为**局部 $`p`$ 次幂**（模更高阶过滤），从而产生**高达 $`\frac{p-1}{2}`$ 阶的局部重数跳升**：
     ```math
     v_{\mathfrak{p}_+}(\alpha_{p,2k} - 1) \ge k + \frac{p-1}{2} !
     ```

**核心拷问**：不规则条件 $`p \mid B_{2k}`$ 既然让整体单位差 $`\alpha_{p,2k} - 1`$ 在素理想 $`\mathfrak{p}_+`$ 处凭空多出了 $`\frac{p-1}{2}`$ 重高次幂因子 $`\mathfrak{p}_+^{k + (p-1)/2} \mid (\alpha_{p,2k} - 1)`$，将三项恒等式
```math
(\alpha_{p,2k} - 1) + 1 = \alpha_{p,2k}
```
代入 `#383` 的数域统一 `abc`（`SharpHigherABC.lean`）或相对截断 Vojta 不等式（`UnboundedVojta.lean`），能否导出矛盾？

#### 定量证伪（三重精确崩塌机制）

1. **第一重崩塌：绝对对数高度的度数归一化精确抵消了 $`\frac{p-1}{2}`$ 重局部幂次！**
   - 在扩域 $`E = K_p^+`$（次数 $`D_E = [K_p^+ : \mathbb{Q}] = \frac{p-1}{2}`$）上，素理想 $`\mathfrak{p}_+`$ 的绝对范数为 $`\mathrm{Nm}(\mathfrak{p}_+) = p`$（注意 $`p`$ 在 $`K_p^+`$ 中完全分歧：$`e(\mathfrak{p}_+|p) = \frac{p-1}{2}, f(\mathfrak{p}_+|p) = 1`$！）。
   - 在 `SharpHigherABC.lean` 与 `TruncatedVojta.lean` 中，所有高度与根基均按绝对次数 $`D_E = \frac{p-1}{2}`$ 归一化。因此，$`\alpha_{p,2k} - 1`$ 在 $`\mathfrak{p}_+`$ 处多出的 $`\Delta v = \frac{p-1}{2}`$ 重高次幂，对未截断计数函数与截断计数函数 $`\mathrm{rad}_E`$ 之差（即局部高度节省量 $`\Delta h_{\mathfrak{p}_+}`$）的贡献**精确等于**：
     ```math
     \Delta h_{\mathfrak{p}_+} = \Delta v \cdot \frac{\log \mathrm{Nm}(\mathfrak{p}_+)}{[K_p^+ : \mathbb{Q}]} = \frac{p-1}{2} \cdot \frac{\log p}{(p-1)/2} = \log p !
     ```
   - 与此同时，考察三项式 $`\mathbf{a} = (\alpha_{p,2k}-1,\, 1,\, -\alpha_{p,2k})`$ 的总绝对射影高度 $`h_{\mathrm{proj}}(\mathbf{a}) = h(\alpha_{p,2k}) + O(1)`$：
     由于 $`c_a \in [0, p-1]`$ 平均大小为 $`\asymp p`$，共 $`\frac{p-3}{2}`$ 个因子，在阿基米德嵌入 $`\sigma_b`$ 下 $`\log|\sigma_b(\alpha_{p,2k})| = \sum_{a=2}^{(p-1)/2} c_a \log\left|\frac{\sin(\pi ab/p)}{\sin(\pi b/p)}\right|`$ 的典型量级为 $`\Theta(p^2)`$（对所有 $`\frac{p-1}{2}`$ 个实嵌入取平均后 $`h(\alpha_{p,2k}) = \Theta(p^2)`$；即便改取基本圆单位本身 $`\eta_2 = \zeta_p^{-1/2}(1+\zeta_p)`$ 或其 $`p-1`$ 次幂，高度亦分别为 $`h(\eta_2) = \int_0^1 \log^+|2\cos\pi\theta|\,d\theta = O(1)`$ 或 $`h(\eta_2^{p-1}) = \Theta(p)`$）。
   - 在 $`(\alpha_{p,2k}-1) + 1 = \alpha_{p,2k}`$ 中，$`1`$ 与 $`\alpha_{p,2k}`$ 均为整体单位，故对一切有限位 $`v \nmid p`$，总高度 $`h(\alpha_{p,2k}) = \Theta(p^2)`$ 中除去 $`\mathfrak{p}_+`$ 处的 $`O(\log p)`$ 贡献外，剩余的 $`\Theta(p^2) - O(\log p)`$ 全部由其他互素理想 $`\mathfrak{q} \mid (\alpha_{p,2k}-1)`$（$`\mathfrak{q} \nmid p`$）承载！若这些辅助素理想 $`\mathfrak{q}`$ 无高重幂，则
     ```math
     \mathrm{rad}_{K_p^+}(\mathbf{a}) \ge h(\alpha_{p,2k}) - \left(k + \frac{p-1}{2} - 1\right)\frac{\log p}{(p-1)/2} = h(\alpha_{p,2k}) - O(\log p).
     ```
   - 代入统一 Vojta / 数域 `abc` 不等式 $`h(\alpha_{p,2k}) \le (1+\varepsilon)\mathrm{rad}_{K_p^+}(\mathbf{a}) + \text{判别式项}`$：右侧的 $`\varepsilon \mathrm{rad}_{K_p^+}(\mathbf{a}) = \Theta(\varepsilon p^2)`$ **比局部节省的 $`\Delta h_{\mathfrak{p}_+} = \log p`$ 大出无穷倍**（$`\log p \ll \varepsilon p^2`$），不等式恒真，毫无矛盾！

2. **第二重崩塌：变动基域 $`K_p^+`$ 的对数根判别式 $`d(K_p^+)`$ 与基域代价 $`\mathrm{cost}_u(K_p^+)`$ 直接吞没 $`\log p`$！**
   - 有人或许会问：“如果不用高度 $`\Theta(p^2)`$ 的投影单位，而改用某个高度只有 $`O(\log p)`$ 的低高度圆单位组合以压小 $`\varepsilon h(\alpha)`$ 呢？”
   - 看 `SharpHigherABC.lean` (L17–25, L63) 与 `UnboundedVojta.lean` (L264–273, L299) 的精确惩罚项！分圆实子域 $`K_p^+`$ 的判别式为 $`|\Delta_{K_p^+}| = p^{(p-3)/2}`$，次数为 $`\frac{p-1}{2}`$，故其**对数根判别式**为
     ```math
     d(K_p^+) = \frac{\frac{p-3}{2} \log p}{(p-1)/2} = \frac{p-3}{p-1} \log p = \log p - O\!\left(\frac{\log p}{p}\right) !
     ```
   - 当 $`p \to \infty`$ 时，坐标比所在域 $`K_p^+`$ 对 $`\mathbb{Q}`$ 的次数 $`\frac{p-1}{2} \to \infty`$ 无界：
     - 若在 `SharpHigherABC.lean` 中选固定基域 $`F = \mathbb{Q}`$，则相对次数条件 `[ratioField ℚ a : ℚ] ≤ b` **被彻底违反**（常数 $`C(\varepsilon, b, u)`$ 在 $`b \to \infty`$ 时发散）；
     - 若选变动基域 $`F = E = K_p^+`$（使相对次数 $`= 1 \le b`$），则右侧出现基域代价项
       ```math
       C \cdot \mathrm{cost}_u(K_p^+) = C \cdot \left(\frac{p-1}{2}\right)^u \left(1 + \frac{p-3}{p-1}\log p\right) \gg p^u \log p \gg \log p !
       ```
     - **即便假设最强理想形式的经典统一数域 `abc` 猜想（$`u=0, C=1`$，无任何度数幂因子惩罚，即 $`h \le (1+\varepsilon)\mathrm{rad} + d(K_p^+) + O_\varepsilon(1)`$）**，右侧系数为 $`1`$ 的对数根判别式 $`+d(K_p^+) = \frac{p-3}{p-1}\log p`$ **在主阶上也恰好等于 $`+1 \cdot \log p`$，一分不差地把 $`\mathfrak{p}_+`$ 处不规则性带来的局部节省 $`\Delta h_{\mathfrak{p}_+} = \log p`$ 完全抵消**！（若取 $`F=\mathbb{Q}`$ 但强行放开次数限制改算相对分歧项 $`\mathrm{charge}(\mathbb{Q}, K_p^+)`$，同样有 $`\mathrm{charge}(\mathbb{Q}, K_p^+) = \frac{(p-1)/2 - 1}{(p-1)/2}\log p = d(K_p^+) \approx \log p`$，因为对数根判别式在驯分歧处本来就源于相对分歧除子！）

3. **第三重崩塌：辅助分裂素理想 $`\mathfrak{q} \nmid p`$ 与 $`q`$-正则性的彻底代数解耦！**
   - 在 Silverman 针对固定域 $`K`$（判别式 $`d(K)=O(1)`$ 固定！）和固定底 $`\alpha \in \mathcal{O}_K`$ 的证明中，$`p \to \infty`$ 跑遍**同一个固定数域 $`K`$ 的无穷多个素理想**；反设“$`K`$ 只有有限多个非 Wieferich 素理想”，则 $`\alpha^n - 1`$ 的**几乎所有**素理想因子 $`\mathfrak{q}`$ 同时具有重数 $`\ge 2`$，使全局根基折半 $`\mathrm{rad}_K \le \frac{1}{2} h(\alpha^n) + O(1)`$，击穿固定常数 $`d(K)`$。
   - 而在分圆域族 $`\{K_p^+\}_{p \text{ prime}}`$ 中，每个素数 $`p`$ 居住在**各自独立的数域 $`K_p^+`$** 中！对 $`\alpha_{p,2k} - 1 \in \mathcal{O}_{K_p^+}`$ 的其他素理想因子 $`\mathfrak{q} \mid (\alpha_{p,2k}-1)`$（位于有理素数 $`q \neq p`$ 之上），“$`q`$ 本身也是不规则素数（即 $`K_q^+`$ 的类数被 $`q`$ 整除）”**丝毫不会推出 $`\mathfrak{q}^2 \mid (\alpha_{p,2k}-1)`$**——因为 $`\alpha_{p,2k}`$ 是导子 $`p`$ 的圆单位而非导子 $`q`$ 的圆单位，在 $`\mathcal{O}_{K_p^+}/\mathfrak{q}^2 \cong \mathbb{Z}_q[\zeta_p]^+/(q^2)`$ 中它与 $`B_{2j} \bmod q`$ 没有任何局部 Kummer 同余关系！因此辅助素理想 $`\mathfrak{q}`$ 依然保持一阶无平方因子，全局根基不会折半。

---

## 第三部分：重大新定理条件蕴含链深度检验 II —— `ERH` + `p-adic Schanuel` 的新界与算术边界

### 3.1 `lsernau/grh-lean` 与 `openai/math` Families `#382`, `#384` 形式化定理提取

根据本地核验源码 `references/openai_docs/382.md`、`384.md`、`PadicLogarithms.lean` 及 `grh_lean_tree.json`：
- **广义与扩张黎曼猜想（ERH，`384.md` & `ExtendedRiemannHypothesis.lean` & `HeckeArtin.lean`）**：对任意数域 $`K`$，Dedekind zeta 函数 $`\zeta_K(s)`$、本原 Dirichlet $`L`$-函数 $`L(s,\chi)`$、数域上有限阶 Hecke $`L`$-函数在开临界带 $`0 < \mathrm{Re}(s) < 1`$ 内全纯，且所有零点（及 Artin $`L`$-函数在临界带内的全部零点与极点）均满足 $`\mathrm{Re}(s) = 1/2`$。
- **$`p`$-进 Schanuel 定理及其代数对数推论（`382.md` & `PadicLogarithms.lean`）**：
  1. *全形式* $`p`$*-进 Schanuel*：对每个素数 $`p`$ 及 $`\mathbb{C}_p`$ 指数收敛开圆盘内 $`\mathbb{Q}`$-线性无关的 $`z_1,\dots,z_n`$，$`\mathrm{tr.deg}_{\mathbb{Q}} \mathbb{Q}(z_1,\dots,z_n,\exp_p(z_1),\dots,\exp_p(z_n)) \ge n`$。
  2. *代数数* $`p`$*-进对数的代数无关性与关系理想（`algebraicIndependent_logarithms` L38–41 & `logarithmRelationIdeal` L45–51）*：规范化 $`\log_p(p)=0`$。非零代数数的 $`\mathbb{Q}`$-线性无关 $`p`$-进对数在 $`\overline{\mathbb{Q}} \subset \mathbb{C}_p`$ 上**代数无关**；一般非零代数数元组 $`(a_i)_{i\in\iota}`$ 的 $`p`$-进对数在 $`\overline{\mathbb{Q}}[X_i]`$ 中的多项式关系理想，精确由满足 $`(\prod_i a_i^{n_i})^m = p^z`$ ($`m \in \mathbb{Z}_{>0}, z \in \mathbb{Z}`$) 的有理线性齐次关系 $`\sum_i n_i X_i`$ 生成。
  3. *整系数多项式在独立* $`p`$*-进对数处的定量下界（`logarithmMeasure` L54–61）*：对固定素数 $`p`$、固定非零代数数元组 $`\mathbf{a} = (a_1,\dots,a_s)`$（满足 $`\log_p a_i`$ 在 $`\mathbb{Q}`$ 上线性无关）及固定次数上界 $`k \ge 2`$，存在 $`C > 0`$ 与 $`H_0 \in \mathbb{R}`$，使得对一切 $`H \ge H_0`$ 及满足 $`A \neq 0`$、$`\deg A \le k`$、$`\max \|A.\text{coeff}\| \le H`$ 的多元整系数多项式 $`A \in \mathbb{Z}[X_1,\dots,X_s]`$，有 $`A(\log_p \mathbf{a}) \neq 0`$ 且
     ```math
     -\log_2 \bigl\|A(\log_p a_1, \dots, \log_p a_s)\bigr\|_p \le 2^{(\log_2 H)^C}.
     ```
  4. *任意数域的 Leopoldt 定理与 Gross–Kuz'min 定理（`leopoldt` L79–85 & `grossKuzmin_localNormLog` L93–105）*：对任意数域 $`F`$ 与任意素数 $`p`$，基本单位嵌入的 $`p`$-进对数矩阵之秩精确等于 $`\mathrm{rank}_{\mathbb{Z}} \mathcal{O}_F^\times`$（Leopoldt 缺陷 $`\delta_{F,p} = 0`$）；$`F`$ 的 $`p`$-单位在 $`p`$ 上方各素理想处的局部范数 $`p`$-进对数张成和为零超平面 $`\{\mathbf{x} \in \mathbb{Q}_p^{S_p} : \sum_{v\mid p} x_v = 0\}`$；此外对全实域上的全奇 Artin 表示证明了关联 $`p`$-进 $`L`$-函数在 $`s=0`$ 处的零点阶与 Gross 首项公式（`OPENAI_CONTENTS.md` L9389）。

---

### 3.2 `ERH` 对分圆域相对类数 $`h_p^-`$、广义伯努利数 $`B_{1,\chi}`$ 与特征块阶给出的全新精确界

在 ERH 成为定理后，分圆域解析数论中长期受制于潜在 Landau–Siegel 异常实零点（针对 $`p \equiv 3 \pmod 4`$ 的奇二次特征 $`\chi_{-p}`$）的非有效下界被彻底扫除，获得以下此前无条件无法企及的精确有效界：

#### 新界 1：分圆相对类数 $`h_p^-`$（Kummer 第一因子）的双侧有效紧夹逼
设主阶函数 $`G(p) := 2p \left(\frac{p}{4\pi^2}\right)^{\frac{p-1}{4}}`$，Kummer 比 $`R(p) := \frac{h_p^-}{G(p)} = \prod_{\chi(-1)=-1} L(1,\chi)`$。
- **此前无条件状态**：上界需附带慢发散因子 $`(\log p)\ell(p)`$（无 Siegel 零点时）或 $`(\log p)^2 \ell(p)`$；而**下界**受 Siegel 零点 $`\beta_0`$ 干扰，含有指数积分因子 $`e^{-E_1(1-\beta_0)}`$，无条件仅能得到非有效下界 $`R(p) \gg_\varepsilon p^{-\varepsilon}`$（有效下界损失高达 $`p^{-1/2}`$ 量级）。
- **ERH 确立后的最新有效双侧界**：结合 Kandhil, Languasco, Moree, Saad Eddin 与 Sedunova (*J. Math. Anal. Appl.*, `arXiv:2402.13829`, Theorem 1(3) & Remark 2；本地核验源码 `Kumratio-revision.tex` L375–402)，对一切充分大的有效可计算素数 $`p \ge q_1`$，无条件（现由 `#384` 解除假设）成立：
  ```math
  \frac{1}{e^{0.39} \log p} < \frac{h_p^-}{2p \left(\frac{p}{4\pi^2}\right)^{\frac{p-1}{4}}} < e^{0.39} \log p \qquad \bigl(e^{0.39} \approx 1.47698\bigr).
  ```
  相应地，通过 Vandiver 不等式 $`p^{i(p)} \le p^{v_p(h_p^-)} \le h_p^-`$，不规则指数与 Seki 最小非消失余指标 $`\eth_p \le 2i(p)+3`$ 的全局有效确定性上界从经典 Feng (1982) 分母常数 $`31.997`$ 收紧至理论渐近常数 $`4\pi^2 \approx 39.4784`$：
  ```math
  i(p) \le v_p(h_p^-) \le \frac{p-1}{4}\left(1 - \frac{\log(4\pi^2)}{\log p}\right) + 1 + \frac{\log\log p + 0.39}{\log p}.
  ```
  同时对极大实子域 $`K_p^+`$，偶特征乘积 $`\prod_{\chi\neq 1\text{ even}} L(1,\chi) = \frac{2^{(p-3)/2} h_p^+ R_\infty(E_p^+)}{p^{(p-3)/4}}`$ 亦摆脱 Siegel 零点，双侧有效锁定于 $`(\log p)^{\pm O(1)}`$。

#### 新界 2：全体奇本原特征广义伯努利数 $`|B_{1,\chi}|`$ 的双侧有效 $`\sqrt{p}(\log\log p)^{\pm 1}`$ 夹逼
对任意模 $`p`$ 奇本原特征 $`\chi`$，解析函数方程给出 $`|B_{1,\chi}| = \frac{\sqrt{p}}{\pi} |L(1,\chi)|`$。
- **此前无条件状态**：上界为 $`|B_{1,\chi}| \ll \sqrt{p}\log p`$；下界对奇二次特征（$`p \equiv 3 \pmod 4`$ 时 $`-B_{1,\chi_{-p}} = h(\mathbb{Q}(\sqrt{-p}))`$）有效界仅为 $`\gg (\log p)^{1-\varepsilon}`$（Goldfeld–Gross–Zagier），损失整整 $`\sqrt{p}`$ 阶！
- **ERH 确立后的最新有效双侧界**：由 Littlewood (1928) 与 Lamzouri–Li–Soundararajan (2015) 在 GRH 下的精确极值估计，对**一切**模 $`p`$ 奇本原特征 $`\chi`$ 一致有效地成立：
  ```math
  \left(\frac{\pi}{12 e^\gamma} + o(1)\right) \frac{\sqrt{p}}{\log\log p} \le |B_{1,\chi}| \le \left(\frac{2 e^\gamma}{\pi} + o(1)\right) \sqrt{p} \log\log p,
  ```
  其中 $`\frac{\pi}{12 e^\gamma} \approx 0.14700`$，$`\frac{2 e^\gamma}{\pi} \approx 1.13386`$。

#### 新界 3：类群分式大指标特征块的一致无例外上界（补充 Guo–Tao 2026 的例外集盲区）
将上述新界 2 代入 Guo–Tao (`arXiv:2609.13932` Lemma 3.3) 的广义伯努利范数正整数公式 $`G_{d,p} = \mathrm{Nm}_{\mathbb{Q}(\zeta_d)/\mathbb{Q}}(B_{1,\psi_p^{-1}}) = \left(\frac{p}{\pi^2}\right)^{\varphi(d)/2} \prod_{a\in U_d} L(1,\psi_p^a) \in \mathbb{Z}_{>0}`$（其中 $`d \ge 4`$ 为偶数，$`p \equiv d+1 \pmod{2d}`$，$`N = (p-1)/d > 1`$ 为奇数）：
- 在 ERH 下，对**每一个**满足 $`p \equiv d+1 \pmod{2d}`$ 的素数 $`p`$（**无任何例外集！**），有
  ```math
  0 < G_{d,p} \le p^{\frac{\varphi(d)}{2}} \left(\Bigl(\frac{2e^\gamma}{\pi} + o(1)\Bigr)\log\log p\right)^{\varphi(d)}.
  ```
- 只要特征阶 $`d`$（允许随 $`p`$ 增长！）满足 **$`\varphi(d) \le \frac{(1-\varepsilon)\log p}{\log\log\log p}`$**，右侧附加因子就严格小于 $`p^{1-\varepsilon/2} < p`$，从而因 $`G_{d,p} \in \mathbb{Z}_{>0}`$ 强迫 $`v_p(G_{d,p}) \le \frac{\varphi(d)}{2}`$！即对**一切充分大素数 $`p`$ 无例外地成立**：
  ```math
  \left|\bigoplus_{a \in U_d} A_p(\omega^{a(p-1)/d})\right| \le p^{\frac{\varphi(d)}{2}}, \qquad r_p\!\left(\bigoplus_{a \in U_d} A_p(\omega^{p - a(p-1)/d})\right) \le \frac{\varphi(d)}{2}.
  ```
- **为什么单靠 ERH 仍不能对“所有 $`p`$”再减 $`1`$（即压到 $`\frac{\varphi(d)}{2}-1`$）乃至推出正则素数？**
  要得到 $`v_p(G_{d,p}) \le \frac{\varphi(d)}{2} - 1`$，必须排除正实数 $`\frac{G_{d,p}}{p^{\varphi(d)/2}} = \pi^{-\varphi(d)} \prod_{a\in U_d} L(1,\psi_p^a)`$ 落入正整数集 $`\mathbb{Z}_{>0}`$。对唯一满足 $`\varphi(d)=1`$ 的二次奇特征 $`d=2`$ ($`p \equiv 3 \pmod 4`$)，$`m_2 = 1/2`$，确实有 $`|B_{1,\chi_{-p}}| \le 1.134\sqrt{p}\log\log p < p \implies p \nmid B_{1,\chi_{-p}}`$（对应经典的 Cauchy 定理 $`p \nmid B_{(p+1)/2}`$，早已无条件成立！）。但只要 $`d \ge 4`$（如 $`d=4, \varphi(d)=2, m_4=1`$），ERH 给出的波动窗口为
  ```math
  \frac{0.0216}{(\log\log p)^2} \le \frac{G_{4,p}}{p} \le 1.286 (\log\log p)^2.
  ```
  由于上界 $`1.286 (\log\log p)^2 \to \infty`$ 跨越了 $`1, 2, \dots \in \mathbb{Z}_{>0}`$，阿基米德绝对值界**无法阻止该实数在稀疏素数上精确命中某个小正整数 $`1, 2, \dots`$**（事实上自然界中客观存在满足 $`p \mid \mathrm{num}(B_{(p-1)/4})\mathrm{num}(B_{3(p-1)/4})`$ 的不规则素数，在那些素数上 $`\frac{G_{4,p}}{p}`$ 确实是正整数！）。至于全体 $`\frac{p-3}{2}`$ 个奇特征的总乘积 $`h_p^- \asymp \left(\frac{p}{4\pi^2}\right)^{(p-1)/4}`$，其体积高达 $`p^{p/4}`$，更是远远超过单个 $`p`$ 的阈值，阿基米德大小完全无法探测 $`p \mid h_p^-`$ 与否。

---

### 3.3 `p-adic Schanuel` 猜想对圆单位 $`p`$-进调节子、Leopoldt 缺陷的新界及“超越性 vs 整除性”边界

在极大实分圆域 $`K_p^+ = \mathbb{Q}(\zeta_p)^+`$ 中，设 $`E_p^+ = \mathcal{O}_{K_p^+}^\times`$ 为整体单位群，$`C_p^+`$ 为分圆单位群（Sinnott 指数定理给出 $`[E_p^+ : C_p^+] = h_p^+`$）。结合 Leopoldt $`p`$-进类数公式与显式分圆单位 $`p`$-进对数求和（Washington Theorem 5.24 & Theorem 8.2），有核心恒等式链：
```math
\frac{R_p(C_p^+)}{R_p(E_p^+)} = h_p^+, \qquad \frac{R_p(C_p^+)}{\sqrt{d(K_p^+)}} = \frac{h_p^+ R_p(E_p^+)}{p^{(p-3)/4}} = \pm 2^{-\frac{p-3}{2}} \prod_{k=1}^{(p-3)/2} L_p(1, \omega^{2k}),
```
其中每个非平凡偶特征因子由圆单位 $`p`$-进对数显式表出：
```math
L_p(1, \omega^{2k}) = -\frac{\tau(\omega^{2k})}{p} \sum_{a=1}^{p-1} \omega^{-2k}(a) \log_p(1 - \zeta_p^a) = -\frac{\tau(\omega^{2k})}{p} \sum_{a=2}^{(p-1)/2} \bigl(\omega^{-2k}(a) - 1\bigr) \cdot 2\log_p \eta_a \qquad \bigl(1 \le k \le \tfrac{p-3}{2}\bigr).
```

#### `p-adic Schanuel` (`#382`) 带来的三项历史性突破
1. **任意非阿贝尔数域上的 Leopoldt 缺陷与 Gross–Kuz'min 缺陷彻底清零**：虽然阿贝尔数域（如 $`K_p^+`$）上的 Leopoldt 猜想早已由 Ax (1965) 与 Brumer (1967) 借助 $`p`$-进 Baker 线性对数型解决，但一旦从 $`K_p`$ 向上作非阿贝尔 Kummer 扩张（如研究 Vandiver 猜想或 Greenberg 猜想时关键的分圆单位根扩张 $`L = K_p(\eta_a^{1/p})`$、或 Hilbert 类域塔中的非阿贝尔中间层），经典 Baker–Brumer 方法因 Galois 群非交换使行列式变成高次多元多项式而彻底失效！`PadicLogarithms.lean` 中的 `leopoldt` 与 `grossKuzmin_localNormLog` **首次在一切非阿贝尔数域和一切素数 $`p`$ 上无条件清零了 Leopoldt 缺陷 $`\delta_{L,p} = 0`$ 与 Gross–Kuz'min 缺陷**，使得非阿贝尔 Iwasawa 理论及全奇高维 Artin 表示的 $`p`$-进 $`L`$-函数在 $`s=0`$ 处的零点阶与 Gross 首项公式成为无条件定理。
2. **圆单位 $`p`$-进对数与全部 $`(p-3)/2`$ 个偶特征 $`p`$-进 $`L`$-值的联合代数无关性（满超越度 $`\frac{p-3}{2}`$）**：
   - 在 $`K_p^+`$ 中，基本圆单位在各实嵌入下的像 $`\bigl\{\sigma_b(\eta_a)\bigr\}`$ 张成秩为 $`r = \frac{p-3}{2}`$ 的乘法群。经有限维 $`\overline{\mathbb{Q}}`$-线性可逆的 Fourier–Frobenius 对角化变换，它们张成的线性空间基底恰为上述 $`r = \frac{p-3}{2}`$ 个非零特征对数和 $`\mathcal{L}_{2k} := \sum_{a=1}^{p-1} \omega^{-2k}(a)\log_p(1-\zeta_p^a) = -\frac{p}{\tau(\omega^{2k})} L_p(1, \omega^{2k})`$（$`1 \le k \le \frac{p-3}{2}`$）。
   - 由于 $`C_p^+`$ 在 $`E_p^+`$ 中指数有限（$`= h_p^+`$）且 Leopoldt 行列式 $`\det \neq 0`$，这 $`r = \frac{p-3}{2}`$ 个特征对数和 $`\mathcal{L}_2, \mathcal{L}_4, \dots, \mathcal{L}_{p-3}`$ 在 $`\overline{\mathbb{Q}}`$（从而在 $`\mathbb{Q}`$）上线性无关！
   - 应用 `PadicLogarithms.lean` 的 `algebraicIndependent_logarithms`（L38–41），立即获得此前 Baker–Brumer 理论完全无法企及的超越数论定理：
     ```math
     \mathrm{tr.deg}_{\overline{\mathbb{Q}}}\, \overline{\mathbb{Q}}\Bigl(\tau(\omega^{-2}) L_p(1,\omega^2),\; \tau(\omega^{-4}) L_p(1,\omega^4),\; \dots,\; \tau(\omega^{-(p-3)}) L_p(1,\omega^{p-3})\Bigr) = \frac{p-3}{2} !
     ```
     （注：此处配以高斯和 $`\tau(\omega^{-2k}) \in \overline{\mathbb{Q}}^\times`$，满足 $`\tau(\omega^{2k})\tau(\omega^{-2k}) = p`$）。特别地，归一化圆单位 $`p`$-进调节子 $`\frac{R_p(C_p^+)}{\sqrt{d(K_p^+)}} = \frac{h_p^+ R_p(E_p^+)}{\sqrt{d(K_p^+)}}`$ **不仅非零，而且必为 $`\mathbb{C}_p`$ 中的超越数**，不同偶特征 $`L_p(1,\omega^{2k})`$ 之间不存在任何非平凡 $`\overline{\mathbb{Q}}`$-系数多项式代数关系！
3. **固定 $`(p, k)`$ 下多项式求值的定量超越度量**：由 `logarithmMeasure`（L54–61），对固定素数 $`p`$，若取 $`\frac{p-3}{2}`$ 个 $`\mathbb{Q}`$-线性无关的圆单位对数基 $`x_1,\dots,x_r`$，则对任意总次数 $`\le d`$、整系数绝对值 $`\le H`$（$`H \ge H_0(p, d)`$）的非零整系数多项式 $`A \in \mathbb{Z}[X_1,\dots,X_r]`$，其 $`p`$-进赋值存在显式双指数型上界：
   ```math
   v_p\bigl(A(x_1,\dots,x_r)\bigr) \le \frac{2^{(\log_2 H)^C}}{\log_2 p}.
   ```

#### 严格边界剖析：为什么 `p-adic Schanuel` + `logarithmMeasure` 无法阻止不规则性（$`v_p(L_p(1,\omega^{2k})) \ge 1`$）？

1. **超越性（$`v_p < +\infty`$）与单位性（$`v_p = 0`$）的本质范畴区分**：
   由 Iwasawa 幂级数在 $`s=1`$ 与 $`s=0`$ 处的模 $`p`$ 同余（Washington Proposition 5.14 & Corollary 5.15）：
   ```math
   L_p(1, \omega^{2k}) \equiv L_p(0, \omega^{2k}) = -\bigl(1 - \omega^{2k-1}(p)\bigr) B_{1, \omega^{2k-1}} \equiv -\frac{B_{2k}}{2k} \pmod{p\mathbb{Z}_p} \qquad (2 \le 2k \le p-3).
   ```
   因此：
   ```math
   p \text{ 是正则素数} \iff \forall\, 1 \le k \le \frac{p-3}{2},\; v_p\bigl(L_p(1, \omega^{2k})\bigr) = 0 \iff v_p\!\left(\frac{R_p(C_p^+)}{\sqrt{d(K_p^+)}}\right) = 0.
   ```
   `p-adic Schanuel` 确立的代数无关性保证每个 $`\tau(\omega^{-2k}) L_p(1,\omega^{2k})`$ 位于 $`\mathbb{C}_p \setminus \overline{\mathbb{Q}}`$（特别地不等于 $`0`$，即 $`v_p < +\infty`$）；但 $`\mathbb{Z}_p`$ 的极大理想 $`p\mathbb{Z}_p`$ 是一个**不可数、满超越度的开圆盘**，里面充满了无穷多组代数无关的超越 $`p`$-进整数！例如对最小不规则素数 $`p = 37, 2k = 32`$，$`37 \mid \mathrm{num}(B_{32})`$，故 $`L_{37}(1, \omega^{32}) \in 37\mathbb{Z}_{37}`$ **真实满足 $`v_{37}\bigl(L_{37}(1,\omega^{32})\bigr) = 1 \ge 1`$，同时它又确确实实是由 `#382` 保证的超越 $`37`$-进数**！任何企图从超越性或代数无关性直接推出 $`v_p = 0`$ 的推理，都会被 $`p=37`$ 当场证伪。
2. **`logarithmMeasure` 的量词非一致性与高维退化**：
   在 `PadicLogarithms.lean` (L55–60) 中，存在量词 $`\exists C > 0, \exists H_0 \in \mathbb{R}`$ 出现在全称量词 $`\forall p, \forall \iota, \forall \mathbf{a}, \forall k`$ **之后**！而在分圆调节子行列式 $`R_p(C_p^+) = \det\bigl(\log_p \sigma_b(\eta_a)\bigr)`$ 中，素数 $`p`$ 在变、变元个数 $`|\iota|`$ 与行列式多项式次数 $`k = \frac{p-3}{2}`$ 随 $`p`$ 线性增长，而多项式系数恒为 $`\pm 1`$（即 $`H = 1`$ 固定，并不满足 $`H \ge H_0(p,\mathbf{a},k) \to \infty`$！）。因此 `logarithmMeasure` 对随 $`p`$ 变动的 $`v_p\bigl(R_p(C_p^+)/\sqrt{d(K_p^+)}\bigr)`$ 不提供任何一致上界。即便对单个因子 $`L_p(1,\omega^{2k})`$ 改用显式一致的 Kunrui Yu（于坤瑞 1998/2007）$`p`$-进对数线性型下界，在 $`\frac{p-1}{2}`$ 个变元、扩域次数 $`p-1`$ 下的界亦为指数级 $`(Cp)^{Cp}`$，远弱于由 `ERH` 相对类数公式结合 Mazur–Wiles 主猜想给出的 $`v_p(h_p^-) < \frac{p}{4}`$（或 Jin–Lee `2612.21305` 对幂级数首项度 $`\lambda_\theta < (m^2/\varphi(p-1))^{\varphi(p-1)/2}`$ 的代数范数界）。

---

## 第四部分：面向攻克“正则素数无穷多”与“Siegel $`e^{-1/2}`$ 密度猜想”的战略评估与可迁移路线图

通过上述对最新文献源码与三大新定理的全面解剖，我们可以清晰地绘制出当前通往“正则素数无穷多”的技术地形图——明确**哪些方向是死胡同（避免无效投入）**，**哪些中间里程碑已具备破局条件（可立即推进）**，以及**终极核心障碍需要何种新数学工具**。

```mermaid
flowchart TD
    subgraph DeadEnds["已严格证伪的直通路径（死胡同）"]
        A1["有理 abc / Granville Belyi 法<br/>作用于 num(B_2k)"] -->|"障碍：无低根基三项式 + 一阶因子反指不规则"| X1["无法获正则素数"]
        A2["数域统一 abc / UnboundedVojta<br/>作用于 K_p^+ 投影圆单位"] -->|"障碍：2/(p-1) 归一化使局部跳升仅 log p<br/>被根判别式 d(K_p^+) ≈ log p 精确吞没"| X1
        A3["p-adic Schanuel + logarithmMeasure<br/>作用于圆单位调节子 R_p(C_p^+)"] -->|"障碍：超越性 v_p < ∞ ≠ 单位性 v_p = 0<br/>且度量常数非一致于变动的 p"| X1
    end

    subgraph NewBreakthroughs["2026 已打通的两大无条件新引擎"]
        B1["Matsusaka-Bachmann 行列式法<br/>(2611.36287 / 2612.09531)<br/>固定有理矩阵 K_m + 模 p 低秩外积分解"] --> M1["已攻克：无穷多非 Wolstenholme (p ∤ B_{p-3})<br/>与无穷多非 Wieferich 素数"]
        B2["Chen-Ono 乘积体积法 (2602.05090)<br/>+ Guo-Tao 随机 Euler 乘积法 (2609.13932)"] --> M2["已攻克：2k ≤ √p/(log p)^α 密度 1 正则<br/>与大指标 N=(p-1)/d (d=4,6) 密度 1 消失"]
    end

    subgraph NextTargets["可立即迁移攻克的下一代中间里程碑"]
        M1 -->|"改造：构造消去低阶奇极点 c_3+d_3=0<br/>的正交有理函数子空间"| T1["目标 1：单独攻克 Z_A(2j+1) ≠ 0<br/>(无穷多 p ∤ B_{p-5}, ..., B_{p-2r-1})<br/>及尾部多指标联合非整除"]
        M2 -->|"改造：注入已证定理 ERH (#384)<br/>消除 X^{1/2} 例外集并缩短 Euler 截断 y"| T2["目标 2：将 Guo-Tao 密度 1 特征块界<br/>从固定常数 d 推进至增长阶 d(p) → ∞"]
    end

    T1 & T2 -->|"终极鸿沟：从 o(p) 个指标跨越至全部 (p-3)/2 个指标<br/>需解决变动模 p 上的短区间双线性型 / 联合模 p 筛法"| GOAL["终极目标：无穷多正则素数<br/>与 Siegel e^{-1/2} 密度猜想"]
```

### 4.1 立即可行的三大迁移改造方向

1. **改造 Matsusaka–Bachmann 行列式法：用“低阶残数核消元（Subspace Annihilation of Lower Odd Poles）”攻克高阶余指标 $`p \nmid \mathrm{num}(B_{p-5}), \dots, \mathrm{num}(B_{p-2r-1})`$**：
   - 如 1.3(C) 所剖析，Bachmann 矩阵直接升阶至 $`r,s \in \{1,2,3\}`$ 时，阻碍单独证明 $`Z_{\mathcal{A}}(5) \neq 0`$ 的唯一障碍是模 $`p`$ 主体和中残留了满秩矩阵 $`\kappa B_{p-3} \bigl(c_3(a,r;b,s) + d_3(a,r;b,s)\bigr)`$。
   - **破局思路**：不要直接使用单项基 $`E_{a,r}(t)`$ 和 $`O_{b,s}(t)`$，而是取参数池 $`a \in \{1,\dots,Am\}`$，$`r \in \{1,2,3\}`$，在有理向量空间 $`\mathrm{Span}_{\mathbb{Q}}\{E_{a,r}(t)\}`$ 与 $`\mathrm{Span}_{\mathbb{Q}}\{O_{b,s}(t)\}`$ 中选取线性组合基函数 $`\widetilde{E}_i(t), \widetilde{O}_j(t)`$，使其部分分式展开中的三阶极点残数和满足**双线性正交消失条件 $`\widetilde{c}_3(i,j) + \widetilde{d}_3(i,j) = 0`$**（例如通过在 $`\infty`$ 处施加更高阶零点 $`\widetilde{E}_i(t) = O(t^{-4})`$ 且控制二阶极点，使得 $`\widetilde{E}_i(t)\widetilde{O}_j(t) = O(t^{-5})`$，或对低秩干扰项作投影商空间）！一旦消去 $`k=3`$ 的主体和系数，模 $`p`$ 约化就只依赖于 $`k=5`$ 的区间五次方反比和 $`\sum_{t\in S_p} t^{-5} \equiv \kappa' B_{p-5} \pmod p`$，只需重新优化区间端点 $`(\alpha,\beta)`$ 与参数膨胀比 $`A`$ 使局部秩亏积分严格大于 $`\mathrm{lcm}`$ 清分母积分，即可无条件单独攻克 $`Z_{\mathcal{A}}(5) \neq 0`$（无穷多素数 $`p \nmid \mathrm{num}(B_{p-5})`$）乃至一般固定奇数的 Seki 猜想！
2. **利用新证出的 `ERH` (`#384`) 强化 Guo–Tao (2026) 随机 Euler 乘积方法，向增长阶 $`d = d(p) \to \infty`$ 推进**：
   - 在 `arXiv:2609.13932` 中，Guo 与 Tao 受限于无条件 Granville–Soundararajan 命题（需排除 $`X^{1/2}`$ 例外集，截断长度 $`y = (\log X)^{64}`$）以及 $`\mathbb{Q}(\zeta_d)`$ 上非有效的 Hecke Siegel–Walfisz 定理（要求导子范数 $`\le (\log X)^B`$，其中 $`C_d (\ell q)^{\varphi(d)}`$ 对 $`\varphi(d)`$ 呈指数依赖），因此只能固定常数 $`d`$。
   - **注入 `ERH` (`#384`) 后的增益**：在 ERH 下，$`\log L(1,\chi)`$ 对**一切**本原特征无例外地由极短截断 $`\sum_{\ell \le (\log p)^2} \chi(\ell)/\ell + O(1/\log\log p)`$ 逼近，且 $`\mathbb{Q}(\zeta_d)`$ 上 Hecke 特征素理想和 $`\sum_{\mathrm{Nm}\mathfrak{p} \le X} (\eta_{d,c}\rho_\xi)(\mathfrak{p})`$ 拥有完全有效的一致平方根误差界 $`O\bigl(X^{1/2} \log(X \mathrm{Nm}\mathfrak{f})\bigr)`$（不再受制于 $`(\log X)^B`$ 的 Siegel–Walfisz 导子天花板！）。这允许令特征阶 $`d = d(X)`$ 随 $`X \to \infty`$ 缓慢增长（如 $`\varphi(d) \asymp \frac{\log\log X}{\log\log\log X}`$），同时在密度 $`1`$ 素数上控制越来越多分式大指标特征块的阶与 Vandiver 偶块的 $`p`$-秩！
3. **终极壁垒的精确定位：从“局部固定投影密度 1”到“全谱联合非零（无穷多正则素数）”**
   - 无论是小指标端 $`2k \le \sqrt{p}/(\log p)^\alpha`$（覆盖比例 $`O(p^{-1/2})`$）、余指标端 $`B_{p-3}`$（单独 $`1`$ 个指标）、还是分式阶指标 $`d \mid (p-1)`$（固定或慢增长的 $`\varphi(d)`$ 个指标），目前所有无条件与条件工具最多只能控制 $`(p-3)/2`$ 个特征分量中的 **$`o(p)`$ 个分量**。
   - 要证明存在无穷多正则素数（哪怕只证明下密度 $`> 0`$ 或无穷多），必须同时控制**某个素数 $`p`$ 的全部 $`\frac{p-3}{2}`$ 个偶伯努利数模 $`p`$ 非零**（等价于 Maillet 行列式 / Carlitz–Olson 行列式 $`\det M_p = \pm p^{(p-3)/2} h_p^-`$ 在除以 $`p^{(p-3)/2}`$ 后模 $`p`$ 非零，或分圆单位调节子 $`\frac{R_p(C_p^+)}{p^{(p-3)/4}} \not\equiv 0 \pmod p`$）。
   - 这本质上是一个**模随素数 $`p`$ 自身同步变化的非线性行列式模 $`p`$ 非零筛法问题**。任何未来的真正突破，必然需要发展一种能够对 $`\prod_{k=1}^{(p-3)/2} \bigl(1 - \mathbf{1}_{p \mid B_{2k}}\bigr)`$ 或 Maillet /Stickelberger 算子特征值乘积跨不同素数 $`p`$ 建立非平凡双线性抵消或高维张量秩下界的新型算术几何/解析数论工具。

---

## 参考文献与本地源码索引

1. **H. Bachmann** (Dec 2026), *There are infinitely many non-Wolstenholme and non-Wieferich primes*, `arXiv:2612.09531v1 [math.NT]`. Lean 4 formalization: `https://github.com/henrik3141/NonWolstenholmeWieferichLean`. （本地源码：`references/arxiv_papers/2612.09531/main.tex`）
2. **T. Matsusaka** (Nov 2026), *One of the numbers* $`Z_{\mathcal{A}}(3)`$ *and* $`Z_{\mathcal{A}}(5)`$ *is non-zero*, `arXiv:2611.36287v1 [math.NT]`. （本地源码：`references/arxiv_papers/2611.36287/FMZV.tex`）
3. **E. Chen, K. Lau, S. Lee, K. Ono, J. Zhang et al. [Axiom Math]** (Feb 2026), *Almost all primes are partially regular*, `arXiv:2602.05090v1 [math.NT]`. Lean 4.26.0 formalization: `https://github.com/AxiomMath/partial-regularity`. （本地源码：`references/arxiv_papers/2602.05090/main.tex`）
4. **X. Guo and Z. Tao** (Sep 2026), *Density of Vanishing of Certain Eigenspaces of Cyclotomic Class Groups*, `arXiv:2609.13932v1 [math.NT]`. （本地源码：`references/arxiv_papers/2609.13932/Vandiver911.tex`）
5. **L. Jin and J. Lee** (Dec 2026), *An elementary refinement of Anglès' bound for Iwasawa* $`\lambda`$*-invariant*, `arXiv:2612.21305v1 [math.NT]`. （本地源码：`references/arxiv_papers/2612.21305/rmk-angles-revised.tex`）
6. **P. Chocian** (Jul 2026), *Explicit Twisted Hilbert Class Components Beyond Classical Irregularity*, `arXiv:2607.23177v1 [math.NT]`. （本地源码：`references/arxiv_papers/2607.23177/explicit_twisted_hilbert_class_components.tex`）
7. **S. Seki** (2024), *Regular primes, non-Wieferich primes, and finite multiple zeta values of level* $`N`$, Integers **24** (2024), A22 (`arXiv:2310.06809v3`). （本地源码：`references/arxiv_papers/seki_2310.06809.tex`）
8. **N. Kandhil, A. Languasco, P. Moree, S. Saad Eddin, and A. Sedunova** (2024), *The Kummer ratio of the relative class number for prime cyclotomic fields*, J. Math. Anal. Appl. (`arXiv:2402.13829`). （本地源码：`references/arxiv_papers/2402.13829/Kumratio-revision.tex`）
9. **N. Fellini and M. Ram Murty** (Aug 2025), *Wieferich primes in number fields and the conjectures of Ankeny–Artin–Chowla and Mordell*, `arXiv:2508.08472v2 [math.NT]`. （本地源码：`references/arxiv_papers/2508.08472/Version2.tex`）
10. **H. Graves and B. Weiss** (Mar 2025), *The* $`abc`$ *conjecture implies infinitely many non-Wieferich places for fixed bases in number fields*, `arXiv:2503.19144v1 [math.NT]`. （本地源码：`references/arxiv_papers/2503.19144/abcwithBen_no_uniform_v_2_arxiv.tex`）
11. **M. Dutour Sikirić, P. Elbaz-Vincent, A. Kupers, and J. Martinet** (2026), *Voronoi complexes in higher dimensions, cohomology of* $`GL_N(\mathbb{Z})`$ *for* $`N \ge 8`$ *and the triviality of* $`K_8(\mathbb{Z})`$, J. Inst. Math. Jussieu **25** (2026), no. 1, 565–590 (`arXiv:1910.11598`).
12. **A. J. Best, C. Birkbeck, R. Brasca, E. Rodriguez Boidi et al.** (2024–2025), *A complete formalization of Fermat's Last Theorem for regular primes in Lean*, `arXiv:2410.01466v3 [math.NT]`.
13. **C. Panraksa** (Nov 2026), *Bernoulli numbers and the integer group determinants of* $`C_p \times C_p`$, `arXiv:2610.15262v2 [math.NT]`.
14. **OpenAI Math Formalization Corpus** (Dec 11, 2026), Families `#382` (*Arithmetic tensor geometry, periods and transcendence*: `382.md`, `PadicLogarithms.lean`), `#383` (*Diophantine problems*: `383.md`, `EffectiveABC.lean`, `SharpHigherABC.lean`, `TruncatedVojta.lean`, `UnboundedVojta.lean`), `#384` (*The extended Riemann hypothesis for Dedekind zeta functions*: `384.md`). （本地源码：`references/openai_docs/`）
15. **J. H. Silverman** (1988), *Wieferich's criterion and the* $`abc`$*-conjecture*, J. Number Theory **30** (1988), 226–237.
16. **A. Granville** (1998), *ABC allows us to count squarefrees*, Int. Math. Res. Not. **1998**, no. 19, 991–1009.
17. **B. C. Kellner** (2007), *On irregular prime power divisors of the Bernoulli numbers*, Math. Comp. **76** (2007), 405–441.
18. **C. Soulé** (1999), *Perfect forms and the Vandiver conjecture*, J. Reine Angew. Math. **517** (1999), 209–221.
19. **L. C. Washington** (1997), *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer.
