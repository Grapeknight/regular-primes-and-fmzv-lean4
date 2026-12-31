# 12. Miki 非二项式卷积阶梯降维定理、双素数极点干涉互反图与区间前缀乘积的 Padé–Hankel 收支审计

- **更新时间**：2026 年 12 月 24 日（第十二卷：三大非线性跨指标/跨素数耦合武器全量攻关稿）
- **独立工作目录**：``（严格遵守目录隔离铁律，未修改工作区外任何文件）
- **验证环境**：`python`（Python 3.12.8，`sympy 1.13.1` / `numpy` / `mpmath` 精确有理数、多项式环与有限域矩阵运算）
- **本阶段配套可复现脚本与 JSON 数据账本**：
  1. [exp_12_miki_and_higher_identities.py](../scripts/exp_12_miki_and_higher_identities.py)：Miki 恒等式（$`2 \le n \le 120`$）、极点 $`n = m_p`$ Wolstenholme–Miki 二次闭合、跨周期 $`n = m_p + k`$ 循环自卷积桥接定理（1,237 个指标对）及 $`5 \le p \le 2000`$ 全部 **155 个不规则对**上纯模 $`p`$ 循环自卷积重构模 $`p^2`$ Kummer 导数的 100% 核验；
  2. [exp_12_cross_prime_graph_and_pade.py](../scripts/exp_12_cross_prime_graph_and_pade.py)：一阶 Kummer 导数的正负 Fermat 商二次积 $`q_p(a)q_p(p-a)`$ 离散傅里叶对偶校验、双素数粘合点 $`2n = p+q-2`$ 纯极点干涉核 $`\mathcal{I}_{\mathrm{Miki}}(p, q)`$ 双向无 $`w`$ 互反定理（169 对素数）、移动窗口互反矩阵 $`K_N, R_N^{\mathrm{Miki}}`$ 行列式与 $`N \le 990`$ 碰撞图密度扫描、前缀乘积 $`C_N = \prod_{j=1}^N B_{2j}`$ 纯正则分母闭式与 Hankel/Padé 高度-余项测试；
  3. [exp_12_supplement_fpz_cubic_and_audit.py](../scripts/exp_12_supplement_fpz_cubic_and_audit.py)（输出 [out_12_miki_reciprocity_graph.json](../scripts/out_12_miki_reciprocity_graph.json)）：分散单次命中反例 $`\widetilde{B}_{2j}^{(V)}`$ 的 169/169（100%）彻底破缺审计、移动窗口 Miki 矩阵的**三体极点超边谐振律**（1,544/1,544 核验）、纯二项式核 $`K_N`$ 的模 $`p_w`$ 连续奇数余秩阶梯实测与大整数三阶消 $`\pi`$ 对数差分账本；
  4. [exp_12_verify_fpz_wieferich_and_cubic.py](../scripts/exp_12_verify_fpz_wieferich_and_cubic.py)：$`\mathbb{Q}[x]`$ 上的 Gessel (2005) 连续参数主恒等式、Faber–Pandharipande–Zagier ($`\lambda = 1/2`$) 恒等式、Matiyasevich ($`[x^2]`$) 无二项式原始伯努利卷积恒等式、**Raabe–Parseval–Wieferich 极点二次闭合定理**（覆盖 $`5 \le p < 1000`$ 全部 166 个奇素数及著名 Wieferich 素数 **$`p = 1093, 3511`$** 精确归零实测）与纯偶指标 **Gessel–Dunne–Schubert 三次无二项式 Miki 恒等式**。

---

## 0. 执行总览：八大全新无条件定理与两道精确结构性屏障

围绕“利用超越 Euler 二次卷积的非二项式卷积刚性与移动窗口双素数极点互反图正面冲击正则素数无穷性（击败分散最大阶单次命中反例 $`V_n`$）”，本阶段建立并 100% 算术核验了以下核心成果体系：

| 武器维度 | 定理 / 屏障编号与名称 | 核心公式与数学突破实质 | 精确算术校验规模 |
| :--- | :--- | :--- | :---: |
| **武器一**<br>非二项式卷积与跨周期降维 | **定理 1.1**<br>Miki–Gessel–FPZ–三次 Miki 特征 0 谱系 | 统一确立连续参数多项式主恒等式 ($`\mathbb{Q}[x]`$)、FPZ ($`x=1/2`$)、Matiyasevich ($`[x^2]`$) 及纯偶指标**三次无二项式 Miki 恒等式**（消去带调和数卷积和，仅余二次多项式边界项 $`-\frac{4n^2-6n+5}{4}\beta_{n-1}`$）。 | $`119/119`$ (Miki)<br>$`59/59`$ (FPZ)<br>$`48/48`$ (Cubic) |
| **武器一**<br>极点 $`n=m_p`$ 二次闭合 | **定理 1.2 & 定理 1.3**<br>Wolstenholme–Miki 与 Raabe–Parseval–Wieferich 定理 | $`\sum_{j=1}^{m_p-1} H_{2j} b_j b_{m_p-j} \equiv 2 b_{m_p-1} \equiv -\frac{2}{3}B_{p-3} \pmod p`$；<br>$`\sum_{j=1}^{m_p-1}(1 - 2^{-2j}) b_j b_{m_p-j} \equiv -\frac{1}{2} q_p(2)^2 \pmod p`$（首次给出 Wieferich 素数的纯模 $`p`$ 伯努利二次充要判据！）。 | $`64/64`$ (Wolst.)<br>$`168/168`$ (含 $`p=1093, 3511`$ 归零!) |
| **武器一**<br>跨周期模 $`p^2 \to \bmod p`$ 桥接 | **定理 1.4 & 定理 1.6**<br>循环自卷积–Kummer 导数桥接与阶梯降维原理 | 在 $`n = m_p + k`$ 处无 Lucas 屏蔽：$`(b *_{\mathrm{cyc}} b)_k + 2(1-w_p)b_k - \frac{1}{4}\delta_{k,1} \equiv 2\delta_k \pmod p`$；对一切不规则指标 $`a \in I_p`$，$`w_p`$ 自动蒸发，**纯模 $`p`$ 循环自卷积唯一锁定模 $`p^2`$ Kummer 导数 $`2\delta_a \equiv (b *_{\mathrm{cyc}} b)_a \pmod p`$**；三次 Miki 进一步将模 $`p^3`$ 二阶泰勒系数拉入 $`(b *_{\mathrm{cyc}} b *_{\mathrm{cyc}} b)_k`$。 | $`1237/1237`$ (全指标)<br>**$`155/155`$** ($`p\le 2000`$ 全体不规则对 $`100\%`$ 非零!) |
| **武器一**<br>傅里叶对偶 | **定理 1.5**<br>Kummer 导数的正负 Fermat 商二次积对偶定理 | 证明一阶 Kummer 导数向量的 DFT 完全脱钩 Clausen 余项 $`w_p`$：<br>$`2\sum_{k=1}^{m_p-1} \delta_k a^{-2k} \equiv q_p(a)q_p(p-a) - c_0(p) \pmod p`$，且 $`(b *_{\mathrm{cyc}} b)_0 + (w_p-1)^2 \equiv \frac{1}{p-1}\sum_{a=1}^{p-1} q_p(a)q_p(p-a) \pmod p`$。 | $`28/28`$ 素数<br>全点 $`a=1..p-1`$<br>($`100\%`$) |
| **武器二**<br>双素数纯极点干涉 | **定理 2.1**<br>粘合点 $`2n=p+q-2`$ 的 Miki 纯极点干涉双向互反主定理 | 纯极点组合 $`\mathcal{I}_{\mathrm{Miki}}(p, q) = (\frac{3}{p}+\frac{2}{q})\beta_{m_p+m_q} - 2\beta_{m_p}\beta_{m_q} - 2\beta_{2m_p}\beta_d \in \mathbb{Z}_{(pq)}`$ 双极点 $`100\%`$ 局部对消，模 $`p, q`$ 同时给出**零 $`w_p, w_q`$ 依赖**的双向循环自卷积互反式；分散反例 $`\widetilde{B}_{2j}^{(V)}`$ 在此核下 **$`100\%`$ 崩溃**。 | $`169/169`$ ($`100\%`$)<br>反例破缺：$`169/169`$ ($`100\%`$) |
| **武器二**<br>窗口矩阵谱与三体超边 | **定理 2.2 & 定理 2.3**<br>Lucas 半窗口零块余秩阶梯与三体极点超边谐振律 | 窗口 $`I_N=(N+2,2N+1]`$ 内纯二项式核 $`K_N \bmod p_w`$ 左上 $`(w-1)\times(w-1)`$ 块恒为零，强制余秩阶梯 $`\mathrm{corank}_{\mathbb{F}_{p_w}}(K_N) \ge 2w - K - 2`$（实测 `1,3,5,7,9,11`）；$`R_N^{\mathrm{Miki}}`$ 产生第三素数 $`p_w`$ 极点的充要条件为三体谐振 $`(p_w-1)\mid(p_u+p_v-2)`$。 | $`1544/1544`$ 三体元组核验 ($`100\%`$) |
| **武器二**<br>定量图边界 | **屏障定理 2.4**<br>单窗口单命中碰撞图的亚临界稀疏森林屏障 | 在反证世界“$`\forall p \in I_N, i(p)=1`$”中，边命中条件 $`p_v - p_u = 2a_u`$ 或 $`p_u = 2a_v + 1`$ 在 $`\binom{K}{2}`$ 对素数中仅触发 $`O(K/\log N)`$ 条边（平均度 $`\sim \frac{1}{\log N} \to 0`$），秩微扰 $`O(K/\log N)`$ 无法压倒矩阵主高度 $`\Theta(KN)`$；破局必须跨入多周期算术级数图。 | $`N \le 990`$<br>($`K=132`$, $`8646`$ 对素数实测) |
| **武器三**<br>前缀乘积与 Padé/Hankel | **定理 3.1 & 屏障定理 3.2**<br>前缀积 $`C_N`$ 纯正则分母闭式等价律与高度-精度 $`\Theta(N\log N)`$ 鸿沟 | 不规则素数零点永远先于极点到达，故 $`\forall N \ge 1, v_p(C_N) \ge 0`$，而奇正则素数严格有 $`-v_p(C_N) = q_N(p) + v_p(q_N(p)!) - v_p(N!) > 0`$，确立 **“正则素数有限 $`\iff \exists M_0, \forall N, M_0^N C_N \in \mathbb{Z}`$”**；但 $`\log\lvert z_n \rvert`$ 严格二阶凸使 Hankel 主对角主导不坍缩，三阶消 $`\pi`$ 线性型高度 $`\Theta(N^2\log N)`$ 远超解析增益 $`2N\log 2`$。 | $`100/100`$ 分母闭式<br>$`N \le 95`$ 大整数对账 ($`100\%`$) |

---

## 1. 武器一：Miki 非二项式卷积恒等式族、跨周期降维桥接与 Fermat 商二次对偶

### 1.1 特征 0 非二项式伯努利卷积谱系（Miki / Gessel / FPZ / Matiyasevich / 三次 Miki）

在前期研究（[03_Algebraic_Tensor_Experiments.md](./03_Algebraic_Tensor_Experiments.md) 定理 A.2）中，经典 Euler 二次卷积 $`\sum_{j=1}^{n-1}\binom{2n}{2j} B_{2j}B_{2n-2j} = -(2n+1)B_{2n}`$ 在跨周期指标 $`2n = p - 1 + 2k`$（$`1 \le k \le m_p - 1, m_p = \frac{p-1}{2}`$）处模 $`p`$ 时，因 Lucas 定理 $`\binom{p-1+2k}{2j} \equiv \binom{2k-1}{2j} = 0 \pmod p`$ 将中间跨周期段 $`k < j < m_p`$ 彻底归零，导致模 $`p`$ 方程恒等退化为低指标 $`n = k`$ 方程。

突破 Lucas 二项式屏蔽的核心代数工具是**除指标伯努利序列** $`\beta_n := \frac{B_{2n}}{2n}`$（$`n \ge 1`$）及其半整数移位序列 $`\overline{B}_{2n} := \frac{2^{2n-1}-1}{2^{2n-1}} B_{2n} = -B_{2n}\!\left(\frac{1}{2}\right)`$、$`\overline{\beta}_n := \frac{\overline{B}_{2n}}{2n} = (1 - 2^{1-2n})\beta_n`$ 所满足的**无二项式卷积恒等式谱系**。记 $`H_m := \sum_{r=1}^m \frac{1}{r}`$，$`H_m^{(2)} := \sum_{r=1}^m \frac{1}{r^2}`$。

**定理 1.1（特征 0 非二项式伯努利卷积四大恒等式谱系）**
1. **经典 Miki 恒等式（Miki, 1978）**：对一切整数 $`n \ge 2`$，
   ```math
   \sum_{j=1}^{n-1} \beta_j \, \beta_{n-j} \;-\; \sum_{j=1}^{n-1} \binom{2n}{2j} \beta_j \, \beta_{n-j} \;=\; 2 H_{2n} \, \beta_n. \qquad (\text{1.1})
   ```
2. **Gessel 连续参数多项式主恒等式（Gessel, 2005）**：对一切整数 $`n \ge 2`$，在有理多项式环 $`\mathbb{Q}[x]`$ 中恒有
   ```math
   \sum_{k=1}^{2n-1} \frac{B_k(x)}{k}\frac{B_{2n-k}(x)}{2n-k} \;-\; \frac{1}{n}\sum_{j=1}^{n-1} \binom{2n}{2j} \beta_j \, B_{2n-2j}(x) \;=\; 2 H_{2n-1} \frac{B_{2n}(x)}{2n} \;+\; \frac{1}{n}\,\beta_n. \qquad (\text{1.2})
   ```
   - 取 $`x = 0`$（利用对称平均 $`\frac{(2n-2j)+2j}{2n} = 1`$ 及 $`2H_{2n-1} + \frac{1}{n} = 2H_{2n}`$）即还原 (1.1)；
   - 取 $`x = \frac{1}{2}`$（利用奇指标 $`B_{2j-1}(1/2) = 0`$ 及 $`B_{2j}(1/2) = -\overline{B}_{2j}`$）立得精确 **Faber–Pandharipande–Zagier（FPZ）恒等式**：
     ```math
     \sum_{j=1}^{n-1} \overline{\beta}_j \, \overline{\beta}_{n-j} \;+\; \frac{1}{n}\sum_{j=1}^{n-1} \binom{2n}{2j} \beta_j \, \overline{B}_{2n-2j} \;=\; -2 H_{2n-1}\,\overline{\beta}_n \;+\; \frac{1}{n}\,\beta_n \qquad (n \ge 2); \qquad (\text{1.3})
     ```
   - 提取式 (1.2) 两端 $`x^2`$ 项系数（当 $`n \ge 3`$，利用 $`\frac{1}{n}\binom{2n}{2j}\binom{2n-2j}{2} = (2n-1)\binom{2n-2}{2j}`$），直接导出 **Matiyasevich 型无二项式原始伯努利卷积恒等式**：
     ```math
     \sum_{j=0}^{n-1} B_{2j} B_{2n-2-2j} \;+\; \sum_{j=1}^{n-1} (2n - 2j - 1)\beta_j B_{2n-2-2j} \;-\; (2n - 1)\sum_{j=1}^{n-1}\binom{2n-2}{2j}\beta_j B_{2n-2-2j} \;=\; (2n - 1) H_{2n-1} B_{2n-2} \qquad (n \ge 3). \qquad (\text{1.4})
     ```
3. **纯偶指标 Gessel–Dunne–Schubert 三次无二项式 Miki 恒等式**：对一切整数 $`n \ge 3`$，无二项式三次卷积与三项式三次卷积之差无需任何带调和数的内层卷积和，满足精确闭合式：
   ```math
   \sum_{\substack{i,j,k \ge 1 \\ i+j+k=n}} \beta_i \beta_j \beta_k \;-\; \sum_{\substack{i,j,k \ge 1 \\ i+j+k=n}} \frac{(2n)!}{(2i)!(2j)!(2k)!} \beta_i \beta_j \beta_k \;=\; 3 H_{2n} \sum_{j=1}^{n-1} \beta_j \beta_{n-j} \;-\; 3\bigl(H_{2n}^2 + H_{2n}^{(2)}\bigr)\beta_n \;-\; \frac{4n^2 - 6n + 5}{4}\,\beta_{n-1}. \qquad (\text{1.5})
   ```

**生成函数证明概要与精确数值校验**：
在形式幂级数环 $`\mathbb{Q}[x][[y]]`$ 中，移位 Digamma 渐近级数 $`P(y; x) := -\sum_{r=1}^\infty \frac{B_r(x)}{r} y^r`$ 满足差分函数方程 $`P\!\bigl(\frac{y}{1+y};\, x\bigr) - P(y; x) = P\!\bigl(\frac{y}{1+y};\, 0\bigr) - P(y; 0) + \dots`$（当 $`x=0`$ 时为 $`P(\frac{y}{1+y}) - P(y) = y - \log(1+y)`$）；结合指数生成函数换元 $`t = \log(1+y)`$ 下的第二类 Stirling 数转换（Gessel 2005 Theorem 1 & Section 4），对二次幂 $`P(y; x)^2`$ 与三次幂 $`P(y; 0)^3`$ 提取系数并将全指标序列 $`\mathcal{B}_r = B_r/r`$ 中由两个奇项 $`\mathcal{B}_1 = -\frac{1}{2}`$ 与一个偶项 $`\mathcal{B}_{2n-2} = \beta_{n-1}`$ 构成的边界排列拆出，即得 (1.1)–(1.5)。脚本 `12-A` 与 `12-D` 已对 (1.1) ($`2 \le n \le 120`$, `119/119`)、(1.2) ($`2 \le n \le 15`$, `14/14` 多项式恒等)、(1.3) ($`2 \le n \le 60`$, `59/59`)、(1.4) ($`3 \le n \le 60`$, `58/58`) 及 (1.5) ($`3 \le n \le 50`$, `48/48`) 完成 100% 精确有理校验。$`\blacksquare`$

---

### 1.2 单素数极点 $`n = m_p`$ 的两条全新二次闭合同余定理（连接 Wolstenholme 与 Wieferich 素数）

设 $`p \ge 5`$ 为奇素数，$`m_p = \frac{p-1}{2}`$，$`b_j := \beta_j \bmod p \in \mathbb{F}_p`$ ($`1 \le j \le m_p - 1`$)，$`q_p(a) := \frac{a^{p-1}-1}{p} \bmod p`$ 为模 $`p`$ Fermat 商。

**定理 1.2（极点 $`n = m_p`$ 处的 Wolstenholme–Miki 调和加权对称定理）**
对一切素数 $`p \ge 5`$，在 $`n = m_p`$（$`2n = p-1`$）处式 (1.1) 两端均属于 $`p\mathbb{Z}_{(p)}`$，同除以 $`p`$ 后模 $`p`$ 给出精确恒等式：
```math
\sum_{j=1}^{m_p - 1} H_{2j}\, b_j b_{m_p - j} \;\equiv\; 2\, b_{m_p - 1} \;\equiv\; -\frac{2}{3}\, B_{p-3} \pmod p. \qquad (\text{1.6})
```
特别地，$`p \ge 5`$ 是 Wolstenholme 素数（$`p \mid \mathrm{num}(B_{p-3})`$）**当且仅当** $`\sum_{j=1}^{m_p-1} H_{2j} b_j b_{m_p - j} \equiv 0 \pmod p`$。

**严格证明**：
在 (1.1) 中取 $`n = m_p \ge 2`$。对一切 $`1 \le j \le m_p - 1`$，$`\beta_j, \beta_{m_p - j} \in \mathbb{Z}_{(p)}`$，且在 $`\mathbb{Z}_{(p)}`$ 中展开二项式系数：
```math
\binom{p-1}{2j} = \prod_{r=1}^{2j} \left(1 - \frac{p}{r}\right) \equiv 1 - p H_{2j} \pmod{p^2} \implies 1 - \binom{p-1}{2j} \equiv p H_{2j} \pmod{p^2}.
```
故 (1.1) 左端属于 $`p\mathbb{Z}_{(p)}`$，且除以 $`p`$ 后模 $`p`$ 精确等于 $`\sum_{j=1}^{m_p-1} H_{2j} b_j b_{m_p - j} \pmod p`$。
右端为 $`2 H_{p-1} \beta_{m_p}`$。由经典 Wolstenholme–Glaisher 同余（$`p \ge 5`$），$`H_{p-1} \equiv -\frac{1}{3} p^2 B_{p-3} \pmod{p^3}`$；由 von Staudt–Clausen 定理，$`p B_{p-1} \equiv -1 \pmod p \implies p \beta_{m_p} = \frac{p B_{p-1}}{p - 1} \equiv \frac{-1}{-1} = +1 \pmod p`$。因此
```math
\frac{1}{p}\bigl(2 H_{p-1} \beta_{m_p}\bigr) = 2\left(\frac{H_{p-1}}{p^2}\right)\bigl(p \beta_{m_p}\bigr) \equiv -\frac{2}{3} B_{p-3} = -\frac{2}{3}(p - 3) b_{m_p - 1} \equiv 2 b_{m_p - 1} \pmod p.
```
两端取等即得 (1.6)（脚本 `12-A` 对 $`5 \le p \le 317`$ 全部 64 个素数 64/64 验证成立）。$`\blacksquare`$

**定理 1.3（Raabe–Parseval–Wieferich 极点二次闭合新定理）**
对一切素数 $`p \ge 5`$，将 FPZ 恒等式 (1.3) 在极点 $`n = m_p`$ 处模 $`p`$ 约化（等价于由离散傅里叶平移相关性推导），恒有精确模 $`p`$ 二次闭合恒等式：
```math
\sum_{j=1}^{m_p - 1} \bigl(1 - 2^{-2j}\bigr)\, b_j b_{m_p - j} \;\equiv\; -\frac{1}{2}\, q_p(2)^2 \pmod p. \qquad (\text{1.7})
```
等价地，$`\sum_{j=1}^{m_p - 1}(2 - 2^{1-2j})(1 - 2^{2j}) b_j b_{m_p - j} \equiv -2 q_p(2)^2 \pmod p`$。特别地，奇素数 $`p \ge 5`$ 是 **Wieferich 素数**（$`2^{p-1} \equiv 1 \pmod{p^2}`$）**当且仅当** $`\sum_{j=1}^{m_p-1}(1 - 2^{-2j}) b_j b_{m_p - j} \equiv 0 \pmod p`$！

**自包含纯代数证明（先证傅里叶展开引理，再做 Parseval 平移配方法）**：
1. **一阶除指标伯努利向量的离散傅里叶变换**：记 Clausen 余项 $`w_p := \frac{p B_{p-1} + 1}{p} \bmod p \in \mathbb{F}_p`$。对任意整数 $`a \in \{1, \dots, p-1\}`$，展开伯努利多项式恒等式 $`B_p(a) - B_p(0) = p \sum_{r=1}^{a-1} r^{p-1}`$（注意 $`B_p(0) = B_p = 0`$）：
   ```math
   p \sum_{r=1}^{a-1} r^{p-1} = a^p + \binom{p}{1} B_1 a^{p-1} + \sum_{j=1}^{m_p - 1} \binom{p}{2j} B_{2j} a^{p - 2j} + p B_{p-1} a.
   ```
   利用 $`a^p = a + p a q_p(a) + O(p^2)`$ 与 $`p B_{p-1} = -1 + p w_p + O(p^2)`$，首末两项中一阶项 $`a`$ 与 $`-a`$ 精确相消：$`a^p + p B_{p-1} a \equiv p a(q_p(a) + w_p) \pmod{p^2}`$。同时对 $`1 \le j \le m_p - 1`$ 有 $`\frac{1}{p}\binom{p}{2j} = \frac{(p-1)\cdots(p-2j+1)}{(2j)!} \equiv -\frac{1}{2j} \pmod p`$。两边同除以 $`p a`$ 后模 $`p`$（左端 $`\frac{1}{a}\sum_{r=1}^{a-1} 1 = 1 - \frac{1}{a}`$，$`r=1`$ 项为 $`-\frac{1}{2a}`$），移项即得**对一切 $`a \in \{1, \dots, p-1\}`$ 精确成立的本原傅里叶展开**：
   ```math
   \widehat{b}(a) \;:=\; \sum_{j=1}^{m_p - 1} b_j \, a^{-2j} \;\equiv\; q_p(a) + \frac{1}{2a} + w_p - 1 \pmod p. \qquad (\text{1.8})
   ```
2. **Parseval 倍角平移差**：对 $`1 \le j, k \le m_p - 1`$，因 $`2 \le j + k \le 2 m_p - 2`$，特征正交性给出 $`\frac{1}{p-1}\sum_{a=1}^{p-1} a^{-2(j+k)} = \mathbf{1}_{j+k=m_p}`$。记 $`a_2 := (2a) \bmod p \in \{1, \dots, p-1\}`$，由双线性展开与双射重排不变性 $`\sum_{a=1}^{p-1} \widehat{b}(a_2)^2 = \sum_{a=1}^{p-1} \widehat{b}(a)^2`$，有
   ```math
   \sum_{j=1}^{m_p - 1} \bigl(1 - 2^{-2j}\bigr) b_j b_{m_p - j} \;\equiv\; \frac{1}{p-1}\sum_{a=1}^{p-1}\Bigl(\widehat{b}(a)^2 - \widehat{b}(a_2)\widehat{b}(a)\Bigr) \;=\; \frac{1}{2(p-1)}\sum_{a=1}^{p-1}\Bigl(\widehat{b}(a_2) - \widehat{b}(a)\Bigr)^2 \pmod p.
   ```
   未知常数 $`w_p - 1`$ 在差 $`\widehat{b}(a_2) - \widehat{b}(a)`$ 中完全抵消！逐段计算该差值：
   - 当 $`1 \le a \le m_p`$ 时，$`a_2 = 2a`$，由 $`q_p(2a) \equiv q_p(2) + q_p(a) \pmod p`$ 得 $`\widehat{b}(2a) - \widehat{b}(a) \equiv q_p(2) - \frac{1}{4a} \pmod p`$；
   - 当 $`m_p + 1 \le a \le p - 1`$ 时，$`a_2 = 2a - p`$，由 $`(2a - p)^{p-1} \equiv (2a)^{p-1} + p(2a)^{-1} \pmod{p^2}`$ 知 $`q_p(2a - p) \equiv q_p(2) + q_p(a) + \frac{1}{2a} \pmod p`$，且 $`\frac{1}{2(2a-p)} \equiv \frac{1}{4a} \pmod p`$，故 $`\widehat{b}(2a - p) - \widehat{b}(a) \equiv q_p(2) + \frac{1}{4a} \pmod p`$！
3. **求和闭合**：在 $`\mathbb{F}_p`$ 中 $`\frac{1}{p-1} = -1`$，且当 $`p \ge 5`$ 时 $`\sum_{a=1}^{p-1} a^{-2} = 0`$，又由对称性 $`\sum_{a=m_p+1}^{p-1} \frac{1}{a} \equiv -\sum_{a=1}^{m_p} \frac{1}{a} \pmod p`$ 及经典 Eisenstein 半调和数同余 $`H_{m_p} = \sum_{a=1}^{m_p}\frac{1}{a} \equiv -2 q_p(2) \pmod p`$，代入得：
   ```math
   \sum_{j=1}^{m_p - 1}\bigl(1 - 2^{-2j}\bigr) b_j b_{m_p - j} \;\equiv\; -\frac{1}{2}\left[(p - 1)q_p(2)^2 - \frac{q_p(2)}{2}\bigl(2 H_{m_p}\bigr) + 0\right] \;\equiv\; -\frac{1}{2}\Bigl(-q_p(2)^2 + 2 q_p(2)^2\Bigr) \;=\; -\frac{1}{2} q_p(2)^2 \pmod p.\quad \blacksquare
   ```

> **实验亮点（真实巨型 Wieferich 素数盲测）**：在 [exp_12_verify_fpz_wieferich_and_cubic.py](../scripts/exp_12_verify_fpz_wieferich_and_cubic.py) 中，式 (1.7) 不仅对 $`5 \le p < 1000`$ 全部 **166/166** 个奇素数精确成立，更在目前已知仅有的两个 Wieferich 素数 **$`p = 1093`$** 与 **$`p = 3511`$** 上实测左端伯努利二次型模 $`1093`$ 与模 $`3511`$ **双双精确归零（$`= 0`$）**！

---

### 1.3 跨周期 $`n = m_p + k`$ 的循环自卷积–Kummer 导数桥接定理、二次 Fermat 商对偶与阶梯降维原理

记循环群 $`\mathbb{Z}/m_p\mathbb{Z}`$ 上基本区间向量 $`b = (0, b_1, \dots, b_{m_p-1}) \in \mathbb{F}_p^{m_p}`$ 的**全周期循环自卷积**为
```math
(b *_{\mathrm{cyc}} b)_k \;:=\; \sum_{\substack{1 \le u, v \le m_p - 1 \\ u + v \equiv k \pmod{m_p}}} b_u b_v \;=\; \sum_{j=1}^{k-1} b_j b_{k-j} \;+\; \sum_{j=k+1}^{m_p - 1} b_j b_{m_p + k - j} \in \mathbb{F}_p \qquad (0 \le k \le m_p - 1),
```
并记一阶 Kummer 导数为 $`\delta_k := \frac{1}{p}\bigl(\beta_{m_p + k} - \beta_k\bigr) \bmod p \in \mathbb{F}_p`$ ($`1 \le k \le m_p - 1`$)。

**定理 1.4（Miki 跨周期循环自卷积–Kummer 导数桥接主定理）**
设 $`p \ge 5`$ 为奇素数，$`m_p = \frac{p-1}{2}`$。
1. **全指标桥接公式**：对一切 $`1 \le k \le m_p - 1`$，Miki 恒等式 (1.1) 在跨周期点 $`n = m_p + k`$（即 $`2n = p - 1 + 2k`$）处的 $`p^{-1}`$ 一阶极点精确对消，其模 $`p`$ 常数项给出非退化全局方程：
   ```math
   (b *_{\mathrm{cyc}} b)_k \;+\; 2(1 - w_p)\, b_k \;-\; \frac{1}{4}\delta_{k, 1} \;\equiv\; 2\,\delta_k \pmod p. \qquad (\text{1.9})
   ```
2. **不规则零点的无 $`w_p`$ 降维锁定律**：对 $`p`$ 的**任意不规则指标 $`a \in I_p`$**（必有 $`2 \le a \le m_p - 1`$ 且 $`b_a = 0`$），式 (1.9) 中携带未知 Clausen 余项 $`w_p`$ 的项自动归零，模 $`p^2`$ 一阶 Kummer 导数被纯模 $`p`$ 基本区间伯努利向量的循环自卷积**零自由度显式决定**：
   ```math
   2\,\delta_a \;\equiv\; (b *_{\mathrm{cyc}} b)_a \;=\; \sum_{j=1}^{a-1} b_j b_{a-j} + \sum_{j=a+1}^{m_p-1} b_j b_{m_p + a - j} \pmod p \qquad (\forall\, a \in I_p). \qquad (\text{1.10})
   ```
   特别地，分圆 $`p`$-进 $`L`$-函数分支 $`L_p(s, \omega_p^{2a})`$ 具有单重 Iwasawa 零点（$`\delta_a \not\equiv 0 \pmod p`$，保证 $`[1, p m_p]`$ 内恰有唯一二阶整除点 $`p^2 \mid \mathrm{num}(\beta_n)`$）**当且仅当** $`(b *_{\mathrm{cyc}} b)_a \not\equiv 0 \pmod p`$！

**严格证明**：
固定 $`1 \le k \le m_p - 1`$，在 (1.1) 中取 $`n = m_p + k`$（$`2n = p - 1 + 2k \in [p+1, 2p-4]`$）：
1. **左端无二项式和 $`\mathcal{S}_{\mathrm{non}}(m_p + k) = \sum_{j=1}^{m_p+k-1} \beta_j \beta_{m_p+k-j}`$**：
   - 唯一含分母 $`p`$ 的对称项为 $`j = k`$ 与 $`j = m_p`$（因 $`k < m_p`$，两项互异），其和为 $`2 \beta_k \beta_{m_p}`$。由 $`p B_{p-1} = -1 + p w_p + O(p^2)`$ 及 $`(p-1)^{-1} = -1 - p + O(p^2)`$，有精确局部展开
     ```math
     \beta_{m_p} = \frac{-1 + p w_p + O(p^2)}{p(p-1)} = \frac{1}{p} + (1 - w_p) + O(p), \qquad (\text{1.11})
     ```
     故极点对贡献 $`2\beta_k\beta_{m_p} = \frac{2\beta_k}{p} + 2(1 - w_p)\beta_k + O(p)`$。
   - 其余项 $`j \notin \{k, m_p\}`$ 均属 $`\mathbb{Z}_{(p)}`$。由 Kummer 同余 $`\beta_{m_p + r} \equiv b_r \pmod p`$ ($`1 \le r \le k-1`$)，首段 $`1 \le j \le k-1`$ 与尾段 $`m_p + 1 \le j \le m_p + k - 1`$ 各贡献一次 $`\sum_{j=1}^{k-1} b_j b_{k-j}`$，而**无二项式屏蔽的跨周期中间段 $`k + 1 \le j \le m_p - 1`$** 贡献 $`\sum_{j=k+1}^{m_p-1} b_j b_{m_p+k-j}`$。合并恰得 $`(b *_{\mathrm{cyc}} b)_k + \sum_{j=1}^{k-1} b_j b_{k-j} \pmod p`$。
2. **左端二项式和 $`-\mathcal{S}_{\mathrm{bin}}(m_p + k)`$**：
   - 在 $`j = k, m_p`$ 处，$`\binom{p-1+2k}{2k} = p \cdot \frac{\prod_{r=1}^{2k-1}(p+r)}{(2k)!} = \frac{p}{2k} + O(p^2)`$，与 (1.11) 相乘得 $`-2\binom{p-1+2k}{2k}\beta_k\beta_{m_p} = -\frac{\beta_k}{k} + O(p) \in \mathbb{Z}_{(p)}`$。
   - 在 $`j \notin \{k, m_p\}`$ 处，由 Lucas 定理（$`p-1+2k = 1\cdot p + (2k-1)`$）：中间段 $`k < j < m_p`$ 因 $`2j > 2k-1`$ 模 $`p`$ 归零；首段 $`1 \le j \le k-1`$ 给出 $`\binom{2k-1}{2j}`$，尾段 $`j = m_p + r`$ 给出 $`\binom{2k-1}{2r-1}`$。由 Pascal 恒等式 $`\binom{2k-1}{2j} + \binom{2k-1}{2j-1} = \binom{2k}{2j}`$，非极点二项式部分模 $`p`$ 化为 $`-\sum_{j=1}^{k-1}\binom{2k}{2j} b_j b_{k-j}`$。
   - 将无二项式余项 $`\sum_{j=1}^{k-1} b_j b_{k-j}`$ 与 $`-\sum_{j=1}^{k-1}\binom{2k}{2j} b_j b_{k-j}`$ 相减：当 $`k \ge 2`$ 时由低指标 $`n = k`$ 的 Miki 恒等式 (1.1) 等于 $`2 H_{2k} b_k`$；当 $`k = 1`$ 时空和为 $`0 = 2 H_2 b_1 - \frac{1}{4}`$（因 $`2 H_2 b_1 = 2\cdot\frac{3}{2}\cdot\frac{1}{12} = \frac{1}{4}`$）。故统一等于 $`2 H_{2k} b_k - \frac{1}{4}\delta_{k, 1} \pmod p`$！
3. **右端调和极点降阶**：因 $`p < p - 1 + 2k < 2p`$，$`H_{p-1+2k} = H_{p-1} + \frac{1}{p} + \sum_{r=1}^{2k-1}\frac{1}{p+r} = \frac{1}{p} + H_{2k-1} + O(p)`$（利用 $`H_{p-1} = O(p^2)`$）。乘以 $`2\beta_{m_p+k} = 2(\beta_k + p\delta_k + O(p^2))`$ 得：
   ```math
   2 H_{p-1+2k}\beta_{m_p+k} \;=\; \frac{2\beta_k}{p} \;+\; 2\delta_k \;+\; 2 H_{2k-1} \beta_k \;+\; O(p).
   ```
4. **合并对消**：左、右两端的极点主部 $`\frac{2\beta_k}{p}`$ 精确相消！再注意左端常数项中的 $`2 H_{2k} b_k - \frac{b_k}{k} = 2(H_{2k} - \frac{1}{2k}) b_k = 2 H_{2k-1} b_k`$ 与右端的 $`2 H_{2k-1} b_k`$ **二次精确相消**，直接余下式 (1.9)！当 $`k = a \in I_p`$ 时 $`a \ge 2`$ 且 $`b_a = 0`$，立得 (1.10)。$`\blacksquare`$

将定理 1.4 与傅里叶展开 (1.8) 结合，立即导出完全脱钩 Clausen 余项 $`w_p`$ 的二阶傅里叶对偶定理：

**定理 1.5（一阶 Kummer 导数与正负 Fermat 商二次积 $`q_p(a)q_p(p-a)`$ 的傅里叶对偶定理）**
对一切素数 $`p \ge 5`$ 及一切 $`a \in \{1, \dots, p-1\}`$，恒有：
```math
2 \sum_{k=1}^{m_p - 1} \delta_k \, a^{-2k} \;\equiv\; q_p(a)\, q_p(p - a) \;-\; c_0(p) \pmod p, \qquad (\text{1.12})
```
其中零频常数 $`c_0(p)`$ 同时满足两条全局闭合恒等式：
```math
c_0(p) \;:=\; \sum_{j=1}^{m_p - 1} b_j b_{m_p - j} + (w_p - 1)^2 \;\equiv\; \frac{1}{p - 1}\sum_{x=1}^{p-1} q_p(x)\, q_p(p - x) \pmod p. \qquad (\text{1.13})
```

**证明**：对 (1.9) 乘以 $`a^{-2k}`$ 并对 $`1 \le k \le m_p - 1`$ 求和，利用循环卷积定理 $`\sum_{k=0}^{m_p-1}(b *_{\mathrm{cyc}} b)_k a^{-2k} = \widehat{b}(a)^2`$ 及 (1.8)：令 $`X = q_p(a) + \frac{1}{2a}, C = w_p - 1`$，则
```math
2\sum_{k=1}^{m_p-1}\delta_k a^{-2k} \equiv -(b *_{\mathrm{cyc}} b)_0 + (X + C)^2 - 2C(X + C) - \frac{1}{4a^2} = \left(q_p(a)^2 + \frac{q_p(a)}{a}\right) - \Bigl[(b *_{\mathrm{cyc}} b)_0 + (w_p - 1)^2\Bigr] \pmod p.
```
由 $`q_p(p - a) \equiv q_p(a) + \frac{1}{a} \pmod p`$ 知 $`q_p(a)^2 + \frac{q_p(a)}{a} \equiv q_p(a)q_p(p-a) \pmod p`$，得 (1.12)。再对 $`a \in \{1, \dots, p-1\}`$ 求平均，左端因 $`\sum_{a=1}^{p-1} a^{-2k} \equiv 0 \pmod p`$ ($`1 \le k \le m_p-1`$) 恒为零，即得 (1.13)。$`\blacksquare`$

**定理 1.6（多周期叠加退化律 $`n = t m_p + a`$、Miki 阶梯降维原理与单素数约束边界）**
1. **二次 Miki 在高周期 $`n = t m_p + a`$ ($`1 \le t < p, a \in I_p`$) 的线性齐次退化**：对任意不规则指标 $`a \in I_p`$ 及 $`1 \le t \le p - 1`$，调和数 $`H_{t(p-1)+2a}`$ 仅含一阶极点 $`\frac{H_t}{p}`$，而由二阶 Kummer 前向差分同余 $`\Delta_p^2 \beta_a \equiv 0 \pmod{p^2}`$（对 $`2a \ge 4`$ 恒成立），有 $`\beta_{t m_p + a} \equiv \beta_a + t p \delta_a \pmod{p^2}`$（二阶 Kummer 导数位于 $`p^2`$ 阶，被一阶极点 $`p^{-1}`$ 乘后仍属 $`p\mathbb{Z}_{(p)}`$，模 $`p`$ 为零）。展开后，高周期二次 Miki 方程在不规则点 $`a \in I_p`$ 处恒化为 $`t (b *_{\mathrm{cyc}} b)_a \equiv 2 t \delta_a \pmod p`$，即 $`t = 1`$ 方程 (1.10) 的 $`t`$ 倍，不产生矛盾。
2. **三次 Miki 的模 $`p^3 \to \bmod p`$ 二阶降维效应**：在三次无二项式 Miki 恒等式 (1.5) 中，取 $`n = m_p + k`$ ($`2 \le k \le m_p - 1`$)。右端含**二阶极点** $`-3(H_{p-1+2k}^2 + H_{p-1+2k}^{(2)})\beta_{m_p+k} \sim -\frac{6}{p^2}\beta_{m_p+k}`$，与 $`+3 H_{p-1+2k}\mathcal{S}_2^{\mathrm{non}}(m_p+k)`$ 中的 $`+\frac{6}{p^2}\beta_k`$ 发生二阶极点对消：
   ```math
   \frac{6(\beta_k - \beta_{m_p+k})}{p^2} \;=\; -\frac{6}{p}\delta_k^{\mathrm{exact}} \qquad \Bigl(\beta_{m_p+k} = \beta_k + p\delta_k^{(1)} + p^2\delta_k^{(2)} + O(p^3)\Bigr),
   ```
   直接将**模 $`p^3`$ 二阶 Kummer 泰勒系数 $`\delta_k^{(2)} \bmod p`$** 降两阶拉入纯模 $`p`$ 的**三阶循环自卷积 $`(b *_{\mathrm{cyc}} b *_{\mathrm{cyc}} b)_k`$** 方程中！
3. **对单素数 $`I_p`$ 与反例 $`V_n`$ 的诚实评估**：
   - 在真实素数中存在大量 $`i(p) = 1`$ 的素数（如 $`p = 37, 59, 67, \dots`$，在 $`p \le 2000`$ 中共 94 个），任何对**单个素数 $`p`$** 成立的恒等式必然相容于真实 $`i(p) = 1`$ 素数，故绝不可能仅凭单素数内部恒等式直接禁止 $`i(p) = 1`$。
   - 但在 $`5 \le p \le 2000`$ 的全部 **155 个不规则对**上，实测 **155/155（100%）** 满足 $`(b *_{\mathrm{cyc}} b)_a \equiv 2\delta_a \not\equiv 0 \pmod p`$；而分散反例伪造序列 $`\widetilde{B}_{2j}^{(V)}`$ 在单素数内即全面违背 Miki 基本区间关系与循环自卷积导数锁定律 (1.10)。要攻击真实伯努利数的“区间全不规则”假设，必须借助定理 1.4 的循环卷积算子跨入**双素数耦合图**（武器二）！

---

## 2. 武器二：移动区间 $`I_N = (N+2, 2N+1]`$ 上的双素数极点干涉互反图与稀疏碰撞屏障

### 2.1 双素数粘合点 $`2n = p + q - 2`$ 的 Miki 纯极点干涉双向互反主定理

在移动窗口 $`I_N := (N+2, 2N+1]`$ 中，任意一对奇素数 $`p < q`$ 自动满足 $`5 \le p < q < 2p - 1`$（因 $`2p - 1 \ge 2(N+3) - 1 = 2N + 5 > 2N + 1 \ge q`$）。令 $`m_p = \frac{p-1}{2},\ m_q = \frac{q-1}{2},\ d = m_q - m_p = \frac{q - p}{2} \in \{1, \dots, m_p - 1\}`$，考察双素数粘合指标 $`n = m_p + m_q`$（即 $`2n = p + q - 2`$）。

> [!IMPORTANT]
> **对粘合区间内 $`p`$-倍极点的精确补完**：
> 因 $`q \ge p + 2`$，有 $`2p \le p + q - 2 < 3p - 3 < 2(q-1)`$。因此在 $`1 \le j \le n - 1`$ 及 $`2n = p+q-2`$ 中：
> - 对较大素数 $`q`$：唯一的 $`q`$-极点指标是 $`j = m_q`$（配对因子恰为 $`n - m_q = m_p`$！），且调和数 $`H_{p+q-2}`$ 中唯一的 $`q`$ 倍数项是 $`r = q`$（贡献 $`\frac{1}{q}`$）；
> - 对较小素数 $`p`$：除了双极点配对 $`j \in \{m_p, m_q\}`$ 外，因 $`2 m_p = p - 1 \le n - 1 = \frac{p+q-4}{2}`$（当 $`q \ge p+4`$ 时严格内点；当孪生素数 $`q = p+2`$ 时 $`n = 2m_p + 1`$，$`j = 2m_p = n - 1`$ 恰踩右端点！），**对一切 $`5 \le p < q < 2p-1`$ 恒存在唯一一对 $`p`$-倍极点项 $`j \in \{2m_p,\, d\}`$**！同时因 $`2p \le p + q - 2 < 3p`$，调和数 $`H_{p+q-2}`$ 中被 $`p`$ 整除的项**恒精确为 $`r = p`$ 与 $`r = 2p`$ 两项**（贡献 $`\frac{1}{p} + \frac{1}{2p} = \frac{3}{2p}`$），而右端因子 $`\beta_{m_p+m_q}`$ 因 $`p-1 < q-1 < 2(p-1) \implies p-1 \nmid (p+q-2)`$ **恒属于 $`\mathbb{Z}_{(pq)}`$**！

这引导我们分离出**纯由跨素数极点与调和极点构成的干涉有理核** $`\mathcal{I}_{\mathrm{Miki}}(p, q)`$，并证出如下完全脱钩一切模 $`p^2`$/模 $`q^2`$ Clausen 余项的双向互反主定理：

**定理 2.1（双素数粘合点 $`2n = p + q - 2`$ 的 Miki 纯极点干涉双向互反主定理）**
对任意满足 $`5 \le p < q < 2p - 1`$ 的奇素数对（记 $`m_p = \frac{p-1}{2},\ m_q = \frac{q-1}{2},\ d = \frac{q-p}{2}`$），定义纯极点干涉有理数：
```math
\mathcal{I}_{\mathrm{Miki}}(p, q) \;:=\; \left(\frac{3}{p} + \frac{2}{q}\right)\frac{B_{p+q-2}}{p+q-2} \;-\; 2\,\frac{B_{p-1}}{p-1}\frac{B_{q-1}}{q-1} \;-\; 2\,\frac{B_{2p-2}}{2p-2}\frac{B_{q-p}}{q-p} \;\in\; \mathbb{Q}. \qquad (\text{2.1})
```
则无条件成立：
1. **双极点与调和极点的 100% 局部整化对消**：尽管 (2.1) 中单项分别携带 $`(pq)^{-1}`$、$`p^{-1}`$ 与 $`q^{-1}`$ 极点，它们在 $`\mathbb{Z}_{(p)}`$ 与 $`\mathbb{Z}_{(q)}`$ 中同时精确抵消，即 **$`\mathcal{I}_{\mathrm{Miki}}(p, q) \in \mathbb{Z}_{(pq)}`$**！
2. **无 Clausen 余项的双向循环卷积互反定律**：记 $`b^{(p)} = (0, b_1^{(p)}, \dots, b_{m_p-1}^{(p)}) \in \mathbb{F}_p^{m_p}`$ 与 $`b^{(q)} = (0, b_1^{(q)}, \dots, b_{m_q-1}^{(q)}) \in \mathbb{F}_q^{m_q}`$，同一个有理数 $`\mathcal{I}_{\mathrm{Miki}}(p, q)`$ 在模 $`p`$ 与模 $`q`$ 下同时编码两素数的循环自卷积与差值耦合：
   ```math
   \begin{cases}
   \mathcal{I}_{\mathrm{Miki}}(p, q) \;\equiv\; 2\bigl(b^{(p)} *_{\mathrm{cyc}} b^{(p)}\bigr)_d \;+\; \dfrac{2}{q - p}\, b_d^{(p)} \;-\; \dfrac{1}{4}\delta_{d, 1} \pmod p, \\[10pt]
   \mathcal{I}_{\mathrm{Miki}}(p, q) \;\equiv\; \bigl(b^{(q)} *_{\mathrm{cyc}} b^{(q)}\bigr)_{m_p} \;+\; \dfrac{3}{p}\, b_{m_p}^{(q)} \;-\; 2\, b_{m_p - d}^{(q)}\, b_d^{(q)} \pmod q.
   \end{cases} \qquad (\text{2.2})
   ```

**严格证明**：
1. **模 $`q`$ 局部整性与第二式证明**：
   在 $`\mathbb{Z}_{(q)}`$ 中，$`p \in \mathbb{Z}_{(q)}^\times`$，$`\beta_{m_p} \in \mathbb{Z}_{(q)}`$，且因 $`q - 1 < 2p - 2 < 2(q - 1)`$，$`\beta_{2m_p} \in \mathbb{Z}_{(q)}`$ 并满足模 $`q`$ Kummer 同余 $`\beta_{2m_p} = \beta_{m_q + (m_p - d)} \equiv b_{m_p - d}^{(q)} \pmod q`$（注意 $`1 \le m_p - d < m_q`$）。
   唯一含 $`q^{-1}`$ 极点的两项之差为 $`\frac{2}{q}\beta_{m_q + m_p} - 2\beta_{m_p}\beta_{m_q}`$。代入 $`\beta_{m_q + m_p} = \beta_{m_p} + q \delta_{m_p}^{(q)} + O(q^2)`$ 与 $`\beta_{m_q} = \frac{1}{q} + (1 - w_q) + O(q)`$：
   ```math
   \frac{2}{q}\beta_{m_q + m_p} - 2\beta_{m_p}\beta_{m_q} \;=\; \left(\frac{2\beta_{m_p}}{q} + 2\delta_{m_p}^{(q)}\right) - \left(\frac{2\beta_{m_p}}{q} + 2(1 - w_q)\beta_{m_p}\right) + O(q) \;=\; 2\delta_{m_p}^{(q)} - 2(1 - w_q)\beta_{m_p} + O(q) \in \mathbb{Z}_{(q)}!
   ```
   极点 $`q^{-1}`$ 精确抵消！再对素数 $`q`$ 和跨周期下标 $`k = m_p \in [2, m_q - 1]`$ 应用定理 1.4 的式 (1.9)：$`2\delta_{m_p}^{(q)} - 2(1 - w_q) b_{m_p}^{(q)} \equiv (b^{(q)} *_{\mathrm{cyc}} b^{(q)})_{m_p} \pmod q`$，**未知余项 $`w_q`$ 彻底对消**！加上 $`\frac{3}{p}\beta_{m_q+m_p} \equiv \frac{3}{p} b_{m_p}^{(q)} \pmod q`$ 与 $`-2 b_{m_p-d}^{(q)} b_d^{(q)} \pmod q`$，即证 $`\mathcal{I}_{\mathrm{Miki}}(p, q) \in \mathbb{Z}_{(q)}`$ 及 (2.2) 第二式！
2. **模 $`p`$ 局部整性与第一式证明**：
   令去极点调和数 $`H_{p+q-2}^{(pq)} := H_{p+q-2} - \frac{3}{2p} - \frac{1}{q} \in \mathbb{Z}_{(pq)}`$，并令双整非极点 Miki 和为
   ```math
   W_{\mathrm{Miki}}(p, q) \;:=\; \sum_{\substack{1 \le j \le n-1 \\ j \notin \{m_p,\, m_q,\, 2m_p,\, d\}}} \left(1 - \binom{p+q-2}{2j}\right) \beta_j \beta_{n-j} \;\in\; \mathbb{Z}_{(pq)}.
   ```
   由 $`n = m_p + m_q = 2 m_p + d`$ 处的 Miki 恒等式 (1.1) 移项重排，恒有有理数等式：
   ```math
   \mathcal{I}_{\mathrm{Miki}}(p, q) \;=\; W_{\mathrm{Miki}}(p, q) \;-\; 2\binom{p+q-2}{p-1}\beta_{m_p}\beta_{m_q} \;-\; 2\binom{p+q-2}{2p-2}\beta_{2m_p}\beta_d \;-\; 2 H_{p+q-2}^{(pq)}\,\beta_{m_p+m_q}. \qquad (\text{2.3})
   ```
   检查 (2.3) 右端四项在 $`\mathbb{Z}_{(p)}`$ 中的整性与模 $`p`$ 余数：
   - 第一项 $`W_{\mathrm{Miki}}(p, q) \in \mathbb{Z}_{(p)}`$：无二项式部分跨越 $`2`$ 个完整模 $`m_p`$ 周期加首段 $`1 \dots d-1`$，模 $`p`$ 为 $`2(b^{(p)} *_{\mathrm{cyc}} b^{(p)})_d + \sum_{u=1}^{d-1} b_u^{(p)} b_{d-u}^{(p)}`$；二项式部分当 $`d=1`$ ($`2n=2p`$) 时因 $`\binom{2p}{2j} \equiv 0 \pmod p`$ 全为零，当 $`d \ge 2`$ ($`2n = 2p + 2d - 2`$) 时由 Lucas 定理在三段 $`2j = r p + s`$ ($`r=0,1,2`$) 上的系数恰满足二阶 Pascal 合并 $`\binom{2d-2}{2u} + 2\binom{2d-2}{2u-1} + \binom{2d-2}{2u-2} = \binom{2d}{2u}`$，与首段相减由 $`n=d`$ 的 Miki 恒等式给出 $`2 H_{2d}(1 - \delta_{d,1}) b_d^{(p)} \pmod p`$（当 $`d=1`$ 时 $`0 = 2 H_2 b_1^{(p)} - \frac{1}{4}`$）。故 $`W_{\mathrm{Miki}}(p, q) \equiv 2(b^{(p)} *_{\mathrm{cyc}} b^{(p)})_d + 2 H_{2d} b_d^{(p)} - \frac{1}{4}\delta_{d,1} \pmod p`$。
   - 第二项 $`-\frac{1}{(p-1)(q-1)} T_{\mathrm{pole}}(p, q) \in \mathbb{Z}_{(pq)}`$：由已证 `DoublePrimePoleReciprocity`（$`T_{\mathrm{pole}}(p,q) \equiv -4 b_d^{(p)} \pmod p`$）及 $`(p-1)(q-1) \equiv (-1)(2d-1) \pmod p`$，模 $`p`$ 等于 $`-\frac{4}{2d-1} b_d^{(p)}`$。
   - 第三项 $`-2\binom{2p+2d-2}{2d}\beta_{2m_p}\beta_d`$：因 $`\binom{2p+2d-2}{2d} = -\frac{2p}{2d(2d-1)} + O(p^2)`$（对 $`d=1`$ 为 $`p(2p-1) = -p + O(p^2)`$ 亦吻合！）且 $`p\beta_{2m_p} = \frac{p B_{2p-2}}{2p-2} \equiv +\frac{1}{2} \pmod p`$，该项属 $`\mathbb{Z}_{(p)}`$ 且模 $`p`$ 等于 $`+\frac{2}{2d(2d-1)} b_d^{(p)}`$。
   - 第四项 $`-2 H_{2p+2d-2}^{(pq)}\beta_{2m_p+d} \in \mathbb{Z}_{(p)}`$：因 $`H_{p-1} \equiv \sum_{r=1}^{p-1}\frac{1}{p+r} \equiv 0 \pmod p`$ 且 $`\frac{1}{q} = \frac{1}{p+2d} \equiv \frac{1}{2d} \pmod p`$，有 $`H_{2p+2d-2}^{(pq)} \equiv H_{2d-2} - \frac{1}{2d} \pmod p`$，故模 $`p`$ 等于 $`-2(H_{2d-2} - \frac{1}{2d}) b_d^{(p)}`$。
   将四项中 $`b_d^{(p)}`$ 的系数相加：
   ```math
   2 H_{2d} - \frac{4}{2d-1} + \frac{2}{2d(2d-1)} - 2 H_{2d-2} + \frac{2}{2d} \;=\; -\frac{2}{2d-1} + \frac{2}{d} + \frac{1}{d(2d-1)} \;=\; \frac{2d - 1}{d(2d-1)} \;=\; \frac{1}{d} \;=\; \frac{2}{q - p}!
   ```
   故 $`\mathcal{I}_{\mathrm{Miki}}(p, q) \in \mathbb{Z}_{(p)} \cap \mathbb{Z}_{(q)} = \mathbb{Z}_{(pq)}`$ 且 (2.2) 第一式恒成立！$`\blacksquare`$

> **算术校验与反例 $`V_n`$ 的 100% 彻底崩溃（[exp_12_cross_prime_graph_and_pade.py](../scripts/exp_12_cross_prime_graph_and_pade.py) & `12-C`）**：
> - 对 $`5 \le p < q < 2p-1`$ ($`q \le 113`$) 全部 **169 对奇素数**（含多对孪生素数 $`d=1`$ 与不规则素数对如 $`(37, 59), (59, 67), (67, 101)`$），$`\mathcal{I}_{\mathrm{Miki}}(p, q) \in \mathbb{Z}_{(pq)}`$ 及双向公式 (2.2) **169/169（100%）精确成立**！
> - 将满足全部局部 Kummer 周期与 von Staudt 分母的分散单次命中伪造序列 $`\widetilde{B}_{2j}^{(V)}`$ 代入 (2.1)：在 169 对素数中，**168/169（99.41%）直接发生 $`v_p < 0`$ 或 $`v_q < 0`$ 的局部极点爆炸**；唯一偶然消去极点的一对 $`(p, q) = (13, 19)`$ 其模 $`13`$ 值（$`7 \neq 5`$）与模 $`19`$ 值（$`8 \neq 7`$）双双违背 (2.2)，总破缺率达 **169/169（100%）**！

---

### 2.2 移动窗口互反矩阵 $`R_N^{\mathrm{Euler}}, K_N, R_N^{\mathrm{Miki}}`$ 的两条新代数结构定理

设移动窗口 $`I_N = (N+2, 2N+1]`$ 内全体素数为 $`p_1 < p_2 < \dots < p_K`$。
1. **Euler 极点互反矩阵的对角剥离**：定义 $`(R_N^{\mathrm{Euler}})_{u, v} := T_{\mathrm{pole}}(p_u, p_v) = 2\binom{p_u+p_v-2}{p_u-1} B_{p_u-1} B_{p_v-1}`$ ($`u \neq v`$，对角置 $`0`$)。令对角阵 $`D_N := \mathrm{diag}(p_1 B_{p_1-1}, \dots, p_K B_{p_K-1})`$，以及纯组合二项式整数矩阵 $`(K_N)_{u,v} := \frac{2}{p_u p_v}\binom{p_u+p_v-2}{p_u-1} \in \mathbb{Z}`$ ($`u \neq v`$, $`(K_N)_{u,u} = 0`$)，则恒有精确分解：
   ```math
   R_N^{\mathrm{Euler}} \;=\; D_N \, K_N \, D_N, \qquad \det R_N^{\mathrm{Euler}} \;=\; (\det K_N)\prod_{u=1}^K \bigl(p_u B_{p_u - 1}\bigr)^2. \qquad (\text{2.4})
   ```
2. **Miki 极点干涉矩阵**：定义对称化矩阵 $`(R_N^{\mathrm{Miki}})_{u, v} = (R_N^{\mathrm{Miki}})_{v, u} := \mathcal{I}_{\mathrm{Miki}}(p_u, p_v)`$ ($`1 \le u < v \le K`$，对角置 $`0`$)，它融合了 Hankel 核 $`\beta_{m_u+m_v}`$、外积核 $`\beta_{m_u}\beta_{m_v}`$ 与 Toeplitz 核 $`\beta_{2m_u}\beta_{m_v-m_u}`$，不可对角剥离。

实验 `12-B` 与 `12-C` 揭示并严格证明了这两个窗口矩阵的两条精妙结构定律：

**定理 2.2（纯组合核 $`K_N`$ 的 Lucas 半窗口零块与连续奇数余秩阶梯定理）**
在移动窗口 $`I_N = (N+2, 2N+1]`$ 中，对任意第 $`w`$ 个素数 $`p_w`$（$`1 \le w \le K`$）：
1. $`K_N \bmod p_w`$ 的**左上角 $`w \times w`$？不，$`(w-1)\times(w-1)`$ 主子矩阵恒为全零矩阵**（即对一切 $`1 \le u, v < w`$，$`(K_N)_{u, v} \equiv 0 \pmod{p_w}`$）；
2. $`K_N`$ 在 $`\mathbb{F}_{p_w}`$ 上的余秩无条件满足连续奇数阶梯下界：
   ```math
   \mathrm{corank}_{\mathbb{F}_{p_w}}(K_N) \;\ge\; \max\bigl(0,\ 2w - K - 2\bigr), \qquad \sum_{w=1}^K v_{p_w}(\det K_N) \;\ge\; \sum_{w=\lceil(K+3)/2\rceil}^K (2w - K - 2) \;\sim\; \frac{K^2}{4}. \qquad (\text{2.5})
   ```

**证明**：对任意 $`1 \le u < v < w`$，因 $`p_u, p_v \in (N+2, p_w)`$，有 $`p_u + p_v - 2 \ge (N+3) + (N+5) - 2 = 2N + 6 > 2N + 1 \ge p_w`$，且 $`p_u + p_v - 2 \le 2 p_w - 6 < 2 p_w`$。故上指标 $`p_u + p_v - 2 = 1 \cdot p_w + (p_u + p_v - 2 - p_w)`$，下指标 $`p_u - 1 = 0 \cdot p_w + (p_u - 1)`$。因低位差 $`(p_u - 1) - (p_u + p_v - 2 - p_w) = p_w + 1 - p_v \ge 3 > 0`$，由 **Lucas 定理**得 $`\binom{p_u+p_v-2}{p_u-1} \equiv 0 \pmod{p_w}`$，而 $`p_u p_v \not\equiv 0 \pmod{p_w}`$，故 $`(K_N)_{u,v} \equiv 0 \pmod{p_w}`$！又 $`(K_N)_{u,u} = 0`$，故左上 $`(w-1)\times(w-1)`$ 块全零。因此 $`K_N \bmod p_w`$ 的前 $`w-1`$ 行仅在后 $`K - w + 1`$ 列非零（秩 $`\le K - w + 1`$），后 $`K - w + 1`$ 行秩亦 $`\le K - w + 1`$，总秩 $`\le 2(K - w + 1)`$，余秩 $`\ge K - 2(K - w + 1) = 2w - K - 2`$！$`\blacksquare`$
*(实测对账：`N=55, K=13` 时后 6 个窗口素数 `89, 97, 101, 103, 107, 109` 的实测余秩恰为 **`1, 3, 5, 7, 9, 11`**，100% 踩在理论下界上！)*

**定理 2.3（窗口 Miki 矩阵 $`R_N^{\mathrm{Miki}}`$ 的三体极点超边谐振定理）**
对窗口 $`I_N = (N+2, 2N+1]`$ 内任意三个素数 $`p_u < p_v`$ 与 $`p_w`$，矩阵元 $`\mathcal{I}_{\mathrm{Miki}}(p_u, p_v)`$ 出现 $`p_w^{-1}`$ 分母极点（$`v_{p_w}(\mathcal{I}_{\mathrm{Miki}}(p_u, p_v)) = -1`$），**当且仅当** $`p_w \notin \{p_u, p_v\}`$ 且三素数满足**三体极点谐振条件**之一：
```math
(p_w - 1) \mid (p_u + p_v - 2) \quad \Bigl(\text{即三素数等差数列 } p_u + p_v = 2 p_w \text{ 或三倍谐振 } p_u + p_v = 3 p_w - 1\Bigr) \qquad \text{或} \qquad 2 p_u - 2 = 3(p_w - 1). \qquad (\text{2.6})
```
*(脚本 `12-C` 对 $`N \in \{10, 20, 30, 40, 55\}`$ 共 **1,544 个素数三元组**逐一检验，**1,544/1,544（100%）精确吻合**！)*

---

### 2.3 反证假设下的图代数矛盾测试与“单命中亚临界稀疏森林屏障”

现在对反证假设 $`\mathcal{H}_{\mathrm{irreg}}(N_0)`$（“当 $`N \ge N_0`$ 时窗口 $`I_N = (N+2, 2N+1]`$ 内全体素数 $`p_1 < \dots < p_K`$ 均不规则”）执行 100% 严苛的图密度与行列式高度收支审计：

| 窗口尺度 $`N`$ | 区间 $`I_N = (N+2, 2N+1]`$ 内素数数 $`K`$ | 完全图无向边总数 $`\binom{K}{2}`$ | 真实伯努利碰撞边数（低素数命中 + 高素数命中） | 敌手全不规则单命中 $`V_n`$ 碰撞边数（低 $`p`$ + 高 $`q`$） | 敌手碰撞图平均顶点度 $`\bar{d}_{\mathrm{hit}}`$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $`50`$ | $`11`$ | $`55`$ | $`0 + 1 = 1`$ | $`0 + 1 = 1`$ | $`0.182`$ |
| $`100`$ | $`20`$ | $`190`$ | $`1 + 1 = 2`$ | $`0 + 1 = 1`$ | $`0.100`$ |
| $`250`$ | $`41`$ | $`820`$ | $`3 + 6 = 9`$ | $`2 + 2 = 4`$ | $`0.195`$ |
| $`500`$ | $`73`$ | $`2{,}628`$ | $`6 + 6 = 12`$ | $`4 + 3 = 7`$ | $`0.192`$ |
| $`990`$ | $`132`$ | $`8{,}646`$ | $`5 + 8 = 13`$ | $`8 + 6 = 14`$ | **$`0.212 \ll 1`$** |

**屏障定理 2.4（单窗口双素数互反矩阵面对 $`i(p)=1`$ 时的亚临界稀疏森林屏障）**
在单移动窗口 $`I_N = (N+2, 2N+1]`$（$`K \sim \frac{N}{\log N}`$）内：
1. 对任意边 $`p_u < p_v`$，Euler 互反核 $`T_{\mathrm{pole}}(p_u, p_v)`$ 触发模 $`p_u`$ 零点当且仅当 $`\frac{p_v - p_u}{2} \in I_{p_u}`$（即 $`p_v = p_u + 2a_u`$ 恰为窗口内素数）；触发模 $`p_v`$ 零点当且仅当 $`\frac{p_u - 1}{2} \in I_{p_v}`$（即 $`p_u = 2a_v + 1`$ 恰为窗口内素数）。
2. 若敌手对每个 $`p \in I_N`$ 仅赋予**唯一不规则指标** $`|I_p| = 1`$（$`I_p = \{a_p\}`$），则对每个顶点 $`p_u`$，满足 $`p_v = p_u + 2a_{p_u} \in I_N`$ 的素数 $`p_v`$ **至多只有 $`1`$ 个**（且仅当 $`p_u + 2a_{p_u}`$ 恰为素数时才存在，启发式概率 $`\sim \frac{2}{\log N}`$）；对称地，对每个 $`p_v`$，满足 $`p_u = 2a_{p_v} + 1 \in I_N`$ 的素数 $`p_u`$ **也至多只有 $`1`$ 个**！
3. 因此，即便在完全没有合数损耗的极端最坏情形下，窗口内跨素数碰撞有向图的总边数亦被硬上界锁死在 $`\le 2K`$（实测因素数稀疏性仅为 $`\sim \frac{2K}{\log N} \asymp \frac{N}{(\log N)^2}`$，平均度 $`\bar{d}_{\mathrm{hit}} \sim \frac{4}{\log N} \to 0`$，退化为孤立点与短链组成的**亚临界稀疏森林**）。
4. 在行列式高度对账中，$`K \times K`$ 矩阵 $`R_N^{\mathrm{Euler}} = D_N K_N D_N`$ 的组合核高度为 $`\log|\det K_N| \asymp K N \asymp \frac{N^2}{\log N}`$，而稀疏碰撞在 $`\det D_N = \prod_{u=1}^K (p_u B_{p_u-1})`$ 中仅能提供 $`\le 2K \log(2N) \asymp N`$ 的局部整除增益（差一个维度因子 $`\Theta(N/\log N)`$）；对 $`R_N^{\mathrm{Miki}}`$ 更有 $`\log|\det R_N^{\mathrm{Miki}}| \asymp K N \log N \asymp N^2`$。故**单倍二进窗口 $`I_N = (N+2, 2N+1]`$ 上的矩阵行列式本身尚不足以单独导出排除 $`i(p) = 1`$ 的高度矛盾**；下一步必须将双素数粘合点从单周期 $`2n = p + q - 2`$ 扩展至**长算术级数窗口 $`2n = t(p-1) + (q-1)`$**，使每个单命中 $`a_p`$ 沿着算术级数 $`q \equiv 2a_p + 1 \pmod{p-1}`$ 捕获无穷多素数邻点以迫使碰撞度发散！

---

## 3. 武器三：前缀乘积 $`C_N = \prod_{j=1}^N B_{2j}`$ 的纯正则分母闭式定理与 Padé–Hankel 定量屏障

### 3.1 不规则分母自吸收现象与“正则素数有限 $`\iff M_0^N C_N \in \mathbb{Z}`$”精确等价定理

考察完全不乘任何阶乘因子的纯伯努利前缀乘积：
```math
C_N \;:=\; \prod_{j=1}^N B_{2j} \;\in\; \mathbb{Q}^\times \qquad (N \ge 1).
```
我们在本阶段发现了一条比前期 $`r_N = ((N+2)!)^3 C_N`$ 更加本质的**不规则素数分母完全自吸收定律**：

**定理 3.1（前缀乘积 $`C_N`$ 的 Adams–von Staudt 纯正则分母精确闭式与有限正则素数等价定理）**
记 $`\mathcal{P}_{\mathrm{reg}} := \{2, 3\} \cup \{p \ge 5 \text{ 素数} : i(p) = 0\}`$ 为全体正则素数集（含 $`2, 3`$）。对任意正整数 $`N \ge 1`$：
1. **不规则素数分母恒为零**：对**全宇宙任意不规则素数 $`p`$**（即 $`i(p) \ge 1`$），对**一切** $`N \ge 1`$ 无条件恒有
   ```math
   v_p(C_N) \;\ge\; 0 \qquad \bigl(\text{即 } p \nmid \mathrm{den}(C_N)\ \text{对一切 } N \ge 1 \text{ 恒成立!}\bigr). \qquad (\text{3.1})
   ```
2. **正则素数分母精确闭式**：对 $`p = 2`$ 有 $`v_2(\mathrm{den}(C_N)) = N`$；对任意满足 $`3 \le p \le 2N + 1`$ 的**奇正则素数 $`p \in \mathcal{P}_{\mathrm{reg}}`$**，记极点个数 $`q_N(p) := \left\lfloor \frac{2N}{p - 1} \right\rfloor \ge 1`$，则 $`v_p(C_N) < 0`$ 严格为负，且分母精确等于：
   ```math
   \mathrm{den}\!\left(\prod_{j=1}^N B_{2j}\right) \;=\; 2^N \prod_{\substack{3 \le p \le 2N + 1 \\ p \in \mathcal{P}_{\mathrm{reg}}}} p^{\,q_N(p) \,+\, v_p(q_N(p)!) \,-\, v_p(N!)}, \qquad \lim_{N \to \infty} \frac{v_p(\mathrm{den}(C_N))}{N} \;=\; \frac{p + 1}{(p - 1)^2} \;>\; 0. \qquad (\text{3.2})
   ```
   特别地，对一切 $`N \ge 1`$，分母素因子支撑集精确为 $`\mathrm{Supp}(\mathrm{den}(C_N)) = \{p \le 2N + 1 : p \in \mathcal{P}_{\mathrm{reg}}\}`$！
3. **有限正则素数的指数整化充要判据**：**全宇宙只有有限多个正则素数，当且仅当存在某个正整数常数 $`M_0 \ge 1`$，使得对一切 $`N \ge 1`$ 都有 $`z_N := M_0^N \prod_{j=1}^N B_{2j} \in \mathbb{Z}`$**！

**严格证明**：
1. 设 $`p \ge 5`$ 为奇素数，$`m_p = \frac{p-1}{2}`$，将正整数划分为长度为 $`m_p`$ 的周期块 $`B_t = [(t-1)m_p + 1,\, t m_p]`$ ($`t \ge 1`$)。
   - 当 $`j = t m_p`$（块右端点极点）时，由 von Staudt–Clausen 定理，$`v_p(B_{2 t m_p}) = -1`$；
   - 当 $`m_p \nmid j`$（块内部点）时，$`\frac{B_{2j}}{2j} \in \mathbb{Z}_{(p)}`$，故 $`v_p(B_{2j}) = v_p(j) + v_p\bigl(\frac{B_{2j}}{2j}\bigr) \ge v_p\bigl(\frac{B_{2j}}{2j}\bigr) \ge 0`$（Adams 定理）。
   若 $`p`$ 为**不规则素数**，存在 $`a_p \in \{1, \dots, m_p - 1\}`$ 使 $`p \mid \mathrm{num}(\frac{B_{2a_p}}{2a_p})`$。由 Kummer 同余，在每个块 $`B_t`$ 内，位置 $`j_t = (t-1)m_p + a_p`$ 均满足 $`v_p(B_{2 j_t}) \ge +1`$，且 **$`j_t < t m_p`$ 永远严格排在该块右端极点 $`t m_p`$ 之前**！因此对任意 $`N \ge 1`$（设 $`q = \lfloor N/m_p \rfloor`$），$`[1, N]`$ 中极点恰有 $`q`$ 个（总贡献 $`-q`$），而不规则命中点 $`j_1, \dots, j_q \le q m_p \le N`$ 至少已有 $`q`$ 个（总贡献 $`\ge +q`$），故 $`v_p(C_N) \ge q - q = 0`$ 对一切 $`N \ge 1`$ 恒成立！
2. 若 $`p \ge 3`$ 为**奇正则素数**（$`i(p) = 0`$），则对一切 $`m_p \nmid j`$ 有 $`v_p\bigl(\frac{B_{2j}}{2j}\bigr) = 0 \implies v_p(B_{2j}) = v_p(j)`$。注意 $`\gcd(m_p, p) = 1 \implies v_p(t m_p) = v_p(t)`$，求和立得：
   ```math
   v_p(C_N) \;=\; \sum_{t=1}^{q_N(p)} (-1) \;+\; \sum_{\substack{1 \le j \le N \\ m_p \nmid j}} v_p(j) \;=\; -q_N(p) + \left(v_p(N!) - \sum_{t=1}^{q_N(p)} v_p(t)\right) \;=\; v_p(N!) - q_N(p) - v_p\bigl(q_N(p)!\bigr).
   ```
   利用 Legendre 严格上界：对一切 $`N \ge 1`$，$`v_p(N!) \le \left\lfloor \frac{N - 1}{p - 1} \right\rfloor`$（当 $`N \ge 1`$ 时 $`v_p(N!) = \sum_{r\ge 1}\lfloor N/p^r\rfloor < \frac{N}{p-1}`$，因两者为整数故 $`v_p(N!) \le \lfloor \frac{N-1}{p-1}\rfloor`$）。而当 $`p \le 2N + 1`$ 时 $`q_N(p) = \lfloor \frac{2N}{p-1}\rfloor \ge 1`$，且 $`\lfloor \frac{2N}{p-1}\rfloor - \lfloor \frac{N-1}{p-1}\rfloor \ge \lfloor \frac{N+1}{p-1}\rfloor \ge 0`$（当 $`N \ge m_p`$ 且 $`N < p`$ 时 $`v_p(N!) = 0 < 1 \le q_N(p)`$；当 $`N \ge p`$ 时 $`\frac{2N}{p-1} - 1 - \frac{N-1}{p-1} = \frac{N - p + 2}{p - 1} > 0 \implies q_N(p) > v_p(N!)`$），故恒有 $`v_p(C_N) \le v_p(N!) - q_N(p) < 0`$！渐近斜率由 $`\frac{v_p(M!)}{M} \to \frac{1}{p-1}`$ 给出 $`\frac{2}{p-1} + \frac{2}{(p-1)^2} - \frac{1}{p-1} = \frac{p+1}{(p-1)^2} > 0`$。对 $`p=2`$，每个 $`B_{2j}`$ 满足 $`v_2(B_{2j}) = -1`$，故 $`v_2(C_N) = -N`$。合并即得 (3.2)（脚本 `12-C` 对 $`1 \le N \le 100`$ **100/100 精确相等**！）。
3. 若 $`\mathcal{P}_{\mathrm{reg}}`$ 有限，取 $`M_0 := 2 \prod_{p \in \mathcal{P}_{\mathrm{reg}}\setminus\{2\}} p^{\lceil 3/(p-1)\rceil}`$（因 $`q_N(p) + v_p(q_N(p)!) - v_p(N!) \le q_N(p)(1 + \frac{1}{p-1}) \le \frac{2p}{(p-1)^2} N \le \lceil \frac{3}{p-1}\rceil N`$ 对 $`p \ge 3`$ 恒成立），则对一切 $`N \ge 1`$ 有 $`M_0^N C_N \in \mathbb{Z}`$（在仅 `{2,3,5,7}` 正则的伪造模型中取 $`M_0 = 210`$，实测 $`1 \le N \le 80`$ **80/80 全为纯整数**）；反之，若 $`M_0^N C_N \in \mathbb{Z}`$ ($`\forall N \ge 1`$)，对任意奇正则素数 $`p`$ 取 $`N = \frac{p-1}{2}`$ 得 $`v_p(C_N) = -1 \implies p \mid M_0`$，故 $`\mathcal{P}_{\mathrm{reg}}`$ 必有限！$`\blacksquare`$

---

### 3.2 序列 $`z_N = M_0^N C_N`$ 的 Hankel 主对角主导律与三阶消 $`\pi`$ 对数差分 / Padé 定量屏障定理

在反证假设 $`z_N = M_0^N \prod_{j=1}^N B_{2j} \in \mathbb{Z}`$ ($`\forall N \ge 1`$) 下，令正整数 $`Z_N := (-1)^{N(N-1)/2} z_N \in \mathbb{Z}_{\ge 1}`$，$`F_N := (2M_0)^N \prod_{j=1}^N (2j)! \in \mathbb{Z}_{\ge 1}`$，$`\mathcal{Z}_\infty := \prod_{j=1}^\infty \zeta(2j) \approx 1.81979948`$。由 Euler 公式有精确解析表示：
```math
Z_N \;=\; F_N \, (2\pi)^{-N(N+1)} \prod_{j=1}^N \zeta(2j) \;=\; F_N \, (2\pi)^{-N(N+1)} \, \mathcal{Z}_\infty \Bigl(1 - 2^{-2N-2} + O(4^{-N})\Bigr). \qquad (\text{3.3})
```

我们对所有企图从 $`Z_N \in \mathbb{Z}`$ 构造 $`0 < |\Lambda_N| < 1`$（违反有理整数乘积公式）的 Hankel 行列式与对数差分 / Padé 线性型给出严格的定量屏障证明：

**屏障定理 3.2（超阶乘严格二阶对数凸性下的 Hankel 反坍缩与 Padé 高度-精度 $`\Theta(N\log N)`$ 鸿沟定理）**
1. **Hankel 行列式的主对角严格主导律（无超阶乘对消）**：
   序列 $`\log Z_n = n^2 \log n + O(n^2)`$ 具有严格正且发散的二阶差分 $`\Delta^2 \log Z_n = \log\frac{Z_{n+2}Z_n}{Z_{n+1}^2} = \log\left|\frac{B_{2n+4}}{B_{2n+2}}\right| = 2\log n + O(1) \to +\infty`$。因此对任意固定维数 $`d \ge 2`$，在对称群 $`S_d`$ 的一切非恒等置换 $`\sigma \neq \mathrm{id}`$ 上，严格凸不等式给出
   ```math
   \prod_{i=0}^{d-1} Z_{S + i + \sigma(i)} \;\le\; O\bigl(S^{-2}\bigr) \prod_{i=0}^{d-1} Z_{S + 2i} \qquad (S \to \infty),
   ```
   故整系数 Hankel 行列式渐近锁定于主对角乘积：
   ```math
   \left|\det_{0 \le i,j < d}\bigl(z_{S+i+j}\bigr)\right| \;=\; \Bigl(1 + O(S^{-2})\Bigr)\prod_{i=0}^{d-1} |z_{S+2i}| \;\asymp\; \exp\bigl(d\, S^2 \log S\bigr) \;\longrightarrow\; +\infty, \qquad (\text{3.4})
   ```
   绝不发生类似平滑伯努利数 $`\widetilde{\Delta}_N`$ 的正交多项式消去坍缩。
2. **三阶消 $`\pi`$ 对数差分与高阶 Padé 线性型的高度-余项两难壁垒**：
   - 因 $`(2\pi)^{-n(n+1)}`$ 携带关于 $`n`$ 的二次指数 $`g(n) = n(n+1)`$，同时消去超越底数 $`(2\pi)^2`$、未知常数 $`M_0`$、无穷积常数 $`\mathcal{Z}_\infty`$ 与超阶乘 $`(2n)!`$ 的最低阶代数组合是**三阶对数差分** $`\Delta^3 g(n) \equiv 0`$：定义两个不等正整数（在反证假设 $`Z_n \in \mathbb{Z}`$ 下无需任何通分即属于 $`\mathbb{Z}_{\ge 1}`$）：
     ```math
     U_N \;:=\; (2N+4)(2N+3)\, Z_{N+3}\, Z_{N+1}^3, \qquad V_N \;:=\; (2N+6)(2N+5)\, Z_{N+2}^3\, Z_N.
     ```
     则 $`U_N - V_N \in \mathbb{Z}`$ 满足精确渐近（因 $`\zeta(2N+6)\zeta(2N+2) - \zeta(2N+4)^2 = 9 \cdot 2^{-2N-6} + O(3^{-2N}) > 0`$）：
     ```math
     0 \;<\; U_N - V_N \;=\; V_N \left(\frac{\zeta(2N+6)\zeta(2N+2)}{\zeta(2N+4)^2} - 1\right) \;\sim\; \frac{9}{64}\, 2^{-2N}\, V_N. \qquad (\text{3.5})
     ```
   - **定量收支鸿沟**：尽管解析因子实现了精确的指数级对消增益 $`-\log\bigl(\frac{9}{64} 2^{-2N}\bigr) = 2N\log 2 + \log\frac{64}{9} = \Theta(N)`$，但不约分整数项的基准高度为 $`\log V_N \sim 4 N^2 \log N`$，导致剩余整数差 $`\log|U_N - V_N| \sim 4 N^2 \log N - (2\log 2)N \to +\infty`$（见下表 $`N = 10 \dots 95`$ 精确账本）；
   - **公因子约分悖论**：若试图约去 $`U_N`$ 与 $`V_N`$ 的巨型公因子（代入 $`Z_{N+k} = Z_N M_0^k \prod_{r=1}^k \frac{A_{2N+2r}}{D_{2N+2r}}`$ 并约去 $`Z_N^4 M_0^6`$），则前缀整性假设 $`Z_N \in \mathbb{Z}`$ 被 **100% 代数约除**，退化为对真实伯努利分子分母恒成立的无条件恒等式（高度仍为 $`\sim 4 N \log N > 2N\log 2`$）！同理，用长度 $`L`$ 的高阶多点乘积消去前 $`R \asymp L`$ 个 Dirichlet 谐波 $`2^{-2N}, \dots, R^{-2N}`$ 仅能获得 $`\Theta(N \log L)`$ 的解析增益，永远无法追平累积阶乘体积 $`\Theta(L N^2 \log N)`$。

| 尺度 $`N`$ | 基准对数高度 $`\log V_N`$ ($`\sim 4N^2\log N`$) | 实测解析对消增益 $`\log(V_N / \lvert U_N - V_N \rvert)`$ | 理论一阶增益 $`2N\ln 2 + \ln\frac{64}{9}`$ | 剩余线性型对数 $`\log\lvert U_N - V_N \rvert`$ | 高度 / 精度发散比 $`\frac{\log V_N}{\text{Gain}}`$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $`10`$ | $`51.20`$ | $`15.8240`$ | $`15.8253`$ | $`+35.37`$ | $`3.24`$ |
| $`20`$ | $`1{,}144.92`$ | $`29.6876`$ | $`29.6882`$ | $`+1{,}115.23`$ | $`38.57`$ |
| $`40`$ | $`8{,}290.39`$ | $`57.4135`$ | $`57.4141`$ | $`+8{,}232.98`$ | $`144.40`$ |
| $`60`$ | $`23{,}688.43`$ | $`85.1394`$ | $`85.1400`$ | $`+23{,}603.29`$ | $`278.23`$ |
| $`80`$ | $`48{,}614.42`$ | $`112.8653`$ | $`112.8659`$ | $`+48{,}501.56`$ | $`430.73`$ |
| $`95`$ | **$`74{,}113.84`$** | **$`133.6597`$** | **$`133.6603`$** | **$`+73{,}980.19`$** | **$`554.50 \to \infty`$** |

---

## 4. 总结与通往下一轮终极攻坚的精确路标

1. **本轮已彻底打通的全新正面武器库**：
   - **Miki 跨周期降维桥接体系（定理 1.1–1.6）**：首次用纯模 $`p`$ 基本区间伯努利数的循环自卷积 $`(b *_{\mathrm{cyc}} b)_a`$ 显式重构了不规则对的模 $`p^2`$ 一阶 Kummer 导数 $`2\delta_a`$（及三次 Miki 对模 $`p^3`$ 的二阶降维），建立了 Kummer 导数与正负 Fermat 商二次积 $`q_p(a)q_p(p-a)`$ 的无 $`w_p`$ 傅里叶对偶，并意外收获了连接模 $`p`$ 伯努利二次型与 Wieferich 素数 $`q_p(2)^2`$ 的纯代数充要判据（定理 1.3，$`p=1093, 3511`$ 实测归零）。
   - **双素数纯极点干涉双向互反核（定理 2.1–2.3）**：构造出局部极点 100% 自抵消的跨素数核 $`\mathcal{I}_{\mathrm{Miki}}(p, q) \in \mathbb{Z}_{(pq)}`$，在完全脱钩 Clausen 余项 $`w_p, w_q`$ 的前提下将两素数的循环自卷积双向锁死，**100% 击穿分散单次命中伪造序列 $`\widetilde{B}_{2j}^{(V)}`$**；同时揭示了窗口矩阵 $`K_N`$ 的 Lucas 奇数余秩阶梯与 $`R_N^{\mathrm{Miki}}`$ 的三体极点超边谐振。
   - **前缀乘积纯正则分母等价律（定理 3.1）**：证明了不规则素数在前缀乘积 $`C_N = \prod_{j=1}^N B_{2j}`$ 中的分母恒被前置零点 100% 吸收，将“无穷多正则素数”无条件等价转化为“对任意 $`M_0 \ge 1`$，存在 $`N`$ 使 $`M_0^N C_N \notin \mathbb{Z}`$”。
2. **精确锁定的下一步突破口（跨越屏障定理 2.4 与 3.2）**：
   - 屏障 3.2 严格证明纯阿基米德 $`\zeta(2n) \to 1`$ 逼近无法抗衡 $`C_N`$ 的 $`\Theta(N^2 \log N)`$ 超阶乘高度；屏障 2.4 严格证明单倍窗口 $`(N+2, 2N+1]`$ 内的单周期粘合 $`2n = p + q - 2`$ 面对 $`i(p) = 1`$ 时仅产生平均度 $`O(1/\log N)`$ 的稀疏森林。
   - **唯一能够让单命中碰撞度突破临界阈值的下一代构造**是：**多周期算术级数双素数极点干涉图**——即对固定不规则素数 $`p`$（设 $`a_p \in I_p`$）与满足算术级数同余 **$`q \equiv 2 a_p + 1 \pmod{p - 1}`$** 的**整族大素数 $`q \in (X, 2X]`$**（由 `ERH` / Linnik–Dirichlet 定理，此类素数有 $`\asymp \frac{X}{\varphi(p-1)\log X} \to \infty`$ 个！），在多倍粘合点 $`2n = (p - 1) + (q - 1)`$ 处同时施加 Euler 极点互反与 Miki 极点干涉核 $`\mathcal{I}_{\mathrm{Miki}}(p, q)`$，在一个固定中心素数 $`p`$ 与无穷多射线素数 $`q`$ 构成的**高维星型/二分稠密碰撞图**上发动模 $`p`$ 与模 $`q`$ 的双向消元！
