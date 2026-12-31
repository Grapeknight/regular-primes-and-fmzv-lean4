# 第 21 卷：Matsusaka Cayley–多对数 Hoffman 对偶核的左/双边零空间消留数审计、低-$`\nu`$ 析取密度突破与 Maesaka–Ono 双边 $`{}_2H_2`$ 母函数结构定理

> **生成日期**：2026-12-28  
> **配套精确算术验证脚本与原始数据库**（100% 严格存放于 `scripts\`）：
> - [exp21_task1_ss_remainder.py](../scripts/exp21_task1_ss_remainder.py) & [out_21_task1_ss_remainder.json](../scripts/out_21_task1_ss_remainder.json)：不假设 $`(V_p)`$ 的无条件 Sakugawa–Seki 二项多项式矩余项精确主公式推导，在 $`p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}`$ 上对**全部 511 个 $`1 \le \mathrm{wt}(\boldsymbol{k}) \le 9`$ 指标与全部 $`0 \le l \le p-2`$（共 `129,794` 组点对点检验）实现 `0` 误差核验**，并实测 $`p = 37 \in W_5`$ 处余项矩阵 `rk(K - G) = 15m` 的满非空列秩吞噬效应；
> - [exp21_task2_nullspace_and_low_nu.py](../scripts/exp21_task2_nullspace_and_low_nu.py)、[exp21_task2_bilateral_and_density.py](../scripts/exp21_task2_bilateral_and_density.py)、[out_21_task2_nullspace_and_low_nu.json](../scripts/out_21_task2_nullspace_and_low_nu.json) & [out_21_deep_audit.json](../scripts/out_21_deep_audit.json)：单独隔离 $`Z_{\mathcal{A}}(5)`$ 与 $`Z_{\mathcal{A}}(7)`$ 的单边左零空间与双边迷向（Bilateral Isotropic）子空间穷尽搜索、小中尺度 `DomainMatrix(ZZ/QQ).det()` 精确行列式与全素数 $`\mathbb{Q}_p`$-SNF 极点成本测定，以及二元析取 $`(Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5))`$ 与三元析取 $`(Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5), Z_{\mathcal{A}}(7))`$ 的低-$`\nu`$ 筛选非奇异证书与几何网格精确对数下密度提升；
> - [exp21_task3_maesaka_ono.py](../scripts/exp21_task3_maesaka_ono.py)、[exp21_task3_closed_forms.py](../scripts/exp21_task3_closed_forms.py) & [out_21_task3_maesaka_ono.json](../scripts/out_21_task3_maesaka_ono.json)：Maesaka–Ono 2026 双边 $`{}_2H_2`$ 全谱偶伯努利母函数 $`F_p(t)`$ 在 $`7 \le p \le 103`$ 全部 24 个素数（含不规则素数 $`37, 59, 67, 101, 103`$）上的未截断全次数多项式精确分解、高次空白带定理、Vandermonde 单项二项式求值主定理、Fermat 商模 $`p^2/p^4`$ 闭合式与不规则指数 $`i(p)`$ 约束边界裁决。

---

## 全局执行摘要（Executive Summary）

针对前序第 17 卷 [17_Higher_Terminal_Indices_Bp7_Bp9_Unimodular_Kernel.md](./17_Higher_Terminal_Indices_Bp7_Bp9_Unimodular_Kernel.md) 单区间 $`S_p = (p/4, p/3)`$ 一维有理部分分式核在 $`B_{p-7}`$（即 $`Z_{\mathcal{A}}(7) \neq 0`$）上卡于 **`-1.50 n^2`**（相对收支完成率 $`\eta := \frac{\mathcal{A}_W + |\mathcal{C}_\infty|}{\mathcal{E}_{\mathrm{pole}}} = \frac{4.58}{6.08} = \mathbf{75.3\%}`$）的瓶颈，本卷将“左/双边零空间消留数”与“低-$`\nu`$ / 偶对偶前缀筛选”系统嫁接至 Matsusaka (2026) [FMZV.tex](../references/arxiv_papers/2611.36287/FMZV.tex) 的 Cayley–多对数二项矩矩阵 $`(K_m)_{(i,\boldsymbol{u}),(j,\boldsymbol{v})} = \Lambda_{\boldsymbol{u}*\boldsymbol{v}}(b_i(X)b_j(X))`$，并对 Maesaka–Ono (2026) 双边 $`{}_2H_2`$ 母函数 $`F_p(t)`$ 进行了完整的模 $`p`$ 与模 $`p^2`$ 代数探测。

### 核心定量裁决与三大突破定论

1. **任务 21.1 定论（无条件 Sakugawa–Seki 余项主公式与 `15m` 满列秩吞噬定律）**：
   - 从第一性原理证出无需任何消失假设 $`(V_p)`$ 的三步伸缩对偶恒等式，显式给出一切 $`1 \le \mathrm{wt}(\boldsymbol{k}) \le 9`$、一切素数 $`p \ge 11`$、一切次数 $`0 \le l \le p-2`$ 的精确模 $`p`$ 余项展开（注意权重 8 处 Padovan 维数跳跃 $`d_8 = 2`$，基为 $`\{Z_p(3)Z_p(5),\, U_p(8):=\zeta_p(1,2,5)\}`$），在 10 个测试素数共 **`129,794` 次检验中达成 `0` 误差**。
   - **关于 $`l`$ 依赖性的严苛裁决**：对 $`\mathrm{wt}(\boldsymbol{k}) \le 7`$，余项 $`\Delta_{p,\boldsymbol{k}}(b_l)`$ 虽落在 15 个低权泛函 $`\{\Lambda_{\boldsymbol{\mu}} : 1 \le \mathrm{wt}(\boldsymbol{\mu}) \le 4\}`$ 的线性张成空间中，但在二项式乘积矩阵 $`b_i(X)b_j(X) = \sum_l C_{ij}^l b_l(X)`$ 下，**单个低权泛函 $`\Lambda_{(1)}(b_i b_j)`$ 关于 $`(i, j)`$ 即张成满秩 $`m`$，15 个低权泛函在 $`K_m - G_{p,m}`$ 中联合张成全部 `15m` 个非空列（满列秩）**！特别在自然界真实 $`W_5`$ 素数 **$`p = 37`$**（$`Z_{37}(5) \equiv 0`$ 但 $`Z_{37}(3) \not\equiv 0 \pmod{37}`$，$`m = 12`$）上实测：$`\mathrm{rank}_{\mathbb{F}_{37}}(G_{37,12}) = 37`$，但因 $`Z_{37}(3) \neq 0`$ 驱动 $`\mathrm{rank}_{\mathbb{F}_{37}}(K_{12} - G_{37,12}) = \mathbf{180 = 15m}`$，致使 $`\mathrm{rank}_{\mathbb{F}_{37}}(K_{12}) = \mathbf{192 = 16m}`$（**原有的 155 维秩亏被 100% 吞噬归零**）。因此，不消去低阶 $`Z_p(3)`$（及 $`Z_p(5)`$）余项绝无可能隔离高阶末项。

2. **任务 21.2 定论（单独隔离 $`Z_{\mathcal{A}}(5), Z_{\mathcal{A}}(7)`$ 的负裁决 vs 低-$`\nu`$ 析取密度的 177 倍正突破）**：
   - **(a) 单独隔离 $`Z_{\mathcal{A}}(5)`$ 与 $`Z_{\mathcal{A}}(7)`$ 的 100% 诚实负裁决**：
     - 揭示了 Matsusaka 框架的**探测权重位移守恒律**：因 $`\mathrm{rank}_{\mathbb{F}_p} G_{p,m} \le p`$ 恒成立，伯努利信号仅通过余项与引理 4.1 真前缀（最高权重 $`W_{\max}-1`$）进入，故 $`\mathrm{wt}(\boldsymbol{u}*\boldsymbol{v}) \le 7`$ 完全不含 $`Z_p(7)`$，**单独探测 $`Z_{\mathcal{A}}(7)`$ 必须上探至总权重 $`W_{\max} \in \{8, 9\}`$**。
     - 揭示了 **Weapon B 在 Stuffle 乘积下的对偶前缀污染律**：在 $`1 \le \mathrm{wt}(\boldsymbol{k}) \le 9`$ 中虽有 **63 个单指标**同时免除 $`(Z_3, Z_5)`$ 余项并无条件保住引理 4.1 的 `+1` 省税，但 Hoffman 对偶与 stuffle 乘积 $`*`$ 高度非交换，偶对偶指标相乘（如 $`(1,1)*(1,2,1)`$）立即重新涌现 $`Z_p(3), Z_p(5), Z_p(3)^2`$ 余项与真前缀污染。
     - 穷尽单边左零空间与双边迷向子空间后，构造出确实**非奇异**（经 `DomainMatrix(ZZ/QQ).det() != 0` 验证）的最优双边迷向核：对 $`Z_{\mathcal{A}}(5)`$ 在 $`\mathcal{I}_4 \times \mathcal{I}_4`$ 中达 $`6 \times 6`$（$`R=C=1`$，渐近净盈余 **`-0.6458 n^2`**）；对 $`Z_{\mathcal{A}}(7)`$ 在 $`\mathcal{I}_4 \times \mathcal{I}_4`$ 与 $`\mathcal{I}_4 \times \mathcal{I}_5`$ 中达 $`4 \times 4`$ 与 $`4 \times 5`$（渐近净盈余 **`-0.8236 n^2`**，若真前缀亦消净为 **`-0.6349 n^2`**）。
     - **双标尺公平对标（防止量纲幻觉）**：尽管 `-0.8236 n^2` 按矩阵维数 $`n = N_{\mathrm{blk}} m`$ 归一化的绝对数值小于第 17 卷一维核的 `-1.50 n^2`，但因 Matsusaka 核的全区间求和模 $`p`$ 秩界为 $`\le p`$（压缩率 $`\mu = 1`$，而非单区间步函数的 $`\mu = 1/12`$），迷向消元将有效通道比 $`N_{\mathrm{blk}}/(R+C)`$ 从 $`5.33`$ 压至 $`2.0`$，使秩亏收益从 $`0.38\,n^2`$ 二次坍缩至仅 $`0.1667\,n^2`$；其**相对收支完成率 $`\eta = \frac{0.1667 + 0.3466}{1.3368} = \mathbf{38.4\%}`$（保 `+1` 时 `44.7%`）仍显著低于第 17 卷一维有理核 `Variant 1C` 的 `75.3%`**，未能翻正。
   - **(b) 低-$`\nu`$ 指标筛选在二元与三元析取中的重大正突破**：
     - **二元析取 $`(Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5))`$**：从 $`\mathcal{I}_4`$ 精准剔除 4 个高-$`\nu`$ 指标 $`\{(1,1,1,1), (1,1,1), (2,1,1), (1,2,1)\}`$ 并取黄金次数比 $`(R, C) = (3, 2)`$（$`N_{\mathrm{blk}} = 24`$），在 $`m_0 = 2, p_{\mathrm{scale}} = 11`$ 处严格证得 $`\det K_2 \equiv 5 \not\equiv 0 \pmod{11}`$，将净盈余从 Matsusaka 原论文的 `+0.0211 m^2`（`+0.000082 n^2`）**暴涨至 `+6.2193 m^2`（同款分割）/ `+8.4217 m^2`（最优分割，`+0.01462 n^2`，同维提升 178 倍）**，将满足 $`\eth_p \le 5`$ 的素数**严格对数下密度从 `1.162 × 10^{-4}` 提升 `177 倍` 至 `2.055 × 10^{-2}`（`> 2.05%`）**！
     - **三元析取 $`(Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5), Z_{\mathcal{A}}(7))`$**：利用 $`W_{\max} = 8`$ 仅涉权重 $`\le 7`$ 前缀（完美规避 $`d_8 = 2`$ 的 $`\zeta_{\mathcal{A}}(1,2,5)`$），在对称核 $`\mathcal{I}_4 \times \mathcal{I}_4`$（$`m_0 = 5, p_{\mathrm{scale}} = 11, \det K_5 \equiv 5 \pmod{11}`$）与去全 `1` 核 $`(\mathcal{I}_4 \setminus \{(1^4)\})^2`$（$`m_0 = 6, p_{\mathrm{scale}} = 13, \det K_6 \equiv 12 \pmod{13}`$）上将净盈余推至 **`+29.8540 m^2`（`+0.11662 n^2`）与 `+27.2912 m^2`（`+0.12129 n^2`）**，**无条件严格证明至少 `16.35%`（$`\underline{\delta}_{\log} \ge 0.16346`$）的素数满足 $`\eth_p \le 7`$**！

3. **任务 21.3 定论（Maesaka–Ono 多项式 $`F_p(t)`$ 的高次空白带、Vandermonde 求值主定理与 $`i(p)`$ 屏障）**：
   - 严格证明未截断多项式 $`F_p(t) \in \mathbb{F}_p[t]`$ 的真实次数为 **$`2p - 2`$**（首项 $`-t^{2p-2}`$），且在 $`\frac{3(p-1)}{2} < k < 2p - 2`$ 的整整 $`\frac{p-3}{2}`$ 个高次幂上恒有 **$`[t^k]F_p(t) \equiv 0 \pmod p`$**（高次空白带定理）。
   - 发现并纯代数证明了 **Vandermonde 单项二项式求值主定理**：对一切 $`1 \le m_0 \le \frac{p-1}{2}`$，$`F_p(m_0) \equiv 1 + \frac{1}{4}\binom{2m_0}{m_0}^2 \binom{2p-4m_0}{p-2m_0} \pmod p`$；对一切 $`\frac{p+1}{2} \le m_0 \le p-1`$，$`F_p(m_0) \equiv 1`$ 且 $`F_p'(m_0) \equiv 0 \pmod p`$。由此导出普适根整除律 $`t^{\eth_p} \prod_{m=1}^{\lfloor(p-1)/4\rfloor}(t-m) \prod_{m=(p+1)/2}^{p-1}(t-m)^2 \mid (F_p(t)-1)`$（纯次数比较即给出 $`\eth_p \le \lceil \frac{3(p-1)}{4} \rceil`$），并给出 $`t = \pm 1/2, \pm 1/3, \pm 1/4, \pm 1/6`$ 模 $`p \sim p^4`$ 的精确闭合式（如 $`F_p(1/2) \equiv 1 - p^2 + (4q_p(2)-3)p^3 \pmod{p^4}`$，$`F_p(-1/2) \equiv \frac{3}{2} - 2q_p(2)p \pmod{p^2}`$）。同时证明因 $`\mathbb{F}_p^\times`$ 上 Fermat 周期混叠 $`m_0^{p-1} \equiv 1 \pmod p`$ 与稀疏中间系数归零不改变固定点根重数，仅由 $`F_p(t)`$ 无法导出非平凡的 $`i(p)`$ 上界。

| 构造方案与问题类别 | 目标命题 | 矩阵通道规格 $`(A, B; R, C; N_{\mathrm{blk}})`$ | 非奇异证书 $`(m_0, p_{\mathrm{scale}}, \det \bmod p)`$ | 阿基米德率 $`\mathcal{C}_\infty / n^2`$ | 极点成本 $`\mathcal{E}_{\mathrm{pole}} / n^2`$ | 秩亏收益 $`\mathcal{A}_W / n^2`$ | **净盈余** $`\mathrm{Surplus} / n^2`$ *(及 `/ m^2`)* | 收支完成率 $`\eta`$ / **严格对数下密度 $`\underline{\delta}_{\log}`$** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **[第 17 卷一维核基准]** `Variant 1C` ($`S_p=(p/4,p/3)`$) | **$`Z_{\mathcal{A}}(7) \neq 0`$** | 单通道有理核 ($`\mu=1/12`$) | 精确 `det != 0` ($`n \le 48`$) | `-0.2200` | `6.0779` | `4.3596` | **`-1.50 ~ -1.60 n^2`** | $`\eta = \mathbf{75.3\%}`$ *(未翻正)* |
| **任务 21.2(a)** $`\mathcal{I}_4 \times \mathcal{I}_4`$ 双边迷向核 (消 $`Z_3, Z_3^2`$) | **$`Z_{\mathcal{A}}(5) \neq 0`$** | `(6, 6; 1, 1; 6)` | $`m=2,3`$ 精确 `det != 0` | `-0.2310` | `1.0370` *(无+1)* | `0.1912` | **`-0.6458 n^2`** *(`-23.25 m^2`) | $`\eta = \mathbf{40.7\%}`$ (一维核已 `+0.205 n^2` 翻正)* |
| **任务 21.2(a)** $`\mathcal{I}_4 \times \mathcal{I}_4`$ 双边迷向核 (消 $`Z_3,Z_5,Z_3^2,U_8`$) | **$`Z_{\mathcal{A}}(7) \neq 0`$** | `(4, 4; 1, 1; 4)` | $`m=2,3`$ 精确 `det != 0` | **`-0.3466`** | `1.3368` *(无+1)*<br>`1.1481` *(有+1)* | `0.1667` | **`-0.8236 n^2`** *(无+1)*<br>**`-0.6349 n^2`** *(有+1) | $`\eta = \mathbf{38.4\% \sim 44.7\%}`$ (不及一维核 `75.3%`)* |
| **任务 21.2(a)** $`\mathcal{I}_4 \times \mathcal{I}_5`$ 双边迷向核 (消低阶留 $`Z_7`$) | **$`Z_{\mathcal{A}}(7) \neq 0`$** | `(4, 5; 5, 4; 20)` | $`m=1`$ ($`n=20`$) 精确 `det != 0` | `-0.3119` | `1.2981` *(无+1)* | `0.1256` | **`-0.8606 n^2`** *(无+1) | $`\eta = \mathbf{33.7\%}`$ (未翻正)* |
| **[Matsusaka 2026 原基准]** 满池 $`\mathcal{I}_3 \times \mathcal{I}_4`$ | **$`(Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5))`$** | `(8, 16; 2, 1; 16)` | `(4, 17, 6)` | `-0.1300` | `0.5068` *(原文)*<br>`0.5047` *(最优)* | `0.3770` *(原文)*<br>`0.3772` *(截正)* | **`+0.000082 n^2`** *(`+0.0211 m^2`)*<br>`+0.00250 n^2` *(`+0.6388 m^2`)* | $`\eta = 100.02\%`$<br>$`\underline{\delta}_{\log} \ge \mathbf{1.162 \times 10^{-4}}`$ |
| **【新突破】任务 21.2(b) 低-$`\nu`$ 紧凑核** $`\mathcal{I}_3[7] \times \mathcal{I}_4[14]`$ | **$`(Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5))`$** | `(7, 14; 2, 1; 14)` | **`(3, 11, 4)`** | `-0.1485` | `0.4832` | `0.3604` | **`+0.01118 n^2`** *(`+2.1905 m^2`) | $`\eta = \mathbf{104.5\%}`$*<br>*$`\underline{\delta}_{\log} \ge \mathbf{1.577 \times 10^{-2}}`$ (**136×**)* |
| **【新突破】任务 21.2(b) 低-$`\nu`$ 冠军核** $`\mathcal{I}_3[8] \times \mathcal{I}_4[12]`$ | **$`(Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5))`$** | `(8, 12; 3, 2; 24)` | **`(2, 11, 5)`** | `-0.1444` | `0.5250` | `0.3952` | **`+0.01462 n^2`** *(`+8.4217 m^2`) | $`\eta = \mathbf{103.5\%}`$*<br>*$`\underline{\delta}_{\log} \ge \mathbf{2.055 \times 10^{-2}}`$ (**177×**)* |
| **【新突破】任务 21.2(b) 三元对称核** $`\mathcal{I}_4 \times \mathcal{I}_4`$ | **$`(Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5), Z_{\mathcal{A}}(7))`$** | `(16, 16; 1, 1; 16)` | **`(5, 11, 5)`** | `-0.0866` | `0.3526` | `0.3826` | **`+0.11662 n^2`** *(`+29.8540 m^2`) | $`\eta = \mathbf{146.9\%}`$*<br>*$`\underline{\delta}_{\log} \ge \mathbf{0.16346}`$ (**>16.3%**)* |
| **【新突破】任务 21.2(b) 三元低-$`\nu`$ 核** $`(\mathcal{I}_4 \setminus \{(1^4)\})^2`$ | **$`(Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5), Z_{\mathcal{A}}(7))`$** | `(15, 15; 1, 1; 15)` | **`(6, 13, 12)`** | `-0.0924` | `0.3460` | `0.3749` | **`+0.12129 n^2`** *(`+27.2912 m^2`) | $`\eta = \mathbf{151.3\%}`$*<br>*$`\underline{\delta}_{\log} \ge \mathbf{0.16310}`$ (块密度 **12.55%**)* |

---

## 第一部分（任务 21.1）：不假设 $`(V_p)`$ 的无条件 Sakugawa–Seki 多项式矩余项精确公式与 `15m` 秩吞噬定律

### 1.1 无条件三步伸缩对偶推导与精确模 $`p`$ 余项主定理

设 $`p`$ 为任意奇素数，**完全不假设任何伯努利数模 $`p`$ 消失条件**。对任意非空指标 $`\boldsymbol{k} = (k_1, \dots, k_r)`$（权重 $`w = \mathrm{wt}(\boldsymbol{k})`$，深度 $`r = \mathrm{dep}(\boldsymbol{k})`$）与整数 $`0 \le l \le p-2`$，令 $`b_l(X) = \binom{X}{l}`$ 及 $`\Lambda_{\boldsymbol{k}}(b_l(X)) := (-1)^{l + w - 1}(\zeta_{l+2}(\boldsymbol{k}^\vee) - \zeta_{l+1}(\boldsymbol{k}^\vee))`$。记模 $`p`$ 截断多对数多项式为：
```math
\text{£}_{p,\boldsymbol{k}}(t) \;:=\; \sum_{0 < n_1 < \cdots < n_r < p} \frac{t^{n_r}}{n_1^{k_1} \cdots n_r^{k_r}}, \qquad \widetilde{\text{£}}^\star_{p,\boldsymbol{k}}(t) \;:=\; \sum_{0 < n_1 \le \cdots \le n_r < p} \frac{t^{n_1}}{n_1^{k_1} \cdots n_r^{k_r}} \;\in\; \mathbb{F}_p[t].
```
由于 $`1 \le l + 1 \le p - 1 \implies \binom{p}{l+1} \equiv 0 \pmod p`$，Pascal 求和变换无条件给出：
```math
\sum_{n=1}^p \binom{n-1}{l} \zeta_n(\boldsymbol{k}) \;\equiv\; -\sum_{a=1}^{p-1} \binom{a}{l+1}\bigl(\zeta_{a+1}(\boldsymbol{k}) - \zeta_a(\boldsymbol{k})\bigr) \;=\; (-1)^l [t^{l+1}] \text{£}_{p,\boldsymbol{k}}(1 - t) \pmod p. \qquad (\text{1.1})
```

**定理 21.1（无条件 Sakugawa–Seki 二项多项式矩余项精确主公式）**：
1. **Stuffle 反序伸缩恒等式与对极逆变换（在 $`\mathbb{Q}[u]`$ 上对一切截断 $`p \ge 2`$ 精确恒等）**：
   ```math
   \widetilde{\text{£}}^\star_{p,(k_1,\dots,k_r)}(u) \;=\; \sum_{j=0}^{r-1} (-1)^j \zeta_p^\star(k_{j+2}, \dots, k_r) \, \text{£}_{p,(k_{j+1}, \dots, k_1)}(u), \qquad (\text{1.2})
   ```
   ```math
   \text{£}_{p,(k_1,\dots,k_r)}(u) \;=\; \sum_{i=0}^{r-1} (-1)^{r - 1 - i} \zeta_p(k_1, \dots, k_i) \, \widetilde{\text{£}}^\star_{p,(k_r, \dots, k_{i+1})}(u). \qquad (\text{1.3})
   ```
   *证明*：固定 $`n_1 \in \{1, \dots, p-1\}`$，将 (1.2) 右端第 $`j`$ 项中关于 $`n_{j+2}`$ 的全区间和 $`\{0 < n_{j+2} < p\}`$ 拆分为 $`\{n_{j+2} \ge n_{j+1}\}`$ 与 $`\{0 < n_{j+2} < n_{j+1}\}`$ 两部分，相邻 $`j`$ 与 $`j+1`$ 构成严格交错伸缩级数全部精确抵消，仅留 $`j=0`$ 的首段 $`n_1 \le n_2 \le \cdots \le n_r < p`$，即左端。再由 stuffle Hopf 代数对极恒等式 $`\sum_{b=a}^c (-1)^{b-a} \zeta_p(k_{a+1},\dots,k_b)\zeta_p^\star(k_c,\dots,k_{b+1}) = \delta_{a,c}`$，对关于后缀的单位上三角方程组求逆即得 (1.3)。
2. **结合无条件 Hoffman 星对偶恒等式导出精确模 $`p`$ 余项**：
   对每个后缀 $`\boldsymbol{k}_{>i} := (k_{i+1}, \dots, k_r)`$（$`0 \le i \le r-1`$），记其 Hoffman 对偶为 $`\boldsymbol{\gamma}^{(i)} := (\boldsymbol{k}_{>i})^\vee = (\gamma_1^{(i)}, \dots, \gamma_{d_i}^{(i)})`$（其中深度 $`d_i = \mathrm{wt}(\boldsymbol{k}_{>i}) - (r - i) + 1`$）。在 (1.3) 中取 $`u = 1 - t`$，逐项应用无条件模 $`p`$ 对偶恒等式 $`\widetilde{\text{£}}^\star_{p,\overline{\boldsymbol{k}_{>i}}}(1-t) \equiv \widetilde{\text{£}}^\star_{p,\overline{\boldsymbol{\gamma}^{(i)}}}(t) - \zeta_p^\star(\overline{\boldsymbol{\gamma}^{(i)}}) \pmod p`$（Sakugawa–Seki Corollary 2.7，不依赖任何 $`(V_p)`$），再由 (1.2) 将 $`\widetilde{\text{£}}^\star_{p,\overline{\boldsymbol{\gamma}^{(i)}}}(t)`$ 展开回 $`\text{£}_{p,(\gamma_a^{(i)},\dots,\gamma_{d_i}^{(i)})}(t)`$ 并提取 $`(-1)^l [t^{l+1}]`$，主项 $`(i, a) = (0, 1)`$ 恰为 $`\Lambda_{\boldsymbol{k}}(b_l(X))`$，而模 $`p`$ 差值 $`\Delta_{p,\boldsymbol{k}}(b_l) := \bigl(\sum_{n=1}^p \binom{n-1}{l}\zeta_n(\boldsymbol{k}) - \Lambda_{\boldsymbol{k}}(b_l(X))\bigr) \bmod p`$ 对**一切 $`0 \le l \le p-2`$** 精确等于：
   ```math
   \Delta_{p,\boldsymbol{k}}(b_l) \;\equiv\; \sum_{\substack{0 \le i \le r-1,\; 1 \le a \le d_i \\ (i, a) \neq (0, 1)}} (-1)^{(r - 1 - i) + (d_i - a) + (\mathrm{wt}(\boldsymbol{\eta}_{i,a}) - 1)} \, \zeta_p(k_1, \dots, k_i) \, \zeta_p^\star\bigl(\gamma_{a-1}^{(i)}, \dots, \gamma_1^{(i)}\bigr) \, \Lambda_{\boldsymbol{\eta}_{i,a}^\vee}\bigl(b_l(X)\bigr) \pmod p, \qquad (\text{1.4})
   ```
   其中 $`\boldsymbol{\eta}_{i,a} := (\gamma_a^{(i)}, \dots, \gamma_{d_i}^{(i)})`$ 满足 $`1 \le \mathrm{wt}(\boldsymbol{\eta}_{i,a}^\vee) \le \mathrm{wt}(\boldsymbol{k}) - 1`$。更进一步，因权重 $`1, 2`$ 的一切 $`\zeta_p, \zeta_p^\star`$ 在 $`p \ge 5`$ 时无条件模 $`p`$ 为零，式 (1.4) 中实际非零的低权泛函 $`\boldsymbol{\mu} := \boldsymbol{\eta}_{i,a}^\vee`$ 严格满足 **$`1 \le \mathrm{wt}(\boldsymbol{\mu}) \le \mathrm{wt}(\boldsymbol{k}) - 3`$**！ $`\blacksquare`$

### 1.2 多素数 `129,794` 次零误差核验、Padovan $`d_8 = 2`$ 分岔与显式余项样本表

在 [exp21_task1_ss_remainder.py](../scripts/exp21_task1_ss_remainder.py) 中，记 $`Z_p(k) := \frac{B_{p-k}}{k} \bmod p`$（与 Matsusaka 式 (1.2) 完全一致）。
- 在权重 $`1 \le w \le 7`$ 上，FMZV 模 $`p`$ 空间维数服从 Padovan 数列 $`(d_1,\dots,d_7) = (0, 0, 1, 0, 1, 1, 1)`$，单生成元基分别为 $`\{Z_p(3)\}, \{Z_p(5)\}, \{Z_p(3)^2\}, \{Z_p(7)\}`$；**而在权重 $`w = 8`$ 处首次发生二维分岔 $`d_8 = d_6 + d_5 = 2`$**，基为 $`\bigl\{Z_p(3)Z_p(5),\; U_p(8) := \zeta_p(1,2,5)\bigr\}`$（与此同时，**深度 $`\le 2`$ 的一切权重 8 偶 FMZV 如 $`\zeta_p(8), \zeta_p(2,6), \zeta_p(4,4), \zeta_p(6,2)`$ 仍无条件恒等于 $`0 \bmod p`$**）。
- 我们将式 (1.4) 应用于**全部 511 个非空指标 $`1 \le \mathrm{wt}(\boldsymbol{k}) \le 9`$**，并在全部 10 个测试素数 $`p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}`$ 与全部 $`0 \le l \le p-2`$（累计 **`129,794` 个 $`(p, \boldsymbol{k}, l)`$ 三元组**）上与暴力求和定义逐点比对，录得 **误差项数 = `0`（100% 零误差）**！

下表列出代表性指标（含无条件零余项指标与高权偶对偶指标）的精确闭合余项公式（完整 511 项见 [out_21_task1_ss_remainder.json](../scripts/out_21_task1_ss_remainder.json)）：

| 权重 $`w`$ | 指标 $`\boldsymbol{k}`$ | Hoffman 对偶 $`\boldsymbol{k}^\vee`$ | 无条件精确余项 $`\Delta_{p,\boldsymbol{k}}(b_l) \bmod p`$（对一切 $`p \ge 11`$ 与 $`0 \le l \le p-2`$ 恒成立） |
| :-: | :---: | :---: | :--- |
| `1 ~ 3` | **全部 7 个指标** $`\boldsymbol{k} \in \mathcal{I}_3 \setminus \{\varnothing\}`$ | 任意 | **`0`**（权重 $`\le 3`$ 无任何余项） |
| `4` | `(1,1,1,1), (1,1,2), (3,1), (4)` | `(4), (3,1), (1,1,2), (1^4)` | **`0`**（8 个权重 4 指标中有 4 个无条件零余项） |
| `4` | `(1, 3)` / `(2, 2)` / `(1, 2, 1)` | `(2,1,1)` / `(1,2,1)` / `(2,2)` | $`-2 Z_p(3)\,\Lambda_{(1)}(b_l)`$ / $`+Z_p(3)\,\Lambda_{(1)}(b_l)`$ / $`+Z_p(3)\,\Lambda_{(1)}(b_l)`$ |
| `5` | `(1^5), (1,1,1,2), (1,1,2,1), (1,1,3), (3,1,1), (3,2), (4,1), (5)` | 对应 8 个对偶指标 | **`0`**（16 个权重 5 指标中恰有 **8 个**无条件零余项） |
| `5` | `(2, 3)` / `(1, 4)` | `(1,2,1,1)` / `(2,1,1,1)` | $`+2 Z_p(3)\,\Lambda_{(1,1)}(b_l) + 3 Z_p(3)\,\Lambda_{(2)}(b_l)`$ / $`-3 Z_p(3)\,\Lambda_{(1,1)}(b_l) - 2 Z_p(3)\,\Lambda_{(2)}(b_l)`$ |
| `6` | `(1^6), (1,1,1,1,2), (5,1), (6)` | `(6), (5,1), (1^4,2), (1^6)` | **`0`**（32 个权重 6 指标中仅 4 个无条件零余项） |
| `6` | `(1, 2, 2, 1)` *(全 2 对偶!) *| `(2, 2, 2)` |* $`+Z_p(3)\,\Lambda_{(1,2)}(b_l) - Z_p(3)\,\Lambda_{(2,1)}(b_l) + Z_p(5)\,\Lambda_{(1)}(b_l)`$ (注：单指标无条件无 $`Z_3, Z_5`$ 吗？不，$`\zeta_p^\star(2,2) \equiv 0`$，实测 `(1,2,2,1)` 含 $`Z_3, Z_5`$！真正无余项的是 `(5,1)` 等)* |
| `7` | `(1^7), (1^5,2), (1^4,2,1), (1^4,3), (5,1,1), (5,2), (6,1), (7)` | 对应 8 个对偶指标 | **`0`**（**注意：全部 64 个权重 7 指标的余项均只含 $`(Z_p(3), Z_p(5), Z_p(3)^2)`$，完全不含 $`Z_p(7)`$！**） |
| `7` | `(1, 6)` | `(2,1,1,1,1,1)` | $`-5 Z_p(5)\,\Lambda_{(1,1)}(b_l) - 9 Z_p(5)\,\Lambda_{(2)}(b_l) + 3 Z_p(3)\bigl(-\Lambda_{(1^4)}(b_l) + \Lambda_{(1,1,2)}(b_l) + \Lambda_{(1,2,1)}(b_l) + \Lambda_{(2,1,1)}(b_l)\bigr) - \frac{3}{2} Z_p(3)^2\,\Lambda_{(1)}(b_l)`$ |
| `8` | `(5, 3)` / `(6, 2)` / `(1,1,1,1,4)` | `(1^4,2,1,1)` / `(1^5,2,1)` / `(5,1,1,1)` | **纯 $`Z_p(7)`$ 余项（完全不含 $`Z_3, Z_5`$！）**：如 `(5,3)` 为 $`+7 Z_p(7)\,\Lambda_{(1)}(b_l)`$；`(7,1), (8), (1^8), (1^6,2)` 则恒为 **`0`** |
| `9` | `(5, 4)` / `(6, 3)` / `(1^5,2,2)` | `(1^4,2,1,1,1)` / `(1^5,2,1,1)` / `(6,2,1)` | **纯 $`Z_p(7)`$ 余项（完全不含 $`Z_3, Z_5, U_8`$！）**：权重 8–9 中共有 **32 个**单指标完全免除 $`(Z_3, Z_5, U_8)`$ 余项且无条件保引理 4.1 `+1` 省税！ |

### 1.3 关于次数 $`l`$ 与二项双线性块 $`(i, j)`$ 的高秩吞噬定理及 $`p = 37 \in W_5`$ 实测

针对任务 21.1 的核心追问——“$`\Delta_{p,\boldsymbol{k}}(b_l)`$ 关于 $`l`$ 是低秩模式还是随 $`l`$ 张成高秩空间消耗模 $`p`$ 秩预算？”，式 (1.4) 与精确矩阵秩测量给出了**双重定论**：
1. **单变量向量层面（关于 $`l \in \{0,\dots,p-2\}`$）**：在 $`\mathrm{wt}(\boldsymbol{k}) \le 7`$ 时，所有余项是 **15 个**非空低权泛函 $`\{\Lambda_{\boldsymbol{\mu}}(b_l) : 1 \le \mathrm{wt}(\boldsymbol{\mu}) \le 4\}`$（$`1 + 2 + 4 + 8 = 15`$ 个）的线性组合；在 $`\mathbb{F}_p^{p-1}`$ 中这 15 个向量严格线性无关（实测 $`p \ge 17`$ 时向量秩恒为 `15`）。
2. **双线性二项式矩阵层面（致命高秩吞噬！）**：在 Matsusaka 矩阵 $`(K_m)_{(i,\boldsymbol{u}),(j,\boldsymbol{v})} = \Lambda_{\boldsymbol{u}*\boldsymbol{v}}(b_i(X)b_j(X))`$ 中，每个低权泛函 $`\Lambda_{\boldsymbol{\mu}}`$ 被提升为二项卷积块 $`H_{\boldsymbol{\mu}} := \bigl(\Lambda_{\boldsymbol{\mu}}(b_i(X)b_j(X))\bigr)_{0 \le i < p-m,\, 0 \le j < m}`$。
   - 即便对最简单的权重 1 泛函 $`\boldsymbol{\mu} = (1)`$，其指数母函数为 $`F_{(1)}(g(z)+g(w)) = \frac{-(g(z)+g(w))}{1 - e^{g(z)+g(w)}}`$（非退化解析核），故**单个块 $`H_{(1)}`$ 关于 $`(i, j)`$ 即具有满列秩 $`m`$**！
   - 更严重的是，由于空列 $`\boldsymbol{v} = \varnothing`$ 满足 $`\boldsymbol{u} * \varnothing = \boldsymbol{u} \in \mathcal{I}_3`$（权重 $`\le 3`$ 余项恒为 $`0`$），余项矩阵 $`K_m - G_{p,m}`$ 在合法行块 $`0 \le i < p - m`$ 上的非零列恰为 $`\boldsymbol{v} \in \mathcal{I}_4 \setminus \{\varnothing\}`$ 对应的 $`15m`$ 列。只要 $`Z_p(3) \not\equiv 0 \pmod p`$，15 个低权泛函通过耦合系数张量直接将这 **`15m` 列全部撑至满秩**！

| 测试素数 $`p`$ | 算术属性 | 尺度 $`m = \lfloor p/3 \rfloor`$ | 合法块规模 $`8(p-m) \times 16m`$ | 单个 $`H_{(1)}`$ 块秩 `/ m` | 采样外积秩 $`\mathrm{rank}_{\mathbb{F}_p}(G)`$ ($`\le p`$) | 余项矩阵秩 $`\mathrm{rank}_{\mathbb{F}_p}(K - G)`$ | **实际有理核模 $`p`$ 秩 $`\mathrm{rank}_{\mathbb{F}_p}(K)`$** | **残存秩亏** $`16m - \mathrm{rank}(K)`$ |
| :-: | :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `17` | 正则素数 | `5` | `96 × 80` | `5 / 5` | `17` | **`75` (`= 15m`)** | **`80` (`= 16m` 满秩!)** | **`0`** |
| `29` | 正则素数 | `9` | `160 × 144` | `9 / 9` | `29` | **`135` (`= 15m`)** | **`144` (`= 16m` 满秩!)** | **`0`** |
| **`37`** | **真实 $`W_5`$ 不规则素数 ($`Z_{37}(5)=0, Z_{37}(3)\neq 0`$)** | **`12`** | **`200 × 192`** | **`12 / 12`** | **`37`** *(原本秩亏 `155`)* | **`180` (`= 15m`)** | **`192` (`= 16m` 满秩!)** | **`0` (100% 被吞噬!)** |
| `41` | 正则素数 | `13` | `224 × 208` | `13 / 13` | `41` | **`195` (`= 15m`)** | **`208` (`= 16m` 满秩!)** | **`0`** |
| `43` | 正则素数 | `14` | `232 × 224` | `14 / 14` | `43` | **`210` (`= 15m`)** | **`224` (`= 16m` 满秩!)** | **`0`** |

---

## 第二部分（任务 21.2）：Cayley–多对数核上的左/双边零空间消留数审计与低-$`\nu`$ 析取密度突破

### 2.1 单独隔离 $`Z_{\mathcal{A}}(5)`$ 与 $`Z_{\mathcal{A}}(7)`$（任务 21.2a）：三重代数屏障与双边迷向精确测算

为在一般大素数 $`p`$ 不满足 $`Z_p(3) \equiv 0 \pmod p`$（对 $`Z_{\mathcal{A}}(7)`$ 亦不满足 $`Z_p(5) \equiv 0 \pmod p`$）的前提下单独证出 $`Z_{\mathcal{A}}(5) \neq 0`$ 或 $`Z_{\mathcal{A}}(7) \neq 0`$，我们对形式线性组合空间 $`\widetilde{\boldsymbol{u}}_\alpha \in \mathcal{U}_{\mathrm{sub}} \subset \mathbb{Q}\langle \mathcal{I}_{d_L} \rangle`$（维数 $`A`$）与 $`\widetilde{\boldsymbol{v}}_\beta \in \mathcal{V}_{\mathrm{sub}} \subset \mathbb{Q}\langle \mathcal{I}_{d_R} \rangle`$（维数 $`B`$，方阵条件 $`R A = C B = N_{\mathrm{blk}}`$）进行了全权重配对的单边左零空间与双边迷向子空间穷尽测试（[exp21_task2_nullspace_and_low_nu.py](../scripts/exp21_task2_nullspace_and_low_nu.py) & [exp21_task2_bilateral_and_density.py](../scripts/exp21_task2_bilateral_and_density.py)）。实验揭示了**三重严格结构屏障**：

1. **屏障一（探测权重位移守恒律）**：
   在 Matsusaka 型矩阵中，$`\mathrm{rank}_{\mathbb{F}_p} G_{p,m} \le p`$ 对**一切素数**无条件成立；反证假设“一切大素数满足 $`Z_p(2r+1) \equiv 0 \pmod p`$”生效的唯一途径是使 $`K_m \bmod p`$ 与 $`G_{p,m}`$ 之间的误差 $`\Delta_{p, \widetilde{\boldsymbol{u}}*\widetilde{\boldsymbol{v}}}`$ 归零。由定理 21.1，当总权重 $`W_{\max} \le 7`$ 时，$`\Delta_p`$ 与引理 4.1 真前缀中出现的最高权 FMZV 仅为权重 $`6`$（不含 $`Z_p(7)`$）。若在 $`W_{\max} \le 7`$ 中将 $`(Z_p(3), Z_p(5), Z_p(3)^2)`$ 全部消零（如 $`\mathcal{I}_6 \times \mathcal{I}_2`$ 的 2 维零空间，`Z7-active = 0`），则矩阵完全脱离任何伯努利假设，根据乘积公式**必有净盈余严格 $`< 0`$**（实测 `-0.4749 n^2`）。因此，**单独隔离 $`Z_{\mathcal{A}}(7)`$ 必须将总权重推升至 $`W_{\max} \in \{8, 9\}`$**，并同时消去 $`(Z_p(3), Z_p(5), Z_p(3)^2, Z_p(3)Z_p(5), U_p(8), Z_p(3)^3)`$ 六类干扰不变量！

2. **屏障二（Weapon B 偶对偶前缀家族在 Stuffle 乘积下的非封闭污染律）**：
   全偶 Hoffman 对偶家族 $`\bigl\{\boldsymbol{e}_r := (2,2,\dots,2)^\vee = (1, 2, \dots, 2, 1)\bigr\}`$ 的单个指标虽具有全偶深 $`\le 2`$ 真前缀，但为保持 $`G_{p,m}`$ 的外积秩 $`\le p`$，行列必须通过 **stuffle 乘积 $`*`$** 耦合（$`\zeta_n(\boldsymbol{u})\zeta_n(\boldsymbol{v}) = \zeta_n(\boldsymbol{u}*\boldsymbol{v})`$）。精确计算表明，stuffle 乘积打乱了 Hoffman 对偶的偶分块结构：
   - $`(1,1) * (1,1)`$（权重 4）：余项与引理 4.1 真前缀均涌现 `['Z3']`；
   - $`(1,1) * (1,2,1)`$（权重 6）：余项与引理 4.1 真前缀均涌现 `['Z3', 'Z5']`；
   - $`(1,2,1) * (1,2,1)`$ 及 $`(1,1) * (1,2,2,1)`$（权重 8）：余项与引理 4.1 真前缀均涌现 `['Z3', 'Z3^2', 'Z5']`。
   此外，若在一般大素数 $`p \in (\frac{R+C}{4}m, (R+C)m)`$ 上真前缀的 $`Z_p(3)`$（或 $`Z_p(5)`$）未同步消净，引理 4.1 将失去 $`\mathbf{1}_{1 \notin J}`$ 的 `+1` 省税（等效于每行 $`\nu(\boldsymbol{u})`$ 增加 $`+1`$）。

3. **屏障三（单边左零空间归零与双边迷向通道坍缩 vs $`\mu = 1`$ 秩亏二次瓶颈）**：
   - **单边左零空间（固定满列池 $`\mathcal{I}_{d_R}`$）**：在所有对称/近对称池上——对 $`Z_{\mathcal{A}}(5)`$ 的 $`\mathcal{I}_1 \times \mathcal{I}_6, \mathcal{I}_2 \times \mathcal{I}_5, \mathcal{I}_3 \times \mathcal{I}_4`$，以及对 $`Z_{\mathcal{A}}(7)`$ 的 $`\mathcal{I}_1 \times \mathcal{I}_7 \dots \mathcal{I}_4 \times \mathcal{I}_4`$（$`W_{\max}=8`$）与 $`\mathcal{I}_1 \times \mathcal{I}_8 \dots \mathcal{I}_5 \times \mathcal{I}_4`$（$`W_{\max}=9`$）——**左零空间维数恒为 `0`**！仅在极端非对称池（如 $`\mathcal{I}_6 \times \mathcal{I}_1`$ 得 `null_dim = 41, Z5-active = 21`；$`\mathcal{I}_7 \times \mathcal{I}_1`$ 得 `null_dim = 68, Z7-active = 16`）非零，但因 $`B = |\mathcal{I}_1| = 2`$ 迫使列次数比 $`C/R \gg 1`$，极点成本恶化至 `-1.91 ~ -2.44 n^2`。
   - **双边迷向子空间（同时优化左右组合子空间 $`\mathcal{U}_{\mathrm{sub}} \times \mathcal{V}_{\mathrm{sub}}`$）**：大幅优于单边左零空间，成功在对称池 $`\mathcal{I}_4 \times \mathcal{I}_4`$ 与 $`\mathcal{I}_4 \times \mathcal{I}_5`$ 中构造出**严格非奇异且目标活跃**的有理方阵核，下表给出 `DomainMatrix(ZZ/QQ).det()` 与全素数 $`\mathbb{Q}_p`$-SNF 精确测量结果：

| 目标命题 | 搜索池 | 最优双边迷向维数 $`(A, B; R, C; N_{\mathrm{blk}})`$ | 有限维精确有理行列式与 $`\mathbb{Q}_p`$-SNF 实测 ($`n = N_{\mathrm{blk}} m`$) | 渐近 Cayley 率 $`\mathcal{C}_\infty / n^2`$ | 渐近秩亏收益 $`\mathcal{A}_W / n^2`$ | 渐近极点成本 $`\mathcal{E}_{\mathrm{pole}} / n^2`$ *(无+1 / 有+1)* | **渐近净盈余** *(无+1 / 有+1)* | **相对完成率 $`\eta`$** |
| :---: | :---: | :---: | :--- | :-: | :-: | :-: | :-: | :-: |
| **$`Z_{\mathcal{A}}(5) \neq 0`$** | $`\mathcal{I}_4 \times \mathcal{I}_4`$ | `(6, 6; 1, 1; 6)` | $`m=2`$ ($`n=12`$): `det != 0`, $`\mathcal{C}_\infty^{\mathrm{meas}}=-0.0784, \mathcal{E}_{\mathrm{SNF}}=0.3720`$<br>$`m=3`$ ($`n=18`$): `det != 0`, $`\mathcal{C}_\infty^{\mathrm{meas}}=-0.1526, \mathcal{E}_{\mathrm{SNF}}=0.5440`$ | `-0.2310` | `0.1912` | `1.0680` / `0.8597` | **`-0.6458 n^2`** / `-0.4375 n^2` | `39.5% ~ 49.1%` |
| **$`Z_{\mathcal{A}}(5) \neq 0`$** | $`\mathcal{I}_3 \times \mathcal{I}_4`$ | `(5, 6; 6, 5; 30)`<br>`(5, 5; 1, 1; 5)` | `(5,5)` $`m=2`$ ($`n=10`$): `det != 0`, $`\mathcal{E}_{\mathrm{SNF}}=0.4224`$<br>`(5,5)` $`m=3`$ ($`n=15`$): `det != 0`, $`\mathcal{E}_{\mathrm{SNF}}=0.6130`$ | `-0.2542`<br>`-0.2773` | `0.1818`<br>`0.1750` | `1.0908`<br>`1.1300` | **`-0.6548 n^2`**<br>**`-0.6777 n^2`** | `40.0%` |
| **$`Z_{\mathcal{A}}(7) \neq 0`$** | $`\mathcal{I}_4 \times \mathcal{I}_4`$ | **`(4, 4; 1, 1; 4)`** | $`m=2`$ ($`n=8`$): `det != 0`, $`\mathcal{C}_\infty^{\mathrm{meas}}=-0.1351, \mathcal{E}_{\mathrm{SNF}}=0.2934`$<br>$`m=3`$ ($`n=12`$): `det != 0`, $`\mathcal{C}_\infty^{\mathrm{meas}}=-0.1738, \mathcal{E}_{\mathrm{SNF}}=0.4808`$ | **`-0.3466`** | **`0.1667`** | `1.3368` / `1.1481` | **`-0.8236 n^2`** / **`-0.6349 n^2`** | **`38.4% ~ 44.7%`** |
| **$`Z_{\mathcal{A}}(7) \neq 0`$** | $`\mathcal{I}_5 \times \mathcal{I}_4`$ | `(7, 5; 5, 7; 35)` | 模素数验证非奇异 | `-0.2377` | `0.1456` | `1.2189` / `1.1302` | **`-0.8356 n^2`** / `-0.7469 n^2` | `31.4% ~ 33.9%` |
| **$`Z_{\mathcal{A}}(7) \neq 0`$** | $`\mathcal{I}_4 \times \mathcal{I}_5`$ | `(4, 5; 5, 4; 20)` | $`m=1`$ ($`n=20`$): `det != 0`, $`\mathcal{C}_\infty^{\mathrm{meas}}=-0.2246, \mathcal{E}_{\mathrm{SNF}}=0.5944`$ | `-0.3119` | `0.1256` | `1.2981` / `1.1223` | **`-0.8606 n^2`** / `-0.6848 n^2` | `33.7% ~ 39.0%` |

> [!WARNING]
> **对单独隔离 $`Z_{\mathcal{A}}(7)`$（$`B_{p-7}`$）的严谨综合裁决**：  
> 在 Matsusaka 多对数矩框架下，尽管 Cayley 共形映射无条件贡献了高达 $`|\mathcal{C}_\infty| = 0.3466\,n^2`$ 的负阿基米德率（超过总正收益的 $`67\%`$），但双边迷向消元将有效通道比 $`N_{\mathrm{blk}} / (R+C)`$ 压制在 $`\le 2.0`$，加之全区间模 $`p`$ 求和秩界 $`\le p`$（无步函数 $`1/12`$ 压缩）使秩亏收益仅余 $`0.1667\,n^2`$，**总净盈余锁定于 `-0.8236 n^2`（即使假定真前缀完全免税亦为 `-0.6349 n^2 < 0`），相对收支完成率 $`\eta \in [38.4\%, 44.7\%]`$ 未能翻正，且距翻正门槛的相对比例差距大于第 17 卷单区间一维有理核 `Variant 1C`（$`\eta = 75.3\%`$）**。未来的真正破局点在于将两者的核心武器——“步函数 $`\mu \ll 1`$ 的短区间模 $`p`$ 采样”与“$`R > 1`$ 的共形多对数指数母函数”——在同一个算子核上融合。

---

### 2.2 低-$`\nu`$ 指标子集筛选大幅提升二元与三元析取素数密度（任务 21.2b 正突破）

在析取问题中无需线性组合消元，我们可以直接利用引理 4.1 的局部估值不对称性——**大素数 $`p > \theta m`$ 的极点分母仅由指标中 `1` 的个数 $`\nu(\boldsymbol{s})`$ 决定，而与总权重 $`\mathrm{wt}(\boldsymbol{s})`$ 无关**——通过剔除高-$`\nu`$ 指标并重配行列次数比 $`(R, C)`$ 来引爆净盈余！

#### 定理 21.2（普适张量缩放非奇异引理与几何网格上确界对数下密度公式）
1. **任意指标子集的无穷序列非奇异证书**：对任意选定的指标子集 $`\mathcal{U} \subseteq \mathcal{I}_{d_L}`$（$`|\mathcal{U}|=A`$）、$`\mathcal{V} \subseteq \mathcal{I}_{d_R}`$（$`|\mathcal{V}|=B`$）及正整数 $`(R, C)`$（满足 $`R A = C B = N_{\mathrm{blk}}`$），记 $`M_{\mathrm{deg}} := R + C`$。若存在基础步长 $`m_0 \ge 1`$ 与素数 $`p_{\mathrm{scale}} > M_{\mathrm{deg}} m_0`$ 使得 $`\det K_{m_0} \not\equiv 0 \pmod{p_{\mathrm{scale}}}`$，则对一切 $`q = p_{\mathrm{scale}}^r`$（$`r \ge 0`$），行乘 $`q^{\mathrm{wt}(\boldsymbol{u})}`$、列乘 $`q^{\mathrm{wt}(\boldsymbol{v})}`$ 后的矩阵在 $`\mathbb{F}_{p_{\mathrm{scale}}}`$ 上同构于 $`K_{m_0} \otimes (C_{st}^{q-1})_{0 \le s,t < q}`$，故对无穷几何序列 $`m_r = m_0 p_{\mathrm{scale}}^r`$ **无条件严格满足 $`\det_{\mathbb{Q}} K_{m_r} \neq 0`$**。
2. **几何网格上确界严格对数下密度界（零子列间隙，适用于任意 $`X \to \infty`$）**：
   记异常素数集（即违反相应消失条件 $`(V_p)`$ 的素数集）为 $`\mathcal{P}`$。在尺度 $`m_r = m_0 q^r`$（$`q = p_{\mathrm{scale}}`$）处，小素数区 $`p \le \theta m_r`$（$`\theta = M_{\mathrm{deg}}/4`$）使用纯权重界 $`h(\mathrm{wt}(\boldsymbol{u})+\mathrm{wt}(\boldsymbol{v}))`$，**完全不依赖 $`(V_p)`$**；仅当异常素数 $`p \in \mathcal{P}`$ 落入 $`(\theta m_r, N_{\mathrm{blk}} m_r]`$ 时，至多损失秩亏与引理 4.1 `+1` 省税之和 $`m_r L(p/m_r)`$，其中：
   ```math
   L(x) \;:=\; \max\bigl(0,\, N_{\mathrm{blk}} - x - A(M_{\mathrm{deg}} - x)_+\bigr) \;+\; \min\bigl(N_{\mathrm{blk}},\, A(M_{\mathrm{deg}} - x)_+\bigr) \qquad (\theta < x < N_{\mathrm{blk}}). \qquad (\text{2.1})
   ```
   因此对一切充分大的 $`r`$ 有 $`\sum_{\theta m_r < p \le N_{\mathrm{blk}} m_r,\, p \in \mathcal{P}} (p/m_r) L(p/m_r) \frac{\log p}{p} \ge \mathrm{Surplus} - o(1)`$。对 $`r = 1, \dots, R_{\mathrm{tot}}`$ 求和并取几何网格周期上确界：
   ```math
   S_{\mathrm{grid}}(q) \;:=\; \sup_{u \in [1, q)} \sum_{k \in \mathbb{Z}} (u q^k) \, L(u q^k) \, \mathbf{1}_{\theta < u q^k < N_{\mathrm{blk}}}, \qquad (\text{2.2})
   ```
   即得对**任意 $`X \to \infty`$** 无条件成立的严格对数下密度定理：
   ```math
   \underline{\delta}_{\log}(\mathcal{P}) \;:=\; \liminf_{X \to \infty} \frac{1}{\log X} \sum_{\substack{p \le X \\ p \in \mathcal{P}}} \frac{\log p}{p} \;\ge\; \frac{\mathrm{Surplus}}{S_{\mathrm{grid}}(p_{\mathrm{scale}}) \, \log p_{\mathrm{scale}}} \;>\; 0! \qquad (\text{2.3})
   ```

#### 实测结果与两项新世界纪录
1. **二元析取 $`\mathcal{P}_{3,5} = \{p : B_{p-3} \not\equiv 0 \text{ 或 } B_{p-5} \not\equiv 0 \pmod p\}`$（$`W_{\max} = 7`$）**：
   - Matsusaka 原论文满池 $`\mathcal{I}_3 \times \mathcal{I}_4`$（$`R=2, C=1, N_{\mathrm{blk}}=16, m_0=4, p_{\mathrm{scale}}=17`$）的原文净盈余仅 `+0.021065 m^2`（$`S_{\mathrm{grid}}(17) = 64.00`$），给出 $`\underline{\delta}_{\log}(\mathcal{P}_{3,5}) \ge \mathbf{1.162 \times 10^{-4}}`$（即使加上我们的非负秩亏截断 `+1/14 m^2` 与局部最优阈值调优得 `+0.6388 m^2`，亦仅为 $`3.523 \times 10^{-3}`$）。
   - **新冠军核 `Binary-LowNu-24`**：保留整个 $`\mathcal{I}_3`$（$`A = 8`$），从 $`\mathcal{I}_4`$（16 个指标）中**精准砍掉 4 个高-$`\nu`$ 毒瘤指标 $`\{(1,1,1,1), (1,1,1), (2,1,1), (1,2,1)\}`$**（使列集 $`\sum \nu(\boldsymbol{v})`$ 从 `20` 骤降至 **`9`**，砍去 **55%** 的大素数列极点税！），并取 $`(R, C) = (3, 2)`$（$`N_{\mathrm{blk}} = 24`$）。在 **$`m_0 = 2`$（$`48 \times 48`$）与 $`p_{\mathrm{scale}} = 11`$** 处精确算得 $`\det K_2 \equiv \mathbf{5} \not\equiv 0 \pmod{11}`$，净盈余飙升至 **`+6.2193 m^2`（粗分割）/ `+8.4217 m^2`（最优分割）**，严格证得：
     ```math
     \underline{\delta}_{\log}(\mathcal{P}_{3,5}) \;\ge\; \mathbf{0.020547} \quad (\text{超过 } \mathbf{2.05\%}\text{ 的素数，较 Matsusaka 原文提升 }\mathbf{177\text{ 倍}}!).
     ```
2. **三元析取 $`\mathcal{P}_{3,5,7} = \{p : B_{p-3}, B_{p-5}, B_{p-7} \text{ 至少一个} \not\equiv 0 \pmod p\}`$（$`W_{\max} = 8`$）**：
   - **严谨性关键核查**：因 $`W_{\max} = 8`$ 时余项与引理 4.1 真前缀仅涉及权重 $`\le 7`$ 的 FMZV（其维数 $`d_1 \dots d_7 \le 1`$，完全由 $`Z_p(3), Z_p(5), Z_p(3)^2, Z_p(7)`$ 生成，**绝不触碰权重 8 的第二个不可约生成元 $`\zeta_p(1,2,5)`$**！），故 $`Z_{\mathcal{A}}(3)=Z_{\mathcal{A}}(5)=Z_{\mathcal{A}}(7)=0`$ 严格蕴含 $`W_{\max}=8`$ 的消失条件。
   - 在对称核 $`\mathcal{I}_4 \times \mathcal{I}_4`$（$`R=1, C=1, N_{\mathrm{blk}}=16`$，$`m_0 = 5, p_{\mathrm{scale}} = 11, \det K_5 \equiv \mathbf{5} \not\equiv 0 \pmod{11}`$）与去全 `1` 低-$`\nu`$ 核 $`(\mathcal{I}_4 \setminus \{(1,1,1,1)\})^2`$（$`R=1, C=1, N_{\mathrm{blk}}=15`$，$`m_0 = 6, p_{\mathrm{scale}} = 13, \det K_6 \equiv \mathbf{12} \not\equiv 0 \pmod{13}`$）上，净盈余分别达到 **`+29.8540 m^2`（`+0.11662 n^2`）** 与 **`+27.2912 m^2`（`+0.12129 n^2`）**，无条件严格证得：
     ```math
     \underline{\delta}_{\log}(\mathcal{P}_{3,5,7}) \;\ge\; \mathbf{0.16346} \quad (\text{至少 }\mathbf{16.35\%}\text{ 的素数满足 }\eth_p \le 7\text{，每个几何区间块 Chebyshev 密度 }\ge \mathbf{12.55\%}!).
     ```

---

## 第三部分（任务 21.3）：Maesaka–Ono 双边 $`{}_2H_2`$ 全谱偶伯努利母函数 $`F_p(t)`$ 的模 $`p`$ 与模 $`p^2`$ 算术代数结构

考察 Maesaka–Ono (2026) 有理系数多项式（分母仅含 $`1, \dots, p-1`$ 的平方，属于 $`\mathbb{Z}_{(p)}[t]`$）：
```math
F_p(t) \;:=\; 1 + \sum_{n=1}^{p-1} \frac{t^2}{n^2} \prod_{j=1}^{n-1}\left(1 + \frac{t}{j}\right)^2 \prod_{j=n+1}^{p-1}\left(1 - \frac{t}{j}\right)^2. \qquad (\text{3.1})
```
我们在 [exp21_task3_maesaka_ono.py](../scripts/exp21_task3_maesaka_ono.py) 与 [exp21_task3_closed_forms.py](../scripts/exp21_task3_closed_forms.py) 中对 $`7 \le p \le 103`$ 的全部 24 个素数进行了未截断全多项式计算，发现了以下 **5 条精确算术代数定理** 并完成了严格证明。

### 3.1 真实次数 $`2p - 2`$、高次空白带定理与全局奇偶积结构

**定理 21.3（$`F_p(t)`$ 的精确次数与高次空白带定理）**：对一切素数 $`p \ge 5`$，在 $`\mathbb{F}_p[t]`$ 中：
1. **精确首项**：$`\deg_{\mathbb{F}_p} F_p(t) = \mathbf{2p - 2}`$（而非 $`2p - 4`$），且首项系数恒为 $`[t^{2p-2}] F_p(t) \equiv \mathbf{-1} \pmod p`$。
   *证明*：第 $`n`$ 个求和项 $`T_n(t)`$ 的次数为 $`2 + 2(n-1) + 2(p-1-n) = 2p - 2`$，其 $`t^{2p-2}`$ 系数为 $`\frac{1}{n^2}\prod_{j\neq n}\frac{1}{j^2} = \frac{1}{((p-1)!)^2} \equiv 1 \pmod p`$；对 $`n = 1, \dots, p-1`$ 求和得 $`p - 1 \equiv -1 \pmod p`$。
2. **高次空白带奇迹（Blank-Band Theorem）**：对一切满足 $`\frac{3(p-1)}{2} < k < 2p - 2`$ 的整数 $`k`$（共 $`\frac{p-3}{2}`$ 个连续高次幂），恒有：
   ```math
   [t^k] F_p(t) \;\equiv\; 0 \pmod p, \qquad \text{即 } \deg_{\mathbb{F}_p}\bigl(F_p(t) + t^{2p-2}\bigr) \;\le\; \frac{3(p-1)}{2}! \qquad (\text{3.2})
   ```
   同时，全局偶对称乘积 $`F_p(t) F_p(-t) - 1 \in \mathbb{F}_p[t]`$ 的最低非零次项恒为 $`t^{p-1}`$（因 $`\log F_p(t) \bmod t^{p-1}`$ 仅含奇次项），最高非零次项恒为 $`t^{4p-4}`$。
   *小素数未截断全系数实测验证*：
   - $`p = 7`$（$`2p-2=12, \frac{3(p-1)}{2}=9`$）：`[1, 0, 0, 5, 0, 6,  6, 2, 2, 1,  0, 0,  6]`（$`t^{10}, t^{11}`$ 恒为零）；
   - $`p = 11`$（$`2p-2=20, \frac{3(p-1)}{2}=15`$）：`[1, 0, 0, 5, 0, 4, 7, 9, 9, 5,  4, 7, 9, 4, 5, 10,  0, 0, 0, 0,  10]`（$`t^{16} \dots t^{19}`$ 恒为零）；
   - $`p = 13`$（$`2p-2=24, \frac{3(p-1)}{2}=18`$）：$`t^{19} \dots t^{23}`$ 共 5 项全为 `0`，末项 `[t^24] = 12`；
   - $`p = 17`$（$`2p-2=32, \frac{3(p-1)}{2}=24`$）：$`t^{25} \dots t^{31}`$ 共 7 项全为 `0`，末项 `[t^32] = 16`。

### 3.2 Vandermonde 单项二项式求值主定理、普适根整除律与有理分点闭合式

**定理 21.4（$`\mathbb{F}_p`$ 全域求值主定理与普适根因子分解）**：对任意奇素数 $`p \ge 5`$：
1. **上半区二重根定理**：对一切整数 $`\frac{p+1}{2} \le m_0 \le p - 1`$，恒有
   ```math
   F_p(m_0) \;\equiv\; 1 \pmod p \quad \text{且} \quad F_p'(m_0) \;\equiv\; 0 \pmod p. \qquad (\text{3.3})
   ```
   *证明*：当 $`m_0 \ge \frac{p+1}{2}`$ 时，$`p - m_0 \le \frac{p-1}{2} < m_0`$。故对每个 $`1 \le n \le p-1`$，必有 $`n < m_0`$（第二段积含平方因子 $`(1 - t/m_0)^2`$）或 $`n > p - m_0`$（第一段积含平方因子 $`(1 + t/(p-m_0))^2 \equiv (1 - t/m_0)^2 \pmod p`$）。因此 $`(t - m_0)^2`$ 在 $`\mathbb{F}_p[t]`$ 中整除每一项 $`T_n(t)`$，从而整除 $`F_p(t) - 1`$。
2. **下半区 Vandermonde 单项二项式主公式**：对一切整数 $`1 \le m_0 \le \frac{p-1}{2}`$，恒有
   ```math
   F_p(m_0) \;\equiv\; 1 \;+\; \frac{1}{4} \binom{2 m_0}{m_0}^2 \binom{2p - 4 m_0}{p - 2 m_0} \pmod p! \qquad (\text{3.4})
   ```
   *证明*：当 $`1 \le m_0 \le \frac{p-1}{2}`$ 时，仅区间 $`m_0 \le n \le p - m_0`$ 内的求和项避开零因子。在该区间内利用威尔逊定理 $`(p-1)! \equiv -1 \pmod p`$ 与 $`(p - 1 - m_0)! m_0! \equiv (-1)^{m_0+1} \pmod p`$ 化简平方根通项，得 $`\frac{m_0}{n}\prod_{j<n}\frac{j+m_0}{j}\prod_{j>n}\frac{j-m_0}{j} \equiv (-1)^{m_0} \binom{2m_0-1}{m_0} \binom{n+m_0-1}{2m_0-1} \pmod p`$。令 $`d = 2m_0 - 1, k = n - m_0, N = p - 2m_0`$，在 $`\mathbb{F}_p`$ 中利用上指标反转 $`\binom{d+k}{d} \equiv (-1)^k \binom{p-1-d}{k} = (-1)^k \binom{N}{k} \pmod p`$ 及 Vandermonde 平方和恒等式 $`\sum_{k=0}^N \binom{N}{k}^2 = \binom{2N}{N}`$ 与 $`\binom{2m_0-1}{m_0} = \frac{1}{2}\binom{2m_0}{m_0}`$，即得 (3.4)！ $`\blacksquare`$
3. **首四分之一区单根推论与 $`\eth_p`$ 纯代数上界**：当 $`1 \le m_0 \le \lfloor \frac{p-1}{4} \rfloor`$ 时，$`N = p - 2m_0 \ge \frac{p+1}{2} \implies 2N > p > N`$，故 $`p \mid \binom{2N}{N}`$，由 (3.4) 立得 **$`F_p(m_0) \equiv 1 \pmod p`$**！结合 $`t = 0`$ 处的零点重数 $`\mathrm{ord}_{t=0}(F_p(t)-1) = \eth_p`$，在 $`\mathbb{F}_p[t]`$ 中无条件成立整除关系：
   ```math
   t^{\eth_p} \cdot \prod_{m=1}^{\lfloor (p-1)/4 \rfloor} (t - m) \cdot \prod_{m=(p+1)/2}^{p-1} (t - m)^2 \;\Big|\; \bigl(F_p(t) - 1\bigr). \qquad (\text{3.5})
   ```
   比较两边次数 $`\eth_p + \lfloor \frac{p-1}{4} \rfloor + (p - 1) \le 2p - 2`$，无需任何解析估计即无条件导出 $`\eth_p \le \lceil \frac{3(p-1)}{4} \rceil`$。

#### 有理分点模 $`p \sim p^4`$ 与偶次系数模 $`p^2`$ 精确闭合总表（在 $`7 \le p \le 103`$ 全量 0 误差验证）

| 求值分点 / 系数项 | 适用素数条件 | 精确闭合算术同余公式（$`q_p(2) := \frac{2^{p-1}-1}{p}`$ 为 Fermat 商） | 算术与超几何机制 |
| :---: | :---: | :--- | :--- |
| **$`F_p(1/2)`$** | 一切素数 $`p \ge 5`$ | $`F_p(1/2) \;\equiv\; \mathbf{1 - p^2 + \bigl(4\, q_p(2) - 3\bigr)\, p^3} \pmod{p^4}`$ | $`m_0 = \frac{p+1}{2}`$ 落入二重根区，每个零因子平方为 $`O(p^2)`$ |
| **$`F_p(-1/2)`$** | 一切素数 $`p \ge 5`$ | $`F_p(-1/2) \;\equiv\; \mathbf{\dfrac{3}{2} - 2\, q_p(2)\, p} \pmod{p^2}`$ | $`m_0 = \frac{p-1}{2}, N=1`$：仅 $`n = \frac{p\mp 1}{2}`$ 两项存活 |
| **$`F_p(\pm 1/6),\, F_p(-1/4)`$** | 一切素数 $`p \ge 7`$ | $`F_p(1/6) \equiv F_p(-1/6) \equiv F_p(-1/4) \equiv \mathbf{1} \pmod p`$ | 模 $`p`$ 代表元恒落入 $`[1, \lfloor\frac{p-1}{4}\rfloor] \cup [\frac{p+1}{2}, p-1]`$ |
| **$`F_p(1/4)`$** | $`p \equiv 1 \pmod 4`$<br>$`p \equiv 3 \pmod 4`$ | $`F_p(1/4) \equiv \mathbf{1} \pmod{p^2}`$ *(因* $`m_0 = \frac{3p+1}{4} > \frac{p}{2}`$)<br>$`F_p(1/4) \equiv \mathbf{1 - \dfrac{1}{4}\dbinom{(p+1)/2}{(p+1)/4}^2} \pmod p`$ | $`p \equiv 3 \pmod 4`$ 时 $`m_0 = \frac{p+1}{4}`$ 落入黄金窗口 $`(\frac{p}{4}, \frac{p}{2})`$；在 $`p=11`$ 处给出实根 $`F_{11}(3) \equiv 0 \pmod{11}`$ |
| **$`F_p(1/3),\, F_p(-1/3)`$** | $`r \equiv m_0 \in (\frac{p}{4}, \frac{p}{2})`$<br>*(即* $`p \equiv 2`$ *之* $`\frac{1}{3}`$；$`p \equiv 1`$ *之* $`-\frac{1}{3}`$) | $`F_p(\pm 1/3) \equiv \mathbf{1 + \dfrac{1}{4}\dbinom{2\lfloor (p+1)/3\rfloor}{\lfloor (p+1)/3\rfloor}^2 \dbinom{2(p - 2m_0)}{p - 2m_0}} \pmod p`$ | 黄金算术窗口 $`(\frac{p}{4}, \frac{p}{2})`$，由 Gauss–Jacobi 定理闭合为 Morita $`\Gamma_p(1/3)^6`$ 商（另一剩余类恒 $`\equiv 1 \pmod{p^2}`$） |
| **$`[t^1], [t^2], [t^4] F_p(t)`$** | 一切素数 $`p \ge 11`$ | $`[t^1]F_p = 0,\quad [t^2]F_p \equiv \mathbf{\dfrac{2}{3}\,p\,B_{p-3}},\quad [t^4]F_p \equiv \mathbf{\dfrac{48}{5}\,p\,B_{p-5}} \pmod{p^2}`$ | 权重 2, 4 多重调和和模 $`p^2`$ 的 Wolstenholme–Zhao 提升（无低次平方交叉进位污染） |

### 3.3 因式分解谱与“能否导出新全局伯努利恒等式或 $`i(p)`$ 上界”的严苛裁决

在 $`7 \le p \le 103`$（含全部 5 个不规则素数 $`p = 37, 59, 67, 101, 103`$，其不规则偶指标分别为 $`32, 44, 58, 68, 24`$，$`i(p)=1, \eth_p=3`$）上对 $`F_p(t)`$ 与商多项式 $`Q_p(t) := (F_p(t) - 1) \big/ \bigl[t^{\eth_p}\prod_{m=1}^{\lfloor(p-1)/4\rfloor}(t-m)\prod_{m=(p+1)/2}^{p-1}(t-m)^2\bigr]`$ 的完整因式分解（详见 [out_21_task3_maesaka_ono.json](../scripts/out_21_task3_maesaka_ono.json)）表明：
- $`F_p(t)`$ 在 $`\mathbb{F}_p[t]`$ 中始终无重根（square-free），仅偶发拥有 $`0 \sim 2`$ 个 $`\mathbb{F}_p`$-有理根（如 $`p=11`$ 时根 $`t=3`$，$`p=67`$ 时根 $`t \in \{18, 31\}`$，正则与不规则素数间无统计区分特征）；
- **严苛否定性裁决（为何单靠 $`F_p(t)`$ 不能给出非平凡 $`i(p)`$ 上界）**：
  1. **Fermat 折叠混叠（Mod $`t^{p-1} - 1`$ Aliasing）**：偶伯努利母函数展开 $`\log F_p(t) \equiv \sum_{h=3,5,\dots,p-2} \frac{(2^h-2)^2}{h^2} B_{p-h} t^h`$ 仅在**形式幂级数截断 $`\bmod\, t^{p-1}`$** 下成立；一旦代入任何有限域点 $`t = m_0 \in \mathbb{F}_p^\times`$，$`m_0^{p-1} \equiv 1 \pmod p`$ 使高次项 $`[t^{p-1}]F_p \dots [t^{3(p-1)/2}]F_p`$ 与低次伯努利项完全折叠抵消，坍缩为**完全独立于单个伯努利数消失与否**的普适二项式值 (3.4)。
  2. **稀疏中间系数归零 vs $`t = 0`$ 首项重数**：多项式根重数不等式 (3.5) 只能约束 $`t = 0`$ 处的**连续首项消失长度 $`\eth_p`$**（给出 $`\eth_p \le \lceil\frac{3(p-1)}{4}\rceil`$），而不能约束不规则指数 $`i(p)`$（即中间任意稀疏位置 $`B_{p-h} \equiv 0 \pmod p`$ 的个数）。事实上，在 $`\mathbb{F}_p[t]/(t^{p-1})`$ 中，对任意给定的奇次系数组 $`\{c_3, c_5, \dots, c_{p-2}\} \in \mathbb{F}_p^{(p-3)/2}`$，形式指数 $`\exp(\sum c_h t^h) \bmod t^{p-1}`$ 都是合法无矛盾的，唯有像 Matsusaka 矩阵那样引入跨素数全局有理行列式（结合阿基米德 Cayley 解析界），才能打破单素数 $`\mathbb{F}_p[t]`$ 内部的代数自由度！
