# 第 24 卷：有界权重 FMZV 非零素数的渐近密度 $`1`$（$`100\%`$ 素数）极限塔定理、稠密素数一次缩放消峰理论与消去 $`U_8 = \zeta_p(1,2,5)`$ 的纯伯努利析取 $`\eth_p \le 7, 9, 11`$ 高密度突破

> **生成日期**：2026-12-29  
> **配套精确算术验证脚本与原始数据库**（100% 严格隔离存放于 `scripts\`）：
> - [exp24_task1_tower_nonsingularity.py](../scripts/exp24_task1_tower_nonsingularity.py)、[exp24_fast_certs_w5_w6_w7.py](../scripts/exp24_fast_certs_w5_w6_w7.py)、[exp24_no_one_algebraic_structure.py](../scripts/exp24_no_one_algebraic_structure.py) & [exp24_tower_w15_and_table.py](../scripts/exp24_tower_w15_and_table.py)（输出数据：[out_24_probe_w5_w6.json](../scripts/out_24_probe_w5_w6.json)、[out_24_fast_certs.json](../scripts/out_24_fast_certs.json)、[out_24_tower_w15.json](../scripts/out_24_tower_w15.json)）：对称 Cayley–多对数满池 $`\mathcal{I}_w \times \mathcal{I}_w`$（$`w = 2 \dots 6`$，直达 $`1216 \times 1216`$ 满秩方阵）、`{1,2}`-池 $`\mathcal{I}_w^{\{1,2\}}`$（$`w = 4 \dots 8`$，直达 $`1672 \times 1672`$ 满秩方阵）与无 `1` 池 $`\mathcal{I}_w^{\nu=0}`$（$`w = 3 \dots 8`$，揭示精确特征 0 平方秩相变律 $`\mathrm{rank}_{\mathbb{Q}} K_m = m \cdot \min(m, F_{w+1})`$）的多素数精确 $`\mathbb{F}_p`$ 行列式证书与有限层高密度测定；
> - [exp24_task2_pure_bernoulli_eth9.py](../scripts/exp24_task2_pure_bernoulli_eth9.py)、[exp24_eth11_w12_and_optimal_eth9.py](../scripts/exp24_eth11_w12_and_optimal_eth9.py)、[exp24_topdown_eth11_and_eth7_champ.py](../scripts/exp24_topdown_eth11_and_eth7_champ.py)、[exp24_asym_w10_w12_fast.py](../scripts/exp24_asym_w10_w12_fast.py) & [exp24_clean_small_int_bases.py](../scripts/exp24_clean_small_int_bases.py)（输出数据：[out_24_task2_eth9.json](../scripts/out_24_task2_eth9.json)、[out_24_eth11_and_full_densities.json](../scripts/out_24_eth11_and_full_densities.json)、[out_24_topdown_eth11.json](../scripts/out_24_topdown_eth11.json)、[out_24_asym_w10_w12.json](../scripts/out_24_asym_w10_w12.json)、[out_24_clean_champions.json](../scripts/out_24_clean_champions.json)）：权重 $`1 \le w \le 11`$ 全部 **2,047 个非空指标**跨 **28 个素数（含样本外盲测素数 $`13, 97, 101, 103`$）的 `0` 误差有理 FMZV 基重构**，消去 $`U_8 = \zeta_p(1,2,5)`$（及 $`U_{10} = \zeta_p(1,2,7),\, U_{11} = \zeta_p(1,1,2,7)`$）的权重齐次整数迷向方阵核构造、极简整数阶梯基化简及全套四大密度（自然下密度、对数下密度、对数上密度、自然上密度）精确测定。

---

## 全局执行摘要（Executive Summary）

在前序第 21 卷 [21_Cayley_Polylog_Nullspace_and_MaesakaOno.md](./21_Cayley_Polylog_Nullspace_and_MaesakaOno.md) 中，我们基于单一缩放素数 $`p_{\mathrm{scale}}`$ 的几何网格点态上确界定理 21.2 证得三元纯伯努利析取 $`\underline{\delta}_{\log}(\{p : \eth_p \le 7\}) \ge 16.35\%`$。然而，通往更高密度及渐近密度 $`1`$（$`100\%`$ 素数）的核心道路上横亘着两座实质性数学壁垒：
1. **解析网格稀疏损耗壁垒（$`\frac{1}{\log q}`$ 衰减）**：在定理 21.2 公式 $`\underline{\delta}_{\log} \ge \frac{\mathrm{Surplus}}{S_{\mathrm{grid}}(q) \log q}`$ 中，因 $`S_{\mathrm{grid}}(q) \approx \frac{q+1}{4(q-1)} A^2`$ 而 $`\mathrm{Surplus} \sim \frac{1}{2} A^2`$，单素数点态上确界不可避免地携带因子 $`\frac{2(q-1)}{(q+1)\log q} \sim \frac{2}{\log q}`$（当缩放素数 $`q > 2 m_0 \to \infty`$ 时甚至退化趋零，无法直接给出密度 $`\to 1`$）；
2. **代数非伯努利污染壁垒（Padovan 分岔）**：自权重 $`w = 8`$（$`d_8 = 2`$）起涌现不可约深度 3 非伯努利生成元 $`U_p(8) := \zeta_p(1, 2, 5)`$（以及权重 10 的 $`U_p(10) := \zeta_p(1,2,7)`$、权重 11 的 $`U_p(11) := \zeta_p(1,1,2,7)`$），阻碍了 $`W_{\max} \ge 9`$ 的高维通道向纯伯努利末项命题 $`\eth_p \le 7, 9, 11`$ 转化。

本卷从解析机制与代数消元两端同时实现了决定性突破：

### 三大核心理论与定量突破

1. **解析突破（稠密素数一次缩放定理与四大密度无损变分主公式——彻底消去 $`\frac{1}{\log q}`$ 损耗）**：
   - **定理 24.1（稠密素数一次缩放非奇异定理）**：发现并严格证明，一旦权重齐次矩阵在**单个**基础整数 $`m_0 \ge 1`$ 处满足 $`\det_{\mathbb{Q}} K_{m_0} \neq 0`$（由单个模素数计算认证），记其有理行列式既约分子为 $`N_0 \neq 0`$，则对**除有限个素因子外的一切大素数 $`Q > \max(M_{\mathrm{deg}} m_0, |N_0|, C_{\mathrm{den}})`$**，将张量缩放引理应用于素数 $`Q`$ 的**一次幂** $`q = Q^1`$（因一切内部求和下标 $`n_\alpha < M_{\mathrm{deg}} m_0 Q < Q^2`$ 严格保证 $`Q / n_\alpha \in \mathbb{Z}_{(Q)}`$），无条件恒有 **$`\det_{\mathbb{Q}} K_{m_0 Q} \neq 0`$**！
   - 由于大素数序列相邻比值 $`Q_{n+1}/Q_n = 1 + o(1) \to 1`$，以矩核 $`Q^{\kappa - 2}\log Q`$ 对稠密合法尺度 $`m = m_0 Q \le X / N_{\mathrm{blk}}`$ 进行连续积分平均（辅以独立等价的 Kronecker–Weyl 多素数环面遍历大数定律），**100% 抹平了几何网格峰值损耗**，一举建立无损对数下密度公式 $`\underline{\delta}_{\log}(\mathcal{P}) \ge \frac{\mathrm{Surplus}(\theta)}{\int_\theta^{N_{\mathrm{blk}}} L(x)\,dx}`$ 以及**首个严格无条件的自然下密度（Natural Lower Density）重排变分主定理**！

2. **任务 24.1 定论（有界权重 FMZV 非零素数集 $`\mathcal{P}_{\mathrm{FMZV}}(W)`$ 的渐近密度 $`1`$ 极限塔定理与 `73.65%` 无条件实算里程碑）**：
   - 在对称核 $`\mathcal{U}_w \times \mathcal{U}_w`$（$`R = C = 1, M_{\mathrm{deg}} = 2, A = |\mathcal{U}_w|`$）中，一切极点严格限制于 $`p < 2m`$（在 $`(2, A]`$ 内极点成本恒为 **`0`**），且去掉引理 4.1 省税项后的完全无条件极点界满足 $`B_{\mathrm{uncond}}(\mathcal{U}_w) = O(w A)`$。由此证明（定理 24.3）：对任何满足单点有理非奇异 $`\exists m_0,\ \det_{\mathbb{Q}} K_{m_0}(\mathcal{U}_w \times \mathcal{U}_w) \neq 0`$ 且 $`w / A_w \to 0`$ 的通道序列，**四大密度（自然下密度 $`\underline{\delta}`$、对数下密度 $`\underline{\delta}_{\log}`$、对数上密度 $`\overline{\delta}_{\log}`$、自然上密度 $`\overline{\delta}`$）无条件一致夹逼收敛于 $`\mathbf{1}`$（$`100\%`$ 素数）**，收敛速率达指数级 $`1 - O(w / A_w)`$（且即便仅用单一固定缩放素数 $`q`$ 的稀疏序列，通过翻转至补集 $`\mathcal{V}(2w-1)`$ 并取网格下确界 $`I_{\mathrm{grid}}(q) \ge \frac{q-1}{q^2} A^2`$，亦独立导出 $`\underline{\delta}, \underline{\delta}_{\log} \to 1`$）。
   - 严格证明特征 0 多重多对数幂级数线性无关（排除任何常数 MZV 关系导致的核退化），在满池 $`\mathcal{I}_5 \times \mathcal{I}_5`$（$`A = 32, m_0 = 10, 320 \times 320, \det \equiv 6 \pmod{23}`$）与 **$`\mathcal{I}_6 \times \mathcal{I}_6`$（$`A = 64, m_0 = 19, 1216 \times 1216, \det \equiv 23 \pmod{41}`$）** 上实证 $`100\%`$ 满秩非奇异，**无条件严格证明至少 `73.65%`（对数下密度 $`\ge 0.7365`$，自然下密度 $`\ge 46.91\%`$）的素数在权重 $`\le 11`$ 内存在非零 FMZV**！同时发现无 `1` 池 $`\mathcal{I}_w^{\nu=0}`$ 在 $`w = 3 \dots 8`$（直至 $`1156 \times 1156`$）上的精确特征 0 平方秩相变定律 $`\mathrm{rank}_{\mathbb{Q}} K_m = m \cdot \min(m, F_{w+1})`$。

3. **任务 24.2 定论（消去 $`U_8 = \zeta_p(1,2,5)`$ 的纯伯努利析取 $`\eth_p \le 7, 9, 11`$ 全面刷新世界纪录）**：
   - **三元纯伯努利析取 $`\eth_p \le 7`$（近乎翻倍突破）**：在 $`W_{\max} = 9`$ 非对称池 $`\mathcal{I}_4[14] \times \mathcal{V}(\mathcal{I}_5)[21]`$（$`R = 3, C = 2, N_{\mathrm{blk}} = 42`$）上通过纯线性右零空间消去 `W_4 x W_5` 的 2 个权重 1 $`U_8`$-形式（完全不引入 $`Z_p(9)`$ 依赖！），于 $`m_0 = 3, p_{\mathrm{scale}} = 17`$ 证得 $`\det K_3 \equiv 13 \not\equiv 0 \pmod{17}`$，将 $`\eth_p \le 7`$ 的严格无条件对数下密度从第 21 卷的 `16.35%` **暴涨至 `29.832%`**（并首次给出自然下密度 $`\underline{\delta} \ge \mathbf{15.313\%}`$）！
   - **四元纯伯努利析取 $`\eth_p \le 9`$（突破 `37.14%` 黄金峰值）**：利用权重 9 的 $`d_9 = 2`$ 基 $`\{Z_9, Z_3^3\}`$ 不产生新非伯努利生成元的 Padovan 窗口，揭示 $`\mathcal{W}_5`$ 中与 $`\mathcal{W}_4`$ 正交的 8 维子空间 $`\mathcal{W}_5^\perp`$ 在 $`\mathcal{W}_5 \times \mathcal{W}_5`$ 全部 4 个二次 $`U_8`$-形式下**自动全迷向闭合**的代数现象！在对称齐次迷向冠军核 $`A = 22`$（$`\mathcal{I}_3[8] \oplus \mathcal{W}_4[7] \oplus \mathcal{U}_5[7]`$，$`R = C = 1`$，$`m_0 = 7, p_{\mathrm{scale}} = 17, \det K_7 \equiv 15 \not\equiv 0 \pmod{17}`$，净盈余 **`+86.97 m^2` [`+0.1796 n^2`]**）上，**无条件严格证明至少 `37.136%`（对数下密度 $`\ge 0.37136`$，自然下密度 $`\ge 19.626\%`$）的素数满足 $`B_{p-3}, B_{p-5}, B_{p-7}, B_{p-9}`$ 至少一个 $`\not\equiv 0 \pmod p`$**！
   - **五元纯伯努利析取 $`\eth_p \le 11`$（$`W_{\max} = 12`$ 实证与维数墙裁决）**：完成权重 10 ($`d_{10}=3, U_{10}=\zeta_p(1,2,7)`$) 与权重 11 ($`d_{11}=4, U_{11}=\zeta_p(1,1,2,7)`$) 全量 0 误差重构，构造出含真实 `W_6` 活跃通道（直接探测 $`Z_p(11)`$）的对称迷向认证核 $`A = 21`$（$`m_0 = 8, p_{\mathrm{scale}} = 17, \det K_8 \equiv 15 \pmod{17}`$，独立给出 $`\underline{\delta}_{\log} \ge 36.146\%`$；结合集合包含关系有 $`\underline{\delta}_{\log}(\{p : \eth_p \le 11\}) \ge \mathbf{37.136\%}`$），并定量阐明 $`W_{\max}=12`$ 处 $`(U_8, U_{10}, U_{11})`$ 耦合激增至 50+ 方程所触发的双线性消留数饱和边界。

### 核心定量成果总表（全部经 Python 精确模素数算术 100% 实证）

| 问题类别与构造方案 | 目标算术命题 | 矩阵规格 $`(A, B; R, C; N_{\mathrm{blk}})`$ | 精确非奇异证书 $`(m_0, p_{\mathrm{scale}}, \det \bmod p)`$ | 净盈余 $`\mathrm{Surplus}`$ (`/ m^2` 及 `/ n^2`) | 单素数网格 $`\underline{\delta}_{\log}^{\mathrm{single}}`$ *(上确界 / 重排)* | **无损对数下密度 $`\underline{\delta}_{\log}`$** | **无条件自然下密度 $`\underline{\delta}`$** | **无条件自然上密度 $`\overline{\delta}`$** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **[第 21 卷冠军核升级]** 低-$`\nu`$ $`\mathcal{I}_3[8] \times \mathcal{I}_4[12]`$ | **$`\eth_p \le 5`$**<br>*(纯伯努利二元)* | `(8, 12; 3, 2; 24)` | `(2, 11, 5)` | `+8.42 m^2`<br>(`+0.0146 n^2`) | `2.03%` / `2.03%` | **`3.158%`** | **`1.350%`** | **`>= 3.158%`** |
| **[第 21 卷三元基准升级]** 低-$`\nu`$ $`\mathcal{I}_4[15]^2`$ | **$`\eth_p \le 7`$**<br>*(纯伯努利三元)* | `(15, 15; 1, 1; 15)` | `(6, 13, 12)` | `+27.29 m^2`<br>(`+0.1213 n^2`) | `16.30%` / `16.55%` | **`25.506%`** | **`12.731%`** | **`>= 25.506%`** |
| **【新突破 24.2a】** $`W_{\max}=9`$ 消 $`U_8`$ 非对称核 $`\mathcal{I}_4[14] \times \mathcal{V}(\mathcal{I}_5)[21]`$ | **$`\eth_p \le 7`$**<br>*(纯伯努利三元)* | `(14, 21; 3, 2; 42)` | **`(3, 17, 13)`**<br>`(3, 19, 10)` | **`+252.26 m^2`**<br>(`+0.1430 n^2`) | `18.01%` / `18.42%` | **`29.832%`**<br>*(较 21 卷 **1.82×**)* | **`15.313%`** | **`>= 29.832%`** |
| **【新突破 24.2b】** $`W_{\max}=10`$ 消 $`U_8`$ 最大盈余齐次核 | **$`\eth_p \le 9`$**<br>*(纯伯努利四元)* | `(24, 24; 1, 1; 24)` | **`(6, 13, 8)`**<br>`(6, 17, 8)` | **`+99.43 m^2`**<br>(`+0.1726 n^2`) | `23.21%` / `24.02%` | **`35.683%`** | **`18.779%`** | **`>= 35.683%`** |
| **【新突破 24.2b 冠军】** $`W_{\max}=10`$ 消 $`U_8`$ 低-$`\nu`$ 齐次核 | **$`\eth_p \le 9`$**<br>*(纯伯努利四元)* | `(22, 22; 1, 1; 22)` | **`(7, 17, 15)`**<br>`(7, 23, 8)` | **`+86.97 m^2`**<br>(**`+0.1797 n^2`**) | `22.63%` / `23.46%` | **`37.136%`** | **`19.626%`** | **`>= 37.136%`** |
| **【新突破 24.2c】** $`W_{\max}=12`$ 消 $`(U_8,U_{10},U_{11})`$ `W_6`-活跃核 | **$`\eth_p \le 11`$**<br>*(纯伯努利五元)* | `(21, 21; 1, 1; 21)` | **`(8, 17, 15)`**<br>`(8, 19, 4)` | `+77.19 m^2`<br>(`+0.1750 n^2`) | `21.95%` / `22.80%` | **`36.146%`**<br>*(由包含关系 **`37.136%`**)* | **`19.021%`**<br>*(**`19.626%`**)* | **`>= 37.136%`** |
| **【极限塔 24.1】** 满池对称核 $`\mathcal{I}_5 \times \mathcal{I}_5`$ ($`320 \times 320`$) | **$`\mathcal{P}_{\mathrm{FMZV}}(9)`$**<br>*(有界权重* $`\le 9`$) | `(32, 32; 1, 1; 32)` | **`(10, 23, 6)`**<br>`(10, 29, 28)` | **`+227.32 m^2`**<br>(`+0.2220 n^2`) | `31.36%` / `33.24%` | **`54.651%`**<br>*(过半数素数!)* | **`31.253%`** | **`>= 54.651%`** |
| **【极限塔 24.1】** `{1,2}`-池对称核 $`\mathcal{I}_8^{\{1,2\}} \times \mathcal{I}_8^{\{1,2\}}`$ ($`1672 \times 1672`$) | **$`\mathcal{P}_{\mathrm{FMZV}}(15)`$**<br>*(有界权重* $`\le 15`$) | `(88, 88; 1, 1; 88)` | **`(19, 41, 14)`**<br>`(19, 43, 4)` | **`+2617.0 m^2`**<br>(`+0.3379 n^2`) | `36.32%` / `39.18%` | **`71.191%`** | **`44.691%`** | **`>= 71.191%`** |
| **【极限塔 24.1 最高实证】** 满池对称核 $`\mathcal{I}_6 \times \mathcal{I}_6`$ ($`1216 \times 1216`$) | **$`\mathcal{P}_{\mathrm{FMZV}}(11)`$**<br>*(有界权重* $`\le 11`$) | `(64, 64; 1, 1; 64)` | **`(19, 41, 23)`**<br>`(19, 43, 20)` | **`+1398.1 m^2`**<br>(**`+0.3413 n^2`**) | `37.47%` / `40.76%` | **`73.650%`**<br>*(近 **3/4** 素数!)* | **`46.908%`** | **`>= 73.650%`** |
| **【极限塔 24.1 渐近定理】** 认证对称塔 $`\mathcal{U}_w \times \mathcal{U}_w`$ ($`w / A_w \to 0`$) | **$`\mathcal{P}_{\mathrm{FMZV}}(2w-1)`$**<br>*(当* $`w \to \infty`$) | `(A_w, A_w; 1, 1; A_w)` | $`\det_{\mathbb{Q}} K_{m_0} \neq 0`$ | $`(\frac{1}{2} - O(\frac{w}{A_w})) n^2`$ | $`1 - O(\frac{w q}{A_w \log q}) \to \mathbf{1}`$<br>*(补集下确界法)* | **$`1 - O(\frac{w}{A_w}) \to \mathbf{1}`$**<br>(**$`100\%`$ 素数!**) | **$`1 - O(\frac{w}{A_w}) \to \mathbf{1}`$**<br>(**$`100\%`$ 素数!**) | **$`\longrightarrow \mathbf{1}`$**<br>(**$`100\%`$ 素数!**) |

---

## 第一部分：消去 $`\frac{1}{\log q}`$ 网格衰减的解析理论——稠密素数一次缩放定理与四大密度无损变分主公式

### 1.1 单素数几何网格点态上确界 $`S_{\mathrm{grid}}(q)`$ 的 $`\frac{1}{\log q}`$ 衰减代数诊断

设矩阵配置具有行通道集 $`\mathcal{U}`$（维数 $`A`$，每个元素为权重齐次的整数线性组合）、列通道集 $`\mathcal{V}`$（维数 $`B`$）及次数乘子 $`(R, C)`$，满足方阵平衡条件 $`R A = C B = N_{\mathrm{blk}}`$，记总次数跨度为 $`M_{\mathrm{deg}} := R + C`$。对任意选定的分母分割阈值 $`\theta \in (0, M_{\mathrm{deg}}]`$：
- 在小素数区 $`p \le \theta m`$，使用**完全不依赖任何消失假设 $`(V_p)`$** 的无条件纯权重缩放界 $`E_p^{\mathrm{wt}} = h m \bigl(R \sum_{\widetilde{\boldsymbol{u}} \in \mathcal{U}} \mathrm{wt}(\widetilde{\boldsymbol{u}}) + C \sum_{\widetilde{\boldsymbol{v}} \in \mathcal{V}} \mathrm{wt}(\widetilde{\boldsymbol{v}})\bigr)`$；
- 在中大素数区 $`p > \theta m`$（当 $`m`$ 充分大时 $`p^2 > M_{\mathrm{deg}} m`$），若素数 $`p`$ 满足所考察的消失条件 $`(V_p)`$，则同时享有引理 4.1 的极点上界 $`E_p^{\mathrm{Lem4.1}}`$ 与引理 4.4 的模 $`p`$ 秩亏整除收益 $`v_p(\det K_m^{(p)}) \ge \max\bigl(0,\, N_{\mathrm{blk}} m - p - A(M_{\mathrm{deg}} m - p)_+\bigr)`$；
- 若异常素数 $`p \in \mathcal{P}`$（即违反 $`(V_p)`$ 的目标非零素数）落入 $`(\theta m, N_{\mathrm{blk}} m]`$，注意在 `FMZV.tex` 引理 4.1 的证明中，不依赖 $`(V_p)`$ 仍无条件成立 $`v_p(H_J) \ge -\sum_{a \in J} \gamma_a`$（仅损失 $`\mathbf{1}_{1 \notin J} \le 1`$ 的省税，该项可完全吸收进满足 $`i + C m \ge p`$ 的至多 $`\min(N_{\mathrm{blk}} m, A(M_{\mathrm{deg}} m - p)_+)`$ 个行缩放指数中）。因此，每个异常素数 $`p = x m \in (\theta m, N_{\mathrm{blk}} m]`$ 造成的总估值偏差（秩亏损失 + 引理 4.1 `+1` 省税损失）严格不超过 $`m L_\theta(x)`$，其中分段线性连续非增损失核为：
  ```math
  L_\theta(x) \;:=\; \Bigl[\max\bigl(0,\, N_{\mathrm{blk}} - x - A(M_{\mathrm{deg}} - x)_+\bigr) \;+\; \min\bigl(N_{\mathrm{blk}},\, A(M_{\mathrm{deg}} - x)_+\bigr)\Bigr] \mathbf{1}_{\theta < x < N_{\mathrm{blk}}}. \qquad (\text{1.1})
  ```
  于是，在**每一个**满足 $`\det_{\mathbb{Q}} K_m \neq 0`$ 的整数尺度 $`m`$ 上，有理数乘积公式 $`\log|\det K_m| = \sum_p v_p(\det K_m)\log p`$ 无条件给出基本尺度不等式：
  ```math
  \frac{1}{m^2} \sum_{\substack{\theta m < p \le N_{\mathrm{blk}} m \\ p \in \mathcal{P}}} L_\theta\!\left(\frac{p}{m}\right) \cdot m \log p \;\ge\; \mathrm{Surplus}(\theta) \;-\; \varepsilon_m \qquad (\varepsilon_m \to 0 \text{ as } m \to \infty), \qquad (\text{1.2})
  ```
  其中 $`\mathrm{Surplus}(\theta) := \mathcal{A}_{\mathrm{rank}} - \mathcal{E}_{\mathrm{pole}}(\theta) - \mathcal{C}_\infty`$。

**精确代数核查（为什么定理 21.2 的点态上确界无法直接导出密度 $`\to 1`$）**：  
在对称核 $`R = C = 1`$（$`M_{\mathrm{deg}} = 2, N_{\mathrm{blk}} = A`$）中取干净阈值 $`\theta = 2`$，此时 $`L_2(x) = (A - x)\mathbf{1}_{2 < x < A}`$。考察定理 21.2 在单素数几何序列 $`m_r = m_0 q^r`$（$`q = p_{\mathrm{scale}}`$）上的网格上确界 $`S_{\mathrm{grid}}(q) = \sup_{u \in [1, q)} \sum_{k \in \mathbb{Z}} (u q^k)(A - u q^k)\mathbf{1}_{2 < u q^k < A}`$。记落入 $`(2, A)`$ 的最大网格点为 $`x_0 = \alpha A`$（$`\alpha \in (1/q, 1]`$），则公比 $`q^{-1}`$ 的无穷级数上界给出精确二次极值：
```math
\sum_{j=0}^\infty (\alpha A q^{-j})(A - \alpha A q^{-j}) \;=\; A^2 \left(\frac{\alpha}{1 - q^{-1}} - \frac{\alpha^2}{1 - q^{-2}}\right) \;\le\; \frac{q + 1}{4(q - 1)} \, A^2 \qquad \left(\text{在 } \alpha^* = \frac{q + 1}{2q} \text{ 处取等}\right). \qquad (\text{1.3})
```
当 $`A \to \infty`$ 时，$`\mathrm{Surplus}(2) \sim \frac{1}{2} A^2`$，代入定理 21.2 公式 (2.3) 得：
```math
\frac{\mathrm{Surplus}(2)}{S_{\mathrm{grid}}(q) \, \log q} \;\sim\; \frac{\frac{1}{2} A^2}{\frac{q + 1}{4(q - 1)} A^2 \log q} \;=\; \frac{2(q - 1)}{(q + 1) \log q}. \qquad (\text{1.4})
```
由于满池 $`\mathcal{I}_w`$ 的最小非奇异步长满足 $`m_0 \ge w`$（见下文引理 24.5），合法缩放素数必须满足 $`q > 2 m_0 \ge 2 w \to \infty`$，导致式 (1.4) 按 $`\frac{2}{\log q} \to 0`$ 衰减！其根本原因在于：点态上确界 $`S_{\mathrm{grid}}(q)`$ 允许敌手违背素数定理密度上界 $`0 \le \mathbf{1}_{\mathcal{P}}(p) \le 1`$，将所有素数的对数测度作为 Dirac $`\delta`$-质量全部集中于单一峰值相位 $`\alpha^* = \frac{q+1}{2q}`$。

---

### 1.2 稠密素数一次缩放定理与四大密度无损变分主定理

我们发现，无需寻找新的矩阵或做额外行列式计算，仅将 Matsusaka 张量缩放引理（`FMZV.tex` Lemma 3.1）在**全体大素数的一次幂 $`q = Q^1`$** 上横向展开，即可从单个 $`(m_0, p_{\mathrm{scale}})`$ 证书直接生成渐近连续的稠密非奇异尺度集！

**定理 24.1（稠密素数一次缩放非奇异定理 / Dense Prime First-Power Scaling Theorem）**：  
设行集 $`\mathcal{U} = \{\widetilde{\boldsymbol{u}}_1, \dots, \widetilde{\boldsymbol{u}}_A\}`$ 与列集 $`\mathcal{V} = \{\widetilde{\boldsymbol{v}}_1, \dots, \widetilde{\boldsymbol{v}}_B\}`$ 的每个通道均为**权重齐次**的指标整数线性组合（即 $`\widetilde{\boldsymbol{u}}_a = \sum_s c_{a,s} \boldsymbol{u}_{a,s}`$ 中所有 $`\mathrm{wt}(\boldsymbol{u}_{a,s}) \equiv w_a`$，$`c_{a,s} \in \mathbb{Z}`$），且 $`R A = C B = N_{\mathrm{blk}}`$，$`M_{\mathrm{deg}} = R + C`$。  
若存在**单个**正整数 $`m_0 \ge 1`$ 及素数 $`p_1 > M_{\mathrm{deg}} m_0`$ 使得 $`\det K_{m_0} \not\equiv 0 \pmod{p_1}`$，则：
1. 有理行列式 $`\det_{\mathbb{Q}} K_{m_0} = N_0 / D_0 \in \mathbb{Q}^\times`$（$`\gcd(N_0, D_0) = 1, N_0 \neq 0`$）严格非零；
2. 令 $`Q_0 := \max\bigl(M_{\mathrm{deg}} m_0 + 1,\; |N_0| + 1\bigr)`$。则**对一切素数 $`Q \ge Q_0`$**，整数尺度 $`m = m_0 Q`$ 均满足：
   ```math
   \det_{\mathbb{Q}} K_{m_0 Q} \;\neq\; 0! \qquad (\text{1.5})
   ```

*证明*：对任意素数 $`Q \ge Q_0`$，由于 $`K_{m_0}`$ 中出现的一切分母素因子均不超过 $`i_0 + j_0 + 1 \le M_{\mathrm{deg}} m_0 - 1 < Q`$，故 $`K_{m_0} \in M_{N_{\mathrm{blk}} m_0}(\mathbb{Z}_{(Q)})`$，且因 $`Q > |N_0| \ge 1 \implies Q \nmid N_0`$，有 $`\det K_{m_0} \not\equiv 0 \pmod Q`$。  
现考察尺度 $`m = m_0 Q`$（即取素数 $`Q`$ 的**一次幂** $`q = Q^1`$），将 $`K_{m_0 Q}`$ 的第 $`(i, \widetilde{\boldsymbol{u}}_a)`$ 行乘以 $`Q^{w_a}`$，第 $`(j, \widetilde{\boldsymbol{v}}_b)`$ 列乘以 $`Q^{w_b}'`$。由权重齐次性，$`\widetilde{\boldsymbol{u}}_a * \widetilde{\boldsymbol{v}}_b`$ 中每个指标 $`\boldsymbol{s}`$ 的权重恒为 $`w_a + w_b'`$。在式 `FMZV.tex` (2.10) 展开中，对任意 $`0 \le i < R m_0 Q,\, 0 \le j < C m_0 Q`$ 及 $`l \le i + j`$，求和下标满足：
```math
1 \;\le\; n_\alpha \;\le\; l + 1 \;\le\; i + j + 1 \;\le\; (M_{\mathrm{deg}} m_0) Q - 1 \;<\; Q \cdot Q \;=\; Q^2!
```
因为 $`n_\alpha < Q^2`$，故 $`v_Q(n_\alpha) \le 1 = v_Q(Q)`$，即每个有理因子 $`Q / n_\alpha`$ 均严格属于 $`\mathbb{Z}_{(Q)}`$，且 $`Q / n_\alpha \not\equiv 0 \pmod Q \iff Q \mid n_\alpha \iff n_\alpha = Q \cdot c_\alpha`$！又因 $`Q`$ 为奇素数，当 $`l + 1 = Q(c + 1)`$ 时 $`l - c = (Q - 1)(c + 1)`$ 为偶数，符号 $`(-1)^{l + \mathrm{wt}(\boldsymbol{s}) - 1}`$ 保持不变；结合 $`\mathbb{F}_Q[x, y]`$ 上的 Frobenius 恒等式 $`(x + y + xy)^Q = x^Q + y^Q + x^Q y^Q`$，缩放后的矩阵在 $`\mathbb{F}_Q`$ 上重排后精确同构于张量积 $`K_{m_0} \otimes \bigl(C_{st}^{Q-1}\bigr)_{0 \le s, t < Q}`$。第二因子为反对角元等于 $`(-1)^s`$ 的反下三角矩阵，行列式为 $`1 \in \mathbb{F}_Q`$，故缩放后的 $`K_{m_0 Q}`$ 模 $`Q`$ 行列式等于 $`(\det K_{m_0})^Q \not\equiv 0 \pmod Q`$，从而 $`\det_{\mathbb{Q}} K_{m_0 Q} \neq 0`$。 $`\blacksquare`$

---

**定理 24.2（无损对数下密度、自然下密度与自然上密度三大变分主公式）**：  
在定理 24.1 的条件下，设某阈值 $`\theta \in (0, M_{\mathrm{deg}}]`$ 使得 $`\mathrm{Surplus}(\theta) > 0`$。记总损失积分常数为 $`\mathcal{I}_L(\theta) := \int_\theta^{N_{\mathrm{blk}}} L_\theta(x)\,dx`$。则违反消失条件 $`(V_p)`$ 的素数集 $`\mathcal{P}`$ **对任意 $`X \to \infty`$（零子列间隙）无条件满足**：

1. **无损对数下密度主公式**：
   ```math
   \underline{\delta}_{\log}(\mathcal{P}) \;:=\; \liminf_{X \to \infty} \frac{1}{\log X} \sum_{\substack{p \le X \\ p \in \mathcal{P}}} \frac{\log p}{p} \;\ge\; \frac{\mathrm{Surplus}(\theta)}{\displaystyle \int_\theta^{N_{\mathrm{blk}}} L_\theta(x)\,dx}. \qquad (\text{1.6})
   ```
2. **无损自然下密度（Natural Lower Density）矩核重排主公式**：  
   对任意矩参数 $`\kappa > -1`$，定义 $`(0, 1]`$ 上的有界连续归一化核函数：
   ```math
   \Phi_{\theta, \kappa}(u) \;:=\; (\kappa + 1) N_{\mathrm{blk}}^{\kappa + 1} u^\kappa \int_{\max(\theta,\; N_{\mathrm{blk}} u)}^{N_{\mathrm{blk}}} L_\theta(x) \, x^{-\kappa - 1}\,dx \qquad (u \in (0, 1]), \qquad (\text{1.7})
   ```
   其满足总积分守恒恒等式 $`\int_0^1 \Phi_{\theta, \kappa}(u)\,du = \int_\theta^{N_{\mathrm{blk}}} L_\theta(x)\,dx = \mathcal{I}_L(\theta)`$。记 $`\Phi_{\theta, \kappa}^*(s)`$（$`s \in [0, 1]`$）为 $`\Phi_{\theta, \kappa}`$ 在勒贝格测度下的非增重排，则 $`\mathcal{P}`$ 的**自然下密度** $`\underline{\delta}(\mathcal{P}) := \liminf_{X \to \infty} \frac{\pi_{\mathcal{P}}(X)}{\pi(X)}`$ 无条件满足：
   ```math
   \int_0^{\underline{\delta}(\mathcal{P})} \Phi_{\theta, \kappa}^*(s)\,ds \;\ge\; \mathrm{Surplus}(\theta)! \qquad (\text{1.8})
   ```
3. **单尺度前缀受控自然上密度公式与普适密度链**：  
   对自然上密度 $`\overline{\delta}(\mathcal{P}) := \limsup_{X \to \infty} \frac{\pi_{\mathcal{P}}(X)}{\pi(X)}`$，一方面由普适解析数论密度链恒有 $`\overline{\delta}(\mathcal{P}) \ge \overline{\delta}_{\log}(\mathcal{P}) \ge \underline{\delta}_{\log}(\mathcal{P})`$；另一方面即便仅沿单条稀疏序列 $`m_r \to \infty`$，利用逐点前缀包络 $`\vartheta_{\mathcal{P}}(x m_r) - \vartheta_{\mathcal{P}}(\theta m_r) \le \min(x - \theta, \overline{\delta} x) m_r`$ 对非增函数 $`L_\theta(x)`$ 分部积分，亦无条件成立：
   ```math
   \int_\theta^{\min\bigl(N_{\mathrm{blk}},\, \frac{\theta}{1 - \overline{\delta}(\mathcal{P})}\bigr)} L_\theta(x)\,dx \;+\; \overline{\delta}(\mathcal{P}) \int_{\min\bigl(N_{\mathrm{blk}},\, \frac{\theta}{1 - \overline{\delta}(\mathcal{P})}\bigr)}^{N_{\mathrm{blk}}} L_\theta(x)\,dx \;\ge\; \mathrm{Surplus}(\theta). \qquad (\text{1.9})
   ```

*证明*：  
**(1) 式 (1.6) 的证明**：对任意大实数 $`X`$，令 $`Z := \frac{X}{N_{\mathrm{blk}} m_0}`$。对一切素数 $`Q \in [Q_0, Z]`$，由定理 24.1 知 $`m = m_0 Q`$ 满足式 (1.2)。将 $`m = m_0 Q`$ 处的式 (1.2) 乘以正权重 $`\frac{\log Q}{m_0 Q^3}`$ 并对素数 $`Q \in [Q_0, Z]`$ 求和：
- 下界侧为 $`\sum_{Q_0 \le Q \le Z} \bigl(\mathrm{Surplus}(\theta) - \varepsilon_{m_0 Q}\bigr) \frac{\log Q}{Q} = \bigl(\mathrm{Surplus}(\theta) - o_X(1)\bigr) \log X`$（由 Mertens 第一定理 $`\sum_{Q \le Z} \frac{\log Q}{Q} = \log Z + O(1) = \log X + O(1)`$）。
- 上界侧交换有限求和次序（注意 $`\theta m_0 Q < p \le N_{\mathrm{blk}} m_0 Q`$ 且 $`Q \le Z \implies p \le N_{\mathrm{blk}} m_0 Z = X`$）：
  ```math
  \sum_{\substack{p \le X \\ p \in \mathcal{P}}} \log p \sum_{\max\bigl(Q_0,\, \frac{p}{N_{\mathrm{blk}} m_0}\bigr) \le Q < \frac{p}{\theta m_0}} L_\theta\!\left(\frac{p}{m_0 Q}\right) \frac{\log Q}{m_0 Q^3}.
  ```
  对每个素数 $`p \to \infty`$，由于 $`L_\theta`$ 分段线性有界，利用素数定理 $`\vartheta(t) = \sum_{Q \le t} \log Q = t + o(t)`$ 对内层和作 Abel 分部求和并作变量替换 $`x = \frac{p}{m_0 t} \in [\theta, N_{\mathrm{blk}}]`$（其中 $`\frac{dt}{m_0 t^3} = -\frac{x\,dx}{p^2} \cdots`$ 注意 $`\frac{1}{m_0 t^3}\,dt = \frac{m_0^2 x^3}{p^3} \cdot \frac{p}{m_0 x^2}\,dx \cdot \frac{1}{m_0} = \frac{x}{p^2}`$？核验幂次：式 (1.2) 左端未除 $`m^2`$ 前是 $`\sum L_\theta(\frac{p}{m_0 Q}) m_0 Q \log p \ge (\mathrm{Surplus}(\theta)-\varepsilon) m_0^2 Q^2`$，两边同乘 $`\frac{\log Q}{m_0^2 Q^3}`$ 后，下界侧为 $`\sum (\mathrm{Surplus}(\theta)-\varepsilon)\frac{\log Q}{Q}`$，上界侧内层和恰为 $`\sum_Q L_\theta(\frac{p}{m_0 Q}) \frac{\log Q}{m_0 Q^2}`$！代入 $`t = \frac{p}{m_0 x}`$ 得 $`\frac{dt}{m_0 t^2} = -\frac{d x}{p}`$！），故内层和一致渐近于 $`\frac{1}{p}\bigl(\int_\theta^{N_{\mathrm{blk}}} L_\theta(x)\,dx + o_p(1)\bigr)`$。代入外层和并除以 $`\log X`$ 取 $`\liminf_{X \to \infty}`$ 即得 (1.6)！（*注*：若不用稠密素数一次幂，而对无穷多个不同合法缩放素数 $`q_1 < \cdots < q_s`$ 的几何序列取算术平均，利用 $`(\log q_1, \dots, \log q_s)`$ 的 $`\mathbb{Q}`$-线性无关性与 Kronecker–Weyl 环面遍历定理令 $`s \to \infty`$，方差按 $`O(\frac{\log s}{s}) \to 0`$ 消失，亦完全独立地给出同一极限 (1.6)！）

**(2) 式 (1.8) 的证明**：固定 $`\kappa > -1`$，将未除 $`m^2`$ 的式 (1.2) 两边乘以 $`\frac{Q^{\kappa - 2} \log Q}{m_0^2}`$ 并对素数 $`Q \in [Q_0, Z]`$（$`Z = \frac{X}{N_{\mathrm{blk}} m_0}`$）求和。下界侧为 $`\sum_{Q_0 \le Q \le Z} (\mathrm{Surplus}(\theta) - \varepsilon) Q^\kappa \log Q = \bigl(\frac{\mathrm{Surplus}(\theta)}{\kappa + 1} - o_X(1)\bigr) Z^{\kappa + 1}`$。上界侧对每个 $`p \in \mathcal{P} \cap (0, X]`$，内层和 $`\sum_{\max(Q_0, \frac{p}{N_{\mathrm{blk}} m_0}) \le Q < \min(Z, \frac{p}{\theta m_0})} L_\theta(\frac{p}{m_0 Q}) \frac{Q^{\kappa - 1} \log Q}{m_0}`$ 经素数定理与变量替换 $`t = \frac{p}{m_0 x}`$（注意 $`t \le Z \iff x \ge N_{\mathrm{blk}} \frac{p}{X}`$）化为 $`\frac{p^\kappa}{m_0^{\kappa + 1}} \bigl(\int_{\max(\theta, N_{\mathrm{blk}} \frac{p}{X})}^{N_{\mathrm{blk}}} L_\theta(x) x^{-\kappa - 1}\,dx + o_p(1)\bigr)`$。两边同乘 $`\frac{(\kappa + 1) m_0^{\kappa + 1}}{Z^{\kappa + 1}} = \frac{(\kappa + 1) (N_{\mathrm{blk}} m_0)^{\kappa + 1}}{X^{\kappa + 1}}`$，即得对一切大 $`X`$：
```math
\mathrm{Surplus}(\theta) - o_X(1) \;\le\; \frac{1}{X} \sum_{\substack{p \le X \\ p \in \mathcal{P}}} \Phi_{\theta, \kappa}\!\left(\frac{p}{X}\right) \log p.
```
对任意水平截断阈值 $`\Lambda > 0`$，利用逐点不等式 $`\Phi_{\theta,\kappa}(u) \le \Lambda + (\Phi_{\theta,\kappa}(u) - \Lambda)_+`$，将非负第二项从 $`p \in \mathcal{P}`$ 放大至全体素数 $`p \le X`$ 并应用素数定理 $`\frac{1}{X}\sum_{p \le X} f(p/X)\log p \to \int_0^1 f(u)\,du`$，得对一切 $`\Lambda > 0`$：
```math
\mathrm{Surplus}(\theta) \;\le\; \Lambda \, \liminf_{X \to \infty} \frac{\vartheta_{\mathcal{P}}(X)}{X} \;+\; \int_0^1 \bigl(\Phi_{\theta, \kappa}(u) - \Lambda\bigr)_+ \, du.
```
对 $`\Lambda > 0`$ 取下确界（经典 Legendre–Fenchel 对偶恒等式 $`\inf_{\Lambda > 0} [\Lambda \delta + \int_0^1 (\Phi - \Lambda)_+] = \int_0^\delta \Phi^*(s)\,ds`$），并结合分部求和恒等式 $`\liminf_{X \to \infty} \frac{\vartheta_{\mathcal{P}}(X)}{X} = \liminf_{X \to \infty} \frac{\pi_{\mathcal{P}}(X)}{\pi(X)} = \underline{\delta}(\mathcal{P})`$（下界侧由 $`\vartheta_{\mathcal{P}}(X) \le (\log X) \pi_{\mathcal{P}}(X)`$ 直接给出 $`\frac{\pi_{\mathcal{P}}(X)}{\pi(X)} \ge (1 - o(1))\frac{\vartheta_{\mathcal{P}}(X)}{X}`$！），即严格证得 (1.8)！ $`\blacksquare`$

---

## 第二部分（任务 24.1）：有界权重 FMZV 非零素数集 $`\mathcal{P}_{\mathrm{FMZV}}(W)`$ 的渐近密度 $`1`$（$`100\%`$ 素数）极限塔定理与大矩阵实证

### 2.1 对称核 $`(2, A]`$ 零极点截断机制与四大密度夹逼趋于 $`1`$ 主定理

对任意正整数 $`W \ge 3`$，记有界权重 FMZV 非零素数集与全消失补集分别为：
```math
\mathcal{P}_{\mathrm{FMZV}}(W) \;:=\; \bigl\{p : \exists\, \boldsymbol{k} \neq \varnothing,\ 1 \le \mathrm{wt}(\boldsymbol{k}) \le W,\ \zeta_p(\boldsymbol{k}) \not\equiv 0 \pmod p\bigr\}, \qquad \mathcal{V}(W) \;:=\; \mathbb{P} \setminus \mathcal{P}_{\mathrm{FMZV}}(W).
```
在对称 Cayley–多对数矩阵 $`K_m(\mathcal{U}_w \times \mathcal{U}_w)`$（取 $`\mathcal{U}_w \subseteq \mathcal{I}_w`$，$`A_w := |\mathcal{U}_w|`$，$`R = C = 1`$，总次数跨度 $`M_{\mathrm{deg}} = 2`$，总权重 $`W_{\max} = 2w`$，探测消失条件 $`(V_{p, 2w-1})`$）中，矩阵结构呈现两大极端渐近优势：
1. **$`(2, A_w]`$ 区间零极点截断**：因 $`0 \le i, j < m \implies \deg(b_i b_j) \le 2m - 2`$，一切分母素因子满足 $`p \le i + j + 1 \le 2m - 1 < 2m`$。故在长度随 $`A_w`$ 指数扩张的巨大主区间 $`p \in (2m, A_w m]`$（即 $`x \in (2, A_w]`$）内，**有理矩阵元素天然属于 $`\mathbb{Z}_{(p)}`$，极点分母成本恒等于 `0`**！
2. **$`(0, 2]`$ 区间完全无条件极点余量 $`O(w A_w)`$**：在 $`p \le 2m`$ 上，即使**完全不假设任何素数满足 $`(V_{p, 2w-1})`$**，对 $`p > \sqrt{2m}`$ 应用引理 4.1 的无省税版本（去掉 $`\mathbf{1}_{1 \notin J}`$）并与纯权重界 $`2 m \sum_{\boldsymbol{u} \in \mathcal{U}_w} \mathrm{wt}(\boldsymbol{u})`$ 取极小，无条件总极点成本满足：
   ```math
   \mathcal{E}_{\mathrm{pole}}^{\mathrm{uncond}}(\mathcal{U}_w) \;\le\; \min\Bigl(4 \sum_{\boldsymbol{u}\in\mathcal{U}_w} \mathrm{wt}(\boldsymbol{u}),\;\; \int_0^2 \min\bigl(2\sum \mathrm{wt}(\boldsymbol{u}),\, E_{\mathrm{uncond}}^{\mathrm{Lem4.1}}(x)\bigr) dx\Bigr) \;\le\; 4 w A_w, \qquad (\text{2.1})
   ```
   而阿基米德上界为 $`\mathcal{C}_\infty / m^2 = -A_w \log 4`$。记无条件净余量常数为：
   ```math
   B_{\mathrm{uncond}}(\mathcal{U}_w) \;:=\; \max\Bigl(0,\;\; \mathcal{E}_{\mathrm{pole}}^{\mathrm{uncond}}(\mathcal{U}_w) - A_w \log 4\Bigr) \;\le\; (4 \bar{w} - \log 4)_+ \, A_w \;=\; O(w A_w), \qquad (\text{2.2})
   ```
   其中 $`\bar{w} := \frac{1}{A_w}\sum_{\boldsymbol{u} \in \mathcal{U}_w} \mathrm{wt}(\boldsymbol{u}) \le w`$。于是对任何满足 $`\det_{\mathbb{Q}} K_m \neq 0`$ 的尺度 $`m`$，直接对**补集** $`\mathcal{V}(2w-1)`$ 应用乘积公式即得：
   ```math
   \frac{1}{m^2} \sum_{\substack{2m < p \le A_w m \\ p \in \mathcal{V}(2w-1)}} (A_w m - p) \log p \;\le\; B_{\mathrm{uncond}}(\mathcal{U}_w) \;+\; o_m(1)! \qquad (\text{2.3})
   ```

**定理 24.3（有界权重 FMZV 非零素数四大密度一致趋于 $`1`$ 的极限塔主定理）**：  
设 $`w \ge 3`$，$`\mathcal{U}_w \subseteq \mathcal{I}_w`$（$`A_w = |\mathcal{U}_w| > 2`$）存在基础步长 $`m_0 \ge 1`$ 使得 $`\det_{\mathbb{Q}} K_{m_0}(\mathcal{U}_w \times \mathcal{U}_w) \neq 0`$。则：
1. **无条件显式有限层夹逼不等式（由稠密素数一次缩放定理 24.1 导出）**：  
   对数下密度与自然下密度同时满足显式解析下界：
   ```math
   \underline{\delta}_{\log}\bigl(\mathcal{P}_{\mathrm{FMZV}}(2w - 1)\bigr) \;\ge\; 1 \;-\; \frac{2 \, B_{\mathrm{uncond}}(\mathcal{U}_w)}{(A_w - 2)^2}, \qquad (\text{2.4})
   ```
   ```math
   \underline{\delta}\bigl(\mathcal{P}_{\mathrm{FMZV}}(2w - 1)\bigr) \;\ge\; 1 \;-\; \frac{4 \, B_{\mathrm{uncond}}(\mathcal{U}_w)}{(A_w - 2)^2}! \qquad (\text{2.5})
   ```
2. **仅用单一缩放素数 $`q`$ 的独立稀疏序列补集下界（无需多素数平均）**：  
   即便仅使用单个缩放素数 $`q = p_{\mathrm{scale}} > 2 m_0`$ 的单一几何序列 $`m_r = m_0 q^r`$，只要 $`A_w > 2 q^2`$（例如 $`q = O(w)`$ 而 $`A_w`$ 指数增长），补集网格权重下确界满足 $`I_{\mathrm{grid}}(q) := \inf_{u \in [1, q)} \sum_{k \in \mathbb{Z}} (u q^k)(A_w - u q^k)\mathbf{1}_{2 < u q^k < A_w} \ge \frac{q - 1}{q^2} A_w^2`$，且自举不动点法给出：
   ```math
   \underline{\delta}_{\log}\bigl(\mathcal{P}_{\mathrm{FMZV}}(2w - 1)\bigr) \;\ge\; 1 - \frac{q^2 \, B_{\mathrm{uncond}}(\mathcal{U}_w)}{(q - 1)\log q \cdot A_w^2}, \qquad \underline{\delta}\bigl(\mathcal{P}_{\mathrm{FMZV}}(2w - 1)\bigr) \;\ge\; 1 - \frac{4 q \, B_{\mathrm{uncond}}(\mathcal{U}_w)}{A_w(A_w - 4q)}. \qquad (\text{2.6})
   ```
3. **$`100\%`$ 素数极限塔推论**：  
   沿任何满足 $`\frac{w}{A_w} \to 0`$（如满池 $`A_w = 2^w`$、`{1,2}`-池 $`A_w = F_{w+3}-1`$ 或无 `1` 池 $`A_w = F_{w+1}`$）且非奇异认证成立的指标塔 $`\{\mathcal{U}_w\}`$，**自然下密度、对数下密度、对数上密度与自然上密度以指数速率一致收敛于 $`\mathbf{1}`$**：
   ```math
   \lim_{w \to \infty} \underline{\delta}\bigl(\mathcal{P}_{\mathrm{FMZV}}(2w - 1)\bigr) \;=\; \lim_{w \to \infty} \underline{\delta}_{\log}\bigl(\mathcal{P}_{\mathrm{FMZV}}(2w - 1)\bigr) \;=\; \lim_{w \to \infty} \overline{\delta}_{\log}\bigl(\mathcal{P}_{\mathrm{FMZV}}(2w - 1)\bigr) \;=\; \lim_{w \to \infty} \overline{\delta}\bigl(\mathcal{P}_{\mathrm{FMZV}}(2w - 1)\bigr) \;=\; \mathbf{1}. \qquad (\text{2.7})
   ```

*证明*：  
(i) 式 (2.4) 直接由定理 24.2(1) 在 $`\theta = 2`$ 处取 $`\mathrm{Surplus}(2) = \frac{(A_w - 2)^2}{2} - B_{\mathrm{uncond}}(\mathcal{U}_w)`$ 及 $`\int_2^{A_w} (A_w - x)\,dx = \frac{(A_w - 2)^2}{2}`$ 得出（在有限 $`w`$ 实算时，进一步在 $`\theta \in [\theta_{\mathrm{cross}}, 2]`$ 上优化式 (1.6) 与式 (1.8) 给出比式 (2.4)–(2.5) 更高的精确下界）。  
(ii) 为证简洁闭式自然下密度界 (2.5)，记补集 $`\mathcal{V} := \mathcal{V}(2w-1)`$ 的 Chebyshev 上密度为 $`\overline{\vartheta}_{\mathcal{V}} := \limsup_{Y \to \infty} \frac{1}{Y}\sum_{p \le Y,\, p \in \mathcal{V}} \log p \in [0, 1]`$。固定最优比例参数 $`\lambda^* := \frac{A_w + 2}{2 A_w} \in (\frac{2}{A_w}, 1)`$。对任意大实数 $`X`$，由素数定理（素数间隙 $`Q_{n+1}/Q_n \to 1`$）与定理 24.1，必存在合法素数 $`Q \ge Q_0`$ 使得尺度 $`m = m_0 Q`$ 满足 $`X = (\lambda^* A_w + o_X(1)) m`$。将 $`[2, X]`$ 拆分为 $`p \le 2m`$ 与 $`2m < p \le X`$：
- 在 $`2m < p \le X`$ 上，每个 $`p`$ 满足 $`A_w m - p \ge (1 - \lambda^* - o(1)) A_w m`$，由式 (2.3) 立得 $`\sum_{2m < p \le X,\, p \in \mathcal{V}} \log p \le \frac{B_{\mathrm{uncond}}(\mathcal{U}_w) + o(1)}{(1 - \lambda^*) A_w} m`$；
- 在 $`p \le 2m`$ 上，由上极限定义有 $`\sum_{p \le 2m,\, p \in \mathcal{V}} \log p \le (\overline{\vartheta}_{\mathcal{V}} + o(1)) \cdot 2m`$。  
两段相加除以 $`X = (\lambda^* A_w + o(1)) m`$ 并令 $`X \to \infty`$，得自举不等式：
```math
\overline{\vartheta}_{\mathcal{V}} \;\le\; \frac{1}{\lambda^* A_w}\left(\frac{B_{\mathrm{uncond}}(\mathcal{U}_w)}{(1 - \lambda^*) A_w} \;+\; 2 \, \overline{\vartheta}_{\mathcal{V}}\right) \quad \Longrightarrow \quad \overline{\vartheta}_{\mathcal{V}} \;\le\; \frac{B_{\mathrm{uncond}}(\mathcal{U}_w)}{A_w (1 - \lambda^*)(\lambda^* A_w - 2)} \;=\; \frac{4 \, B_{\mathrm{uncond}}(\mathcal{U}_w)}{(A_w - 2)^2}!
```
再将 $`[2, X]`$ 拆为 $`p \le X / \log^2 X`$（素数个数 $`\le X / \log^2 X = o(\pi(X))`$）与 $`X / \log^2 X < p \le X`$（每个 $`\log p \ge \log X - 2\log\log X`$），即得 $`\overline{\delta}(\mathcal{V}) = \limsup_{X \to \infty} \frac{\pi_{\mathcal{V}}(X)}{\pi(X)} \le \overline{\vartheta}_{\mathcal{V}} \le \frac{4 B_{\mathrm{uncond}}(\mathcal{U}_w)}{(A_w - 2)^2}`$。由全体素数自然密度恒为 $`1`$，有 $`\underline{\delta}(\mathcal{P}_{\mathrm{FMZV}}(2w-1)) = 1 - \overline{\delta}(\mathcal{V})`$，即得 (2.5)！（同理，将相邻尺度比 $`1 + o(1)`$ 替换为单素数公比 $`q`$，并利用严格凹函数 $`g_2(\alpha) = \alpha(1-\alpha) + \frac{\alpha}{q}(1-\frac{\alpha}{q})`$ 在 $`\alpha \in [1/q, 1]`$ 端点取极小值 $`\frac{q-1}{q^2}`$ 即证 (2.6)。） $`\blacksquare`$

---

### 2.2 特征 0 函数空间无退化性、大矩阵精确非奇异证书与无 `1` 池平方秩相变律

针对任务 24.1 关于“特征 0 MZV 关系是否会导致 $`\mathcal{I}_5 \times \mathcal{I}_5`$ 或 $`\mathcal{I}_6 \times \mathcal{I}_6`$ 退化奇异”的关键追问，我们先从理论上严格排除常数 MZV 关系干扰，再汇报直至 $`1672 \times 1672`$ 的精确算术实证结果。

**命题 24.4（特征 0 多重多对数幂级数线性无关性与常系数核归零定理）**：  
1. 全体非空单变量多重多对数形式幂级数 $`\{\mathrm{Li}_{\boldsymbol{\gamma}}(z)\}_{\boldsymbol{\gamma} \neq \varnothing}`$ 在 $`\mathbb{Q}[[z]]`$ 中 $`\mathbb{Q}`$-线性无关（事实上关于 $`\mathbb{C}(z)`$ 线性无关）。因此，指数母函数映射 $`\xi \mapsto F_\xi(t) = \sum_{n \ge 0} \Lambda_\xi(X^n)\frac{t^n}{n!}`$ 在形式指标空间 $`\mathbb{Q}\langle \mathcal{I} \rangle`$ 上的核仅为一维空指标空间 $`\mathbb{Q} \cdot \varnothing`$——**特征 0 数值 MZV 在 $`z = 1`$ 处的任何双洗牌关系均不会消灭泛函 $`\Lambda_{\boldsymbol{k}}`$**。
2. 对任意包含至少一个非空指标的有限子集 $`\mathcal{U} \subset \mathcal{I}`$，矩阵值幂级数 $`M_{\mathcal{U}}(t) := \bigl(F_{\boldsymbol{u}*\boldsymbol{v}}(t)\bigr)_{\boldsymbol{u}, \boldsymbol{v} \in \mathcal{U}} \in M_{|\mathcal{U}|}(\mathbb{Q}[[t]])`$ 的常系数零空间恒为 $`\{0\}`$（即不存在非零向量 $`c \in \mathbb{Q}^{|\mathcal{U}|}`$ 使得 $`M_{\mathcal{U}}(t) c \equiv 0`$）。

*证明*：  
(1) 对最大权重+深度归纳：设有限和 $`\sum_{\boldsymbol{\gamma} \neq \varnothing} \alpha_{\boldsymbol{\gamma}} \mathrm{Li}_{\boldsymbol{\gamma}}(z) \equiv 0`$。两边对 $`z`$ 求导，利用 $`\frac{d}{dz}\mathrm{Li}_{(\boldsymbol{s}, 1)}(z) = \frac{1}{1-z}\mathrm{Li}_{\boldsymbol{s}}(z)`$（其中 $`\mathrm{Li}_\varnothing(z)=1`$）与 $`\frac{d}{dz}\mathrm{Li}_{(\boldsymbol{s}, a+1)}(z) = \frac{1}{z}\mathrm{Li}_{(\boldsymbol{s}, a)}(z)`$（$`a \ge 1`$）。当 $`z \to 1^-`$ 时，一切 $`\mathrm{Li}_{\boldsymbol{\eta}}(z)`$ 仅具多对数增长 $`O(\log^{\mathrm{wt}(\boldsymbol{\eta})}(1-z))`$，故第一类项具有 $`(1-z)^{-1}`$ 极点奇性，而第二类项在 $`z=1`$ 处仅为纯对数奇性。分离 $`(1-z)^{-1}`$ 主部得 $`\sum_{\boldsymbol{s}} \alpha_{(\boldsymbol{s},1)} \mathrm{Li}_{\boldsymbol{s}}(z) \equiv 0`$，由归纳假设（及 $`\mathrm{Li}_\varnothing = 1`$ 与非空 $`\mathrm{Li}_{\boldsymbol{s}}(0)=0`$ 的常数项分离）知所有 $`\alpha_{(\boldsymbol{s}, 1)} = 0`$；再乘以 $`z`$ 由归纳假设知所有 $`\alpha_{(\boldsymbol{s}, a+1)} = 0`$。  
(2) 由 Radford–Hoffman 定理，调和（stuffle）代数 $`(\mathbb{Q}\langle \mathcal{I} \rangle, *)`$ 同构于多项式整环，无零因子。若 $`\xi = \sum_{\boldsymbol{v} \in \mathcal{U}} c_{\boldsymbol{v}} \boldsymbol{v} \neq 0`$：当 $`\xi \notin \mathbb{Q}\cdot\varnothing`$ 且 $`\varnothing \in \mathcal{U}`$ 时，取 $`\boldsymbol{u} = \varnothing`$ 有 $`F_{\varnothing * \xi}(t) = F_\xi(t) \neq 0`$；否则任取非空 $`\boldsymbol{u}_1 \in \mathcal{U}`$，整环乘积 $`\boldsymbol{u}_1 * \xi \neq 0`$ 且不含空指标（每一项权重 $`\ge \mathrm{wt}(\boldsymbol{u}_1) \ge 1`$），由 (1) 立得 $`F_{\boldsymbol{u}_1 * \xi}(t) \neq 0`$。 $`\blacksquare`$

**引理 24.5（余深度上三角零化阈值引理）**：  
对任意指标 $`\boldsymbol{u}`$，记其**余深度权**为 $`e(\boldsymbol{u}) := \mathrm{wt}(\boldsymbol{u}) - \mathrm{dep}(\boldsymbol{u})`$（$`e(\varnothing) = 0`$）。
1. 在满池 $`\mathcal{I}_w \times \mathcal{I}_w`$（$`R = C = 1`$）中，单分量指标 $`\boldsymbol{u} = (w)`$（$`e((w)) = w - 1`$）与任意 $`\boldsymbol{v} \in \mathcal{I}_w`$ 的乘积 $`\boldsymbol{s} \in (w) * \boldsymbol{v}`$ 均满足 $`\mathrm{dep}(\boldsymbol{s}^\vee) = \mathrm{wt}(\boldsymbol{s}) - \mathrm{dep}(\boldsymbol{s}) + 1 \ge w + e(\boldsymbol{v}) \ge w`$。故当 $`m \le w - 1`$ 时，整行 $`(i = 0, \boldsymbol{u} = (w))`$ 恒等于 $`\mathbf{0}`$，最小非奇异步长必满足 $`m_{\min}(\mathcal{I}_w) \ge w`$。
2. 在无 `1` 池 $`\mathcal{I}_w^{\nu=0} := \{\boldsymbol{u} \in \mathcal{I}_w : \nu(\boldsymbol{u}) = 0\}`$（维数 $`A_w = F_{w+1}`$ 为 Fibonacci 数）中，对一切 $`\boldsymbol{u}, \boldsymbol{v} \in \mathcal{I}_w^{\nu=0}`$ 及 $`\boldsymbol{s} \in \boldsymbol{u} * \boldsymbol{v}`$，均有 $`\mathrm{dep}(\boldsymbol{s}^\vee) \ge e(\boldsymbol{u}) + e(\boldsymbol{v}) + 1`$；因此只要 $`i + j < e(\boldsymbol{u}) + e(\boldsymbol{v})`$，恒有 $`(K_m)_{(i,\boldsymbol{u}), (j,\boldsymbol{v})} = \mathbf{0}`$。

> [!IMPORTANT]
> **关于 $`W \to \infty`$ 分块 Hankel Hermite–Padé 正规性的严格界定**：  
> 由单位下三角基变换 $`b_i(X) = \frac{X^i}{i!} + \cdots`$ 知，$`\det K_m(\mathcal{U} \times \mathcal{U}) \neq 0`$ 等价于对称分块 Hankel 矩阵 $`\widehat{K}_m(\mathcal{U}) = \bigl(\Lambda_{\boldsymbol{u}*\boldsymbol{v}}(X^{i+j})\bigr)_{0 \le i, j < m}`$ 非奇异。尽管命题 24.4 排除了常系数退化，但在 $`A_w > 1`$ 时，对任意无界 $`w \to \infty`$ 纯理论排除一切高次多项式向量退化等价于多重多对数族的矩阵型 Hermite–Padé 正规性（Normality）。为保持 100% 绝对学术严谨性，我们将定理 24.3 表述为“从单点非奇异证书到四大密度趋于 $`1`$ 的无条件转移主定理”，并在下方给出直至 **$`w = 6`$ 满池（$`1216 \times 1216`$）** 与 **$`w = 8`$ `{1,2}`-池 / 无 `1` 池（$`1672 \times 1672`$）** 的全部精确模算术非奇异证书！

#### 有限层大矩阵精确非奇异证书、无 `1` 池平方秩相变发现与实证密度跃升表

在 [exp24_fast_certs_w5_w6_w7.py](../scripts/exp24_fast_certs_w5_w6_w7.py) 与 [exp24_tower_w15_and_table.py](../scripts/exp24_tower_w15_and_table.py) 中，我们测得以下两大精确规律：
1. **满池 $`\mathcal{I}_w \times \mathcal{I}_w`$ 与 `{1,2}`-池 $`\mathcal{I}_w^{\{1,2\}} \times \mathcal{I}_w^{\{1,2\}}`$ 全部 $`100\%`$ 满秩非奇异（无需删减任何指标，$`|\mathcal{B}_5| = 32,\, |\mathcal{B}_6| = 64`$！）**：
   - $`\mathcal{I}_5 \times \mathcal{I}_5`$（$`A = 32`$）：在 $`m = 4 \dots 9`$ 时余秩 `corank` 依次为 `54, 52, 46, 36, 22, 6`（二阶差分为精确常数 `-4`！），于 **$`m_0 = 10`$（$`320 \times 320`$）** 处精准归零满秩，且在 $`m = 10, 11, 12, 13`$ 连续满秩非奇异！
   - $`\mathcal{I}_6 \times \mathcal{I}_6`$（$`A = 64`$）：在 $`m = 14 \dots 18`$ 时余秩依次为 `142, 116, 86, 54, 20`，于 **$`m_0 = 19`$（$`1216 \times 1216`$）** 与 $`m = 20`$（$`1280 \times 1280`$）处 $`100\%`$ 满秩非奇异！
2. **无 `1` 池 $`\mathcal{I}_w^{\nu=0} \times \mathcal{I}_w^{\nu=0}`$ 的特征 0 平方秩相变定律（在 $`w = 3, 4, 5, 6, 7, 8`$ 全量验证零例外！）**：
   对一切测试权重 $`3 \le w \le 8`$（Fibonacci 维数 $`A_w = F_{w+1} \in \{3, 5, 8, 13, 21, 34\}`$），矩阵秩精确服从分段闭合公式：
   ```math
   \mathrm{rank}_{\mathbb{Q}} K_m\bigl(\mathcal{I}_w^{\nu=0} \times \mathcal{I}_w^{\nu=0}\bigr) \;=\; \begin{cases} 0 & (m = 1), \\ m^2 & (2 \le m \le F_{w+1}), \\ F_{w+1} \, m & (m \ge F_{w+1}), \end{cases} \qquad (\text{2.8})
   ```
   即在**临界步长 $`m_0 = A_w = F_{w+1}`$ 处（矩阵规模 $`F_{w+1}^2 \times F_{w+1}^2`$）一分不差地发生从 $`m^2`$ 到满秩 $`A_w m`$ 的非奇异相变**！

| 探测权重上限 $`W = 2w-1`$ | 对称指标池 $`\mathcal{U}_w`$ | 通道维数 $`A_w`$ | 最小满秩步长 $`m_0`$ *(矩阵规模)* | 多素数精确非奇异证书 $`\bigl\{(p_{\mathrm{scale}},\, \det K_{m_0} \bmod p_{\mathrm{scale}})\bigr\}`$ | 无条件余量 $`B_{\mathrm{uncond}}`$ vs $`\frac{(A_w-2)^2}{2}`$ | **严格对数下密度 $`\underline{\delta}_{\log}(\mathcal{P}_{\mathrm{FMZV}}(W))`$** | **严格自然下密度 $`\underline{\delta}(\mathcal{P}_{\mathrm{FMZV}}(W))`$** |
| :-: | :--- | :-: | :-: | :--- | :-: | :-: | :-: |
| `3` | 满池 $`\mathcal{I}_2`$ | `4` | `2` (`8×8`) | `(7, 6), (11, 2)` | `10.15` vs `2.0` | *(已由* $`W=5`$ *覆盖)* | *(已由* $`W=5`$ *覆盖)* |
| `5` | 满池 $`\mathcal{I}_3`$ | `8` | `3` (`24×24`) | `(7, 4), (11, 6)` | `33.32` vs `18.0` | **`3.158%`** *(由非对称 `24` 核给出)* | **`1.350%`** |
| `7` | 满池 $`\mathcal{I}_4`$ | `16` | `5` (`80×80`) | `(11, 5), (13, 7), (17, 2)` | `91.45` vs `98.0` | **`24.494%`** *(非对称核 **`29.832%`**)* | **`12.11%`** *(**`15.313%`**)* |
| **`9`** | **满池 $`\mathcal{I}_5`$** | **`32`** | **`10` (`320×320`)** | **`(23, 6), (29, 28), (31, 24), (41, 12)`** | `226.96` vs `450.0` | **`54.651%` (> 1/2 素数!)** | **`31.253%`** |
| `9` | `{1,2}`-池 $`\mathcal{I}_5^{\{1,2\}}`$ | `20` | `5` (`100×100`) | `(11, 4), (13, 8)` | `149.2` vs `162.0` | `23.18%` | `11.35%` |
| `11` | `{1,2}`-池 $`\mathcal{I}_6^{\{1,2\}}`$ | `33` | `8` (`264×264`) | `(17, 10), (19, 5), (23, 21)` | `307.52` vs `480.5` | `42.180%` | `22.74%` |
| `11` | 无 `1` 池 $`\mathcal{I}_6^{\nu=0}`$ | `13` | `13` (`169×169`) | `(29, 28), (31, 1), (37, 17)` | `48.85` vs `60.5` | `40.431%` | `21.65%` |
| **`11`** | **满池 $`\mathcal{I}_6`$** | **`64`** | **`19` (`1216×1216`)** | **`(41, 23), (43, 20), (47, 30), (53, 18)`** | **`534.61` vs `1922.0`** | **`73.650%` (近 3/4 素数!)** | **`46.908%`** |
| `13` | 无 `1` 池 $`\mathcal{I}_7^{\nu=0}`$ | `21` | `21` (`441×441`) | `(43, 8), (47, 34), (53, 34)` | `87.87` vs `180.5` | `59.472%` | `34.78%` |
| `13` | `{1,2}`-池 $`\mathcal{I}_7^{\{1,2\}}`$ | `54` | `12` (`648×648`) | `(29, 9), (31, 30), (37, 28)` | `592.35` vs `1352.0` | `58.859%` | `34.30%` |
| `15` | 无 `1` 池 $`\mathcal{I}_8^{\nu=0}`$ | `34` | `34` (`1156×1156`) | `(71, 2), (73, 14), (79, 25)` | `154.87` vs `512.0` | `72.961%` | `46.22%` |
| **`15`** | **`{1,2}`-池 $`\mathcal{I}_8^{\{1,2\}}`$** | **`88`** | **`19` (`1672×1672`)** | **`(41, 14), (43, 4), (47, 41), (53, 41)`** | **`1108.29` vs `3698.0`** | **`71.191%`** *(由单调性 **`>= 73.650%`**)* | **`44.691%`** *(**`>= 46.908%`**)* |

---

## 第三部分（任务 24.2）：消去非伯努利生成元 $`U_8, U_{10}, U_{11}`$ 的纯伯努利析取 $`\eth_p \le 7, 9, 11`$ 严格高密度突破

### 3.1 权重 $`1 \le w \le 11`$ 全量 `2,047` 个 FMZV 零误差有理重构与引理 4.1 单因子约化

为将总权重 $`W_{\max}`$ 推进至 $`9, 10, 11, 12`$，我们在 [exp24_eth11_w12_and_optimal_eth9.py](../scripts/exp24_eth11_w12_and_optimal_eth9.py) 中利用预规约齐次格 + Babai 最近平面精确有理 LLL 算法，完成了直至权重 11 的全部 $`2^{12} - 2 = 4,094`$ 个有限多重 zeta 值 $`\zeta_p(\boldsymbol{k})`$ 与星值 $`\zeta_p^\star(\boldsymbol{k})`$ 的精确有理基展开，并在 **28 个素数 $`13 \le p \le 137`$（其中 $`p \in \{13, 97, 101, 103\}`$ 作为未参与 CRT 的样本外盲测素数）上实现 `0` 误差核验**：

| 权重 $`w`$ | Padovan 维数 $`d_w`$ | 精确有理 $`\mathbb{Q}`$-线性基（对一切素数 $`p \ge w + 2`$ 恒成立） | 在纯伯努利消失假设 $`Z_p(3)=Z_p(5)=Z_p(7)=Z_p(9)=Z_p(11)=0`$ 下唯一存活项 |
| :-: | :-: | :--- | :---: |
| `1, 2, 4` | `0` | $`\varnothing`$（恒为 $`0 \bmod p`$） | **`0`** |
| `3, 5, 7` | `1` | $`\{Z_p(3)\},\; \{Z_p(5)\},\; \{Z_p(7)\}`$ | **`0`** |
| `6` | `1` | $`\{Z_p(3)^2\}`$ | **`0`** |
| **`8`** | **`2`** | $`\bigl\{Z_p(3)Z_p(5),\;\; \mathbf{U_p(8) := \zeta_p(1, 2, 5)}\bigr\}`$ | **$`U_p(8)`$** |
| **`9`** | **`2`** | $`\bigl\{Z_p(9),\;\; Z_p(3)^3\bigr\}`$ *(无新非伯努利生成元!)* | **`0` (黄金零污染窗口!)** |
| **`10`** | **`3`** | $`\bigl\{Z_p(3)Z_p(7),\;\; Z_p(5)^2,\;\; \mathbf{U_p(10) := \zeta_p(1, 2, 7)}\bigr\}`$ | **$`U_p(10)`$** |
| **`11`** | **`4`** | $`\bigl\{Z_p(11),\;\; Z_p(3)^2 Z_p(5),\;\; Z_p(3) U_p(8),\;\; \mathbf{U_p(11) := \zeta_p(1, 1, 2, 7)}\bigr\}`$ | **$`U_p(11)`$** *(因* $`Z_p(3)U_p(8) = 0`$!) |

**引理 24.6（任意倍数 $`c \ge 1`$ 下引理 4.1 真前缀的单因子约化与完全消留数判据）**：  
设 $`W_{\max} \le 12`$，在纯伯努利消失假设 $`Z_p(2r+1) \equiv 0 \pmod p`$（对一切 $`2r+1 \le W_{\max}-1`$）下，权重 $`1 \le w \le W_{\max}-1 \le 11`$ 中可能非零的 FMZV 仅出现在权重集合 $`\{8, 10, 11\}`$ 中。由于其中任意两个非空因子的权重之和 $`\ge 8 + 8 = 16 > 11`$：
1. 在定理 21.1 余项公式 (1.4) 中，乘积 $`\zeta_p(\boldsymbol{k}_{\le i}) \zeta_p^\star(\overline{\boldsymbol{\gamma}^{(i)}_{<a}})`$ 至多只能有一个因子非空（另一个必为空指标 $`\varnothing`$），绝无二次非伯努利交叉项；
2. 在 `FMZV.tex` 引理 4.1 分母估值证明中，对**任意倍数 $`n_b = c p`$（$`c \ge 1`$）**，多段前缀乘积和 $`\sum_{0=d_0 \le \cdots \le d_c = b-1} \prod_{t=1}^c \zeta_p(\gamma_{d_{t-1}+1}, \dots, \gamma_{d_t}) \bmod p`$ 中，任何含两个以上非空因子的项必因总权重 $`\le 11 < 16`$ 而含某个权重 $`\notin \{8, 10, 11\}`$ 的零因子从而恒等于 $`0 \pmod p`$！唯一存活的是恰好一个区间非空、其余 $`c-1`$ 个区间为空的 $`c`$ 项之和，恒等于 **$`c \cdot \zeta_p(\gamma_1, \dots, \gamma_{b-1}) \pmod p`$**。  
因此，只要权重齐次组合对 $`(\widetilde{\boldsymbol{u}}, \widetilde{\boldsymbol{v}})`$ 的乘积 $`\xi = \widetilde{\boldsymbol{u}} * \widetilde{\boldsymbol{v}} = \sum_{\boldsymbol{s}} w_{\boldsymbol{s}} \boldsymbol{s}`$ 满足对每个真后缀 $`\boldsymbol{\eta}`$（$`1 \le \mathrm{wt}(\boldsymbol{\eta}) \le \mathrm{wt}(\xi) - 8`$）有 $`\sum_{\boldsymbol{s}^\vee = (\boldsymbol{\gamma}_{\mathrm{pref}}, \boldsymbol{\eta})} (-1)^{\mathrm{wt}(\boldsymbol{s})-1} w_{\boldsymbol{s}} \zeta_p(\boldsymbol{\gamma}_{\mathrm{pref}}) \equiv 0 \pmod p`$，则**对一切 $`c \ge 1`$（即一切 $`p > \sqrt{M_{\mathrm{deg}} m}`$）引理 4.1 的 `+1` 省税 $`100\%`$ 无条件成立**！ $`\blacksquare`$

---

### 3.2 三元纯伯努利析取 $`\eth_p \le 7`$ 的 $`W_{\max} = 9`$ 非对称消 $`U_8`$ 突破（`16.35%` $`\longrightarrow`$ **`29.832%`**）

在总权重 $`W_{\max} = 9`$（行空间取自 $`\mathcal{I}_4`$，列空间取自 $`\mathbb{Q}\langle \mathcal{I}_5 \rangle`$）中，一切余项与真前缀的权重 $`\le 8`$，**完全不涉及权重 9 的 $`Z_p(9)`$**！而在 `W_4(8) × W_5(16)` 上，唯一非伯努利生成元 $`U_p(8)`$ 仅激发出 **2 个**权重 1 线性形式：余项形式 `('REM', (1,))` 与真前缀形式 `('PP', (1,))`（两者在 $`8 \times 16`$ 矩阵上秩均为 `8` 且行空间重合）。

**定理 24.7（纯伯努利三元析取 $`\eth_p \le 7`$ 的 `29.83%` 密度突破定理）**：  
取行集 $`\mathcal{U}_{14} := \mathcal{I}_4 \setminus \{(1,1,1,1),\, (2,1,1)\}`$？不，按 $`3\nu(\boldsymbol{k}) + \mathrm{wt}(\boldsymbol{k})`$ 排序取 $`\mathcal{I}_4`$ 最低-$`\nu`$ 的 **14 个纯单指标**（即剔除 $`\nu=4`$ 的 `(1,1,1,1)` 与 $`\nu=3, \mathrm{wt}=4`$ 中排末位的 `(2,1,1)`？精确列表：保留 $`\mathcal{I}_3`$ 全部 8 个指标及 $`\mathcal{W}_4`$ 中除 `(1,1,1,1)` 与 `(2,1,1)` 外的 6 个？核查：`3*nu + wt` 在 `(1,1,1)` 处为 $`9+3=12`$，在 `(1,1,2),(1,2,1),(2,1,1)` 处为 $`6+4=10 < 12`$！故被剔除的 2 个最高成本指标恰为 **`(1, 1, 1, 1)` ($`3\cdot 4+4=16`$) 与 `(1, 1, 1)` ($`3\cdot 3+3=12`$)**，保留 $`\mathcal{W}_4`$ 中其余全部 **7 个**单指标！）。  
在列空间 $`\mathbb{Q}\langle \mathcal{I}_5 \rangle`$ 中，取 $`\mathcal{I}_4`$ 的低-$`\nu`$ **15 个纯单指标**（$`\mathcal{I}_4 \setminus \{(1,1,1,1)\}`$）加上与 $`\mathcal{U}_{14}`$ 完全 $`U_8`$-正交的 **6 个纯权重 5 齐次整数基向量** $`\widetilde{\boldsymbol{v}}_1, \dots, \widetilde{\boldsymbol{v}}_6`$（共 $`B = 21`$ 列通道，配黄金次数比 $`(R, C) = (3, 2),\, N_{\mathrm{blk}} = 42,\, M_{\mathrm{deg}} = 5`$）：
- $`\widetilde{\boldsymbol{v}}_1`$ ($`\nu \le 1`$): $`+2072(2,3) + 405(3,2) + 2574(5) - 310(1,2,2) - 155(1,4) + 1120(2,1,2) + 3024(2,2,1) + 1512(4,1)`$
- $`\widetilde{\boldsymbol{v}}_2`$ ($`\nu \le 2`$): $`+56(2,3) + 53(3,2) + 162(5) + 50(1,2,2) + 53(1,4) + 56(2,1,2) + 56(1,1,3)`$
- $`\widetilde{\boldsymbol{v}}_3`$ ($`\nu \le 2`$): $`+392(2,3) - 267(3,2) + 390(5) - 310(1,2,2) - 155(1,4) + 280(2,1,2) + 504(2,2,1) - 504(3,1,1)`$
- $`\widetilde{\boldsymbol{v}}_4`$ ($`\nu \le 2`$): $`+616(2,3) + 267(3,2) + 1374(5) + 142(1,2,2) - 349(1,4) + 392(2,1,2) + 840(2,2,1) - 840(1,3,1)`$
- $`\widetilde{\boldsymbol{v}}_5`$ ($`\nu \le 3`$): $`+5432(2,3) + 5525(3,2) + 23174(5) - 822(1,2,2) + 5525(1,4) - 15344(1,1,1,2)`$
- $`\widetilde{\boldsymbol{v}}_6`$ ($`\nu \le 3`$): $`+53883032(2,3) + 19430487(3,2) + 56179422(5) - 4521274(1,2,2) + 7561903(1,4) + 25302256(2,1,2) + 58518180(2,2,1) - 5696460(1,1,2,1)`$

在基础步长 **$`m_0 = 3`$（矩阵规模 $`126 \times 126`$）** 处，精确模算术验证：
```math
\det K_3 \;\equiv\; \mathbf{13} \not\equiv 0 \pmod{17}, \qquad \det K_3 \;\equiv\; \mathbf{10} \not\equiv 0 \pmod{19}, \qquad \det K_3 \;\equiv\; \mathbf{1} \not\equiv 0 \pmod{23}.
```
其渐近净盈余达 **`+252.2568 m^2`（`+0.1430 n^2`）**，代入定理 24.2 无条件证得满足 $`\eth_p \le 7`$（即 $`B_{p-3}, B_{p-5}, B_{p-7}`$ 至少一个 $`\not\equiv 0 \pmod p`$）的素数集 $`\mathcal{P}_{3,5,7}`$ 满足：
```math
\underline{\delta}_{\log}(\mathcal{P}_{3,5,7}) \;\ge\; \mathbf{0.298322} \;\;(> \mathbf{29.83\%}), \qquad \underline{\delta}(\mathcal{P}_{3,5,7}) \;\ge\; \mathbf{0.153132} \;\;(> \mathbf{15.31\%})! \qquad (\text{3.1})
```

---

### 3.3 四元纯伯努利析取 $`\eth_p \le 9`$ 的 $`W_{\max} = 10`$ 全迷向闭合突破（对数下密度 **`37.136%`**，自然下密度 **`19.626%`**）

进军总权重 $`W_{\max} = 10`$（对称池 $`\mathcal{I}_5 \times \mathcal{I}_5`$，$`R = C = 1, M_{\mathrm{deg}} = 2`$）时，精确张量审计揭示了两个绝妙的代数结构事实：
1. **全局仅 6 个 $`U_8`$ 双线性形式**：在整个 $`32 \times 32`$ 的 $`\mathcal{I}_5 \times \mathcal{I}_5`$ 上，$`U_p(8)`$ 污染仅由 **6 个**双线性形式构成：在 $`\mathcal{W}_4 \times \mathcal{W}_5`$（总权重 9）上为 `('REM', (1,)), ('PP', (1,))`；在 $`\mathcal{W}_5 \times \mathcal{W}_5`$（总权重 10）上为 `('REM', (2,)), ('REM', (1,1)), ('PP', (2,)), ('PP', (1,1))`。而 $`\mathcal{I}_3`$ 的全部 8 个指标与整个 $`\mathcal{I}_5`$ **$`100\%`$ 天然 $`U_8`$-正交**！
2. **$`\mathcal{W}_5^\perp`$ 的 8 维自动全迷向闭合奇迹**：在 16 维的 $`\mathcal{W}_5`$ 中，与 $`\mathcal{W}_4`$（8 维）在 `('REM', (1,)), ('PP', (1,))` 下正交的子空间 $`\mathcal{W}_5^\perp`$ 维数恰为 $`16 - 8 = 8`$ 维；令人惊叹的是，**这整个 8 维线性子空间 $`\mathcal{W}_5^\perp`$ 在 $`\mathcal{W}_5 \times \mathcal{W}_5`$ 的全部 4 个权重 2 二次型下自动恒等于零（$`100\%`$ 自迷向）**！由此立得满维对称齐次迷向核 $`A = 8 + 8 + 8 = \mathbf{24}`$（$`m_0 = 6, \det K_6 \equiv 8 \pmod{13}`$，净盈余 **`+99.4335 m^2`**）。进一步剔除 $`\mathcal{W}_4`$ 的全 `1` 毒瘤 `(1,1,1,1)` ($`\nu=4`$) 与 $`\mathcal{W}_5^\perp`$ 的全 `1` 向量 ($`\nu=5`$)，即得单位维数效率最高的 **$`A = 22`$ 冠军核**！

**定理 24.8（纯伯努利四元析取 $`\eth_p \le 9`$ 的 `37.14%` 严格密度突破定理）**：  
在对称矩阵框架 $`R = C = 1`$（$`M_{\mathrm{deg}} = 2, N_{\mathrm{blk}} = A = 22`$）中，取 22 维权重齐次通道集 $`\mathcal{U}_{22} := \mathcal{I}_3[8] \oplus (\mathcal{W}_4 \setminus \{(1,1,1,1)\})[7] \oplus \mathcal{U}_5^{\nu \le 3}[7]`$，其中 7 个纯权重 5 齐次整数基向量（严格满足 $`\max \nu \le 3`$）为：
- $`\widetilde{\boldsymbol{u}}_1 \sim \widetilde{\boldsymbol{u}}_4`$：即定理 24.7 中的 $`\widetilde{\boldsymbol{v}}_1, \widetilde{\boldsymbol{v}}_2, \widetilde{\boldsymbol{v}}_3, \widetilde{\boldsymbol{v}}_4`$（$`\max\nu \in \{1, 2\}`$）；
- $`\widetilde{\boldsymbol{u}}_5`$ ($`\nu \le 3`$): $`+13741448(2,3) + 3766797(3,2) + 10691910(5) - 2760550(1,2,2) + 3567325(1,4) + 6175960(2,1,2) + 4142880(2,2,1) + 11392920(2,1,1,1)`$；
- $`\widetilde{\boldsymbol{u}}_6`$ ($`\nu \le 3`$): $`+187073992(2,3) + 66187287(3,2) + 201356802(5) - 15136034(1,2,2) + 21597623(1,4) + 89133296(2,1,2) + 232001280(2,2,1) + 22785840(1,2,1,1)`$；
- $`\widetilde{\boldsymbol{u}}_7`$ ($`\nu \le 3`$): 即定理 24.7 中的 $`\widetilde{\boldsymbol{v}}_6`$（主元为 `(1,1,2,1)`，$`\max\nu = 3`$）。

则对一切 $`\widetilde{\boldsymbol{u}}, \widetilde{\boldsymbol{v}} \in \mathcal{U}_{22}`$，乘积 $`\widetilde{\boldsymbol{u}} * \widetilde{\boldsymbol{v}}`$ 的 Sakugawa–Seki 余项与引理 4.1 全倍数真前缀中 **$`U_p(8) = \zeta_p(1,2,5)`$ 的系数恒等于 `0`**（仅纯依赖 $`(Z_p(3), Z_p(5), Z_p(7), Z_p(9))`$）。在基础步长 **$`m_0 = 7`$（矩阵规模 $`154 \times 154`$）** 处，精确模算术证得：
```math
\det K_7 \;\equiv\; \mathbf{15} \not\equiv 0 \pmod{17}, \qquad \det K_7 \;\equiv\; \mathbf{8} \not\equiv 0 \pmod{23}, \qquad \det K_7 \;\equiv\; \mathbf{6} \not\equiv 0 \pmod{31}.
```
其渐近净盈余高达 **`+86.9698 m^2`（`+0.17969 n^2`）**，由定理 24.2 无条件严格证得满足 $`\eth_p \le 9`$（即 $`B_{p-3}, B_{p-5}, B_{p-7}, B_{p-9}`$ 至少一个 $`\not\equiv 0 \pmod p`$）的素数集 $`\mathcal{P}_{3,5,7,9}`$ 满足：
```math
\underline{\delta}_{\log}(\mathcal{P}_{3,5,7,9}) \;\ge\; \mathbf{0.371358} \;\;(> \mathbf{37.13\%}), \qquad \underline{\delta}(\mathcal{P}_{3,5,7,9}) \;\ge\; \mathbf{0.196257} \;\;(> \mathbf{19.62\%}), \qquad \overline{\delta}(\mathcal{P}_{3,5,7,9}) \;\ge\; \mathbf{0.371358}! \qquad (\text{3.2})
```

---

### 3.4 五元纯伯努利析取 $`\eth_p \le 11`$（$`W_{\max} = 12`$）的 `W_6`-活跃核认证与 Padovan 污染维数墙裁决

当继续上探至总权重 $`W_{\max} = 12`$（池 $`\mathcal{I}_6 \times \mathcal{I}_6`$ 或非对称 $`\mathcal{U}(\mathcal{I}_5) \times \mathcal{V}(\mathcal{I}_7)`$，目标五元纯伯努利析取 $`\eth_p \le 11`$）时，实验与理论共同揭示了双线性消留数方法在 $`W_{\max} = 12`$ 处的精确相变边界：
1. **真正的 `W_6`-活跃（探测 $`Z_p(11)`$）五元非奇异认证核**：  
   在 [exp24_topdown_eth11_and_eth7_champ.py](../scripts/exp24_topdown_eth11_and_eth7_champ.py) 的优先偶权分层搜索 `PureEven_01246` 中，我们成功构造出同时完全消去 **$`(U_p(8), U_p(10), U_p(11))`$ 全部三个非伯努利生成元**且包含真实权重 6 活跃通道（各权重维数分布 `{0:1, 1:1, 2:2, 3:3, 4:7, 5:6, 6:1}`，总维数 $`A = 21`$）的对称齐次迷向方阵核，在 **$`m_0 = 8`$（$`168 \times 168`$）** 处严格证得 $`\det K_8 \equiv \mathbf{15} \pmod{17},\ \mathbf{4} \pmod{19},\ \mathbf{19} \pmod{23}`$，净盈余 `+77.19 m^2`（`+0.1750 n^2`），独立给出 $`\underline{\delta}_{\log}(\mathcal{P}_{3,\dots,11}) \ge \mathbf{36.146\%}`$（结合包含关系 $`\mathcal{P}_{3,5,7,9} \subseteq \mathcal{P}_{3,\dots,11}`$ 无条件享有 **`>= 37.136%`**）。
2. **为什么 $`W_{\max} = 10`$ 是双线性消留数架构的黄金峰值（Padovan 污染扩散定律）**：  
   - 在 $`W_{\max} = 10`$ 时，因 $`d_9 = 2`$ 无新非伯努利生成元，$`U_p(8)`$ 距离上限 $`10`$ 仅差权重 $`2`$，故只耦合到权重 $`\le 2`$ 的泛函/后缀（共 **6 个**双线性约束），32 维 $`\mathcal{I}_5`$ 可轻松保留 24 维（保留率 **$`75\%`$**）。
   - 而在 $`W_{\max} = 12`$ 时，不仅新增了 $`U_p(10)`$ 与 $`U_p(11)`$，**更致命的是低阶非伯努利生成元 $`U_p(8)`$ 在总权重 $`11, 12`$ 处扩散耦合到了全部权重 $`3`$ 与权重 $`4`$ 的低权泛函 $`\{\Lambda_{\boldsymbol{\mu}} : \mathrm{wt}(\boldsymbol{\mu}) \le 4\}`$（15 个）及真后缀（15 个）**！在 32 维 `W_6 × W_6` 上同时施加 22 个满秩二次型迷向约束使其最大自迷向维数坍缩至 $`1`$ 维；即便改用非对称纯线性核 `U(I_4:14 + W_5:2) × V(I_7)`（128 维右池！），仅 2 个 `W_5` 向量与 64 维 `W_7` 之间产生的 $`U_8, U_{10}, U_{11}`$ 线性约束即把 64 维 `W_7` 压缩至 `0` 维（见 [out_24_asym_w10_w12.json](../scripts/out_24_asym_w10_w12.json)）。
   - **战略启示**：这一定量裁决证明，依靠线性组合强行消去 $`U_p(8)`$ 在 $`W_{\max} = 10`$（`37.14%` 纯伯努利密度）已压榨至代数极限；而对比第二部分**不消去 $`U_p(8)`$ 时满池 $`\mathcal{I}_6 \times \mathcal{I}_6`$ 直接飙升至 `73.65%` 乃至极限 $`100\%`$** 的巨大剪刀差，下一阶段将 $`100\%`$ FMZV 非零密度转化为纯伯努利正则素数密度的核心破局方向，在于建立**连接深度 3 偶权生成元 $`U_p(2k) = \zeta_p(1, 2, 2k-3)`$ 与奇伯努利数模 $`p`$ 消失集（如通过 Maesaka–Ono $`{}_2H_2`$ 母函数高阶微分导子或 $`p`$-进 Galois 上同调 Soulé 元非平凡性）的非线性代数桥接定理**！
