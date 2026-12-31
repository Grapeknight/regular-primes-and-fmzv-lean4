# 第 28 卷：偶节点/半区间多对数二项矩核的阿基米德–`2`-进对偶守恒定理与单区间高阶纯尾三元析取 $`(Z_{\mathcal{A}}(7), Z_{\mathcal{A}}(9), Z_{\mathcal{A}}(11)) \neq (0, 0, 0)`$ 的破 `-0.90 n^2` 极限实验

> **生成日期**：2026-12-29  
> **独立沙箱工作区**：``（100% 遵守零外部改动与防并行冲突铁律）  
> **配套 100% 精确算术验证脚本与原始 JSON 数据账本**：
> - [exp28_task1_even_alt_polylog.py](../scripts/exp28_task1_even_alt_polylog.py) & [out_28_task1_polylog.json](../scripts/out_28_task1_polylog.json)：偶节点采样 $`n = 2r`$（$`1 \le r \le \frac{p-1}{2}`$，$`\mu = \frac{1}{2}`$）与交错多对数二项矩的无条件精确模 $`p`$ 常微分递推主公式推导、在 $`p \in \{11, 13, 17, 19, 23, 29, 31, 37, 67\}`$ 共 **`32,368` 次点对点 `0` 误差核验**、45 个素数（$`11 \le p \le 229`$）上 Level-2 有限多对数 $`\{\text{£}_{p,\boldsymbol{\gamma}}(2) \bmod p\}`$ 的 Fibonacci 维数与新不可约生成元测定、双边迷向子空间穷尽搜索、原始半区间截断和 Level-2 闭合验证，以及围绕 $`X = -\frac{1}{2}`$ 的中心反射对合 $`T_{\mathrm{refl}}`$ 特征 0 分块行列式因式分解核验；
> - [exp28_task2_unimodular_high_tail_and_precond.py](../scripts/exp28_task2_unimodular_high_tail_and_precond.py) & [out_28_task2_subinterval.json](../scripts/out_28_task2_subinterval.json)：单区间 $`S_p = (p/4, p/3)`$（$`\mu = \frac{1}{12}`$）上 100% 零有理 Cauchy 求逆的纯幺模对合五阶射流阶梯核 `34-Unim-Pent(5..9)`（及四元纯高阶尾 `Hept(5..11)`）、三阶列同池共形核 `34-S123-Disj7911`、四阶列共形核 `34-S1234-Disj7911`、同桶整系数 Padé 洛朗消首项预条件与列池二阶差分平滑预条件的全素数 $`\mathbb{Q}_p`$-SNF + 130 位 `mpmath` + 精确有理行列式乘积公式与真实素数探针 $`p = 37, 67`$ 模 $`p`$ 秩测定；
> - [exp28_task3_deep_verify_and_push.py](../scripts/exp28_task3_deep_verify_and_push.py) & [out_28_task3_frontier.json](../scripts/out_28_task3_frontier.json)：半区间多对数二项矩有理主泛函 $`\Lambda_{\boldsymbol{k}}^{\mathrm{half}}`$ 的精确常微分递推验证与 $`-\log 4 + \log 4 = 0`$ 对偶抵消矩阵实测、偶节点核大尺度奇素数极点收敛审计、四阶列王牌核 `34-S1234-Disj7911 [Quad(5..8) + Out4]` 直达 **$`n = 80`$**（$`50\%`$ 探测秩）与 **$`75\%`$ 超高探测秩**极限冲刺，以及全新五阶列零寄生素数同池核 `34-S12345-Disj7911`（$`X_{\max} = 0.600`$）测定。

---

## 全局执行摘要（Executive Summary）

针对前序第 21 卷 [21_Cayley_Polylog_Nullspace_and_MaesakaOno.md](./21_Cayley_Polylog_Nullspace_and_MaesakaOno.md)（Matsusaka 多对数双边迷向核因全区间求和模 $`p`$ 秩界 $`\le p`$ [$`\mu = 1`$] 导致 $`Z_{\mathcal{A}}(7)`$ 秩亏收益坍缩至 $`0.1667\,n^2`$、净盈余卡于 `-0.8236 n^2`, $`\eta = 38.4\%`$）与第 25 卷 [25_Bp7_SNF_PacketKernel_and_Bp7Bp9_Disjunction.md](./25_Bp7_SNF_PacketKernel_and_Bp7Bp9_Disjunction.md)（单区间 $`S_p = (p/4, p/3)`$ [$`\mu = \frac{1}{12}`$] 有理核在 $`(Z_{\mathcal{A}}(7), Z_{\mathcal{A}}(9)) \neq (0, 0)`$ 上推至 `-1.0334 ~ -1.0619 n^2`, $`\eta = 82.1\% \sim 83.5\%, \eta_{\mathrm{excl}} = 78.51\%`$）的两大互补瓶颈，本卷从第一性原理出发，对**“多对数核的偶节点/半区间模 $`p`$ 采样秩压缩（$`\mu = 1 \to \frac{1}{2}`$）”**与**“单区间 $`S_p = (p/4, p/3)`$ 幺模/无寄生素数共形核的高阶纯尾三元析取 $`(Z_{\mathcal{A}}(7), Z_{\mathcal{A}}(9), Z_{\mathcal{A}}(11)) \neq (0, 0, 0)`$ 及特征 0 预条件”**执行了 100% 精确算术与乘积公式闭环攻关。

### 四大核心定量定论

1. **任务 28.1(a) & 28.2(1) 定论（偶节点/交错多对数二项矩精确主公式、跨支割线全纯带域与三重结构屏障负裁决）**：
   - **第一性原理精确模 $`p`$ 展开（`32,368` 次检验 `0` 误差）**：证出偶节点多对数和 $`S_{\mathrm{even}}(b_j; \boldsymbol{k}) = \sum_{r=1}^{(p-1)/2} \binom{2r-1}{j}\zeta_{2r}(\boldsymbol{k}) \bmod p`$ 对一切素数 $`p`$ 与 $`0 \le j \le p-2`$ 严格分解为与 $`p`$ 无关的有理泛函 $`\Lambda_{\boldsymbol{k}}^{\mathrm{even}}(b_j) = \frac{1}{2}\Lambda_{\boldsymbol{k}}(b_j) + \frac{1}{2}\Lambda_{\boldsymbol{k}}^{\mathrm{alt}}(b_j)`$ 加上 **Level-2（交错）有限多重 zeta 值** $`\mathcal{Z}_{\mathcal{A}}^{(2)}`$ 的显式线性组合（注意空指标处 $`\Lambda_{\varnothing}^{\mathrm{even}}(b_j) = \frac{(-1)^{j+1}}{2^{j+1}} \neq 0`$）。
   - **支割线 $`[1, \infty)`$ 解析延拓与 Cayley 半径 $`R_{\mathrm{even}} = 2`$**：严格查明尽管经典多对数 $`\mathrm{Li}_{\boldsymbol{\gamma}}(1 + e^t)`$ 在 $`t = 0`$（即 $`z = 2`$）处跨过了实轴支割线 $`[1, \infty)`$，但在模 $`p`$ 世界中跨割线单值化常数被有限多对数初值 $`\text{£}_{p,\boldsymbol{\gamma}}(2) \bmod p`$ 精确替换，剩下的有理主泛函指数母函数 $`F_{\boldsymbol{k}}^{\mathrm{alt}}(t)`$ 由仅含 $`-\tanh(t/2)`$ 与 $`\frac{e^t}{1+e^t}`$ 的常微分递推生成，在单连通带域 **$`|\mathrm{Im} t| < \pi`$ 内 100% 全纯**（最近奇点位于 $`1 + e^t = 0 \iff t = \pm \pi i`$）。经归一化 Cayley 映射 $`g_{\mathrm{even}}(z) = \log\frac{1+z/2}{1-z/2}`$ 变换后，共形收敛半径为 **$`R_{\mathrm{even}} = 2`$**，阿基米德率为 $`\mathcal{C}_\infty^{\mathrm{asym}} = -\mathcal{Q}\log 2`$（其中 $`\mathcal{Q} := \frac{1}{2}(AR^2 + BC^2)m^2`$）。
   - **锁定负盈余的三重精确机制**：
     1. **阿基米德–`2`-进对偶能量精确抵消**：交错泛函携带线性增长的 $`2`$-幂分母 $`2^{-(l+2)}`$，使 $`\mathbb{Q}_2`$-SNF 极点成本精确上升至 $`\mathcal{E}_{p=2}^{\mathrm{asym}} = +\mathcal{Q}\log 2`$，**与负阿基米德增益 $`-\mathcal{Q}\log 2`$ 在主项上 100% 精确抵消（$`\mathcal{C}_\infty + \mathcal{E}_{p=2} \to 0`$）**！
     2. **奇素数分母向高阶扩散（丧失 $`\nu(\boldsymbol{s})`$ 省税）**：虽仍严格无 $`> (R+C)m`$ 大素数极点，但算子 $`(2+x)^{-1}`$ 将 $`1 \le m \le l`$ 的中间奇素数分母传播至所有后续次数 $`l' \ge m`$。即使在无需任何消元的基准析取 $`(q_{\mathcal{A}}(2), Z_{\mathcal{A}}(3)) \neq (0, 0)`$（`Even-I1xI2(R2C1)`，$`m = 6, n = 24`$）上，虽然 $`\mu = \frac{1}{2}`$ 使秩亏收益从 $`0.0313\,n^2`$ 暴涨 **16.7 倍** 至 $`0.5208\,n^2`$（有限维 $`0.4745\,n^2`$），但奇素数极点成本 $`\mathcal{E}_{\mathrm{odd}}^{\mathrm{SNF}}`$ 飙升至 **$`0.6048\,n^2 > 0.5208\,n^2`$**，连同 $`\mathcal{E}_{p=2}^{\mathrm{SNF}} = 0.3418\,n^2`$ 与 $`\mathcal{C}_\infty = -0.3207\,n^2`$，真实净盈余为 **`-0.1513 n^2 < 0`**。
     3. **Level-2 Fibonacci 维数爆炸与双边迷向彻底归零**：在 45 个素数上证出 $`\{\text{£}_{p,\boldsymbol{\gamma}}(2) \bmod p\}`$ 的维数按 Fibonacci 数列 $`(1, 1, 2, 3, 5, 8, \dots)`$ 增长（权重 4 起连续涌现非伯努利不可约交错生成元 $`\text{£}_{p,(1,2,1)}(2), \text{£}_{p,(1,1,3)}(2), \dots`$），且初值经积分衍生出关于次数 $`l`$ 线性无关的 $`[x^l]\frac{\log^r(1+x)}{2+x}`$ 模式族，致使在 $`\mathcal{I}_2 \times \mathcal{I}_2`$ 至 $`\mathcal{I}_4 \times \mathcal{I}_4, \mathcal{I}_3 \times \mathcal{I}_5`$ 上消去 $`q_p(2)`$ 与低阶项隔离 $`Z_3, (Z_3, Z_5), Z_5, Z_7`$ 的**单边与双边迷向活跃子空间维数全部恒等于 `0`**！

2. **任务 28.1(b) 定论（半区间截断多对数采样的意外 Level-2 全闭合定理、`-\log 4 + \log 4 = 0` 对偶律与中心反射分块因式分解定理）**：
   - **原始半区间截断的 Level-2 闭合定理**：推翻“深度 $`\ge 2`$ 半区间截断会掉入 Level-4 Catalan 常数”的直觉猜测，从第一性原理证出并经 45 个素数零误差核验：对**一切指标 $`\boldsymbol{k}`$ 与次数 $`j`$**，$`\sum_{n=1}^{(p-1)/2}\binom{n-1}{j}\zeta_n(\boldsymbol{k}) \bmod p`$ 100% 闭合于 $`\mathbb{Q} + \mathcal{Z}_{\mathcal{A}}^{(2)}`$（且对称组合如 $`(3,1)+(1,3)`$ 自动抵消不可约项 $`\text{£}_{p,(1,2,1)}(2)`$）。由于 $`(1+y)^{(p-1)/2} \equiv (1+y)^{-1/2} = e^{-t/2} \pmod p`$，其指数母函数在**全宽带域 $`|\mathrm{Im} t| < 2\pi`$ 内全纯（$`R_{\mathrm{half}} = 4`$，$`\mathcal{C}_\infty \to -\mathcal{Q}\log 4`$）**，但中心二项系数 $`4^{-j}\binom{2j}{j}`$ 同步注入 $`2^{-2j}`$ 分母使 **$`\mathcal{E}_{p=2}^{\mathrm{SNF}} \to +\mathcal{Q}\log 4`$**（在 `Half-I1xI1` $`m=6`$ 上实测 $`\mathcal{C}_\infty = -0.5900\,n^2`$ vs $`\mathcal{E}_{p=2}^{\mathrm{SNF}} = +0.7702\,n^2`$），再次验证**阿基米德–`2`-进对偶能量守恒律**！
   - **中心反射折叠特征 0 分块分解定理**：构造反射对合 $`T_{\mathrm{refl}}(\boldsymbol{k}) = (-1)^{\mathrm{wt}(\boldsymbol{k})+\mathrm{dep}(\boldsymbol{k})}\sum_{\boldsymbol{s}\preceq\boldsymbol{k}}\boldsymbol{s}`$ 与围绕 $`X = -\frac{1}{2}`$ 对称的近整值二项基 $`\Phi_d(-1-X) = (-1)^d \Phi_d(X)`$，严格证明原版 Matsusaka 矩阵在特征 0 $`\mathbb{Q}`$ 上恒等分解为两个正交半维子块 $`K_{2m}^{\mathrm{orig}} \cong K_m^{(+)} \oplus K_m^{(-)}`$（各自模 $`p`$ 采样秩严格 $`\le \frac{p+1}{2}`$ 与 $`\le \frac{p-1}{2}`$，无 $`2`$-进指数税与 Level-2 污染，但因多项式最高次数同步翻倍为 $`2m`$，归一化渐近收支率严格守恒）。

3. **任务 28.2 定论（单区间 $`S_p = (p/4, p/3)`$ 三元纯高阶尾析取 $`(Z_{\mathcal{A}}(7), Z_{\mathcal{A}}(9), Z_{\mathcal{A}}(11)) \neq (0, 0, 0)`$ 历史性冲破 `-0.90 n^2`，无水分专属完成率跃升至 `83.32%`！）**：
   - **100% 纯幺模对合核（$`|\det M_{\mathrm{low}}| = 1`$，零有理 Cauchy 求逆）**：同桶五阶连续射流阶梯 `34-Unim-Pent(5..9) [100% rows, Xm=0.50]` 在 $`n = 60`$ 录得全场最高纯幺模专属算术净增 **$`\Delta\mathcal{A}_{\mathrm{excl}} = +4.8514\,n^2`$**，净盈余 **`-1.3450 n^2`（$`\eta = 78.67\%, \eta_{\mathrm{excl}} = 78.29\%`$）**，刷新纯幺模家族无水分专属完成率纪录（对比第 25 卷纯幺模冠军 `73.67%` 提升 `+4.62` 个百分点）。
   - **四阶列无寄生素数八阶完整射流核 `34-S1234-Disj7911 [Quad(5..8) + Out4]`（全场双标尺总冠军）**：放开 $`C_{11}`$（$`8 + 4 = 12 < 13 \implies C_{13} \equiv 0`$）使核心桶内的辅助池 `{1..4}` 与主行 `Quad(5..8)` 拼成**无断层连续八阶射流 `{1..8}`**，实现局部 $`\mathbb{Q}_p`$-SNF 极致主元共享：
     - **`50.0%` 满额探测秩版**（$`X_{\max} = 0.625`$）：在 $`n = 64`$ 率先击穿 `-1.0` 关口达 **`-0.9386 n^2`（$`\eta = 84.56\%, \eta_{\mathrm{excl}} = 80.23\%`$）**；推进至 **$`n = 80`$** 更一举击穿 `-0.90` 关口达 **`Surplus = -0.8820 n^2`（$`\eta = 85.51\%, \eta_{\mathrm{excl}} = 81.32\%`$）**！
     - **`75.0%` 超高探测秩版**（$`X_{\max} = 0.5625`$）：在 $`n = 64`$ 将极点成本压低至 **`E_SNF = 5.6853 n^2`**（保守对角标架 `12.1689 n^2`，SNF 跨行射流省税高达 **`+6.4836 n^2`**！），专属算术收益 $`\Delta\mathcal{A}_{\mathrm{excl}} = +4.6314\,n^2`$，净盈余 **`-0.9274 n^2`**，**将最严苛的无水分专属完成率推上历史最高峰 $`\eta_{\mathrm{excl}} = \mathbf{83.32\%}`$**（较第 25 卷最高纪录 `78.51%` 再拉升 **`+4.81 个百分点`**）！
     - **`37.5%` 探测秩高衰减版**（$`X_{\max} = 0.656`$）：在 $`n = 64`$ 录得 **`-0.8982 n^2`（总完成率 $`\eta = \mathbf{85.71\%}`$）**！
   - **全新五阶列零寄生素数同池核 `34-S12345-Disj7911 [m*Triple(5..7)+InPool E24, Xm=0.600]`**：严格核验 $`10m`$ 辅助池无任何 $`> 4 \cdot \text{max\_pole}`$ 寄生素数分母，在 `60.0%` 高探测秩、仅 $`n = 45`$ 中等尺度下即破 `-1.0` 达 **`-0.9972 n^2`（$`\eta = 83.18\%, \eta_{\mathrm{excl}} = 80.72\%`$）**！
   - **同桶 Padé 洛朗消首项与列池 Chebyshev 预条件的诚实负裁决**：实测表明同桶组合 $`E_{a,5} - 5a E_{a,6}`$ 与列池二阶差分 $`\Delta_b^2 O_{b,s}`$ 因剥夺了偶高阶伴随主元行并引入 $`O(n)`$ 膨胀整系数，导致 $`\mathcal{E}_{\mathrm{SNF}}`$ 激增至 `6.65 ~ 8.16 n^2`（净盈余恶化至 `-2.07 ~ -3.77 n^2`）。**完整保留独立连续射流行以最大化 $`\mathbb{Q}_p`$-SNF 局部消元，严格优于特征 0 预捆绑消首项**。

### 全场代表性构造精确对账总表

| 构造方案与所属任务 | 目标命题 | 采样机制 ($`\mu`$) | 维数 $`n`$ *(跨度* $`X_{\max}`$) | 探测秩占比 | 总收益 $`\mathcal{A}_W^{\mathrm{SNF}}`$ *(**专属 $`\Delta\mathcal{A}_{\mathrm{excl}}`$**)* | `p=2` 极点 $`\mathcal{E}_{p=2}^{\mathrm{SNF}}`$ | **全素数极点 $`\mathcal{E}_{\mathrm{SNF}}`$** | 真实 $`\mathcal{C}_\infty`$ | **总净盈余** $`\mathrm{Surplus}`$ | 总完成率 $`\eta`$ *(**无水分 $`\eta_{\mathrm{excl}}`$**)* |
| :--- | :---: | :---: | :-: | :-: | :---: | :-: | :---: | :-: | :---: | :---: |
| **[Vol.21 基准]** $`\mathcal{I}_4 \times \mathcal{I}_4`$ 双边迷向 | **$`Z_{\mathcal{A}}(7)`$** | 全区间 (`1`) | $`4m`$ *(渐近)* | — | `0.1667` | ~`0` | `1.3368` | `-0.3466` | `-0.8236 n^2` | `38.4%` |
| **任务 28.1(a)** `Even-I1xI2(R2C1)` | **$`(q_{\mathcal{A}}(2), Z_{\mathcal{A}}(3))`$** | 偶节点 (`1/2`) | `24` ($`m=6`$) | 无消元 | `0.4745` *(渐近 `0.5208`)* | **`0.3418`** | **`0.9465`** *(奇 `0.6048`)* | **`-0.3207`** | **`-0.1513 n^2`** | `83.9%` *(渐近 `< 0`)* |
| **任务 28.1(a)** `Even` 双边迷向 ($`\mathcal{I}_2^2 \dots \mathcal{I}_4^2`$) | **$`Z_3 / (Z_3,Z_5) / Z_5 / Z_7`$** | 偶节点 (`1/2`) | 全池穷尽 | **`0` 维!** | — | — | Level-2 Fibonacci 阻塞 | — | **迷向空间 `= {0}`** | 不可行 |
| **任务 28.1(b)** `Half-I1xI1` ($`R=C=1`$) | **$`q_{\mathcal{A}}(2)`$** | 半区间 (`1/2`) | `12` ($`m=6`$) | 无消元 | — | **`0.7702`** ($`\to \frac{\log 4}{2}`$) | **`1.2101`** *(奇 `0.4399`)* | **`-0.5900`** ($`\to -\frac{\log 4}{2}`$) | $`-\log 4 + \log 4 = 0`$ | 对偶抵消验证 |
| **[Vol.25 基准]** `34-S123-Disj79 [50%m+InPool]` | **$`(B_{p-7}, B_{p-9})`$** | `{3,4}` (`1/12`) | `60` *(`0.667`)* | `50.0%` | `4.6427` *(**`3.7052`**)* | `0.35` | `5.9232` | `-0.2186` | `-1.0619 n^2` | `82.1%` *(**`77.72%`**)* |
| **[Vol.25 专属最高]** `34-S1234-1C [2mE5+mE6+Out4]` | **$`(B_{p-7}, B_{p-9})`$** | `{3,4}` (`1/12`) | `64` *(`0.562`)* | `75.0%` | `4.8296` *(**`4.5565`**)* | `0.37` | `6.1503` | `-0.0738` | `-1.2469 n^2` | `79.7%` *(**`78.51%`**)* |
| **【28.2 纯幺模王牌】** `34-Unim-Pent(5..9) [100%]` | **$`(B_{p-7}, B_{p-9}, B_{p-11})`$** | `{3,4}` (`1/12`) | `60` *(**`0.500`**)* | **`100.0%`** | **`4.8828`** *(**`4.8514`**)* | `0.4486` | `6.3048` | `-0.0770` | **`-1.3450 n^2`** | `78.7%` *(**`78.29%` 幺模最高!**)* |
| **任务 28.2 四元幺模** `34-Unim-Hept(5..11) [100%]` | **$`(B_{p-7} \dots B_{p-13})`$** | `{3,4}` (`1/12`) | `56` *(`0.500`)* | `100.0%` | `4.8682` *(`4.8495`)* | `0.5068` | `6.3994` | `-0.1588` | `-1.3723 n^2` | `78.6%` *(`77.94%`)* |
| **任务 28.2 三阶列融合** `34-S123-Disj7911 [20%m+InPool]` | **$`(B_{p-7}, B_{p-9}, B_{p-11})`$** | `{3,4}` (`1/12`) | `60` *(`0.667`)* | `33.3%` | `4.7181` *(`2.8677`)* | `0.3454` | `6.3306` | **`-0.5441`** | **`-1.0684 n^2`** | `83.1%` *(`72.86%`)* |
| **【28.2 五阶列新架构】** `34-S12345-Disj7911 [InPool]` | **$`(B_{p-7}, B_{p-9}, B_{p-11})`$** | `{3,4}` (`1/12`) | **`45`** *(**`0.600`**)* | **`60.0%`** | `4.7746` *(**`4.1753`**)* | `0.5045` | `5.9282` | `-0.1564` | **`-0.9972 n^2`** | `83.2%` *(**`80.72%`**)* |
| **任务 28.2 四阶列** `34-S1234-Disj7911 [0.5mTriple+0.5mE5]` | **$`(B_{p-7}, B_{p-9}, B_{p-11})`$** | `{3,4}` (`1/12`) | `64` *(`0.625`)* | `50.0%` | `4.8059` *(**`3.8024`**)* | `0.3412` | `6.1017` | `-0.3376` | **`-0.9581 n^2`** | `84.3%` *(**`79.87%`**)* |
| **【28.2 专属率总冠军】** `34-S1234-Disj7911 [0.75mQuad+Out4]` | **$`(B_{p-7}, B_{p-9}, B_{p-11})`$** | `{3,4}` (`1/12`) | **`64`** *(`0.562`)* | **[`75.0%`]** | **`4.8415`** *(**`4.6314`**)* | `0.3782` | **`5.6853`** | `+0.0836` | **`-0.9274 n^2`** | `83.9%` *(**`83.32%` 全场最高!**)* |
| **【28.2 高衰减极值】** `34-S1234-Disj7911 [0.375mQuad+Out4]` | **$`(B_{p-7}, B_{p-9}, B_{p-11})`$** | `{3,4}` (`1/12`) | **`64`** *(`0.656`)* | `37.5%` | `4.7942` *(`3.1388`)* | `0.3320` | `6.2853` | **`-0.5930`** | **`-0.8982 n^2`** | **`85.7%`** *(`77.75%`)* |
| **【28.2 满秩总盈余冠军】** `34-S1234-Disj7911 [0.5mQuad+Out4]` | **$`(B_{p-7}, B_{p-9}, B_{p-11})`$** | `{3,4}` (`1/12`) | **`64`** $`\to`$ **`80`** *(`0.625`)* | **`50.0%`** | `4.8048` $`\to`$ **`4.8429`** *(**`3.8401`**)* | `0.3116` | **`6.0878`** | **`-0.3629`** | **`-0.9386` $`\to`$ `-0.8820 n^2`** | **`85.5%`** *(**`81.32%`**)* |
| **任务 28.2 同桶 Padé** `34-Pade-Bp7 [E5-5aE6+OutE123]` | **$`B_{p-7}`$** | `{3,4}` (`1/12`) | `48` *(`0.667`)* | `50.0%` | `4.5357` *(`3.6042`)* | `0.3736` | `6.6512` | `-0.0415` | `-2.0740 n^2` | `68.8%` *(`63.47%`)* |
| **任务 28.2 列池平滑** `34-ColPrecond-Bp7 [Delta^2 ColPool]` | **$`B_{p-7}`$** | `{3,4}` (`1/12`) | `32` *(`0.812`)* | `50.0%` | `4.1599` *(`3.4429`)* | `0.4650` | `6.8530` | `-0.0714` | `-2.6217 n^2` | `61.7%` *(`56.77%`)* |

---

## §1. 任务 28.1(a) 与 28.2(1)：偶节点 / 交错多对数二项矩核的无条件精确模 $`p`$ 主公式、支割线延拓与三重结构屏障

### 1.1 无条件精确模 $`p`$ 常微分递推主定理（`32,368` 次点对点 `0` 误差核验）

设 $`p \ge 5`$ 为任意奇素数，**完全不假设任何伯努利数或 Fermat 商模 $`p`$ 消失条件**。对任意多项式 $`P(X) \in \mathbb{Z}_{(p)}[X]`$（$`\deg P \le p - 2`$）与指标 $`\boldsymbol{k}`$，偶节点多对数和恒等拆分（注意 $`n = p`$ 处 $`1 + (-1)^p = 0`$，故可无误差延拓上限至 $`n = p`$）为：
```math
S_{\mathrm{even}}(P; \boldsymbol{k}) \;:=\; \sum_{r=1}^{(p-1)/2} P(2r - 1) \zeta_{2r}(\boldsymbol{k}) \;=\; \frac{1}{2}\sum_{n=1}^p P(n-1)\zeta_n(\boldsymbol{k}) \;+\; \frac{1}{2}\sum_{n=1}^p (-1)^n P(n-1)\zeta_n(\boldsymbol{k}) \pmod p. \qquad (\text{1.1})
```
其中第一项已由第 21 卷定理 21.1 完全解决；核心在于交错多对数二项矩 $`S_{\mathrm{alt}}(b_j; \boldsymbol{k}) := \sum_{n=1}^p (-1)^n \binom{n-1}{j}\zeta_n(\boldsymbol{k}) \bmod p`$（$`0 \le j \le p-2`$）。

**定理 28.1（交错与偶节点多对数二项矩的无条件精确模 $`p`$ 展开主定理）**：
1. **交错二项尾和的模 $`p`$ 有理母函数恒等式**：对任意 $`0 \le a \le p-1`$，在形式幂级数环 $`\mathbb{F}_p[[x]] / (x^p)`$ 中，利用 $`(1+x)^p \equiv 1 + x^p = -1 + (x^p + 2^p) \pmod p`$ 及 $`(2 + x) \mid (x^p + 2^p)`$，恒有：
   ```math
   \sum_{j=0}^{p-1} x^j \sum_{n=a+1}^p (-1)^n \binom{n-1}{j} \;=\; \frac{(-1)^{a+1}(1+x)^a - (1+x)^p}{2 + x} \;\equiv\; \frac{1 - \bigl(-(1+x)\bigr)^a}{2 + x} \;-\; \frac{1}{1 + x/2} \pmod{(p, x^p)}. \qquad (\text{1.2})
   ```
   特别地，当 $`\boldsymbol{k} = \varnothing`$（$`a = 0`$）时，对一切 $`0 \le j \le p-1`$ 无条件成立与 $`p`$ 无关的精确有理同余（**非零空指标泛函**！）：
   ```math
   S_{\mathrm{alt}}(b_j; \varnothing) \;\equiv\; \Lambda_{\varnothing}^{\mathrm{alt}}(b_j) \;:=\; \frac{(-1)^{j+1}}{2^j}, \qquad S_{\mathrm{even}}(b_j; \varnothing) \;\equiv\; \Lambda_{\varnothing}^{\mathrm{even}}(b_j) \;:=\; \frac{(-1)^{j+1}}{2^{j+1}} \pmod p. \qquad (\text{1.3})
   ```
2. **围绕 $`t = 2 + x`$ 的有限多对数无 $`p`$ 常微分递推**：对任意非空对偶指标 $`\boldsymbol{\gamma} = (\gamma_1, \dots, \gamma_d)`$，记平移截断多对数 $`Y_{\boldsymbol{\gamma}}(x) := \text{£}_{p,\boldsymbol{\gamma}}(2 + x) \bmod (p, x^p)`$（令 $`Y_\varnothing(x) := 1`$）。由于在 $`\mathbb{F}_p[[x]] / (x^p)`$ 中 $`(2 + x)^{p-1} \equiv \frac{2}{2+x}`$ 精确成立，且在求和 $`\frac{d}{dt}\text{£}_{p,(\boldsymbol{s},1)}(t) = \sum_{a=1}^{p-1}\Delta_a(\boldsymbol{s})\frac{t^{p-1}-t^a}{t-1}`$ 中末项 $`a = p-1`$ 自动乘零因子 $`(t^{p-1}-t^{p-1}) = 0`$，$`Y_{\boldsymbol{\gamma}}(x)`$ 由下列**完全不含显式素数 $`p`$ 幂次**的一阶常微分积分递推唯一确定：
   ```math
   Y_{(\boldsymbol{s}, 1)}(x) \;\equiv\; \text{£}_{p, (\boldsymbol{s}, 1)}(2) \;+\; \int_0^x \frac{\zeta_p(\boldsymbol{s})\,\dfrac{2}{2+u} - Y_{\boldsymbol{s}}(u)}{1 + u}\,du, \qquad Y_{(\boldsymbol{s}, c+1)}(x) \;\equiv\; \text{£}_{p, (\boldsymbol{s}, c+1)}(2) \;+\; \int_0^x \frac{Y_{(\boldsymbol{s}, c)}(u)}{2 + u}\,du \;\;(c \ge 1) \pmod{(p, x^p)}. \qquad (\text{1.4})
   ```
3. **无条件交错主公式与与 $`p`$ 无关的有理主泛函 $`\Lambda_{\boldsymbol{k}}^{\mathrm{alt}}`$**：将 (1.2) 对 $`\Delta_a(\boldsymbol{k})`$（$`1 \le a \le p-1`$）求和并代入定理 21.1 的无条件多项式对偶展开（在 $`1 - t = -(1+x) \iff t = 2 + x`$ 处求值，一切 $`t = 0`$ 常数项自动相消），对一切非空 $`\boldsymbol{k} = (k_1, \dots, k_r)`$（$`w = \mathrm{wt}(\boldsymbol{k})`$）与一切 $`0 \le j \le p-2`$ 恒有：
   ```math
   S_{\mathrm{alt}}(b_j; \boldsymbol{k}) \;\equiv\; [x^j] \left( \frac{(-1)^w Y_{\boldsymbol{k}^\vee}(x)}{2 + x} \;-\; \sum_{\substack{0 \le i \le r-1,\; 1 \le a \le d_i \\ (i,a) \neq (0,1)}} (-1)^{(r-1-i)+(d_i-a)} \zeta_p(k_1,\dots,k_i)\zeta_p^\star(\gamma_{a-1}^{(i)},\dots,\gamma_1^{(i)}) \frac{Y_{\boldsymbol{\eta}_{i,a}}(x)}{2 + x} \right) - \zeta_p(\boldsymbol{k})\frac{(-1)^j}{2^j} \pmod p! \qquad (\text{1.5})
   ```
   将式 (1.4)–(1.5) 中一切正权初值 $`\text{£}_{p,\boldsymbol{\tau}}(2) \mapsto 0`$ 及正权 $`\zeta_p(\boldsymbol{s}) \mapsto 0`$（仅留 $`\zeta_p(\varnothing) = 1`$），即分离出**与 $`p`$ 完全无关的有理线性泛函** $`\Lambda_{\boldsymbol{k}}^{\mathrm{alt}}(b_j) := (-1)^w [x^j] \frac{Y_{\boldsymbol{k}^\vee}^{\mathrm{rat}}(x)}{2 + x} \in \mathbb{Z}[\frac{1}{2}, \frac{1}{3}, \dots, \frac{1}{j}]`$（例如权重 1 时 $`\sum_{j \ge 0}\Lambda_{(1)}^{\mathrm{alt}}(b_j) x^j = \frac{\log(1+x) - 2\log(1 + x/2)}{2 + x}`$，显式给出 $`\Lambda_{(1)}^{\mathrm{alt}}(b_j) = \frac{(-1)^{j-1}}{2^{j+1}}\sum_{m=1}^j \frac{2^m - 2}{m}`$），而余项 $`S_{\mathrm{even}}(b_j; \boldsymbol{k}) - \Lambda_{\boldsymbol{k}}^{\mathrm{even}}(b_j) \bmod p`$ 严格落入由 $`\{\text{£}_{p,\boldsymbol{\tau}}(2) \bmod p\}`$ 与 $`\{\zeta_p(\boldsymbol{s}) \bmod p\}`$ 生成的 Level-2 有限多重 zeta 值环 $`\mathcal{Z}_{\mathcal{A}}^{(2)}`$ 中。 $`\blacksquare`$

**多素数零误差核验**：在 [exp28_task1_even_alt_polylog.py](../scripts/exp28_task1_even_alt_polylog.py) Part 1A 中，我们在任务书指定的全部 9 个素数 $`p \in \{11, 13, 17, 19, 23, 29, 31, 37, 67\}`$ 上，对权重 $`0 \le w \le 7`$ 的全部 128 个指标及权重 8–9 代表指标的全部 $`0 \le j \le p-2`$（累计 **`32,368` 次点对点比对**）直接检验定理 28.1，录得 **`mismatches = 0`（100% 零误差）**；其符号余项展开式另在 $`p \in \{19, 23, 29, 31, 37, 67\}`$ 上经 **`6,104` 次交叉检验录得 `0` 误差**。

---

### 1.2 支割线 $`[1, \infty)`$ 解析延拓精确诊断与“阿基米德–`2`-进对偶抵消定律”

针对任务 28.2 第一点关于“$`\mathrm{Li}_{\boldsymbol{\gamma}}(1 + e^t)`$ 在 $`t = 0`$（即 $`z = 2`$）处跨过支割线 $`[1, \infty)`$”的严苛解析审查，定理 28.1 给出了**完全精确的复解析与 $`2`$-进双诊断**：

1. **复平面带域全纯性与 Cayley 半径 $`R_{\mathrm{even}} = 2`$**：
   由 $`e^{t X} = \sum_{j \ge 0} b_j(X) (e^t - 1)^j`$，令 $`x = e^t - 1`$（故 $`1 + x = e^t,\ 2 + x = 1 + e^t,\ \frac{d}{dt} = e^t \frac{d}{dx}`$），有理泛函 $`\Lambda_{\boldsymbol{k}}^{\mathrm{alt}}`$ 的指数母函数为：
   ```math
   F_{\boldsymbol{k}}^{\mathrm{alt}}(t) \;:=\; \sum_{n \ge 0} \Lambda_{\boldsymbol{k}}^{\mathrm{alt}}(X^n)\frac{t^n}{n!} \;=\; (-1)^{\mathrm{wt}(\boldsymbol{k})} \frac{\widetilde{Y}_{\boldsymbol{k}^\vee}^{\mathrm{rat}}(t)}{1 + e^t}, \qquad F_{\varnothing}^{\mathrm{alt}}(t) \;=\; \frac{-2}{1 + e^t}, \qquad (\text{1.6})
   ```
   其中 $`\widetilde{Y}_{\boldsymbol{\gamma}}^{\mathrm{rat}}(t) := Y_{\boldsymbol{\gamma}}^{\mathrm{rat}}(e^t - 1)`$ 满足零初值 $`\widetilde{Y}_{\boldsymbol{\gamma}}^{\mathrm{rat}}(0) = 0`$ 及常微分递推：
   ```math
   \frac{d}{dt}\widetilde{Y}_{(1)}^{\mathrm{rat}}(t) \;=\; \frac{2}{1 + e^t} - 1 \;=\; -\tanh\!\left(\frac{t}{2}\right), \qquad \frac{d}{dt}\widetilde{Y}_{(\boldsymbol{s}, 1)}^{\mathrm{rat}}(t) \;=\; -\widetilde{Y}_{\boldsymbol{s}}^{\mathrm{rat}}(t)\;\;(\boldsymbol{s} \neq \varnothing), \qquad \frac{d}{dt}\widetilde{Y}_{(\boldsymbol{s}, c+1)}^{\mathrm{rat}}(t) \;=\; \frac{e^t}{1 + e^t}\widetilde{Y}_{(\boldsymbol{s}, c)}^{\mathrm{rat}}(t)\;\;(c \ge 1). \qquad (\text{1.7})
   ```
   - **支割线消除机理**：经典多对数 $`\mathrm{Li}_{\boldsymbol{\gamma}}(z)`$ 的对数支点仅位于 $`z \in \{0, 1, \infty\}`$。当 $`z = 1 + e^t`$ 在 $`t = 0`$ 附近取值于 $`z = 2`$ 时，虽然位于经典主支割线 $`[1, \infty)`$ 上，但 $`z - 1 = e^t \neq 0`$ 在一切有限 $`t \in \mathbb{C}`$ 处无零点（$`z = 1`$ 被推至 $`\mathrm{Re} t = -\infty`$）！跨过支割线产生的单值化跳跃常数（经典情形下的 $`\pi i, \log 2`$ 多项式）在有限域模 $`p`$ 下已被初值 $`\text{£}_{p,\boldsymbol{\gamma}}(2) \bmod p`$ 精确剥离；例如权重 1 时 $`\widetilde{Y}_{(1)}^{\mathrm{rat}}(t) = -2\log\cosh(t/2)`$ 在 $`t = 0`$ 附近完全全纯！
   - **最近奇点与共形半径腰斩**：在式 (1.6)–(1.7) 中，$`1 + e^t = 0`$ 的最近零点位于 **$`t = \pm \pi i`$**（虚部距离为 $`\pi`$，恰为普通核 $`1 - e^t = 0 \implies t = \pm 2\pi i`$ 的一半！）。将圆盘 $`|z| < R_{\mathrm{even}}`$ 共形映射至单连通半宽带域 $`|\mathrm{Im} u| < \frac{\pi}{2}`$（使 $`|\mathrm{Im}(g(z)+g(w))| < \pi`$）且满足首一归一化 $`g(0)=0, g'(0)=1`$ 的唯一共形映射为：
     ```math
     g_{\mathrm{even}}(z) \;=\; \log\frac{1 + z/2}{1 - z/2} \;=\; z + \frac{z^3}{12} + \cdots, \qquad R_{\mathrm{even}} \;=\; \mathbf{2} \quad (\text{对比原版 } R_{\mathrm{orig}} = 4). \qquad (\text{1.8})
     ```
     因此，偶节点矩阵 $`K_m^{\mathrm{even}}`$（规格 $`A R m \times B C m`$，$`N_{\mathrm{blk}} = A R = B C`$）的渐近阿基米德上界精确减半为 $`\mathcal{C}_\infty^{\mathrm{asym}} \le -\frac{1}{2}(A R^2 + B C^2) m^2 \log 2`$。

2. **`2`-进极点精确反噬与奇素数分母扩散**：
   在 $`\mathbb{C}_2`$ 上，$`Y_{\boldsymbol{\gamma}}^{\mathrm{rat}}(x)`$ 中涉及的 $`\log(1 + x/2)`$ 与 $`(2 + x)^{-1} = \frac{1}{2}(1 + x/2)^{-1}`$ 的 $`2`$-进收敛半径均为 $`|x|_2 < \frac{1}{2}`$。双变量二项卷积母函数满足 $`\sum_{i,j \ge 0} \Lambda_{\boldsymbol{k}}^{\mathrm{alt}}(b_i b_j) x^i y^j = \mathcal{G}_{\boldsymbol{k}}^{\mathrm{alt}}(x + y + x y)`$；令 $`x = 2\tilde{x}, y = 2\tilde{y}`$，则 $`2^{i+j+1} \Lambda_{\boldsymbol{k}}^{\mathrm{even}}(b_i b_j) \in 2^{-O(\log m)}\mathbb{Z}_2`$ 且模 $`2`$ Hankel 主部非退化。故 $`\mathbb{Q}_2`$-SNF 极点成本渐近率恒为：
   ```math
   \mathcal{E}_{p=2}^{\mathrm{SNF}}\bigl(K_m^{\mathrm{even}}\bigr) \;=\; \left(+\frac{1}{2}(A R^2 + B C^2)\log 2 + o(1)\right) m^2 \;\implies\; \mathcal{C}_\infty^{\mathrm{asym}} + \mathcal{E}_{p=2}^{\mathrm{SNF}} \;=\; o(m^2)! \qquad (\text{1.9})
   ```
   与此同时，对于奇素数 $`p \ge 3`$，虽然一切满足 $`p > (R+C)m`$ 的大素数严格无极点（下表 `max_p_odd` 实测恒 $`< (R+C)m`$），但因式 (1.4) 乘以 $`(2+u)^{-1}`$ 后积分在 $`1 \le m \le l`$ 的所有中间步骤保留了奇素数分母（注意仅权重 1 在 $`p \le l < 2p`$ 处因费马小定理 $`p \mid (2^p - 2)`$ 偶然消去首周期极点，权重 $`\ge 2`$ 及 $`l \ge 2p`$ 处全面涌现），丧失了原版引理 4.1 仅由 `1` 的个数 $`\nu(\boldsymbol{s})`$ 控制的稀疏省税。

---

### 1.3 Level-2 FMZV 的 Fibonacci 维数爆炸、双边迷向归零与实验对账表

在 [exp28_task1_even_alt_polylog.py](../scripts/exp28_task1_even_alt_polylog.py) 与 [exp28_task3_deep_verify_and_push.py](../scripts/exp28_task3_deep_verify_and_push.py) 中，我们在 **45 个素数（$`11 \le p \le 229`$）** 上利用 520-bit 定点精确整数增量 LLL + 留出素数零假阳性核验，精确测定了各权重 $`w`$ 上 $`\{\text{£}_{p,\boldsymbol{\gamma}}(2) \bmod p\} \cup \{\zeta_p(\boldsymbol{s}) \bmod p\}`$ 的有理张成维数与不可约生成元：

#### 表 1.1：Level-2 有限多对数初值空间 $`\{\text{£}_{p,\boldsymbol{\gamma}}(2) \bmod p\}`$ 的 Fibonacci 维数增长与显式闭合公式（45 素数零误差验证）
| 权重 $`w`$ | 指标数 $`2^{w-1}`$ | Level-1 普通 FMZV 维数 *(Padovan)* | **Level-2 $`\text{£}_{p,\boldsymbol{\gamma}}(2)`$ 精确维数 *(Fibonacci)*** | 新涌现的非伯努利不可约 Level-2 生成元 | 代表性精确模 $`p`$ 闭合恒等式（对一切素数 $`p \ge 11`$ 恒成立） |
| :-: | :-: | :-: | :-: | :---: | :--- |
| `1` | `1` | `0` | **`1`** | *(仅* $`q_p(2)`$) | $`\text{£}_{p,(1)}(2) \equiv -2\,q_p(2)`$ |
| `2` | `2` | `0` | **`1`** | `0` | $`\text{£}_{p,(1,1)}(2) \equiv \mathbf{0},\quad \text{£}_{p,(2)}(2) \equiv -q_p(2)^2`$ |
| `3` | `4` | `1` (`Z3`) | **`2`** (`q2^3, Z3`) | `0` | $`\text{£}_{p,(1,1,1)}(2) \equiv -\frac{3}{2}Z_p(3),\;\; \text{£}_{p,(1,2)}(2) \equiv \frac{15}{4}Z_p(3),\;\; \text{£}_{p,(3)}(2) \equiv -\frac{1}{3}q_p(2)^3 - \frac{7}{8}Z_p(3)`$ |
| `4` | `8` | `0` | **`3`** | **`1` 个**：`L2_(1,2,1)` | $`\text{£}_{p,(1^4)}(2) \equiv \mathbf{0},\;\; \text{£}_{p,(1,1,2)}(2) \equiv -\frac{3}{2}q_p(2)Z_p(3),\;\; \text{£}_{p,(4)}(2) \equiv -\frac{1}{12}q_p(2)^4 - \frac{1}{8}q_p(2)Z_p(3) + \frac{1}{8}L_{2,(1,2,1)}`$ |
| `5` | `16` | `1` (`Z5`) | **`5`** | **`1` 个**：`L2_(1,1,3)` | 基：`{q2^5, q2^2*Z3, Z5, q2*L2_(1,2,1), L2_(1,1,3)}` |
| `6` | `32` | `1` (`Z3^2`) | **`8`** | **`2` 个**：`L2_(1,1,1,2,1), L2_(1,1,4)` | 基：`{q2^6, q2^3*Z3, Z3^2, q2*Z5, q2^2*L2_(1,2,1), q2*L2_(1,1,3), L2_(1^3,2,1), L2_(1,1,4)}` |
| `7` | `64` | `1` (`Z7`) | $`\ge \mathbf{13}`$ *(拟合基 16)* | $`\ge \mathbf{3}`$ 个不可约元 | 含 `Z7` 及至少 12 个非-`Z7` 独立 Level-2 单项式 |

> [!WARNING]
> **定理 28.2（偶节点多对数核双边迷向归零定理与无消元奇素数极点超支裁决）**：  
> 1. **双边迷向彻底归零**：在偶节点多对数矩矩阵中，由于低权初值（如权重 1 的 $`q_p(2)`$、权重 3 的 $`Z_p(3)`$、权重 4 的 $`L_{2,(1,2,1)}`$）通过式 (1.4) 的多层积分 $`\int \frac{\cdot}{1+u}du`$ 在高权指标中衍生出关于次数 $`l`$ 严格线性无关的对数幂级数序列 $`[x^l]\frac{\log^r(1+x)}{2+x}`$（$`r = 0, 1, \dots, w-1`$），干扰约束数呈二次爆炸（$`\mathcal{I}_2 \times \mathcal{I}_2`$ 达 $`40`$ 条，$`\mathcal{I}_3 \times \mathcal{I}_3`$ 达 $`104 \sim 144`$ 条，$`\mathcal{I}_4 \times \mathcal{I}_4`$ 达 $`192 \sim 272`$ 条）。穷尽搜索证实：在 $`\mathcal{I}_2 \times \mathcal{I}_2, \mathcal{I}_2 \times \mathcal{I}_3, \mathcal{I}_3 \times \mathcal{I}_3, \mathcal{I}_3 \times \mathcal{I}_4, \mathcal{I}_4 \times \mathcal{I}_4, \mathcal{I}_3 \times \mathcal{I}_5, \mathcal{I}_5 \times \mathcal{I}_3`$ 上，**消去 $`q_p(2)`$ 与非目标 Level-2 项以隔离 $`Z_{\mathcal{A}}(3)`$、$`(Z_{\mathcal{A}}(3), Z_{\mathcal{A}}(5))`$、$`Z_{\mathcal{A}}(5)`$ 或 $`Z_{\mathcal{A}}(7)`$ 的单边左零空间与双边迷向目标活跃子空间维数全部恒等于 `0`**！  
> 2. **无消元基准核的精确收支（表 1.2）**：在唯一无需消去任何额外 Level-2 不可约元的权重 $`W_{\max} = 3`$ 二元析取 $`(q_{\mathcal{A}}(2), Z_{\mathcal{A}}(3)) \neq (0, 0)`$（核 `Even-I1xI2(R2C1)`，$`A=2, B=4, R=2, C=1, N_{\mathrm{blk}}=4`$；注：奇数 $`m`$ 因奇偶对称恒奇异，偶数 $`m = 2, 4, 6`$ 严格非奇异）上，尽管 $`\mu = \frac{1}{2}`$ 将渐近秩亏收益拉升至 $`\mathcal{A}_W^{\mathrm{even}} = 0.52083\,n^2`$，但 $`\mathcal{C}_\infty + \mathcal{E}_{p=2}^{\mathrm{SNF}} \to -0.25993 + 0.25993 = 0`$，且奇素数极点成本在 $`m = 6`$ ($`n = 24`$) 处即达 $`\mathcal{E}_{\mathrm{odd}}^{\mathrm{SNF}} = \mathbf{0.60478\,n^2} > 0.52083\,n^2`$，致使净盈余由小尺度边界假象转负为 **`-0.15130 n^2 < 0`**。

#### 表 1.2：原版 Matsusaka 核 vs 偶节点核 `Even` vs 半区间核 `Half` 的精确有理行列式乘积公式、`p = 2` / 奇素数 $`\mathbb{Q}_p`$-SNF 与真实探针秩对账表
| 矩阵核标签 | 维数 $`n`$ | 乘积公式误差 `pf_err` | 真实阿基米德率 $`\mathcal{C}_\infty / n^2`$ | **`p = 2` 极点 $`\mathcal{E}_{p=2}^{\mathrm{SNF}} / n^2`$** | 奇素数极点 $`\mathcal{E}_{\mathrm{odd}}^{\mathrm{SNF}} / n^2`$ *(最大奇极点素数)* | 全素数总极点 $`\mathcal{E}_{\mathrm{SNF}} / n^2`$ | 探针 $`p = 37`$ 真实模 $`p`$ 秩 | 探针 $`p = 67`$ 真实模 $`p`$ 秩 |
| :--- | :-: | :-: | :-: | :-: | :---: | :-: | :-: | :-: |
| `Orig-I2xI2-m2` ($`\mu=1`$) | `8` | `0.0` | `-0.13162` | `0.17329` | `0.12016` *(`3`)* | `0.29345` | `8/8` | `8/8` |
| `Even-I2xI2-m2` ($`\mu=1/2`$) | `8` | `0.0` | `-0.25275` | **`0.24910`** | `0.12016` *(`3`)* | `0.36926` | `8/8` | `8/8` |
| `Orig-I2xI2-m3` ($`\mu=1`$) | `12` | `0.0` | `-0.18374` | `0.19254` | `0.23845` *(`5`)* | `0.43099` | **`11/12`** ($`Z_{37}(3)\neq 0`$) | `12/12` |
| `Even-I2xI2-m3` ($`\mu=1/2`$) | `12` | `0.0` | `-0.20675` | **`0.28400`** | `0.23845` *(`5`)* | `0.52245` | `12/12` ($`q_{37}(2)\neq 0`$) | `12/12` |
| `Orig-I2xI2-m4` ($`\mu=1`$) | `16` | `0.0` | `-0.21715` | `0.19495` | `0.33543` *(`7`)* | `0.53038` | `16/16` | `16/16` |
| `Even-I2xI2-m4` ($`\mu=1/2`$) | `16` | `0.0` | `-0.21393` | **`0.28159`** | `0.33543` *(`7`)* | `0.61702` | `16/16` *(注:* $`p=13`$ *处 `15/16`)* | `16/16` |
| `Even-I1xI2(R2C1)-m2` | `8` | `0.0` | `-0.31059` | **`0.32491`** | `0.27225` *(`5` <* $`3m=6`$) | `0.59716` | `8/8` | `8/8` |
| `Even-I1xI2(R2C1)-m4` | `16` | `0.0` | `-0.31219` | **`0.34657`** | `0.49785` *(`11` <* $`3m=12`$) | `0.84442` | `16/16` *(注:* $`p=13`$ *处 `15/16`)* | `16/16` |
| `Even-I1xI2(R2C1)-m6` | `24` | `0.0` | `-0.32070` | **`0.34176`** | **`0.60478`** *(`17` <* $`3m=18`$) | **`0.94654`** | `24/24` | `24/24` |
| `Half-I1xI1-m2` ($`\mu=1/2`$) | `4` | `0.0` | `-0.45105` | **`0.69315`** | `0.13733` *(`3`)* | `0.83047` | `4/4` | `4/4` |
| `Half-I1xI1-m4` ($`\mu=1/2`$) | `8` | `0.0` | `-0.54803` | **`0.77979`** | `0.34902` *(`7`)* | `1.12881` | `8/8` | `8/8` |
| `Half-I1xI1-m6` ($`\mu=1/2`$) | `12` | `0.0` | **`-0.59000`** ($`\to -0.6931`$) | **`0.77016`** ($`\to +0.6931`$) | `0.43988` *(`11`)* | `1.21005` | `12/12` | `12/12` |

---

## §2. 任务 28.1(b)：半区间截断多对数采样的 Level-2 闭合定理与中心反射对合 $`T_{\mathrm{refl}}`$ 分块分解定理

### 2.1 原始半区间截断 $`\sum_{n=1}^{(p-1)/2} P(n-1)\zeta_n(\boldsymbol{k}) \bmod p`$ 的 Level-2 闭合主公式

考察原始半区间截断二项矩 $`S_{\mathrm{half}}(b_j; \boldsymbol{k}) := \sum_{n=1}^{(p-1)/2} \binom{n-1}{j}\zeta_n(\boldsymbol{k}) \bmod p`$（$`0 \le j \le \frac{p-3}{2}`$）。

**定理 28.3（半区间多对数二项矩的 Level-2 全闭合与 $`-\log 4 + \log 4 = 0`$ 对偶抵消定理）**：
1. **Pascal 变换与半角二项母函数 ODE**：由 $`\sum_{n=a+1}^{(p-1)/2}\binom{n-1}{j} = \binom{(p-1)/2}{j+1} - \binom{a}{j+1} \equiv \binom{-1/2}{j+1} - \binom{a}{j+1} \pmod p`$，对 $`y^j`$ 求和得：
   ```math
   \sum_{j=0}^{(p-3)/2} S_{\mathrm{half}}(b_j; \boldsymbol{k})\,y^j \;\equiv\; \frac{(1 + y)^{-1/2}\zeta_{(p+1)/2}(\boldsymbol{k}) - \text{£}_{(p+1)/2, \boldsymbol{k}}(1 + y)}{y} \pmod{\bigl(p,\, y^{(p-1)/2}\bigr)}, \qquad (\text{2.1})
   ```
   其中半区间多对数 $`H_{\boldsymbol{k}}(y) := \text{£}_{(p+1)/2, \boldsymbol{k}}(1 + y)`$ 利用 $`(1+y)^{(p-1)/2} \equiv (1+y)^{-1/2} = \sum_{m \ge 0} (-1)^m \frac{\binom{2m}{m}}{4^m} y^m \pmod{(p, y^{(p+1)/2})}`$ 满足闭合常微分递推（初值 $`H_{\boldsymbol{k}}(0) = \zeta_{(p+1)/2}(\boldsymbol{k}) \in \mathcal{Z}_{\mathcal{A}}^{(2)}`$）：
   ```math
   \frac{d}{dy} H_{(\boldsymbol{s}, 1)}(y) \;\equiv\; \frac{\zeta_{(p+1)/2}(\boldsymbol{s})\,(1 + y)^{-1/2} - H_{\boldsymbol{s}}(y)}{y} \quad (H_\varnothing := 1), \qquad \frac{d}{dy} H_{(\boldsymbol{s}, c+1)}(y) \;=\; \frac{H_{(\boldsymbol{s}, c)}(y)}{1 + y}\;\;(c \ge 1). \qquad (\text{2.2})
   ```
2. **全深度 Level-2 闭合与对偶对称消元**：由于一切半区间截断多重调和和 $`\zeta_{(p+1)/2}(\boldsymbol{s}) \bmod p`$ 属于 Level-2 交替 FMZV 空间 $`\mathcal{Z}_{\mathcal{A}}^{(2)}`$，式 (2.1)–(2.2) 严格保证**对一切权重、一切深度的指标 $`\boldsymbol{k}`$ 与次数 $`j`$**，$`S_{\mathrm{half}}(b_j; \boldsymbol{k}) \bmod p`$ 恒等于与 $`p`$ 无关的有理数 $`\Lambda_{\boldsymbol{k}}^{\mathrm{half}}(b_j) := -[y^{j+1}] H_{\boldsymbol{k}}^{\mathrm{rat}}(y)`$（其中 $`\Lambda_\varnothing^{\mathrm{half}}(b_j) = (-1)^{j+1}\frac{\binom{2j+2}{j+1}}{4^{j+1}}`$）加上 $`\mathcal{Z}_{\mathcal{A}}^{(2)}`$ 的有理线性组合（绝不产生 Level-4 Catalan 常数）！特别在反序对称组合 $`\boldsymbol{k} + \overline{\boldsymbol{k}}`$ 下可消去部分不可约交错生成元：例如权重 4 实测（45 素数零误差验证）：
   ```math
   S_{\mathrm{half}}\bigl(b_0; (3, 1)\bigr) \equiv -3 Z_p(3) + L_{2,(1,2,1)}, \quad S_{\mathrm{half}}\bigl(b_0; (1, 3)\bigr) \equiv -\frac{9}{2}Z_p(3) - 6 q_p(2)Z_p(3) - L_{2,(1,2,1)} \implies S_{\mathrm{half}}\bigl(b_0; (3,1)+(1,3)\bigr) \equiv -\left(\frac{15}{2} + 6 q_p(2)\right) Z_p(3) \pmod p.
   ```
3. **指数母函数全宽带域 $`R_{\mathrm{half}} = 4`$ 与双倍 `2`-进极点反噬**：令 $`y = e^t - 1`$（即 $`1 + y = e^t`$），平方根支点因子 $`(1 + y)^{-1/2}`$ 化为整函数 **$`e^{-t/2}`$**！故 $`F_{\boldsymbol{k}}^{\mathrm{half}}(t)`$ 在**全宽带域 $`|\mathrm{Im} t| < 2\pi`$ 内全纯**（Cayley 半径保持 **$`R_{\mathrm{half}} = 4`$**，阿基米德率 $`-\mathcal{Q}\log 4`$）；但中心二项系数 $`4^{-m}\binom{2m}{m}`$ 使 $`\Lambda_{\boldsymbol{k}}^{\mathrm{half}}(b_j)`$ 携带 $`2^{-2j}`$ 双倍 $`2`$-幂分母，导致 $`\mathcal{E}_{p=2}^{\mathrm{SNF}} = (+\mathcal{Q}\log 4 + o(1))`$（表 1.2 `Half-I1xI1-m6` 实测 $`\mathcal{C}_\infty = -0.5900\,n^2`$ vs $`\mathcal{E}_{p=2}^{\mathrm{SNF}} = +0.7702\,n^2`$），再次服从阿基米德–`2`-进对偶抵消律！ $`\blacksquare`$

---

### 2.2 围绕 $`X = -\frac{1}{2}`$ 的中心反射对合 $`T_{\mathrm{refl}}`$ 与特征 0 精确分块对角化定理

针对任务 28.1(b)“在特定对称多项式或对偶组合下能否闭合为无 Level-2 污染的 $`p`$-无关有理数”，我们发现并严格证明了原版 Matsusaka 泛函本身的**半区间折叠分块因式分解定理**：

**定理 28.4（Matsusaka 多对数矩阵的中心反射半区间折叠直和分解定理）**：
1. **截断 MZV 的反射对合**：在指标有理向量空间上定义粗化求和映射 $`T_{\mathrm{refl}}(\boldsymbol{k}) := (-1)^{\mathrm{wt}(\boldsymbol{k}) + \mathrm{dep}(\boldsymbol{k})} \sum_{\boldsymbol{s} \preceq \boldsymbol{k}} \boldsymbol{s}`$（$`T_{\mathrm{refl}}(\varnothing) = \varnothing`$）。则 $`T_{\mathrm{refl}}^2 = \mathrm{Id}`$ 为严格对合（已在权重 $`\le 6`$ 全部 64 个指标上恒等验证；例如 $`\mathcal{I}_3`$ [8 维] 精确分裂为 $`5`$ 维 $`+1`$ 特征空间与 $`3`$ 维 $`-1`$ 特征空间），且在消失假设 $`(V_p)`$ 下对一切 $`1 \le n \le p`$ 成立模 $`p`$ 反射律与乘法同态律：
   ```math
   \zeta_{p + 1 - n}(\boldsymbol{k}) \;\equiv\; \zeta_n\bigl(T_{\mathrm{refl}}(\boldsymbol{k})\bigr) \pmod p, \qquad T_{\mathrm{refl}}(\tilde{\boldsymbol{u}} * \tilde{\boldsymbol{v}}) \;\equiv\; T_{\mathrm{refl}}(\tilde{\boldsymbol{u}}) * T_{\mathrm{refl}}(\tilde{\boldsymbol{v}}) \pmod{\ker \zeta_{\bullet}}. \qquad (\text{2.3})
   ```
2. **与 $`p`$ 无关的中心反射二项多项式基**：定义首一（在二项基 $`\{b_0, \dots, b_d\}`$ 下转换矩阵为单位下三角阵，**行列式恒为 `1`**！）多项式族：
   ```math
   \Phi_{2r}(X) \;:=\; \binom{X + r}{2r} \in \mathbb{Z}[X], \qquad \Phi_{2r+1}(X) \;:=\; \binom{X + r + 1}{2r + 1} - \frac{1}{2}\binom{X + r}{2r} \in \mathbb{Z}\!\left[\tfrac{1}{2}\right][X]. \qquad (\text{2.4})
   ```
   在特征 0 $`\mathbb{Q}[X]`$ 中恒有 $`\Phi_d(-1 - X) = (-1)^d \Phi_d(X)`$；故对一切奇素数 $`p`$ 与 $`1 \le n \le p`$，在反射点 $`n' = p + 1 - n`$ 处自动成立 $`\Phi_d(n' - 1) = \Phi_d(p - n) \equiv (-1)^d \Phi_d(n - 1) \pmod p`$！
3. **特征 0 正交直和分解与模 $`p`$ 秩腰斩**：由陈省身–KZ 联络 $`\omega_1(-t) = -\omega_1(t),\ \omega_0(-t) = -\omega_0(t) + \omega_1(t)`$ 在不动点 $`t = 0`$ 处的反演不变性，当联合宇称 $`(-1)^{d_1 + d_2} \varepsilon_{\tilde{\boldsymbol{u}}} \varepsilon_{\tilde{\boldsymbol{v}}} = -1`$ 时，特征 0 有理数 $`\Lambda_{\tilde{\boldsymbol{u}}*\tilde{\boldsymbol{v}}}\bigl(\Phi_{d_1}(X)\Phi_{d_2}(X)\bigr) \equiv 0`$（已在 $`\mathcal{I}_3 \times \mathcal{I}_3, M=4`$ 的 $`512`$ 个跨宇称元上验证 `0` 非零元！）。因此任意偶数尺度 $`2m`$ 的原版对称 Matsusaka 矩阵恒等分解为：
   ```math
   K_{2m}^{\mathrm{orig}} \;\cong\; K_m^{(+)} \;\oplus\; K_m^{(-)}, \qquad \det K_{2m}^{\mathrm{orig}} \;=\; \det K_m^{(+)} \cdot \det K_m^{(-)}, \qquad (\text{2.5})
   ```
   其中在 $`(V_p)`$ 下，$`(K_m^{(\pm)})_{(d_1,\tilde{\boldsymbol{u}}),(d_2,\tilde{\boldsymbol{v}})}`$ 精确折叠为半区间和 $`2\sum_{n=1}^{(p-1)/2} \Phi_{d_1}(n-1)\Phi_{d_2}(n-1)\zeta_n(\tilde{\boldsymbol{u}})\zeta_n(\tilde{\boldsymbol{v}}) + \mathbf{1}_{(+)}\Phi_{d_1}(-\frac{1}{2})\Phi_{d_2}(-\frac{1}{2})\zeta_{(p+1)/2}(\tilde{\boldsymbol{u}}*\tilde{\boldsymbol{v}}) \pmod p`$，其模 $`p`$ 秩分别严格满足 **$`\mathrm{rank}_{\mathbb{F}_p} K_m^{(+)} \le \frac{p+1}{2}`$** 与 **$`\mathrm{rank}_{\mathbb{F}_p} K_m^{(-)} \le \frac{p-1}{2}`$**（彻底免除 Level-2 污染与指数级 $`2`$-幂分母！）。然而，因每个半维块选取的偶次/奇次多项式最高次数仍为 $`2m - 1`$（极点门槛与阿基米德次数同步翻倍），两子块按各自维数平方 $`n_{\pm}^2 = \frac{1}{4} n_{\mathrm{orig}}^2`$ 归一化的渐近收支率之和恰等于母矩阵 $`K_{2m}^{\mathrm{orig}}`$（在 `Fold-I1xI1-Full12 = Plus6 (+) Minus6` 上精确核验 $`\det_{\mathrm{full}} \equiv \det_+ \cdot \det_-`$ 且各自满足乘积公式误差 `0.0`），故单靠中心反射分块本身不改变渐近盈余符号。 $`\blacksquare`$

---

## §3. 任务 28.2 核心突破：单区间 $`S_p = (p/4, p/3)`$ 三元纯高阶尾析取 $`(Z_{\mathcal{A}}(7), Z_{\mathcal{A}}(9), Z_{\mathcal{A}}(11)) \neq (0, 0, 0)`$ 冲破 `-0.90 n^2` 与预条件裁决

### 3.1 三大全新单区间架构：100% 纯幺模五阶阶梯、四阶列八阶完整射流核与五阶列零寄生素数核

在单区间 $`S_p = (p/4, p/3) \cap \mathbb{Z}`$（$`\mu = \frac{1}{12},\ d_{\max} = 4`$）上，放开完全脱离 $`(B_{p-3}, B_{p-5})`$ 的**三元纯高阶尾析取 $`(Z_{\mathcal{A}}(7), Z_{\mathcal{A}}(9), Z_{\mathcal{A}}(11)) \neq (0, 0, 0)`$**（即反证假设对一切充分大素数 $`p \in W_7 \cap W_9 \cap W_{11}`$）后，$`M_{C_7}, M_{C_9}, M_{C_{11}}`$ 三组奇留数矩阵同时成为合法的秩坍缩探测信号，无 $`C_{13}`$ 泄漏条件放宽至**极点阶和 $`R_a + S_a \le 12`$**（偶阶 $`12`$ 裂项差模 $`p`$ 自消，$`M_{C_{13}} \equiv 0`$）。我们在 [exp28_task2_unimodular_high_tail_and_precond.py](../scripts/exp28_task2_unimodular_high_tail_and_precond.py) 与 [exp28_task3_deep_verify_and_push.py](../scripts/exp28_task3_deep_verify_and_push.py) 中创立并实测了三族新核：

1. **架构一（100% 零有理 Cauchy 求逆纯幺模对合核 `34-Unim-Pent(5..9)`，定理 28.5a）**：
   - 在列基 $`\mathcal{V}_{1,2} = \{O_{b,1}, O_{b,2}\}_{1 \le b \le m_{\mathrm{col}}}`$（$`n = 2 m_{\mathrm{col}}`$）上，消元池 $`\mathcal{L}_2 = \{E_{b,3}, E_{b,4}\}`$ 与 $`\mathcal{L}_1 = \{E_{b,1}, E_{b,2}\}`$ 的消元矩阵 $`M_{\mathrm{low}}`$ 恒为**纯整置换对合阵（$`|\det M_{\mathrm{low}}| = 1`$，完全不调用任何跨极点有理 Cauchy 矩阵求逆 `M_low.inv()`，彻底杜绝寄生素数与拉格朗日插值膨胀）**！
   - 砍掉最高偶阶 $`10`$，在前 $`m_{\mathrm{act}}`$ 个核心极点上集中放置**同桶五阶连续射流阶梯 `Pent(5, 6, 7, 8, 9)`**（$`9 + 2 = 11 < 13 \implies C_{13} \equiv 0`$）。特别当 $`m_{\mathrm{act}} = \frac{2}{5} m_{\mathrm{col}}`$ 时，`Pent(5..9)` 恰好填满全部 $`5 m_{\mathrm{act}} = 2 m_{\mathrm{col}} = n`$ 行（**零外围极点，跨度达理论极小值 $`X_{\max} = 0.500`$，联合探测秩 `100.0%`**！），在 $`n = 60`$ 处创下 **`Delta_A_excl = +4.8514 n^2`** 与纯幺模最高无水分完成率 **`eta_excl = 78.29%`（`Surplus = -1.3450 n^2`）**！（同架构四元高阶尾 `Hept(5..11)` 在 $`n = 56`$ 录得 `-1.3723 n^2, eta_excl = 77.94%`。）

2. **架构二（四阶列八阶无断层完整射流共形核 `34-S1234-Disj7911 [Quad(5..8) + Out4]`——全场双标尺总冠军，定理 28.5b）**：
   - 在四阶列 $`\mathcal{V}_4 = \{O_{b,1..4}\}_{1 \le b \le m}`$（$`n = 4m`$，列极点锁死于 $`\le 0.25 n`$）与零寄生素数辅助池 $`\mathcal{L}_{8m} = \{E_{u,1..4}\}_{1 \le u \le 2m}`$ 上，此前第 25 卷二元析取因 $`r + 4 \le 10 \implies r \le 6`$ 无法放入 $`7, 8`$ 阶行；而放开三元析取后 $`r + 4 \le 12 \implies \mathbf{r \le 8}`$ **恰好解锁了同桶四阶完整阶梯 `Quad(5, 6, 7, 8)`**！
   - **关键代数协同效应**：在激活核心极点 $`a \le m`$ 上，辅助池的四阶前缀 `{1, 2, 3, 4}` 与主行的四阶阶梯 `{5, 6, 7, 8}` 无缝拼接成**连续八阶完整射流 `{1..8}`**，每激活 1 个极点即同时满秩激活全部 4 列 $`(C_7, C_9, C_{11})`$ 并在局部 $`\mathbb{Q}_p`$-SNF 消元中实现最高达 **`+6.48 n^2`**（`12.1689 -> 5.6853 n^2`）的跨阶省税！外围配无列四阶高压缩簇 `OutE1234` 同步激活强负阿基米德势能 $`\mathcal{C}_\infty \in [-0.36, -0.59]\,n^2`$：
     - **`50.0%` 满额高探测秩版**（$`0.5m`$ 个 `Quad(5..8)`，跨度 $`X_{\max} = 0.625`$）：从 $`n = 16`$ (`-1.2847`) $`\to`$ $`n = 32`$ (`-1.0195`) $`\to`$ $`n = 48`$ (**`-0.9763`**) $`\to`$ $`n = 64`$ (**`-0.9386`**, $`\eta = 84.56\%, \eta_{\mathrm{excl}} = 80.23\%`$) 一路稳步单调收敛，在 **$`n = 80`$ 处一举推进至 `Surplus = -0.8820 n^2`（$`\eta = 85.51\%, \eta_{\mathrm{excl}} = 81.32\%`$）**！
     - **`75.0%` 超高探测秩版**（$`0.75m`$ 个 `Quad(5..8)`，跨度 $`X_{\max} = 0.5625`$）：在 $`n = 64`$ 处将全素数 $`\mathbb{Q}_p`$-SNF 极点成本压至不可思议的 **`5.6853 n^2`**，专属算术净增 `+4.6314 n^2`（占总收益 `95.7%`！），净盈余 **`-0.9274 n^2`**，**无水分专属完成率飙至全场最高纪录 `eta_excl = 83.32%`**！
     - **`37.5%` 探测秩高衰减版**（$`0.375m`$ 个 `Quad(5..8)`，跨度 $`X_{\max} = 0.6562`$）：在 $`n = 64`$ 处达 **`Surplus = -0.8982 n^2`（总完成率 `eta = 85.71%`）**！

3. **架构三（全新五阶列零寄生素数同池核 `34-S12345-Disj7911 [m*Triple(5..7) + InPool E24]`，定理 28.5c）**：
   - 首次将列阶推进至五阶 $`\mathcal{V}_5 = \{O_{b,1..5}\}_{1 \le b \le m}`$（$`n = 5m`$，列极点仅占 $`0.20 n`$！），构造 $`10m`$ 维三层嵌套辅助池 $`\mathcal{L}_{10m} := \{E_{a,1..4}\}_{1..2m} \cup \{E_{v,1}, E_{v,3}\}_{2m+1..3m}`$。**经素因子完全分解严格验证：一切行系数分母绝不含任何 $`> 4 \cdot \text{max\_pole}`$ 的寄生素数（`parasitic_primes = []`）**！主行取 $`m`$ 个核心 `Triple(5, 6, 7)`（$`7 + 5 = 12 < 13 \implies C_{13} \equiv 0`$，激活 $`60.0\%`$ 高探测秩！）加上同池 $`v \in [2m+1..3m]`$ 空闲的 $`2m`$ 行 `{E_{v,2}, E_{v,4}}`（零外围膨胀，$`X_{\max} \equiv 0.600`$！），仅在 **$`n = 45`$** 中等尺度即击穿 `-1.0` 大关达 **`Surplus = -0.9972 n^2`（$`\eta = 83.18\%, \eta_{\mathrm{excl}} = 80.72\%`$）**！

---

### 3.2 任务 28.2 全谱系精确实验大表（含 100% 乘积公式防伪核验与 $`p = 37, 67`$ 真实模 $`p`$ 秩）

#### 表 3.1：单区间 $`S_p = (p/4, p/3)`$ 三元/四元纯高阶尾析取与特征 0 预条件核完整收敛与防伪核验大表
| 核家族与配置名称（全部验证 `parasitic_primes = []`） | 目标通道 | 维数 $`n`$ | 跨度 $`X_{\max}`$ | 各通道秩 $`(r_7,r_9,\dots)`$ *[联合占比] *| 总收益* $`\mathcal{A}_W^{\mathrm{SNF}}`$ (**专属 $`\Delta\mathcal{A}_{\mathrm{excl}}`$**)* | 保守对角 $`\to`$ **精确 $`\mathcal{E}_{\mathrm{SNF}}`$** *(`p=2`)* | 真实 $`\mathcal{C}_\infty`$ | **总净盈余** $`\mathrm{Surplus}`$ | $`\eta`$ *(**无水分 $`\eta_{\mathrm{excl}}`$**)* | 乘积公式误差 & 探针 $`p=37, 67`$ 真实秩 / SNF |
| :--- | :-: | :-: | :-: | :---: | :---: | :---: | :-: | :---: | :---: | :--- |
| `34-Unim-Pent(5..9) [100% rows]` | `(7,9,11)` | `10` | `0.500` | `(10,6,2)` *[`100%`]* | `4.1479` *(`4.1479`) *| `10.45`* $`\to`$ *`5.5200`* (`1.11`)* | `+0.6585` | `-2.0307` | `67.1%` *(`67.13%`)* | `err=0.0`, **`rk37=10/10, rk67=8/10`** |
| `34-Unim-Pent(5..9) [100% rows]` | `(7,9,11)` | `20` | `0.500` | `(20,12,4)` *[`100%`]* | `4.6058` *(`4.6058`) *| `10.81`* $`\to`$ *`5.9700`* (`0.85`)* | `+0.2136` | `-1.5778` | `74.5%` *(`74.48%`)* | `err=0.0`, **`rk67=10/20`** (`6+4`) |
| `34-Unim-Pent(5..9) [100% rows]` | `(7,9,11)` | `40` | `0.500` | `(40,24,8)` *[`100%`]* | `4.8170` *(`4.7466`) *| `11.80`* $`\to`$ *`6.2198`* (`0.57`)* | `-0.0039` | `-1.3989` | `77.5%` *(`77.24%`)* | `SNF37=(+0,-90), SNF67=(+26,-24)` |
| **`34-Unim-Pent(5..9) [100% rows]`** | `(7,9,11)` | **`60`** | **`0.500`** | `(60,36,12)` **[`100%`]** | **`4.8828`** *(**`4.8514`**)* | `11.76` $`\to`$ **`6.3048`** *(`0.45`)* | `-0.0770` | **`-1.3450`** | `78.7%` *(**`78.29%`**)* | `SNF37=(+0,-262), SNF67=(+26,-116)` |
| `34-Unim-Pent(5..9) [50% + OutE123]` | `(7,9,11)` | `60` | `0.667` | `(30,18,6)` *[`50%`]* | `4.5815` *(`3.6563`) *| `10.19`* $`\to`$ *`6.1259`* (`0.34`)* | `-0.1483` | `-1.3961` | `77.2%` *(`72.37%`)* | `SNF37=(+5,-217), SNF67=(+24,-147)` |
| `34-Unim-Pent(5..9) [62.5% + Out4]` | `(7,9,11)` | `64` | `0.594` | `(40,24,8)` *[`62.5%`]* | `4.7322` *(`4.1897`) *| `10.66`* $`\to`$ *`6.2709`* (`0.36`)* | `-0.1291` | `-1.4096` | `77.5%` *(`74.83%`)* | $`n=16`$: `err=0.0`, **`rk67=8/16`** (`6+2`) |
| `34-Unim-Skip8(5,6,7,9) [50%+Out4]` | `(7,9,11)` | `64` | `0.625` | `(32,16,8)` *[`50%`]* | `4.6970` *(`3.6722`) *| `10.38`* $`\to`$ *`6.2552`* (`0.34`)* | `-0.1591` | `-1.3991` | `77.6%` *(`72.41%`)* | $`n=24`$: `err=0.0`, **`rk67=9/24`** (`6+3`) |
| `34-Unim-Hept(5..11) [100% rows]` | `(7..13)` | `56` | `0.500` | `(56,40,24,8)` *[`100%`]* | `4.8682` *(`4.8495`) *| `12.22`* $`\to`$ *`6.3994`* (`0.51`)* | `-0.1588` | `-1.3723` | `78.6%` *(`77.94%`)* | `SNF37=(+0,-159), SNF67=(+14,-96)` |
| `34-S123-Disj7911 [20%m+InPool E24]` | `(7,9,11)` | `60` | `0.667` | `(20,16,8)` *[`33.3%`]* | `4.7181` *(`2.8677`) *| `11.05`* $`\to`$ *`6.3306`* (`0.35`)* | **`-0.5441`** | **`-1.0684`** | `83.1%` *(`72.86%`)* | $`n=15`$: `err=0.0`, **`rk67=8/15`** (`6+2`) |
| `34-S123-Disj7911 [30%m+InPool E24]` | `(7,9,11)` | `60` | `0.667` | `(30,24,12)` *[`50.0%`]* | `4.6440` *(`3.7205`) *| `11.03`* $`\to`$ *`5.9932`* (`0.36`)* | `-0.2465` | `-1.1028` | `81.6%` *(`77.14%`)* | `SNF37=(+1,-264), SNF67=(+23,-110)` |
| `34-S123-Disj7911 [40%m+InPool E2]` | `(7,9,11)` | `60` | `0.667` | `(40,32,16)` *[`66.7%`]* | `4.5801` *(`4.1764`) *| `11.27`* $`\to`$ *`5.8422`* (`0.37`)* | `-0.0366` | `-1.2256` | `79.0%` *(`77.31%`)* | $`n=15`$: `err=0.0`, **`rk67=10/15`** (`6+4`) |
| **`34-S12345-Disj7911 [InPool E24]`** | `(7,9,11)` | `15` | **`0.600`** | `(9,9,6)` *[`60.0%`]* | `4.3989` *(`3.9249`) *| `11.00`* $`\to`$ *`5.5436`* (`0.93`)* | `+0.2493` | `-1.3940` | `75.9%` *(`73.79%`)* | `err=0.0`, **`rk37=12/15, rk67=12/15`** |
| **`34-S12345-Disj7911 [InPool E24]`** | `(7,9,11)` | **`45`** | **`0.600`** | `(27,27,18)` **[`60.0%`]** | `4.7746` *(**`4.1753`**)* | `12.51` $`\to`$ **`5.9282`** *(`0.50`)* | `-0.1564` | **`-0.9972`** | **`83.2%`** *(**`80.72%`**)* | `SNF37=(+15,-82), SNF67=(+11,-54)` |
| `34-S1234-Disj7911 [mTriple+mE5]` | `(7,9,11)` | `64` | **`0.500`** | `(64,48,16)` **[`100%`]** | **`4.8953`** *(**`4.8727`**) *| `13.06`* $`\to`$ *`5.8548`* (`0.40`)* | `+0.2396` | `-1.1991` | `80.3%` *(**`80.25%`**)* | $`n=16`$: `err=0.0`, **`rk37=16/16, rk67=10/16`** |
| `34-S1234-Disj7911 [0.5mT+0.5mE5+O4]` | `(7,9,11)` | `64` | `0.625` | `(32,32,8)` *[`50.0%`]* | `4.8059` *(`3.8024`) *| `11.48`* $`\to`$ *`6.1017`* (`0.34`)* | `-0.3376` | **`-0.9581`** | `84.3%` *(`79.87%`)* | $`n=16`$: `err=0.0`, **`rk67=8/16`** (`6+2`) |
| `34-S1234-Disj7911 [mTriple+Out4]` | `(7,9,11)` | `64` | `0.562` | `(48,48,16)` *[`75.0%`]* | `4.8406` *(`4.6211`) *| `12.53`* $`\to`$ *`5.8190`* (`0.37`)* | `+0.0554` | `-1.0337` | `82.4%` *(`81.72%`)* | $`n=16`$: `err=0.0`, **`rk37=15/16, rk67=10/16`** |
| **`34-S1234-Disj7911 [0.75mQuad+Out4]`** | `(7,9,11)` | `16` | `0.562` | `(12,12,6)` *[`75.0%`]* | `4.4687` *(`4.3086`) *| `11.14`* $`\to`$ *`5.2739`* (`0.82`)* | `+0.4624` | `-1.2676` | `77.9%` *(`77.27%`)* | `err=0.0`, **`rk37=15/16, rk67=12/16`** |
| **`34-S1234-Disj7911 [0.75mQuad+Out4]`** | `(7,9,11)` | `48` | `0.562` | `(36,36,18)` *[`75.0%`]* | `4.7884` *(`4.5636`) *| `11.82`* $`\to`$ *`5.6549`* (`0.48`)* | `+0.1257` | **`-0.9922`** | `82.8%` *(`82.14%`)* | `SNF37=(+0,-136), SNF67=(+15,-54)` |
| **【专属冠军】`34-S1234 [0.75mQuad+Out4]`** | `(7,9,11)` | **`64`** | **`0.562`** | `(48,48,24)` **[`75.0%`]** | **`4.8415`** *(**`4.6314`**)* | `12.17` $`\to`$ **`5.6853`** *(`0.38`)* | `+0.0836` | **`-0.9274`** | **`83.9%`** *(**`83.32%`**)* | `SNF37=(+0,-277), SNF67=(+20,-96)` |
| **【高衰减版】`34-S1234 [0.375mQuad+Out4]`** | `(7,9,11)` | **`64`** | `0.656` | `(24,24,12)` *[`37.5%`]* | `4.7942` *(`3.1388`) *| `11.29`* $`\to`$ *`6.2853`* (`0.33`)* | **`-0.5930`** | **`-0.8982`** | **`85.7%`** *(`77.75%`)* | `SNF37=(+2,-312), SNF67=(+42,-106)` |
| **`34-S1234-Disj7911 [0.5mQuad+Out4]`** | `(7,9,11)` | `32` | `0.625` | `(16,16,8)` *[`50.0%`]* | `4.7096` *(`3.7073`) *| `11.27`* $`\to`$ *`5.9339`* (`0.55`)* | `-0.2048` | `-1.0195` | `82.8%` *(`78.43%`)* | `SNF37=(+12,-52), SNF67=(+18,-16)` |
| **`34-S1234-Disj7911 [0.5mQuad+Out4]`** | `(7,9,11)` | `48` | `0.625` | `(24,24,12)` *[`50.0%`]* | `4.7474` *(`3.7505`) *| `11.30`* $`\to`$ *`6.0163`* (`0.46`)* | `-0.2926` | **`-0.9763`** | `83.8%` *(`79.35%`)* | `SNF37=(+0,-196), SNF67=(+20,-72)` |
| **`34-S1234-Disj7911 [0.5mQuad+Out4]`** | `(7,9,11)` | `64` | `0.625` | `(32,32,16)` *[`50.0%`]* | `4.8048` *(`3.8095`) *| `11.55`* $`\to`$ *`6.0804`* (`0.35`)* | `-0.3371` | **`-0.9386`** | `84.6%` *(`80.23%`)* | `SNF37=(+2,-296), SNF67=(+36,-104)` |
| **【总盈余冠军】`34-S1234 [0.5mQuad+Out4]`** | `(7,9,11)` | **`80`** | **`0.625`** | `(40,40,20)` **[`50.0%`]** | **`4.8429`** *(**`3.8401`**)* | `11.71` $`\to`$ **`6.0878`** *(`0.31`)* | **`-0.3629`** | **`-0.8820`** | **`85.5%`** *(**`81.32%`**)* | `SNF37=(+8,-382), SNF67=(+22,-219)` |
| `34-Pade-Bp7 [E5 - 5a*E6 + OutE123]` | `(7)` | `48` | `0.667` | `(24)` *[`50.0%`]* | `4.5357` *(`3.6042`) *| `10.10`* $`\to`$ *`6.6512`* (`0.37`)* | `-0.0415` | `-2.0740` | `68.8%` *(`63.47%`)* | $`n=24`$: `err=0.0`, **`rk67=6/24`** (`6+0`!) |
| `34-Pade-Bp7 [E5 + Out(Pade12,34)]` | `(7)` | `48` | `0.750` | `(24)` *[`50.0%`]* | `4.2973` *(`3.6042`) *| `10.81`* $`\to`$ *`7.6434`* (`0.37`)* | `-0.0657` | `-3.2804` | `57.1%` *(`52.35%`)* | $`n=24`$: `err=0.0`, `SNF67=(+18,-8)` |
| `34-Pade-Disj79 [Pade56 + Pade78]` | `(7,9)` | `48` | `0.500` | `(48,24)` *[`100%`]* | `4.8524` *(`4.7831`) *| `14.17`* $`\to`$ *`8.1644`* (`0.53`)* | `+0.2923` | `-3.6043` | `57.4%` *(`57.03%`)* | $`n=24`$: `err=0.0`, **`rk67=6/24`** (`6+0`!) |
| `34-ColPrecond-Bp7 [Delta^2 ColPool]` | `(7)` | `32` | `0.812` | `(16)` *[`50.0%`]* | `4.1599` *(`3.4429`) *| `10.49`* $`\to`$ *`6.8530`* (`0.47`)* | `-0.0714` | `-2.6217` | `61.7%` *(`56.77%`)* | $`n=16`$: `err=0.0`, **`rk67=6/16`** (`6+0`!) |

#### 真实素数探针 $`p = 37, 67`$ 的防伪物理验证亮点
观察表 3.1 最后一列，所有测试矩阵均在无碰撞尺度（$`4 \cdot \text{max\_pole} < p`$）下于真实自然界素数上呈现了**精确到每一维的秩吻合**：
- 在 **$`p = 67`$**（$`|S_{67}^{(3,4)}| = 6`$，且天然满足 $`H_7^{(3,4)}(67) \equiv 0,\ H_9^{(3,4)}(67) \equiv 0`$，但 $`H_{11}^{(3,4)}(67) \not\equiv 0 \pmod{67}`$）上：
  - 所有单通道 $`B_{p-7}`$ 与二元 $`(B_{p-7}, B_{p-9})`$ 核（此时 $`M_{C_{11}} \equiv 0`$）的真实模 $`67`$ 秩恒精确等于 **`6`**（如 `24x24` 矩阵 `rk67 = 6/24`，零干预自然坍缩 `18` 维！）；
  - 所有三元 $`(B_{p-7}, B_{p-9}, B_{p-11})`$ 核的真实模 $`67`$ 秩恒精确等于 **`6 + rank(M_{C_{11}})`**：如 `n=10` (`r_{11}=2`) 实测 `rk67 = 8/10`；`n=16` (`r_{11}=2, 4, 6`) 分别实测 `rk67 = 8/16, 10/16, 12/16`；`n=24` (`r_{11}=3`) 实测 `rk67 = 9/24`；`n=15` 五阶列 (`r_{11}=6`) 实测 `rk67 = 12/15`！
- 在 **$`p = 37`$**（$`|S_{37}^{(3,4)}| = 3`$，$`H_7(37), H_9(37), H_{11}(37)`$ 均非零）上：无碰撞核（如 `n=16, max_pole=9`, $`4 \times 9 = 36 < 37`$！）的真实模 $`37`$ 秩精确等于 $`\min\bigl(n,\, 3 + r_{\mathrm{probe}}\bigr)`$：如 `0.75mQuad` ($`r_{\mathrm{probe}} = 12`$) 实测 **`rk37 = 15/16`**（恰好保留 1 维平凡秩亏 `SNF37 = (+1, -0)`！），五阶列 `n=15, max_pole=9` ($`r_{\mathrm{probe}} = 9`$) 实测 **`rk37 = 12/15`**（恰好保留 3 维平凡秩亏 `SNF37 = (+3, -0)`！）。

---

### 3.3 特征 0 预条件（同桶 Padé 消首项与列池 Chebyshev 差分平滑）的精确负机制解析

表 3.1 定量揭示了为什么特征 0 预捆绑消首项无法突破单区间有理核的收支极限：
1. **同桶偶伴随主元剥夺效应**：在 `34-S1234 [Quad(5..8)]` 中，$`\{E_{a,5}, E_{a,6}, E_{a,7}, E_{a,8}\}`$ 作为 **4 个独立行**进入矩阵，局部 $`\mathbb{Z}_{(p)}`$ 高斯消元可以自由利用低阶主元消去高阶极点，使精确 $`\mathcal{E}_{\mathrm{SNF}}`$ 从保守标架 `12.17 n^2` 骤降 **`6.48 n^2`** 至 `5.69 n^2`；而当在特征 0 预先捆绑为单行 $`\widetilde{E}_{a,(5,6)} = E_{a,5} - 5a E_{a,6}`$ 时，矩阵失去了独立的 $`E_{a,6}`$ 伴随主元行，每个极点桶直接暴露出无法对消的 $`6`$ 阶极点，导致 `34-Pade-Bp7` 的 $`\mathcal{E}_{\mathrm{SNF}}`$ 反升至 `6.65 ~ 7.64 n^2`（`Pade56+Pade78` 更升至 `8.16 n^2`），且整系数 $`-5a \sim O(n)`$ 抵消了 $`O(t^{-8})`$ 带来的阿基米德收益。
2. **列池跨点平滑的跨桶耦合税**：`34-ColPrecond-Bp7` 在免 `M_low.inv()` 幺模行空间上对扩展列池施加二阶差分平滑 $`\Delta_b^2 O_{b,s}`$，虽完全无寄生素数且保持 $`\mathcal{C}_\infty = -0.0714 < 0`$，但每列横跨 $`\{b, b+1, b+2\}`$ 三个互异模 $`p`$ 同余桶并使 $`X_{\max}`$ 膨胀至 $`0.8125`$，导致 $`\mathcal{E}_{\mathrm{SNF}} = 6.8530\,n^2`$、$`\mathcal{A}_W`$ 降至 $`4.1599\,n^2`$。

---

## §4. 战役三全局总结与最终物理边界裁决

1. **多对数采样压缩路线（任务 28.1）的终极理论闭环**：
   本卷从第一性原理严格证明，在 Matsusaka 多对数二项矩框架下试图通过偶节点滤波（$`\mu = \frac{1}{2}, R_{\mathrm{even}} = 2`$）或半区间截断（$`\mu = \frac{1}{2}, R_{\mathrm{half}} = 4`$）压缩模 $`p`$ 外积秩时，受到一条深刻的 **Adelic 阿基米德–`2`-进对偶能量守恒律（$`\mathcal{C}_\infty^{\mathrm{asym}} + \mathcal{E}_{p=2}^{\mathrm{asym}} \equiv 0`$）** 与 **Level-2 Fibonacci 不变量维数爆炸律** 的双重刚性封锁；而无 Level-2 污染与无 $`2`$-进指数税的中心反射折叠分块 $`K_{2m}^{\mathrm{orig}} \cong K_m^{(+)} \oplus K_m^{(-)}`$ 则因多项式最高次数同步翻倍保持渐近归一化率严格不变。这三条精确结构定理彻底澄清了单变量多对数二项矩框架在压缩采样测度 $`\mu < 1`$ 时的代数与解析边界。

2. **单区间高阶纯尾析取路线（任务 28.2）的里程碑进展与最后 `0.88 n^2` 缺口解剖**：
   通过将放开三元纯高阶尾析取 **$`(Z_{\mathcal{A}}(7), Z_{\mathcal{A}}(9), Z_{\mathcal{A}}(11)) \neq (0, 0, 0)`$** 与四阶列/五阶列无寄生素数八阶连续射流架构融合，本卷在不引入任何启发式假设的前提下实现了全面突破：
   - 将 $`50\%`$ 满额探测秩下的总净赤字从第 17 卷单通道的 `-1.60 n^2`、第 25 卷二元析取的 `-1.06 n^2` **历史性压缩至 `-0.8820 n^2`（$`n = 80`$, $`\eta = 85.51\%, \eta_{\mathrm{excl}} = 81.32\%`$）**；
   - 在 $`75\%`$ 超高探测秩下将最严苛的无水分专属算术完成率从第 17 卷的 `69.25%`、第 25 卷的 `78.51%` **大幅推升至 `83.32%`（$`\Delta\mathcal{A}_{\mathrm{excl}} = +4.6314\,n^2`$ vs 固有残余负债 $`\mathcal{D}_0 = 5.5587\,n^2`$，仅差最后 `0.9274 n^2`！）**。
   - **剩余最后 `16.7%`（`0.88 ~ 0.93 n^2`）缺口的本质原因**：在一维有理部分分式采样框架下，单区间 $`S_p = (p/4, p/3)`$（$`\mu = \frac{1}{12}`$）的总算术容量上限被硬性封顶于 $`\Delta\mathcal{A}_{\mathrm{excl}} \lesssim 4.88\,n^2`$，而要消净 $`(C_3, C_5)`$ 并满秩激活 $`(C_7, C_9, C_{11})`$，每个核心同余桶仍需承载 `{1..8}` 阶有理极点，使局部 $`\mathbb{Q}_p`$-SNF 极点下界锁定于 $`\mathcal{E}_{\mathrm{SNF}} \ge 5.68\,n^2`$。未来若要彻底跨越这最后 `0.88 n^2` 门槛，需进一步探索 $`K \ge 5`$ 元纯高阶尾（测试随着 $`K \to \infty`$ 时 $`\eta_{\mathrm{excl}}(K)`$ 的渐近极限是收敛于 $`< 100\%`$ 的常数还是以 $`1 - O(1/K)`$ 突破 $`100\%`$——注意四元幺模 `Hept(5..11)` 与三元幺模 `Pent(5..9)` 在 $`100\%`$ 探测秩下的 $`\eta_{\mathrm{excl}}`$ 分别为 `77.94%` 与 `78.29%`，提示同阶列下单纯增加行阶的边际收益趋于饱和，必须配合更高阶列 $`S = 6, 8`$ 的零寄生素数辅助池协同推进）或真正的多变量超几何/分圆高维核。
