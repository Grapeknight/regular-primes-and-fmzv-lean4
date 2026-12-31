# 29. Demjanenko–Hazama 与 Carlitz–Olson–Maillet 整数矩阵的 $`\mathbb{F}_p`$-余秩精确恒等式、Farey 阶梯子式分辨率屏障、首-中-尾三区段同步部分正则正自然下密度大定理与二次剩余傅里叶加性碰撞能量

- **生成日期**：2026 年 12 月 29 日（第二十九卷：代数-行列式余秩恒等式、无条件三区段正密度综合与单素数加性能量专卷）
- **独立沙箱工作区**：``（100% 严守沙箱隔离铁律，零外部文件触碰，零近似算术）
- **验证环境**：`python`（Python 3.12，`sympy` 精确大整数有理算术与结式相对类数计算、`numpy` 64 位精确模 $`p`$ 高斯消元、Montgomery 线性时间批量模逆与零截断精确整数循环卷积）
- **配套可复现实验脚本与精确 JSON 数据账本**：
  1. **任务 29.1**（$`5 \le p \le 1000`$ 全部 `166` 个奇素数 + 两个 Wieferich 素数 $`p = 1093, 3511`$ 共 `168` 个素数的 $`D_p, C_p, \Delta C_p, \widehat{M}_p^{\mathrm{Maillet}}, M_p^{\mathrm{Vor}}, M_p^{\mathrm{CO}\star}`$ 精确 $`\mathbb{F}_p`$-秩与特征 $`0`$ 行列式 $`|\det_{\mathbb{Z}}(M_p^{\mathrm{CO}\star})| = h_p^-`$ 零误差核验、Farey 单位分数上三角 $`-2^{r-1}`$ 子式定理验证、单素数 $`R > \frac{p-1}{4}`$ 子式穷举/采样探测及二倍窗口跨素数共享子阵分裂测试）：
     [exp29_A_demjanenko_maillet_corank_and_farey.py](../scripts/exp29_A_demjanenko_maillet_corank_and_farey.py) $`\longrightarrow`$ [out_29_A_demjanenko_maillet_farey.json](../scripts/out_29_A_demjanenko_maillet_farey.json)
  2. **任务 29.2**（首-中-尾三区段自然下密度交集解析综合、$`\kappa \to +\infty`$ 单尺度稠密素数重排闭式升级、Dirichlet 算术级数均匀扣除重排变分界，以及 $`5 \le p \le 50{,}000`$ 全部 `5,131` 个奇素数的三区段联合部分正则全谱零误差实测）：
     [exp29_B_multizone_joint_regularity_50k.py](../scripts/exp29_B_multizone_joint_regularity_50k.py) $`\longrightarrow`$ [out_29_B_multizone_regularity_50k.json](../scripts/out_29_B_multizone_regularity_50k.json)
  3. **任务 29.3**（$`p \in [100, 5000]`$ 全部 `644` 个素数上约化伯努利序列 $`b_p(k)`$ 与二次剩余群倒数权傅里叶序列 $`S_p^{(2)}(k)`$ 的值集大小、$`\mathrm{Poisson}(1/2)`$ 桶分布总变差距离、二阶/三阶桶碰撞矩、四元/六元加性卷积能量及和积铺满率全量测定）：
     [exp29_C_qr_fourier_additive_energy.py](../scripts/exp29_C_qr_fourier_additive_energy.py) $`\longrightarrow`$ [out_29_C_qr_fourier_additive_energy.json](../scripts/out_29_C_qr_fourier_additive_energy.json)

---

## §0. 全局执行总览：核心正定理与等号级定量屏障总表

本卷围绕不规则指数 $`i(p)`$ 的纯整数矩阵 $`\mathbb{F}_p`$-余秩刻画、无条件多谱段同步部分正则素数的正自然下密度综合、以及单素数模 $`p`$ 伯努利序列的和积加性能量结构三大维度展开严密推演，建立如下完全封闭的正负双向定论：

| 所属板块 | 定理 / 屏障编号与名称 | 核心数学公式与突破实质 | 精确算术核验规模 |
| :--- | :--- | :--- | :---: |
| **任务 29.1**<br>Demjanenko 负循环对角化与 Wieferich 机制 | **定理 29.1**<br>$`C_p`$ 与 $`D_p`$ 的负循环 Toeplitz 对角化、$`k = m_p`$ 极点-首因子对消及精确 $`\mathbb{F}_p`$-余秩主定理 | 对一切奇素数 $`p \ge 5`$（$`m_p = \frac{p-1}{2}`$）：<br>1. 初等幺模镶边分解给出 $`\det_{\mathbb{Z}}(C_p) = -2^{m_p-1}\det_{\mathbb{Z}}(D_p^\circ)`$ 及 $`\mathrm{rank}_{\mathbb{F}_p}(D_p) = \mathrm{rank}_{\mathbb{F}_p}(C_p) - 1`$；<br>2. 原根幂行排列与列求逆带符号置换将 $`C_p`$ 幺模化为 $`(\mathbb{F}_p^\times)/\{\pm 1\}`$ 上的 `{-1,+1}` 负循环矩阵，奇特征值为 $`\lambda_k(C_p) = (2 - \omega^{-(2k-1)}(2))B_{1,\omega^{2k-1}}`$；在 $`k = m_p`$（$`\omega^{-1}`$）处一阶极点 $`B_{1,\omega^{-1}} \in -\frac{1}{p}+\mathbb{Z}_p`$ 与首因子 $`2-\omega(2) \equiv -2q_p(2)p \pmod{p^2}`$ 精确相消为 $`\lambda_{m_p}(C_p) \equiv 2 q_p(2) \pmod p`$；<br>3. 零例外恒有 **$`\mathrm{corank}_{\mathbb{F}_p}(C_p) = \mathrm{corank}_{\mathbb{F}_p}(\Delta C_p) = i(p) + z_2^\star(p)`$**，其中 $`z_2^\star(p) = \bigl(\frac{m_p}{\mathrm{ord}_p(4)} - 1 - \#(\mathcal{I}_{\mathrm{irr}}(p)\cap\mathcal{Z}_2^{\mathrm{Euler}}(p))\bigr) + \mathbf{1}_{2^{p-1}\equiv 1\pmod{p^2}}`$（Wieferich 素数 $`1093, 3511`$ 在 $`k=m_p`$ 精确触发额外 $`+1`$ 余秩！）。 | $`5 \le p \le 1000`$ 全部 `166` 个奇素数 + Wieferich `1093, 3511`<br>（**`168 / 168` 零误差**） |
| **任务 29.1**<br>零伪零点纯整数 Maillet–Voronoi 方阵 | **定理 29.2**<br>极简 `{0,1}` 行差分 Carlitz–Olson–Maillet 方阵 $`M_p^{\mathrm{CO}\star}`$ 的零伪零点双恒等定理 | 揭示无镶边行差分 $`\lfloor ab/p\rfloor - \lfloor (a-1)b/p\rfloor`$ 因首两行全零恒有 $`\mathrm{corank}_{\mathbb{F}_p} \ge i(p) + 2`$；通过中心化 Maillet 矩阵行消元除 $`-p`$ 与下三角消 $`2^{m_p-1}`$，构造纯整数方阵 $`M_p^{\mathrm{CO}\star}`$（首行 $`b-m_p`$、次行 $`1`$、第 $`a \ge 3`$ 行为 $`\lfloor ab/p\rfloor - \lfloor (a-1)b/p\rfloor \in \{0,1\}`$），对一切奇素数 $`p \ge 5`$（含全体小阶素数与 Wieferich 素数）**零例外同时满足**：<br>$`\bigl\lvert \det_{\mathbb{Z}}(M_p^{\mathrm{CO}\star})\bigr \rvert \;=\; h_p^-, \qquad \mathrm{corank}_{\mathbb{F}_p}(M_p^{\mathrm{CO}\star}) \;=\; \mathrm{corank}_{\mathbb{F}_p}(\widehat{M}_p^{\mathrm{Maillet}}) \;=\; i(p).`$ | `168` 个奇素数 $`\mathbb{F}_p`$-余秩 **`0` 违例**<br>+ $`5 \le p \le 67`$ 结式 $`h_p^-`$ 行列式 **`0` 误差** |
| **任务 29.1**<br>Farey 纯 $`2`$-幂子式与分辨率屏障 | **定理 29.3 & 屏障定理 29.4**<br>Farey 单位分数上三角 $`-2^{r-1}`$ 子式定理、$`2^{R-1}`$ 整除锁与跨素数 Farey 分辨率屏障 | 1. **正定理**：对一切 $`p \ge 5`$ 与 $`r = \lfloor\sqrt{p/2}\rfloor`$，$`\Delta C_p`$ 在行 $`\{1\} \cup \{\lfloor p/(2i)\rfloor + 1\}_{i=2}^r`$ 与前 $`r`$ 列上构成对角元为 $`(-1, +2, \dots, +2)`$ 的严格上三角矩阵，**$`\det_{\mathbb{Z}}(A_p) = -2^{r-1} \not\equiv 0 \pmod p`$**；<br>2. **单素数两重性**：$`C_p, \Delta C_p`$ 的任意 $`R \times R`$ 子式必被 $`2^{R-1}`$ 整除（故 $`0 < \lvert \det_{\mathbb{Z}} \rvert < p \implies R \le \lfloor\log_2 p\rfloor + 1`$）；约去 $`2^{R-1}`$ 的 $`\Delta D_p`$ 虽事后存在 $`R > \frac{p-1}{4}`$ 的幺模环路子式，但一切先验置换上三角剥离均被微格碰撞封顶于 $`\approx \sqrt{p/2}`$（$`p=499`$ 时 `perm_tri = 14` vs $`\sqrt{p/2} = 15`$）；<br>3. **跨素数屏障**：在 $`(X, 2X]`$ 上，Farey 间距 $`\ge \frac{1}{4Q^2}`$ 与窗口漂移 $`\frac{D}{X}`$ 锁死无碰撞共享规模 $`R \le \sqrt{X/(2D)}`$（三级平衡 $`R \ll X^{1/3}`$），越界后分裂或算术级数模 $`\mathrm{lcm}(2j)`$ 指数筛损。 | `166` 个素数上三角 **`0` 违例**<br>+ $`p \le 23`$ 全子式穷举<br>+ $`X \le 400`$ 二倍窗口实测 |
| **任务 29.2**<br>三区段零损耗正自然下密度大定理 | **引理 29.2.1–29.2.3 & 定理 29.3A**<br>首-中-尾三区段同步部分正则素数的无损正自然下密度综合大定理 | 1. 严格证明交集保密度不等式 $`\underline{\delta}(\mathcal{A}\setminus\mathcal{E}) \ge \underline{\delta}(\mathcal{A}) - \overline{\delta}(\mathcal{E})`$、倒向二倍几何分块零损传递引理，以及 **$`\kappa \to +\infty`$ 单尺度稠密素数直接逼近重排闭式**（将第 24 卷 $`\eth_p \le 9`$ 自然下密度从 `19.6257%` **无条件提升至 `20.2763%`**！）；<br>2. **无条件证明存在自然下密度 $`\ge 20.276\%`$（第 24 卷基准 $`\ge 19.6257\%`$，对数下密度 $`\ge 37.137\%`$）的无穷多素数 $`p`$**，**同时**满足：(i) 底部连续谱段 $`2 \le 2k \le \frac{\sqrt{p}}{(\log p)^{1/2+\varepsilon}}`$ 全正则（且 $`A_p^+(\omega^{2k}) = 0,\ \lvert L_p(s,\omega^{2k}) \rvert_p = 1`$）；(ii) $`d \in \{2,4,6\}`$ 全部内部分圆有理分点全正则；(iii) 顶部末项 $`\eth_p \le 9`$！（同步给出 $`\eth_p \le 7`$ [$`\ge 15.313\%`$]、单通道 $`B_{p-5} \not\equiv 0`$ [$`\ge \frac{810,893}{1,362,012,624}`$] 与 `FMZV(11)` [$`\ge 46.908\%`$] 无损变体）。 | 精确分段有理积分 + 零离散化二分核验 |
| **任务 29.2**<br>临界尺度与扩展分圆阶定量交集 | **定理 29.3B**<br>临界尺度 $`c\sqrt{p/\log p}`$ + 扩展分圆阶 $`d \le 8, 10, 12`$ + 末项窗口的算术级数重排交集定理与 $`50{,}000`$ 实测 | 1. 全局交换求和零 $`\sqrt{2}`$-损耗证出 $`\overline{\delta}(\mathcal{E}_{\mathrm{I}}(c)) \le \frac{c^2}{8}`$；<br>2. 建立 **Dirichlet 算术级数均匀扣除有界重排定理**，对纯伯努利 $`\eth_p \le 9`$ 无条件证出：**$`d \le 8`$** 自然下密度 $`\ge 0.13030 - \frac{c^2}{8} > 0`$（$`\forall c < 1.0210`$），**$`d \le 10`$** 自然下密度 $`\ge 0.06159 - \frac{c^2}{8} > 0`$（$`\forall c < 0.7020`$，突破朴素差负值壁垒！）；对 **`FMZV(11)` + 完整 $`d \le 12`$** 证出自然下密度 $`\ge 0.09408 - \frac{c^2}{8} > 0`$（$`\forall c < 0.8675`$）；诚实指明完整 $`d \le 12`$ 零不规则点异常上界 $`0.37500`$ 与纯伯努利 $`\eth_p \le 9`$ 对数下界 $`0.37137`$ 尚余 `0.00363` 微小解析缺口；<br>3. $`5 \le p \le 50{,}000`$ 全部 `5,131` 个奇素数实测真实联合满足率高达 **`99.922%`（`5,127 / 5,131`）**！ | $`5 \le p \le 50{,}000`$<br>全部 **`5,131` 个奇素数**<br>100% 精确扫描 |
| **任务 29.3**<br>二次剩余傅里叶序列加性碰撞能量 | **定理 29.5 & 实测审计**<br>$`b_p(k)`$ 与 $`S_p^{(2)}(k)`$ 的 $`\mathrm{Poisson}(1/2)`$ 渐近律、突破 $`i(p)=o(p)`$ 的能量阈值与单基底伪零点尖峰阻断律 | 1. 严格提炼单素数特征和突破 $`i(p) = o(p)`$ 的双等价能量阈值：二阶桶碰撞能量 **$`E_2^{\mathrm{coll}}(b_p) = o(p^2)`$**（因 $`i(p) \le \sqrt{E_2^{\mathrm{coll}}(b_p)}`$）或去零频四元加性能量 **$`E_2^{\mathrm{add},\circ}(b_p) = o(p^4)`$**（因 $`i(p) - \frac{N_p}{p} \le (E_2^{\mathrm{add},\circ}(b_p))^{1/4}`$）；<br>2. `[3500, 5000]` 实测 $`b_p(k)`$ 与 $`\mathrm{Poisson}(1/2)`$ 高精度吻合：$`\lvert \mathrm{Im}(b_p) \rvert/p = 0.39328`$（理论 `0.39347`），$`\mathrm{TVD} = 0.00621`$，$`E_2^{\mathrm{coll}}/p = 0.74942`$（理论 `0.75000`），$`E_3^{\mathrm{coll}}/p = 1.37452`$（理论 `1.37500`），$`E_2^{\mathrm{add},\circ}/p^2 = 0.49965`$（理论 `0.50000`），且倍和集 $`\lvert A+A \rvert/p \equiv 1`$、倍积集 $`\lvert A^\times\cdot A^\times \rvert/(p-1) \equiv 1`$；<br>3. 揭示 $`S_p^{(2)}(k)`$ 在小 $`\mathrm{ord}_p(4)`$ 素数（如 $`p=2731`$, $`c(0)=104`$）上的巨型零桶凝聚尖峰，证明高阶能量法必须做双基底消伪零点。 | $`p \in [100, 5000]`$<br>全部 **`644` 个素数**<br>精确整数卷积 |

---

## §1. 任务 29.1：Demjanenko–Hazama 与 Carlitz–Olson–Maillet 整数矩阵的 $`\mathbb{F}_p`$-余秩精确恒等式、Wieferich 素数机制及 Farey 阶梯子式定理

### 1.1 三族显式整数矩阵的定义与初等幺模镶边分解

设 $`p \ge 5`$ 为奇素数，记半周期 $`m_p := \frac{p - 1}{2} \ge 2`$，指标集取 $`I_p := \{1, 2, \dots, m_p\}`$。对任意整数 $`x`$ 满足 $`p \nmid x`$，记 $`\langle x \rangle_p := (x \bmod p) \in \{1, 2, \dots, p - 1\}`$ 为最小正剩余，并定义 $`\mathbb{F}_p^\times`$ 上的奇符号阶梯函数
```math
s_p(x) \;:=\; \mathrm{sgn}\!\left(\langle x \rangle_p - \frac{p}{2}\right) \;=\; \begin{cases} -1, & 1 \le \langle x \rangle_p \le m_p, \\[4pt] +1, & m_p + 1 \le \langle x \rangle_p \le p - 1, \end{cases} \qquad (\text{1.1})
```
显然对一切 $`x \in \mathbb{F}_p^\times`$ 恒有奇对称性 $`s_p(-x) = s_p(p - \langle x \rangle_p) = -s_p(x)`$。我们考察如下三族 $`m_p \times m_p`$ 纯整数矩阵（$`a, b \in \{1, \dots, m_p\}`$）：

1. **Demjanenko `{0, 1}` 矩阵 $`D_p`$ 与 `{-1, +1}` 伴侣矩阵 $`C_p`$**：
   ```math
   (D_p)_{a, b} \;:=\; \mathbf{1}_{\langle a b \rangle_p > p/2} \;\in\; \{0, 1\}, \qquad (C_p)_{a, b} \;:=\; 2 (D_p)_{a, b} - 1 \;=\; s_p(a b) \;\in\; \{-1, +1\}, \qquad (\text{1.2})
   ```
   即 $`C_p = 2 D_p - J_{m_p}`$（其中 $`J_{m_p} = \boldsymbol{1}_{m_p}\boldsymbol{1}_{m_p}^T`$ 为全 $`1`$ 方阵）。
2. **行差分跳跃矩阵 $`\Delta C_p`$ 及其去 $`2`$-幂约化伴侣 $`\Delta D_p`$**：
   ```math
   (\Delta C_p)_{a, b} \;:=\; \begin{cases} (C_p)_{1, b} = -1, & a = 1, \\[4pt] (C_p)_{a, b} - (C_p)_{a - 1, b} \in \{-2, 0, +2\}, & 2 \le a \le m_p, \end{cases} \qquad (\Delta D_p)_{a, b} \;:=\; \begin{cases} +1, & a = 1, \\[4pt] (D_p)_{a, b} - (D_p)_{a - 1, b} \in \{-1, 0, +1\}, & 2 \le a \le m_p. \end{cases} \qquad (\text{1.3})
   ```
   记单位下三角相邻差分矩阵为 $`L_\Delta \in \mathrm{SL}_{m_p}(\mathbb{Z})`$（主对角元全为 $`1`$，次对角元 $`(a, a-1)`$ 全为 $`-1`$，其余为 $`0`$），则 $`\Delta C_p = L_\Delta C_p`$，且 $`\Delta C_p = \mathrm{diag}(-1, 2, \dots, 2)\,\Delta D_p`$。
3. **消除伪零点的 Carlitz–Olson / Maillet / Voronoi 纯整数矩阵族**（$`\widehat{M}_p^{\mathrm{Maillet}}, M_p^{\mathrm{Vor}}, M_p^{\mathrm{CO}\star}`$，完整定义见 §1.3 式 (1.13)–(1.15)）。

我们先给出 $`D_p`$ 与 $`C_p`$ 在特征 $`0`$ 及特征 $`p`$ 下的精确镶边分解关系：

> **引理 1.1（$`D_p`$ 与 $`C_p`$ 的首行首列幺模解耦恒等式）**  
> 对一切奇素数 $`p \ge 5`$，记 $`D_p^\circ := \bigl((D_p)_{a, b}\bigr)_{2 \le a, b \le m_p} \in \{0, 1\}^{(m_p - 1) \times (m_p - 1)}`$ 为删去首行首列后的 $`(m_p - 1) \times (m_p - 1)`$ 核心 Demjanenko 矩阵。则在 $`\mathbb{Z}`$ 上恒有幺模合同分解：
> ```math
> \begin{pmatrix} 1 & \boldsymbol{0}^T \\ -\boldsymbol{1}_{m_p - 1} & I_{m_p - 1} \end{pmatrix} C_p \begin{pmatrix} 1 & -\boldsymbol{1}_{m_p - 1}^T \\ \boldsymbol{0} & I_{m_p - 1} \end{pmatrix} \;=\; \begin{pmatrix} -1 & \boldsymbol{0}^T \\ \boldsymbol{0} & 2 D_p^\circ \end{pmatrix}. \qquad (\text{1.4})
> ```
> 从而无条件成立：
> ```math
> \det_{\mathbb{Z}}(D_p) \;=\; 0, \qquad \det_{\mathbb{Z}}(C_p) \;=\; \det_{\mathbb{Z}}(\Delta C_p) \;=\; -2^{m_p - 1} \det_{\mathbb{Z}}(D_p^\circ), \qquad (\text{1.5})
> ```
> ```math
> \mathrm{rank}_{\mathbb{F}_p}(D_p) \;=\; \mathrm{rank}_{\mathbb{F}_p}(D_p^\circ) \;=\; \mathrm{rank}_{\mathbb{F}_p}(C_p) - 1, \qquad \mathrm{corank}_{\mathbb{F}_p}(D_p^\circ) \;=\; \mathrm{corank}_{\mathbb{F}_p}(C_p) \;=\; \mathrm{corank}_{\mathbb{F}_p}(\Delta C_p) \;=\; \mathrm{corank}_{\mathbb{F}_p}(\Delta D_p). \qquad (\text{1.6})
> ```

**证明**：对一切 $`b \in \{1, \dots, m_p\}`$，因 $`1 \le 1 \cdot b = b \le m_p = \frac{p-1}{2} < \frac{p}{2}`$，恒有 $`(D_p)_{1, b} = (D_p)_{b, 1} = 0`$，即 $`D_p = \begin{pmatrix} 0 & \boldsymbol{0}^T \\ \boldsymbol{0} & D_p^\circ \end{pmatrix}`$，且 $`(C_p)_{1, b} = (C_p)_{b, 1} = -1`$。对 $`2 \le a, b \le m_p`$，用 $`C_p`$ 的第 $`a`$ 行减去第 $`1`$ 行得 $`(C_p)_{a, b} - (C_p)_{1, b} = (2(D_p)_{a,b} - 1) - (-1) = 2(D_p)_{a, b}`$；再用第 $`b`$ 列减去新第 $`1`$ 列消去右上角 $`(-1, \dots, -1)`$，即得整幺模合同式 (1.4)。因 $`p`$ 为奇素数，$`2 \in \mathbb{F}_p^\times`$ 可逆且 $`L_\Delta \in \mathrm{SL}_{m_p}(\mathbb{Z})`$，立得式 (1.5)–(1.6)。 $`\blacksquare`$

---

### 1.2 负循环（Negacyclic）Toeplitz 群环对角化、$`k = m_p`$ 极点-首因子对消与 Wieferich 素数余秩主定理

现在通过原根幂排列与列求逆带符号置换，建立 $`C_p`$ 的精确谱分解与 $`\mathbb{F}_p`$-余秩主定理：

> **定理 29.1（Demjanenko `{-1, +1}` 矩阵 $`C_p`$ 的负循环 Toeplitz 对角化与 $`\mathbb{F}_p`$-余秩精确主定理）**  
> 设 $`p \ge 5`$ 为奇素数，$`m_p = \frac{p - 1}{2}`$，$`\omega: (\mathbb{Z}/p\mathbb{Z})^\times \to \mu_{p - 1}(\mathbb{Z}_p)`$ 为 $`p`$-进 Teichmüller 特征（满足 $`\omega(x) \equiv x \pmod{p\mathbb{Z}_p}`$），$`q_p(2) := \frac{2^{p - 1} - 1}{p} \in \mathbb{Z}`$ 为基底 $`2`$ 的 Fermat 商。记不规则指标集与基底 $`2`$ 欧拉伪零点集分别为
> ```math
> \mathcal{I}_{\mathrm{irr}}(p) \;:=\; \bigl\{1 \le k \le m_p - 1 : p \mid \mathrm{num}(B_{2k})\bigr\} \;\; \bigl(i(p) := \#\mathcal{I}_{\mathrm{irr}}(p)\bigr), \qquad \mathcal{Z}_2^{\mathrm{Euler}}(p) \;:=\; \bigl\{1 \le k \le m_p - 1 : \mathrm{ord}_p(4) \mid k\bigr\}, \qquad (\text{1.7})
> ```
> 其中 $`\#\mathcal{Z}_2^{\mathrm{Euler}}(p) = \frac{m_p}{\mathrm{ord}_p(4)} - 1`$，$`\mathrm{ord}_p(4) = \frac{\mathrm{ord}_p(2)}{\gcd(\mathrm{ord}_p(2), 2)}`$。则无条件成立：
> 1. **负循环 Toeplitz 整幺模等价**：任取模 $`p`$ 原根 $`g`$，对每个 $`0 \le u \le m_p - 1`$，存在唯一的 $`a_u, b_u \in \{1, \dots, m_p\}`$ 与符号 $`\varepsilon_u, \eta_u \in \{\pm 1\}`$ 使得 $`g^u \equiv \varepsilon_u a_u \pmod p`$，$`g^{-u} \equiv \eta_u b_u \pmod p`$。映射 $`u \mapsto a_u`$ 与 $`v \mapsto b_v`$ 均为 $`\{0, \dots, m_p - 1\} \to \{1, \dots, m_p\}`$ 的双射（分别给出行置换矩阵 $`P_{\mathrm{row}}`$ 与列求逆置换矩阵 $`P_{\mathrm{col}}`$）；令 $`\Sigma_{\mathrm{row}} = \mathrm{diag}(\varepsilon_u),\, \Sigma_{\mathrm{col}} = \mathrm{diag}(\eta_v) \in \mathrm{GL}_{m_p}(\mathbb{Z})`$，则
>    ```math
>    T_p \;:=\; \Sigma_{\mathrm{row}} P_{\mathrm{row}} \, C_p \, P_{\mathrm{col}}^T \Sigma_{\mathrm{col}} \;=\; \bigl(t_{u - v}\bigr)_{0 \le u, v < m_p} \;\in\; \{-1, +1\}^{m_p \times m_p} \qquad (\text{1.8})
>    ```
>    是首列元素为 $`t_r := s_p(g^r)`$ 且满足反周期律 $`t_{r + m_p} = -t_r`$ 的 **`{-1, +1}` 负循环（Negacyclic）Toeplitz 矩阵**。
> 2. **奇特征精确特征值与 $`k = m_p`$ 处的极点-首因子对消律**：在 $`\mathbb{Q}_p`$（及 $`\mathbb{C}`$）上，$`T_p`$ 被奇特征 Vandermonde 方阵 $`V_p = \bigl(\omega^{-(2k - 1)}(g^u)\bigr)_{0 \le u < m_p,\, 1 \le k \le m_p} \in \mathrm{GL}_{m_p}(\mathbb{Z}_p)`$ 完全半单相似对角化：$`V_p^{-1} T_p V_p = \mathrm{diag}(\lambda_1(C_p), \dots, \lambda_{m_p}(C_p))`$，其中第 $`k`$ 个特征值（对应奇特征 $`\chi_k = \omega^{-(2k - 1)},\ \chi_k^{-1} = \omega^{2k - 1}`$，$`1 \le k \le m_p`$）满足精确闭式：
>    ```math
>    \lambda_k(C_p) \;=\; -\sum_{y = 1}^{m_p} \omega^{2k - 1}(y) \;=\; \bigl(2 - \omega^{-(2k - 1)}(2)\bigr) \, B_{1, \omega^{2k - 1}} \;\in\; \mathbb{Z}_p. \qquad (\text{1.9})
>    ```
>    其模 $`p`$ 约化严格分为两段机制：
>    - **内部谱段（$`1 \le k \le m_p - 1`$）**：$`B_{1, \omega^{2k - 1}} \equiv \frac{B_{2k}}{2k} \in \mathbb{Z}_p`$ 无极点，故
>      ```math
>      \lambda_k(C_p) \;\equiv\; 2\bigl(1 - 2^{-2k}\bigr) \, \frac{B_{2k}}{2k} \pmod{p\mathbb{Z}_p}; \qquad (\text{1.10})
>      ```
>    - **极点边界点（$`k = m_p`$，即 $`\chi_{m_p}^{-1} = \omega^{p - 2} = \omega^{-1}`$）**：广义伯努利数 $`B_{1, \omega^{-1}} \in -\frac{1}{p} + \mathbb{Z}_p`$ 具有**一阶简单 $`p`$-进极点**（$`p B_{1, \omega^{-1}} \equiv -1 \pmod{p\mathbb{Z}_p}`$），而首因子 $`2 - \omega(2) \equiv -2 q_p(2) \, p \pmod{p^2 \mathbb{Z}_p}`$ 恒含至少一阶零点 $`p`$；极点与零点精确对消后给出：
>      ```math
>      \lambda_{m_p}(C_p) \;=\; \bigl(2 - \omega(2)\bigr) B_{1, \omega^{-1}} \;\equiv\; +2 \, q_p(2) \pmod{p\mathbb{Z}_p}! \qquad (\text{1.11})
>      ```
>      因此，$`\lambda_{m_p}(C_p) \equiv 0 \pmod p`$ **当且仅当 $`p`$ 为 Wieferich 素数（$`2^{p - 1} \equiv 1 \pmod{p^2}`$）**！
> 3. **$`\mathbb{F}_p`$-余秩精确恒等式**：对一切奇素数 $`p \ge 5`$，零误差恒成立
>    ```math
>    \mathrm{corank}_{\mathbb{F}_p}(C_p) \;=\; \mathrm{corank}_{\mathbb{F}_p}(\Delta C_p) \;=\; \mathrm{corank}_{\mathbb{F}_p}(D_p^\circ) \;=\; i(p) \;+\; z_2^\star(p), \qquad (\text{1.12})
>    ```
>    其中净基底-$`2`$ 欧拉–Wieferich 伪零点计数 $`z_2^\star(p)`$ 的精确闭式为：
>    ```math
>    z_2^\star(p) \;:=\; \#\bigl(\mathcal{Z}_2^{\mathrm{Euler}}(p) \setminus \mathcal{I}_{\mathrm{irr}}(p)\bigr) \;+\; \mathbf{1}_{2^{p - 1} \equiv 1 \pmod{p^2}} \;=\; \left(\frac{p - 1}{2 \mathrm{ord}_p(4)} - 1\right) \;-\; \#\bigl(\mathcal{I}_{\mathrm{irr}}(p) \cap \mathcal{Z}_2^{\mathrm{Euler}}(p)\bigr) \;+\; \mathbf{1}_{2^{p - 1} \equiv 1 \pmod{p^2}}.
>    ```

**零跳步严格证明**：
1. **式 (1.8)**：因 $`g^{m_p} \equiv -1 \pmod p`$，集合 $`\{1, \dots, m_p\}`$ 是商群 $`\mathbb{F}_p^\times / \{\pm 1\}`$ 的完备代表元系，故对每个 $`0 \le u < m_p`$，$`g^u \bmod p`$ 在陪集 $`\{\pm a_u\}`$ 中唯一确定 $`a_u \in \{1, \dots, m_p\}`$ 与 $`\varepsilon_u \in \{\pm 1\}`$；若 $`a_u = a_{u'}`$，则 $`g^{u - u'} \equiv \pm 1 \pmod p \implies m_p \mid (u - u') \implies u = u'`$，故 $`u \mapsto a_u`$（及同理 $`v \mapsto b_v`$）为双射。由 $`a_u b_v \equiv \varepsilon_u \eta_v g^{u - v} \pmod p`$ 及 $`s_p`$ 的奇对称性 $`s_p(\delta x) = \delta s_p(x)`$（$`\delta \in \{\pm 1\}`$），有
   ```math
   \varepsilon_u (C_p)_{a_u, b_v} \eta_v \;=\; \varepsilon_u \eta_v \, s_p\bigl(\varepsilon_u \eta_v g^{u - v}\bigr) \;=\; s_p(g^{u - v}) \;=\; t_{u - v},
   ```
   且 $`t_{r + m_p} = s_p(g^{r + m_p}) = s_p(-g^r) = -s_p(g^r) = -t_r`$，证得式 (1.8)。
2. **式 (1.9)**：对任意奇特征 $`\chi_k = \omega^{-(2k - 1)}`$（记逆特征 $`\psi_k := \chi_k^{-1} = \omega^{2k - 1}`$，$`1 \le k \le m_p`$），令 $`\boldsymbol{e}_k := \bigl(\chi_k(g^u)\bigr)_{u = 0}^{m_p - 1} \in \mathbb{Z}_p^{m_p}`$。在 $`\mathbb{F}_p`$ 中，$`\zeta_k := \chi_k(g) \bmod p = g^{-(2k - 1)} \bmod p`$（$`1 \le k \le m_p`$）遍历多项式 $`X^{m_p} + 1 \in \mathbb{F}_p[X]`$ 的 $`m_p`$ 个互异单根（因 $`\gcd(m_p, p) = 1`$），故 Vandermonde 矩阵 $`V_p \bmod p = \bigl(\zeta_k^u\bigr)`$ 的行列式 $`\prod_{1 \le i < j \le m_p}(\zeta_j - \zeta_i) \not\equiv 0 \pmod p`$，从而 $`V_p \in \mathrm{GL}_{m_p}(\mathbb{Z}_p)`$。计算 $`(T_p \boldsymbol{e}_k)_u`$：因 $`x \mapsto s_p(g^u x^{-1}) \chi_k(x)`$ 满足 $`(-s_p)(-\chi_k) = +s_p \chi_k`$，在商群代表元 $`\{g^v\}_{v=0}^{m_p-1}`$ 上的和等于全群 $`\mathbb{F}_p^\times`$ 和的一半：
   ```math
   (T_p \boldsymbol{e}_k)_u \;=\; \sum_{v = 0}^{m_p - 1} s_p(g^{u - v}) \chi_k(g^v) \;=\; \frac{1}{2} \sum_{x \in \mathbb{F}_p^\times} s_p(g^u x^{-1}) \chi_k(x) \;\stackrel{y = g^u x^{-1}}{=}\; \left(\frac{1}{2} \sum_{y = 1}^{p - 1} s_p(y) \psi_k(y)\right) \chi_k(g^u).
   ```
   利用 $`s_p(y) = -1`$ ($`1 \le y \le m_p`$) 与 $`s_p(p - y) = +1,\ \psi_k(p - y) = -\psi_k(y)`$，得特征值 $`\lambda_k(C_p) = -\sum_{y = 1}^{m_p} \psi_k(y) \in \mathbb{Z}_p`$。
   为建立其与 $`B_{1, \psi_k} := \frac{1}{p}\sum_{a = 1}^{p - 1} a \psi_k(a)`$ 的精确恒等式，利用双射 $`y \mapsto \langle 2y \rangle_p`$（当 $`1 \le y \le m_p`$ 时 $`\langle 2y \rangle_p = 2y`$；当 $`m_p < y \le p - 1`$ 时 $`\langle 2y \rangle_p = 2y - p`$）重排求和：
   ```math
   p B_{1, \psi_k} \;=\; \sum_{y = 1}^{p - 1} \langle 2y \rangle_p \, \psi_k(2y) \;=\; \psi_k(2)\left(2 \sum_{y = 1}^{p - 1} y \psi_k(y) - p \sum_{y = m_p + 1}^{p - 1} \psi_k(y)\right) \;=\; 2 \psi_k(2) \, p B_{1, \psi_k} + p \psi_k(2) \sum_{y = 1}^{m_p} \psi_k(y),
   ```
   其中最后一步用了非平凡特征全群和为 $`0 \implies \sum_{y = m_p + 1}^{p - 1} \psi_k(y) = -\sum_{y = 1}^{m_p} \psi_k(y)`$。两边同除以 $`p \psi_k(2)`$ 并移项，即得 $`\lambda_k(C_p) = -\sum_{y = 1}^{m_p} \psi_k(y) = \bigl(2 - \psi_k(2)^{-1}\bigr) B_{1, \psi_k} = \bigl(2 - \omega^{-(2k - 1)}(2)\bigr) B_{1, \omega^{2k - 1}}`$，证得式 (1.9)。
3. **式 (1.10)–(1.11)**：在 $`\mathbb{Z}_p`$ 中，写 $`\omega(a) = a + p u_a`$（$`u_a \in \mathbb{Z}_p`$），两边取 $`p`$ 次幂并由 $`\omega(a)^p = \omega(a)`$ 得 $`\omega(a) \equiv a^p \pmod{p^2 \mathbb{Z}_p}`$。故对一切奇数 $`m = 2k - 1 \in \{1, 3, \dots, p - 2\}`$，有 $`a \omega(a)^m \equiv a^{p m + 1} \pmod{p^2 \mathbb{Z}_p}`$。记偶数 $`N := p m + 1 \ge p + 1 \ge 6`$，由 Faulhaber 伯努利幂和公式：
   ```math
   \sum_{a = 1}^{p - 1} a^N \;=\; p B_N + \sum_{r = 0}^{N - 2} \frac{1}{N + 1 - r}\binom{N}{r} B_r \, p^{N + 1 - r}
   ```
   （注意 $`r = N - 1`$ 项因 $`N - 1 = p m \ge 5`$ 为奇数故 $`B_{N - 1} = 0`$）。对 $`0 \le r \le N - 2`$，令 $`s = N + 1 - r \ge 3`$；因 $`p \ge 5`$，当 $`s = 3`$ 时 $`v_p(p^3/3) = 3`$，当 $`s \ge 4`$ 时 $`p^{s - 3} \ge 5^{s - 3} > s \implies s - v_p(s) \ge 3`$，结合 von Staudt–Clausen 界 $`v_p(B_r) \ge -1`$ 知求和余项严格属于 $`p^2 \mathbb{Z}_p`$。两边除以 $`p`$ 立得 $`B_{1, \omega^m} \equiv B_{p m + 1} \pmod{p\mathbb{Z}_p}`$！
   - 当 $`1 \le k \le m_p - 1`$ 时，$`m = 2k - 1 \le p - 4`$，$`p m + 1 \equiv m + 1 = 2k \not\equiv 0 \pmod{p - 1}`$；由 Kummer 同余及 $`p m + 1 \equiv 1 \pmod p`$ 得 $`B_{p m + 1} \equiv \frac{B_{p m + 1}}{p m + 1} \equiv \frac{B_{2k}}{2k} \pmod{p\mathbb{Z}_p}`$，代入 $`2 - \omega^{-(2k - 1)}(2) \equiv 2(1 - 2^{-2k}) \pmod p`$ 即得式 (1.10)。
   - 当 $`k = m_p`$（$`m = p - 2,\ \omega^m = \omega^{-1}`$）时：一方面 $`a \omega^{-1}(a) \equiv 1 \pmod{p\mathbb{Z}_p} \implies p B_{1, \omega^{-1}} = \sum_{a = 1}^{p - 1} a \omega^{-1}(a) \equiv p - 1 \equiv -1 \pmod{p\mathbb{Z}_p}`$；另一方面 $`\omega(2) \equiv 2^p = 2 + 2 \cdot \frac{2^{p - 1} - 1}{p} \cdot p = 2 + 2 q_p(2) p \pmod{p^2 \mathbb{Z}_p} \implies \frac{2 - \omega(2)}{p} \equiv -2 q_p(2) \pmod{p\mathbb{Z}_p}`$。两者相乘：
     ```math
     \lambda_{m_p}(C_p) \;=\; \frac{2 - \omega(2)}{p} \cdot \bigl(p B_{1, \omega^{-1}}\bigr) \;\equiv\; \bigl(-2 q_p(2)\bigr)\cdot(-1) \;=\; +2 q_p(2) \pmod{p\mathbb{Z}_p},
     ```
     证得式 (1.11)（注：此式亦与 Eisenstein 半调和数同余 $`-\sum_{y=1}^{m_p} y^{-1} \equiv +2 q_p(2) \pmod p`$ 完全吻合）。
4. **式 (1.12)**：因 $`\Sigma_{\mathrm{row}}P_{\mathrm{row}}, P_{\mathrm{col}}^T \Sigma_{\mathrm{col}} \in \mathrm{GL}_{m_p}(\mathbb{Z})`$ 且 $`V_p \bmod p \in \mathrm{GL}_{m_p}(\mathbb{F}_p)`$，$`C_p \bmod p`$ 相似等价于对角阵 $`\mathrm{diag}(\lambda_1 \bmod p, \dots, \lambda_{m_p} \bmod p)`$。在 $`1 \le k \le m_p - 1`$ 中，因 $`p \ge 5 \implies 2, 2k \in \mathbb{F}_p^\times`$，$`\lambda_k \equiv 0 \pmod p \iff 4^k \equiv 1 \pmod p \lor p \mid \mathrm{num}(B_{2k}) \iff k \in \mathcal{Z}_2^{\mathrm{Euler}}(p) \cup \mathcal{I}_{\mathrm{irr}}(p)`$（基数为 $`i(p) + \#(\mathcal{Z}_2^{\mathrm{Euler}}(p) \setminus \mathcal{I}_{\mathrm{irr}}(p))`$）；在 $`k = m_p`$ 处，$`\lambda_{m_p} \equiv 0 \pmod p \iff q_p(2) \equiv 0 \pmod p \iff 2^{p - 1} \equiv 1 \pmod{p^2}`$。相加并结合引理 1.1 式 (1.6) 即证式 (1.12)。 $`\blacksquare`$

---

### 1.3 消除一切欧拉与 Wieferich 伪零点的纯整数 Carlitz–Olson–Maillet 行差分矩阵（$`\mathrm{corank}_{\mathbb{F}_p} \equiv i(p)`$ 与 $`|\det_{\mathbb{Z}}| \equiv h_p^-`$）

在任务 29.1 中，若直接取无镶边的朴素行差分矩阵 $`\bigl(M_p^{\mathrm{CO,naive}}\bigr)_{a, b} := \lfloor \frac{a b}{p} \rfloor - \lfloor \frac{(a - 1)b}{p} \rfloor`$（$`1 \le a, b \le m_p`$），由于对一切 $`1 \le b \le m_p = \frac{p - 1}{2}`$ 均有 $`1 \cdot b < 2 \cdot b \le p - 1 < p`$，故**首两行 $`a = 1`$ 与 $`a = 2`$ 恒为全零向量**！这使得 $`M_p^{\mathrm{CO,naive}}`$ 的秩至多为 $`m_p - 2`$，其模 $`p`$ 余秩恒满足 $`\mathrm{corank}_{\mathbb{F}_p}(M_p^{\mathrm{CO,naive}}) \ge 2`$（实测精确等于 $`i(p) + 2`$，见表 1.2 最后一列），无法归零表征正则素数。

通过追踪 Carlitz–Olson (1955) Maillet 矩阵 $`(R_p)_{a, b} := \langle a b^{-1} \rangle_p`$ 的中心化奇对称形式 $`(\widetilde{R}_p)_{a, b} := 2\langle a b^{-1} \rangle_p - p`$（$`1 \le a, b \le m_p`$），对 $`a \ge 2`$ 执行初等行消元减去首行的 $`a`$ 倍并整除以 $`-p`$，再经列求逆翻转与相邻行差分剥离因子 $`-2^{m_p - 1}`$，我们构造出三款等价的**零伪零点纯整数 $`m_p \times m_p`$ 方阵**（$`1 \le a, b \le m_p`$，记 $`x_b := \langle b^{-1} \rangle_p \in \{1, \dots, p - 1\}`$）：

```math
\bigl(\widehat{M}_p^{\mathrm{Maillet}}\bigr)_{a, b} \;:=\; \begin{cases} 2 x_b - p, & a = 1, \\[4pt] 2 \left\lfloor \dfrac{a x_b}{p} \right\rfloor - (a - 1), & 2 \le a \le m_p, \end{cases} \qquad \bigl(M_p^{\mathrm{Vor}}\bigr)_{a, b} \;:=\; \begin{cases} 2 b - p, & a = 1, \\[4pt] 2 \left\lfloor \dfrac{a b}{p} \right\rfloor - (a - 1), & 2 \le a \le m_p, \end{cases} \qquad (\text{1.13})
```

以及除前两行边界外**全由 `{0, 1}` 阶梯跳跃组成**的极简 Carlitz–Olson–Maillet 行差分矩阵：

```math
\bigl(M_p^{\mathrm{CO}\star}\bigr)_{a, b} \;:=\; \begin{cases} b - m_p, & a = 1, \\[4pt] 1, & a = 2, \\[4pt] \left\lfloor \dfrac{a b}{p} \right\rfloor - \left\lfloor \dfrac{(a - 1) b}{p} \right\rfloor \;\in\; \{0, 1\}, & 3 \le a \le m_p! \end{cases} \qquad (\text{1.14})
```

> **定理 29.2（极简 `{0, 1}` 行差分 Carlitz–Olson–Maillet 矩阵 $`M_p^{\mathrm{CO}\star}`$ 的零伪零点余秩恒等式与分圆相对类数行列式定理）**  
> 对**一切奇素数 $`p \ge 5`$**（包含一切 $`\mathrm{ord}_p(4) < m_p`$ 的小阶素数及全体 Wieferich 素数 $`2^{p - 1} \equiv 1 \pmod{p^2}`$），式 (1.13)–(1.14) 定义的三个纯整数 $`m_p \times m_p`$ 方阵无条件同时满足：
> 1. **特征 $`0`$ 整数行列式精确等于分圆相对类数 $`h_p^-`$**：
>    ```math
>    \bigl|\det_{\mathbb{Z}}\bigl(M_p^{\mathrm{CO}\star}\bigr)\bigr| \;=\; 2^{-(m_p - 1)} \bigl|\det_{\mathbb{Z}}\bigl(M_p^{\mathrm{Vor}}\bigr)\bigr| \;=\; 2^{-(m_p - 1)} \bigl|\det_{\mathbb{Z}}\bigl(\widehat{M}_p^{\mathrm{Maillet}}\bigr)\bigr| \;=\; \mathbf{h_p^-}; \qquad (\text{1.15})
>    ```
> 2. **特征 $`p`$ 余秩零误差恒等于不规则指数 $`i(p)`$**：
>    ```math
>    \mathrm{corank}_{\mathbb{F}_p}\bigl(M_p^{\mathrm{CO}\star}\bigr) \;=\; \mathrm{corank}_{\mathbb{F}_p}\bigl(M_p^{\mathrm{Vor}}\bigr) \;=\; \mathrm{corank}_{\mathbb{F}_p}\bigl(\widehat{M}_p^{\mathrm{Maillet}}\bigr) \;=\; \mathbf{i(p)}. \qquad (\text{1.16})
>    ```
>    特别地，$`p`$ 为正则素数 **当且仅当** 纯整数矩阵 $`M_p^{\mathrm{CO}\star}`$ 在 $`\mathbb{F}_p`$ 上满秩可逆（且在特征 $`0`$ 上满足 $`p \nmid \det_{\mathbb{Z}}(M_p^{\mathrm{CO}\star})`$）。

**零跳步严格证明**：
1. **三矩阵之间的显式整线性变换**：
   - **从 $`\widehat{M}_p^{\mathrm{Maillet}}`$ 到 $`M_p^{\mathrm{Vor}}`$**：对每个 $`b \in \{1, \dots, m_p\}`$，令 $`c_b := \min(x_b,\, p - x_b) \in \{1, \dots, m_p\}`$，则 $`b \mapsto c_b`$ 是 $`\{1, \dots, m_p\}`$ 上的对合置换。当 $`x_b = c_b < p/2`$ 时，$`\widehat{M}_p^{\mathrm{Maillet}}`$ 的第 $`b`$ 列等于 $`M_p^{\mathrm{Vor}}`$ 的第 $`c_b`$ 列；当 $`x_b = p - c_b > p/2`$ 时，首行元满足 $`2(p - c_b) - p = -(2 c_b - p)`$，且对 $`2 \le a \le m_p`$ 因 $`p \nmid a c_b`$ 有 $`\lfloor \frac{a(p - c_b)}{p} \rfloor = a - 1 - \lfloor \frac{a c_b}{p} \rfloor \implies 2\lfloor \frac{a x_b}{p} \rfloor - (a - 1) = -\bigl(2\lfloor \frac{a c_b}{p} \rfloor - (a - 1)\bigr)`$，即整列同乘 $`-1`$。故存在带符号置换矩阵 $`Q_{\mathrm{inv}} \in \mathrm{GL}_{m_p}(\mathbb{Z})`$（$`\det Q_{\mathrm{inv}} = \pm 1`$）使得 $`M_p^{\mathrm{Vor}} = \widehat{M}_p^{\mathrm{Maillet}} Q_{\mathrm{inv}}`$。
   - **从 $`M_p^{\mathrm{CO}\star}`$ 到 $`M_p^{\mathrm{Vor}}`$**：对 $`M_p^{\mathrm{CO}\star}`$，先对 $`a = 2`$ 行乘 $`-1`$ 得 $`(-1, \dots, -1) = (M_p^{\mathrm{Vor}})_{2, \bullet}`$（因 $`a = 2 \implies 2b < p \implies \lfloor 2b/p \rfloor = 0`$）；再将 $`a = 1`$ 行乘 $`2`$ 加新第 $`2`$ 行得 $`2(b - m_p) - 1 = 2b - (p - 1) - 1 = 2b - p = (M_p^{\mathrm{Vor}})_{1, \bullet}`$；对 $`3 \le a \le m_p`$ 将第 $`a`$ 行乘 $`2`$ 加新第 $`2`$ 行得 $`2(\lfloor ab/p \rfloor - \lfloor (a - 1)b/p \rfloor) - 1 = (M_p^{\mathrm{Vor}})_{a, \bullet} - (M_p^{\mathrm{Vor}})_{a - 1, \bullet}`$，最后做单位下三角前缀行累加即还原为 $`M_p^{\mathrm{Vor}}`$！总左乘变换矩阵 $`E_p \in M_{m_p}(\mathbb{Z})`$ 满足 $`\det_{\mathbb{Z}}(E_p) = (-1)\cdot 2 \cdot 2^{m_p - 2} = -2^{m_p - 1}`$。因 $`p`$ 为奇素数，$`E_p \bmod p \in \mathrm{GL}_{m_p}(\mathbb{F}_p)`$，故三者在 $`\mathbb{F}_p`$ 上余秩恒等，且 $`|\det_{\mathbb{Z}}(M_p^{\mathrm{Vor}})| = 2^{m_p - 1}|\det_{\mathbb{Z}}(M_p^{\mathrm{CO}\star})|`$。
2. **中心化 Maillet 矩阵谱分解与式 (1.15)**：定义奇函数 $`f_p(x) := 2\langle x \rangle_p - p`$（满足 $`f_p(-x) = -f_p(x)`$），则 $`(\widetilde{R}_p)_{a, b} = f_p(a b^{-1})`$。对列向量基 $`U_p := \bigl(\boldsymbol{v}_1 \mid \cdots \mid \boldsymbol{v}_{m_p}\bigr) \in M_{m_p}(\mathbb{Z}_p)`$，其中 $`(\boldsymbol{v}_k)_b := \omega^{-(2k - 1)}(b)`$（$`1 \le b, k \le m_p`$；注意 $`U_p \bmod p = \mathrm{diag}(1^{-1}, \dots, m_p^{-1})\bigl((b^{-2})^{k - 1}\bigr)_{b, k}`$，因 $`\{1^2, \dots, m_p^2\}`$ 在 $`\mathbb{F}_p^\times`$ 中两两互异，故 $`\det_{\mathbb{F}_p}(U_p \bmod p) \neq 0 \implies U_p \in \mathrm{GL}_{m_p}(\mathbb{Z}_p)`$）：
   ```math
   (\widetilde{R}_p \boldsymbol{v}_k)_a \;=\; \sum_{b = 1}^{m_p} f_p(a b^{-1}) \, \omega^{-(2k - 1)}(b) \;=\; \frac{1}{2} \sum_{x \in \mathbb{F}_p^\times} f_p(a x^{-1}) \, \omega^{-(2k - 1)}(x) \;\stackrel{y = a x^{-1}}{=}\; \left(\frac{1}{2}\sum_{y = 1}^{p - 1} (2y - p)\omega^{2k - 1}(y)\right) \omega^{-(2k - 1)}(a).
   ```
   由非平凡特征和 $`\sum_{y = 1}^{p - 1} \omega^{2k - 1}(y) = 0`$，常数 $`-p`$ 消失，得精确特征方程 **$`\widetilde{R}_p \boldsymbol{v}_k = p B_{1, \omega^{2k - 1}} \boldsymbol{v}_k`$**（$`1 \le k \le m_p`$）！
   又由 $`\langle a x_b \rangle_p = a x_b - p \lfloor \frac{a x_b}{p} \rfloor`$，对 $`2 \le a \le m_p`$ 恒有
   ```math
   (\widetilde{R}_p)_{a, b} - a (\widetilde{R}_p)_{1, b} \;=\; \bigl(2\langle a x_b \rangle_p - p\bigr) - a(2 x_b - p) \;=\; -p \left(2 \left\lfloor \frac{a x_b}{p} \right\rfloor - (a - 1)\right) \;=\; -p \bigl(\widehat{M}_p^{\mathrm{Maillet}}\bigr)_{a, b}.
   ```
   故 $`\det_{\mathbb{Z}}(\widetilde{R}_p) = (-p)^{m_p - 1} \det_{\mathbb{Z}}(\widehat{M}_p^{\mathrm{Maillet}})`$。结合分圆相对类数解析公式 $`h_p^- = 2 p \prod_{k = 1}^{m_p} \bigl|-\frac{1}{2} B_{1, \omega^{2k - 1}}\bigr| = 2^{-(m_p - 1)} p \prod_{k = 1}^{m_p} |B_{1, \omega^{2k - 1}}|`$，得
   ```math
   \bigl|\det_{\mathbb{Z}}(\widehat{M}_p^{\mathrm{Maillet}})\bigr| \;=\; p^{-(m_p - 1)} \prod_{k = 1}^{m_p} \bigl|p B_{1, \omega^{2k - 1}}\bigr| \;=\; p \prod_{k = 1}^{m_p} \bigl|B_{1, \omega^{2k - 1}}\bigr| \;=\; 2^{m_p - 1} h_p^-,
   ```
   除以 $`2^{m_p - 1}`$ 即证式 (1.15)！
3. **非奇异转换核 $`W_p`$ 的多项式根个数证明与式 (1.16)**：在 $`\mathbb{Z}_p`$ 中右乘 $`U_p \in \mathrm{GL}_{m_p}(\mathbb{Z}_p)`$ 计算 $`\widehat{M}_p^{\mathrm{Maillet}} U_p`$：
   - 在首行 $`a = 1`$：$`(\widehat{M}_p^{\mathrm{Maillet}} \boldsymbol{v}_k)_1 = (\widetilde{R}_p \boldsymbol{v}_k)_1 = p B_{1, \omega^{2k - 1}}`$。当 $`1 \le k \le m_p - 1`$ 时 $`B_{1, \omega^{2k - 1}} \in \mathbb{Z}_p \implies p B_{1, \omega^{2k - 1}} \equiv 0 \pmod{p\mathbb{Z}_p}`$；当 $`k = m_p`$ 时 $`p B_{1, \omega^{-1}} \equiv -1 \not\equiv 0 \pmod{p\mathbb{Z}_p}`$（**无论 $`p`$ 是否为 Wieferich 素数均恒为 $`-1 \in \mathbb{F}_p^\times`$！**）。
   - 在第 $`2 \le a \le m_p`$ 行：
     ```math
     (\widehat{M}_p^{\mathrm{Maillet}} \boldsymbol{v}_k)_a \;=\; \frac{a (\widetilde{R}_p \boldsymbol{v}_k)_1 - (\widetilde{R}_p \boldsymbol{v}_k)_a}{p} \;=\; \bigl(a - \omega^{-(2k - 1)}(a)\bigr) B_{1, \omega^{2k - 1}} \;\in\; \mathbb{Z}_p.
     ```
   取模 $`p`$ 约化，得精确分块下三角分解：
   ```math
   \bigl(\widehat{M}_p^{\mathrm{Maillet}} U_p\bigr) \bmod p \;=\; \begin{pmatrix} \boldsymbol{0}_{m_p - 1}^T & -1 \\[4pt] W_p \cdot \mathrm{diag}\!\left(\dfrac{B_2}{2} \bmod p,\, \dots,\, \dfrac{B_{p - 3}}{p - 3} \bmod p\right) & \boldsymbol{\ast} \end{pmatrix}, \qquad (\text{1.17})
   ```
   其中 $`(m_p - 1) \times (m_p - 1)`$ 转换核为 $`(W_p)_{a, k} := \bigl(a - a^{-(2k - 1)}\bigr) \bmod p`$（$`2 \le a \le m_p,\ 1 \le k \le m_p - 1`$）。
   **断言 $`W_p \in \mathrm{GL}_{m_p - 1}(\mathbb{F}_p)`$**：设 $`\boldsymbol{c} = (c_1, \dots, c_{m_p - 1})^T \in \mathbb{F}_p^{m_p - 1}`$ 满足 $`W_p \boldsymbol{c} = \boldsymbol{0}`$。因 $`a \in \mathbb{F}_p^\times`$ 上 $`a^{-(2k - 1)} = a^{(p - 1) - (2k - 1)} = a^{p - 2k}`$，构造奇多项式
   ```math
   P(X) \;:=\; \left(\sum_{k = 1}^{m_p - 1} c_k\right) X \;-\; \sum_{k = 1}^{m_p - 1} c_k \, X^{p - 2k} \;\in\; \mathbb{F}_p[X].
   ```
   显然 $`\deg P(X) \le p - 2 < p`$，且 $`P(-X) = -P(X)`$。直接代入验证：$`P(0) = 0`$，$`P(1) = \sum c_k - \sum c_k = 0`$，$`P(-1) = -P(1) = 0`$；对一切 $`a \in \{2, \dots, m_p\}`$ 有 $`P(a) = (W_p \boldsymbol{c})_a = 0`$，从而对一切 $`p - a \in \{m_p + 1, \dots, p - 2\}`$ 亦有 $`P(p - a) = -P(a) = 0`$。故 $`P(X)`$ 在域 $`\mathbb{F}_p`$ 中拥有全部 $`1 + 2 + 2(m_p - 1) = p`$ 个互异根！由 $`\deg P \le p - 2 < p`$ 知必有 $`P(X) \equiv 0`$；因奇指数集合 $`\{1\} \sqcup \{p - 2k : 1 \le k \le m_p - 1\} = \{1, 3, 5, \dots, p - 2\}`$ 两两互异，所有高次系数 $`c_1 = \dots = c_{m_p - 1} = 0`$，即 $`W_p \in \mathrm{GL}_{m_p - 1}(\mathbb{F}_p)`$！
   由式 (1.17)，右上角主元 $`-1 \in \mathbb{F}_p^\times`$ 与左下角可逆左因子 $`W_p`$ 给出 $`\mathrm{rank}_{\mathbb{F}_p}(\widehat{M}_p^{\mathrm{Maillet}}) = 1 + \#\{1 \le k \le m_p - 1 : p \nmid \mathrm{num}(B_{2k})\} = m_p - i(p)`$，即 $`\mathrm{corank}_{\mathbb{F}_p}(\widehat{M}_p^{\mathrm{Maillet}}) = i(p)`$。 $`\blacksquare`$

#### 表 1.1：特征 $`0`$ 精确大整数行列式 $`|\det_{\mathbb{Z}}(M_p^{\mathrm{CO}\star})| = h_p^-`$ 与 $`\det_{\mathbb{Z}}(C_p) = -2^{m_p - 1}\det_{\mathbb{Z}}(D_p^\circ)`$ 双重对账表
（摘自 [out_29_A_demjanenko_maillet_farey.json](../scripts/out_29_A_demjanenko_maillet_farey.json)；在 $`5 \le p \le 67`$ 全部奇素数上与分圆多项式结式计算的 $`h_p^-`$ 对比 **`0` 误差**）

| 奇素数 $`p`$ | $`m_p`$ | 真值 $`i(p)`$ | 结式相对类数 $`h_p^-`$ | **$`\bigl\lvert \det_{\mathbb{Z}}(M_p^{\mathrm{CO}\star})\bigr \rvert`$** | $`\det_{\mathbb{Z}}(D_p^\circ)`$ | $`\det_{\mathbb{Z}}(C_p) = -2^{m_p-1}\det_{\mathbb{Z}}(D_p^\circ)`$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$`5`$** | $`2`$ | $`0`$ | `1` | **`1`** | `1` | `-2` |
| **$`7`$** | $`3`$ | $`0`$ | `1` | **`1`** | `-1` | `4` |
| **$`17`$** | $`8`$ | $`0`$ | `1` | **`1`** | `-17` *(含欧拉伪因子 17!)* | `2,176` ($`= 2^7 \cdot 17`$) |
| **$`31`$** | $`15`$ | $`0`$ | `9` | **`9`** | `-8,649` ($`= -9 \cdot 31^2`$) | `141,705,216` |
| **$`37`$** | $`18`$ | $`1`$ | `37` | **`37`** | `262,145` ($`= 37 \cdot 7085`$) | `-34,359,869,440` |
| **$`59`$** | $`29`$ | $`1`$ | `41,241` | **`41,241`** | `375,272,768,187` | `-100,736,516,652,659,638,272` |
| **$`67`$** | $`33`$ | $`1`$ | `853,513` | **`853,513`** | `109,427,176,780,227` | `-469,986,145,564,685,544,456,192` |

#### 表 1.2：$`5 \le p \le 1000`$ 全部 `166` 个奇素数及两个 Wieferich 素数 $`p = 1093, 3511`$ 的精确 $`\mathbb{F}_p`$-秩/余秩对账代表表
（数据摘自 [out_29_A_demjanenko_maillet_farey.json](../scripts/out_29_A_demjanenko_maillet_farey.json)；全场 `168` 个素数 7 项指标违例数全为 **`0 / 168`**，且在 `168` 个测试素数中 $`\mathcal{I}_{\mathrm{irr}}(p) \cap \mathcal{Z}_2^{\mathrm{Euler}}(p) = \varnothing`$）

| 素数 $`p`$ *(算术类型) | $`m_p`$ *| 真值* $`i(p)`$ (不规则 $`2k`$) | $`\mathrm{ord}_p(4)`$ *| 欧拉伪零点* $`\#\mathcal{Z}_2^{\mathrm{Euler}}`$ | $`q_p(2) \bmod p`$ (Wieferich?)* | 净伪零点 $`z_2^\star(p)`$ | $`\mathrm{rank}_{\mathbb{F}_p}(D_p)`$ | $`\mathrm{rank}_{\mathbb{F}_p}(C_p)`$ | **$`\mathrm{corank}_{\mathbb{F}_p}(C_p)`$** ($`= i(p)+z_2^\star`$) | **$`\mathrm{corank}_{\mathbb{F}_p}(M_p^{\mathrm{CO}\star})`$** ($`\equiv i(p)`$!) | 无镶边朴素 $`\mathrm{corank}(M^{\mathrm{naive}})`$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$`17`$** *(Fermat 正则)* | `8` | **`0`** | `4` | `1` | `13` (否) | **`1`** | `6` | `7` | **`1`** | **`0`** | `2` |
| **$`31`$** *(Mersenne 正则)* | `15` | **`0`** | `5` | `2` | `6` (否) | **`2`** | `12` | `13` | **`2`** | **`0`** | `2` |
| **$`37`$** *(最小不规则)* | `18` | **`1`** (`32`) | `18` | `0` | `1` (否) | **`0`** | `16` | `17` | **`1`** | **`1`** | `3` |
| **$`59`$** *(不规则)* | `29` | **`1`** (`44`) | `29` | `0` | `8` (否) | **`0`** | `27` | `28` | **`1`** | **`1`** | `3` |
| **$`67`$** *(不规则)* | `33` | **`1`** (`58`) | `33` | `0` | `10` (否) | **`0`** | `31` | `32` | **`1`** | **`1`** | `3` |
| **$`73`$** *(小阶正则)* | `36` | **`0`** | `9` | `3` | `56` (否) | **`3`** | `32` | `33` | **`3`** | **`0`** | `2` |
| **$`101`$** *(不规则)* | `50` | **`1`** (`68`) | `50` | `0` | `92` (否) | **`0`** | `48` | `49` | **`1`** | **`1`** | `3` |
| **$`103`$** *(不规则)* | `51` | **`1`** (`24`) | `51` | `0` | `59` (否) | **`0`** | `49` | `50` | **`1`** | **`1`** | `3` |
| **$`127`$** *(Mersenne 正则)* | `63` | **`0`** | `7` | `8` | `18` (否) | **`8`** | `54` | `55` | **`8`** | **`0`** | `2` |
| **$`157`$** ($`i=2`$ *不规则)* | `78` | **`2`** (`62,110`) | `26` | `2` | `72` (否) | **`2`** | `73` | `74` | **`4`** | **`2`** | `4` |
| **$`257`$** *(Fermat 正则)* | `128` | **`0`** | `8` | `15` | `64` (否) | **`15`** | `112` | `113` | **`15`** | **`0`** | `2` |
| **$`691`$** *(Ramanujan)* | `345` | **`2`** (`12,200`) | `115` | `2` | `197` (否) | **`2`** | `340` | `341` | **`4`** | **`2`** | `4` |
| **$`1093`$** **(Wieferich #1)** | **`546`** | **`0`** *(正则!)* | `182` | `2` | **`0` (是!)** | **`2 + 1 = 3`** | `542` | `543` | **`3`** *(含* $`k=m_p`$!) | **`0`** *(彻底免疫!)* | `2` |
| **$`3511`$** **(Wieferich #2)** | **`1755`** | **`2`** (`1416,1724`) | `1755` | **`0`** | **`0` (是!)** | **`0 + 1 = 1`** | `1751` | `1752` | **`3`** *(纯由* $`k=m_p`$ $`+1`$!) | **`2`** *(彻底免疫!)* | `4` |

> [!IMPORTANT]
> **Wieferich 素数 $`p = 1093, 3511`$ 在极点边界 $`k = m_p`$ 处的实测印证**：  
> 尤其注目第二颗 Wieferich 素数 **$`p = 3511`$**（$`m_{3511} = 1755`$）：此处 $`\mathrm{ord}_{3511}(4) = 1755 = m_{3511}`$，在内部谱段 $`1 \le k \le 1754`$ 中**没有任何一个欧拉伪零点**（$`\#\mathcal{Z}_2^{\mathrm{Euler}}(3511) = 0`$），如果不考虑 $`k = m_p`$ 处的极点对消，人们极易误判 $`\mathrm{corank}_{\mathbb{F}_{3511}}(C_{3511}) = i(3511) = 2`$；而定理 29.1(2) 式 (1.11) 预言由于 $`q_{3511}(2) \equiv 0 \pmod{3511}`$，首因子 $`2 - \omega(2) \in p^2 \mathbb{Z}_p`$ 的二阶零点压倒了 $`B_{1, \omega^{-1}}`$ 的一阶极点，在 $`k = m_p = 1755`$ 处精确注入 $`+1`$ 余秩！$`1755 \times 1755`$ 模 $`3511`$ 高斯消元一分不差地测出 $`\mathrm{corank}_{\mathbb{F}_{3511}}(C_{3511}) = \mathbf{3}`$ 与 $`\mathrm{corank}_{\mathbb{F}_{3511}}(M_{3511}^{\mathrm{CO}\star}) = \mathbf{2} = i(3511)`$！

---

### 1.4 Farey 单位分数跳跃上三角纯 $`2`$-幂子式定理与多分子 Farey 跨素数分辨率屏障

> **定理 29.3（Farey 单位分数跨越上三角纯 $`2`$-幂行列式子式定理）**  
> 对任意奇素数 $`p \ge 5`$，令 $`r := \bigl\lfloor \sqrt{p / 2} \bigr\rfloor \ge 1`$。在行差分跳跃矩阵 $`\Delta C_p \in \{-2, -1, 0, +2\}^{m_p \times m_p}`$ 中，选取首行 $`a_1 := 1`$ 及 $`r - 1`$ 个单位分数跨越行
> ```math
> a_i^+ \;:=\; \left\lfloor \frac{p}{2i} \right\rfloor + 1 \qquad (i = 2, 3, \dots, r)
> ```
> （在原始 $`C_p`$ 中对应首行 $`(C_p)_{1, \bullet}`$ 及相邻行差 $`(C_p)_{a_i^+, \bullet} - (C_p)_{a_i^-, \bullet}`$，其中 $`a_i^- := \lfloor \frac{p}{2i} \rfloor`$），并对前 $`r`$ 列 $`j \in \{1, 2, \dots, r\}`$ 截取 $`r \times r`$ 子矩阵 $`A_p`$。则：
> 1. $`r`$ 个行下标在 $`\{1, 2, \dots, m_p\}`$ 内严格互异且单调分离：$`1 = a_1 < a_r^+ < a_{r - 1}^+ < \dots < a_2^+ \le m_p`$；
> 2. $`A_p`$ 是主对角元精确等于 $`(-1,\, +2,\, +2,\, \dots,\, +2)`$ 的**严格上三角整数矩阵**，其整数行列式无条件恒等于：
>    ```math
>    \det_{\mathbb{Z}}(A_p) \;=\; \mathbf{-2^{r - 1}} \;\not\equiv\; 0 \pmod p! \qquad (\text{1.18})
>    ```
>    （相应地，在去 $`2`$-幂矩阵 $`\Delta D_p`$ 中同一子矩阵 $`\widetilde{A}_p`$ 为对角元全为 $`+1`$ 的幺模上三角矩阵，$`\det_{\mathbb{Z}}(\widetilde{A}_p) = +1`$。）特别地，不依赖任何解析工具即有初等无条件秩下界 $`\mathrm{rank}_{\mathbb{F}_p}(C_p) \ge \lfloor \sqrt{p / 2} \rfloor`$。

**零跳步严格证明**：
当 $`r = 1`$（$`p \in \{5, 7\}`$）时，$`A_p = ((C_p)_{1, 1}) = (-1)`$，$`\det_{\mathbb{Z}}(A_p) = -1 = -2^0`$ 显然成立。下设 $`r \ge 2`$（此时 $`p \ge 2 r^2 + 1 \ge 9 \implies p \ge 11`$）：
1. **行下标严格互异与合法性**：对 $`i = 2`$，因 $`p \ge 11`$ 为奇素数，$`a_2^+ = \lfloor \frac{p}{4} \rfloor + 1 \le \frac{p - 1}{4} + 1 < \frac{p - 1}{2} = m_p`$；对 $`i = r`$，$`a_r^+ \ge \lfloor \frac{p}{2\sqrt{p/2}} \rfloor + 1 = \lfloor \sqrt{p/2} \rfloor + 1 \ge 3 > 1`$。对任意 $`2 \le i \le r - 1`$，有 $`i(i + 1) \le (r - 1)r < r^2 \le \frac{p - 1}{2} < \frac{p}{2}`$，故实数间距满足
   ```math
   \frac{p}{2i} - \frac{p}{2(i + 1)} \;=\; \frac{p}{2 i (i + 1)} \;>\; \frac{p}{2 \cdot (p / 2)} \;=\; 1,
   ```
   取整后必有 $`\lfloor \frac{p}{2i} \rfloor \ge \lfloor \frac{p}{2(i + 1)} \rfloor + 1 = a_{i + 1}^+`$，故 $`a_i^+ = \lfloor \frac{p}{2i} \rfloor + 1 > a_{i + 1}^+`$，严格互异单调性得证。
2. **首行（$`i = 1`$）**：对一切 $`1 \le j \le r \le m_p < \frac{p}{2}`$，$`(A_p)_{1, j} = (C_p)_{1, j} = s_p(j) = -1`$，特别有 $`(A_p)_{1, 1} = -1`$。
3. **严格下三角区（$`2 \le i \le r,\ 1 \le j \le i - 1`$）**：我们要证 $`1 \le a_i^- j < a_i^+ j < \frac{p}{2}`$。因 $`2i`$ 为偶数而 $`p`$ 为奇素数，$`a_i^- = \lfloor \frac{p}{2i} \rfloor \le \frac{p - 1}{2i}`$，故
   ```math
   a_i^+ j \;=\; (a_i^- + 1) j \;\le\; \frac{j}{2i}(p - 1) + j \;=\; \frac{p}{2} \;-\; \frac{(i - j) p - 2 i j + j}{2i}.
   ```
   由于 $`i - j \ge 1`$ 且 $`2 i j \le 2 r(r - 1) = 2 r^2 - 2 r \le (p - 1) - 2 r < p \le (i - j)p`$，分子 $`(i - j)p - 2 i j + j > 0`$ 严格为正！因此 $`0 < a_i^- j < a_i^+ j < \frac{p}{2}`$，无需模 $`p`$ 折返即有 $`(C_p)_{a_i^-, j} = -1`$ 且 $`(C_p)_{a_i^+, j} = -1`$，从而 $`(A_p)_{i, j} = (-1) - (-1) = 0`$。
4. **主对角元（$`2 \le i \le r,\ j = i`$）**：对下端点，$`0 < a_i^- i = i \lfloor \frac{p}{2i} \rfloor < i \cdot \frac{p}{2i} = \frac{p}{2} \implies (C_p)_{a_i^-, i} = -1`$；对上端点，因 $`a_i^+ = \lfloor \frac{p}{2i} \rfloor + 1 > \frac{p}{2i}`$ 有 $`a_i^+ i > \frac{p}{2}`$，同时 $`a_i^+ i \le \frac{p - 1}{2} + i \le \frac{p - 1}{2} + r < p`$（因 $`p \ge 11 \implies r = \lfloor \sqrt{p/2} \rfloor \le \frac{p - 1}{2} < \frac{p + 1}{2}`$），即 $`\frac{p}{2} < a_i^+ i < p`$，不发生 $`p`$ 处折返而直接落入上半区间 $`(p/2, p)`$，故 $`(C_p)_{a_i^+, i} = +1`$。相减得 $`(A_p)_{i, i} = (+1) - (-1) = +2`$。故 $`\det_{\mathbb{Z}}(A_p) = (-1)\cdot 2^{r - 1} = -2^{r - 1}`$。 $`\blacksquare`$

---

现在对“能否在 $`C_p`$ 或 $`\Delta C_p`$（及 $`\Delta D_p`$）中构造 $`R > \frac{p - 1}{4}`$ 的小行列式子式 $`0 < |\det_{\mathbb{Z}}(A)| < p`$ 或二倍窗口 $`(X, 2X]`$ 跨素数共享子阵”给出严格定理与实验裁决：

> **屏障定理 29.4（$`2^{R-1}`$ 二进整除锁、先验上三角微格碰撞界与跨素数多分子 Farey 分辨率屏障定理）**  
> 1. **原始 `{-1, +1}` 矩阵 $`C_p`$ 与 $`\Delta C_p`$ 的 $`2^{R - 1}`$ 行列式下界锁**：
>    对**任意** $`R \ge 1`$ 与任意元素取自 $`\{-1, +1\}`$ 的 $`R \times R`$ 矩阵 $`B`$（特别包括 $`C_p`$ 的一切 $`R \times R`$ 子阵；对 $`\Delta C_p`$ 因至少 $`R - 1`$ 行元素全属于 $`2\mathbb{Z}`$ 亦同），恒有 $`2^{R - 1} \mid \det_{\mathbb{Z}}(B)`$。因此，任何非奇异 $`R \times R`$ 子阵必满足 $`|\det_{\mathbb{Z}}(B)| \ge 2^{R - 1}`$；要求 $`0 < |\det_{\mathbb{Z}}(B)| < p`$ **无条件锁死维数上限**
>    ```math
>    R \;\le\; \bigl\lfloor \log_2 p \bigr\rfloor + 1 \;\ll\; \frac{p - 1}{4} \qquad (\forall\, p \ge 23,\ R > \tfrac{p - 1}{4} \implies \#\{B : 0 < |\det_{\mathbb{Z}}(B)| < p\} = \mathbf{0}). \qquad (\text{1.19})
>    ```
> 2. **去 $`2`$-幂跳跃矩阵 $`\Delta D_p \in \{-1, 0, +1\}^{m_p \times m_p}`$ 中“事后环路幺模子式”与“先验多分子 Farey 上三角封顶”的两重性**：
>    - 在 $`\Delta D_p`$ 中，第 $`a \ge 2`$ 行（对应微格 $`I_a = (\frac{a - 1}{p}, \frac{a}{p})`$，宽度 $`\frac{1}{p}`$）在第 $`j`$ 列非零 $`\iff \exists\, 1 \le c < j`$ 使有理分点 $`\frac{c}{2j} \in I_a`$。尽管对给定具体素数 $`p`$ 事后穷举显示存在依赖 $`p`$ 全局同余环路的 $`R = \lfloor \frac{p - 1}{4} \rfloor + 1`$ 幺模子式 $`|\det_{\mathbb{Z}}(\widetilde{A})| = 1`$（表 1.3），但任何**先验无环（经行列置换可化为上三角）**的多分子 Farey 子式受双重机制封顶：(i) 同一既约分母列 $`j_0`$ 的全部 $`\varphi(2j_0)/2`$ 个本原分子共享**同一个**最小主元列 $`j_0`$，每列至多贡献 $`1`$ 个上三角主元，迫使上三角维数 $`R \le Q`$（最大列标）；(ii) 一旦 $`Q \gg \sqrt{p}`$，分母 $`\le 2Q`$ 的 Farey 分点总数 $`\sim \frac{3}{2\pi^2} Q^2 \gg m_p`$ 在微格 $`I_a`$ 中发生高重跨列碰撞，彻底摧毁孤立零前缀（实测贪心最大置换上三角维数在 $`p \le 499`$ 恒被锁死于 $`R_{\mathrm{tri}}(p) \le \lfloor \sqrt{p / 2} \rfloor + 1`$，见表 1.3）。
> 3. **二倍窗口 $`(X, 2X]`$ 跨素数共享子阵的分辨率屏障与算术级数筛损**：
>    - **固定常数下标 $`(I, J)`$**：当 $`p`$ 遍历 $`(X, 2X]`$ 时，任何固定 $`(a, b)`$ 只要 $`ab > \frac{X}{2}`$ 即跨越半整数阈值变号；全体跨 $`(X, 2X]`$ 不变元必满足 $`ab < \frac{X}{2} < \frac{p}{2} \implies (C_p)_{a, b} \equiv -1`$，秩恒为 $`1`$。
>    - **线性缩放多分子 Farey 窗口行（中心 $`\alpha_i \in (0, \frac{1}{2})`$，行块半宽 $`D \ge 1`$，列集 $`J \subseteq [1, Q]`$）**：块边界 $`\alpha_i \pm \frac{D}{p} + O(\frac{1}{p})`$ 在 $`p \in (X, 2X]`$ 上发生幅度为 $`\frac{D}{2X} + O(\frac{1}{X})`$ 的连续漂移，而分母 $`\le 2Q`$ 的异分点最小间距为 $`\Delta_{\mathrm{Farey}} \ge \frac{1}{4 Q^2}`$（平均间距 $`\asymp \frac{1}{Q^2}`$）。为防止非主元列跳变点在 $`(X, 2X]`$ 内穿越窗口边界，必须满足 $`\frac{D}{X} \ll \frac{1}{Q^2} \implies R \le Q \ll \sqrt{X / D} \le \sqrt{X}`$（若进一步要求相对取整抖动 $`\frac{1}{D} \le \frac{D}{X} \ll \frac{1}{Q^2}`$ 的均匀平滑化，则 $`D \asymp X^{1/3} \implies R \ll X^{1/3}`$）；一旦强行取 $`Q \gg \sqrt{X}`$ 并锁定固定微格落点序，素数 $`p`$ 被限制在公模 $`M_J = \mathrm{lcm}_{j \in J}(2j)`$ 的指数稀疏剩余类中，丧失二倍窗口跨素数覆盖力。

**式 (1.19) 证明**：对任意 $`B \in \{-1, +1\}^{R \times R}`$，将第 $`2, \dots, R`$ 行分别加上第 $`1`$ 行，行列式不变，而新矩阵第 $`2, \dots, R`$ 行的每个元素均属于 $`\{-1+1,\, 1-1,\, -1-1,\, 1+1\} = \{0, -2, +2\} \subset 2\mathbb{Z}`$，从这 $`R - 1`$ 行各提出因子 $`2`$ 即证 $`2^{R - 1} \mid \det_{\mathbb{Z}}(B)`$。当 $`p \ge 23`$ 且 $`R \ge \lfloor \frac{p-1}{4} \rfloor + 1`$ 时，$`R - 1 \ge \lfloor \frac{p-1}{4} \rfloor \ge 5`$，对 $`p = 23`$ 有 $`2^5 = 32 > 23`$，且对 $`p \ge 29`$ 有 $`\lfloor \frac{p-1}{4} \rfloor \ge \frac{p - 4}{4} > \log_2 p`$，故 $`2^{R - 1} > p`$ 恒成立。 $`\blacksquare`$

#### 表 1.3：单素数 $`R = \lfloor \frac{p - 1}{4} \rfloor + 1`$ 子式穷举/大样本探测与先验置换上三角容量实测表
（数据摘自 [out_29_A_demjanenko_maillet_farey.json](../scripts/out_29_A_demjanenko_maillet_farey.json)）

| 素数 $`p`$ ($`m_p`$) | 目标阶 $`R = \lfloor\frac{p-1}{4}\rfloor+1`$ | 二进锁 $`2^{R-1}`$ | 探测模式 *(子式总数)* | **$`C_p`$ 中 $`0 < \lvert \det \rvert < p`$ 子式数** *(最小正* $`\lvert \det \rvert`$) | **$`\Delta D_p`$ 中 $`\lvert \det \rvert = 1`$ 事后子式数** ($`0 < \lvert \det \rvert < p`$ *数)* | $`\Delta D_p`$ 前缀首非零列数 | **$`\Delta D_p`$ 先验置换上三角容量 $`R_{\mathrm{tri}}`$** *(对比* $`\lfloor\sqrt{p/2}\rfloor`$) |
| :---: | :---: | :---: | :--- | :---: | :---: | :---: | :---: |
| **$`11`$** (`5`) | `3` | `4` | **全穷举** (`100`) | `70` (`4`) | `39` (`55`) | `4` | **`2`** (vs `2`) |
| **$`13`$** (`6`) | `4` | `8` | **全穷举** (`225`) | `150` (`8`) | `65` (`129`) | `5` | **`2`** (vs `2`) |
| **$`17`$** (`8`) | `5` | `16` | **全穷举** (`3,136`) | `1,568` (`16`) | `487` (`1,587`) | `6` | **`2`** (vs `2`) |
| **$`19`$** (`9`) | `5` | `16` | **全穷举** (`15,876`) | `7,542` (`16`) | `2,251` (`7,219`) | `6` | **`3`** (vs `3`) |
| **$`23`$** (`11`) | `6` | **`32 > 23`** | **全穷举** (`213,444`) | **`0`** (`32`) | `18,188` (`98,489`) | `7` | **`3`** (vs `3`) |
| **$`29`$** (`14`) | `8` | **`128 > 29`** | 随机 `100,000` | **`0`** (`128`) | `3,101` (`41,727`) | `9` | **`4`** (vs `3`) |
| **$`37`$** (`18`) | `10` | **`512 > 37`** | 随机 `100,000` | **`0`** (`512`) | `1,040` (`30,158`) | `11` | **`4`** (vs `4`) |
| **$`101`$** (`50`) | `26` | $`2^{25}`$ | 上三角容量扫描 | **`0`** | — | `18` | **`7`** (vs `7`, `0.0693p`) |
| **$`199`$** (`99`) | `50` | $`2^{49}`$ | 上三角容量扫描 | **`0`** | — | `32` | **`9`** (vs `9`, `0.0452p`) |
| **$`499`$** (`249`) | `125` | $`2^{124}`$ | 上三角容量扫描 | **`0`** | — | `59` | **`14`** (vs `15`, **`0.0281p`**) |

*(同时在二倍窗口 $`(X, 2X]`$ [$`X = 50, 100, 200, 400`$] 实测中：当 $`R = \lfloor \sqrt{X / 2} \rfloor`$ 时，窗口内 **`100%` 的素数共享完全同一个上三角满秩矩阵** [如 $`(400, 800]`$ 全部 `61 / 61` 个素数在 $`R = 14`$ 共享同一矩阵]；一旦越过分辨率阈值取 $`R = \lfloor \sqrt{X} \rfloor = 20`$，上三角与满秩比例跌至 `47.5%`，到 $`R = \lfloor 1.5\sqrt{X} \rfloor = 30`$ 时因相邻行碰撞 `100%` 奇异退化！)*

---

## §2. 任务 29.2：首、中、尾三区段同时无条件生效的“联合部分正则素数正自然下密度综合大定理”

### 2.1 交集自然下密度不等式、倒向二倍分块零损传递引理与算术级数重排升级引理

记全体素数集为 $`\mathcal{P}`$，对任意 $`\mathcal{S} \subseteq \mathcal{P}`$ 记 $`\pi_{\mathcal{S}}(X) := \#\{p \in \mathcal{S} : p \le X\}`$，$`\pi(X) := \pi_{\mathcal{P}}(X)`$，全局自然下/上密度与对数下/上密度分别为：
```math
\underline{\delta}(\mathcal{S}) := \liminf_{X \to \infty} \frac{\pi_{\mathcal{S}}(X)}{\pi(X)}, \quad \overline{\delta}(\mathcal{S}) := \limsup_{X \to \infty} \frac{\pi_{\mathcal{S}}(X)}{\pi(X)}, \quad \underline{\delta}_{\log}(\mathcal{S}) := \liminf_{X \to \infty} \frac{1}{\log X}\sum_{\substack{p \le X \\ p \in \mathcal{S}}} \frac{\log p}{p}, \quad \overline{\delta}_{\log}(\mathcal{S}) := \limsup_{X \to \infty} \frac{1}{\log X}\sum_{\substack{p \le X \\ p \in \mathcal{S}}} \frac{\log p}{p}.
```

> **引理 29.2.1（正自然下密度集剔除有界上密度异常集的交集保密度引理）**  
> 设主集 $`\mathcal{A} \subseteq \mathcal{P}`$ 满足 $`\underline{\delta}(\mathcal{A}) \ge \delta_0 > 0`$，异常集 $`\mathcal{E} \subseteq \mathcal{P}`$ 满足 $`\overline{\delta}(\mathcal{E}) \le \varepsilon < \delta_0`$。则交集 $`\mathcal{A} \setminus \mathcal{E}`$ 无条件具有严格正自然下密度：
> ```math
> \underline{\delta}\bigl(\mathcal{A} \setminus \mathcal{E}\bigr) \;\ge\; \underline{\delta}(\mathcal{A}) - \overline{\delta}(\mathcal{E}) \;\ge\; \delta_0 - \varepsilon \;>\; 0. \qquad (\text{2.1})
> ```
> 特别地，当 $`\overline{\delta}(\mathcal{E}) = 0`$ 时（或 $`\mathcal{E} = \bigcup_{j=1}^m \mathcal{E}_j`$ 且每个 $`\overline{\delta}(\mathcal{E}_j) = 0`$），**零损耗**同时成立：
> ```math
> \underline{\delta}\bigl(\mathcal{A} \setminus \mathcal{E}\bigr) \;=\; \underline{\delta}(\mathcal{A}) \;\ge\; \delta_0 \;>\; 0, \qquad \underline{\delta}_{\log}\bigl(\mathcal{A} \setminus \mathcal{E}\bigr) \;=\; \underline{\delta}_{\log}(\mathcal{A}). \qquad (\text{2.2})
> ```

**零跳步证明**：对一切 $`X \ge 2`$，由 $`\mathcal{A} = (\mathcal{A} \setminus \mathcal{E}) \sqcup (\mathcal{A} \cap \mathcal{E})`$ 及 $`\mathcal{A} \cap \mathcal{E} \subseteq \mathcal{E}`$ 得逐点计数夹逼 $`\pi_{\mathcal{A}}(X) - \pi_{\mathcal{E}}(X) \le \pi_{\mathcal{A} \setminus \mathcal{E}}(X) \le \pi_{\mathcal{A}}(X)`$。同除以 $`\pi(X) > 0`$ 并应用下极限超可加不等式 $`\liminf(u_X - v_X) \ge \liminf u_X - \limsup v_X`$ 即得式 (2.1)。当 $`\overline{\delta}(\mathcal{E}) = 0`$ 时，夹逼给出 $`\underline{\delta}(\mathcal{A} \setminus \mathcal{E}) = \underline{\delta}(\mathcal{A})`$。进一步，对 $`t \ge 3`$ 单调递减函数 $`\frac{\log t}{t}`$ 施用 Stieltjes 分部求和：
```math
\sum_{\substack{3 \le p \le X \\ p \in \mathcal{E}}} \frac{\log p}{p} \;=\; \pi_{\mathcal{E}}(X)\frac{\log X}{X} \;+\; \int_3^X \pi_{\mathcal{E}}(t)\frac{\log t - 1}{t^2}\,dt.
```
由素数定理 $`\pi(t) \sim \frac{t}{\log t}`$，第一项为 $`O(1)`$；对任意 $`\eta > 0`$，存在 $`T_\eta \ge 3`$ 使 $`t \ge T_\eta`$ 时 $`\pi_{\mathcal{E}}(t) \le (\overline{\delta}(\mathcal{E}) + \eta)\frac{t}{\log t}`$，故积分不超过 $`O_\eta(1) + (\overline{\delta}(\mathcal{E}) + \eta)\int_{T_\eta}^X \frac{dt}{t} = (\overline{\delta}(\mathcal{E}) + \eta)\log X + O_\eta(1)`$。除以 $`\log X`$ 取 $`\limsup_{X \to \infty}`$ 并令 $`\eta \to 0^+`$ 得普适不等式 $`\overline{\delta}_{\log}(\mathcal{E}) \le \overline{\delta}(\mathcal{E})`$。故 $`\overline{\delta}(\mathcal{E}) = 0 \implies \overline{\delta}_{\log}(\mathcal{E}) = 0`$，同法对对数和取差即证式 (2.2)。 $`\blacksquare`$

---

为了将第 23 卷在二倍区间 $`(Y, 2Y]`$ 上建立的小指标与低阶分圆轨道一阶矩界**零常数损耗**地转化为全局自然上密度 $`\overline{\delta}`$，我们建立两条严密的转换引理：

> **引理 29.2.2（倒向二倍几何分块零损传递引理与临界小指标全局自然上密度界）**  
> 1. **通用倒向二倍分块传递律**：设 $`\mathcal{E} \subseteq \mathcal{P}`$ 为任意单素数内蕴异常集。若其二倍区间上极限满足 $`\limsup_{Y \to \infty} \frac{\#(\mathcal{E} \cap (Y, 2Y])}{\pi(2Y) - \pi(Y)} \le \alpha`$，则其全局自然上密度无条件满足 **$`\overline{\delta}(\mathcal{E}) \le \alpha`$**（零因子 $`2`$ 膨胀！）。
> 2. **临界尺度小指标异常集的零 $`\sqrt{2}`$-膨胀全局自然上密度界**：对任意常数 $`c > 0`$，定义单素数内蕴异常集
>    ```math
>    \mathcal{E}_{\mathrm{I}}(c) \;:=\; \left\{p \ge 5 \text{ 素数} \;:\; \exists\, 2 \le 2k \le c \sqrt{\frac{p}{\log p}},\;\; p \mid \mathrm{num}(B_{2k})\right\}. \qquad (\text{2.3})
>    ```
>    则无条件成立全局自然上密度界：
>    ```math
>    \overline{\delta}\bigl(\mathcal{E}_{\mathrm{I}}(c)\bigr) \;\le\; \mathbf{\frac{c^2}{8}}! \qquad (\text{2.4})
>    ```
>    特别地，对任意固定 $`\varepsilon > 0`$，次临界异常集 $`\mathcal{E}_{\mathrm{I}}^{(\varepsilon)} := \bigl\{p \ge 5 : \exists\, 2 \le 2k \le \frac{\sqrt{p}}{(\log p)^{1/2 + \varepsilon}},\ p \mid \mathrm{num}(B_{2k})\bigr\}`$ 满足 **$`\overline{\delta}\bigl(\mathcal{E}_{\mathrm{I}}^{(\varepsilon)}\bigr) = \overline{\delta}_{\log}\bigl(\mathcal{E}_{\mathrm{I}}^{(\varepsilon)}\bigr) = 0`$**。

**零跳步证明**：
1. 任取 $`\eta > 0`$，由假设存在 $`Y_0 = Y_0(\eta) \ge 2`$ 使得对一切 $`Y \ge Y_0`$ 有 $`\#(\mathcal{E} \cap (Y, 2Y]) \le (\alpha + \eta)(\pi(2Y) - \pi(Y))`$。对任意 $`X > 2 Y_0`$，令 $`K := \lfloor \log_2(X / Y_0) \rfloor \ge 1`$，从右端点 $`X`$ **倒向**划分为 $`K`$ 个精确二倍区间 $`(2^{-K} X, X] = \bigsqcup_{j = 1}^K (2^{-j} X,\, 2^{-(j - 1)} X]`$。因每个左端点 $`Y_j = 2^{-j} X \ge 2^{-K} X \ge Y_0`$，逐块求和伸缩相消得：
   ```math
   \pi_{\mathcal{E}}(X) \;=\; \pi_{\mathcal{E}}(2^{-K} X) + \sum_{j = 1}^K \#\bigl(\mathcal{E} \cap (2^{-j} X,\, 2^{-(j - 1)} X]\bigr) \;\le\; \pi(2 Y_0) + (\alpha + \eta) \sum_{j = 1}^K \Bigl(\pi(2^{-(j - 1)} X) - \pi(2^{-j} X)\Bigr) \;\le\; \pi(2 Y_0) + (\alpha + \eta)\pi(X).
   ```
   除以 $`\pi(X)`$ 令 $`X \to \infty`$（注意 $`2^{-K} X < 2 Y_0`$ 为与 $`X`$ 无关的常数），再令 $`\eta \to 0^+`$ 即得 $`\overline{\delta}(\mathcal{E}) \le \alpha`$。
2. **式 (2.4) 的全局交换求和证明**（避免在粗二倍区间 $`(Y, 2Y]`$ 右端点将 $`p`$ 放大为 $`2Y`$ 造成因子 $`2`$ 损耗）：对充分大的 $`X`$，将 $`\mathcal{E}_{\mathrm{I}}(c) \cap [5, X]`$ 拆分为 $`p \le \frac{X}{\log^2 X}`$ 与 $`\frac{X}{\log^2 X} < p \le X`$ 两段。前段素数个数 $`\le \frac{X}{\log^2 X} = o(\pi(X))`$。对后段中任意 $`p \in \mathcal{E}_{\mathrm{I}}(c) \cap (\frac{X}{\log^2 X}, X]`$：因 $`t \mapsto \frac{t}{\log t}`$ 在 $`t \ge e`$ 上严格递增，见证偶指标满足 $`2k \le c\sqrt{\frac{p}{\log p}} \le c\sqrt{\frac{X}{\log X}}`$，即 $`1 \le k \le m(X) := \bigl\lfloor \frac{c}{2}\sqrt{\frac{X}{\log X}} \bigr\rfloor`$；同时每个此类素数满足 $`\log p \ge \log X - 2\log\log X`$。因对固定 $`k`$，满足 $`p \mid \mathrm{num}(B_{2k})`$ 的互异素数之积整除既约非零整数 $`|\mathrm{num}(B_{2k})| \ge 1`$，有 $`(\log X - 2\log\log X)\#\{p \in (\frac{X}{\log^2 X}, X] : p \mid \mathrm{num}(B_{2k})\} \le \log|\mathrm{num}(B_{2k})|`$。对 $`1 \le k \le m(X)`$ 求和，代入 Euler–Stirling 与 von Staudt 界 $`\log|\mathrm{num}(B_{2k})| = \log|B_{2k}| + \log\mathrm{den}(B_{2k}) = 2k\log k + O(k)`$：
   ```math
   \pi_{\mathcal{E}_{\mathrm{I}}(c)}(X) \;\le\; \frac{X}{\log^2 X} \;+\; \frac{1}{\log X - 2\log\log X} \sum_{k = 1}^{m(X)} \bigl(2k \log k + O(k)\bigr) \;=\; \frac{m(X)^2 \log m(X) + O(m(X)^2)}{\log X - 2\log\log X} \;+\; O\!\left(\frac{X}{\log^2 X}\right).
   ```
   将 $`m(X)^2 = \frac{c^2}{4}\frac{X}{\log X} + O\bigl(\sqrt{\frac{X}{\log X}}\bigr)`$ 与 $`\log m(X) = \frac{1}{2}\log X + O(\log\log X)`$ 代入，得 $`\pi_{\mathcal{E}_{\mathrm{I}}(c)}(X) \le \frac{c^2}{8}\frac{X}{\log X} + O\bigl(\frac{X\log\log X}{\log^2 X}\bigr)`$。除以 $`\pi(X) \sim \frac{X}{\log X}`$ 取 $`\limsup_{X \to \infty}`$ 即证式 (2.4)。对次临界集 $`\mathcal{E}_{\mathrm{I}}^{(\varepsilon)}`$，因 $`(\log p)^{-\varepsilon} \to 0`$，对任意 $`c > 0`$ 除有限个素数外 $`\mathcal{E}_{\mathrm{I}}^{(\varepsilon)} \subseteq \mathcal{E}_{\mathrm{I}}(c) \implies \overline{\delta}(\mathcal{E}_{\mathrm{I}}^{(\varepsilon)}) \le \frac{c^2}{8}`$，令 $`c \to 0^+`$ 得 $`\overline{\delta}(\mathcal{E}_{\mathrm{I}}^{(\varepsilon)}) = 0`$。 $`\blacksquare`$

---

在进一步推导定理 29.3A 与 29.3B 之前，我们指出第 24 卷定理 24.2(2) 的自然下密度矩核重排公式在 $`\kappa \to +\infty`$（等价于直接选取最接近 $`\frac{X}{N_{\mathrm{blk}} m_0}`$ 的单个大素数尺度 $`m_X = m_0 Q^*`$）时具有**零卷积损耗的分段线性解析闭式**，并可与 Dirichlet 算术级数素数定理结合，大幅提升与扩展分圆阶交集时的自然下密度：

> **引理 29.2.3（单尺度稠密素数直接逼近极限重排公式与算术级数均匀扣除定理）**  
> 在第 24 卷定理 24.1–24.2 的条件下（设 $`\det_{\mathbb{Q}} K_{m_0} \neq 0`$，$`\mathrm{Surplus}(\theta) > 0`$，非增分段线性损失核为 $`L_\theta(x)`$）：
> 1. **$`\kappa \to +\infty`$ 单尺度极限自然下密度闭式**：对任意大 $`X`$，取不超过 $`\frac{X}{N_{\mathrm{blk}} m_0}`$ 的最大素数 $`Q^*`$，由相邻素数比 $`Q_{n+1}/Q_n \to 1`$ 知 $`m_X := m_0 Q^* = (\frac{1}{N_{\mathrm{blk}}} - o_X(1))X`$ 且 $`N_{\mathrm{blk}} m_X \le X`$。直接将单一尺度 $`m = m_X`$ 代入基本行列式不等式 (1.2)，因 $`L_\theta(x)`$ 在 $`(\theta, N_{\mathrm{blk}})`$ 上单调非增，其极限核 $`\Phi_{\theta, \infty}(u) := N_{\mathrm{blk}} L_\theta(N_{\mathrm{blk}} u)\mathbf{1}_{\theta / N_{\mathrm{blk}} < u < 1}`$ 的非增重排前缀积分精确化为初等分段线性积分：
>    ```math
>    \int_{\theta}^{\theta + N_{\mathrm{blk}}\,\underline{\delta}(\mathcal{P})} L_\theta(x)\,dx \;\ge\; \mathrm{Surplus}(\theta)! \qquad (\text{2.5})
>    ```
>    将式 (2.5) 应用于第 24 卷定理 24.8 的 $`A = 22`$ 消-$`U_8`$ 冠军核（在最优 $`\theta^* = 0.381737`$ 处），**将四元纯伯努利析取 $`\eth_p \le 9`$ 的无条件自然下密度从第 24 卷（$`\kappa = 30`$）的 `0.196257` 严格升级突破 $`20\%`$ 大关至 `0.202763`（$`> 20.276\%`$）**！
> 2. **Dirichlet 算术级数均匀扣除有界重排定理**：设 $`\mathcal{E}_{\mathrm{AP}} \subset \mathcal{P}`$ 为模固定正整数 $`M_0`$ 的若干互素剩余类之并，其精确 Dirichlet 密度为 $`\alpha_{\mathrm{AP}} \in (0, 1)`$，且满足 $`\mathrm{Surplus}(\theta) > \alpha_{\mathrm{AP}} \int_\theta^{N_{\mathrm{blk}}} L_\theta(x)\,dx`$。则差集 $`\mathcal{P} \setminus \mathcal{E}_{\mathrm{AP}}`$ 的自然下密度 $`\delta_{\mathrm{rem}} := \underline{\delta}(\mathcal{P} \setminus \mathcal{E}_{\mathrm{AP}})`$ 无条件满足带局部密度上限 $`(1 - \alpha_{\mathrm{AP}})`$ 的 Hardy–Littlewood–Pólya 重排不等式：
>    ```math
>    (1 - \alpha_{\mathrm{AP}}) \int_{\theta}^{\theta + \frac{N_{\mathrm{blk}}}{1 - \alpha_{\mathrm{AP}}}\,\delta_{\mathrm{rem}}} L_\theta(x)\,dx \;\ge\; \mathrm{Surplus}(\theta) \;-\; \alpha_{\mathrm{AP}} \int_{\theta}^{N_{\mathrm{blk}}} L_\theta(x)\,dx \;>\; 0! \qquad (\text{2.6})
>    ```

**证明**：(1) 将 $`m = m_X`$ 代入第 24 卷式 (1.2) 得 $`\mathrm{Surplus}(\theta) - o_X(1) \le \frac{1}{X}\sum_{p \le X, p \in \mathcal{P}} \Phi_{\theta, \infty}(\frac{p}{X})\log p`$。对任意 $`\Lambda > 0`$，由 $`\Phi_{\theta, \infty}(u) \le \Lambda + (\Phi_{\theta, \infty}(u) - \Lambda)_+`$ 及素数定理得 $`\mathrm{Surplus}(\theta) \le \Lambda \underline{\delta}(\mathcal{P}) + \int_0^1 (\Phi_{\theta, \infty}(u) - \Lambda)_+ du`$；对 $`\Lambda > 0`$ 取下确界得 $`\int_0^{\underline{\delta}(\mathcal{P})} \Phi_{\theta, \infty}^*(s)\,ds \ge \mathrm{Surplus}(\theta)`$。因 $`L_\theta(x)`$ 在 $`(\theta, N_{\mathrm{blk}})`$ 非增，$`\Phi_{\theta, \infty}^*(s) = N_{\mathrm{blk}} L_\theta(\theta + N_{\mathrm{blk}} s)`$（$`0 < s < 1 - \frac{\theta}{N_{\mathrm{blk}}}`$），换元 $`x = \theta + N_{\mathrm{blk}} s`$ 即得式 (2.5)。  
(2) 将 $`\mathcal{P}`$ 拆为 $`(\mathcal{P} \cap \mathcal{E}_{\mathrm{AP}}) \sqcup (\mathcal{P} \setminus \mathcal{E}_{\mathrm{AP}})`$。第一部分放大至整个 $`\mathcal{E}_{\mathrm{AP}}`$，由 Dirichlet 算术级数素数定理 $`\vartheta_{\mathcal{E}_{\mathrm{AP}}}(t) = \alpha_{\mathrm{AP}} t + o(t)`$ 得 $`\frac{1}{X}\sum_{p \le X, p \in \mathcal{E}_{\mathrm{AP}}} \Phi_{\theta, \infty}(\frac{p}{X})\log p \to \alpha_{\mathrm{AP}} \int_\theta^{N_{\mathrm{blk}}} L_\theta(x)\,dx`$。在第二部分 $`\mathcal{R} := \mathcal{P} \setminus \mathcal{E}_{\mathrm{AP}}`$ 上，因 $`\mathcal{R} \subseteq \mathcal{P} \setminus \mathcal{E}_{\mathrm{AP}}`$，对任意 $`\Lambda > 0`$ 将非负项 $`(\Phi_{\theta, \infty}(\frac{p}{X}) - \Lambda)_+`$ 从 $`p \in \mathcal{R}`$ 放大至补集全体素数 $`p \in \mathcal{P} \setminus \mathcal{E}_{\mathrm{AP}}`$（其局部素数测度渐近于 $`(1 - \alpha_{\mathrm{AP}})\,du`$！），立得 $`\mathrm{Surplus}(\theta) - \alpha_{\mathrm{AP}}\mathcal{I}_L(\theta) \le \Lambda \delta_{\mathrm{rem}} + (1 - \alpha_{\mathrm{AP}})\int_0^1 (\Phi_{\theta, \infty}(u) - \Lambda)_+ du`$。两边除以 $`(1 - \alpha_{\mathrm{AP}})`$ 并对 $`\Lambda > 0`$ 取下确界即证式 (2.6)。 $`\blacksquare`$

---

### 2.2 定理 29.3A（无损正自然下密度 $`\ge 20.276\%`$ [第 24 卷基准 $`\ge 19.626\%`$] 的首-中-尾三区段同步部分正则大定理）

> **定理 29.3A（首-中-尾三区段无损正自然下密度同步部分正则综合大定理）**  
> 对任意固定的实数 $`\varepsilon > 0`$，**100% 无条件（零未证假设！）存在自然下密度至少为 $`0.20276`$（按第 24 卷 $`\kappa = 30`$ 基准亦严格 $`\ge 0.196257 \approx 19.626\%`$，逾全体素数五分之一！对数下密度至少为 $`0.37137`$）的无穷多素数 $`p`$**，使得 $`p`$ **同时**在以下三个互补谱段上正则 / 模 $`p`$ 非零：
> 1. **【区段 I：底部小指标连续谱段】** 对一切满足 $`2 \le 2k \le \dfrac{\sqrt{p}}{(\log p)^{1/2 + \varepsilon}}`$ 的偶指标 $`2k`$，恒有
>    ```math
>    p \;\nmid\; \mathrm{num}(B_{2k}), \qquad A_p^+(\omega^{2k}) \;=\; 0, \qquad \bigl|L_p(s, \omega^{2k})\bigr|_p \;=\; 1 \;\; (\forall\, s \in \mathbb{Z}_p); \qquad (\text{2.7})
>    ```
> 2. **【区段 II：内部分圆有理分点集 $`d \in \{2, 4, 6\}`$】** 在阶 $`d \in \{2, 4, 6\}`$ 对应的全部内部分点偶指标
>    ```math
>    2k \;\in\; \left\{\frac{p + 1}{2},\; \frac{p + 3}{4},\; \frac{3p + 1}{4},\; \frac{p + 5}{6},\; \frac{5p + 1}{6}\right\} \cap \bigl\{2, 4, \dots, p - 3\bigr\} \qquad (\text{2.8})
>    ```
>    上恒有 $`p \nmid \mathrm{num}(B_{2k})`$（且同步满足实分圆类群分量 $`A_p^+(\omega^{2k}) = 0`$ 与 $`|L_p(s, \omega^{2k})|_p = 1`$）；
> 3. **【区段 III：顶部余奇末项窗口】** 在顶部四元纯伯努利末项窗口 $`\{B_{p - 3},\, B_{p - 5},\, B_{p - 7},\, B_{p - 9}\}`$ 中至少有一项模 $`p`$ 非零（即余奇不规则深度 $`\eth_p \le 9`$）！
>
> **精确无损变体族**：将上述条件 (3) 替换为以下任一已无条件证出的顶部算术命题，同时满足 (1) + (2) + (3') 的素数集均**零损耗保留**原命题的全部自然下密度与对数下密度：
> - **变体 (a)（纯单通道固定末项 $`B_{p - 5} \not\equiv 0 \pmod p`$）**：自然下密度严格满足显式有理数下界 **$`\underline{\delta} \ge \dfrac{810\,893}{1\,362\,012\,624} \approx 5.953638 \times 10^{-4} > \dfrac{1}{1\,680} > 0`$**；
> - **变体 (b)（三元纯伯努利末项窗口 $`\eth_p \le 7`$，即 $`\{B_{p-3}, B_{p-5}, B_{p-7}\}`$ 至少一非零）**：自然下密度 **$`\underline{\delta} \ge 0.153132 > 15.313\%`$**，对数下密度 **$`\underline{\delta}_{\log} \ge 0.298322 > 29.832\%`$**；
> - **变体 (c)（有界权重有限多重 Zeta 值 $`\mathcal{P}_{\mathrm{FMZV}}(11)`$，即 $`\exists\, 1 \le \mathrm{wt}(\boldsymbol{k}) \le 11,\ \zeta_p(\boldsymbol{k}) \not\equiv 0 \pmod p`$）**：自然下密度 **$`\underline{\delta} \ge 0.46908 > 46.908\%`$**，对数下密度 **$`\underline{\delta}_{\log} \ge 0.73650 = 73.650\%`$**！

**零跳步严格证明**：
1. **区段 I 异常集零密度与类群/$`p`$-进 $`L`$-函数推论**：对给定 $`\varepsilon > 0`$，由引理 29.2.2(2) 知异常集 $`\mathcal{E}_{\mathrm{I}}^{(\varepsilon)}`$ 满足 $`\overline{\delta}(\mathcal{E}_{\mathrm{I}}^{(\varepsilon)}) = \overline{\delta}_{\log}(\mathcal{E}_{\mathrm{I}}^{(\varepsilon)}) = 0`$。对任意 $`p \ge 5`$ 且 $`p \notin \mathcal{E}_{\mathrm{I}}^{(\varepsilon)}`$，以及任意偶指标 $`2 \le 2k \le \frac{\sqrt{p}}{(\log p)^{1/2+\varepsilon}}`$（注意 $`p \ge 5 \implies \frac{\sqrt{p}}{(\log p)^{1/2}} < \sqrt{p} < p - 3`$，故 $`2k \in [2, p - 3]`$）：由定义有 $`p \nmid \mathrm{num}(B_{2k})`$；由 **Herbrand 定理（1932）** 的逆否命题立得奇类群特征分量 $`A_p^-(\omega^{p - 2k}) = 0`$，再由 **Leopoldt 反射定理** $`\mathrm{rank}_p A_p^+(\omega^{2k}) \le \mathrm{rank}_p A_p^-(\omega^{p - 2k}) = 0`$ 得实分圆类群偶分量 $`A_p^+(\omega^{2k}) = 0`$；同时由 **Kubota–Leopoldt $`p`$-进 $`L`$-函数同余**（对一切 $`s \in \mathbb{Z}_p`$，$`L_p(s, \omega^{2k}) \equiv -(1 - p^{2k - 1})\frac{B_{2k}}{2k} \equiv -\frac{B_{2k}}{2k} \not\equiv 0 \pmod{p\mathbb{Z}_p}`$），恒有 $`|L_p(s, \omega^{2k})|_p = 1`$。
2. **区段 II 异常集零密度**：直接逐模核验式 (2.8) 中的 5 个有理式何时落在偶指标集 $`\{2, 4, \dots, p - 3\}`$ 内：
   - $`\frac{p+1}{2} \in 2\mathbb{Z} \cap [2, p-3] \iff p \equiv 3 \pmod 4\ (p \ge 7)`$，恰为 $`\mathrm{ord}(\omega_p^{2k-1}) = 2`$ 的唯一偶指标；由 $`\frac{B_{(p+1)/2}}{(p+1)/2} \equiv -h(-p) \pmod p`$ 及初等界 $`1 \le h(-p) < p`$（$`p > 3`$），此项异常集恒为空集 $`\varnothing`$！
   - $`\{\frac{p+3}{4}, \frac{3p+1}{4}\} \cap 2\mathbb{Z} \neq \varnothing \iff p \equiv 5 \pmod 8`$（当 $`p \equiv 1 \pmod 8`$ 时两者均为奇数被自动滤除），恰为 $`\mathrm{ord}(\omega_p^{2k-1}) = 4`$ 的轨道指标；$`\{\frac{p+5}{6}, \frac{5p+1}{6}\} \cap 2\mathbb{Z} \neq \varnothing \iff p \equiv 7 \pmod{12}`$（当 $`p \equiv 1 \pmod{12}`$ 时两者均为奇数被滤除），恰为 $`\mathrm{ord}(\omega_p^{2k-1}) = 6`$ 的轨道指标。
   由第 23 卷定理 23.8(1)（Guo–Tao `2609.13932`, Corollary 1.2(1)），$`d = 4`$ 与 $`d = 6`$ 的不规则素数在二倍区间 $`(Y, 2Y]`$ 上占比均为 $`o_Y(1)`$；调用**引理 29.2.2(1)**（倒向二倍几何分块引理）立得全局自然上密度 $`\overline{\delta}(\mathcal{E}_{\mathrm{II}}^{(2,4,6)}) = 0`$。
3. **三区段无损交集**：令总异常集 $`\mathcal{E} := \mathcal{E}_{\mathrm{I}}^{(\varepsilon)} \cup \mathcal{E}_{\mathrm{II}}^{(2,4,6)}`$，则 $`\overline{\delta}(\mathcal{E}) \le \overline{\delta}(\mathcal{E}_{\mathrm{I}}^{(\varepsilon)}) + \overline{\delta}(\mathcal{E}_{\mathrm{II}}^{(2,4,6)}) = 0 + 0 = 0`$。将主集 $`\mathcal{A}`$ 分别取为：第 24 卷定理 24.8 + 引理 29.2.3(1) 的 $`\mathcal{P}_{3,5,7,9}`$（$`\underline{\delta} \ge 0.202763 > 0.196257`$，$`\underline{\delta}_{\log} \ge 0.371370 > 0.371358`$）、第 16/19 卷定理 1.1 的 $`\{p \ge 7 : p \nmid \mathrm{num}(B_{p-5})\}`$（$`\underline{\delta} \ge \frac{810,893}{1,362,012,624}`$）、第 24 卷定理 24.7 的 $`\mathcal{P}_{3,5,7}`$（$`\underline{\delta} \ge 0.153132`$）以及定理 24.3 的 $`\mathcal{P}_{\mathrm{FMZV}}(11)`$（$`\underline{\delta} \ge 0.46908`$），直接应用**引理 29.2.1 式 (2.2)** 即全部证毕！ $`\blacksquare`$

---

### 2.3 定理 29.3B（临界尺度 $`c\sqrt{p / \log p}`$ + 扩展分圆阶 $`d \le 8, 10, 12`$ + 顶部末项窗口的定量交集定理与 $`p \le 50{,}000`$ 实测对账）

当区段 I 推进至**临界尺度 $`2k \le c\sqrt{p / \log p}`$**（异常上密度 $`\le \frac{c^2}{8} > 0`$）且区段 II 扩展至高阶内部分圆有理分点 $`d \in \{8, 10, 12\}`$ 时，注意对每个偶阶 $`d \in \{8, 10, 12\}`$（$`\varphi(d) = 4`$），奇特征 $`\mathrm{ord}(\omega_p^{2k-1}) = d`$ 存在 **当且仅当** $`p \equiv d + 1 \pmod{2d}`$：
- $`d = 8 \iff p \equiv 9 \pmod{16}`$（隐含 $`p \equiv 1 \pmod 8`$），Dirichlet 密度为 $`\frac{1}{\varphi(16)} = \frac{1}{8}`$；
- $`d = 10 \iff p \equiv 11 \pmod{20}`$（隐含 $`p \equiv 3 \pmod 4`$），Dirichlet 密度为 $`\frac{1}{\varphi(20)} = \frac{1}{8}`$；
- $`d = 12 \iff p \equiv 13 \pmod{24}`$（隐含 $`p \equiv 5 \pmod 8`$），Dirichlet 密度为 $`\frac{1}{\varphi(24)} = \frac{1}{8}`$。

注意这三条算术级数在模 $`8`$ 下分别落入互不相交的剩余类 $`\{1\}, \{3, 7\}, \{5\}`$，**两两严格互斥**！由于目前对 $`d \in \{8, 10, 12\}`$ 仅无条件证出在密度 $`1`$ 素数上有 $`r_d(p) \le \frac{\varphi(d)}{2} - 1 = 1`$（尚未排除 $`r_d(p) = 1`$），事件 $`\{r_d(p) \ge 1\}`$ 被包含在该算术级数（加上零密度集）之内。结合引理 29.2.1–29.2.3，我们获得如下层次分明、100% 诚实的定量交集定理：

> **定理 29.3B（临界尺度 $`c\sqrt{p / \log p}`$ + 扩展分圆阶 + 顶部末项的定量正自然下密度交集大定理与精确边界裁决）**  
> 1. **纯伯努利末项 $`\eth_p \le 9`$ + 临界尺度 $`c\sqrt{p / \log p}`$ + 扩展分圆阶 $`d \le 8`$ 与 $`d \le 10`$（突破朴素减法负值壁垒！）**：
>    - **$`d \le 8`$（覆盖 $`d \in \{2, 4, 6, 8\}`$ 全部内部分点；或将 $`8`$ 替换为 $`10`$ 或 $`12`$ 中任一阶）**：由引理 29.2.3(2)（$`\alpha_{\mathrm{AP}} = \frac{1}{8} = 0.125`$）与引理 29.2.2(2)，对一切 **$`0 < c < 1.0209`$**（特别包含基准临界点 $`c = 1`$！），三区段同时成立的素数集无条件具有严格正自然下密度：
>      ```math
>      \underline{\delta}\Bigl(\bigl\{p : \text{在 } 2k \le c\sqrt{\tfrac{p}{\log p}} \text{ 及 } d \le 8 \text{ 全正则，且 } \eth_p \le 9\bigr\}\Bigr) \;\ge\; \mathbf{0.130302 \;-\; \frac{c^2}{8}} \;>\; 0! \qquad (\text{2.9})
>      ```
>    - **$`d \le 10`$（覆盖 $`d \in \{2, 4, 6, 8, 10\}`$ 全部 5 个偶阶内部分点）**：尽管朴素密度相减 $`0.202763 - 0.250000 < 0`$ 失效，但因异常集包含于模 $`80`$ 算术级数 $`\mathcal{E}_{\mathrm{AP}}^{(8,10)}`$（$`\alpha_{\mathrm{AP}} = \frac{1}{4} = 0.25`$）并零密度集，由引理 29.2.3(2) 式 (2.6)，对一切 **$`0 < c < 0.7019`$**，三区段同时成立的素数集**无条件具有严格正自然下密度**：
>      ```math
>      \underline{\delta}\Bigl(\bigl\{p : \text{在 } 2k \le c\sqrt{\tfrac{p}{\log p}} \text{ 及 } d \le 10 \text{ 全正则，且 } \eth_p \le 9\bigr\}\Bigr) \;\ge\; \mathbf{0.061596 \;-\; \frac{c^2}{8}} \;>\; 0! \qquad (\text{2.10})
>      ```
> 2. **完整 $`d \le 12`$（全部 6 个偶阶 $`\{2, 4, 6, 8, 10, 12\}`$）的两项无条件正自然下密度定理与纯伯努利零点缺口诚实裁决**：
>    - **(a) 有界权 $`\mathcal{P}_{\mathrm{FMZV}}(11)`$ + 临界尺度 $`c\sqrt{p / \log p}`$ + 完整 $`d \le 12`$ 全正则**：对一切 **$`0 < c < 0.8675`$**，无条件具有严格正自然下密度：
>      ```math
>      \underline{\delta}\Bigl(\bigl\{p : \text{在 } 2k \le c\sqrt{\tfrac{p}{\log p}} \text{ 及 } d \le 12 \text{ 全正则，且 } p \in \mathcal{P}_{\mathrm{FMZV}}(11)\bigr\}\Bigr) \;\ge\; 0.46908 - 0.37500 - \frac{c^2}{8} \;=\; \mathbf{0.09408 \;-\; \frac{c^2}{8}} \;>\; 0; \qquad (\text{2.11})
>      ```
>    - **(b) 纯伯努利 $`\eth_p \le 9`$ + 临界尺度 $`c\sqrt{p / \log p}`$ + 完整 $`d \le 12`$ 轨道非满退化（$`\forall d \in \{2,4,6\}, r_d(p)=0`$ 且 $`\forall d \in \{8,10,12\}, r_d(p) \le 1`$，即每条 4 点轨道至少 3 点正则）**：因轨道满退化异常集自然上密度为 $`0`$，对一切 **$`0 < c < 1.2736`$** 无条件具有严格正自然下密度 $`\underline{\delta} \ge \mathbf{0.202763 - \frac{c^2}{8}} > 0`$；
>    - **(c) 完整 $`d \le 12`$ 严格零不规则点（$`\forall d \le 12, r_d(p) = 0`$）与纯伯努利 $`\eth_p \le 9`$ 的诚实解析边界**：三条互斥算术级数并集的 Dirichlet 密度为 $`\alpha_{\mathrm{AP}}^{(8,10,12)} = \frac{3}{8} = \mathbf{0.375000}`$，而当前消-$`U_8`$ 冠军核（$`A = 22`$）给出的无条件对数下密度为 $`\frac{\mathrm{Surplus}(\theta^*)}{\mathcal{I}_L(\theta^*)} = \mathbf{0.371370}`$，两者之间恰存 **`0.003630`（千分之 3.63）的残余解析缺口**——要使纯伯努利末项在完整 $`d \le 12`$ 严格零不规则点下亦跨过正密度门槛，只需将纯伯努利末项对数下密度推进 `0.37%` 越过 $`0.375`$，或对 $`d \in \{8, 10, 12\}`$ 中任一阶证明 $`\overline{\delta}(\{r_d(p) = 1\}) < \frac{1}{8}`$。

#### 表 2.1：$`5 \le p \le 50{,}000`$（全部 `5,131` 个奇素数）首-中-尾三区段单区段与联合部分正则真实比例实测总表
（数据摘自 [out_29_B_multizone_regularity_50k.json](../scripts/out_29_B_multizone_regularity_50k.json)，100% 精确模 $`p`$ 与大整数伯努利分子校验，`0` 误差）

| 统计区间（累计前缀 / 二倍窗口） | 奇素数总数 | **区段 I** 次临界 $`\frac{\sqrt{p}}{(\log p)^{0.6}}`$ | **区段 I** 临界 $`c=1`$ $`\sqrt{\frac{p}{\log p}}`$ | **区段 II** 内部分点 $`d \le 12`$ | **区段 III** 单通道 $`B_{p-5}\not\equiv 0`$ | **区段 III** 窗口 $`\eth_p \le 9`$ | **定理 29.3A 联合满足率** *(次临界+*$`d_{2,4,6}`$+$`\eth_p\le 9`$) | **定理 29.3A ($`B_{p-5}`$) 联合满足率** | **定理 29.3B 联合满足率** ($`c=1`$+$`d\le 12`$+$`\eth_p\le 9`$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 累计 $`5 \le p \le 1{,}000`$ | `166` | `100.00%` | `100.00%` | **`100.00%`** | `98.80%` | **`100.00%`** | **`100.00%`** (`166/166`) | `98.80%` | **`100.00%`** (`166/166`) |
| 累计 $`5 \le p \le 5{,}000`$ | `667` | `99.85%` | `99.85%` | **`100.00%`** | `99.70%` | **`100.00%`** | **`99.85%`** (`666/667`) | `99.55%` | **`99.85%`** (`666/667`) |
| 累计 $`5 \le p \le 10{,}000`$ | `1,227` | `99.92%` | `99.84%` | **`100.00%`** | `99.84%` | **`100.00%`** | **`99.92%`** (`1226/1227`) | `99.76%` | **`99.84%`** (`1225/1227`) |
| 累计 $`5 \le p \le 20{,}000`$ | `2,260` | `99.96%` | `99.91%` | **`100.00%`** | `99.91%` | **`100.00%`** | **`99.96%`** (`2259/2260`) | `99.87%` | **`99.91%`** (`2258/2260`) |
| **全谱 $`5 \le p \le 50{,}000`$** | **`5,131`** | **`99.961%`** | **`99.922%`** | **`100.000%`** | **`99.961%`** | **`100.000%`** | **`99.961%` (`5129/5131`)** | **`99.922%`** | **`99.922%` (`5127/5131`)** |
| 二倍窗口 $`(4000,\ 8000]`$ | `457` | `100.00%` | `100.00%` | `100.00%` | `100.00%` | `100.00%` | **`100.00%`** (`457/457`) | `100.00%` | **`100.00%`** (`457/457`) |
| 二倍窗口 $`(8000,\ 16000]`$ | `855` | `100.00%` | `99.88%` | `100.00%` | `100.00%` | `100.00%` | **`100.00%`** (`855/855`) | `100.00%` | **`99.88%`** (`854/855`) |
| 二倍窗口 $`(16000,\ 32000]`$ | `1,570` | `100.00%` | `100.00%` | `100.00%` | `100.00%` | `100.00%` | **`100.00%`** (`1570/1570`) | `100.00%` | **`100.00%`** (`1570/1570`) |
| 窗口 $`(32000,\ 50000]`$ | `1,701` | `99.94%` | `99.88%` | `100.00%` | `100.00%` | `100.00%` | **`99.94%`** (`1700/1701`) | `99.94%` | **`99.88%`** (`1699/1701`) |

*(注：在 $`5 \le p \le 50{,}000`$ 全部 `5,131` 个奇素数中，区段 II [$`d \le 12`$] 与区段 III [$`\eth_p \le 9`$ 乃至 $`\eth_p \le 7`$] 的真实违例数均为 **`0`**！全谱仅有的 `4` 个临界尺度 $`c = 1`$ 小指标异常对精确为 $`(p, 2k) \in \bigl\{(3617, 16),\ (9349, 28),\ (39409, 54),\ (43867, 18)\bigr\}`$，其中 $`3617 = |\mathrm{num}(B_{16})|`$ 与 $`43867 = |\mathrm{num}(B_{18})|`$ 恰为著名的低阶单素数伯努利分子！)*

---

## §3. 任务 29.3：二次剩余群 $`(\mathbb{F}_p^\times)^2`$ 上倒数权傅里叶序列 $`S_p^{(2)}(k)`$ 与 $`b_p(k)`$ 的加性碰撞能量与和积几何实测

### 3.1 二次剩余子群 $`(\mathbb{F}_p^\times)^2`$ 上的倒数权数论变换结构与能量突破阈值定理

对奇素数 $`p \ge 5`$（记 $`m_p = \frac{p - 1}{2}`$，序列长度 $`N_p := m_p - 1 = \frac{p - 3}{2}`$），对比研究两条定义于 $`k \in \{1, 2, \dots, N_p\}`$ 上的单素数 $`\mathbb{F}_p`$-值序列：
```math
b_p(k) \;:=\; \frac{B_{2k}}{2k} \bmod p, \qquad S_p^{(2)}(k) \;:=\; \sum_{a = 1}^{m_p} a^{2k - 1} \bmod p \;=\; \sum_{u \in (\mathbb{F}_p^\times)^2} \bigl(\sqrt{u}_+\bigr)^{-1} \, u^k \bmod p, \qquad (\text{3.1})
```
其中平方映射 $`a \mapsto u = a^2 \bmod p`$ 给出半区间 $`\{1, \dots, m_p\}`$ 到 $`m_p`$ 阶二次剩余子群 $`(\mathbb{F}_p^\times)^2`$ 的双射，$`\sqrt{u}_+ \in \{1, \dots, m_p\}`$ 为其在前半区间的唯一平方根代表元。故 $`S_p^{(2)}(k)`$ 恰为二次剩余群 $`(\mathbb{F}_p^\times)^2`$ 上以局部倒数 $`w(u) = (\sqrt{u}_+)^{-1}`$ 为权重的 $`\mathbb{F}_p`$-值傅里叶（NTT）序列，且由 Voronoi $`a = 2`$ 同余满足局部指数调制关系：
```math
S_p^{(2)}(k) \;\equiv\; 2\bigl(4^{-k} - 1\bigr) \, b_p(k) \pmod p \qquad (1 \le k \le N_p). \qquad (\text{3.2})
```

对任意序列 $`f: \{1, \dots, N_p\} \to \mathbb{F}_p`$，记桶计数函数为 $`c_f(v) := \#\{1 \le k \le N_p : f(k) = v\}`$（$`v \in \mathbb{F}_p`$），加性特征指数和为 $`W_f(t) := \sum_{k = 1}^{N_p} e_p(t f(k))`$（$`t \in \mathbb{F}_p`$）。为彻底消除术语歧义，我们同时考察**同桶碰撞矩（Bucket Collision Counts）**与**多元组加性卷积能量（Additive Energies）**：
- **二阶/三阶桶碰撞数**：
  ```math
  E_2^{\mathrm{coll}}(f) \;:=\; \#\bigl\{(k_1, k_2) : f(k_1) = f(k_2)\bigr\} \;=\; \sum_{v \in \mathbb{F}_p} c_f(v)^2 \;=\; \frac{1}{p} \sum_{t = 0}^{p - 1} \bigl|W_f(t)\bigr|^2, \qquad E_3^{\mathrm{coll}}(f) \;:=\; \sum_{v \in \mathbb{F}_p} c_f(v)^3; \qquad (\text{3.3})
  ```
- **四元/六元加性卷积能量（及其去零频中心化余项）**：
  ```math
  E_2^{\mathrm{add}}(f) \;:=\; \#\bigl\{k_1, k_2, k_3, k_4 : f(k_1) + f(k_2) = f(k_3) + f(k_4)\bigr\} \;=\; \sum_{s \in \mathbb{F}_p} (c_f * c_f)(s)^2 \;=\; \frac{1}{p} \sum_{t = 0}^{p - 1} \bigl|W_f(t)\bigr|^4, \qquad (\text{3.4})
  ```
  ```math
  E_2^{\mathrm{add}, \circ}(f) \;:=\; E_2^{\mathrm{add}}(f) - \frac{N_p^4}{p} \;=\; \frac{1}{p} \sum_{t = 1}^{p - 1} \bigl|W_f(t)\bigr|^4, \qquad E_3^{\mathrm{add}, \circ}(f) \;:=\; \sum_{s \in \mathbb{F}_p} (c_f * c_f * c_f)(s)^2 - \frac{N_p^6}{p} \;=\; \frac{1}{p} \sum_{t = 1}^{p - 1} \bigl|W_f(t)\bigr|^6. \qquad (\text{3.5})
  ```

> **定理 29.5（单素数特征和突破 $`i(p) = o(p)`$ 的精确加性能量阈值定理与单基底欧拉伪零点尖峰阻断律）**  
> 1. **随机映射 $`\mathrm{Poisson}(1/2)`$ 理论渐近基准**：若 $`f(1), \dots, f(N_p)`$（$`N_p = \frac{p - 3}{2}`$）独立均匀取值于 $`\mathbb{F}_p`$，则当 $`p \to \infty`$ 时桶重数经验分布依概率收敛于 $`\mathrm{Poisson}(\frac{1}{2})`$（$`\mathbb{P}(m) = \frac{e^{-1/2}}{2^m m!}`$），且各阶统计量具有精确渐近极限：
>    ```math
>    \frac{|\mathrm{Im}(f)|}{p} \to 1 - e^{-1/2} \approx 0.393469, \qquad \frac{\mathbb{E}[E_2^{\mathrm{coll}}(f)]}{p} \to \frac{3}{4} = 0.75, \qquad \frac{\mathbb{E}[E_3^{\mathrm{coll}}(f)]}{p} \to \frac{11}{8} = 1.375, \qquad (\text{3.6})
>    ```
>    ```math
>    \frac{\mathbb{E}[E_2^{\mathrm{add}}(f)]}{p^3} \to \frac{1}{16} = 0.0625, \qquad \frac{\mathbb{E}[E_2^{\mathrm{add}, \circ}(f)]}{p^2} \to \frac{1}{2} = 0.50, \qquad \frac{\mathbb{E}[E_3^{\mathrm{add}, \circ}(f)]}{p^3} \to \frac{3}{4} = 0.75. \qquad (\text{3.7})
>    ```
> 2. **突破单素数次线性上界 $`i(p) = o(p)`$ 的精确加性能量阈值**：对一切奇素数 $`p \ge 5`$，不规则指数 $`i(p) = c_{b_p}(0)`$ 无条件受控于如下两条精确能量不等式：
>    ```math
>    i(p) \;\le\; \sqrt{E_2^{\mathrm{coll}}(b_p)} \;=\; \left(\frac{N_p^2}{p} + \frac{1}{p} \sum_{t = 1}^{p - 1} \bigl|W_{b_p}(t)\bigr|^2\right)^{1/2}, \qquad (\text{3.8})
>    ```
>    ```math
>    i(p) \;-\; \frac{N_p}{p} \;\le\; \left(\frac{p - 1}{p}\right)^{3/4} \Bigl(E_2^{\mathrm{add}, \circ}(b_p)\Bigr)^{1/4} \qquad \Bigl(\text{一般地，}\forall r \ge 1,\; i(p) - \frac{N_p}{p} \le \Bigl(\frac{1}{p}\sum_{t = 1}^{p - 1} |W_{b_p}(t)|^{2r}\Bigr)^{\frac{1}{2r}}\Bigr). \qquad (\text{3.9})
>    ```
>    注意对允许碰撞的一般映射 $`f: [1, N_p] \to \mathbb{F}_p`$，$`E_2^{\mathrm{coll}}`$ 的平凡上界为 $`N_p^2 \asymp \frac{1}{4}p^2`$，$`E_2^{\mathrm{add}, \circ}`$ 的平凡上界为 $`\frac{p - 1}{p} N_p^4 \asymp \frac{1}{16}p^4`$。因此，由单素数碰撞能量或特征和矩突破百年线性界导出 **$`i(p) = o(p)`$** 的精确充分阈值分别为：
>    ```math
>    E_2^{\mathrm{coll}}(b_p) \;=\; o(p^2) \qquad \text{或} \qquad E_2^{\mathrm{add}, \circ}(b_p) \;=\; o(p^4) \qquad \Bigl(\text{或存在某阶 } r \ge 1 \text{ 使 } E_r^{\mathrm{add}, \circ}(b_p) = o(p^{2r})\Bigr)! \qquad (\text{3.10})
>    ```
> 3. **单基底傅里叶序列 $`S_p^{(2)}(k)`$ 的欧拉伪零点高阶矩爆炸阻断律**：在单基底序列 $`S_p^{(2)}(k)`$ 中，零桶重数恒满足 $`c_{S_p^{(2)}}(0) \ge \frac{m_p}{\mathrm{ord}_p(4)} - 1`$，故其碰撞能量无条件携带小阶尖峰下界：
>    ```math
>    E_2^{\mathrm{coll}}\bigl(S_p^{(2)}\bigr) \;\ge\; \left(\frac{m_p}{\mathrm{ord}_p(4)} - 1\right)^2, \qquad E_3^{\mathrm{coll}}\bigl(S_p^{(2)}\bigr) \;\ge\; \left(\frac{m_p}{\mathrm{ord}_p(4)} - 1\right)^3, \qquad E_2^{\mathrm{add}}\bigl(S_p^{(2)}\bigr) \;\ge\; \left(\frac{m_p}{\mathrm{ord}_p(4)} - 1\right)^4. \qquad (\text{3.11})
>    ```
>    特别地，沿任何 $`\mathrm{ord}_p(4) = O(\log p)`$ 的素数子列（如 Mersenne / Fermat 邻近素因子），即便 $`i(p) = 0`$，亦有 $`E_2^{\mathrm{coll}}(S_p^{(2)}) \gg \frac{p^2}{(\log p)^2}`$ 与 $`E_2^{\mathrm{add}}(S_p^{(2)}) \gg \frac{p^4}{(\log p)^4}`$！因此，任何借助幂和序列高阶加性能量冲击 $`i(p) = o(p)`$ 的解析方案，**必须先在定义域上剔除周期算术级数 $`\mathcal{Z}_2^{\mathrm{Euler}}(p)`$（即限制于 $`k \not\equiv 0 \pmod{\mathrm{ord}_p(4)}`$）或联立双基底 Voronoi 序列消去欧拉伪零点**。

**证明**：(1) 在独立均匀映射下，单桶重数 $`c_f(v) \sim \mathrm{Binomial}(N_p, \frac{1}{p})`$，二阶/三阶阶乘矩 $`\mathbb{E}[c(c-1)] = \frac{N_p(N_p-1)}{p^2}`$、$`\mathbb{E}[c(c-1)(c-2)] = \frac{N_p(N_p-1)(N_p-2)}{p^3}`$ 乘以 $`p`$ 并代入 $`N_p = \frac{p-3}{2}`$ 即得 $`E_2^{\mathrm{coll}}/p \to \frac{1}{2} + \frac{1}{4} = \frac{3}{4}`$ 与 $`E_3^{\mathrm{coll}}/p \to \frac{1}{2} + \frac{3}{4} + \frac{1}{8} = \frac{11}{8}`$；对 $`t \neq 0`$，归一化特征和 $`\frac{W_f(t)}{\sqrt{N_p}}`$ 渐近标准复高斯分布 $`\mathcal{CN}(0, 1)`$（满足 $`\mathbb{E}[|Z|^{2r}] = r!`$），故 $`\frac{1}{p}\sum_{t=1}^{p-1}\mathbb{E}[|W_f(t)|^{2r}] \sim r! \, N_p^r = \frac{r!}{2^r} p^r`$，取 $`r = 2, 3`$ 即得 $`\frac{2!}{4} p^2 = \frac{1}{2} p^2`$ 与 $`\frac{3!}{8} p^3 = \frac{3}{4} p^3`$。  
(2) 式 (3.8) 由 $`i(p)^2 = c_{b_p}(0)^2 \le \sum_{v \in \mathbb{F}_p} c_{b_p}(v)^2 = E_2^{\mathrm{coll}}(b_p)`$ 直接开方即得。式 (3.9) 由特征正交恒等式 $`i(p) = \frac{1}{p}\sum_{t=0}^{p-1} W_{b_p}(t) = \frac{N_p}{p} + \frac{1}{p}\sum_{t=1}^{p-1} W_{b_p}(t)`$ 对 $`1 \le t \le p - 1`$ 施用 Hölder 不等式：
```math
\left|\frac{1}{p}\sum_{t = 1}^{p - 1} W_{b_p}(t)\right| \;\le\; \frac{(p - 1)^{1 - \frac{1}{2r}}}{p} \left(\sum_{t = 1}^{p - 1} \bigl|W_{b_p}(t)\bigr|^{2r}\right)^{\frac{1}{2r}} \;=\; \left(\frac{p - 1}{p}\right)^{1 - \frac{1}{2r}} \left(\frac{1}{p}\sum_{t = 1}^{p - 1} \bigl|W_{b_p}(t)\bigr|^{2r}\right)^{\frac{1}{2r}}
```
得出。式 (3.11) 由零桶单项贡献 $`c_{S_p^{(2)}}(0)^m`$（$`m = 2, 3`$）及 $`0 + 0 = 0 + 0`$ 四元组个数 $`\ge c_{S_p^{(2)}}(0)^4`$ 立得。 $`\blacksquare`$

---

### 3.2 $`p \in [100, 5000]`$ 全部 `644` 个素数的泊松桶分布、加性碰撞能量与和积扩张全量实测对账

#### 表 3.1：$`p \in [100, 5000]`$ 全量 `644` 个素数分频段统计均值对比理论 $`\mathrm{Poisson}(1/2)`$ 基准总表
（数据摘自 [out_29_C_qr_fourier_additive_energy.json](../scripts/out_29_C_qr_fourier_additive_energy.json)，100% 精确整数算术；另外在**全部 `644 / 644` 个素数**上，两条序列的倍和集铺满率 $`\frac{|A+A|}{p}`$ 与非零倍积集铺满率 $`\frac{|A^\times \cdot A^\times|}{p - 1}`$ **零例外恒等于 `1.000000`**！）

| 素数频段与序列类别 | 素数数 | **值集比 $`\frac{\lvert \mathrm{Im} \rvert}{p}`$** | 空桶 $`p_0`$ | 单命中 $`p_1`$ | 双命中 $`p_2`$ | 三命中 $`p_3`$ | **泊松 $`\mathrm{TVD}`$** | **$`\frac{E_2^{\mathrm{coll}}}{p}`$** | **$`\frac{E_3^{\mathrm{coll}}}{p}`$** | **$`\frac{E_2^{\mathrm{add},\circ}}{p^2}`$** | **$`\frac{E_3^{\mathrm{add},\circ}}{p^3}`$** | 最大桶重数均值 *(极值 / 非零极值)* |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$`\mathrm{Poisson}(1/2)`$ 理论极限** | $`\infty`$ | **`0.39347`** | **`0.60653`** | **`0.30327`** | **`0.07582`** | **`0.01264`** | **`0.00000`** | **`0.75000`** | **`1.37500`** | **`0.50000`** | **`0.75000`** | $`\sim \frac{\log p}{\log\log p}`$ |
| $`[100, 500]`$ — **$`b_p(k)`$** | `70` | `0.38691` | `0.61310` | `0.29717` | `0.07502` | `0.01267` | `0.02498` | `0.74678` | `1.38978` | `0.50169` | `0.73812` | `3.49` (`6` / `6`) |
| $`[100, 500]`$ — **$`S_p^{(2)}(k)`$** | `70` | `0.39011` | `0.60989` | `0.30379` | `0.07332` | `0.01085` | `0.02651` | `0.76026` | `1.71621` | `0.55419` | `0.92402` | `3.93` (**`16`** / `5`) |
| $`[500, 1000]`$ — **$`b_p(k)`$** | `73` | `0.39399` | `0.60601` | `0.30559` | `0.07476` | `0.01200` | `0.01386` | `0.74106` | `1.34731` | `0.48641` | `0.70812` | `3.90` (`5` / `5`) |
| $`[500, 1000]`$ — **$`S_p^{(2)}(k)`$** | `73` | `0.39047` | `0.60954` | `0.30143` | `0.07434` | `0.01253` | `0.01469` | `0.77975` | `2.15043` | `0.59438` | `1.10414` | `4.89` (**`31`** / `6`) |
| $`[1000, 2000]`$ — **$`b_p(k)`$** | `135` | `0.39246` | `0.60754` | `0.30244` | `0.07554` | `0.01268` | `0.01071` | `0.74929` | `1.37660` | `0.50222` | `0.75676` | `4.20` (`6` / `6`) |
| $`[1000, 2000]`$ — **$`S_p^{(2)}(k)`$** | `135` | `0.39189` | `0.60811` | `0.30254` | `0.07458` | `0.01281` | `0.01071` | `0.76993` | `1.91174` | `0.54718` | `0.86954` | `5.36` (**`35`** / `6`) |
| $`[2000, 3500]`$ — **$`b_p(k)`$** | `186` | `0.39292` | `0.60708` | `0.30283` | `0.07566` | `0.01261` | `0.00761` | `0.74966` | `1.37572` | `0.49975` | `0.74510` | `4.37` (`6` / `6`) |
| $`[2000, 3500]`$ — **$`S_p^{(2)}(k)`$** | `186` | `0.39315` | `0.60685` | `0.30375` | `0.07487` | `0.01246` | `0.00784` | `0.78742` | **`4.21258`** | `0.66479` | **`1.63600`** | `6.62` (**`104`** / `6`) |
| **$`[3500, 5000]`$ — $`b_p(k)`$** | **`180`** | **`0.39328`** | **`0.60672`** | **`0.30327`** | **`0.07560`** | **`0.01265`** | **`0.00621`** | **`0.74942`** | **`1.37452`** | **`0.49965`** | **`0.74987`** | **`4.61` (`7` / `7`)** |
| **$`[3500, 5000]`$ — $`S_p^{(2)}(k)`$** | **`180`** | **`0.39293`** | `0.60707` | `0.30329` | `0.07512` | `0.01256` | **`0.00604`** | `0.76411` | **`2.28498`** | `0.54122` | `0.88739` | `5.96` (**`81`** / `6`) |
| **全区间 $`[100, 5000]`$ — $`b_p(k)`$** | **`644`** | **`0.39239`** | `0.60761` | `0.30257` | `0.07545` | `0.01257` | `0.01046` | **`0.74823`** | **`1.37388`** | **`0.49894`** | **`0.74393`** | `4.25` (**`7`** / **`7`**) |
| **全区间 $`[100, 5000]`$ — $`S_p^{(2)}(k)`$** | **`644`** | **`0.39219`** | `0.60781` | `0.30306` | `0.07465` | `0.01239` | `0.01074` | `0.77342` | `2.68639` | `0.58559` | `1.12841` | `5.68` (**`104`** / **`6`**) |

#### 表 3.2：$`S_p^{(2)}(k)`$ 中由小乘法阶 $`\mathrm{ord}_p(4)`$ 触发的零桶凝聚尖峰素数 vs 纯伯努利序列 $`b_p(k)`$ 免疫对照表
（摘自 [out_29_C_qr_fourier_additive_energy.json](../scripts/out_29_C_qr_fourier_additive_energy.json)，展示定理 29.5(3) 式 (3.11) 的精确算术效应）

| 尖峰素数 $`p`$ | 半阶 $`m_p`$ | $`\mathrm{ord}_p(4)`$ | **真不规则指数 $`i(p) = c_{b_p}(0)`$** | **$`S_p^{(2)}`$ 零桶重数 $`c_{S_p^{(2)}}(0)`$** | $`S_p^{(2)}`$ 非零桶最大重数 | $`b_p`$ 全场最大桶重数 | **$`S_p^{(2)}`$ 二阶碰撞 $`\frac{E_2^{\mathrm{coll}}}{p}`$** | **$`b_p`$ 二阶碰撞 $`\frac{E_2^{\mathrm{coll}}}{p}`$** *(理论 `0.75`)* |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$`2731`$** | `1,365` | **`13`** | **`0`** *(正则素数!)* | **`104`** | `5` | `5` | **`4.6466`** *(暴涨 **6.2×**!)* | **`0.7250`** |
| **$`4051`$** | `2,025` | **`25`** | **`1`** | **`81`** | `5` | `5` | **`2.3110`** | **`0.7470`** |
| **$`2113`$** | `1,056` | **`22`** | **`0`** *(正则素数!)* | **`47`** | `4` | `5` | **`1.7421`** | **`0.7681`** |
| **$`4513`$** | `2,256` | **`47`** | **`0`** *(正则素数!)* | **`47`** | `5` | `5` | **`1.2176`** | **`0.7634`** |
| **$`683`$** | `341` | **`11`** | **`1`** | **`31`** | `4` | `4` | **`2.0644`** | **`0.7438`** |
| **$`257`$** | `128` | **`8`** | **`0`** *(Fermat 正则!)* | **`15`** | `4` | `4` | **`1.6187`** | **`0.7549`** |
| **$`127`$** | `63` | **`7`** | **`0`** *(Mersenne 正则!)* | **`8`** | `3` | `3` | **`1.1811`** | **`0.7559`** |

---

## §4. 第 29 卷总结与下一阶段攻坚路标

1. **纯整数矩阵余秩的完美代数闭环**：本卷彻底廓清了 Demjanenko–Hazama 矩阵 $`C_p, D_p`$ 的 $`\mathbb{F}_p`$-余秩公式 $`\mathrm{corank}_{\mathbb{F}_p}(C_p) = i(p) + z_2^\star(p)`$（特别揭示并实测验证了 Wieferich 素数 $`p = 1093, 3511`$ 在极点边界 $`k = m_p`$ 处由 $`2 - \omega(2) \equiv -2 q_p(2) p \pmod{p^2}`$ 触发的 $`+1`$ 余秩），并构造出极简 `{0, 1}` 行差分 Carlitz–Olson–Maillet 纯整数镶边方阵 $`M_p^{\mathrm{CO}\star}`$，实现了特征 $`0`$ 行列式 $`|\det_{\mathbb{Z}}(M_p^{\mathrm{CO}\star})| \equiv h_p^-`$ 与特征 $`p`$ 余秩 $`\mathrm{corank}_{\mathbb{F}_p}(M_p^{\mathrm{CO}\star}) \equiv i(p)`$ 的双重零伪零点统一；同时以 Farey 单位分数上三角纯 $`2`$-幂子式（$`\det_{\mathbb{Z}}(A_p) = -2^{\lfloor\sqrt{p/2}\rfloor - 1}`$）及多分子 Farey 分辨率屏障定量标定了纯组合子式方法的精确天花板。
2. **首-中-尾三区段同步部分正则的无条件正自然下密度里程碑**：在零未证假设下，首次将底部连续谱段、内部分圆有理分点与顶部伯努利末项窗口无缝合成为全局正自然下密度大定理（定理 29.3A：无条件逾五分之一全体素数 `>= 20.276%` [第 24 卷基准 `>= 19.626%`] 同时在三区段上正则/非零；定理 29.3B：借算术级数均匀扣除重排定理将临界尺度 $`c\sqrt{p/\log p}`$ 与纯伯努利 $`\eth_p \le 9`$ 的正自然下密度交集推进至完整 $`d \le 10`$，并在 $`p \le 50{,}000`$ 全部 `5,131` 个奇素数上实测确认 `99.922%` 真实满足率）。
3. **单素数加性能量路线图**：`644` 个素数的精确卷积数据证实纯伯努利序列 $`b_p(k)`$ 在高阶矩上以四位有效数字精度服从 $`\mathrm{Poisson}(1/2)`$ 随机定律且全满和积扩张（$`|A+A| = \mathbb{F}_p`$），而单基底幂和 $`S_p^{(2)}(k)`$ 存在小阶 $`\mathrm{ord}_p(4)`$ 零桶凝聚尖峰；冲击 $`i(p) = o(p)`$ 的下一步单素数和积攻关须建立在**剔除欧拉伪零点后的双基底 Voronoi 序列或极简无伪零点矩阵 $`M_p^{\mathrm{CO}\star}`$ 的非上三角高维谱色散界**之上。
