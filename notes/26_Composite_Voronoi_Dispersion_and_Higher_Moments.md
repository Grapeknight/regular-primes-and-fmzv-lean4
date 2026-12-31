# 第 26 卷：奇无平方因子复合模子区间幂和的普适欧拉乘积同余定理、跨素数 Fejér 相关核 $`\mathcal{K}(p_1, t_1; p_2, t_2)`$ 的全周期 CRT 纤维解耦与色散屏障审计，以及通往 Siegel 密度 $`e^{-1/2}`$ 的全阶零背景二项矩 $`\binom{i(p)}{R}`$ 精确特征和理论

- **生成日期**：2026 年 12 月 29 日（第二十六卷：主攻战役一全量严格证明与精确算术对账稿）
- **独立工作目录**：``（100% 遵守沙箱隔离与零外部修改铁律）
- **验证环境**：`python`（Python 3.12，`sympy` 精确模算术、`numpy` 9-bit 拆分零误差 Bluestein Chirp-$`Z`$ 原始子区间幂和变换、4D 有限域循环卷积 FFT）
- **配套可复现实验脚本与精确 JSON 数据账本**：
  1. **任务 26.1**（`37` 个二/三/四素数奇无平方因子复合模、`12` 类分母 $`D`$、`751` 组 $`(m,k)`$ 含全部极点 $`(p-1)\mid 2k`$ 共 `15,983` 条欧拉乘积同余与 `2,836` 条极点 Fermat 商闭式 **`0` 误差**核验，双素数模 $`M = p_1 p_2`$ 指数和桥接与 Selberg 筛权拓宽收支审计）：[exp26_A_composite_euler_and_sieve_bridge.py](../scripts/exp26_A_composite_euler_and_sieve_bridge.py) $`\to`$ [out_26_A_composite_euler_sieve.json](../scripts/out_26_A_composite_euler_sieve.json)
  2. **任务 26.2**（大公因子素数族 $`\mathcal{S}_D(X) = \{p \in (X,2X] : 2D \mid (p-1)\}`$ 全周期核 CRT 纤维因式分解 `495` 组检验、全频率二阶矩 RMS 精确闭式、带符号 Fejér 纤维还原与全局方差重言式、安全素数对 $`d=1`$ vs 大公因子对短区间核对比、Weyl 移位满秩保持律与高阶 Hölder 矩 $`2s \in \{2,4,6\}`$ 高斯配对对角审计）：[exp26_B_crossprime_crt_dispersion.py](../scripts/exp26_B_crossprime_crt_dispersion.py) $`\to`$ [out_26_B_crossprime_crt_dispersion.json](../scripts/out_26_B_crossprime_crt_dispersion.json)
  3. **任务 26.3**（$`11 \le p \le 10{,}000`$ 全部 `1,225` 个素数端到端原始无权子区间幂和向量 $`\vec{\Psi}_p^{(L)}`$ 零偶然碰撞与第一类 Stirling 数二项矩 $`\binom{i(p)}{R}`$ [$`R=2,3,4,5`$] **`0` 误差**核验、$`\mathbb{F}_p^4`$ 特征卷积验证及 $`p \le 40{,}000`$ 全部 `4,203` 个素数的 Siegel 泊松二项矩与 Bonferroni 交错上下界对账）：[exp26_C_higher_binomial_moments_siegel.py](../scripts/exp26_C_higher_binomial_moments_siegel.py) $`\to`$ [out_26_C_higher_binomial_moments_siegel.json](../scripts/out_26_C_higher_binomial_moments_siegel.json)
  4. **任务 26.3 高阶地标补充**（在首批 $`i(p)=2,3,4,5`$ 地标素数 $`p \in \{157, 491, 617, 12613, 15737, 78233\}`$ 上端到端验证 $`\binom{i(p)}{4} \ge 1, \binom{i(p)}{5} = 1`$ 的纯四维子区间碰撞重构）：[exp26_D_targeted_high_ip_benchmark.py](../scripts/exp26_D_targeted_high_ip_benchmark.py) $`\to`$ [out_26_D_targeted_high_ip.json](../scripts/out_26_D_targeted_high_ip.json)

---

## 0. 全局执行总览：五大核心正定理与等号级定量屏障总表

直击两道百年原题——**“存在无穷多正则素数 $`\exists^\infty p,\, i(p) = 0`$”** 与 **“正则素数渐近密度 $`\lim_{X\to\infty}\frac{\pi_{\mathrm{reg}}(X)}{\pi(X)} = e^{-1/2}`$”**——以及第 22、23 卷锁定的核心前沿问题，本卷建立以下零跳步严格数学定论：

| 攻关任务 | 定理 / 屏障编号与名称 | 核心数学公式与突破实质 | 精确算术校验规模 |
| :--- | :--- | :--- | :---: |
| **任务 26.1**<br>复合模子区间幂和欧拉同余 | **定理 26.1**<br>任意奇无平方因子复合模互素子区间奇幂和的普适欧拉乘积同余与极点 Fermat 商闭式定理 | 对任意奇无平方因子 $`m = p_1\cdots p_r`$、任意 $`p \mid m`$、任意 $`\gcd(m, D) = 1`$ 的分母 $`D \ge 2`$（含 $`D = 2, 4, \ell, \ell^2`$ 及一般合数）与**全宇宙一切 $`k \ge 1`$（含 $`2k > p-3`$ 及极点 $`(p-1)\mid 2k`$，甚至允许 $`D > p`$）**，零例外恒有：<br>$`\Sigma_m^{(D)}(k) \;\equiv\; \prod_{q \mid m,\, q \neq p} \bigl(1 - q^{2k - 1}\bigr) \cdot \Sigma_p^{(D)}(k) \pmod p;`$<br>且在极点 $`k = t m_p`$ 处完全无奇异性，单素数因子精确收敛为 Fermat 商闭式：$`S_p^{(2)}(t m_p) \equiv H_{m_p} \equiv -2 q_p(2),\ \Sigma_p^{(4)}(t m_p) \equiv -3 q_p(2),\ \Sigma_p^{(\ell)}(t m_p) \equiv -\frac{\ell}{2}q_p(\ell),\ \Sigma_p^{(\ell^2)}(t m_p) \equiv -\frac{\ell(2\ell-1)}{2}q_p(\ell) \pmod p`$。 | `37` 个复合模（含 3,4 素数积）<br>`751` 组 $`(m,k)`$，`12` 种 $`D`$<br>`15,983` 条同余 **`0` 误差**<br>`2,836` 条极点闭式 **`0` 误差** |
| **任务 26.1**<br>双素数桥接与 Selberg 筛权 | **定理 26.2**<br>双素数复合模指数和 CRT 交叉欧拉调制恒等式与 Selberg 筛权拓宽的极值守恒屏障定理 | 1. 严格导出 $`\sum_{k=1}^L e\bigl(\frac{T S_{p_1 p_2}^{(2)}(k)}{p_1 p_2}\bigr) = \sum_{k=1}^L e\bigl(\frac{\tau_1(1-p_2^{2k-1})S_{p_1}^{(2)}(k)}{p_1} - \frac{\tau_2(1-p_1^{2k-1})S_{p_2}^{(2)}(k)}{p_2}\bigr)`$，揭示交叉欧拉因子在 $`p_2 \equiv 1 \pmod{p_1}`$ 时的单侧相位湮灭现象；<br>2. 严格证明：对任意满足素数覆盖 $`w_p \ge 1`$ ($`p \in \mathcal{P}(X)`$) 的非负筛权 $`w_m \ge 0`$，尽管归一化对角比 $`\frac{X^2\sum w_m^2}{H(\sum w_m)^2}`$ 随支集拓宽下降，但乘回筛膨胀倍率 $`\frac{\sum w_m}{\pi_2(X)}`$ 后的素数均值对角上界恒满足极值下界 $`\frac{X(\sum w_m^2)^{1/2}}{\pi_2(X)\sqrt{H}} \ge \frac{X}{\sqrt{\pi_2(X) H}} \asymp \sqrt{\frac{X\log X}{H}}`$（等号唯在纯素数权 $`w_{\mathrm{comp}}\equiv 0`$ 处取到！）。 | `320` 组双素数频率桥接误差 `< 1.5e-14`<br>+ `(500,1000]` 四组 Selberg 筛权精确对账 |
| **任务 26.2**<br>全周期 CRT 纤维解耦 | **定理 26.3**<br>大公因子族 $`\mathcal{S}_D(X)`$ 全周期双素数核 CRT 纤维精确因式分解、全频率均方根闭式与 $`\gcd(m_1,m_2)`$ 稀疏尾定理 | 1. 对任意奇素数对 $`p_1 \neq p_2`$（$`d = \gcd(m_1, m_2),\ L_{\mathrm{lcm}} = d u_1 u_2`$），严格证明全周期核精确分解为 $`d`$ 条模 $`d`$ 纤维上的单素数特征和内积 $`\mathcal{K}_{\mathrm{full}}(p_1,t_1;p_2,t_2) = \sum_{r=1}^d W_{p_1,d}(t_1;r)\overline{W_{p_2,d}(t_2;r)}`$；<br>2. 导出全频率二阶矩精确闭式 $`\mathbb{E}_{t_1,t_2}\lvert \mathcal{K}_{\mathrm{full}} \rvert^2 = \sum_{r_1,r_2=1}^d \mathcal{C}_{p_1,d}(r_1,r_2)\mathcal{C}_{p_2,d}(r_1,r_2)`$（实测归一化 RMS `0.9964`）；<br>3. 无条件证明全体素数对中 $`\gcd(m_{p_1}, m_{p_2}) > D_0`$ 的异常比例 $`\ll D_0^{-1} + X^{-1/2}(\log X)^2 = o(1)`$。 | `6` 组 $`\mathcal{S}_D(X)`$ 家族<br>`495` 组 CRT 分解误差 `< 3e-13`<br>`18` 组全频谱 RMS 误差 `< 2e-15` |
| **任务 26.2**<br>全周期重言式与 Weyl / Hölder 屏障 | **屏障定理 26.4**<br>全局公倍数延拓的纤维方差重言式屏障、Weyl 差分满秩不变律与高阶 Hölder 矩 $`(2s-1)!!`$ 对角发散定理 | 1. 证明全局公倍数延拓将不完整核化为 $`\widehat{\mathcal{K}}_{\mathrm{full}}`$，但其带符号 Fejér 频率积分精确还原为单素数纤维盈余内积 $`B(p_1,p_2) = d\sum_{r=1}^d \Delta_{p_1,d}(r)\Delta_{p_2,d}(r)`$，使全局 Cauchy–Schwarz 恒等退化为方差重言式 $`\lvert \mathcal{E}_{\mathcal{S}} \rvert^2 \le \lvert \mathcal{E}_{\mathcal{S}} \rvert^2 + D^2\mathrm{Var}_r(\overline{\Delta}_D) + \frac{1}{N^2}\sum_p \mathrm{IntraVar}_p`$；<br>2. 证明一次及高阶 Weyl 移位 $`\Delta_h S_p^{(2)}`$ 在 $`(\mathbb{F}_p^\times)^2`$ 傅里叶基下的支撑秩恒为 $`m_p - \gcd(h, m_p) \asymp X`$（零降次）；<br>3. 证明 $`2s`$ 阶实对称 Hölder 矩的成对抵消高斯对角流形按 $`\bigl((2s-1)!!\bigr)^{\frac{1}{2s}}\sqrt{\frac{X\log X}{H}} \asymp \sqrt{s\log X}`$ 随 $`s`$ 严格单调增长。 | 方差重言式误差 `< 3e-14`<br>`137` 组 Weyl 秩 **`0` 误差**<br>$`2s=2,4,6`$ 实测与高斯双阶乘对账 |
| **任务 26.3**<br>全阶零背景二项矩与 Siegel 密度 | **定理 26.5**<br>全阶零背景同值碰撞能量公式、第一类 Stirling 数纯碰撞二项矩 $`\binom{i(p)}{R}`$ 主恒等式与 Siegel $`e^{-1/2}`$ 特征和判据 | 1. 在二次剩余群生成条件下，对**一切** $`r \ge 1`$ 严格证出 $`E_r^{(\vec{\Psi}^{(L)})}(p) = (m_p - 1) + (i(p)^r - i(p))`$；<br>2. 利用 $`\sum_{r=1}^R s(R, r) = 0`$ ($`\forall R \ge 2`$) 自动消去一阶项 $`i(p)`$，对**一切 $`R \ge 2`$** 导出纯碰撞能量二项矩精确恒等式：<br>$`\binom{i(p)}{R} \;=\; \frac{1}{R!} \sum_{r = 2}^{R} s(R, r)\Bigl(E_r^{(\vec{\Psi}^{(L)})}(p) - (m_p - 1)\Bigr);`$<br>3. 给出高维零和超平面特征卷积展开与对称性不可辨识解释（为何无标架碰撞恰消去 $`R=1`$），并在 $`p \le 40{,}000`$ 及首个 $`i(p)=5`$ 素数 $`p = 78{,}233`$ 上完成端到端对账。 | $`11 \le p \le 10{,}000`$ (`1,225` 素数) + 地标至 $`p=78{,}233`$<br>非零碰撞 **`= 0`**<br>$`R=2..5`$ 恒等式 **`0` 误差** |

---

## 1. 任务 26.1：任意奇无平方因子复合模 $`m = p_1 \cdots p_r`$ 上互素子区间奇幂和的普适欧拉乘积同余定理与中国剩余桥接

### 1.1 奇无平方因子复合模上的普适欧拉因子分解定理（含一切 $`k \ge 1`$ 与极点 $`(p-1)\mid 2k`$）

设 $`m = p_1 p_2 \cdots p_r \ge 3`$ 为任意奇无平方因子正整数（各 $`p_i \ge 3`$ 为互异奇素数），$`k \ge 1`$ 为**任意**正整数。
- 对半区间分母 $`D = 2`$，定义复合模互素半区间奇次幂和为：
  ```math
  S_m^{(2)}(k) \;=\; \Sigma_m^{(2)}(k) \;:=\; \sum_{\substack{1 \le a \le \frac{m - 1}{2} \\ \gcd(a, m) = 1}} a^{2k - 1} \;\in\; \mathbb{Z}. \qquad (\text{1.1})
  ```
- 对一般正整数分母 $`D \ge 3`$（满足 $`\gcd(m, D) = 1`$），记半区间互素分子代表集 $`\mathcal{R}_D := \bigl\{1 \le r < \frac{D}{2} : \gcd(r, D) = 1\bigr\}`$（例如 $`\mathcal{R}_4 = \{1\}`$，奇素数 $`\ell \ge 3`$ 有 $`|\mathcal{R}_\ell| = \frac{\ell-1}{2}, |\mathcal{R}_{\ell^2}| = \frac{\ell(\ell-1)}{2}`$），定义复合模对称子区间互素奇次幂和为：
  ```math
  \Sigma_m^{(D)}(k) \;:=\; \sum_{r \in \mathcal{R}_D} \sum_{\substack{1 \le a \le \lfloor r m / D \rfloor \\ \gcd(a, m) = 1}} a^{2k - 1} \;\in\; \mathbb{Z}. \qquad (\text{1.2})
  ```
  （当 $`m = p`$ 为奇素数时，$`\lfloor r p / D \rfloor < \frac{p}{2} \implies \gcd(a, p) = 1`$ 自动成立，式 (1.1)–(1.2) 模 $`p`$ 精确还原为第 22 卷式 (1.1) 的素数模无权子区间奇幂和 $`S_p^{(2)}(k)`$ 与 $`\Sigma_p^{(D)}(k)`$。）

> **定理 26.1（复合模互素子区间奇幂和的普适欧拉乘积同余定理与极点 Fermat 商精确闭式定理）**  
> 设 $`m = p_1 \cdots p_r \ge 3`$ 为任意奇无平方因子整数，$`p \mid m`$ 为其任意素因子，$`D \ge 2`$ 为**任意**满足 $`\gcd(m, D) = 1`$ 的正整数（特别涵盖 $`D \in \{2, 4, \ell, \ell^2\}`$ 及任意与 $`m`$ 互素的合数分母，且**无需假设 $`D < p`$**）。则对**一切正整数 $`k \ge 1`$**（包括超周期指标 $`2k > p - 3`$ 以及极点指标 $`(p - 1) \mid 2k`$）：
> 1. **普适复合模欧拉因子分解同余式**：无任何例外地恒成立
>    ```math
>    \Sigma_m^{(D)}(k) \;\equiv\; \prod_{\substack{q \mid m \\ q \neq p}} \bigl(1 - q^{2k - 1}\bigr) \cdot \Sigma_p^{(D)}(k) \pmod p, \qquad (\text{1.3})
>    ```
>    特别对 $`D = 2`$ 恒有：
>    ```math
>    S_m^{(2)}(k) \;\equiv\; \prod_{\substack{\ell \mid m \\ \ell \neq p}} \bigl(1 - \ell^{2k - 1}\bigr) \cdot S_p^{(2)}(k) \pmod p. \qquad (\text{1.4})
>    ```
> 2. **极点指标 $`(p - 1) \mid 2k`$（即 $`k = t m_p,\ m_p = \frac{p-1}{2},\ t \ge 1`$）处的无奇异性 Fermat 商精确闭式**：记 Fermat 商 $`q_p(a) := \frac{a^{p-1} - 1}{p}`$，则当 $`k = t m_p`$ 时，欧拉因子简化为 $`\prod_{q \mid m, q \neq p}(1 - q^{-1}) \pmod p`$，而单素数因子满足以下零误差模 $`p`$ 恒等式：
>    ```math
>    \begin{aligned}
>       S_p^{(2)}(t m_p) &\;\equiv\; H_{m_p} \;:=\; \sum_{a = 1}^{m_p} a^{-1} \;\equiv\; -2 \, q_p(2) \pmod p, \\[4pt]
>       \Sigma_p^{(4)}(t m_p) &\;\equiv\; \sum_{a = 1}^{\lfloor p/4 \rfloor} a^{-1} \;\equiv\; -3 \, q_p(2) \pmod p, \\[4pt]
>       \Sigma_p^{(\ell)}(t m_p) &\;\equiv\; -\frac{\ell}{2}\, q_p(\ell) \pmod p, \qquad \Sigma_p^{(\ell^2)}(t m_p) \;\equiv\; -\frac{\ell(2\ell - 1)}{2}\, q_p(\ell) \pmod p \quad (\forall\, \text{奇素数 } \ell \neq p).
>    \end{aligned} \qquad (\text{1.5})
>    ```

**零跳步严格证明**：
1. **证明式 (1.3)–(1.4)**（纯初等对称配对与莫比乌斯反演，完全避开伯努利数从而彻底免疫 $`(p-1)\mid 2k`$ 极点）：
   固定素因子 $`p \mid m`$，记余因子 $`M' := \frac{m}{p} = \prod_{q \mid m, q \neq p} q`$。因 $`m`$ 为奇无平方因子数且 $`\gcd(m, D) = 1`$，有 $`\gcd(p, M') = 1`$、$`2 \nmid M'`$ 且 $`\gcd(M', D) = \gcd(p, D) = 1`$。
   - **第一步（剥离条件 $`p \nmid a`$ 与莫比乌斯展开）**：因 $`k \ge 1 \implies 2k - 1 \ge 1`$，一切满足 $`p \mid a`$ 的整数均满足 $`a^{2k-1} \equiv 0 \pmod p`$。故模 $`p`$ 下可将求和条件 $`\gcd(a, m) = 1`$ 等价替换为 $`\gcd(a, M') = 1`$。代入莫比乌斯反演 $`\mathbf{1}_{\gcd(a, M') = 1} = \sum_{d \mid M'} \mu(d)\,\mathbf{1}_{d \mid a}`$ 并令 $`a = d b`$（记奇整数商 $`u := \frac{M'}{d}`$，注意 $`\gcd(u, D) = 1`$）：
     - 对 $`D = 2`$：$`1 \le d b \le \frac{p M' - 1}{2} \iff 1 \le b \le \left\lfloor \frac{p M' - 1}{2d} \right\rfloor = \left\lfloor \frac{p u - 1}{2} \right\rfloor = \frac{p u - 1}{2}`$（因 $`p, u`$ 均为奇数，$`p u`$ 为奇数！）；
     - 对 $`D \ge 3`$ 与 $`r \in \mathcal{R}_D`$：$`1 \le d b \le \left\lfloor \frac{r p M'}{D} \right\rfloor \iff 1 \le d b \le \frac{r p M'}{D} \iff 1 \le b \le \left\lfloor \frac{r u p}{D} \right\rfloor`$。
     故统一写作（约定 $`D = 2`$ 时 $`\mathcal{R}_2^* := \{1\}`$，此时 $`\lfloor 1 \cdot u p / 2 \rfloor = \frac{p u - 1}{2}`$）：
     ```math
     \Sigma_m^{(D)}(k) \;\equiv\; \sum_{d \mid M'} \mu(d)\, d^{2k - 1} \sum_{r \in \mathcal{R}_D^*} \sum_{b = 1}^{\lfloor r u p / D \rfloor} b^{2k - 1} \pmod p. \qquad (\text{1.6})
     ```
   - **第二步（全周期奇次幂和恒零引理）**：对任意奇素数 $`p \ge 3`$ 与**任意**正整数 $`k \ge 1`$，因 $`p - 1`$ 为正偶数而 $`2k - 1`$ 为奇数，在 $`[1, p - 1]`$ 中将 $`x`$ 与 $`p - x`$ 成对配对（无不动点 $`x = p/2`$），由 $`(p - x)^{2k-1} \equiv (-x)^{2k-1} = -x^{2k-1} \pmod p`$ 立得任意长为 $`p`$ 的完整区间奇次幂和恒满足：
     ```math
     \sum_{b = j p + 1}^{(j + 1)p} b^{2k - 1} \;\equiv\; \sum_{x = 1}^{p - 1} x^{2k - 1} \;\equiv\; 0 \pmod p \qquad (\forall\, j \in \mathbb{Z}_{\ge 0},\ \forall\, k \ge 1). \qquad (\text{1.7})
     ```
   - **第三步（双符号相消与商集 $`\mathcal{R}_D^*`$ 双射不变性）**：固定 $`d \mid M'`$（即固定 $`u = M'/d`$，满足 $`\gcd(u, D) = 1`$）。
     - 若 $`D = 2`$（$`r = 1`$）：因 $`u = 2s + 1`$ 为奇数，$`\frac{p u - 1}{2} = s p + \frac{p - 1}{2}`$。前 $`s`$ 个长 $`p`$ 的完整周期和由式 (1.7) 模 $`p`$ 为 $`0`$，余段 $`[s p + 1, s p + m_p]`$ 模 $`p`$ 恰为 $`\sum_{a=1}^{m_p} a^{2k-1} = S_p^{(2)}(k)`$。
     - 若 $`D \ge 3`$：对每个 $`r \in \mathcal{R}_D`$，令 $`s_r := (r u) \bmod D \in \{1, \dots, D - 1\}`$（因 $`\gcd(r u, D) = 1`$ 且 $`D \ge 3`$，必有 $`s_r \neq \frac{D}{2}`$）。
       * **情形 A（$`1 \le s_r < D/2`$）**：记 $`r' := s_r \in \mathcal{R}_D`$，写 $`r u = q D + r'`$（$`q \in \mathbb{Z}_{\ge 0}`$），则 $`\lfloor r u p / D \rfloor = q p + \lfloor r' p / D \rfloor`$。由式 (1.7) 消去前 $`q`$ 个完整周期得：
         ```math
         \sum_{b = 1}^{\lfloor r u p / D \rfloor} b^{2k - 1} \;\equiv\; +\sum_{c = 1}^{\lfloor r' p / D \rfloor} c^{2k - 1} \pmod p.
         ```
       * **情形 B（$`D/2 < s_r \le D - 1`$）**：记 $`r' := D - s_r \in \mathcal{R}_D`$，写 $`r u = q' D - r'`$（$`q' = \lfloor r u / D \rfloor + 1 \ge 1`$）。因 $`\gcd(r', D) = \gcd(p, D) = 1`$ 且 $`D \ge 3`$，分数 $`\frac{r' p}{D} \notin \mathbb{Z}`$ **绝非整数**！由非整数取整恒等式 $`\lfloor -Y \rfloor = -\lfloor Y \rfloor - 1`$，记 $`N_{r'} := \lfloor r' p / D \rfloor \in [0, m_p]`$，有：
         ```math
         \left\lfloor \frac{r u p}{D} \right\rfloor \;=\; \left\lfloor q' p - \frac{r' p}{D} \right\rfloor \;=\; (q' - 1) p + \bigl(p - 1 - N_{r'}\bigr).
         ```
         消去前 $`q' - 1`$ 个完整周期后，对最后一段 $`[1, p - 1 - N_{r'}]`$ 应用式 (1.7) $`\sum_{a=1}^{p-1} a^{2k-1} \equiv 0 \pmod p`$：
         ```math
         \sum_{a = 1}^{p - 1 - N_{r'}} a^{2k - 1} \;\equiv\; -\sum_{a = p - N_{r'}}^{p - 1} a^{2k - 1} \;=\; -\sum_{c = 1}^{N_{r'}} (p - c)^{2k - 1} \;\equiv\; -\sum_{c = 1}^{N_{r'}} (-c)^{2k - 1} \;=\; +\sum_{c = 1}^{N_{r'}} c^{2k - 1} \pmod p!
         ```
         **区间补集负号与奇次幂反射负号精确相乘得 $`+1`$**！
       因 $`\gcd(u, D) = 1`$，映射 $`r \mapsto r' = \min\bigl((ru)\bmod D,\, D - ((ru)\bmod D)\bigr)`$ 是商集 $`\mathcal{R}_D = (\mathbb{Z}/D\mathbb{Z})^\times / \{\pm 1\}`$ 上的双射置换，故对 $`r \in \mathcal{R}_D^*`$ 求和恒有 $`\sum_{r \in \mathcal{R}_D^*} \sum_{b=1}^{\lfloor rup/D\rfloor} b^{2k-1} \equiv \Sigma_p^{(D)}(k) \pmod p`$（与 $`d \mid M'`$ 完全无关！）。代回式 (1.6) 并提公因式：
       ```math
       \Sigma_m^{(D)}(k) \;\equiv\; \left(\sum_{d \mid M'} \mu(d)\, d^{2k - 1}\right) \Sigma_p^{(D)}(k) \;=\; \prod_{\substack{q \mid m \\ q \neq p}} \bigl(1 - q^{2k - 1}\bigr) \cdot \Sigma_p^{(D)}(k) \pmod p.
       ```
2. **证明式 (1.5)**：当 $`k = t m_p`$（$`2k = t(p - 1)`$）时，对一切 $`p \nmid a`$ 由 Fermat 小定理有 $`a^{2k-1} = (a^{p-1})^t a^{-1} \equiv a^{-1} \pmod p`$，故 $`\Sigma_p^{(D)}(t m_p) \equiv \Sigma_p^{(D)}(m_p) \equiv \sum_{r \in \mathcal{R}_D^*} \sum_{a=1}^{\lfloor rp/D\rfloor} a^{-1} \pmod p`$。
   - 对 $`p = 3`$（$`m_3 = 1, q_3(2) = \frac{2^2-1}{3} = 1`$）：$`S_3^{(2)}(t) = 1 \equiv -2(1) \pmod 3`$；$`\Sigma_3^{(4)}(t) = 0 \equiv -3(1) \pmod 3`$；对奇素数 $`\ell \neq 3`$，直接由 $`\lfloor r \cdot 3 / \ell \rfloor \in \{0, 1, 2\}`$ 逐类验证亦与 $`-\frac{\ell}{2}q_3(\ell), -\frac{\ell(2\ell-1)}{2}q_3(\ell) \pmod 3`$ 恒等。
   - 对任意奇素数 $`p \ge 5`$：考察多项式 $`P_{p-1}(x) := B_{p-1}(x) - B_{p-1} = \sum_{j=1}^{p-1} \binom{p-1}{j} B_{p-1-j} x^j`$。因 $`0 \le p - 1 - j \le p - 2`$，由 von Staudt–Clausen 定理知所有系数 $`B_{p-1-j} \in \mathbb{Z}_{(p)}`$ **在 $`p`$ 处完全无极点**！由 Faulhaber 公式，对任意 $`0 \le N < p`$ 有 $`\sum_{a=1}^N a^{p-2} = \frac{P_{p-1}(N + 1)}{p - 1} \equiv -P_{p-1}(N + 1) \pmod p`$。对任意满足 $`\gcd(p, D) = 1`$ 的 $`D \ge 2`$ 及 $`r \in \mathcal{R}_D^*`$，写 $`r p = D \lfloor r p / D \rfloor + s_r`$（$`s_r = r p \bmod D`$），因 $`P_{p-1}(x) \in \mathbb{Z}_{(p)}[x]`$，有 $`P_{p-1}(\lfloor r p / D \rfloor + 1) \equiv P_{p-1}(1 - s_r / D) = P_{p-1}(s_r / D) \pmod p`$，且乘以 $`p`$ 置换 $`\mathcal{R}_D^*`$，故：
     ```math
     \Sigma_p^{(D)}(t m_p) \;\equiv\; -\sum_{r \in \mathcal{R}_D^*} P_{p-1}\!\left(\frac{r}{D}\right) \pmod p.
     ```
     在 $`\mathbb{Q}`$ 上的 Raabe 乘法恒等式 $`\sum_{s=0}^{D-1} B_{p-1}(s/D) = D^{2 - p} B_{p-1}`$ 两边同减 $`D \cdot B_{p-1}`$：
     ```math
     \sum_{s = 1}^{D - 1} P_{p - 1}\!\left(\frac{s}{D}\right) \;=\; D\bigl(D^{1 - p} - 1\bigr) B_{p - 1}.
     ```
     在 $`\mathbb{Z}_{(p)}`$ 中，由 $`D^{p - 1} = 1 + p \, q_p(D) \implies D^{1 - p} - 1 = -p \, q_p(D) + O(p^2)`$ 以及 Clausen 同余 $`p B_{p - 1} \equiv -1 \pmod p`$（即 $`B_{p-1} = -\frac{1}{p} + O(1)`$），两因子中的 $`p`$ 与 $`-\frac{1}{p}`$ 精确约化为：
     ```math
     \sum_{s = 1}^{D - 1} P_{p - 1}\!\left(\frac{s}{D}\right) \;\equiv\; D \cdot \bigl(-p \, q_p(D)\bigr) \cdot \left(-\frac{1}{p}\right) \;=\; +D \, q_p(D) \pmod p!
     ```
     依次取 $`D = 2`$（得 $`P_{p-1}(1/2) \equiv 2 q_p(2)`$）、$`D = 4`$（利用 $`q_p(4) \equiv 2 q_p(2)`$ 与对称性 $`2 P_{p-1}(1/4) + P_{p-1}(1/2) \equiv 4 q_p(4) \equiv 8 q_p(2) \implies P_{p-1}(1/4) \equiv 3 q_p(2)`$）、奇素数 $`D = \ell`$（$`2\sum_{r \in \mathcal{R}_\ell} P_{p-1}(r/\ell) \equiv \ell q_p(\ell)`$）与 $`D = \ell^2`$（利用 $`q_p(\ell^2) \equiv 2 q_p(\ell)`$ 得 $`2\sum_{r \in \mathcal{R}_{\ell^2}} P_{p-1}(r/\ell^2) \equiv \ell^2 q_p(\ell^2) - \ell q_p(\ell) \equiv \ell(2\ell - 1) q_p(\ell)`$），取负号即证全部四式 (1.5)！ $`\blacksquare`$

#### 表 1.1：复合模普适欧拉乘积同余定理与极点 Fermat 商闭式大规模零误差校验表
（数据摘自 [out_26_A_composite_euler_sieve.json](../scripts/out_26_A_composite_euler_sieve.json)，覆盖 `37` 个二、三、四素数乘积复合模与 `751` 组含极点 $`(m, k)`$）

| 子区间分母类别 $`D`$ | 覆盖复合模阶数 $`\omega(m) \in \{2, 3, 4\}`$ | 模 $`p`$ 欧拉同余检验总条数 | **欧拉乘积同余误差数** | 极点 $`(p-1) \mid 2k`$ 闭式检验条数 | **极点 Fermat 商闭式误差数** |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **半区间 $`D = 2`$** ($`S_m^{(2)}(k)`$) | $`2, 3, 4`$（含 $`m = 105, 1155, 2145`$） | `1,858` | **`0`** | `472` | **`0`** ($`H_{m_p} \equiv -2q_p(2)`$) |
| **四分之一区间 $`D = 4`$** ($`\Sigma_m^{(4)}(k)`$) | $`2, 3, 4`$ | `1,858` | **`0`** | `472` | **`0`** ($`-3q_p(2)`$) |
| **奇素数双层对 $`(\ell, \ell^2) = (3, 9)`$** | $`2, 3`$ ($`\gcd(m, 3)=1`$，含 $`9 > p`$ 情形) | `2,382` (`1191+1191`) | **`0`** | `636` | **`0`** ($`-\frac{3}{2}q_p(3),\ -\frac{15}{2}q_p(3)`$) |
| **奇素数双层对 $`(\ell, \ell^2) = (5, 25)`$** | $`2, 3`$ ($`\gcd(m, 5)=1`$，含 $`25 > p`$ 情形) | `2,182` (`1091+1091`) | **`0`** | `616` | **`0`** ($`-\frac{5}{2}q_p(5),\ -\frac{45}{2}q_p(5)`$) |
| **奇素数双层对 $`(\ell, \ell^2) = (7, 49)`$** | $`2, 3`$ ($`\gcd(m, 7)=1`$，含 $`49 > p`$ 情形) | `2,372` (`1186+1186`) | **`0`** | `640` | **`0`** ($`-\frac{7}{2}q_p(7),\ -\frac{91}{2}q_p(7)`$) |
| **一般合数分母 $`D \in \{6, 8, 10, 12\}`$** | $`2, 3, 4`$ ($`\gcd(m, D) = 1`$) | `5,331` | **`0`** | — | — |
| **全量总计** | $`\omega=2`$: `9396`, $`\omega=3`$: `5799`, $`\omega=4`$: `788` | **`15,983`** | **`0`（100% 零误差！）** | **`2,836`** | **`0`（100% 零误差！）** |

---

### 1.2 双素数模 $`M = p_1 p_2`$ 中国剩余指数和桥接与 Selberg 筛权拓宽的极值守恒屏障

利用定理 26.1，我们将第 23 卷的双素数混合特征和 $`\mathcal{K}(p_1, t_1; p_2, t_2; L)`$ 与单一复合模 $`M = p_1 p_2`$ 上的有理指数和精确桥接，并对 Selberg 筛权拓宽路线给出等号级定量裁决：

> **定理 26.2（双素数复合模指数和 CRT 桥接恒等式与 Selberg 筛权拓宽的极值对角守恒定理）**  
> 1. **双素数复合模指数和精确桥接**：设 $`p_1 \neq p_2`$ 为互异奇素数，$`M = p_1 p_2`$。对任意整数频率 $`T \in \mathbb{Z}`$，唯一取 $`(\tau_1, \tau_2) \in (\mathbb{Z}/p_1\mathbb{Z}) \times (\mathbb{Z}/p_2\mathbb{Z})`$ 使 $`\frac{T}{p_1 p_2} \equiv \frac{\tau_1}{p_1} - \frac{\tau_2}{p_2} \pmod 1`$（即 $`\tau_1 \equiv T \overline{p_2}^{(p_1)} \pmod{p_1},\ \tau_2 \equiv -T \overline{p_1}^{(p_2)} \pmod{p_2}`$）。则对一切 $`L \ge 1`$ 零误差成立：
>    ```math
>    \mathcal{C}_{p_1 p_2}(T;\, L) \;:=\; \sum_{k = 1}^{L} e\!\left(\frac{T \cdot S_{p_1 p_2}^{(2)}(k)}{p_1 p_2}\right) \;=\; \sum_{k = 1}^{L} e\!\left(\frac{\tau_1\bigl(1 - p_2^{2k - 1}\bigr) S_{p_1}^{(2)}(k)}{p_1} \;-\; \frac{\tau_2\bigl(1 - p_1^{2k - 1}\bigr) S_{p_2}^{(2)}(k)}{p_2}\right). \qquad (\text{1.8})
>    ```
>    - 在一般素数对上，交叉欧拉因子 $`(1 - p_2^{2k-1}) \bmod p_1`$ 以乘法周期 $`m_{p_1}`$ 动态调制有效频率，使 $`|\mathcal{C}_{p_1 p_2}(T; L)| / \sqrt{L}`$ 与未调制核 $`|\mathcal{K}(p_1, \tau_1; p_2, \tau_2; L)| / \sqrt{L}`$ 同样服从平方根 Rayleigh 分布（实测 `320` 组桥接最大误差 `1.42e-14`，RMS 分别为 `1.0585` 与 `1.0143`）；
>    - **单侧相位湮灭奇异态**：当 $`p_2 \equiv 1 \pmod{p_1}`$（如 $`p_1 = 29, p_2 = 59`$）时，对**一切** $`k \ge 1`$ 恒有 $`1 - p_2^{2k-1} \equiv 0 \pmod{p_1}`$，模 $`p_1`$ 相位被恒等抹零，$`\mathcal{C}_{p_1 p_2}(T; L)`$ 退化为纯模 $`p_2`$ 单素数周期和。
> 2. **Selberg 筛权拓宽的膨胀-对角守恒不等式（阻断一次 Cauchy–Schwarz 跨越 $`\sqrt{\log X}`$ 间隙）**：
>    设在奇数集 $`m \in (X, 2X]`$ 上赋予**任意**非负权重序列 $`\{w_m\}_{X < m \le 2X}`$（$`w_m \ge 0`$），满足在素数子集 $`\mathcal{P}(X)`$ 上 $`w_p \ge 1`$，使 $`\overline{i}(X) \le \frac{1}{\pi_2(X)} \sum_{X < m \le 2X} w_m \sum_{k=1}^{X} F_H\bigl(\frac{S_m^{(2)}(k)}{m}\bigr)`$（无环绕带宽 $`H \le X < m`$）。记筛膨胀倍率为 $`\Lambda(w) := \frac{\sum_m w_m}{\pi_2(X)} \ge 1`$，相对于自身归一化权重的双线性 Cauchy–Schwarz 对角项为 $`\mathcal{D}_{\mathrm{norm}}(w, H) := \sqrt{\frac{2}{3}} \frac{X}{\sqrt{H}} \frac{(\sum_m w_m^2)^{1/2}}{\sum_m w_m}`$。则还原至素数均值的真实对角上界无条件满足精确极值不等式：
>    ```math
>    \mathcal{E}_{\mathrm{diag}}^{\mathrm{prime}}(w, H) \;=\; \Lambda(w) \cdot \mathcal{D}_{\mathrm{norm}}(w, H) \;=\; \sqrt{\frac{2}{3}} \frac{X}{\pi_2(X)\sqrt{H}} \Biggl(\sum_{X < m \le 2X} w_m^2\Biggr)^{1/2} \;\ge\; \sqrt{\frac{2}{3}} \frac{X}{\sqrt{\pi_2(X)\, H}} \;\asymp\; \sqrt{\frac{X \log X}{H}}, \qquad (\text{1.9})
>    ```
>    且零频主项同步膨胀为 $`\mathcal{M}_0(w, H) = \Lambda(w) \cdot \mathcal{M}_0(\mathbf{1}_{\mathcal{P}}, H)`$。式 (1.9) 取等号**当且仅当**合数权重全为零（$`w_m = \mathbf{1}_{m \in \mathcal{P}(X)}`$）！

**式 (1.8)–(1.9) 证明**：将定理 26.1 式 (1.4) 分别在 $`p = p_1`$ 与 $`p = p_2`$ 处代入 $`\frac{T S_{p_1 p_2}^{(2)}(k)}{p_1 p_2} \equiv \frac{\tau_1 S_{p_1 p_2}^{(2)}(k)}{p_1} - \frac{\tau_2 S_{p_1 p_2}^{(2)}(k)}{p_2} \pmod 1`$ 立得式 (1.8)。对式 (1.9)，将 $`\Lambda(w) = \frac{\sum_m w_m}{\pi_2(X)}`$ 与 $`\mathcal{D}_{\mathrm{norm}}(w, H)`$ 相乘，分子分母中的 $`\sum_m w_m`$ **精确约除**；因 $`w_m \ge 0`$ 且对一切 $`p \in \mathcal{P}(X)`$ 有 $`w_p \ge 1`$，故 $`\sum_{X < m \le 2X} w_m^2 = \sum_{p \in \mathcal{P}(X)} w_p^2 + \sum_{m \notin \mathcal{P}(X)} w_m^2 \ge \pi_2(X)`$，开方即得式 (1.9) 及其唯一取等条件。 $`\blacksquare`$

#### 表 1.2：二倍窗口 $`(500, 1000]`$（$`\pi_2(X) = 73`$）上四类 Selberg 筛权拓宽的膨胀-对角守恒精确对账表
（数据摘自 [out_26_A_composite_euler_sieve.json](../scripts/out_26_A_composite_euler_sieve.json)，复合模零点计数经 CRT 与暴力双重核验 `0` 误差）

| 权重方案 $`w_m`$ ($`500 < m \le 1000`$, $`\mu^2(m)=1, 2\nmid m`$) | $`\sum_m w_m`$ | $`\sum_m w_m^2`$ | 筛膨胀倍率 $`\Lambda(w) = \frac{\sum w_m}{\pi_2(X)}`$ | 归一化对角比 $`\mathcal{D}_{\mathrm{norm}}(w, H)`$ | **素数均值真实对角界 $`\Lambda \cdot \mathcal{D}_{\mathrm{norm}}`$** | Fejér 主项 ($`H_m = \lceil 0.51m\rceil`$) | 加权复合模零点均值 $`\frac{\sum w_m I_{\mathrm{comp}}(m)}{\pi_2(X)}`$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **纯素数指示权** ($`w_p = 1, w_{\mathrm{comp}} = 0`$) | `73.00` | `73.00` | **`1.00000`** | `2.99222` | **`2.99222`（全局极小！）** | **`0.97496 < 1`** | `2.52055` *(含基底-2 伪零点)* |
| **Selberg 最优筛权** ($`z = 21`$) | `97.45` | `85.75` | `1.33494` | `2.42940` $`\downarrow`$ | **`3.24310`** $`\uparrow`$ | `1.30151 > 1` | `4.25357` |
| **Selberg 最优筛权** ($`z = 9`$) | `119.12` | `111.15` | `1.63179` | `2.26269` $`\downarrow`$ | **`3.69225`** $`\uparrow`$ | `1.59095 > 1` | `6.58653` |
| **全体奇无平方因子权** ($`w_m \equiv 1`$) | `200.00` | `200.00` | `2.73973` | **`1.80775`** $`\downarrow\downarrow`$ | **`4.95275`** $`\uparrow\uparrow`$ | `2.67110 > 1` | `12.98630` |

---

## 2. 任务 26.2：跨素数相关核 $`\mathcal{K}(p_1, t_1; p_2, t_2)`$ 的大公因子族全周期 CRT 解耦、Weyl 移位与高阶 Hölder 色散审计

### 2.1 大公因子素数对 $`(p_1, p_2)`$ 与算术级数子集 $`\mathcal{S}_D(X)`$ 的全周期 CRT 纤维因式分解定理

对任意奇素数 $`p \ge 5`$，记半阶 $`m_p = \frac{p - 1}{2}`$，定义严格以 $`m_p`$ 为周期的全域无极点序列 $`\widetilde{b}_p : \mathbb{Z} \to \mathbb{F}_p`$：当 $`m_p \nmid k`$ 时 $`\widetilde{b}_p(k) := \frac{B_{2(k \bmod m_p)}}{2(k \bmod m_p)} \bmod p`$，当 $`m_p \mid k`$ 时令哨兵值 $`\widetilde{b}_p(k) := 1 \in \mathbb{F}_p^\times`$（使其在一个完整周期 $`1 \le k \le m_p`$ 内的零点个数**零误差恒等于 $`i(p)`$**；若将 $`\widetilde{b}_p(k)`$ 替换为同样以 $`m_p`$ 为周期的 $`S_p^{(2)}(k) \bmod p`$，以下全部纤维分解定理逐字同样成立）。

对任意互异奇素数 $`p_1 \neq p_2`$，记 $`m_1 = m_{p_1}, m_2 = m_{p_2}`$，最大公因子 $`d := \gcd(m_1, m_2)`$，写
```math
m_1 \;=\; d \, u_1, \qquad m_2 \;=\; d \, u_2 \qquad \bigl(\gcd(u_1, u_2) = 1\bigr), \qquad L_{\mathrm{lcm}}(p_1, p_2) \;:=\; \mathrm{lcm}(m_1, m_2) \;=\; d \, u_1 \, u_2. \qquad (\text{2.1})
```
对模 $`d`$ 的每条同余纤维 $`C_d^{(p_i)}(r) := \{1 \le k_i \le m_i : k_i \equiv r \pmod d\}`$（$`r \in \{1, \dots, d\}`$，每条纤维长度恰为 $`u_i = \frac{m_i}{d}`$），定义**单素数模 $`d`$ 纤维特征和**：
```math
W_{p_i,\, d}(t_i;\, r) \;:=\; \sum_{k_i \in C_d^{(p_i)}(r)} e_{p_i}\bigl(t_i \, \widetilde{b}_{p_i}(k_i)\bigr) \;=\; \sum_{y_i = 0}^{u_i - 1} e_{p_i}\bigl(t_i \, \widetilde{b}_{p_i}(r + d y_i)\bigr). \qquad (\text{2.2})
```

> **定理 26.3（全周期双素数核 CRT 纤维精确因式分解定理、全频率均方根闭式与无条件 $`\gcd(m_{p_1}, m_{p_2})`$ 稀疏尾定理）**  
> 1. **全周期 CRT 纤维精确因式分解（无需假设 $`\gcd(d, u_i) = 1`$）**：对任意互异奇素数 $`p_1 \neq p_2`$ 与任意频率对 $`(t_1, t_2) \in \mathbb{Z}^2`$，在完整公倍数周期 $`1 \le k \le L_{\mathrm{lcm}} = d u_1 u_2`$ 上的双素数相关核恒等分解为：
>    ```math
>    \mathcal{K}_{\mathrm{full}}(p_1, t_1;\, p_2, t_2) \;:=\; \sum_{k = 1}^{L_{\mathrm{lcm}}} e\!\left(\frac{t_1 \, \widetilde{b}_{p_1}(k)}{p_1} \;-\; \frac{t_2 \, \widetilde{b}_{p_2}(k)}{p_2}\right) \;=\; \sum_{r = 1}^{d} W_{p_1,\, d}(t_1;\, r) \cdot \overline{W_{p_2,\, d}(t_2;\, r)}. \qquad (\text{2.3})
>    ```
>    特别地，当 $`\gcd(m_1, m_2) = 1`$（例如安全素数对 $`p_1 = 2q_1 + 1, p_2 = 2q_2 + 1`$）时，$`d = 1`$，全周期核 **$`100\%`$ 彻底退化为两个独立单素数完整周期特征和之积**：$`\mathcal{K}_{\mathrm{full}}(p_1, t_1; p_2, t_2) = \widetilde{W}_{p_1}(t_1)\, \overline{\widetilde{W}_{p_2}(t_2)}`$！
> 2. **全频率二阶矩（RMS）跨纤维碰撞协方差精确闭式**：记单素数 $`p`$ 在两条模 $`d`$ 纤维 $`r_1, r_2 \in \{1, \dots, d\}`$ 之间的跨纤维同值碰撞数为 $`E_2(p; d; r_1, r_2) := \#\bigl\{(k, k') \in C_d^{(p)}(r_1) \times C_d^{(p)}(r_2) : \widetilde{b}_p(k) = \widetilde{b}_p(k')\bigr\}`$，以及归一化协方差矩阵 $`\mathcal{C}_{p, d}(r_1, r_2) := \frac{p \, E_2(p; d; r_1, r_2) - u_p^2}{p - 1}`$。则全周期核在全体非零频率对上的二阶矩零误差等于：
>    ```math
>    \frac{1}{(p_1 - 1)(p_2 - 1)} \sum_{t_1 = 1}^{p_1 - 1} \sum_{t_2 = 1}^{p_2 - 1} \bigl|\mathcal{K}_{\mathrm{full}}(p_1, t_1;\, p_2, t_2)\bigr|^2 \;=\; \sum_{r_1 = 1}^{d} \sum_{r_2 = 1}^{d} \mathcal{C}_{p_1,\, d}(r_1, r_2) \, \mathcal{C}_{p_2,\, d}(r_1, r_2). \qquad (\text{2.4})
>    ```
>    （在对角自碰撞主导下 $`\mathcal{C}_{p_i, d}(r_1, r_2) = u_i \delta_{r_1, r_2} + O(u_i^2 / p_i)`$，式 (2.4) 主项精确给出 $`\sum_{r=1}^d u_1 u_2 = d u_1 u_2 = L_{\mathrm{lcm}}`$，即均方根恒处于完美平方根标度 $`|\mathcal{K}_{\mathrm{full}}|_{\mathrm{RMS}} \sim \sqrt{L_{\mathrm{lcm}}}`$！）
> 3. **全体二倍区间素数对的 $`\gcd(m_{p_1}, m_{p_2})`$ 稀疏尾无条件界**：在 $`\mathcal{P}(X) = \{p \in (X, 2X]\}`$（$`N = \pi_2(X) \sim \frac{X}{\log X}`$）中，对任意阈值 $`D_0 \ge 1`$，无条件成立：
>    ```math
>    \#\Bigl\{(p_1, p_2) \in \mathcal{P}(X)^2 \;:\; p_1 \neq p_2,\; \gcd(m_{p_1}, m_{p_2}) > D_0\Bigr\} \;\ll\; \left(\frac{1}{D_0} \;+\; \frac{(\log X)^2}{\sqrt{X}}\right) N^2. \qquad (\text{2.5})
>    ```

**严格证明**：
1. **式 (2.3)**：将 $`k \in \{1, \dots, d u_1 u_2\}`$ 按模 $`d`$ 余数 $`r \in \{1, \dots, d\}`$ 划分为 $`k = r + d y`$，其中 $`y \in \{0, 1, \dots, u_1 u_2 - 1\}`$。考察映射 $`\Phi_r : \mathbb{Z}/(u_1 u_2 \mathbb{Z}) \to C_d^{(p_1)}(r) \times C_d^{(p_2)}(r)`$，$`y \mapsto \bigl((r + d y) \bmod d u_1,\, (r + d y) \bmod d u_2\bigr)`$。若 $`\Phi_r(y) = \Phi_r(y')`$，则 $`d(y - y')`$ 同时被 $`d u_1`$ 与 $`d u_2`$ 整除，约去 $`d`$ 得 $`u_1 \mid (y - y')`$ 且 $`u_2 \mid (y - y')`$；由 $`\gcd(u_1, u_2) = 1`$ 知 $`u_1 u_2 \mid (y - y')`$！因两侧集合基数均为 $`u_1 u_2`$，$`\Phi_r`$ 是**严格双射**（完全无需 $`\gcd(d, u_i) = 1`$）。在每条纤维 $`r`$ 上将关于 $`y`$ 的和拆分为独立对 $`k_1 \in C_d^{(p_1)}(r)`$ 与 $`k_2 \in C_d^{(p_2)}(r)`$ 的乘积并对 $`r = 1, \dots, d`$ 求和，立得式 (2.3)。
2. **式 (2.4)**：将式 (2.3) 模平方展开并对 $`t_1 \in \{1, \dots, p_1-1\}, t_2 \in \{1, \dots, p_2-1\}`$ 独立求和。对单个素数 $`p`$，由 $`\mathbb{F}_p`$ 加性特征正交性：
   ```math
   \sum_{t = 1}^{p - 1} W_{p, d}(t; r_1)\, \overline{W_{p, d}(t; r_2)} \;=\; \sum_{t = 0}^{p - 1} W_{p, d}(t; r_1)\, \overline{W_{p, d}(t; r_2)} - u_p^2 \;=\; p \, E_2(p; d; r_1, r_2) - u_p^2 \;=\; (p - 1)\,\mathcal{C}_{p, d}(r_1, r_2),
   ```
   代入双素数乘积即得式 (2.4)。
3. **式 (2.5)**：若 $`p_1 \neq p_2 \in (X, 2X]`$ 满足 $`d = \gcd(m_1, m_2) > D_0`$，则 $`2d \mid (p_1 - 1)`$, $`2d \mid (p_2 - 1)`$ 且 $`2d \le |p_2 - p_1| < X \implies D_0 < d < X/2`$。记 $`A_d(X) := \#\{p \in (X, 2X] : p \equiv 1 \pmod{2d}\}`$。在 $`D_0 < d \le \frac{1}{2}\sqrt{X}`$ 段，由无条件 Brun–Titchmarsh 不等式有 $`A_d(X) \ll \frac{X}{\varphi(2d)\log(X/2d)} \ll \frac{N}{\varphi(d)}`$，平方和 $`\sum_{D_0 < d \le \frac{1}{2}\sqrt{X}} A_d(X)^2 \ll N^2 \sum_{d > D_0} \varphi(d)^{-2} \ll \frac{N^2}{D_0}`$（利用熟知渐近 $`\sum_{d > D_0} \varphi(d)^{-2} \ll D_0^{-1}`$）；在 $`\frac{1}{2}\sqrt{X} < d < X/2`$ 段，由算术级数整数个数平凡上界 $`A_d(X) \le \frac{X}{2d} + 1 \ll \frac{X}{d}`$，平方和 $`\sum_{d > \frac{1}{2}\sqrt{X}} \frac{X^2}{d^2} \ll X^{3/2} \asymp \frac{(\log X)^2}{\sqrt{X}} N^2`$。相加即证式 (2.5)。 $`\blacksquare`$

---

### 2.2 全局公倍数延拓的纤维重构方差重言式屏障、Weyl 差分满秩不变律与高阶 Hölder 对角屏障

现在严格回答任务 26.2(a)(b)(c) 最核心的攻坚问题：**在大公因子子集 $`\mathcal{S}_D(X) := \{p \in (X, 2X] : 2D \mid (p - 1)\}`$（如 $`2D \asymp X^\theta`$）上将 $`k`$ 延长至完整公倍数周期使双素数核按定理 26.3 精确 CRT 因式分解，或者施用 van der Corput / Weyl 移位与 $`2s`$ 阶 Hölder 矩，能否导出 $`\overline{i}_{\mathcal{S}_D}(X) < 1`$ 或 $`o(X)`$？** 下面的等号级屏障定理给出了毫无歧义的定量答案：

> **屏障定理 26.4（全局公倍数周期延拓的纤维方差重言式定理、Weyl 移位满秩不变律与高阶 Hölder 矩 $`(2s-1)!!`$ 对角发散定理）**  
> 1. **全局公倍数延拓消除短区间截断但精确退化为纤维方差重言式**：
>    设 $`\mathcal{S} \subseteq \mathcal{P}(X)`$ 为任意有限素数集（$`N = |\mathcal{S}|`$），令全局公共周期 $`K_{\mathrm{global}} := \mathrm{lcm}_{p \in \mathcal{S}} m_p`$。利用周期性 $`i(p) \le \frac{m_p}{H_p} + \mathcal{E}_p`$，其中 $`\mathcal{E}_p = \frac{1}{K_{\mathrm{global}}}\sum_{k=1}^{K_{\mathrm{global}}} \widetilde{F}_p(k)`$，$`\widetilde{F}_p(k) := m_p\bigl(F_{H_p}(\widetilde{b}_p(k)/p) - H_p^{-1}\bigr) = \sum_{1\le|t|<H_p} \beta_{p,t} e_p(t \widetilde{b}_p(k))`$（$`\beta_{p,t} = \frac{m_p}{H_p}(1 - \frac{|t|}{H_p})`$）。对 $`k \in \{1, \dots, K_{\mathrm{global}}\}`$ 施用期望 Cauchy–Schwarz 不等式，$`K_{\mathrm{global}}`$ 在分子分母中**100% 约除**，将双素数核精确化为各自最小公倍数周期上的归一化全周期核 $`\widehat{\mathcal{K}}_{\mathrm{full}} = L_{\mathrm{lcm}}^{-1}\mathcal{K}_{\mathrm{full}}`$：
>    ```math
>    \bigl|\mathcal{E}_{\mathcal{S}}\bigr|^2 \;=\; \left(\frac{1}{N}\sum_{p \in \mathcal{S}} \mathcal{E}_p\right)^2 \;\le\; \frac{1}{N^2} \sum_{p_1, p_2 \in \mathcal{S}} B(p_1, p_2), \qquad B(p_1, p_2) \;:=\; \sum_{\substack{1\le|t_1|<H_{p_1}\\ 1\le|t_2|<H_{p_2}}} \beta_{p_1,t_1}\beta_{p_2,t_2}\,\widehat{\mathcal{K}}_{\mathrm{full}}(p_1,t_1;p_2,t_2). \qquad (\text{2.6})
>    ```
>    然而，将定理 26.3 式 (2.3) 代入 $`B(p_1, p_2)`$ 并对频率 $`(t_1, t_2)`$ 求和，每条模 $`d = \gcd(m_1, m_2)`$ 纤维上的单素数频率积分**恒等还原为该纤维自身的 Fejér 零点盈余** $`\Delta_{p_i, d}(r) := \sum_{k \in C_d^{(p_i)}(r)}\bigl(F_{H_{p_i}}(\widetilde{b}_{p_i}(k)/p_i) - H_{p_i}^{-1}\bigr)`$（满足 $`\sum_{r=1}^d \Delta_{p_i, d}(r) = \mathcal{E}_{p_i}`$）：
>    ```math
>    B(p_1, p_2) \;=\; \frac{1}{d u_1 u_2} \sum_{r = 1}^{d} \bigl(m_1 \Delta_{p_1, d}(r)\bigr)\bigl(m_2 \Delta_{p_2, d}(r)\bigr) \;=\; d \sum_{r = 1}^{d} \Delta_{p_1,\, d}(r)\,\Delta_{p_2,\, d}(r)! \qquad (\text{2.7})
>    ```
>    特别地，在大公因子互素商子集 $`\mathcal{S}_D^{\mathrm{cop}}(X) = \{p = 2 D u_p + 1 \in \mathcal{S}_D(X) : \gcd(u_{p_1}, u_{p_2}) = 1\}`$（一切异素数对精确满足 $`\gcd(m_{p_1}, m_{p_2}) \equiv D`$）上，记子集纤维平均盈余 $`\overline{\Delta}_D(r) := \frac{1}{N}\sum_{p \in \mathcal{S}_D^{\mathrm{cop}}} \Delta_{p, D}(r)`$，式 (2.6) 右端**零误差恒等于**：
>    ```math
>    \frac{1}{N^2}\sum_{p_1, p_2 \in \mathcal{S}_D^{\mathrm{cop}}} B(p_1, p_2) \;=\; \bigl|\mathcal{E}_{\mathcal{S}}\bigr|^2 \;+\; \underbrace{\left(D \sum_{r=1}^{D} \overline{\Delta}_D(r)^2 - \Bigl(\sum_{r=1}^{D}\overline{\Delta}_D(r)\Bigr)^2\right)}_{\text{纤维间方差 } \ge 0} \;+\; \underbrace{\frac{1}{N^2}\sum_{p \in \mathcal{S}_D^{\mathrm{cop}}}\left(\frac{1}{m_p}\sum_{k=1}^{m_p}\widetilde{F}_p(k)^2 - D\sum_{r=1}^{D}\Delta_{p,D}(r)^2\right)}_{\text{单素数纤维内方差 } \ge 0}! \qquad (\text{2.8})
>    ```
>    即带符号全周期双线性展开恒等退化为重言式 $`|\mathcal{E}_{\mathcal{S}}|^2 \le |\mathcal{E}_{\mathcal{S}}|^2 + \mathrm{Var} \iff 0 \le \mathrm{Var}`$，不产生对 $`|\mathcal{E}_{\mathcal{S}}|`$ 的任何上界约束；而若在式 (2.6) 中先对 $`(t_1, t_2)`$ 取绝对值再代入式 (2.3)，则由 Parseval 等价退化回先证单素数二阶碰撞能量 $`E_2^{(b)}(p) = o(p^2)`$。
> 2. **van der Corput / Weyl 移位差分 $`k \mapsto k + h`$ 的 $`(\mathbb{F}_p^\times)^2`$ 傅里叶支撑满秩不变律**：
>    在二次剩余群特征正交基 $`\{k \mapsto (a^2)^k\}_{1 \le a \le m_p}`$ 下，一次移位差分 $`\Delta_h S_p^{(2)}(k) := S_p^{(2)}(k + h) - S_p^{(2)}(k) \equiv \sum_{a=1}^{m_p} (a^{2h} - 1) a^{2k-1} \pmod p`$ 的非零指数项支撑维数（Hamming 权重）精确等于
>    ```math
>    \mathrm{weight}\bigl(\Delta_h S_p^{(2)}\bigr) \;=\; m_p \;-\; \gcd(h, m_p) \qquad (\forall\, h \ge 1). \qquad (\text{2.9})
>    ```
>    对一切 $`1 \le h \ll m_p`$，相位内蕴维数保持在 $`\Theta(p)`$ 满阶，既不发生多项式型 Weyl 降次，也不具有单底 Korobov 指数和 $`g^k`$ 的标量吸收重标号性质（实测移位差分核 $`|\mathcal{D}_h(p_1,t_1;p_2,t_2)|/\sqrt{L-h}`$ 均值/RMS 恒为 `0.8838 / 1.0041`）。
> 3. **高阶 Hölder 矩（$`2s \ge 4`$）的实高斯成对抵消流形 $`(2s-1)!!`$ 发散律**：
>    对未延拓短区间实对称和 $`Z_k = \frac{1}{N}\sum_{p \in \mathcal{P}(X)}\mathbf{1}_{k < m_p}\sum_{1\le|t|<H_p}\alpha_{p,t} e_p(t b_p(k))`$ 施用 $`2s`$ 阶 Hölder 不等式 $`\bigl|\sum_{k=1}^X Z_k\bigr| \le X^{1 - \frac{1}{2s}}\bigl(\sum_{k=1}^X |Z_k|^{2s}\bigr)^{\frac{1}{2s}}`$（$`s \ge 1`$），因偶对称 $`\alpha_{p, -t} = \alpha_{p, t}`$ 允许全部 $`(2s - 1)!! = \frac{(2s)!}{2^s s!}`$ 种跨不同素数的两两正负频率配对在一切 $`k`$ 上使总相位恒为零，对角配对流形贡献随阶数 $`s`$ **严格单调恶化**：
>    ```math
>    \mathcal{E}_{\mathrm{diag}}^{(2s)}(X; H) \;=\; X^{1 - \frac{1}{2s}}\left((2s - 1)!! \sum_{k = 1}^{X} V_k^{\,s}\right)^{\frac{1}{2s}} \;\asymp\; \bigl((2s - 1)!!\bigr)^{\frac{1}{2s}} \sqrt{\frac{X \log X}{H}} \;\asymp\; \sqrt{s \cdot \frac{X \log X}{H}}. \qquad (\text{2.10})
>    ```

**式 (2.7)–(2.10) 证明**：
- 对式 (2.7)，在 $`B(p_1, p_2)`$ 中交换 $`(t_1, t_2)`$ 求和与式 (2.3) 的纤维求和 $`\sum_{r=1}^d`$：对每个 $`i \in \{1, 2\}`$，$`\sum_{1\le|t_i|<H_{p_i}} \beta_{p_i, t_i} W_{p_i, d}(t_i; r) = \sum_{k_i \in C_d^{(p_i)}(r)} \widetilde{F}_{p_i}(k_i) = m_i \Delta_{p_i, d}(r)`$；代入并约去 $`\frac{m_1 m_2}{d u_1 u_2} = \frac{d u_1 \cdot d u_2}{d u_1 u_2} = d`$ 即得式 (2.7)。在 $`\mathcal{S}_D^{\mathrm{cop}}`$ 上将 $`p_1 = p_2`$ 的同素数项 $`\frac{1}{m_p}\sum_{k=1}^{m_p}\widetilde{F}_p(k)^2`$ 与 $`p_1 \neq p_2`$ 的式 (2.7) 相加，配凑对角项 $`\pm \frac{D}{N^2}\sum_p \sum_{r=1}^D \Delta_{p, D}(r)^2`$ 与总均值平方 $`\bigl(\sum_{r=1}^D \overline{\Delta}_D(r)\bigr)^2 = |\mathcal{E}_{\mathcal{S}}|^2`$ 即得恒等式 (2.8)，两余项分别由 Cauchy–Schwarz $`D\sum_{r=1}^D x_r^2 \ge (\sum_{r=1}^D x_r)^2`$ 与每条长 $`u_p`$ 纤维上的 $`\frac{1}{u_p}\sum_{k \in C_D(r)} \widetilde{F}_p(k)^2 \ge \bigl(m_p u_p^{-1}\Delta_{p,D}(r)\bigr)^2 = D^2 \Delta_{p,D}(r)^2`$ 严格非负。
- 对式 (2.9)，因 $`\{a^2 \bmod p : 1 \le a \le m_p\} = (\mathbb{F}_p^\times)^2`$ 为 $`m_p`$ 阶循环群，Vandermonde 矩阵 $`(a^{2k-1})_{1\le k, a \le m_p}`$ 在 $`\mathbb{F}_p`$ 上可逆，故展开系数 $`(a^{2h} - 1) \bmod p`$ 唯一；满足 $`(a^2)^h \equiv 1 \pmod p`$ 的元素个数恰为 $`\gcd(h, m_p)`$，非零项个数即 $`m_p - \gcd(h, m_p)`$。
- 对式 (2.10)，记点态单步方差 $`V_k := \frac{1}{N^2}\sum_{p : k < m_p}\sum_{1\le|t|<H_p} \alpha_{p, t}^2 \asymp \frac{\log X}{X H}`$；将实和 $`Z_k = \frac{1}{N}\sum_{p : k < m_p}\sum_{1\le t < H_p} 2\alpha_{p,t}\cos\bigl(\frac{2\pi t b_p(k)}{p}\bigr)`$ 的 $`2s`$ 次幂展开，在 $`s`$ 个互异二元组两两配对的流形上，$`\mathbb{E}[\cos^2] = \frac{1}{2}`$ 给出单对因子 $`\frac{1}{2}(2\alpha_{p,t})^2 = 2\alpha_{p,t}^2`$，配对方案数恰为将 $`2s`$ 个槽位分成 $`s`$ 个无序对的双阶乘 $`(2s - 1)!!`$，由 Stirling 公式 $`((2s-1)!!)^{1/(2s)} \sim \sqrt{2s/e}`$ 即得式 (2.10)。 $`\blacksquare`$

#### 表 2.1：大公因子素数族 $`\mathcal{S}_D(X) = \{p \in (X, 2X] : 2D \mid (p-1)\}`$ 全周期 CRT 分解与重言式精确校验表
（数据摘自 [out_26_B_crossprime_crt_dispersion.json](../scripts/out_26_B_crossprime_crt_dispersion.json)：`495` 组 CRT 纤维分解最大误差 **`2.97e-13`**，`18` 组全频谱 RMS 闭式最大相对误差 **`1.88e-15`**，方差重言式 (2.8) 最大误差 **`2.84e-14`**）

| 二倍窗口 $`(X, 2X]`$ | 公因子模 $`2D`$ ($`D = \text{半公因子}`$) | 子集大小 $`\lvert \mathcal{S}_D(X) \rvert`$ | 互素商子集 $`\lvert \mathcal{S}_D^{\mathrm{cop}} \rvert`$ | 子集实测 $`\overline{i}_{\mathcal{S}_D}`$ | 子集正则比例 | **全周期核归一化均方根 $`\frac{\lvert \mathcal{K}_{\mathrm{full}} \rvert_{\mathrm{RMS}}}{\sqrt{L_{\mathrm{lcm}}}}`$** |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `(500, 1000]` | $`2D = 30`$ ($`D = 15`$) | `9` | `4` | `0.77778` | `44.44%` | **`0.98510`** |
| `(1000, 2000]` | $`2D = 60`$ ($`D = 30`$) | `8` | `6` | `0.37500` | `62.50%` | **`0.99645`** |
| `(1500, 3000]` | $`2D = 120`$ ($`D = 60`$) | `4` | `2` | `0.00000` | `100.0%` | **`0.99969`** |
| `(2500, 5000]` | $`2D = 180`$ ($`D = 90`$) | `3` | `3` | `0.66667` | `33.33%` | **`0.99883`** |
| `(2500, 5000]` | $`2D = 210`$ ($`D = 105`$) | `7` | `4` | `0.00000` | `100.0%` | **`0.99858`** |
| `(2500, 5000]` | $`2D = 420`$ ($`D = 210`$) | `4` | `2` | `0.00000` | `100.0%` | **`0.99987`** |

#### 表 2.2：高阶 Hölder 矩（$`2s = 2, 4, 6`$）实测总界与 $`(2s-1)!!`$ 高斯配对对角发散对账表
（摘自 [out_26_B_crossprime_crt_dispersion.json](../scripts/out_26_B_crossprime_crt_dispersion.json)；同时窗口 `(2500, 5000]` 全部 `45,451` 对素数中 $`\gcd(m_1, m_2) = 1`$ 占 `49.54%`，$`\gcd > 100`$ 仅占 `0.75%`，$`\gcd > 300`$ 仅占 `0.19%`；`137` 组 Weyl 差分支撑秩核验 **`0` 误差**）

| 二倍窗口 $`(X, 2X]`$ | 真实带符号余项 $`\mathcal{E}_{\mathrm{Fejer}}`$ | **$`2s = 2`$ ($`s=1`$)**<br>实测 / 高斯对角 | **$`2s = 4`$ ($`s=2,\ 3!!=3`$)**<br>实测 / 高斯对角 | **$`2s = 6`$ ($`s=3,\ 5!!=15`$)**<br>实测 / 高斯对角 | 随阶数 $`s`$ 的演化趋势诊断 |
| :---: | :---: | :---: | :---: | :---: | :--- |
| `(500, 1000]` ($`N=73`$) | `+0.10988` | `2.1906` / `2.1035` (`1.04x`) | `3.7328` / `2.9180` (`1.28x`) | `4.9663` / `3.5791` (`1.39x`) | 对角界按 $`\sqrt{s}`$ 增长 + 稀疏零点重尾放大 |
| `(1000, 2000]` ($`N=135`$) | `+0.05733` | `2.3506` / `2.1939` (`1.07x`) | `4.9670` / `3.0455` (`1.63x`) | `7.7894` / `3.7368` (`2.08x`) | 对角界与非高斯尖峰矩同步单调发散 |

---

## 3. 任务 26.3：通往 Siegel 渐近密度 $`1/\sqrt{e}`$ 的全阶零背景二项矩精确恒等式与高维特征和理论

现在我们将第 22 卷定理 22.2 的二阶碰撞能量公式推广至**全宇宙任意阶 $`R \ge 2`$**，建立从纯无权短子区间奇幂和通往 Siegel 正则素数密度猜想 $`\lim_{X\to\infty}\frac{\pi_{\mathrm{reg}}(X)}{\pi(X)} = e^{-1/2}`$ 的精确特征和桥梁。

设奇素数 $`p \ge 11`$，$`m_p = \frac{p - 1}{2}`$，截断参数 $`L \ge 2`$（满足对一切激活奇素数底 $`\ell \le L`$ 有 $`\ell^2 < p`$）使得平方集 $`\{4\} \cup \{\ell^2 \bmod p : 3 \le \ell \le L \text{ 素数}\}`$ 生成二次剩余群 $`(\mathbb{F}_p^\times)^2`$。记维数 $`D = D_L := 2 + 2\#\{3 \le \ell \le L : \ell^2 < p\} = 2\pi(\min(L, \sqrt{p}))`$，考察第 22 卷定义的**纯无权双层对称子区间奇幂和映射** $`\vec{\Psi}_p^{(L)} : \{1, \dots, m_p - 1\} \to \mathbb{F}_p^D`$：
```math
\vec{\Psi}_p^{(L)}(k) \;:=\; \Bigl( S_p^{(2)}(k),\; \Sigma_p^{(4)}(k),\; \bigl(\Sigma_p^{(\ell)}(k),\; \Sigma_p^{(\ell^2)}(k)\bigr)_{3 \le \ell \le L,\ \ell^2 < p} \Bigr) \;\in\; \mathbb{F}_p^D. \qquad (\text{3.1})
```
对任意整数 $`r \ge 1`$，定义 **$`r`$ 阶同值碰撞能量**：
```math
E_r^{(\vec{\Psi}^{(L)})}(p) \;:=\; \#\Bigl\{(k_1, \dots, k_r) \in \{1, \dots, m_p - 1\}^r \;:\; \vec{\Psi}_p^{(L)}(k_1) = \dots = \vec{\Psi}_p^{(L)}(k_r)\Bigr\}. \qquad (\text{3.2})
```
回忆**有符号第一类 Stirling 数** $`s(R, r) \in \mathbb{Z}`$（$`0 \le r \le R`$），由下降阶乘多项式恒等式 $`(x)_R := x(x-1)\cdots(x-R+1) = \sum_{r=0}^R s(R, r) x^r`$ 唯一确定。

> **定理 26.5（全阶零背景碰撞能量公式、第一类 Stirling 数纯碰撞二项矩 $`\binom{i(p)}{R}`$ 主恒等式与 Siegel 密度 $`e^{-1/2}`$ 特征和判据）**  
> 在上述二次剩余群生成条件下（根据 Burgess 界对一切充分大素数无条件仅需 $`L \ll p^{\frac{1}{4\sqrt{e}}+\varepsilon}`$；在已证 `#384 ERH` 下仅需 $`L \le 2(\log p)^2`$；在 $`11 \le p \le 5{,}000`$ 全部 `665` 个素数上仅需 **$`L = 13`$**，在 $`11 \le p \le 10{,}000`$ 全部 `1,225` 个素数上仅需 **$`L = 17`$**）：
> 1. **任意阶零背景碰撞能量恒等式**：对**一切正整数 $`r \ge 1`$**，映射 $`\vec{\Psi}_p^{(L)}`$ 在非零值域桶上绝无任何偶然碰撞，其 $`r`$ 阶碰撞能量零误差满足：
>    ```math
>    E_r^{(\vec{\Psi}^{(L)})}(p) \;=\; (m_p - 1) \;+\; \bigl(i(p)^r - i(p)\bigr). \qquad (\text{3.3})
>    ```
> 2. **消去一阶项 $`i(p)`$ 的全阶二项矩纯碰撞精确主恒等式**：对**一切整数 $`R \ge 2`$**，不规则指数 $`i(p)`$ 的 $`R`$ 阶二项矩完全不含一阶项 $`i(p)`$ 地由 $`2 \le r \le R`$ 阶碰撞能量唯一重构：
>    ```math
>    \binom{i(p)}{R} \;=\; \frac{1}{R!} \sum_{r = 2}^{R} s(R, r) \Bigl( E_r^{(\vec{\Psi}^{(L)})}(p) \;-\; (m_p - 1) \Bigr) \qquad (\forall\, R \ge 2)! \qquad (\text{3.4})
>    ```
>    显式写出前四阶（$`R = 2, 3, 4, 5`$）：
>    ```math
>    \begin{aligned}
>       \binom{i(p)}{2} &\;=\; \frac{E_2 - (m_p - 1)}{2}, \qquad\qquad\qquad\qquad\qquad \binom{i(p)}{3} \;=\; \frac{E_3 - 3 E_2 + 2(m_p - 1)}{6}, \\[4pt]
>       \binom{i(p)}{4} &\;=\; \frac{E_4 - 6 E_3 + 11 E_2 - 6(m_p - 1)}{24}, \qquad \binom{i(p)}{5} \;=\; \frac{E_5 - 10 E_4 + 35 E_3 - 50 E_2 + 24(m_p - 1)}{120}.
>    \end{aligned} \qquad (\text{3.5})
>    ```
> 3. **高维零和超平面加性特征卷积恒等式与 $`R = 1`$ 值域置换对称性不可辨识原理**：
>    记高维短区间幂和特征和为 $`\mathcal{S}_p^{(L)}(\vec{\xi}) := \sum_{k=1}^{m_p-1} e_p\bigl(\vec{\xi} \cdot \vec{\Psi}_p^{(L)}(k)\bigr)`$（$`\vec{\xi} \in \mathbb{F}_p^D`$），则对一切 $`r \ge 2`$：
>    ```math
>    E_r^{(\vec{\Psi}^{(L)})}(p) \;=\; \frac{(m_p - 1)^r}{p^{(r - 1)D}} \;+\; \frac{1}{p^{(r - 1)D}} \sum_{\substack{\vec{\xi}_1 + \dots + \vec{\xi}_r = \vec{0} \text{ in } \mathbb{F}_p^D \\ (\vec{\xi}_1, \dots, \vec{\xi}_r) \neq (\vec{0}, \dots, \vec{0})}} \prod_{j = 1}^{r} \mathcal{S}_p^{(L)}(\vec{\xi}_j), \qquad (\text{3.6})
>    ```
>    其中当 $`D \ge 4`$ 时零频项满足 $`\frac{(m_p - 1)^r}{p^{(r-1)D}} < \frac{1}{4 p^2} = O(p^{-2})`$。无标架碰撞序列 $`\{E_r(p)\}_{r \ge 2}`$ 在任意值域双射置换 $`\sigma \in \mathrm{Sym}(\mathbb{F}_p^D)`$ 下不变，故无法区分 $`i(p) = 0`$ 与 $`i(p) = 1`$（两者均由 $`m_p - 1`$ 个重数 $`1`$ 的单点桶组成，满足 $`E_r \equiv m_p - 1`$），这从群对称性上严格解释了为何式 (3.4) 恰好重构一切 $`R \ge 2`$ 并自动湮灭 $`R = 1`$；锚定原点 $`\vec{0}`$ 的一阶特征和 $`i(p) = \frac{m_p-1}{p^D} + \frac{1}{p^D}\sum_{\vec{\xi} \neq \vec{0}} \mathcal{S}_p^{(L)}(\vec{\xi})`$ 则唯一补齐 $`R = 1`$。
> 4. **通往 Siegel 正则素数密度 $`e^{-1/2}`$ 的 Bonferroni 交错夹逼定理**：
>    记样本 $`R`$ 阶二项矩 $`\mathcal{B}_R(X) := \frac{1}{\pi(X)}\sum_{p \le X} \binom{i(p)}{R}`$。对一切奇偶截断阶 $`2s + 1, 2s \ge 1`$，无条件恒成立双向夹逼不等式：
>    ```math
>    1 - \mathcal{B}_1(X) + \sum_{R = 2}^{2s + 1} (-1)^R \mathcal{B}_R(X) \;\le\; \frac{\pi_{\mathrm{reg}}(X)}{\pi(X)} \;\le\; 1 - \mathcal{B}_1(X) + \sum_{R = 2}^{2s} (-1)^R \mathcal{B}_R(X). \qquad (\text{3.7})
>    ```
>    因此，若一阶锚定特征和均值满足 $`\mathcal{B}_1(X) \to \frac{1}{2}`$ 且式 (3.4)–(3.6) 给出的各阶纯碰撞二项矩满足 $`\lim_{X\to\infty}\mathcal{B}_R(X) = \frac{(1/2)^R}{R!}`$（$`\forall R \ge 2`$），则由 $`\lim_{s\to\infty}\frac{(1/2)^{2s}}{(2s)!} = 0`$ 无条件导出 $`\lim_{X\to\infty}\frac{\pi_{\mathrm{reg}}(X)}{\pi(X)} = \sum_{R=0}^\infty \frac{(-1/2)^R}{R!} = e^{-1/2}`$。

**零跳步严格证明**：
1. **式 (3.3)**：记每个桶 $`\vec{v} \in \mathbb{F}_p^D`$ 的原像重数 $`n_p(\vec{v}) := \#\{1 \le k \le m_p - 1 : \vec{\Psi}_p^{(L)}(k) = \vec{v}\}`$，则 $`E_r^{(\vec{\Psi}^{(L)})}(p) = \sum_{\vec{v} \in \mathbb{F}_p^D} n_p(\vec{v})^r`$。由定理 22.2(1)–(2)，在原点桶处 $`n_p(\vec{0}) = i(p)`$（贡献 $`i(p)^r`$）；在 $`\mathbb{F}_p^D \setminus \{\vec{0}\}`$ 上，$`\vec{\Psi}_p^{(L)}`$ 将全部 $`m_p - 1 - i(p)`$ 个正则指标严格单射映为互异非零向量（恰有 $`m_p - 1 - i(p)`$ 个桶满足 $`n_p(\vec{v}) = 1`$，其余非零桶 $`n_p(\vec{v}) = 0`$）。相加得 $`i(p)^r + (m_p - 1 - i(p))\cdot 1^r = (m_p - 1) + (i(p)^r - i(p))`$。
2. **式 (3.4)–(3.5)**：在定义恒等式 $`(x)_R = x(x-1)\cdots(x-R+1) = \sum_{r=0}^R s(R, r) x^r`$ 中：令 $`x = 0`$ 得 $`s(R, 0) = 0`$（$`\forall R \ge 1`$）；当 $`R \ge 2`$ 时，因因子 $`(x - 1)`$ 出现在乘积 $`(x)_R`$ 中，**令 $`x = 1`$ 恒得 $`\sum_{r=1}^R s(R, r) = (1)_R = 0`$**，即 $`s(R, 1) = -\sum_{r=2}^R s(R, r)`$！将 $`x = i(p)`$ 代入并除以 $`R!`$：
   ```math
   \binom{i(p)}{R} \;=\; \frac{(i(p))_R}{R!} \;=\; \frac{1}{R!}\left(s(R, 1)\, i(p) + \sum_{r = 2}^{R} s(R, r)\, i(p)^r\right) \;=\; \frac{1}{R!} \sum_{r = 2}^{R} s(R, r)\bigl(i(p)^r - i(p)\bigr).
   ```
   将式 (3.3) 的 $`i(p)^r - i(p) = E_r^{(\vec{\Psi}^{(L)})}(p) - (m_p - 1)`$ 代入即证式 (3.4)；代入 $`(x)_2 = x^2-x,\ (x)_3 = x^3-3x^2+2x,\ (x)_4 = x^4-6x^3+11x^2-6x,\ (x)_5 = x^5-10x^4+35x^3-50x^2+24x`$ 的系数立得式 (3.5)。
3. **式 (3.6)–(3.7)**：对每个 $`r`$-元组 $`(k_1, \dots, k_r)`$，条件 $`\vec{\Psi}(k_1) = \dots = \vec{\Psi}(k_r)`$ 等价于 $`\vec{\Psi}(k_j) - \vec{\Psi}(k_r) = \vec{0}`$ ($`1 \le j \le r - 1`$)。对这 $`r - 1`$ 个向量方程展开 $`\mathbb{F}_p^D`$ 正交特征 $`\frac{1}{p^{(r-1)D}}\sum_{\vec{\xi}_1, \dots, \vec{\xi}_{r-1} \in \mathbb{F}_p^D} e_p\bigl(\sum_{j=1}^{r-1}\vec{\xi}_j \cdot (\vec{\Psi}(k_j) - \vec{\Psi}(k_r))\bigr)`$，引入辅助变量 $`\vec{\xi}_r := -(\vec{\xi}_1 + \dots + \vec{\xi}_{r-1})`$（即 $`\vec{\xi}_1 + \dots + \vec{\xi}_r = \vec{0}`$）并对 $`k_1, \dots, k_r`$ 独立求和，分离全零频率点 $`(\vec{0}, \dots, \vec{0})`$ 即得式 (3.6)。最后，对任意整数 $`m \ge 0`$ 与 $`M \ge 1`$，由二项式帕斯卡恒等式归纳易证截断交错余项恒同号：$`(-1)^{M+1}\bigl(\mathbf{1}_{m=0} - \sum_{R=0}^M (-1)^R \binom{m}{R}\bigr) = \binom{m - 1}{M} \ge 0`$（对 $`m \ge 1`$；当 $`m = 0`$ 时差为 $`0`$），对 $`m = i(p)`$ 在 $`p \le X`$ 上求平均即得式 (3.7)。 $`\blacksquare`$

---

### 3.2 大规模端到端精确算术校验与 Siegel–Bonferroni 收敛对账表

在 [exp26_C_higher_binomial_moments_siegel.py](../scripts/exp26_C_higher_binomial_moments_siegel.py) 与 [exp26_D_targeted_high_ip_benchmark.py](../scripts/exp26_D_targeted_high_ip_benchmark.py) 中，我们**不经过任何伯努利数公式捷径**，直接从原始无权子区间计数重数 $`w_D(a) = \#\{r \in \mathcal{R}_D : a \le \lfloor r p / D \rfloor\}`$ 出发，通过零误差 9-bit 拆分 Bluestein Chirp-$`Z`$ 变换端到端算出 $`11 \le p \le 10{,}000`$ **全部 `1,225` 个素数**以及高阶不规则地标素数（直至历史上第一个 $`i(p) = 5`$ 素数 **$`p = 78{,}233`$**）的完整向量列 $`\vec{\Psi}_p^{(L)}(k)`$，完成桶排序碰撞计数与整数 Stirling 重构：

1. **全范围零误差汇总（摘自 [out_26_C_higher_binomial_moments_siegel.json](../scripts/out_26_C_higher_binomial_moments_siegel.json)）**：
   - **$`11 \le p \le 5{,}000`$（全部 `665` 个素数）**：最小生成截断上确界为 **$`L = 13`$**（仅 $`p \in \{2689, 3529\}`$ 需用到 $`\ell = 13`$）；非零桶偶然碰撞总对数 **`= 0`**；$`r \in \{2, 3, 4, 5, 6\}`$ 碰撞能量公式 (3.3) 误差数 **`= 0`**；$`R \in \{2, 3, 4, 5\}`$ 第一类 Stirling 二项矩恒等式 (3.4) 误差数 **`= 0`**！
   - **$`11 \le p \le 10{,}000`$（全部 `1,225` 个素数）**：最小生成截断上确界仅为 **$`L = 17`$**（仅 $`p \in \{8089, 8761\}`$ 两个素数满足 $`2, 3, 5, 7, 11, 13`$ 均为模 $`p`$ 四次或高次幂剩余而需用到 $`\ell = 17`$）；非零桶偶然碰撞总对数 **`= 0`**；$`r \in \{2, 3, 4, 5, 6\}`$ 误差数 **`= 0`**；$`R \in \{2, 3, 4, 5\}`$ Stirling 二项矩恒等式误差数 **`= 0`**！
   - **$`\mathbb{F}_p^4`$ 加性特征卷积公式 (3.6) 直接频谱求和校验**：在 $`p \in \{11, 13, 19, 37\}`$（含不规则素数 $`p = 37, i(37) = 1`$）上遍历全部 $`p^4`$（最高 $`37^4 = 1{,}874{,}161`$）个频率点做 4D 循环卷积验证 $`r = 2, 3, 4, 5`$，最大数值误差为 **`1.599e-14`**！

#### 表 3.1：高不规则指数地标素数（$`i(p) \in \{2, 3, 4, 5\}`$，直达首个 $`i(p) = 5`$ 素数 $`p = 78{,}233`$）端到端四维碰撞重构表
（数据摘自 [out_26_D_targeted_high_ip.json](../scripts/out_26_D_targeted_high_ip.json)：以下全部 $`6`$ 个地标素数均仅需 **$`4`$ 维向量 $`\vec{\Psi}_p^{(3)} = (S^{(2)}, \Sigma^{(4)}, \Sigma^{(3)}, \Sigma^{(9)}) \in \mathbb{F}_p^4`$** 即实现 $`100\%`$ 零非零碰撞与高阶二项矩零误差重构！）

| 地标素数 $`p`$ | 指标总数 $`m_p - 1`$ | 真值 $`i(p)`$ 与全部不规则偶指标 $`2k`$ | 映射维数 $`D`$ ($`L=3`$) | **非零桶偶然碰撞数** | 实测净碰撞盈余 $`E_r - (m_p - 1)`$ ($`r = 2, 3, 4, 5`$) | **Stirling 公式 (3.5) 重构 $`\bigl[\binom{i}{2}, \binom{i}{3}, \binom{i}{4}, \binom{i}{5}\bigr]`$** |
| :---: | :---: | :--- | :---: | :---: | :---: | :---: |
| **`157`** | `77` | **$`2`$** (`[62, 110]`) | `4` | **`0`** | `2, 6, 14, 30` | **`[1, 0, 0, 0]`** (`0` 误差) |
| **`491`** | `244` | **$`3`$** (`[292, 336, 338]`) | `4` | **`0`** | `6, 24, 78, 240` | **`[3, 1, 0, 0]`** (`0` 误差) |
| **`617`** | `307` | **$`3`$** (`[20, 174, 338]`) | `4` | **`0`** | `6, 24, 78, 240` | **`[3, 1, 0, 0]`** (`0` 误差) |
| **`12613`** | `6,305` | **$`4`$** (`[308, 502, 9400, 10536]`) | `4` | **`0`** | `12, 60, 252, 1020` | **`[6, 4, 1, 0]`** (`0` 误差) |
| **`15737`** | `7,867` | **$`4`$** (`[6352, 7454, 12486, 13078]`) | `4` | **`0`** | `12, 60, 252, 1020` | **`[6, 4, 1, 0]`** (`0` 误差) |
| **`78233`** | **`39,115`** | **$`5`$** (`[10400, 32084, 46620, 47364, 64628]`) | **`4`** | **`0`** | **`20, 120, 620, 3120`** | **`[10, 10, 5, 1]`** (**$`\binom{5}{5}=1`$ 精确命中！**) |

#### 表 3.2：$`p \le 40{,}000`$（全部 `4,203` 个素数）样本二项矩 $`\mathcal{B}_R(X)`$ 与 Siegel $`\mathrm{Poisson}(1/2)`$ 理论值及 Bonferroni 交错上下界精确对账表
（数据摘自 [out_26_C_higher_binomial_moments_siegel.json](../scripts/out_26_C_higher_binomial_moments_siegel.json)；$`p \le 40{,}000`$ 完整分布为：$`i=0`$: `2526`, $`i=1`$: `1281`, $`i=2`$: `335`, $`i=3`$: `59`, $`i=4`$: `2`, $`i \ge 5`$: `0`）

| 素数上限 $`X`$ ($`\pi(X)`$) | **实测正则比例 $`\frac{\pi_{\mathrm{reg}}(X)}{\pi(X)}`$** | $`\mathcal{B}_1(X)`$<br>*(理论 `0.50000`)* | **$`\mathcal{B}_2(X)`$**<br>*(理论 `0.12500`)* | **$`\mathcal{B}_3(X)`$**<br>*(理论 `0.02083`)* | **$`\mathcal{B}_4(X)`$**<br>*(理论 `0.00260`)* | Bonferroni `M=1` 下界 | Bonferroni `M=2` 上界 | **Bonferroni `[M=3 下界, M=4 上界]`** |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`1,000`** (`168`) | `0.61905` | `0.48214` | `0.11905` | `0.01786` | `0.00000` | `0.51786` | `0.63690` | `[0.61905, 0.61905]` |
| **`2,000`** (`303`) | `0.60066` | `0.51155` | `0.13531` | `0.02310` | `0.00000` | `0.48845` | `0.62376` | `[0.60066, 0.60066]` |
| **`5,000`** (`669`) | `0.60987` | `0.50374` | `0.13154` | `0.01794` | `0.00000` | `0.49626` | `0.62780` | `[0.60987, 0.60987]` |
| **`10,000`** (`1,229`) | `0.59561` | `0.51343` | `0.12205` | `0.01302` | `0.00000` | `0.48657` | `0.60862` | `[0.59561, 0.59561]` |
| **`20,000`** (`2,262`) | `0.60212` | `0.50973` | `0.12821` | `0.01724` | `0.00088` | `0.49027` | `0.61848` | `[0.60124, 0.60212]` |
| **`40,000`** (`4,203`) | **`0.60100`** | **`0.50821`** | **`0.12467`** | **`0.01594`** | **`0.00048`** | `0.49179` | `0.61646` | **`[0.60052, 0.60100]`** |
| **Siegel 渐近理论 ($`X\to\infty`$)** | **$`e^{-1/2} = 0.60653`$** | **`0.50000`** | **`0.12500`** | **`0.02083`** | **`0.00260`** | `0.50000` | `0.62500` | **`[0.60417, 0.60677]`** |

---

## 4. 战役一战略总结与终极突破路径坐标

1. **复合模代数工具箱的全面闭环（定理 26.1–26.2）**：我们彻底证出了任意奇无平方因子复合模 $`m = p_1\cdots p_r`$ 上一般子区间互素奇幂和 $`\Sigma_m^{(D)}(k)`$ 对一切 $`k \ge 1`$（无极点限制！）的欧拉乘积同余定理及极点 Fermat 商闭式，并用极值守恒不等式 (1.9) 严格证明：任何非负 Selberg 筛权拓宽 $`w_m \ge 0`$（$`w_p \ge 1`$）在一次双线性 Cauchy–Schwarz 下的筛膨胀倍率 $`\Lambda(w)`$ 与归一化对角降幅 $`\mathcal{D}_{\mathrm{norm}}(w)`$ 精确互消，素数均值对角项恒以纯素数指示权为全局极小值 $`\Theta(\sqrt{X\log X / H})`$。
2. **跨素数色散核的深层透明化（定理 26.3–屏障 26.4）**：我们完整推导了大公因子族 $`\mathcal{S}_D(X)`$ 上的全周期双素数核 CRT 纤维因式分解公式 (2.3) 与全频谱均方根闭式 (2.4)，同时严格发现：
   - 延长指标 $`k`$ 至全局公倍数周期虽可 $`100\%`$ 消除周期不公度截断，但带符号 Fejér 频率积分将单素数纤维特征和还原为纤维零点盈余 $`\Delta_{p, D}(r)`$，使全局二阶矩退化为恒成立的方差非负重言式 (2.8)；
   - 一次及高阶 Weyl 移位保持 $`(\mathbb{F}_p^\times)^2`$ 傅里叶支撑满秩 $`m_p - \gcd(h, m_p)`$，且高阶实对称 Hölder 矩的对角流形按双阶乘 $`((2s-1)!!)^{1/(2s)} \asymp \sqrt{s}`$ 增长。
   - **真正的破局意义**：上述两条等号级屏障证明，任何将映射 $`k \mapsto \widetilde{b}_p(k)`$ 仅仅视为“周期为 $`m_p`$ 的黑盒周期序列”的纯傅里叶/泛函不等式（公倍数周期平均、非负筛权外包络、Hölder 升阶）都无法绕过病态共同零点模型；**必须真正利用短区间 $`1 \le k \le X`$ 在不同素数 $`p_1 \neq p_2`$ 之间共享同一个全局有理数 $`B_{2k}/(2k) \in \mathbb{Q}`$（如定理 23.7 的阿基米德高度排斥，或直接对单素数高维短区间幂和特征和 $`\mathcal{S}_p^{(L)}(\vec{\xi})`$ 建立有限域代数簇/乘法轨道加性组合非平凡界）**！
3. **通往 Siegel 密度 $`e^{-1/2}`$ 的无噪声代数-解析靶标（定理 26.5）**：定理 26.5 将全部 $`R \ge 2`$ 阶二项矩 $`\binom{i(p)}{R}`$ 零背景噪声、零一阶干扰地化归为高维纯无权短子区间奇幂和映射 $`\vec{\Psi}_p^{(L)} \in \mathbb{F}_p^D`$（在 `#384 ERH` 下维数仅 $`D \ll \frac{(\log p)^2}{\log\log p}`$，实测至 $`p = 78{,}233`$ 仅需 $`4`$ 维！）在零和超平面 $`\vec{\xi}_1 + \dots + \vec{\xi}_r = \vec{0}`$ 上的特征卷积和 (3.6)，为攻克任意阶泊松矩收敛 $`\mathcal{B}_R(X) \to \frac{(1/2)^R}{R!}`$ 确立了最纯粹的特征和精确恒等式基础。
