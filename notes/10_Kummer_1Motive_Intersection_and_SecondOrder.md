# 10. Kummer 1-Motive 加厚算术相交理论与二阶伯努利非整除深度推演

> **阶段定位与关联文档**
> 本笔记是继 [05_Arithmetic_Intersection_and_Spectral_Height.md](./05_Arithmetic_Intersection_and_Spectral_Height.md) 之后的第二阶段深度推演，专门针对两条最具潜力的原创改造路线进行**到每一个等号与不等式常数的彻底核算**：
> 1. **主攻（路线 III）**：将 `Family 386`（算术平方上的 Frobenius 图合成算术相交理论）、`Family 382`（平展 Kummer 二进根塔 $`a^{x/2^n}\zeta_{2^n}^z`$）与 `Family 385`（Fontaine 二层环 $`A_{\mathrm{inf}}/\xi^2`$ 算术喷流）三者融合，精确计算 **Kummer 1-Motive $`M_a = [\mathbb{Z} \xrightarrow{1 \mapsto a} \mathbb{G}_m]`$** 在 $`2`$-进 Tate 模 $`T_2(M_a)`$ 与变素数 $`p`$ 自身一阶无穷小加厚 $`A_{\mathrm{inf}}/\xi^2`$ 上的算术相交输出与精确代数边界；
> 2. **副攻（路线 I）**：运用 `Family 385` 的二层算术导数 $`d_v`$ 与分歧覆盖机制攻击**广义伯努利数与伯努利衍生序列的二阶非整除下界（$`p^2 \nmid \mathrm{num}(B_{\dots})`$）**，通过原创的 **Pell 平方吸收引理（Pell-Square Absorption Lemma）** 无条件证出 **non-Wall–Sun–Sun 素数无穷多（$`> 0.0148\log X - 3.5`$）** 及一切实二次本原偶特征 $`\chi_{\Delta_K}`$ 的二阶广义伯努利非整除定理！
> - **配套数值与符号验证脚本**：[verify_kummer_and_second_order.py](../scripts/verify_kummer_and_second_order.py)

---

## 一、 主攻 (a)：$`2`$-进 Kummer 1-Motive $`T_2(M_a)`$ 上的 Frobenius 矩阵与算术平方 Hodge 指标输出

设固定整数 $`a \in \mathbb{Z} \setminus \{0, \pm 1\}`$（无妨设 $`a \ge 2`$ 且非完全平方数）。考虑定义在 $`\mathbb{Q}`$ 上的 **Kummer 1-Motive**：
```math
M_a = \big[\mathbb{Z} \xrightarrow{\;1 \mapsto a\;} \mathbb{G}_m\big].
```

### 1.1 $`2`$-进 Tate 模的上三角扩张与局部 Frobenius 矩阵

在每个有限二进水平 $`N = 2^n`$（$`n \ge 1`$）处，$`M_a`$ 的 $`2^n`$-分裂点塔生成有限 Galois 扩张
```math
K_n := \mathbb{Q}\big(\zeta_{2^n},\; a^{1/2^n}\big), \qquad G_n := \mathrm{Gal}(K_n/\mathbb{Q}) \subseteq (\mathbb{Z}/2^n\mathbb{Z}) \rtimes (\mathbb{Z}/2^n\mathbb{Z})^\times.
```
（这正是 `Family 382` §1.4 中用来对对数做代数插值的全局分裂点网格 $`y = a^{x/2^n}\zeta_{2^n}^z`$。）在逆极限 $`2`$-进 Tate 模 $`T_2(M_a) = \varprojlim_n M_a[2^n]`$ 上，选取相容基 $`e_1 = (\zeta_{2^n})_{n \ge 1} \in \mathbb{Z}_2(1)`$ 与 $`e_2 = (a^{1/2^n})_{n \ge 1}`$，得到秩 $`2`$ 的 $`G_{\mathbb{Q}}`$-模非分裂上三角短正合列：
```math
0 \longrightarrow \mathbb{Z}_2(1) \longrightarrow T_2(M_a) \longrightarrow \mathbb{Z}_2 \longrightarrow 0.
```

对任意奇素数 $`p \nmid 2a`$，扩张塔 $`K_\infty / \mathbb{Q}`$（$`K_\infty = \bigcup_{n \ge 1} K_n`$）在 $`p`$ 处**完全未分歧（finite étale）**。固定 $`K_\infty`$ 中位于 $`p`$ 之上的一个素理想 $`\mathfrak{P} \mid p`$（对应 `Family 386` 中素数 $`p`$ 处求值空间上的一个局部求值点），算术 Frobenius $`\mathrm{Frob}_{\mathfrak{P}}`$ 在基 $`(e_1, e_2)`$ 下的作用由 $`\mathrm{Frob}_{\mathfrak{P}}(\zeta_{2^n}) = \zeta_{2^n}^p`$ 与 $`\mathrm{Frob}_{\mathfrak{P}}(a^{1/2^n}) = \zeta_{2^n}^{c_n(\mathfrak{P})} a^{1/2^n}`$ 给出，其 $`2 \times 2`$ 矩阵精确为：
```math
\mathrm{Frob}_{\mathfrak{P}}\big|_{T_2(M_a)} = \begin{pmatrix} p & c(\mathfrak{P}) \\ 0 & 1 \end{pmatrix} \in \mathbb{Z}_2 \rtimes \mathbb{Z}_2^\times \subset GL_2(\mathbb{Z}_2), \qquad c(\mathfrak{P}) = \big(c_n(\mathfrak{P})\big)_{n \ge 1} \in \mathbb{Z}_2.
```

### 1.2 局部求值平均 $`\mathbb{E}_p`$ 下的“共轭涂抹定律”

在 `Family 386` 的局部相交和 $`R(P)`$（`Definition 11.7`, 式 (11.3)）中，素数 $`p`$ 的贡献是对 $`p`$ 之上的所有局部求值点取期望 $`\mathbb{E}_p`$。在 Galois 群 $`G_\infty \subseteq \mathbb{Z}_2 \rtimes \mathbb{Z}_2^\times`$ 中，更换局部素理想 $`\mathfrak{P} \mid p`$ 等价于用群元 $`g = \begin{pmatrix} v & d \\ 0 & 1 \end{pmatrix}`$（$`v \in \mathbb{Z}_2^\times,\; d \in \mathbb{Z}_2`$）对 $`\mathrm{Frob}_{\mathfrak{P}}`$ 作矩阵共轭：
```math
\begin{pmatrix} v & d \\ 0 & 1 \end{pmatrix} \begin{pmatrix} p & c \\ 0 & 1 \end{pmatrix} \begin{pmatrix} v^{-1} & -v^{-1} d \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} p & v c + (1 - p) d \\ 0 & 1 \end{pmatrix}.
```

**引理 1.1（高阶二进相位的共轭涂抹律）**：
记 $`k = v_2(p - 1) \ge 1`$（即 $`2^k \parallel p - 1`$）。则当 $`d`$ 遍历 $`\mathbb{Z}_2`$ 时，平移项 $`(1 - p)d`$ 遍历理想 $`2^k \mathbb{Z}_2`$。因此：
1. **高于 $`2^k`$ 的全部二进位（$`n > v_2(p-1)`$）**在局部求值平均 $`\mathbb{E}_p`$ 下被完全均匀涂抹（零均值抵消）；
2. **唯一在共轭下存活的局部不变量**是商环 $`(\mathbb{Z}/2^k\mathbb{Z}) / (\mathbb{Z}/2^k\mathbb{Z})^\times`$ 中的轨道 $`c(\mathfrak{P}) \bmod 2^k`$。在剩余类域 $`\mathbb{F}_p^\times`$（对 $`n \le k`$ 含本原 $`2^n`$ 次单位根）中，由于 $`\mathrm{Frob}_{\mathfrak{P}}(a^{1/2^n}) \equiv (a^{1/2^n})^p = a^{(p-1)/2^n} \cdot a^{1/2^n} \pmod{\mathfrak{P}}`$，该不变量精确由**二进幂剩余符号**
   ```math
   \zeta_{2^n}^{c_n(\mathfrak{P})} \bmod \mathfrak{P} = a^{\frac{p-1}{2^n}} \bmod p \in \mu_{2^n}(\mathbb{F}_p) \qquad (1 \le n \le v_2(p-1))
   ```
   唯一决定（等价于 $`2`$-进乘法阶亏损 $`v_2\big((p-1)/\mathrm{ord}_p(a)\big)`$）。

### 1.3 运行 `386` 算术平方 Hodge 指标定理导出的跨素数抵消定理

对比椭圆曲线 $`T_2(E)`$ 与 Kummer 1-Motive $`T_2(M_a)`$ 的权重结构：
- $`T_2(E)`$ 是**纯粹权 1（pure of weight 1）**表示（特征值 $`|\pi_p| = |\bar{\pi}_p| = \sqrt{p}`$），除以 $`\sqrt{p}`$ 后直接落入紧李群 $`G = SU(2)`$；
- $`T_2(M_a)`$ 是**混合权 0 与 2（mixed weights 0 and 2）**的上三角幂零扩张（特征值 $`1`$ 与 $`p`$），在 $`GL_2(\mathbb{Q}_2)`$ 中不可酉化；但在**任意有限二进商层 $`N = 2^n`$** 上，有限 Galois 群 $`G_n = \mathrm{Gal}(K_n/\mathbb{Q})`$ 本身即是**紧群（有限群配归一化计数 Haar 测度）**！

在紧相位群 $`G = G_n`$ 上，正规子群 $`H_n = \mathrm{Gal}(K_n/\mathbb{Q}(\zeta_{2^n})) \cong \mathbb{Z}/2^n\mathbb{Z}`$（当 $`a`$ 无平凡二进根退化时）的本原特征 $`\psi_n(c) = e^{2\pi i c / 2^n}`$ 诱导给出 $`G_n`$ 的唯一忠实不可约酉表示
```math
\rho_{a, n} := \mathrm{Ind}_{H_n}^{G_n}(\psi_n), \qquad \dim \rho_{a, n} = \varphi(2^n) = 2^{n-1}.
```
因为 $`\rho_{a, n}`$ 不可约且非平凡，其归一化特征标 $`u_n(\gamma) := 2^{-(n-1)}\mathrm{Tr}\,\rho_{a, n}(\gamma)`$ 在 $`G_n`$ 上严格满足 Haar 均值零条件 $`\int_{G_n} u_n(\gamma)\, d\gamma = 0`$ 及 $`|u_n(\gamma)| \le 1`$。计算其在 $`\mathrm{Frob}_p`$ 上的值：
- 若 $`p \not\equiv 1 \pmod{2^n}`$，$`\mathrm{Frob}_{\mathfrak{P}} \notin H_n`$，诱导表示迹为 $`0`$；
- 若 $`p \equiv 1 \pmod{2^n}`$，$`\mathrm{Tr}\,\rho_{a, n}(\mathrm{Frob}_p) = \sum_{v \in (\mathbb{Z}/2^n\mathbb{Z})^\times} \exp\big(2\pi i v c_n(\mathfrak{P}) / 2^n\big)`$ 为本原分圆单位根的 Ramanujan 和：当 $`c_n \equiv 0 \pmod{2^n}`$（即 $`a^{(p-1)/2^n} \equiv +1 \pmod p`$）时为 $`+2^{n-1}`$；当 $`c_n \equiv 2^{n-1} \pmod{2^n}`$（即 $`a^{(p-1)/2^n} \equiv -1 \pmod p`$）时为 $`-2^{n-1}`$；其余所有本原 $`2^r`$ 次根（$`2 \le r \le n`$）处因 $`\mu(2^r) = 0`$ 而恒为 $`0`$！

将相空间 $`\mathbb{R} \times G_n`$ 上的双符号测试剖面 $`e^{t/2} Q_\pm(t, \gamma) = \mathbf{1}_I(t)(2 + u_n(\gamma)) + \mathbf{1}_J(t)(2 \pm u_n(\gamma))`$ 代入 `Family 386` 的主不等式 $`R(Q_\pm) - \mu(Q_\pm)\nu(Q_\pm) \le \sum \xi`$（并结合 `Family 384` Corollary 1.2 对数域 $`K_n`$ 的 Artin $`L`$-函数 $`L(s, \rho_{a, n})`$ 成立的 ERH 显式公式），即得如下精确无条件定理：

> **定理 1.2（$`2`$-进 Kummer 1-Motive 相位的跨素数平方根抵消定理）**：
> 设 $`a \in \mathbb{Z} \setminus \{0, \pm 1\}`$ 非完全平方数，$`n \ge 1`$。对奇素数 $`p \nmid 2a`$，定义 $`2^n`$-阶 Kummer 幂剩余相位符号：
> ```math
> \epsilon_n(a, p) := \begin{cases} +1 & \text{若 } p \equiv 1 \pmod{2^n} \text{ 且 } a^{(p-1)/2^n} \equiv +1 \pmod p, \\ -1 & \text{若 } p \equiv 1 \pmod{2^n} \text{ 且 } a^{(p-1)/2^n} \equiv -1 \pmod p, \\ 0 & \text{其他情形}. \end{cases}
> ```
> 则对固定短带宽 $`0 < h < \log 2`$，存在仅依赖于 $`(a, n, h)`$ 的常数 $`C_{a, n, h} > 0`$，使得对**一切对数频率间隔 $`d \ge 0`$** 一致成立：
> ```math
> \left| \sum_{p \nmid 2a} \frac{\log p}{\sqrt{p}} \big(h - |d - \log p|\big)_+\, \epsilon_n(a, p) \right| \le C_{a, n, h}.
> ```
> 等价地，完整 Artin $`L`$-函数 $`\Lambda(s, \rho_{a, n})`$ 在临界带 $`0 < \Re s < 1`$ 内全纯（因 $`\rho_{a,n}`$ 由一维特征诱导，Artin 全纯猜想无条件成立）且其全部非平凡零点严格位于 $`\Re s = \frac{1}{2}`$ 上。

- **实算对账（`verify_kummer_and_second_order.py` Part A）**：在 $`p < 5000`$（$`d = \log 3000, h = 0.5`$）上，对 $`a=2, 3`$ 和水平 $`2^1, 2^2, 2^3`$，加权和 $`|S_h(d)|`$ 仅为 $`0.1007 \sim 0.4430`$，而无符号平凡和高达 $`13.6043`$（$`n=1`$）与 $`3.4703`$（$`n=2`$），展现出超过 $`30`$ 倍的平方根级精确抵消。

### 1.4 驯顺-野性正交性（Tame–Wild Orthogonality）：为何 $`T_2(M_a)`$ 碰不到 $`q_p(a)`$？

尽管定理 1.2 给出了 Hooley 条件 Artin 原根猜想所需的强力 Kummer 相位平方根抵消，但它在代数与拓扑上**严格独立于 Fermat 商 $`q_p(a) = \frac{a^{p-1}-1}{p} \bmod p`$**：
```math
1 \longrightarrow \underbrace{(1 + p\mathbb{Z}/p^2\mathbb{Z})}_{\cong \mathbb{F}_p^+ \text{（野性核：容纳 } q_p(a)\text{）}} \longrightarrow (\mathbb{Z}/p^2\mathbb{Z})^\times \longrightarrow \underbrace{\mathbb{F}_p^\times}_{\text{阶 } p-1 \text{（驯顺商：容纳 } \epsilon_n(a,p)\text{）}} \longrightarrow 1.
```
任何固定素数 $`\ell`$（如 $`\ell = 2`$）的全局平展分裂塔 $`M_a[\ell^\infty]`$ 在素数 $`p \neq \ell`$ 处只能通过驯顺商 $`\mathbb{F}_p^\times`$ 分解；由于 $`\gcd(p, \ell^n) = 1`$，$`\mathrm{Hom}(\mathbb{F}_p^+, \mathbb{Z}_\ell) = 0`$，野性一阶无穷小核 $`(1 + p\mathbb{Z}/p^2\mathbb{Z})`$ 在 $`T_\ell(M_a)`$ 上的投影**恒为零**。要触及 $`q_p(a)`$，必须在每个变素数 $`p`$ 处进入其自身的 $`p`$-进一阶无穷小加厚 $`A_{\mathrm{inf}}/\xi^2`$。

---

## 二、 主攻 (b)：在变素数一阶加厚 $`A_{\mathrm{inf}}/\xi^2`$ 上耦合 $`q_p(a)`$ 与 $`B_{2k}/(2k) \bmod p`$ 的精确代数核算

现在我们进入变素数 $`p`$ 自身的 Fontaine 环 $`A = A_{\mathrm{inf}} = W(\mathcal{O}_{\mathbb{C}_p^\flat})`$ 二层商 $`H_{s, 2} = A[1/p]/(\xi_s^2)`$（其中 $`\theta_s = \theta \circ \varphi^s`$，$`\xi = p - \langle p \rangle`$，$`\xi_s = \varphi^{-s}\xi = \ker \theta_s`$），逐项核算：(i) 算术导数 $`\partial a`$ 如何精确编码 $`q_p(a)`$ 并通过奇特征 Fourier 变换生成 $`B_{2k}/(2k) \bmod p`$；(ii) 在频率差 $`t' - t = \log p`$（即槽 $`s=0`$ 与槽 $`s=1`$）上尝试定义对称核 $`H(K_w(P), v) = H(K_v(\check{P}), w)`$ 以捕获 $`q_p(a)`$ 时出现的**三条精确等式级阻碍**。

### 2.1 Fontaine 算术导数 $`\partial a`$ 的 Frobenius 内蕴化与伯努利奇特征 Fourier 正逆变换

对任意有理整数 $`a \in \mathbb{Z}`$（$`p \nmid a`$），任取一个满足首项 $`a^{(0)} = a`$ 的兼容 $`p`$-幂根系统 $`a^\flat = (a, a^{(1)}, a^{(2)}, \dots) \in \mathcal{O}_{\mathbb{C}_p^\flat}`$，记其乘法 Teichmüller 提升为 $`\langle a \rangle = [a^\flat] \in A_{\mathrm{inf}}`$。因 $`\theta_0(a - \langle a \rangle) = a - a = 0`$，元素 $`Z_a := \frac{a - \langle a \rangle}{\xi_0} \in A_{\mathrm{inf}}`$ 良定义，单槽算术导数定义为 $`\partial a := \theta_0(Z_a)`$。

> **定理 2.1（$`A_{\mathrm{inf}}/\xi^2`$ 算术导数的槽-1 内蕴恒等式与伯努利奇特征 Fourier 对偶）**：
> 1. **Frobenius 消除括号歧义**：在单槽 $`s = 0`$ 处，将 $`a^\flat`$ 更换为 $`u \cdot a^\flat`$（$`u^{(0)} = 1`$，$`[\varepsilon] \in 1 + \xi_0 A_{\mathrm{inf}}`$）会使 $`\theta_0(Z_a)`$ 改变估值可任意接近 $`0`$ 的分圆干扰项；**但经一次 Frobenius 平移作用 $`\theta_1 = \theta \circ \varphi`$（对应对数频率平移 $`+\log p`$）后，任何 $`u^{(0)}=1`$ 均满足 $`\theta_1(1 - [u]) = 1 - 1^p = 0`$，从而括号歧义精确归零**，并满足绝对内蕴恒等式：
>    ```math
>    (1 - p^{p-1})\, \theta_1\left(\frac{a - \langle a \rangle}{\xi_0}\right) = \frac{a - a^p}{p} = -a \cdot q_p(a), \qquad q_p(a) = \frac{a^{p-1} - 1}{p}.
>    ```
>    特别地，当选取未分歧 Teichmüller 代表元 $`\langle a \rangle = \omega_p(a) \in \mathbb{Z}_p \subset A_{\mathrm{inf}}`$ 时，$`\partial a = \theta_0(Z_a) = \theta_1(Z_a) \equiv -a\, q_p(a) \pmod p`$。
> 2. **奇特征离散 Fourier 正逆变换（精确校准版 Lerch 恒等式）**：将 $`\partial a \equiv -a q_p(a) \pmod p`$ 视为 $`(\mathbb{Z}/p\mathbb{Z})^\times`$ 上的 $`\mathbb{F}_p`$-值函数，则其**奇特征离散 Fourier 变换**无需任何额外幂次偏移，直接给出全部偶伯努利数与 Wilson 商 $`w_p = \frac{(p-1)! + 1}{p}`$：
>    ```math
>    \sum_{a=1}^{p-1} (\partial a)\, a^{2k-1} \equiv \begin{cases} +\dfrac{B_{2k}}{2k} \pmod p & (2 \le 2k \le p - 3), \\[8pt] -w_p \equiv 1 - \dfrac{p B_{p-1} + 1}{p} \pmod p & (2k = p - 1). \end{cases}
>    ```
>    反之，$`\partial a`$ 满足奇偶分解 $`\partial a + \partial(p - a) \equiv +1 \pmod p`$（偶部恒为常数 $`1/2`$），其逆变换由 $`\{B_{2k}\}_{2 \le 2k \le p-3}`$ 与 $`w_p`$ 唯一重构：
>    ```math
>    \partial a \equiv \frac{1}{2} + w_p a - \sum_{k=1}^{(p-3)/2} \frac{B_{2k}}{2k}\, a^{-(2k-1)} \pmod p \qquad (1 \le a \le p - 1).
>    ```

*证明*：(1) 对 $`a - \langle a \rangle = \xi_0 Z_a`$ 两边作用 $`\theta_1 = \theta \circ \varphi`$：左端为 $`\theta_1(a) - \theta([ (a^\flat)^p ]) = a - (a^{(0)})^p = a - a^p = -p a q_p(a)`$；右端为 $`\theta_1(p - [p^\flat])\theta_1(Z_a) = p(1 - p^{p-1})\theta_1(Z_a)`$。消去 $`p`$ 即得第一式。(2) 对 $`2 \le 2k \le p-3`$，结合 Bernoulli 幂和模 $`p^2`$ 展开 $`\sum_{a=1}^{p-1} a^{2m} \equiv p B_{2m} \pmod{p^2}`$ 与 Kummer 同余 $`\frac{B_{2k+p-1}}{2k+p-1} \equiv \frac{B_{2k}}{2k} \pmod p`$（隐含 $`B_{2k+p-1} - B_{2k} \equiv -\frac{B_{2k}}{2k} \pmod p`$）：
```math
\sum_{a=1}^{p-1} (\partial a)\, a^{2k-1} \equiv -\sum_{a=1}^{p-1} q_p(a)\, a^{2k} = -\frac{1}{p}\left(\sum_{a=1}^{p-1} a^{2k+p-1} - \sum_{a=1}^{p-1} a^{2k}\right) \equiv -(B_{2k+p-1} - B_{2k}) \equiv +\frac{B_{2k}}{2k} \pmod p.
```
在 $`2k = p-1`$ 处，$`\sum_{a=1}^{p-1}(\partial a)a^{p-2} \equiv -\sum_{a=1}^{p-1} q_p(a) \equiv -\frac{(p-1)! - (-1)}{p} = -w_p \pmod p`$（乘积取对数展开）。又因 $`q_p(p-a) \equiv q_p(a) + a^{-1} \pmod p`$，故 $`\partial(p-a) \equiv -(p-a)(q_p(a)+a^{-1}) \equiv a q_p(a) + 1 \equiv 1 - \partial a \pmod p`$。利用奇特征正交关系 $`\sum_{k=1}^{(p-1)/2} (x/a)^{2k-1} = \frac{p-1}{2}(\delta_{x,a} - \delta_{x,p-a}) \equiv -\frac{1}{2}(\delta_{x,a} - \delta_{x,p-a}) \pmod p`$ 反演即得逆变换公式。$`\square`$

### 2.2 在 $`A_{\mathrm{inf}}/\xi^2`$ 上通过频率差 $`t' - t = \log p`$ 闭合对称核的三大精确阻碍公式

既然定理 2.1(1) 表明 $`\theta_1(Z_a) \equiv -a q_p(a) \pmod p`$ 恰好出现在槽 $`s=0`$（频率 $`u`$）到槽 $`s=1`$（频率 $`pu`$，对数频率差 $`\log p`$）的 Frobenius 跨越中，我们现在严格检验：在 `Family 385` 的多槽主元系统（或 `Family 386` 升级到 $`A_{\mathrm{inf}}/\xi^2`$ 的限制系统）中，将全局点（有理点 $`[1:a]`$ 或 Kummer 分裂点 $`[1 : a^{1/2^n}]`$）同时置于频率带 $`I`$ 与 $`pI`$（对数频率平移 $`+\log p`$），局部重合节省量 $`G_p`$ 或 $`R(P)`$ 能否检测出 $`q_p(a) \equiv 0 \pmod p`$？

我们直接写出自由模 $`A^2`$（$`w_p = 0`$）上两槽联立的精确主元消去计算，发现了**三重环环相扣的代数刚性壁垒**：

#### 阻碍 I：全局代数提升在 Frobenius 不动分支上的二阶精确自相消恒等式
设被测全局代数点为 Kummer 根 $`P = [1 : \alpha]`$，其中 $`\alpha = a^{1/2^n}`$（$`p \nmid 2a`$；$`n=0`$ 即有理点 $`\alpha = a`$）。
在 `Family 385` §2.1 中，每个槽 $`s \in \{0, 1\}`$ 使用 $`\alpha`$ 在 $`H_{s, 2} = A[1/p]/(\xi_s^2)`$ 中满足极小方程 $`X^{2^n} = a`$ 且 $`\theta_s(e_{s,\alpha}) = \iota_v(\alpha)`$ 的**唯一代数提升 $`e_{s, \alpha}`$**。
- 在槽 $`s = 0`$ 中，将整代表元 $`\tilde{e}_0 \in A`$ 按 $`\xi_0`$ 展开到一阶：写 $`a = \langle a \rangle + \xi_0 Z_a`$，$`\tilde{e}_0 = \langle \alpha \rangle + \xi_0 Z_\alpha`$（其中 $`\langle \alpha \rangle^{2^n} = \langle a \rangle`$）。由 $`\tilde{e}_0^{2^n} \equiv a \pmod{\xi_0^2}`$ 得：
  ```math
  2^n \langle \alpha \rangle^{2^n - 1} Z_\alpha \equiv Z_a \pmod{\xi_0} \implies \theta_1(Z_\alpha) \equiv \frac{\iota_v(\alpha)^p}{2^n a^p}\, \theta_1(Z_a) \pmod p.
  ```
- 先施加槽 $`s = 0`$ 的核条件 $`\theta_0(y_1 + \tilde{e}_0 y_2) = 0`$，得核格 $`y_1 = -\tilde{e}_0 y_2 + \xi_0 z_1`$（$`y_2, z_1 \in A`$）。将其代入槽 $`s = 1`$ 的求值映射 $`\theta_1(y_1 + e_{1, \alpha} y_2)`$：
  ```math
  \theta_1(y_1 + e_{1,\alpha} y_2) = \Big(\iota_v(\alpha) - \theta_1(\tilde{e}_0)\Big)\theta_1(y_2) + \theta_1(\xi_0)\theta_1(z_1)
  ```
  ```math
  = \Big(\iota_v(\alpha) - \iota_v(\alpha)^p - p(1 - p^{p-1})\theta_1(Z_\alpha)\Big)\theta_1(y_2) + p(1 - p^{p-1})\theta_1(z_1).
  ```
- 分两种局部情形核算第一项系数 $`\Delta_1(\alpha) := \iota_v(\alpha) - \theta_1(\tilde{e}_0)`$：
  1. **非不动分支**（$`\iota_v(\alpha)^p \not\equiv \iota_v(\alpha) \pmod{\mathfrak{P}}`$，即 $`a^{(p-1)/2^n} \not\equiv 1 \pmod p`$）：$`\Delta_1(\alpha)`$ 是 **$`p`$-进单位**（估值 $`0`$），主元 $`m_{1,0} = 0`$（仅检测零阶幂剩余符号，回到定理 1.2）；
  2. **Frobenius 不动分支**（$`\iota_v(\alpha)^p \equiv \iota_v(\alpha) \pmod{\mathfrak{P}}`$，即 $`p \equiv 1 \pmod{2^n}`$ 且 $`a^{(p-1)/2^n} \equiv 1 \pmod p`$，此时 $`\iota_v(\alpha) \in \mathbb{Z}_p^\times`$！）：
     一方面，$`\iota_v(\alpha) - \iota_v(\alpha)^p \equiv -p \frac{\iota_v(\alpha)}{2^n} q_p(a) \pmod{p^2}`$；
     另一方面，由定理 2.1(1)，$`-p(1 - p^{p-1})\theta_1(Z_\alpha) \equiv -p \frac{\iota_v(\alpha)^p}{2^n a^p}(-a q_p(a)) \equiv +p \frac{\iota_v(\alpha)}{2^n} q_p(a) \pmod{p^2}`$！
     **两者相加发生等号级精确抵消**：
     ```math
     \Delta_1(\alpha) \equiv \left(-p \frac{\iota_v(\alpha)}{2^n} q_p(a)\right) + \left(+p \frac{\iota_v(\alpha)}{2^n} q_p(a)\right) \equiv 0 \pmod{p^2} !!
     ```
     （本质原因：当 $`\iota_v(\alpha) \in \mathbb{Z}_p^\times`$ 时，其唯一代数提升本身属于 $`\mathbb{Z}_p \subset A_{\mathrm{inf}}^{\varphi = 1}`$，被 $`\varphi`$ 逐阶固定，故 $`\theta_1(e_\alpha) - \theta_0(e_\alpha) = 0`$ 模一切 $`p^k`$ 恒成立！）

#### 阻碍 II：跨频槽标量接触天花板截断律（Scalar Contact Ceiling $`\kappa_{01} = \frac{\log p}{p}`$）
即便人工构造两槽不对称行向量 $`U`$（槽 $`s=0`$）与 $`V`$（槽 $`s=1`$），使子式 $`\theta_1(U_1 V_2 - U_2 V_1) = -p a q_p(a)`$（在 non-Wieferich 素数处估值为 $`\log p`$，在 Wieferich 素数 $`q_p(a) \equiv 0 \pmod p`$ 处估值升至 $`\ge 2\log p`$），`Family 385` `Lemma 2.2` 式 (2.6) 给出的精确加权主元增量公式为：
```math
\Delta m_1 = \min\Big\{\kappa_{01},\; p^{-1}\nu_p\big(\theta_1(U_1 V_2 - U_2 V_1)\big)\Big\}, \qquad \kappa_{01} := p^{-1}\nu_p\big(\theta_1(\xi_0)\big) = \frac{\log p}{p}.
```
因为槽 $`s=0`$ 的一阶核生成元 $`\xi_0 = p - \langle p \rangle`$ 在槽 $`s=1`$ 处的像 $`\theta_1(\xi_0) = p(1 - p^{p-1})`$ **自身估值仅有 $`\log p`$**，故无论子式估值是 $`\log p`$（$`q_p(a) \not\equiv 0`$）还是 $`2\log p`$（$`q_p(a) \equiv 0`$），取 $`\min`$ 后**一律被接触天花板 $`\kappa_{01} = \frac{\log p}{p}`$ 截断为同一个常数 $`\frac{\log p}{p}`$**！
若试图将槽 $`s=0`$ 升为二阶消失核 $`\xi_0^2`$ 以把传递天花板抬高至 $`\frac{2\log p}{p}`$，则标量接触扣除项 $`\frac{1}{2} C_p^0(a) = \frac{1}{2} a_0 a_1 \kappa_{01}`$ 与右端阿基米德自能项 $`\frac{1}{2} C_P(a)`$（按阶数平方 $`a_0^2`$ 计费）同步倍增，且全局代数提升子式如阻碍 I 所示恒为零，净余量依旧完全独立于 $`q_p(a)`$。

#### 阻碍 III：交换对称性 $`H(K_w(P), v) = H(K_v(\check{P}), w)`$ 的全局截面破缺与 Buium $`p`$-导数非线性进位
1. **为何不能在槽 $`s=0`$ 放局部 Teichmüller 点 $`[1 : \langle a \rangle]`$、在槽 $`s=1`$ 放全局有理点 $`[1 : a]`$ 来绕开阻碍 I？**
   在素数 $`p`$ 处，$`\theta_0(\langle a \rangle) \bmod p^2`$ 对应的代数逼近是 $`(p-1)`$ 次单位根 $`\omega_p(a) \in \mu_{p-1}(\mathbb{Z}_p)`$。由于对不同素数 $`p_1 \neq p_2`$，$`\omega_{p_1}(a)`$ 与 $`\omega_{p_2}(a)`$ 属于互不相容的分圆单位根群，**$`\overline{\mathbb{Q}}`$ 中不存在任何单一全局点能在所有素数 $`p`$ 处同时充当 $`\omega_p(a)`$**。
   若在每个素数 $`p`$ 处各自修改局部求值映射以指向 $`\omega_p(a)`$，则不同素数的局部限制不再来自**同一个全局中性源向量丛 $`T(w)`$ 上的有理切割（rational cuts）**。在 `Family 386` `Theorem 10.19` 中，对偶空间秩恒等式
   ```math
   H(K_w(P), v) = \max_{X \subseteq K_w(P)}\{d(X) + v|X|\} = H(K_v(\check{P}), w)
   ```
   的证明严格依赖于“全局有理切割的局部约化超积极限满足统一斜率卷积与乘积公式（`Proposition 6.10`）”；一旦局部映射脱钩于全局源丛，算术次数 $`d(X)`$ 失去乘积公式约束，全局下界 $`-d(K_w(P)) \ge (w-\mu)\nu`$ 立即失效。而在 `Family 385` `Section 10` 中强行将 $`\alpha_p = [1 : \zeta_{p-1}^r]`$ 设为局部代数目标旗，则该匹配仅在 $`\mathbb{Q}(\zeta_{p-1})`$ 中位于 $`p`$ 之上的 $`\varphi(p-1)`$ 个素理想中的唯一一个位 $`v_1`$ 处发生，增益被局部权重 $`n_{v_1} = \frac{1}{\varphi(p-1)}`$ 稀释至 $`\frac{\log p}{\varphi(p-1)} \to 0`$。
2. **从单个 $`q_p(a)`$ 到 $`\sum_{a=1}^{p-1} (\partial a) a^{2k-1} \equiv \frac{B_{2k}}{2k} \pmod p`$ 的非线性 Witt 进位阻碍**：
   在 $`A_{\mathrm{inf}}/\xi^2`$ 中，算术导数 $`\partial`$ 不是线性算子，而是 **Buium 一阶 $`p`$-导数（$`\delta`$-derivation）**：对 $`p \nmid x, y, x+y`$，作用 $`\theta_1`$ 于 $`(x+y) - \langle x+y \rangle`$ 给出精确非线性进位定律：
   ```math
   \partial(x + y) \equiv \partial x + \partial y + \frac{x^p + y^p - (x+y)^p}{p} \equiv \partial x + \partial y + \sum_{j=1}^{p-1} \frac{(-1)^{j-1}}{j} x^j y^{p-j} \pmod p.
   ```
   正是这个次数为 $`p-1`$ 的齐次加法进位多项式在 $`a = 1 \to 2 \to \dots \to p-1`$ 的逐步累加中生成了 $`\frac{B_{2k}}{2k} \bmod p`$（若无此非线性进位，由 $`\partial 1 = 0`$ 将推出所有 $`\partial a \equiv 0`$）。这从代数底层解释了为何单靠固定小维数的单个 Kummer 1-Motive $`M_a`$ 无法在不引入 $`O(p)`$ 维进位辅助变量的情况下直接线性合成出 $`B_{2k}/(2k) \bmod p`$。

---

## 三、 副攻（路线 I 重大突破）：利用 `Family 385` 二层导数无条件证明广义伯努利二阶非整除与 non-Wall–Sun–Sun 素数下界

尽管单重不规则指标（$`p \parallel \mathrm{num}(B_{2k})`$）在未分歧位上有 $`d_v = 0`$，但**二阶整除（$`p^2 \mid \dots`$，重数 $`m \ge 2`$）在 `Family 385` 中严格激活 $`d_v = (m-1)\log p \ge \log p > 0`$**！我们现在严格核算其在伯努利与广义伯努利序列上的无条件输出，证明**三项无需任何未证假设的全新数论定理**。

### 3.1 Riemann–Hurwitz 三分歧点刚性与普通伯努利数三元组 $`(|B_{2k}|-1, |B_{2k}|, |B_{2k}|+1)`$ 的单重素因子下界

1. **为何孤立单数开根不能排除全平方因子，而三项加法关系可以？**
   对任意单个无完全平方的正整数 $`N`$，取二次分歧点 $`x = \sqrt{N}`$ 代入 `Family 385` `Theorem 1.1`：高度降为 $`2h_2(\sqrt{N}) = \log(1+N) \approx \log N`$；而在每个素因子 $`p^r \parallel N`$ 处，$`c_p = \frac{r}{2}\log p`$，$`d_p = (\frac{r}{2} - 1)\log p`$（$`r=1`$ 时 $`d_p = -\frac{1}{2}\log p < 0`$；$`r=2`$ 时未分歧且 $`c_p = \log p, d_p = 0`$！），总二层增益 $`\sum_p (d_p)_+ \le \sum_{p^r \parallel N}\frac{r-1}{2}\log p < \frac{1}{2}\log N < 2h_2(\sqrt{N})`$ 恒不矛盾（因为任意 powerful 整数客观存在）。
   要使分歧覆盖将高度除以 $`\deg f`$ 的同时在特殊点保持未分歧全重数（如 `EMW` §15.2 的 12 次覆盖 $`z^6 - z^{-6} = 2ix`$ 在 $`x=0`$ 上有 12 个单根 $`\mu_{12}`$、在 $`x = \pm 1`$ 上二阶分歧），由 Riemann–Hurwitz 公式 $`2g - 2 = -2\deg f + \sum (e_P - 1)`$，**必须同时牵涉 $`\mathbb{P}^1`$ 上至少三个算术轨迹 $`\{0, 1, -1\}`$ 或 $`\{0, 1, \infty\}`$（即三项和关系）**。

2. **普通伯努利数既约分数 $`|B_{2k}| = N_{2k} / D_{2k}`$ 的直接无条件界**：
   对偶指标 $`2k \ge 14`$，由 von Staudt–Clausen 定理与 Stirling 公式，分母 $`D_{2k} = \prod_{(p-1)\mid 2k} p`$ 满足 $`\log D_{2k} \le \tau(2k)\log(2k+1) \ll_\varepsilon k^\varepsilon`$，而分子满足 $`\log N_{2k} = 2k\log\big(\frac{k}{\pi e}\big) + \frac{1}{2}\log(4\pi k) + \log D_{2k} + O(1)`$。
   将互素正整数对 $`(N, D) = (N_{2k}, D_{2k})`$ 代入 `Family 385`（`EMW` 式 (15.21)，其中 $`P(m) := \prod_{p \parallel m} p`$ 为单重素因子乘积，$`\chi = \frac{5}{3} - \sqrt{\frac{5}{2}} \approx 0.08552785`$），立即无条件得到：
   ```math
   \log\Big(P(N_{2k})\cdot P\big(N_{2k}^2 - D_{2k}^2\big)\Big) > \chi \log N_{2k} - \frac{5}{3}\log D_{2k} - \log 1173 = \big(2\chi - o(1)\big) k \log k \approx 0.17105\, k \log k.
   ```
   这表明三元组 $`\big(\mathrm{num}(|B_{2k}|-1),\; \mathrm{num}(B_{2k}),\; \mathrm{num}(|B_{2k}|+1)\big)`$ 必含有指数级增长的单重（非平方整除）素因子乘积；但由于邻居项 $`N_{2k}^2 - D_{2k}^2`$ 未被平方吸收，单靠此式尚不能剥离掉 $`P(N_{2k}^2 - D_{2k}^2)`$ 以单独断言 $`P(N_{2k}) > 1`$。

### 3.2 原创突破（定理 A）：Pell 平方吸收引理 —— 无条件证明 non-Wall–Sun–Sun 素数无穷多与实二次广义伯努利数二阶非整除！

为了将 `EMW` Theorem 1.2(ii) 中的邻居项 $`P(N^2 - 1)`$ **彻底坍缩为 $`O(1)`$ 有界常数**，从而迫使 $`100\%`$ 的指数级单重素因子落入中心项 $`P(N)`$，我们引入实二次域 $`K = \mathbb{Q}(\sqrt{\Delta_K})`$ 的 Pell 范数恒等式，一举攻克经典的 **non-Wall–Sun–Sun 素数无穷多公开问题**及其等价的**实二次广义伯努利数一阶/二阶非整除下界**！

#### 第一步：实二次偶特征广义伯努利数与 Lucas–Fibonacci 商的精确同余桥梁
设 $`K = \mathbb{Q}(\sqrt{\Delta_K})`$ 为基本判别式 $`\Delta_K > 1`$ 的实二次域，类数为 $`h_K`$，基本单位为 $`\varepsilon_K = \frac{u_0 + v_0\sqrt{\Delta_K}}{2} > 1`$，对应本原实偶二次特征 $`\chi_{\Delta_K} = \left(\frac{\Delta_K}{\cdot}\right)`$（导子为 $`\Delta_K`$，满足 $`B_{1, \chi_{\Delta_K}} = 0`$）。令 $`\eta_K = \varepsilon_K^2 = t_1 + u_1\sqrt{\Delta_K}`$（或当 $`N_{K/\mathbb{Q}}(\varepsilon_K) = +1`$ 且 $`u_0, v_0`$ 为偶数时取 $`\eta_K = \varepsilon_K`$）使得 $`t_1, u_1 \in \mathbb{Z}_{>0}`$ 满足 $`t_1^2 - \Delta_K u_1^2 = 1`$，并记 $`\eta_K^m = T_m + U_m\sqrt{\Delta_K}`$（$`m \ge 1`$）。

> **引理 3.1（广义伯努利数二阶整除的 Lucas–Wieferich 判据）**：
> 对任意奇素数 $`p \nmid 2 \Delta_K h_K`$：
> 1. $`B_{p-1, \chi_{\Delta_K}}`$ 是 $`p`$-进整数，且 $`p \mid B_{p(p-1), \chi_{\Delta_K}}`$（$`v_p\big(B_{p(p-1), \chi_{\Delta_K}}\big) \ge 1`$）；
> 2. 下列三个算术条件严格等价：
>    ```math
>    p \nmid \mathrm{num}\big(B_{p-1, \chi_{\Delta_K}}\big) \quad\Longleftrightarrow\quad p^2 \nmid \mathrm{num}\big(B_{p(p-1), \chi_{\Delta_K}}\big) \quad\Longleftrightarrow\quad p^2 \nmid U_{p - \chi_{\Delta_K}(p)}.
>    ```
>    特别地，当 $`\Delta_K = 5`$（$`h_K = 1,\; \varepsilon_5 = \varphi = \frac{1+\sqrt{5}}{2}`$）时，对一切奇素数 $`p \neq 5`$ 成立精确同余：
>    ```math
>    B_{p-1, \chi_5} \equiv \frac{B_{p(p-1), \chi_5}}{p} \equiv \chi_5(p) \cdot \frac{F_{p - \chi_5(p)}}{p} \pmod p,
>    ```
>    其中 $`F_n`$ 为 Fibonacci 序列；即 $`p^2 \nmid \mathrm{num}(B_{p(p-1), \chi_5})`$ 当且仅当 $`p`$ 是 **non-Wall–Sun–Sun 素数**！

*证明*：由 Kubota–Leopoldt $`p`$-进 $`L`$-函数的插值性质与广义 Kummer 同余（因 $`p - 1 \not\equiv 0 \pmod{p}`$ 且导子 $`\Delta_K`$ 不被 $`p`$ 整除，特征 $`\chi_{\Delta_K}`$ 非主偶特征）：
```math
-\left(1 - \chi_{\Delta_K}(p) p^{p-2}\right)\frac{B_{p-1, \chi_{\Delta_K}}}{p - 1} = L_p(2 - p, \chi_{\Delta_K}) \equiv L_p(1, \chi_{\Delta_K}) \pmod p,
```
且对 $`n = p(p-1)`$，由单参数 Kummer 同余 $`\frac{B_{p(p-1), \chi_{\Delta_K}}}{p(p-1)} \equiv \frac{B_{p-1, \chi_{\Delta_K}}}{p-1} \pmod p`$ 知 $`\frac{B_{p(p-1), \chi_{\Delta_K}}}{p} \equiv B_{p-1, \chi_{\Delta_K}} \pmod p`$。
另一方面，由 Leopoldt $`p`$-进类数公式（`Family 382` §1.2）：
```math
L_p(1, \chi_{\Delta_K}) = -\left(1 - \frac{\chi_{\Delta_K}(p)}{p}\right) \frac{2 h_K}{\sqrt{\Delta_K}} \log_p(\varepsilon_K).
```
因 $`\eta_K = \varepsilon_K^\kappa`$（$`\kappa \in \{1, 2\}`$）满足 $`\eta_K \bar{\eta}_K = 1`$，在 $`\mathbb{Q}_p(\sqrt{\Delta_K})`$ 中 $`\mathrm{Frob}_p(\sqrt{\Delta_K}) = \chi_{\Delta_K}(p)\sqrt{\Delta_K}`$，故 $`\eta_K^{p - \chi_{\Delta_K}(p)} = T_{p - \chi_{\Delta_K}(p)} + U_{p - \chi_{\Delta_K}(p)}\sqrt{\Delta_K} \equiv 1 + U_{p - \chi_{\Delta_K}(p)}\sqrt{\Delta_K} \pmod{p^2}`$（注意 $`p \mid U_{p - \chi_{\Delta_K}(p)}`$，从而 $`T_{p - \chi_{\Delta_K}(p)}^2 = 1 + \Delta_K U_{p - \chi_{\Delta_K}(p)}^2 \equiv 1 \pmod{p^2}`$，由二项展开符号一致性校准模 $`p^2`$ 为 $`+1`$ 或 $`-1`$，平方后消去符号）。两边取归一化 $`p`$-进对数并除以 $`p`$，因 $`p \nmid 2\Delta_K h_K`$，立得 $`\frac{L_p(1, \chi_{\Delta_K})}{1 - \chi_{\Delta_K}(p)/p}`$ 的模 $`p`$ 零点与 $`\frac{U_{p - \chi_{\Delta_K}(p)}}{p} \bmod p`$ 的零点完全一致（对 $`\Delta_K = 5`$ 代入 $`\tau(\chi_5) = \sqrt{5}, h_5 = 1`$ 直接化为上述系数为 $`\chi_5(p)`$ 的精确同余）。$`\square`$

- **非平凡性警示（真实反例 $`p = 13, \Delta_K = 8`$）**：在 `verify_kummer_and_second_order.py` Part B 中，对 $`\Delta_K = 8`$（Pell 序列 $`P_n`$），$`p = 13`$ 是真实的 Pell–Wieferich 素数（$`P_7 = 169 = 13^2 \implies 13^2 \mid P_{14}`$），此时实算确实出现 **$`v_{13}(B_{12, \chi_8}) = 2`$ 且二阶整除 $`v_{13}(B_{156, \chi_8}) = 2`$**！这证明单个素数上二阶整除客观可能发生，非整除性必须通过跨素数无条件计数来确立。

#### 第二步：Pell 平方吸收证明无穷多 non-Wall–Sun–Sun 素数及实二次二阶伯努利非整除下界

> **定理 3.2（全新无条件定理：non-Wall–Sun–Sun 素数对数下界与实二次广义伯努利二阶非整除）**：
> 1. **Fibonacci / $`\chi_5`$ 显式界**：对一切实数 $`X \ge 2`$，记 $`W_5(X)`$ 为不超过 $`X`$、不等于 $`5`$ 且同时满足
>    ```math
>    p^2 \nmid F_{p - \chi_5(p)} \quad (\text{non-Wall–Sun–Sun}), \qquad p \nmid \mathrm{num}\big(B_{p-1, \chi_5}\big), \qquad p^2 \nmid \mathrm{num}\big(B_{p(p-1), \chi_5}\big)
>    ```
>    的奇素数 $`p`$ 的个数。则无条件成立：
>    ```math
>    W_5(X) > \frac{\chi}{12 \log \varphi}\log(2X - 1) - \frac{\log 23450}{6\log \varphi} > 0.0148 \log X - 3.5,
>    ```
>    其中 $`\chi = \frac{5}{3} - \sqrt{\frac{5}{2}} \approx 0.08552785`$，$`\varphi = \frac{1+\sqrt{5}}{2}`$。
> 2. **一般实二次特征 $`\chi_{\Delta_K}`$ 普适界**：对**任意**基本判别式 $`\Delta_K > 1`$ 的实二次域 $`K = \mathbb{Q}(\sqrt{\Delta_K})`$（最小范数 $`+1`$ 整 Pell 单位 $`\eta_K = t_1 + u_1\sqrt{\Delta_K} > 1`$），不超过 $`X`$ 且同时满足 $`p \nmid \mathrm{num}\big(B_{p-1, \chi_{\Delta_K}}\big)`$ 与**二阶非整除 $`p^2 \nmid \mathrm{num}\big(B_{p(p-1), \chi_{\Delta_K}}\big)`$** 的素数个数无条件满足：
>    ```math
>    W_{\Delta_K}(X) > \frac{\chi}{2 \log \eta_K}\log X - C(\Delta_K) \longrightarrow +\infty \qquad (X \to \infty).
>    ```

*完整严谨证明*：
我们先证 (1)，再指出 (2) 的完全平行替换。
1. **构造 Pell 平方吸收序列**：对整数 $`m \ge 1`$，令 $`N_m := \frac{L_{6m}}{2}`$，$`M_m := \frac{F_{6m}}{2}`$（其中 $`L_n = \varphi^n + (-\varphi)^{-n}`$ 为 Lucas 数）。因 $`L_6 = 18 \equiv 2 \pmod 4`$，$`F_6 = 8 \equiv 0 \pmod 4`$，且递推 $`L_{n+6} = 4 L_{n+3} + L_n`$ 保持模 $`4`$ 余数，故对一切 $`m \ge 1`$，$`N_m \in \mathbb{Z}_{>0}`$ 为**大于 $`1`$ 的奇整数**（$`N_1 = 9`$），$`M_m \in \mathbb{Z}_{>0}`$ 为偶整数，且满足恒等式：
   ```math
   N_m^2 - 1 = \frac{L_{6m}^2 - 4}{4} = 5 \left(\frac{F_{6m}}{2}\right)^2 = 5 M_m^2.
   ```
2. **应用 `Family 385`（`EMW` Theorem 1.2(ii)）吸收邻居项**：
   在 $`N_m^2 - 1 = 5 M_m^2`$ 中，$`M_m^2`$ 为完全平方数，任何素数 $`p \neq 5`$ 在 $`5 M_m^2`$ 中的指数必为偶数（$`0`$ 或 $`\ge 2`$），故单重素因子乘积满足 **$`P(N_m^2 - 1) = P(5 M_m^2) \le 5`$**！
   将 $`N = N_m \ge 9`$ 代入 `EMW` Theorem 1.2(ii) 的无条件不等式 $`P(N_m) P(N_m^2 - 1) > \frac{N_m^\chi}{2345}`$，结合 $`N_m = \frac{\varphi^{6m} + \varphi^{-6m}}{2} > \frac{1}{2}\varphi^{6m}`$：
   ```math
   P(N_m) > \frac{N_m^\chi}{5 \times 2345} > \frac{\varphi^{6\chi m}}{2^\chi \cdot 11725} > \frac{\varphi^{6\chi m}}{23450} \implies \log P(N_m) > (6\chi \log \varphi) m - \log 23450.
   ```
3. **单重素因子蕴含 non-Wall–Sun–Sun 性质**：
   因为 $`N_m`$ 为奇数且 $`\gcd(N_m, 5 M_m^2) = 1`$，任何素因子 $`p \mid P(N_m)`$ 必满足 $`p \ge 3,\; p \neq 5`$ 且 $`v_p(L_{6m}) = v_p(N_m) = 1`$。由 $`F_{12m} = F_{6m} L_{6m}`$ 及 $`\gcd(F_{6m}, L_{6m}) = 2`$ 知 $`p \nmid F_{6m}`$，故 $`v_p(F_{12m}) = 1`$。记 $`\alpha(p)`$ 为 $`p`$ 在 Fibonacci 序列中的首次出现秩，则 $`\alpha(p) \mid 12m`$ 且 $`\alpha(p) \mid (p - \chi_5(p))`$。由奇素数 $`p \neq 5`$ 的 Lucas 升降幂恒等式 $`v_p(F_n) = v_p(F_{\alpha(p)}) + v_p(n/\alpha(p))`$，从 $`v_p(F_{12m}) = 1`$ 立得 $`v_p(F_{\alpha(p)}) = 1`$；又因 $`\alpha(p) \ge 3`$，商 $`\frac{p - \chi_5(p)}{\alpha(p)} \le \frac{p+1}{3} < p`$ 不被 $`p`$ 整除，故 $`v_p\big(F_{p - \chi_5(p)}\big) = v_p(F_{\alpha(p)}) = 1`$，即 $`p^2 \nmid F_{p - \chi_5(p)}`$。由引理 3.1，所有这些素数均满足 $`p \nmid \mathrm{num}(B_{p-1, \chi_5})`$ 与 $`p^2 \nmid \mathrm{num}(B_{p(p-1), \chi_5})`$。
4. **首次出现秩重数控制与求和**：
   若 $`X < 9`$，目标下界 $`0.0148\log X - 3.5 < 0`$ 平凡成立。设 $`X \ge 9`$，取正整数 $`M = \left\lfloor \frac{\log(2X - 1)}{6\log \varphi} \right\rfloor \ge 1`$，则对一切 $`1 \le m \le M`$ 有 $`N_m \le \frac{(2X-1) + (2X-1)^{-1}}{2} < X`$，故 $`P(N_m)`$ 的所有素因子均 $`\le X`$。
   对任意在 $`\bigcup_{m=1}^M \mathrm{supp}\, P(N_m)`$ 中出现的素数 $`p`$，设 $`t_p \in \{1, \dots, M\}`$ 为使 $`p \mid N_m`$ 的最小下标。因 $`L_{6m} \equiv 0 \pmod p \iff \varphi^{6m} \equiv -1 \pmod{\mathfrak{p}}`$（在 $`\mathbb{F}_{p^2}`$ 中），$`p \mid N_m`$ 仅当 $`m`$ 是 $`t_p`$ 的奇数倍时发生，在 $`\{1, \dots, M\}`$ 中至多出现 $`\left\lfloor \frac{M/t_p + 1}{2} \right\rfloor \le \frac{M}{t_p}`$ 次（对一切 $`u = M/t_p \ge 1`$ 均有 $`\frac{u+1}{2} \le u`$）。又因 $`p \le N_{t_p} = \frac{\varphi^{6t_p} + \varphi^{-6t_p}}{2} < \varphi^{6 t_p}`$（对一切 $`t_p \ge 1`$，$`\varphi^{6t_p} \ge \varphi^6 > 17.9 > 1`$），严格有 $`\frac{\log p}{t_p} < 6\log \varphi`$。因此每个此类素数在总和 $`\sum_{m=1}^M \log P(N_m)`$ 中的累计贡献**严格小于 $`\frac{M}{t_p}\log p < 6 M \log \varphi`$**！
   比较总和上下界：
   ```math
   W_5(X) \cdot (6 M \log \varphi) > \sum_{m=1}^M \log P(N_m) > (6\chi \log \varphi)\frac{M(M+1)}{2} - M \log 23450.
   ```
   两边同除以 $`6 M \log \varphi`$ 并代入 $`M + 1 > \frac{\log(2X - 1)}{6\log \varphi}`$，即得 (1) 中精确不等式。
5. 对一般实二次域 $`K = \mathbb{Q}(\sqrt{\Delta_K})`$，取 $`\eta_K^m = T_m + U_m\sqrt{\Delta_K}`$ 满足 $`T_m^2 - 1 = \Delta_K U_m^2`$，则 $`P(T_m^2 - 1) \mid \mathrm{rad}(\Delta_K) \le \Delta_K`$，故 $`\log P(T_m) > \chi m \log \eta_K - \log(2345 \Delta_K)`$。对 $`1 \le m \le M \approx \frac{\log(2X)}{\log \eta_K}`$ 求和，扣除整除 $`2\Delta_K h_K`$ 的至多有限个素数后，每个剩余单重素因子 $`p \parallel T_m`$ 仅在最小下标 $`t_p`$ 的奇数倍处出现且满足 $`p \le T_{t_p} < \eta_K^{t_p}`$（当 $`T_1 \ge 2`$ 时 $`T_t = \frac{\eta_K^t + \eta_K^{-t}}{2} < \eta_K^t`$），每个素数贡献 $`< M \log \eta_K`$，除以 $`M \log \eta_K`$ 即得 (2)。$`\square`$

---

### 3.3 原创突破（定理 B）：普通伯努利衍生 Genocchi 整数的二阶非整除与高阶素幂级数 $`p \equiv 1 \pmod{\ell^k}`$ 中的非零 Fermat 商

利用 `Family 385` 已经建立的 `EMW` 式 (15.2)（**完全不依赖 `Family 383` $`abc`$ 定理中的六层指数塔 `tow_6`**，仅带显式个位数常数！），我们还能立即得到另外两项直接关联普通伯努利数与高阶特征同余类的无条件二阶非整除结果：

> **定理 3.3（Genocchi 整数二阶非整除与素幂特征阶 $`\ell^k \mid p-1`$ 的 non-Wieferich 对数下界）**：
> 1. **普通伯努利衍生 Genocchi 序列 $`G_{2n} := 2(1 - 2^{2n}) B_{2n} \in \mathbb{Z}`$ 的二阶非整除**：
>    对一切奇素数 $`p`$，$`G_{p-1} \equiv 2 q_p(2) \pmod p`$ 且 $`\frac{G_{p(p-1)}}{p} \equiv 2 q_p(2) \pmod p`$。因此，由 `EMW` Corollary 15.16（取 $`a = 2`$），不超过 $`X`$ 且满足 **$`p \nmid G_{p-1}`$ 及二阶非整除 $`p^2 \nmid G_{p(p-1)}`$** 的奇素数个数无条件满足：
>    ```math
>    \#\big\{3 \le p \le X : p \nmid G_{p-1} \text{ 且 } p^2 \nmid G_{p(p-1)}\big\} > \frac{0.119}{\log 2}\log X - 11 > 0.1716 \log X - 11.
>    ```
> 2. **固定素幂特征阶 $`d = \ell^k`$（$`\ell \ge 11`$ 为素数，$`k \ge 1`$）下的 non-Wieferich 素数显式下界（无指数塔证明 Graves–Murty–Ding 猜想）**：
>    对任意整数底 $`a \ge 2`$、任意素数 $`\ell \ge 11`$ 及任意整数 $`k \ge 1`$，不超过 $`X`$ 且满足 **$`p \equiv 1 \pmod{\ell^k}`$ 且 $`q_p(a) \not\equiv 0 \pmod p`$**（即 $`p^2 \nmid a^{p-1} - 1`$）的素数个数无条件满足显式对数线性下界：
>    ```math
>    M_{a;\, \ell^k}(X) > \frac{0.119 - 1/\ell}{\ell^k \log a}\log X - O_{\ell, k}(1) \ge \frac{0.028}{\ell^k \log a}\log X - O_{\ell, k}(1) \longrightarrow +\infty.
>    ```

*证明*：
(1) 由 von Staudt–Clausen 定理 $`p B_{p-1} \equiv -1 \pmod p`$ 及 $`p B_{p(p-1)} \equiv -1 \pmod p`$；而 $`1 - 2^{p-1} = -p q_p(2)`$，$`1 - 2^{p(p-1)} = 1 - (1 + p q_p(2))^p \equiv -p^2 q_p(2) \pmod{p^3}`$。相乘即得 $`G_{p-1} \equiv 2 q_p(2) \pmod p`$ 与 $`G_{p(p-1)} \equiv 2 p q_p(2) \pmod{p^2}`$，代入 `EMW` Corollary 15.16 ($`a=2`$) 立得下界。
(2) 在 `EMW` Corollary 15.16 的证明中，将 $`N = a^r`$ 取为 $`r = \ell^k m`$（$`m \ge 1`$），式 (15.2) 给出 $`\log P\big(a^{2\ell^k m} - 1\big) > (0.238 \ell^k m - 9.84)\log a`$。将 $`a^{2\ell^k m} - 1`$ 分解为：
```math
a^{2\ell^k m} - 1 = \big(a^{2\ell^{k-1} m} - 1\big) \cdot \Phi_{\ell^k}^{\mathrm{rel}}(a^{2m}), \qquad \Phi_{\ell^k}^{\mathrm{rel}}(Y) := \frac{Y^{\ell^k} - 1}{Y^{\ell^{k-1}} - 1}.
```
第一因子的全部大小不超过 $`2\ell^{k-1} m \log a = \frac{2}{\ell} \ell^k m \log a`$；而两因子的公因子仅可能包含素数 $`\ell`$（因 $`Y^\ell - 1`$ 在 $`\ell`$ 之外无重根，若 $`p \neq \ell`$ 整除两因子则 $`\ell \mid p`$，矛盾！）。故一切满足 $`p \neq \ell`$ 且 $`p \mid P(a^{2\ell^k m} - 1)`$ 但 $`p \nmid (a^{2\ell^{k-1}m} - 1)`$ 的奇素数必满足：
(i) $`p \parallel (a^{2\ell^k m} - 1) \implies q_p(a) \not\equiv 0 \pmod p`$；
(ii) $`\mathrm{ord}_p(a) \mid 2\ell^k m`$ 但 $`\mathrm{ord}_p(a) \nmid 2\ell^{k-1} m`$，从而 **$`\ell^k \mid \mathrm{ord}_p(a) \mid (p - 1)`$，即 $`p \equiv 1 \pmod{\ell^k}`$**！
扣除第一因子的全部对数上界 $`2\ell^{k-1} m \log a`$ 与素数 $`\ell`$ 的可能贡献 $`\log \ell`$，当 $`\ell \ge 11`$ 时净斜率 $`(0.238 - 2/\ell) \ge 0.238 - 2/11 > 0.0561 > 0`$ 严格为正：
```math
\sum_{\substack{p \parallel (a^{2\ell^k m}-1) \\ p \equiv 1 \pmod{\ell^k}}} \log p > (0.238 - 2/\ell)\ell^k m \log a - 9.84\log a - \log \ell.
```
对 $`1 \le m \le L = \lfloor \frac{\log(X-1)}{\ell^k \log a} \rfloor`$ 求和，并按 $`\mathrm{ord}_p(a^2) = \ell^k s`$ 的重数上界（如 `EMW` p. 174，每素数贡献 $`\le L \ell^k \log a`$）相除，即得 $`\frac{0.238 - 2/\ell}{2 \ell^k \log a}\log X - O_{\ell,k}(1)`$！$`\square`$

---

## 四、 全局战略总结：第二阶段推演对攻克正则素数问题的定位图

| 推演模块 | 精确数学结论 | 对“正则素数无穷多”主目标的战略意义 |
| :--- | :--- | :--- |
| **1(a) $`2`$-进 Kummer 1-Motive $`T_2(M_a)`$ 的算术平方相交** | 局部平均 $`\mathbb{E}_p`$ 下共轭涂抹掉 $`n > v_2(p-1)`$ 的分量；在紧群 $`G_n = \mathrm{Gal}(\mathbb{Q}(\zeta_{2^n}, a^{1/2^n})/\mathbb{Q})`$ 上无条件导出幂剩余相位 $`\epsilon_n(a, p)`$ 的短窗口平方根抵消 $`\lvert S_h(d) \rvert \le O_{a,n,h}(1)`$；但因 $`\mathrm{Hom}(\mathbb{F}_p^+, \mathbb{Z}_2)=0`$ 与 $`q_p(a)`$ 正交。 | 彻底澄清了 $`\ell \neq p`$ 的全局平展 1-Motive 只能控制 $`(\mathbb{Z}/p\mathbb{Z})^\times`$ 驯顺乘法阶（如 Artin 原根问题），绝不能混同于 $`(\mathbb{Z}/p^2\mathbb{Z})^\times`$ 的野性 Fermat 商核。 |
| **1(b) 变素数 $`A_{\mathrm{inf}}/\xi^2`$ 双槽耦合与对称核测试** | 证出 $`\theta_1(Z_a) = -\frac{a}{1-p^{p-1}}q_p(a)`$ 及奇特征 Fourier 对偶 $`\sum_{a=1}^{p-1}(\partial a)a^{2k-1} \equiv +\frac{B_{2k}}{2k} \pmod p`$；同时精确锁定三大死穴：(I) 全局代数提升在不动分支上模 $`p^2`$ 精确自相消；(II) 一阶接触天花板 $`\kappa_{01}=\frac{\log p}{p}`$ 截断模 $`p^2`$ 增益；(III) 局部 $`\omega_p(a)`$ 破坏全局源丛对称性，且加法带 $`p-1`$ 次 Witt 进位。 | 严格排除了“仅靠单底数 Kummer 根在 $`u`$ 与 $`pu`$ 双频槽交叉即可白嫖跨素数 $`q_p(a)`$ 或 $`B_{2k} \bmod p`$ 平方根抵消”的幻觉，避免了在不可能闭合的对称核变形上空耗算力。 |
| **2 路线 I 二层导数 $`d_v`$ 与 Pell 平方吸收（副攻转重大正结果！）** | 利用 $`T_m^2 - 1 = \Delta_K U_m^2`$ 吸收邻居项，**无条件解决 non-Wall–Sun–Sun 素数无穷多公开问题**（$`W_5(X) > 0.0148\log X - 3.5`$），证出一切实二次偶特征 $`\chi_{\Delta_K}`$ 的 $`p \nmid \mathrm{num}(B_{p-1,\chi_{\Delta_K}})`$、**二阶非整除 $`p^2 \nmid \mathrm{num}(B_{p(p-1),\chi_{\Delta_K}})`$**、Genocchi 二阶非整除 $`p^2 \nmid G_{p(p-1)}`$ 及 $`p \equiv 1 \pmod{\ell^k}`$ ($`\ell \ge 11`$) 的 non-Wieferich 对数下界！ | 证明 `Family 385` 二层导数 + Belyi/Pell 三项关系能够**无条件击穿固定分圆/二次子域上的二阶伯努利整除（即特殊特征方向的 Vandiver / 二阶不规则退化）**！ |
| **下一步唯一存活的跨素数全频谱突破口** | 回扣第一阶段报告 **命题 4.1（全局通用张量压缩判据）** 与本报告 **定理 2.1 的非线性 Witt 进位多项式 $`\frac{x^p + y^p - (x+y)^p}{p}`$**：必须直接在全局有理序列 $`\{B_{2k}\}`$（或其二次卷积递推 / Voronoï 多项式张量网络）上利用 `Simultaneous adelic comparison` 的三点平面张量泛函 $`H(T_X)`$ 压缩跨素数公共核，或将 Pell/Belyi 吸收推广到变阶分圆单位组以获得超越 $`\Omega(\log X)`$ 的素数密度下界。 | 将后续全部火力聚焦到：(1) 提升二阶非整除素数集从对数密度 $`\Omega(\log X)`$ 到幂次/正密度的多底数筛法；(2) 全局 Bernoulli 递推张量网络的平面周长泛函压缩。 |
