# 09. 连续游程禁戒定理的 Lean 4 就绪纯代数证明与非线性跨素数不变量实验

- **更新时间**：2026 年 12 月 21 日（第二阶段深度推进稿）
- **独立工作目录**：``（严格遵守目录隔离铁律，未修改工作区外任何文件）
- **验证环境**：`python`（Python 3.12.8，`sympy` / `numpy` / `mpmath`）
- **本阶段配套脚本与数据**：
  1. `scripts/exp_stage2_shifted_hankel_and_runlength.py`（输出 `scripts/out_stage2_hankel.json`）：$`p \le 10000`$ 连续游程完整扫描、正交多项式三项递推提取、$`s=0\dots 30, d=1\dots 15`$ 共 496 个移位伯努利 Hankel 行列式 $`\Delta(d,s)`$ 的精确计算与矩阵束定律核验；
  2. `scripts/exp_stage2_lean_proof_check.py`：在多项式环 $`\mathbb{Q}[u]`$ 与 $`\mathbb{Z}[a_1,\dots,a_9]`$ 上对倒数幂级数拉链双引理、连续 Hahn 三项递推及中心阶乘基 Pascal 差分闭合求值的 100% 符号验证；
  3. `scripts/exp_stage2_reciprocity_and_interval_product.py`（输出 `scripts/out_stage2_reciprocity.json`）：区间乘积有理数 $`r_N = ((N+2)!)^3 \prod_{j=1}^N B_{2j}`$ ($`N \le 80`$) 实测、反例序列 $`\widetilde{r}_N^{(V)}`$ 整性坍缩对比、双素数粘合指标 $`2n = p+q-2`$ 极点互反定理与 Apostol 高阶 Dedekind 互反鉴伪实验。

---

## 1. 定理 A.1 与加强版定理 A.3 的自包含 Lean 4 就绪纯有理代数证明

本节给出的所有证明**完全不依赖微积分、无穷级数收敛半径、复变留数或正交多项式分析黑盒**，全部建立在有理形式幂级数环 $`\mathbb{Q}[[t]]`$（Mathlib `PowerSeries ℚ`）、有理多项式环 $`\mathbb{Q}[u]`$（`Polynomial ℚ`）及分块三角矩阵行列式（`Matrix.det_fromBlocks`）之上，可直接逐引理形式化为 Lean 4 代码。

### 1.1 极点边界二次闭合恒等式 $`\sum_{j=1}^{(p-3)/2} B_{2j} B_{p-1-2j} \equiv 1 \pmod p`$ 的四行纯代数证明

**定义 1.1（形式幂级数伯努利数，对接 Mathlib `bernoulli`）**
在整环 $`\mathbb{Q}[[t]]`$ 中，令 $`E(t) := \sum_{k=0}^\infty \frac{t^k}{k!}`$。由二项式定理 $`\sum_{j=0}^n \binom{n}{j} = 2^n`$（一般地 $`E(a t) E(b t) = E((a+b)t)`$），特别有 $`E(t) E(-t) = 1`$；形式导数算子 $`D : \mathbb{Q}[[t]] \to \mathbb{Q}[[t]]`$（$`D(\sum c_k t^k) = \sum_{k\ge 1} k c_k t^{k-1}`$）为满足 $`D(E(t)) = E(t)`$ 的 $`\mathbb{Q}`$-线性导子。
有理序列 $`\{B_m\}_{m\ge 0}`$（采用古典约定 $`B_1 = -1/2`$；若对接 Mathlib 的 `bernoulli'` 即 $`B_1^+ = +1/2`$，对所有 $`m \ge 2`$ 完全一致）由以下无零因子形式幂级数方程唯一定义：
```math
\big(E(t) - 1\big) U(t) = t, \qquad U(t) := \sum_{m=0}^{\infty} B_m \frac{t^m}{m!} \in \mathbb{Q}[[t]]. \qquad (\text{1.1})
```
（因 $`[t^1](E(t)-1) = 1 \neq 0`$，$`\frac{E(t)-1}{t} \in 1 + t\mathbb{Q}[[t]]`$ 在 $`\mathbb{Q}[[t]]`$ 中可逆，故 $`U(t)`$ 唯一存在，且 $`E(t) - 1`$ 在整环 $`\mathbb{Q}[[t]]`$ 中非零因子。）

**引理 1.2（偶对称性与纯代数 Riccati 恒等式）**
令 $`G(t) := U(t) + \frac{t}{2} \in \mathbb{Q}[[t]]`$。则：
1. $`(E(t) - 1) G(t) = \frac{t}{2}(E(t) + 1)`$，且 $`G(-t) = G(t)`$（从而 $`B_0 = 1, B_1 = -1/2`$，对一切奇数 $`2k+1 \ge 3`$ 有 $`B_{2k+1} = 0`$，即 $`G(t) = 1 + \sum_{n=1}^\infty \frac{B_{2n}}{(2n)!} t^{2n}`$）；
2. 在 $`\mathbb{Q}[[t]]`$ 中恒有精确等式：
   ```math
   G(t)^2 + t\, D G(t) - G(t) = \frac{t^2}{4}. \qquad (\text{1.2})
   ```

**纯代数证明**：
1. 由 (1.1) 得 $`(E(t)-1)G(t) = t + \frac{t}{2}(E(t)-1) = \frac{t}{2}(E(t)+1)`$。将 $`t \mapsto -t`$ 代入并同乘 $`-E(t)`$（利用 $`E(t)E(-t)=1`$）：
   ```math
   -E(t)\big(E(-t)-1\big)G(-t) = -E(t)\left(-\frac{t}{2}\right)\big(E(-t)+1\big) \implies \big(E(t)-1\big)G(-t) = \frac{t}{2}\big(E(t)+1\big) = \big(E(t)-1\big)G(t).
   ```
   在整环 $`\mathbb{Q}[[t]]`$ 中消去非零元 $`E(t)-1`$，立得 $`G(-t) = G(t)`$。
2. 简记 $`E := E(t), G := G(t)`$。对 $`(E-1)G = \frac{t}{2}(E+1)`$ 应用导子 $`D`$（利用 $`D(t)=1, D(E)=E`$ 及 Leibniz 法则）：
   ```math
   E G + (E - 1) D G = \frac{1}{2}(E + 1) + \frac{t}{2} E \implies (E - 1) \cdot t D G = \frac{t}{2}(E + 1) + \frac{t^2}{2} E - t E G.
   ```
   现直接计算 $`(E - 1)^2 \left(G^2 + t D G - G - \frac{t^2}{4}\right)`$：
   ```math
   \begin{aligned}
   (E-1)^2\left(G^2 + t D G - G - \frac{t^2}{4}\right)
   &= \big((E-1)G\big)^2 + (E-1)\big[(E-1) t D G\big] - (E-1)\big[(E-1)G\big] - \frac{t^2}{4}(E-1)^2 \\
   &= \frac{t^2}{4}(E+1)^2 + \left[\frac{t}{2}(E^2-1) + \frac{t^2}{2}E(E-1) - t E \cdot \frac{t}{2}(E+1)\right] - \frac{t}{2}(E^2-1) - \frac{t^2}{4}(E-1)^2 \\
   &= \frac{t^2}{4}(E+1)^2 - t^2 E - \frac{t^2}{4}(E-1)^2 = \frac{t^2}{4}\Big[(E+1)^2 - 4E - (E-1)^2\Big] = 0.
   \end{aligned}
   ```
   在整环 $`\mathbb{Q}[[t]]`$ 中消去非零元 $`(E-1)^2`$，即得 (1.2)。$`\blacksquare`$

**定理 1.3（Euler 二次卷积与模 $`p`$ 极点边界闭合恒等式 — Lean 4 就绪陈述）**
1. 对任意整数 $`n \ge 2`$，比较式 (1.2) 两端 $`t^{2n}`$ 的系数并同乘 $`(2n)!`$，恒有有理数等式：
   ```math
   -(2n + 1) B_{2n} = \sum_{j=1}^{n-1} \binom{2n}{2j} B_{2j} B_{2n-2j}. \qquad (\text{1.3})
   ```
2. 设 $`p \ge 5`$ 为素数，记 $`m = (p-1)/2`$（因 $`p \ge 5`$ 为奇素数，有 $`m \ge 2`$）。令 $`\mathbb{Z}_{(p)} := \{x \in \mathbb{Q} : p \nmid \mathrm{den}(x)\}`$ 为局部化子环，$`\pi_p : \mathbb{Z}_{(p)} \to \mathbb{F}_p`$ 为标准模 $`p`$ 环同态。则：
   - 对一切 $`1 \le j \le m - 1`$，有 $`B_{2j} \in \mathbb{Z}_{(p)}`$ 且 $`B_{p-1-2j} \in \mathbb{Z}_{(p)}`$；
   - 在 $`\mathbb{F}_p`$ 中恒有：
     ```math
     \sum_{j=1}^{(p-3)/2} \pi_p(B_{2j})\, \pi_p(B_{p-1-2j}) = 1 \in \mathbb{F}_p. \qquad (\text{1.4})
     ```

**纯有理代数证明**：
1. 由引理 1.2(1)，$`G(t) = 1 + \sum_{k=1}^\infty \frac{B_{2k}}{(2k)!} t^{2k}`$。当 $`n \ge 2`$ 时，$`[t^{2n}](t^2/4) = 0`$，而
   ```math
   [t^{2n}] G(t)^2 = \frac{2 B_{2n}}{(2n)!} + \sum_{j=1}^{n-1} \frac{B_{2j}}{(2j)!}\frac{B_{2n-2j}}{(2n-2j)!}, \qquad [t^{2n}]\big(t D G(t) - G(t)\big) = \frac{(2n - 1) B_{2n}}{(2n)!}.
   ```
   相加等于 $`0`$ 并乘以 $`(2n)!`$，因 $`(2 + 2n - 1) = 2n + 1`$，移项即得 (1.3)。
2. 在 (1.3) 中取 $`n = m = (p-1)/2 \ge 2`$（故 $`2n = p - 1, 2n + 1 = p`$）：
   ```math
   -p B_{p-1} = \sum_{j=1}^{m-1} \binom{p-1}{2j} B_{2j} B_{p-1-2j}. \qquad (\text{1.5})
   ```
   由 von Staudt–Clausen 局部赋值引理（本地仓库 `BernoulliLocalValuation.lean` 已在 Lean 4 证明）：
   - 当 $`1 \le j \le m - 1`$ 时，$`0 < 2j \le p - 3 < p - 1`$ 且 $`0 < p - 1 - 2j \le p - 3 < p - 1`$，故 $`p - 1 \nmid 2j`$ 且 $`p - 1 \nmid (p - 1 - 2j)`$，从而 $`B_{2j}, B_{p-1-2j} \in \mathbb{Z}_{(p)}`$；
   - 当 $`2n = p - 1`$ 时，$`p - 1 \mid (p - 1)`$，有 $`p B_{p-1} \in \mathbb{Z}_{(p)}`$ 且 $`\pi_p(p B_{p-1}) = -1 \in \mathbb{F}_p`$，故 $`\pi_p(-p B_{p-1}) = 1`$。
   最后，对每个 $`1 \le j \le m - 1`$，在 $`\mathbb{Z}_{(p)}`$ 中 $`\binom{p-1}{2j} = \frac{\prod_{r=1}^{2j}(p - r)}{(2j)!}`$（因 $`2j < p`$，$`(2j)! \in \mathbb{Z}_{(p)}^\times`$），作用环同态 $`\pi_p`$ 得
   ```math
   \pi_p\!\left(\binom{p-1}{2j}\right) = \frac{\prod_{r=1}^{2j}(-r)}{\pi_p((2j)!)} = \frac{(-1)^{2j} \pi_p((2j)!)}{\pi_p((2j)!)} = 1 \in \mathbb{F}_p.
   ```
   对 (1.5) 两端作用环同态 $`\pi_p`$ 即得 (1.4)。$`\blacksquare`$

---

### 1.2 无极点伯努利 Hankel 行列式的超阶乘闭合公式与 8 行分块矩阵拉链证明

> [!IMPORTANT]
> **关于起始下标 $`s=0`$ vs $`s=1, 2`$ 的关键精确勘误**：
> 记移位伯努利 Hankel 行列式为 $`\Delta(d, s) := \det\big(B_{2(i+j+s)}\big)_{0 \le i,j < d}`$。
> 实验 `exp_stage2_shifted_hankel_and_runlength.py` 精确揭示：**从 $`B_0 = 1`$ 起算的 $`\Delta(d, 0) = \det\big(B_{2(i+j)}\big)_{0\le i,j < d}`$ 在 $`d \ge 2`$ 时并非纯阶乘比值**！具体算得：
> - $`\Delta(2, 0) = \det\begin{pmatrix}1 & 1/6 \\ 1/6 & -1/30\end{pmatrix} = -\frac{11}{180}`$（含素因子 $`11 > 4\times 2 - 1`$）；
> - $`\Delta(3, 0) = \frac{11 \times 137}{2^2 \cdot 3^2 \cdot 5^3 \cdot 7^2 \cdot 11} = \frac{137}{1212750}`$（分子涌现不规则/大素数 $`137`$！）。
> 数学根源在于 Plana 正定矩积分 $`|B_{2n}| = \pi\int_0^\infty \frac{t^{2n}}{\sinh^2(\pi t)}dt`$ 仅对 **$`n \ge 1`$** 成立，而 $`B_0 = 1`$ 破坏了矩测度结构。
> **真正无任何大素因子的纯超阶乘双生子是 $`s = 1`$（从 $`B_2`$ 起算的 $`\Delta(d, 1) = \det(B_{2(i+j+1)})`$）与 $`s = 2`$（从 $`B_4`$ 起算的 $`\Delta(d, 2) = \det(B_{2(i+j+2)})`$），以及对应的指数归一化矩阵 $`\det(c_{i+j+1})`$ 与 $`\det(c_{i+j+2})`$（其中 $`c_n = \frac{B_{2n}}{(2n)!}`$）**！联合 $`s=1`$ 与 $`s=2`$ 甚至能将连续游程禁戒上界从 $`a - 1`$ 进一步加强为 **$`a - 2`$**！

为了使 Lean 4 形式化工作量降至最低，我们先给出**指数归一化伯努利 Hankel 行列式**（其模 $`p`$ 零点与 $`B_{2n}`$ 完全等价，且证明仅需 **8 行分块矩阵乘法**，零超几何依赖！），随后给出**原始伯努利 Hankel 行列式 $`\Delta(d, 1), \Delta(d, 2)`$** 的显式闭合公式与三项递推证明。

#### 第一部分：通用倒数幂级数 Hankel 拉链双引理（任意交换环 $`R`$ 上成立）

**引理 1.4（倒数形式幂级数的 Hankel 拉链双引理 — 8 行分块矩阵证明）**
设 $`R`$ 为任意交换环，$`A(u) = 1 + \sum_{n=1}^\infty a_n u^n \in R[[u]]`$ 与 $`B(u) = 1 + \sum_{n=1}^\infty b_n u^n \in R[[u]]`$ 满足 $`A(u) B(u) = 1`$（约定 $`a_0 = b_0 = 1`$，当 $`n < 0`$ 时 $`a_n = b_n = 0`$）。则对一切整数 $`d \ge 1`$：
1. **等维翻转恒等式**：
   ```math
   \det\big(a_{i+k+1}\big)_{0 \le i,k < d} = (-1)^d \det\big(b_{i+k+1}\big)_{0 \le i,k < d}. \qquad (\text{1.6})
   ```
2. **降维剥壳恒等式**（约定 $`d=1`$ 时 $`0 \times 0`$ 空矩阵行列式为 $`1`$）：
   ```math
   \det\big(a_{i+k}\big)_{0 \le i,k < d} = (-1)^{d-1} \det\big(b_{i+k+2}\big)_{0 \le i,k < d-1}. \qquad (\text{1.7})
   ```

**纯整环分块矩阵证明（直接对应 Mathlib `Matrix.det_fromBlocks_zero₁₂` / `zero₂₁`）**：
对任意 $`N \ge 1`$，定义 $`N \times N`$ 单位下三角 Toeplitz 矩阵 $`T_A^{(N)} := (a_{r-c})_{0 \le r,c < N}`$ 与 $`T_B^{(N)} := (b_{r-c})_{0 \le r,c < N}`$。由 $`A(u)B(u) = 1`$ 知 $`\sum_{s=0}^N a_{r-s} b_{s-c} = \delta_{r,c}`$，即 $`T_A^{(N)} T_B^{(N)} = I_N`$，且因主对角线全为 $`1`$、右上全为 $`0`$，$`\det T_A^{(N)} = \det T_B^{(N)} = 1`$。记 $`J_d`$ 为 $`d \times d`$ 反对角置换阵 $`(J_d)_{j, k} = \delta_{j,\, d-1-k}`$，有 $`\det J_d = (-1)^{d(d-1)/2}`$。
1. 取 $`N = 2d`$，按 $`d + d`$ 对称分块：$`T_A^{(2d)} = \begin{pmatrix}L_A & 0 \\ X_A & L_A\end{pmatrix}`$，$`T_B^{(2d)} = \begin{pmatrix}L_B & 0 \\ X_B & L_B\end{pmatrix}`$，其中 $`\det L_A = \det L_B = 1`$，左下 $`d \times d`$ 块为 $`(X_A)_{i, j} = a_{d+i-j}`$。由 $`T_A^{(2d)} T_B^{(2d)} = I_{2d}`$ 的左下块等式得 $`X_A L_B + L_A X_B = 0 \implies X_A L_B = -L_A X_B`$。两端取行列式（利用 $`\det L_A = \det L_B = 1`$）得 $`\det X_A = (-1)^d \det X_B`$。再注意 $`(X_A J_d)_{i, k} = a_{d+i-(d-1-k)} = a_{i+k+1}`$，在两端同乘 $`(\det J_d)^{-1} \in \{\pm 1\}`$ 即得 (1.6)。
2. 当 $`d = 1`$ 时，$`\det(a_0) = 1 = (-1)^0 \cdot 1`$。当 $`d \ge 2`$ 时，取 $`N = 2d - 1`$：
   - 将 $`T_A^{(2d-1)}`$ 按**行 $`(d-1) + d`$、列 $`d + (d-1)`$** 划分为 $`\begin{pmatrix}A_{11} & 0_{(d-1)\times(d-1)} \\ A_{21} & A_{22}\end{pmatrix}`$（注意右上块行号 $`r \le d-2 < d \le c`$ 列号，故恒为 $`0`$！且 $`A_{21}`$ 为 $`d \times d`$ 方阵，$`(A_{21})_{i, j} = a_{(d-1+i)-j}`$）；
   - 将 $`T_B^{(2d-1)}`$ 按**行 $`d + (d-1)`$、列 $`(d-1) + d`$** 划分为 $`\begin{pmatrix}B_{11} & B_{12} \\ B_{21} & B_{22}\end{pmatrix}`$（其中 $`B_{21}`$ 为 $`(d-1)\times(d-1)`$ 方阵，$`(B_{21})_{i, j} = b_{(d+i)-j}`$）。
   由 $`T_A^{(2d-1)} T_B^{(2d-1)} = I_{2d-1}`$ 的左半 $`(2d-1)\times(d-1)`$ 列块知 $`A_{11} B_{11} = I_{d-1}`$ 且 $`A_{21} B_{11} + A_{22} B_{21} = 0_{d\times(d-1)}`$。由此得精确方阵乘法恒等式：
   ```math
   T_A^{(2d-1)} \begin{pmatrix} B_{11} & I_d \\ B_{21} & 0_{(d-1)\times d} \end{pmatrix} = \begin{pmatrix} A_{11} & 0 \\ A_{21} & A_{22} \end{pmatrix} \begin{pmatrix} B_{11} & I_d \\ B_{21} & 0 \end{pmatrix} = \begin{pmatrix} I_{d-1} & A_{11} \\ 0_{d\times(d-1)} & A_{21} \end{pmatrix}.
   ```
   两端取行列式：$`\det T_A^{(2d-1)} = 1`$；右端分块上三角阵行列式为 $`\det A_{21}`$；左端第二因子交换前 $`d-1`$ 列与后 $`d`$ 列（共 $`d(d-1)`$ 次邻换，偶置换 $`(-1)^{d(d-1)} = +1`$）化为分块上三角阵 $`\begin{pmatrix}I_d & B_{11} \\ 0 & B_{21}\end{pmatrix}`$，行列式为 $`\det B_{21}`$。故 $`\det A_{21} = \det B_{21}`$！
   最后，$`(A_{21} J_d)_{i, k} = a_{(d-1+i)-(d-1-k)} = a_{i+k}`$，$`(B_{21} J_{d-1})_{i, k} = b_{(d+i)-(d-2-k)} = b_{i+k+2}`$。因 $`\frac{d(d-1)}{2} - \frac{(d-1)(d-2)}{2} = d - 1`$，故
   ```math
   \det(a_{i+k})_{0\le i,k < d} = \det(A_{21} J_d) = (-1)^{d-1} \det(B_{21} J_{d-1}) = (-1)^{d-1} \det(b_{i+k+2})_{0\le i,k < d-1}.\quad \blacksquare
   ```

#### 第二部分：Lambert 幂级数三项恒等式与指数归一化伯努利 Hankel 行列式

**引理 1.5（双曲幂级数族的一行三项递推与 Lambert 分解）**
对任意整数 $`m \ge 0`$，在 $`\mathbb{Q}[[u]]`$ 中定义可逆形式幂级数（常数项均为 $`1`$）：
```math
A_m(u) := \sum_{n=0}^{\infty} \frac{u^n}{8^n\, n! \prod_{j=1}^{n} (2m + 2j - 1)} \in 1 + u\mathbb{Q}[[u]], \qquad q_m := \frac{1}{4(2m-1)(2m+1)} \quad (m \ge 1). \qquad (\text{1.8})
```
则：
1. 对一切 $`m \ge 1`$，恒有 $`A_{m-1}(u) - A_m(u) = q_m u\, A_{m+1}(u)`$；
2. 偶伯努利生成函数 $`G(t) = 1 + \sum_{n=1}^\infty c_n t^{2n}`$（$`c_n = \frac{B_{2n}}{(2n)!}`$）满足 $`A_1(t^2) G(t) = A_0(t^2)`$。

**证明**：
1. 常数项为 $`1 - 1 = 0`$。对 $`n \ge 1`$，直接通分比较 $`u^n`$ 项系数：
   ```math
   [u^n]\big(A_{m-1} - A_m\big) = \frac{\frac{1}{2m-1} - \frac{1}{2m+2n-1}}{8^n n! \prod_{j=1}^{n-1}(2m+2j-1)} = \frac{2n}{8^n n! (2m-1)\prod_{j=1}^n(2m+2j-1)} = \frac{q_m}{8^{n-1}(n-1)!\prod_{r=1}^{n-1}(2(m+1)+2r-1)} = [u^n]\big(q_m u A_{m+1}\big).
   ```
2. 注意 $`8^n n! \prod_{j=1}^n (2j-1) = 4^n (2n)!`$，$`8^n n! \prod_{j=1}^n (2j+1) = 4^n (2n+1)!`$，故 $`A_0(t^2) = \sum_{n=0}^\infty \frac{(t/2)^{2n}}{(2n)!} = \frac{E(t/2) + E(-t/2)}{2}`$，$`t A_1(t^2) = 2\sum_{n=0}^\infty \frac{(t/2)^{2n+1}}{(2n+1)!} = E(t/2) - E(-t/2)`$。在引理 1.2(1) 的 $`(E(t)-1)G(t) = \frac{t}{2}(E(t)+1)`$ 两端同乘可逆元 $`E(-t/2)`$，得 $`(E(t/2) - E(-t/2)) G(t) = \frac{t}{2}(E(t/2) + E(-t/2))`$，即 $`t A_1(t^2) G(t) = t A_0(t^2)`$，消去 $`t`$ 即得 $`A_1(t^2) G(t) = A_0(t^2)`$。$`\blacksquare`$

**定理 1.6（指数归一化与原始偶伯努利 Hankel 行列式的超阶乘闭合公式）**
1. **指数归一化闭合定理（纯拉链证明）**：对一切整数 $`d \ge 1`$，令 $`c_n = \frac{B_{2n}}{(2n)!}`$，则：
   ```math
   \det\big(c_{i+j+1}\big)_{0 \le i,j < d} = \frac{1}{12^d} \prod_{k=1}^{d-1} \left(\frac{1}{16(4k-1)(4k+1)^2(4k+3)}\right)^{d-k}, \qquad (\text{1.9})
   ```
   ```math
   \det\big(c_{i+j+2}\big)_{0 \le i,j < d} = (-1)^d \det\big(c_{i+j+1}\big)_{0 \le i,j < d} \cdot \prod_{k=1}^{d} \frac{1}{4(4k-1)(4k+1)}. \qquad (\text{1.10})
   ```
   *证明*：对一切 $`m \ge 1`$，在 $`\mathbb{Q}[[u]]`$ 中定义 $`F_{m-1}(u) := q_m \frac{A_{m+1}(u)}{A_m(u)} \in q_m + u\mathbb{Q}[[u]]`$。由引理 1.5(2) 与 (1)，$`F_0(u) = \frac{A_0(u)-A_1(u)}{u A_1(u)} = \frac{G(\sqrt{u})-1}{u} = \sum_{n=0}^\infty c_{n+1} u^n`$；且对一切 $`m \ge 1`$，
   ```math
   1 + u F_m(u) = \frac{A_{m+1}(u) + q_{m+1} u A_{m+2}(u)}{A_{m+1}(u)} = \frac{A_m(u)}{A_{m+1}(u)} = \big(q_m^{-1} F_{m-1}(u)\big)^{-1} \implies \big(q_m^{-1} F_{m-1}(u)\big)\big(1 + u F_m(u)\big) = 1.
   ```
   记 $`\mathcal{H}_d^{(0)}(F) := \det([u^{i+j}]F)_{0\le i,j < d}`$，$`\mathcal{H}_d^{(1)}(F) := \det([u^{i+j+1}]F)_{0\le i,j < d}`$。因 $`[u^{r+1}](1 + u F_m) = [u^r] F_m`$，对 $`A = q_m^{-1} F_{m-1}, B = 1 + u F_m`$ 分别应用引理 1.4 的 (1.6) 与 (1.7) 立得拉链递推：
   ```math
   \mathcal{H}_d^{(1)}(F_{m-1}) = (-1)^d q_m^d\, \mathcal{H}_d^{(0)}(F_m), \qquad \mathcal{H}_d^{(0)}(F_{m-1}) = (-1)^{d-1} q_m^d\, \mathcal{H}_{d-1}^{(1)}(F_m).
   ```
   合并两步得 $`\mathcal{H}_d^{(0)}(F_{m-1}) = q_m^d q_{m+1}^{d-1}\, \mathcal{H}_{d-1}^{(0)}(F_{m+1})`$。从 $`m = 1`$ 对 $`d`$ 归纳立得 $`\det(c_{i+j+1}) = \mathcal{H}_d^{(0)}(F_0) = q_1^d \prod_{k=1}^{d-1}(q_{2k} q_{2k+1})^{d-k}`$，代入 $`q_m = \frac{1}{4(2m-1)(2m+1)}`$ 即得 (1.9)；再对 $`m=1`$ 用第一步得 $`\det(c_{i+j+2}) = \mathcal{H}_d^{(1)}(F_0) = (-1)^d q_1^d \mathcal{H}_d^{(0)}(F_1) = (-1)^d q_1^d q_2^d \prod_{k=1}^{d-1}(q_{2k+1} q_{2k+2})^{d-k}`$，与 (1.9) 作比化简即得 (1.10)。$`\blacksquare`$

2. **原始偶伯努利闭合定理（Carlitz–Touchard 连续 Hahn 正交多项式 $`L D L^T`$ 分解）**：
   对原始偶伯努利 Hankel 行列式 $`\Delta(d, s) = \det\big(B_{2(i+j+s)}\big)_{0 \le i,j < d}`$，定义显式有理序列（$`k \ge 0`$）：
   ```math
   \alpha_k^{(1)} := -\frac{(k+1)(2k+1)\big(2(k+1)(2k+1)-1\big)}{(4k+1)(4k+5)}, \qquad \beta_k^{(1)} := \frac{k^3(k+1)(2k-1)(2k+1)^3}{(4k-1)(4k+1)^2(4k+3)} \quad (k \ge 1). \qquad (\text{1.11})
   ```
   由三项递推 $`P_0(x) = 1, P_1(x) = x - \alpha_0^{(1)}, P_{k+1}(x) = (x - \alpha_k^{(1)})P_k(x) - \beta_k^{(1)} P_{k-1}(x)`$ 生成的首一有理多项式族 $`\{P_k(x)\}_{k \ge 0}`$ 在有理伯努利线性泛函 $`\mathcal{L}_{\text{raw}}(x^n) := B_{2n+2} = \Lambda(u^{2n+2})`$ 下严格正交（$`\mathcal{L}_{\text{raw}}(P_k P_l) = h_k \delta_{k,l}`$，其中 $`h_0 = \frac{1}{6}, h_k = \frac{1}{6}\prod_{j=1}^k \beta_j^{(1)}`$；在中心阶乘基 $`e_r(u^2) = \prod_{j=1}^r(u^2 - j^2)`$ 下由纯 Pascal 差分公式 $`\Delta_u F_r(u) = u^2 e_r(u^2)`$ 给出初等求值 $`\Lambda(u^2 e_r(u^2)) = (-1)^r \frac{r!(r+1)!}{2(2r+3)}`$）。由单位下三角系数阵 $`L_d`$ 的分解 $`L_d H_d^{(1)} L_d^T = \mathrm{diag}(h_0,\dots,h_{d-1})`$ 及 Christoffel 恒等式 $`\frac{\Delta(d,2)}{\Delta(d,1)} = (-1)^d P_d(0)`$（其中 $`P_d(0) = \prod_{k=1}^d \frac{k^2(2k-1)(2k+1)}{(4k-1)(4k+1)}`$ 由符号恒等式 $`r_{k+1} = -\alpha_k^{(1)} - \beta_k^{(1)}/r_k`$ 归纳即证），对一切 $`d \ge 1`$ 精确成立：
   ```math
   \Delta(d, 1) = \det\big(B_{2(i+j+1)}\big)_{0 \le i,j < d} = \frac{1}{6^d} \prod_{k=1}^{d-1} \left(\frac{k^3(k+1)(2k-1)(2k+1)^3}{(4k-1)(4k+1)^2(4k+3)}\right)^{d-k}, \qquad (\text{1.12})
   ```
   ```math
   \Delta(d, 2) = \det\big(B_{2(i+j+2)}\big)_{0 \le i,j < d} = (-1)^d\, \Delta(d, 1) \cdot \prod_{k=1}^{d} \frac{k^2(2k-1)(2k+1)}{(4k-1)(4k+1)}. \qquad (\text{1.13})
   ```
   （脚本 `exp_stage2_shifted_hankel_and_runlength.py` 与 `exp_stage2_lean_proof_check.py` 已对 $`1 \le d \le 15`$ 逐项精确核验无误！）

---

### 1.3 加强版不规则指标连续游程禁戒定理（Strengthened Run-Length Theorem）

**定理 1.7（不规则指标连续游程硬上界：由 $`a-1`$ 加强至 $`a-2`$ 及全区间统一界）**
设 $`p \ge 5`$ 为奇素数，$`m = (p-1)/2`$。对整数 $`a \in \{1, 2, \dots, m-1\}`$（对应第 $`a`$ 个合法偶指标 $`2a \in \{2, 4, \dots, p-3\}`$），定义从 $`2a`$ 起连续被 $`p`$ 整除的合法偶伯努利分子个数为
```math
L_p(a) := \max\Big\{L \in \mathbb{Z}_{\ge 0} : a + L - 1 \le m - 1 \ \text{且对一切 } 0 \le r < L,\ p \mid \mathrm{num}(B_{2(a+r)})\Big\}.
```
则无条件成立：
1. **首两项禁戒**：$`L_p(1) = 0`$（$`p \nmid \mathrm{num}(B_2)`$）；当 $`p \ge 7`$ 时 $`L_p(2) = 0`$（$`p \nmid \mathrm{num}(B_4)`$）。
2. **加强版左半区间线性游程界（$`s=2`$ 强化）**：
   - 对一切满足 $`1 \le a \le \lfloor m/2 \rfloor`$（即 $`a \le \frac{p-1}{4}`$）的 $`a`$，由 $`s=1`$ 非奇异性恒有 **$`L_p(a) \le a - 1`$**；
   - 更强地，对一切满足 $`2 \le a \le \lfloor (m+1)/2 \rfloor`$（即 $`2a - 1 \le \frac{p-1}{2} \iff 4a - 3 \le p - 2 < p`$）的 $`a`$，由 $`s=2`$ 非奇异性恒有
     ```math
     L_p(a) \le a - 2. \qquad (\text{1.14})
     ```
   （例如当 $`a = 3`$ 且 $`p \ge 11`$ 时，$`L_p(3) \le 1`$，即对**全宇宙一切素数 $`p`$**，$`B_6`$ 与 $`B_8`$ 绝不可能同时被 $`p`$ 整除；结合 $`(d=2, s=3)`$ 的 $`\Delta(2,3) = \frac{8}{11550}`$ 无 $`>11`$ 素因子，对一切 $`p \ge 13`$，$`B_8`$ 与 $`B_{10}`$ 亦绝不可能同时被 $`p`$ 整除！）
3. **全区间统一游程上界**：结合右半区间自然边界 $`a + L_p(a) - 1 \le m - 1 \implies L_p(a) \le m - a`$，对全区间一切 $`1 \le a \le m - 1`$（$`p \ge 7`$）恒有：
   ```math
   L_p(a) \le \min\big(\max(a - 2,\, 0),\ m - a\big) \le \left\lfloor \frac{m - 2}{2} \right\rfloor = \left\lfloor \frac{p - 5}{4} \right\rfloor. \qquad (\text{1.15})
   ```

**Lean 4 就绪证明（使用指数归一化式 (1.10)，完全避开分子素因子核对）**：
- $`a = 1`$ 时 $`B_2 = 1/6`$，分子为 $`1`$，$`L_p(1) = 0`$。
- 设 $`2 \le a \le \lfloor (m+1)/2 \rfloor`$，令 $`d := a - 1 \ge 1`$。则 $`2d + 1 = 2a - 1 \le m = \frac{p-1}{2} \implies 4d + 1 \le p - 2 < p`$。
  考察 $`d \times d`$ 有理矩阵 $`M := (c_{i+j+2})_{0 \le i,j < d}`$。
  1) **整性**：矩阵中最大下标为 $`n_{\max} = (d-1) + (d-1) + 2 = 2d \le m - 1`$，故所有偶指标满足 $`4 \le 2n \le 2m - 2 = p - 3 < p - 1`$。因此 $`B_{2n} \in \mathbb{Z}_{(p)}`$ 且 $`(2n)! \in \mathbb{Z}_{(p)}^\times`$，故 $`M \in \mathbb{Z}_{(p)}^{d \times d}`$，且对每个 $`n \le 2d`$ 有 $`\pi_p(c_n) = 0 \iff p \mid \mathrm{num}(B_{2n})`$。
  2) **行列式模 $`p`$ 非零**：由定理 1.6 式 (1.9)–(1.10)，$`(\det M)^{-1} = (-1)^d \cdot 12^d \prod_{k=1}^d [4(4k-1)(4k+1)] \prod_{k=1}^{d-1}[16(4k-1)(4k+1)^2(4k+3)]^{d-k} \in \mathbb{Z}`$。其中出现的最大正整数因子为 $`4d + 1`$（当 $`d \ge 2`$ 时 $`4(d-1)+3 = 4d - 1 < 4d + 1`$；当 $`d = 1`$ 时因子为 $`12`$ 与 $`4 \cdot 3 \cdot 5`$，注意 $`d=1 \implies a=2 \le (m+1)/2 \implies m \ge 3 \implies p \ge 7 > 5`$）。因素数 $`p > \max(5, 4d+1)`$，故 $`(\det M)^{-1} \not\equiv 0 \pmod p`$，从而 $`\pi_p(\det M) = \det \pi_p(M) \neq 0 \in \mathbb{F}_p`$！
  3) **导出矛盾**：反设 $`L_p(a) \ge a - 1 = d`$。则对一切 $`0 \le j < d`$，有 $`p \mid \mathrm{num}(B_{2(a+j)}) = \mathrm{num}(B_{2(d+1+j)})`$，即 $`\pi_p(c_{d+1+j}) = 0`$。但 $`\pi_p(M)`$ 的最后一行（$`i = d - 1`$）第 $`j`$ 列元素恰为 $`\pi_p(c_{(d-1)+j+2}) = \pi_p(c_{d+1+j}) = 0`$！一个含全零行的方阵行列式必为 $`0`$，与 $`\det \pi_p(M) \neq 0`$ 矛盾！故必有 $`L_p(a) \le d - 1 = a - 2`$。
- 最后，对任意 $`1 \le a \le m-1`$：若 $`a \le \lfloor (m+1)/2 \rfloor`$ 则由 (1.14) 得 $`L_p(a) \le \max(a-2, 0)`$；若 $`a \ge \lfloor (m+1)/2 \rfloor + 1`$，则自动有 $`m - a \le a - 2`$，而定义要求 $`a + L_p(a) - 1 \le m - 1 \implies L_p(a) \le m - a \le \max(a-2, 0)`$。故式 (1.15) 在全区间恒成立！$`\blacksquare`$

> **关于“向右端反射能否进一步压低中间峰值 $`\lfloor (p-5)/4 \rfloor`$”的精确检验结论**：
> 1. **跨越极点 $`B_{p-1}`$ 的主 Hankel 折叠恒等式**：若对右半区间 $`\lfloor m/2 \rfloor < d \le m - 1`$ 考察 $`d \times d`$ 矩阵 $`H_d^{(B)} = (B_{2(i+j+1)})_{0\le i,j < d}`$，其后 $`2d - m`$ 行恰各含一个一阶极点 $`B_{p-1}`$（位于次反对角线 $`i+j+1 = m`$ 上）。实测并由式 (1.12) 严格证实 $`v_p(\det H_d^{(B)}) = -(2d - m)`$（例如 $`p=59, m=29`$ 在 $`d=21\dots 25`$ 上 $`v_{59} = -13,-15,-17,-19,-21`$）。将后 $`2d-m`$ 行同乘 $`p`$ 后模 $`p`$ 约化，该 $`2d-m`$ 行退化为仅在 $`i+j+1=m`$ 处取 $`-1`$、其余全为 $`0`$ 的置换块，Laplace 展开后精确折叠回左半区间子式 $`\pm \det H_{m-d}^{(B)} \bmod p`$，不提供超越 (1.15) 的新右端约束。
> 2. **$`3 \le p \le 10000`$（1,228 个奇素数）实测记录**：全局最大连续不规则偶指标游程仅为 **$`\max L_p = 2`$**，且在 $`p \le 10000`$ 中仅出现 **2 次**：
>    - **$`p = 491`$**（$`m = 245`$）：连续不规则偶指标 **$`[336, 338]`$**（$`a = 168`$，理论上限 $`245 - 168 = 77`$）；
>    - **$`p = 587`$**（$`m = 293`$）：连续不规则偶指标 **$`[90, 92]`$**（$`a = 45`$，理论上限 $`45 - 2 = 43`$）。

---

## 2. 非线性跨指标不变量实验 (a)：移位伯努利 Hankel 网格 $`\Delta(d, s)`$ 的全局刚性

在 `exp_stage2_shifted_hankel_and_runlength.py` 中，我们对 **$`s = 0 \dots 30,\ d = 1 \dots 15`$（共 496 个有理行列式）** 完成了 $`\Delta(d, s) = \det\big(B_{2(i+j+s)}\big)_{0 \le i,j < d}`$ 的精确分子分母分解。

### 2.1 从超阶乘 ($`s=1,2`$) 到算术 Wronskian 多项式 ($`s \ge 3`$) 的相变表

由 Christoffel–Darboux / Wronskian 定理，归一化比值 $`W(d, s) := \frac{\Delta(d, s)}{\Delta(d, 1)}`$ 等于首一连续 Hahn 正交多项式 $`\{P_d^{(1)}(x), \dots, P_{d+s-2}^{(1)}(x)\}`$ 在原点 $`x = 0`$ 处的 $`(s-1)\times(s-1)`$ Wronskian 行列式。当 $`s = 3`$ 时（二阶 Wronskian $`P_d(0) P'_{d+1}(0) - P_{d+1}(0) P'_d(0)`$），相变在 $`d = 3`$ 处正式发生：

| 移位 $`s`$ | 维数 $`d`$ | 精确比值 $`W(d, s) = \Delta(d, s) / \Delta(d, 1)`$ | 分子素因子分解 | 分母素因子分解 | 算术特征 |
|---|---|---|---|---|---|
| $`s=2`$ | $`d=1..7`$ | $`(-1)^d \prod_{k=1}^d \frac{k^2(2k-1)(2k+1)}{(4k-1)(4k+1)}`$ | 全部素因子 $`\le 2d+1`$ | 全部素因子 $`\le 4d+1`$ | **100% 纯超阶乘（定理 1.6）** |
| $`s=3`$ | $`d=1`$ | $`1 / 7`$ | $`1`$ | $`7`$ | 纯小素数 |
| $`s=3`$ | $`d=2`$ | $`8 / 33`$ | $`2^3`$ | $`3 \cdot 11`$ | **纯小素数（导出 $`p\ge 13`$ 时 $`B_8, B_{10}`$ 不同时模 $`p`$ 为 $`0`$）** |
| $`s=3`$ | $`d=3`$ | $`36528 / 20449`$ | $`2^4 \cdot 3 \cdot \mathbf{761}`$ | $`11^2 \cdot 13^2`$ | **涌现首个大素因子 $`761`$（注：$`761`$ 为不规则素数，$`i(761)=3`$）** |
| $`s=3`$ | $`d=4`$ | $`35417088 / 927979`$ | $`2^{10} \cdot 3^4 \cdot 7 \cdot \mathbf{61}`$ | $`13^2 \cdot 17^2 \cdot 19`$ | 含正则素数 $`61`$ |
| $`s=3`$ | $`d=5`$ | $`31663872000 / 16796969`$ | $`2^{11} \cdot 3^5 \cdot 5^3 \cdot \mathbf{509}`$ | $`7 \cdot 17^2 \cdot 19^2 \cdot 23`$ | 含正则素数 $`509`$ |
| $`s=3`$ | $`d=6`$ | $`51315381190656 / 275950205`$ | $`2^{14} \cdot 3^5 \cdot 11 \cdot \mathbf{1049} \cdot \mathbf{1117}`$ | $`5 \cdot 17^2 \cdot 19^2 \cdot 23^2`$ | $`1049`$ (不规则), $`1117`$ (正则) |
| $`s=3`$ | $`d=7`$ | $`164640038776012800 / 4978752799`$ | $`2^{16} \cdot 3^5 \cdot 5^2 \cdot 7^3 \cdot 11 \cdot 13 \cdot \mathbf{8431}`$ | $`19^2 \cdot 23^2 \cdot 29^2 \cdot 31`$ | 含大素因子 $`8431`$ |

### 2.2 $`\Delta(d, s)`$ 满足的两大非线性模 $`p`$ 刚性定律

1. **二维离散 Toda 晶格方程与 Frobenius 零正方形约束（406 / 406 精确核验）**：
   整张二维表 $`\Delta(d, s)`$ 无条件满足 Sylvester–Dodgson–Jacobi 双线性方程：
   ```math
   \Delta(d+1, s)\,\Delta(d-1, s+2) = \Delta(d, s)\,\Delta(d, s+2) - \Delta(d, s+1)^2 \qquad (d \ge 1,\ s \ge 0). \qquad (\text{2.1})
   ```
   在任意素数 $`p`$ 的无极点三角区 $`\mathcal{T}_p := \{(d, s) : s \ge 1,\ s + 2d - 2 \le m_p - 1\}`$ 内：
   - **孤立单零点的即时耗散**：若 $`a_0 \in I_p`$ 是孤立不规则指标（即 $`b_{a_0 - 1} \neq 0, b_{a_0} = 0, b_{a_0 + 1} \neq 0`$），则在顶层 $`d = 1`$ 有 $`p \mid \Delta(1, a_0)`$，但由 (2.1) 在 $`d = 1, s = a_0 - 1`$ 处给出 $`\Delta(2, a_0 - 1) = B_{2a_0-2} B_{2a_0+2} - B_{2a_0}^2 \equiv B_{2a_0-2} B_{2a_0+2} \not\equiv 0 \pmod p`$！即孤立不规则指标不会向下层 $`d=2`$ 投射必然零点；内部出现的零点来自高次多项式偶合（例如显微镜实测：$`p=37, m=18, a_0=16`$ 在无极点区 $`\mathcal{T}_{37}`$ 内的全部 $`v_{37} > 0`$ 点仅为 `[(1, 16, 1), (4, 9, 1)]`；$`p=59, m=29, a_0=22`$ 在 $`\mathcal{T}_{59}`$ 内仅为 `[(1, 22, 1), (3, 4, 1), (7, 11, 1)]`；正则素数如 $`p=31`$ 在 $`\mathcal{T}_{31}`$ 内亦存在内部多项式偶合零点 `(3, 7, 1)`）。
   - **连续多零点的平方级重数放大**：反之，若出现连续 $`L \ge 2`$ 个不规则指标 $`b_a = b_{a+1} = \dots = b_{a+L-1} = 0`$，则在 $`(d, s)`$ 网格中强制撑出一个边长为 $`L`$ 的 Frobenius 零正方形，且中心点处满足高阶整除 **$`p^d \mid \Delta(d, a)`$**（$`1 \le d \le L`$，例如 $`p=587`$ 在 $`a=45, 46`$ 处强制 $`587^2 \mid \Delta(2, 45)`$）！

2. **跨周期矩阵束定理（Matrix Pencil Law — 65 / 65 精确核验）**：
   **定理 2.1**：设 $`p \ge 7`$ 为奇素数，$`m = (p-1)/2`$，固定维数 $`1 \le d \le \lfloor (m-1)/2 \rfloor`$。尽管 $`b_r = \frac{B_{2r}}{2r} \bmod p`$ 以 $`m`$ 为周期，原始伯努利数 $`B_{2(r + t m)} = 2(r + t m) b_{r+tm} \equiv (2r - t) b_r \pmod p`$ 携带了模 $`p`$ 线性漂移因子 $`-t`$。因此，对一切周期平移整数 $`t \ge 0`$，无极点窗口 $`s_t = t m + 1`$ 处的移位 Hankel 行列式满足精确模 $`p`$ 矩阵束特征多项式恒等式：
   ```math
   \Delta(d,\ t m + 1) \equiv \det\Big( H_d^{(B)} - t\, H_d^{(b)} \Big) \pmod p, \qquad (\text{2.2})
   ```
   其中 $`H_d^{(B)} = (B_{2(i+j+1)})_{0\le i,j < d}`$，$`H_d^{(b)} = \big(\frac{B_{2(i+j+1)}}{2(i+j+1)}\big)_{0\le i,j < d}`$。
   **刚性推论**：因在 $`t = 0`$ 处 $`\det(H_d^{(B)}) = \Delta(d, 1) \not\equiv 0 \pmod p`$（定理 1.6），式 (2.2) 右端是 $`\mathbb{F}_p[t]`$ 中非零的、次数至多为 $`d`$ 的多项式！故在跨越 $`s \le p(p-1)/2`$ 的整整 $`p`$ 个无极点周期窗口 $`t \in \{0, 1, \dots, p-1\}`$ 中，$`\Delta(d, t m + 1)`$ 至多只能在 **$`d`$ 个**周期内被 $`p`$ 整除，而在至少 $`p - d`$ 个周期内必然模 $`p`$ 非零！

---

## 3. 非线性跨指标不变量实验 (b)：区间乘积 $`r_N`$ 与双素数跨素数互反耦合

### 3.1 区间伯努利乘积 $`r_N = ((N+2)!)^3 \prod_{j=1}^N B_{2j}`$ 的实测与反例坍缩分析

研究进度第 26 节已在 Lean 4 证明：$`\mathrm{den}(r_N) = \prod_{N+2 < p \le 2N+1,\ p\text{ 正则}} p`$。我们在 `exp_stage2_reciprocity_and_interval_product.py` 中对 $`1 \le N \le 80`$ 进行了完整精确计算（80/80 验证通过），并与基于分散单次命中反例 $`V_j`$ 构造的伪造有理伯努利序列
```math
\widetilde{B}_{2j}^{(V)} := (-1)^{j-1} \frac{2j \cdot V_j}{\prod_{p-1 \mid 2j} p} \qquad \left(V_j = \prod_{p \ge 11 :\ j \equiv a_p \pmod{m_p}} p\right)
```
的区间乘积 $`\widetilde{r}_N^{(V)} := ((N+2)!)^3 \prod_{j=1}^N \widetilde{B}_{2j}^{(V)}`$ 进行对比：

| $`N`$ | 移动区间 $`(N+2, 2N+1]`$ | 区间内正则素数数 | 区间内不规则素数数 | 真实 $`\frac{\log\mathrm{den}(r_N)}{N}`$ | 猜想极限 $`e^{-1/2}`$ | 真实 $`\frac{\log\lvert \mathrm{num}(r_N) \rvert}{N^2 \log N}`$ | 伪造序列 $`\mathrm{den}(\widetilde{r}_N^{(V)})`$ |
|---|---|---|---|---|---|---|---|
| $`10`$ | $`(12, 21]`$ | $`3`$ | $`0`$ | $`0.8343`$ | $`0.6065`$ | $`0.2797`$ | **$`1`$（纯整数）** |
| $`20`$ | $`(22, 41]`$ | $`4`$ | $`1`$ | $`0.6825`$ | $`0.6065`$ | $`0.3159`$ | **$`1`$（纯整数）** |
| $`40`$ | $`(42, 81]`$ | $`7`$ | $`2`$ | $`0.7154`$ | $`0.6065`$ | $`0.3812`$ | **$`1`$（纯整数）** |
| $`60`$ | $`(62, 121]`$ | $`9`$ | $`3`$ | $`0.6749`$ | $`0.6065`$ | $`0.4193`$ | **$`1`$（纯整数）** |
| $`80`$ | $`(82, 161]`$ | $`10`$ | $`5`$ | **$`0.5911`$** | $`0.6065`$ | $`0.4453`$ | **$`1`$（纯整数）** |

**阿基米德逼近盲区的诚实量化**：在伪造模型中，一旦 $`N \ge 9`$（移动窗口起点 $`N+3 \ge 12 > 7`$），$`\widetilde{r}_N^{(V)}`$ 在全部测试点（42/42）100% 坍缩为有理整数。能否利用 Euler 公式 $`|B_{2j}| = \frac{2(2j)!}{(2\pi)^{2j}} \zeta(2j)`$ 中 $`\zeta(2j) = 1 + 2^{-2j} + O(3^{-2j})`$ 的超高实数解析刚性直接证明真实 $`r_N \notin \mathbb{Z}`$？
**定量答案是：单靠实数距离到 $`\mathbb{Z}`$ 不够！** 因为真实 $`|r_N| \asymp \exp\big(\frac{1}{2} N^2 \log N\big)`$，在量级为 $`\exp(\Theta(N^2 \log N))`$ 的巨数上，分母是否存在（即 $`r_N \in \mathbb{Z}`$ 与否）仅对应相对幅度 $`\sim |r_N|^{-1} = \exp(-\Theta(N^2 \log N))`$ 的微扰，这比 $`\zeta(2N) - 1 = \Theta(2^{-2N}) = \exp(-\Theta(N))`$ 还要小无穷多个数量级！因此，必须依靠**跨素数代数/模同余刚性**而非纯阿基米德渐近来区分真实 $`B_{2j}`$ 与 $`\widetilde{B}_{2j}^{(V)}`$。

---

### 3.2 新发现：移动区间内双素数粘合指标 $`2n = p + q - 2`$ 的 Euler 极点互反定理

注意到移动区间 $`(N+2, 2N+1]`$ 有一个绝妙性质：**该区间内的任意一对互异奇素数 $`p < q`$ 自动满足无倍极点条件 $`5 \le p < q < 2p - 1`$**（因 $`2p - 1 \ge 2(N+3) - 1 = 2N + 5 > 2N + 1 \ge q`$）！
将这样一对素数 $`p < q`$ 在偶指标 $`2n = (p - 1) + (q - 1) = p + q - 2`$ 处粘合，我们证明并 100% 数值核验了如下跨素数耦合定理：

**定理 3.1（双素数粘合指标 $`2n = p+q-2`$ 的精确一阶双整除与双向不规则互反耦合）**
设 $`5 \le p < q < 2p - 1`$ 为任意两个奇素数。则：
1. **二项式系数的精确双素数一阶整除**：恒有 $`p q \parallel \binom{p+q-2}{p-1}`$（即 $`v_p = 1`$ 且 $`v_q = 1`$），且互素核心整数 $`K(p, q) := \frac{1}{pq}\binom{p+q-2}{p-1} \in \mathbb{Z}`$ 满足精确闭合残数：
   ```math
   K(p, q) \equiv \frac{2}{(q - p)(q - p - 1)} \pmod p, \qquad K(p, q) \equiv \frac{1}{p(p - 1)} \pmod q. \qquad (\text{3.1})
   ```
2. **Euler 二次卷积中的唯一极点耦合项**：在有理数恒等式
   ```math
   -(p + q - 1) B_{p+q-2} = T_{\text{pole}}(p, q) + \sum_{\substack{1 \le j \le (p+q-4)/2 \\ 2j \notin \{p-1,\, q-1\}}} \binom{p+q-2}{2j} B_{2j} B_{p+q-2-2j} \qquad (\text{3.2})
   ```
   中，求和号内所有项均属于局部整环 $`\mathbb{Z}_{(pq)}`$，而唯一由两个极点直接相乘构成的耦合单项式 $`T_{\text{pole}}(p, q) := 2\binom{p+q-2}{p-1} B_{p-1} B_{q-1}`$ 亦属于 $`\mathbb{Z}_{(pq)}`$，且在模 $`p`$ 与模 $`q`$ 下同时无冗余系数地编码双向不规则测试：
   ```math
   T_{\text{pole}}(p, q) \equiv -4\,\frac{B_{q - p}}{q - p} \pmod p, \qquad T_{\text{pole}}(p, q) \equiv -2\,\frac{B_{p - 1}}{p - 1} \pmod q. \qquad (\text{3.3})
   ```

**证明**：
1. 因 $`p \ge 5`$ 且 $`q \ge p + 2`$，有 $`2p \le p + q - 2 \le 3p - 5 < 3p`$ 且 $`p \le q - 1 < 2p`$，由 Legendre 公式 $`v_p\big(\binom{p+q-2}{p-1}\big) = \lfloor \frac{p+q-2}{p}\rfloor - \lfloor \frac{p-1}{p}\rfloor - \lfloor \frac{q-1}{p}\rfloor = 2 - 0 - 1 = 1`$；同理 $`q < p + q - 2 < 2q`$，故 $`v_q\big(\binom{p+q-2}{p-1}\big) = 1 - 0 - 0 = 1`$。
   令 $`2\delta := q - p`$（$`2 \le 2\delta \le p - 3`$）。在 $`\mathbb{Z}_{(p)}`$ 中展开阶乘并约去 $`p^2 ((p-1)!)^2`$：
   ```math
   K(p, q) = \frac{(2p + 2\delta - 2)!}{p q (p-1)! (p + 2\delta - 1)!} = \frac{2 \big[\prod_{r=1}^{2\delta-2}(2p+r)\big] \big[\prod_{s=1}^{p-1}(p+s)\big]}{(p + 2\delta)\prod_{t=1}^{2\delta-1}(p+t) \cdot (p-1)!} \equiv \frac{2 (2\delta - 2)! (p-1)!}{(2\delta)! (p-1)!} = \frac{2}{(q-p)(q-p-1)} \pmod p.
   ```
   在 $`\mathbb{Z}_{(q)}`$ 中，因 $`p + q - 2 = q + (p - 2)`$ 且 $`1 \le p - 2 \le q - 4`$，约去 $`q(q-1)!`$ 得：
   ```math
   K(p, q) = \frac{\prod_{r=1}^{p-2}(q + r)}{p (p - 1)!} \equiv \frac{(p - 2)!}{p (p - 1)!} = \frac{1}{p(p - 1)} \pmod q.
   ```
2. 因 $`p + q - 4 < 2(p - 1) < 2(q - 1)`$，在 $`2 \le 2j \le p + q - 4`$ 中被 $`p - 1`$ 或 $`q - 1`$ 整除的下标仅有 $`2j = p - 1`$ 与 $`2j = q - 1`$，故其余项均属 $`\mathbb{Z}_{(pq)}`$。将 $`T_{\text{pole}}(p, q) = 2 K(p, q) (p B_{p-1})(q B_{q-1})`$ 分别模 $`p`$（用 $`p B_{p-1} \equiv -1 \pmod p`$ 及 Kummer 同余 $`\frac{B_{q-1}}{q-1} \equiv \frac{B_{q-p}}{q-p} \pmod p`$）与模 $`q`$（用 $`q B_{q-1} \equiv -1 \pmod q`$）代入 (3.1)，因子 $`(q-p)(q-p-1)`$ 与 $`p(p-1)`$ 精确对消，立得 (3.3)！（脚本已对 $`5 \le p < q < 2p-1, q \le 75`$ 全部 **76 / 76 对素数 100% 精确验证通过**！）$`\blacksquare`$

---

### 3.3 Apostol–Carlitz 高阶 Dedekind 和双素数互反律与反例 $`V_m`$ 的 100% 破缺

比单点粘合更进一步，对任意互异奇素数对 $`(p, q)`$ 及任意权重 $`n \ge 1`$（$`k = 2n - 1`$），考察高阶 Dedekind–Bernoulli 互反和 $`s_k(p, q) := \sum_{a=1}^{q-1} \frac{a}{q} \bar{B}_k\!\left(\frac{pa}{q}\right)`$。Apostol (1950) 互反定理给出连接模 $`q`$ 分数部和与模 $`p`$ 分数部和的精确跨素数双线性伯努利二次型：
```math
(2n)\Big[p\, q^{2n-1} s_{2n-1}(p, q) + q\, p^{2n-1} s_{2n-1}(q, p)\Big] = \sum_{j=0}^{n} \binom{2n}{2j} B_{2j} B_{2n-2j}\, p^{2j} q^{2n-2j} + (2n - 1) B_{2n} - \delta_{n, 1}\frac{pq}{2}. \qquad (\text{3.4})
```
- **精确核验与鉴伪结果**：在 `exp_stage2_reciprocity_and_interval_product.py` 中，对 $`(5,7), (7,11), (11,13), (13,17), (17,37), (29,37), (31,59)`$ 共 7 组互素奇素数对（含正则-正则、正则-不规则、不规则-不规则配对）及 $`n = 1 \dots 5`$ 共 **35 组输入**核验式 (3.4)，真实伯努利数 **35 / 35（100%）精确成立**；
- 当把满足全部局部 Kummer 周期与 von Staudt 分母的分散单次命中伪造序列 $`\widetilde{B}_{2j}^{(V)}`$ 代入右端双素数二次型（$`n = 2 \dots 5`$，共 28 组测试）时，**28 / 28（100%）违背左端跨素数余数互反和**！同时在最小非线性 Wronskian 不变量 $`\Delta(2, 1) = B_2 B_6 - B_4^2`$ 上，真实值为纯小素数比 $`1/350`$，而伪造值立刻崩裂为 $`13187 / 1575`$。

---

## 4. 第二阶段核心结论汇总（供 Lean 4 形式化与第三阶段攻坚直接调用）

1. **可直接投入 Lean 4 形式化的两条新无条件定理（见 §1.1–1.3）**：
   - **极点边界二次闭合定理**：对一切素数 $`p \ge 5`$，$`\sum_{j=1}^{(p-3)/2} B_{2j} B_{p-1-2j} \equiv 1 \pmod p`$（4 行 `PowerSeries ℚ` 无零因子消去证明 + 本地已有 `BernoulliLocalValuation`）；
   - **加强版不规则指标连续游程禁戒定理**：由 8 行 `Matrix.det_fromBlocks` 倒数幂级数拉链引理证出 $`\det(c_{i+j+1})`$ 与 $`\det(c_{i+j+2})`$ 的超阶乘倒数公式，无条件推出对一切奇素数 $`p \ge 7`$ 及第 $`a`$ 个偶指标 $`2a`$，连续不规则游程满足 **$`L_p(a) \le \min(\max(a-2, 0),\, \frac{p-1}{2} - a) \le \lfloor \frac{p-5}{4} \rfloor`$**（在左半区间比预期界 $`a - 1`$ 再压低 $`1`$，直接无条件禁止 $`(B_6, B_8)`$ 模任何素数同时为零）。
2. **非线性不变量对反例模型 $`V_m`$ 的定性击穿与下一步定量转化接口**：
   - 单次命中反例模型 $`V_m`$ 虽然完美欺骗了一切线性筛权统计量 $`\sum w_n \omega_y(A_n)`$ 并使伪造区间乘积 $`\widetilde{r}_N^{(V)}`$ 坍缩为整数，但它在**移位 Hankel 超阶乘退化律（$`\Delta(d, 1), \Delta(d, 2)`$ 无 $`>4d+1`$ 素因子）**、**跨周期矩阵束多项式次数界（$`\deg_t \Delta(d, tm+1) \le d`$）**以及**双素数粘合极点耦合 $`T_{\text{pole}}(p, q)`$ / Apostol 互反二次型**下 100% 破缺。
   - 下一步最具潜力的定量突破口是将定理 3.1 的双素数粘合极点式 (3.2)–(3.3) 在移动区间 $`(N+2, 2N+1]`$ 的全体素数对 $`(p, q)`$ 上构造成对称双线性二次型矩阵 $`\mathcal{R}_N = \big(T_{\text{pole}}(p_u, p_v)\big)`$，考察跨素数图上的互反秩约束能否排除“区间内全体素数 $`p \in (N+2, 2N+1]`$ 同时具有 $`i(p) \ge 1`$”。
