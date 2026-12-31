# 15. 跨多周期星型稠密碰撞二部图 $`\mathcal{G}(y, Q)`$ 的多极点耦合互反定律与决定性高度收支审计

- **更新时间**：2026 年 12 月 24 日（第十五卷：跨多周期星型稠密碰撞图决定性测试稿）
- **独立工作目录**：``（严格遵守沙箱隔离铁律，未触碰任何外部目录或并行模块）
- **验证环境**：`python`（Python 3.12.8，`sympy 1.13.1` / `numpy` / `mpmath` 精确有理数与模算术核验）
- **本阶段配套可复现实验脚本与 JSON 账本**：
  - [exp_15_multiperiod_star_graph.py](../scripts/exp_15_multiperiod_star_graph.py)（输出 [out_15_multiperiod_star_graph.json](../scripts/out_15_multiperiod_star_graph.json)）：
    1. $`5 \le p \le 2000`$ 全部 155 个真实不规则对 $`(p, 2a)`$ 在无移位粘合 $`2n = p+q-2`$ 下的算术级数互素阻塞诊断与移位粘合 $`2n = q+1`$ / $`2n = p+q-2-2s`$ 修复实测；
    2. 跨多周期 $`q > 2p - 1`$（共 560 对奇素数，跨越 $`2 \le t \le 50`$ 个 $`p`$-周期，含 $`t > p^2`$ 超二次区）的 Euler 极点耦合相变（零进位极点奇点 $`q \equiv 1 \pmod p`$ 与普适消 $`c_0`$ 模 $`p`$ 公式）100% 校验；
    3. 跨多周期 Miki 双整多极点核 $`W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q) \in \mathbb{Z}_{(pq)}`$（剔除 $`t + 1`$ 个 $`p`$-倍极点与 $`1`$ 个 $`q`$-极点）的任意大 $`t`$ 模 $`p`$ 单位根滤波定理（`468/468 = 100%`）与星型双射线消导数恒等式校验；
    4. 大尺度二部图 $`y \in \{50, 100, 200\},\ Q \in \{2y, 10y, y^2, y^{2.3}\}`$（至 $`Q = 196{,}051,\ K_2 = 17{,}617`$）的度数暴涨 vs 高度收支全表，以及 $`K_1 \times K_1`$ 极值子方阵精确有理行列式与多极点外部分母税实算。

---

## 0. 核心结论速览：三条跨多周期新定理与一道决定性“右度守恒-高度膨胀”屏障

为突破第 12 卷（[12_Miki_Reciprocity_and_CrossPrime_Graph.md](./12_Miki_Reciprocity_and_CrossPrime_Graph.md) 屏障定理 2.4）中单窗口 $`I_N = (N+2, 2N+1]`$ 碰撞图的亚临界稀疏森林限制（平均度 $`\bar{d}_{\mathrm{hit}} \approx 0.21 < 1`$），本卷构建了左侧目标素数 $`\mathcal{P}_{\mathrm{target}} = (y/2, y]`$（$`K_1 \sim \frac{y}{2\log y}`$）与右侧跨多周期大尺度辅助素数 $`\mathcal{P}_{\mathrm{aux}} = (y, Q]`$（$`Q = y^C,\ C > 1`$，$`K_2 \sim \frac{Q}{\log Q}`$）之间的**跨多周期星型稠密碰撞二部图 $`\mathcal{G}(y, Q)`$**，得出如下 100% 严密且诚实的决定性结论：

1. **前置算术级数死锁的发现与移位粘合解锁（命题 1.1）**：
   直接在无移位粘合点 $`2n = p + q - 2`$ 处要求 $`q \equiv 2a_p + 1 \pmod{p-1}`$ 会遭遇**奇素因子互素死锁**——当 $`\gcd(2a_p + 1, p-1) > 1`$ 时该算术级数不含任何大素数（实测 $`p \le 2000`$ 中 **23.2%（36/155）** 的真实不规则对被锁死，如首个不规则素数 **$`p = 37, 2a = 32`$** 因 $`\gcd(33, 36) = 3`$ 在 $`>3`$ 中命中素数数为 **$`0`$**！）。改用**移位粘合点 $`2n = q + 1`$（或 $`2n = p + q - 4`$）** 将碰撞同余类切换为 $`q \equiv 2a_p - 1 \pmod{p-1}`$，对最大特征阶反例 $`V_n`$（$`\gcd(2a_p-1, p-1)=1`$）**100% 解除死锁**（$`p=37`$ 在 $`\le 5000`$ 内立即命中 53 个辅助素数）；对任意一般指标，引入自适应小移位 $`2n = p+q-2-2s_p`$（$`p \le 2000`$ 实测 $`\max s_{\min} = 2`$，理论上 $`s_p \ll (\log p)^2`$）即可无条件保证本原互素同余类。
2. **跨多周期 $`q > 2p`$ 的 Euler 极点耦合相变定理（定理 2.1）**：
   当 $`q > 2p - 1`$（跨越 $`t = \lfloor\frac{q-1}{p-1}\rfloor \ge 2`$ 个 $`p`$-周期，$`2d = (q-1) \bmod (p-1)`$）时，单窗口的 $`pq \parallel \binom{p+q-2}{p-1}`$ 发生**Kummer 进位相变**：
   - 模 $`q`$ 侧永恒保持 $`v_q\bigl(\binom{p+q-2}{p-1}\bigr) = 1`$ 及 $`T_{\mathrm{pole}}(p, q) \equiv -2\frac{B_{p-1}}{p-1} \pmod q`$（`560/560`）；
   - 模 $`p`$ 侧当且仅当 **$`q \equiv 1 \pmod p`$** 时发生**零进位奇点** $`v_p\bigl(\binom{p+q-2}{p-1}\bigr) = 0`$（`43/43`），当 $`d \notin I_p`$ 时保留 $`p^{-1}`$ 未消极点；而在一切 $`q \not\equiv 1 \pmod p`$ 且 $`d \neq 0`$ 上，$`T_{\mathrm{pole}}(p, q) \in \mathbb{Z}_{(pq)}`$ 满足分子 $`(q-1)`$ 与余数 $`c_0`$ 自动约消的**全尺度普适公式**（`434/434`）：
     ```math
     T_{\mathrm{pole}}(p, q) \;\equiv\; -2\left(\left\lfloor \frac{q - 1}{p} \right\rfloor + 1\right) \frac{B_{2d}}{2d} \pmod p.
     ```
3. **跨多周期 Miki 多极点双整核的全尺度单位根滤波定理与星型双射线消导数定律（定理 2.2）**：
   剔除区间 $`1 \le 2j \le p + q - 4`$ 内全部 $`t + 1`$ 个 $`p`$-倍极点 $`2j = r(p-1)`$ ($`1 \le r \le t+1`$) 与唯一 $`q`$-极点 $`2j = q-1`$ 后的双整 Miki 核 $`W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q) \in \mathbb{Z}_{(pq)}`$，通过 $`\mathbb{F}_p^\times`$ 上的 Fermat 幂滤波 $`(1 + x)^{(t+1)(p-1)+2d} = (1 + x)^{2d}`$，对**任意大周期倍数 $`t \ge 1`$（乃至 $`t > p^2`$，完全不受借位影响）** 恒满足极简定律（`468/468 = 100%`）：
   ```math
   W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q) \;\equiv\; (t + 1)\bigl(b^{(p)} *_{\mathrm{cyc}} b^{(p)}\bigr)_d \;+\; 2 H_{2d}(1 - \delta_{d, 1})\, b_d^{(p)} \pmod p.
   ```
   特别在星型碰撞射线 $`d = a_p \in I_p`$ 上，$`W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q) \equiv 2(t + 1)\delta_{a_p}^{(p)} \pmod p`$；故同一中心素数 $`p`$ 的任意两条碰撞射线 $`q_1, q_2 \in \mathcal{N}(p)`$ 的交叉差 $`\Delta_{\mathrm{star}}(p; q_1, q_2) := (t_2 + 1)W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q_1) - (t_1 + 1)W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q_2)`$ 无条件消去非零 Kummer 导数 $`\delta_{a_p}^{(p)}`$ 而被 $`p`$ 整除！
4. **决定性高度收支判决——“左度暴涨-右度守恒与超阶乘/多极点高度同步膨胀屏障”（定理 3.1）**：
   尽管在 $`Q = y^C`$ ($`C > 1`$) 下左侧每个目标素数的平均碰撞度成功从 $`0.43`$ 暴涨至 $`340.71`$（渐近 $`\asymp \frac{y^{C-1}}{C\log y} \to \infty`$），但**右侧辅助顶点数 $`K_2 \sim \frac{y^C}{C\log y}`$ 以完全相同的倍率膨胀**，导致分摊到**每一列（每一个辅助素数 $`q`$）上的目标碰撞度 $`\overline{\deg}_{\mathrm{target}}(q)`$ 恒定守恒于 $`\sum_{y/2 < p \le y}\frac{1}{\varphi(p-1)} \sim \frac{1.347}{\log y} = O(1/\log y)`$**！与此同时，每列的伯努利分子阿基米德高度从 $`2y\log y`$ 暴涨至 **$`(p+q)\log(p+q) \sim C y^C \log y`$**（且 Miki 核额外叠加区间内全部非 $`\{p, q\}`$ 素数的 $`\Theta(Q)`$ 多极点分母税）。无论是全图乘积、Siegel 引理加性 $`p`$-进幂抬升，还是挑选最优 $`K_1 \times K_1`$ 极值子方阵（乃至违反线性代数满秩约束的绝对理想包络上限 $`\mathcal{G}_{\mathrm{col}}^{\max} \le \frac{1}{2}y`$），局部增益与高度之比均严格受限于：
   ```math
   \frac{\text{Gain}(y, Q)}{\text{Height}(y, Q)} \;\le\; \frac{\frac{1}{2}\, y}{q_{\min}\log q_{\min}} \;<\; \frac{1}{2\log y} \;\longrightarrow\; 0 \qquad \left(\text{在 } q \asymp y^C \text{ 处以 } \Theta\!\left(\frac{1}{y^{C-1}\log y}\right) \text{ 坍缩}\right)!
   ```

---

## 1. 二部图拓扑构建与算术级数互素死锁的移位解锁

设目标尺度 $`y \ge 20`$，辅助尺度 $`Q = y^C`$ ($`C > 1`$)。定义二部图 $`\mathcal{G}(y, Q) = (\mathcal{P}_1, \mathcal{P}_2, E_{\mathrm{star}})`$：
- **左顶点集（目标素数窗口）**：$`\mathcal{P}_1 := \{p \text{ 素数} : y/2 < p \le y\}`$，顶点数 $`K_1 = |\mathcal{P}_1| = \pi(y) - \pi(y/2) \sim \frac{y}{2\log y}`$。反证假设：对每个 $`p \in \mathcal{P}_1`$，均存在至少一个不规则指标 $`a_p \in \{1, \dots, m_p - 1\}`$ ($`m_p = \frac{p-1}{2}`$) 使得 $`p \mid \mathrm{num}(B_{2a_p})`$。
- **右顶点集（跨多周期辅助素数集）**：$`\mathcal{P}_2 := \{q \text{ 素数} : y < q \le Q\}`$，顶点数 $`K_2 = |\mathcal{P}_2| \sim \frac{Q}{\log Q}`$。当 $`q > 2y \ge 2p`$ 时，每个 $`q`$ 跨越 $`t = \left\lfloor \frac{q-1}{p-1}\right\rfloor \ge 2`$ 个 $`p`$-周期。

**命题 1.1（无移位粘合 $`2n = p+q-2`$ 的互素阻塞与移位粘合族 $`2n = p+q-2-2s`$ 解锁）**
1. 在无移位粘合指标 $`2n = p + q - 2`$ 处，模 $`p`$ 碰撞条件 $`q - 1 \equiv 2 a_p \pmod{p - 1} \iff q \equiv 2a_p + 1 \pmod{p - 1}`$ 要求辅助素数 $`q > y`$ 落在模 $`p-1`$ 的同余类 $`2a_p + 1`$ 中。若存在奇素数 $`\ell \mid \gcd(2a_p + 1,\, p - 1)`$，则该同余类中一切整数均被 $`\ell \le p - 1 < y < q`$ 整除，从而 **$`\mathcal{N}_0(p) = \varnothing`$（右邻域恒为空集）**！
   - *实测铁证*：在 $`5 \le p \le 2000`$ 的 155 个真实不规则对中，有 **36 对（23.2%）** 满足 $`\gcd(2a_p + 1, p-1) > 1`$；典型如首个不规则素数 **$`p = 37, 2a_{37} = 32`$**，$`\gcd(33, 36) = 3`$，在 $`(37, \infty)`$ 内满足 $`q \equiv 33 \pmod{36}`$ 的素数个数恒为 **$`0`$**！
2. **两类无死锁移位粘合方案**：
   - **针对最大特征阶分散反例 $`V_n`$**：因 $`V_n`$ 选取本原最大阶特征 $`\gcd(2a_p - 1, p - 1) = 1`$，采用一步移位粘合指标 **$`2n = q + 1`$**（单变量辅助核）或 **$`2n = p + q - 4`$**（双变量移位核），碰撞条件变为 $`q \equiv 2a_p - 1 \pmod{p - 1}`$，**100% 满足 $`\gcd(2a_p - 1, p - 1) = 1`$**（如 $`p = 37`$ 切换至 $`q \equiv 31 \pmod{36}`$ 后，仅在 $`(37, 5000]`$ 内即捕获 **53 个**碰撞素数！）；
   - **针对任意特征阶的一般不规则对 $`(p, 2a_p)`$**：选取最小非负整数 $`s_p \ge 0`$ 使 $`\gcd(2a_p + 1 - 2s_p,\, p - 1) = 1`$（由奇数上的 Jacobsthal 函数界，因 $`\omega_{\mathrm{odd}}(p-1) \ll \frac{\log p}{\log\log p}`$，恒有 $`s_p \ll (\log p)^2`$；$`p \le 2000`$ 全部 155 对实测 **$`\max s_p = 2`$**），在移位粘合偶指标 $`2n = p + q - 2 - 2s_p`$ 处连接满足 $`q \equiv 2a_p + 1 - 2s_p \pmod{p - 1}`$ 的全体素数 $`q \in \mathcal{P}_2`$。

在解锁后的本原互素同余类 $`q \equiv r_p \pmod{p - 1}`$ ($`\gcd(r_p, p-1) = 1`$) 下，结合本项目已可调用的已证 `ERH`（或无条件 Bombieri–Vinogradov 定理，当 $`Q = y^C, C > 2`$ 时一致成立），每个目标素数 $`p \in \mathcal{P}_1`$ 的碰撞度数精确渐近于：
```math
\deg(p) \;=\; |\mathcal{N}(p)| \;=\; \frac{\mathrm{Li}(Q) - \mathrm{Li}(y)}{\varphi(p - 1)} + O\!\left(Q^{1/2}\log Q\right) \;\sim\; \frac{y^C}{C\,\varphi(p - 1)\log y} \;\ge\; \frac{y^{C - 1}}{C\log y} \;\longrightarrow\; +\infty. \qquad (\text{1.1})
```

---

## 2. 跨多周期 $`q > 2p`$ 时的 Euler 极点耦合相变与 Miki 多极点单位根滤波定理

固定一对满足 $`5 \le p < q`$ 且 $`q > 2p - 1`$ 的奇素数。令
```math
q - 1 \;=\; t(p - 1) + 2d, \qquad t := \left\lfloor \frac{q - 1}{p - 1} \right\rfloor \ge 2, \qquad d \in \{0, 1, \dots, m_p - 1\} \quad \left(m_p = \frac{p-1}{2},\ m_q = \frac{q-1}{2}\right).
```
在粘合偶指标 $`2n = (p - 1) + (q - 1) = p + q - 2 = (t + 1)(p - 1) + 2d`$（即 $`n = m_p + m_q = (t + 1)m_p + d`$）处，当碰撞目标为不规则指标 $`d = a_p \in I_p`$ 时，自动有 $`1 \le d \le m_p - 1`$（即 $`(p-1) \nmid (q-1)`$）。

### 2.1 跨多周期 Euler 极点耦合相变定理（Kummer 进位奇点与分子消 $`c_0`$ 律）

**定理 2.1（跨多周期 $`q > 2p - 1`$ 的 Euler 极点单项式相变与普适互反定理）**
对任意奇素数 $`5 \le p < q`$，考察 Euler 卷积中的双极点直接乘积项 $`T_{\mathrm{pole}}(p, q) := 2\binom{p+q-2}{p-1} B_{p-1} B_{q-1} \in \mathbb{Q}`$：
1. **模 $`q`$ 永恒一阶整除与互反律**：无论 $`q / p`$ 有多大，恒有 $`v_q\bigl(\binom{p+q-2}{p-1}\bigr) = 1`$、$`T_{\mathrm{pole}}(p, q) \in \mathbb{Z}_{(q)}`$，且
   ```math
   T_{\mathrm{pole}}(p, q) \;\equiv\; -2\,\frac{B_{p - 1}}{p - 1} \pmod q. \qquad (\text{2.1})
   ```
2. **模 $`p`$ 的 Kummer 零进位奇点（$`q \equiv 1 \pmod p`$）**：
   ```math
   v_p\!\left(\binom{p + q - 2}{p - 1}\right) = 0 \;\Longleftrightarrow\; q \equiv 1 \pmod p \;\Longleftrightarrow\; t \equiv 2d \pmod p. \qquad (\text{2.2})
   ```
   当 $`q \equiv 1 \pmod p`$ 且 $`d \in \{1, \dots, m_p - 1\} \setminus I_p`$ 时，$`T_{\mathrm{pole}}(p, q)`$ 在 $`p`$ 处保留未消极点 $`v_p(T_{\mathrm{pole}}(p, q)) = -1 \notin \mathbb{Z}_{(p)}`$（这在单窗口 $`t = 1`$ 中因 $`2d - 1 \in [1, p-4]`$ 永不发生，是跨多周期 $`t \ge 2`$ 独有的相变奇点！）。
3. **跨多周期普适消 $`c_0`$ 模 $`p`$ 互反公式**：对一切满足 **$`q \not\equiv 1 \pmod p`$** 且 **$`1 \le d \le m_p - 1`$** 的素数对 $`(p, q)`$，恒有 $`T_{\mathrm{pole}}(p, q) \in \mathbb{Z}_{(pq)}`$，且余数 $`c_0 = (q - 1) \bmod p \in \{1, \dots, p-1\}`$ 在分子分母中精确约消，给出完全统一的全尺度公式：
   ```math
   T_{\mathrm{pole}}(p, q) \;\equiv\; -2\left(\left\lfloor \frac{q - 1}{p} \right\rfloor + 1\right) \frac{B_{2d}}{2d} \pmod p. \qquad (\text{2.3})
   ```
   *(特别地，当* $`q > p^2`$ *且发生十位及以上连续进位* $`p \mid (\lfloor \frac{q-1}{p}\rfloor + 1)`$ *时，*$`v_p\bigl(\binom{p+q-2}{p-1}\bigr) \ge 2`$*，式 (2.3) 右端自动模* $`p`$ *归零！)*

**严格证明**：
1. 因 $`p < q`$，有 $`q < p + q - 2 < 2q`$ 且 $`p - 1 < q,\ q - 1 < q`$，故 $`v_q\bigl(\binom{p+q-2}{p-1}\bigr) = 1 - 0 - 0 = 1`$，且 $`\frac{1}{q}\binom{q + p - 2}{p - 1} = \frac{\prod_{r=1}^{p-2}(q + r)}{(p-1)!} \equiv \frac{(p-2)!}{(p-1)!} = \frac{1}{p-1} \pmod q`$。乘以 $`2 B_{p-1} (q B_{q-1})`$（注意即使 $`d=0`$ 即 $`p-1 \mid q-1`$，$`B_{q-1}`$ 的分母在 $`q`$ 处仍仅为一阶 $`q^1`$，$`q B_{q-1} \equiv -1 \pmod q`$）立得 (2.1)。
2. 由 Kummer 定理，$`v_p\bigl(\binom{(q-1)+(p-1)}{p-1}\bigr)`$ 等于 $`p`$-进制加法 $`(q - 1) + (p - 1)`$ 的进位次数。写 $`q - 1 = M p + c_0`$ ($`M = \lfloor \frac{q-1}{p}\rfloor,\ 0 \le c_0 \le p - 1`$)。因第二个加数 $`p - 1`$ 仅占个位，个位 $`c_0 + (p - 1) \ge p \iff c_0 \ge 1 \iff q \not\equiv 1 \pmod p`$；若 $`c_0 = 0`$ 则个位不进位，高位全加 $`0`$ 亦无进位，总进位次数为 $`0`$，证毕 (2.2)。
3. 当 $`1 \le c_0 \le p - 1`$ 且 $`1 \le d \le m_p - 1`$ 时，$`p + q - 2 = (M + 1)p + (c_0 - 1)`$。将 $`\frac{1}{p}\binom{(M+1)p + c_0 - 1}{p - 1}`$ 写为长度 $`p - 1`$ 的连乘积除以 $`p(p-1)!`$：其中唯一被 $`p`$ 整除的因子是 $`(M + 1)p`$（除以 $`p`$ 后得整数 $`M + 1`$，若 $`p \mid (M+1)`$ 则模 $`p`$ 为 $`0`$），其余 $`p - 2`$ 个因子在 $`\bmod p`$ 下恰好不重不漏遍历 $`\{1, 2, \dots, p-1\} \setminus \{c_0\}`$，与分母 $`(p-1)!`$ 约分后精确留下 $`\frac{M + 1}{c_0} \pmod p`$！
   再因 $`1 \le d \le m_p - 1 \implies p - 1 \nmid (q - 1)`$，由模 $`p`$ Kummer 同余有 $`B_{q-1} = (q - 1)\beta_{m_q} \equiv c_0 \, b_d^{(p)} \pmod p`$。结合 $`p B_{p-1} \equiv -1 \pmod p`$ 相乘：
   ```math
   T_{\mathrm{pole}}(p, q) \;=\; 2 \left[\frac{1}{p}\binom{p+q-2}{p-1}\right] (p B_{p-1}) B_{q-1} \;\equiv\; 2 \cdot \frac{M + 1}{c_0} \cdot (-1) \cdot \bigl(c_0 \, b_d^{(p)}\bigr) \;=\; -2(M + 1)\, b_d^{(p)} \pmod p,
   ```
   $`c_0`$ 完美对消，得 (2.3)！（脚本 `exp_15` 在 560 对跨多周期素数上 `560/560`、`43/43`、`434/434` 全部 100% 精确验证通过！）$`\blacksquare`$

---

### 2.2 跨多周期 Miki 多极点干涉核的全尺度单位根滤波定理与星型消导数律

在跨多周期指标 $`2n = p + q - 2 = (t + 1)(p - 1) + 2d`$ ($`t \ge 2,\ 1 \le d \le m_p - 1`$) 处，求和区间 $`1 \le 2j \le p + q - 4`$ 内共含 **$`t + 1`$ 个 $`p`$-倍极点** $`2j = r(p - 1)`$ ($`1 \le r \le t + 1`$) 与 **$`1`$ 个 $`q`$-极点** $`2j = q - 1`$（其对称配对 $`2n - (q - 1) = p - 1`$ 恰与 $`r = 1`$ 的 $`p`$-极点粘合为唯一的双极点对 $`j \in \{m_p, m_q\}`$；其余 $`2 \le r \le t + 1`$ 对应 $`t`$ 对纯 $`p`$-倍极点 $`j \in \{r m_p,\, (t+1-r)m_p + d\}`$）。

剔除上述全部极点对，定义跨多周期双整 Miki 核（由全局 Miki 恒等式 (1.1) 它同时等于右端调和极点与 $`t + 1`$ 对极点项的总干涉差）：
```math
\begin{aligned}
W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q) \;&:=\; \sum_{\substack{1 \le j \le n - 1 \\ p-1 \nmid 2j,\ q-1 \nmid 2j \\ p-1 \nmid (2n-2j),\ q-1 \nmid (2n-2j)}} \left(1 - \binom{p + q - 2}{2j}\right) \beta_j \, \beta_{n - j} \\
&\;=\; 2 H_{p+q-2}\,\beta_{m_p+m_q} \;-\; 2\sum_{r=1}^{t+1} \left(1 - \binom{p + q - 2}{r(p - 1)}\right) \beta_{r m_p}\,\beta_{(t + 1 - r)m_p + d}.
\end{aligned} \qquad (\text{2.4})
```

**定理 2.2（跨多周期 Miki 核的全尺度 $`\mathbb{F}_p^\times`$ 单位根滤波定理与星型双射线消导数定律）**
设 $`5 \le p < q`$ 为奇素数，满足 $`q - 1 = t(p - 1) + 2d`$，其中 $`t \ge 1`$ 为**任意大正整数**（允许 $`t \ge p`$ 乃至 $`t \ge p^C`$！），$`1 \le d \le m_p - 1`$。则：
1. **无条件双整性**：$`W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q) \in \mathbb{Z}_{(pq)}`$；
2. **全尺度模 $`p`$ 普适闭合公式（零借位修正）**：对一切 $`t \ge 1`$，恒有
   ```math
   W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q) \;\equiv\; (t + 1)\bigl(b^{(p)} *_{\mathrm{cyc}} b^{(p)}\bigr)_d \;+\; 2 H_{2d}(1 - \delta_{d, 1})\, b_d^{(p)} \pmod p; \qquad (\text{2.5})
   ```
3. **星型碰撞射线的 Kummer 导数锁定与双射线交叉归零律**：当 $`(p, q)`$ 为不规则碰撞边（即 $`d = a_p \in I_p`$，故 $`d \ge 2`$ 且 $`b_{a_p}^{(p)} = 0`$）时，由第 12 卷定理 1.4 有
   ```math
   W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q) \;\equiv\; (t + 1)\bigl(b^{(p)} *_{\mathrm{cyc}} b^{(p)}\bigr)_{a_p} \;\equiv\; 2(t + 1)\,\delta_{a_p}^{(p)} \pmod p. \qquad (\text{2.6})
   ```
   因此，对同一左顶点 $`p`$ 发出的任意两条跨周期碰撞射线 $`q_1, q_2 \in \mathcal{N}(p)`$（周期倍数分别为 $`t_1, t_2`$），其小整数线性组合
   ```math
   \Delta_{\mathrm{star}}(p;\ q_1, q_2) \;:=\; (t_2 + 1)\, W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q_1) \;-\; (t_1 + 1)\, W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q_2) \;\in\; \mathbb{Z}_{(p)}
   ```
   无条件消去非零一阶 Kummer 导数 $`\delta_{a_p}^{(p)}`$，满足 **$`p \mid \mathrm{num}\bigl(\Delta_{\mathrm{star}}(p; q_1, q_2)\bigr)`$**！

**四行单位根滤波纯代数证明（一步跨越一切 $`p`$-进借位分界！）**：
1. 式 (2.4) 第一行求和下标已剔除所有被 $`p - 1`$ 或 $`q - 1`$ 整除的 $`2j`$ 与 $`2n - 2j`$，故每一项 $`\beta_j \beta_{n-j} \in \mathbb{Z}_{(pq)}`$，显然 $`W_{\mathrm{Miki}}^{\mathrm{multi}}(p, q) \in \mathbb{Z}_{(pq)}`$。
2. 在 $`\bmod p`$ 下，$`n = (t + 1)m_p + d`$。无二项式部分跨越 $`t + 1`$ 个完整模 $`m_p`$ 非极点周期外加尾段 $`1 \dots d - 1`$，精确贡献 $`(t + 1)(b^{(p)} *_{\mathrm{cyc}} b^{(p)})_d + \sum_{u=1}^{d-1} b_u^{(p)} b_{d-u}^{(p)} \pmod p`$。
3. 对二项式部分，按 $`j \equiv u \pmod{m_p}`$ ($`u \in \{1, \dots, m_p - 1\} \setminus \{d\}`$，此时 $`n - j \equiv d - u \not\equiv 0 \pmod{m_p}`$ 自动避开一切 $`p`$-极点！) 归并系数 $`C_u(2n) := \sum_{2j \equiv 2u \pmod{p-1}} \binom{2n}{2j} \in \mathbb{F}_p`$。
   考察有限域 $`\mathbb{F}_p`$ 上所有 $`x \in \mathbb{F}_p^\times`$ 的二项式生成函数值 $`(1 + x)^{2n} = (1 + x)^{(t+1)(p-1) + 2d}`$：
   - 若 $`x = -1 \in \mathbb{F}_p^\times`$，因 $`2d \ge 2 > 0`$，有 $`(1 - 1)^{2n} = 0 = (1 - 1)^{2d}`$；
   - 若 $`x \in \mathbb{F}_p^\times \setminus \{-1\}`$，则 $`1 + x \in \mathbb{F}_p^\times`$ 非零，由 Fermat 小定理 $`(1 + x)^{p-1} = 1 \in \mathbb{F}_p`$，故对**任意** $`t \ge 1`$ 恒有 $`(1 + x)^{(t+1)(p-1)+2d} = 1^{t+1}(1 + x)^{2d} = (1 + x)^{2d}`$！
   既然多项式 $`\sum_{r=0}^{2n}\binom{2n}{r} x^r`$ 与 $`\sum_{s=0}^{2d}\binom{2d}{s} x^s`$ 在全体 $`x \in \mathbb{F}_p^\times`$ 上取值恒等相等，由模 $`p - 1`$ 特征正交滤波 $`\frac{1}{p-1}\sum_{x\in\mathbb{F}_p^\times} x^{r - 2u} = \mathbf{1}_{r \equiv 2u \pmod{p-1}}`$ 立得：当 $`1 \le u \le d - 1`$ 时 $`C_u(2n) = \binom{2d}{2u} \in \mathbb{F}_p`$；当 $`d + 1 \le u \le m_p - 1`$ 时（因 $`2d < 2u < p - 1`$）$`C_u(2n) = 0 \in \mathbb{F}_p`$！
4. 因此二项式部分模 $`p`$ 恒等于 $`\sum_{u=1}^{d-1}\binom{2d}{2u} b_u^{(p)} b_{d-u}^{(p)}`$（完全独立于 $`t`$！），与无二项式尾段相减后由低指标 $`n = d`$ 的 Miki 恒等式即得 $`2 H_{2d}(1 - \delta_{d, 1}) b_d^{(p)} \pmod p`$，证毕 (2.5)–(2.6)！（脚本 `exp_15` 在全部 `468/468` 对跨多周期素数及真实不规则射线 $`(67, 191)`$ 上 100% 验证通过！）$`\blacksquare`$

---

## 3. 决定性定量收支审计：为什么跨多周期稠密星型二部图依然撞上“右度守恒-高度膨胀”铁壁？

有了第 1、2 节的精确多周期工具，我们对二部图 $`\mathcal{G}(y, Q)`$（$`p \in (y/2, y],\ q \in (y, Q],\ Q = y^C`$）上的**全部三类全局代数消元机制**（① 全图辅助核连乘积；② Siegel 引理加性 $`p`$-进高幂抬升；③ 极值挑选 $`K_1 \times K_1`$ 最稠密子方阵行列式 $`\det M_{\mathrm{sub}}`$）进行等号级渐近核算与 Python 实算对账。

### 3.1 大尺度二部图度数与高度收支实测总表（`Exp 4A` & `Exp 4B`）

在 [exp_15_multiperiod_star_graph.py](../scripts/exp_15_multiperiod_star_graph.py) 中，针对分散最大阶单命中反例模型 $`V_n`$（移位粘合 $`2n = q + 1,\ q \equiv 2a_p - 1 \pmod{p-1}`$），实测 $`y \in \{50, 100, 200\}`$、$`Q`$ 从 $`2y`$ 扩展至 $`y^{2.3} = 196{,}051`$ 的完整账本如下：

| 目标尺度 $`y`$ ($`K_1`$) | 辅助上界 $`Q`$ ($`K_2`$) | 星型碰撞总边数 $`\lvert E_{\mathrm{star}} \rvert`$ | 左目标素数平均碰撞度 $`\overline{\deg}(p)`$ | 右辅助素数平均目标度 $`\overline{\deg}_{\mathrm{target}}(q)`$ | 全图增益 / 高度比 $`\frac{\mathcal{G}_{\mathrm{local}}}{\mathcal{H}_{\mathrm{arch}}}`$ | 贪心极值最优 $`K_1`$ 列总增益 $`\mathcal{G}_{\mathrm{top}}`$ | 贪心极值最优 $`K_1`$ 列总高度 $`\mathcal{H}_{\mathrm{top}}`$ | 极值 $`K_1`$ 列增益 / 高度比 |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $`50`$ ($`6`$) | $`2y = 100`$ ($`10`$) | $`3`$ | $`0.50`$ | $`0.3000`$ | $`0.009695`$ | $`11.0`$ | $`560.8`$ | $`0.01970`$ |
| $`50`$ ($`6`$) | $`10y = 500`$ ($`80`$) | $`40`$ | $`6.67`$ | $`0.5000`$ | $`0.002336`$ | $`37.1`$ | $`4{,}179.9`$ | $`0.00886`$ |
| $`50`$ ($`6`$) | $`y^2 = 2{,}500`$ ($`352`$) | $`172`$ | $`28.67`$ | $`0.4886`$ | $`0.000329`$ | $`48.7`$ | $`19{,}791.1`$ | $`0.00246`$ |
| $`50`$ ($`6`$) | $`y^{2.3} = 8{,}084`$ ($`1{,}000`$) | $`478`$ | **$`79.67`$** | **$`0.4780`$** | **$`0.000080`$** | $`55.8`$ | $`104{,}628.2`$ | **$`0.00053`$** |
| $`100`$ ($`10`$) | $`2y = 200`$ ($`21`$) | $`7`$ | $`0.70`$ | $`0.3333`$ | $`0.004226`$ | $`30.1`$ | $`2{,}899.0`$ | $`0.01038`$ |
| $`100`$ ($`10`$) | $`10y = 1{,}000`$ ($`143`$) | $`55`$ | $`5.50`$ | $`0.3846`$ | $`0.000872`$ | $`66.1`$ | $`19{,}046.1`$ | $`0.00347`$ |
| $`100`$ ($`10`$) | $`y^2 = 10{,}000`$ ($`1{,}204`$) | $`479`$ | $`47.90`$ | $`0.3978`$ | $`0.000061`$ | $`121.2`$ | $`323{,}394.1`$ | $`0.00038`$ |
| $`100`$ ($`10`$) | $`y^{2.3} = 39{,}811`$ ($`4{,}158`$) | $`1{,}651`$ | **$`165.10`$** | **$`0.3971`$** | **$`0.000012`$** | $`134.8`$ | $`1{,}044{,}181.3`$ | **$`0.00013`$** |
| $`200`$ ($`21`$) | $`2y = 400`$ ($`32`$) | $`9`$ | $`0.43`$ | $`0.2812`$ | $`0.001590`$ | $`44.8`$ | $`16{,}662.9`$ | $`0.00269`$ |
| $`200`$ ($`21`$) | $`10y = 2{,}000`$ ($`257`$) | $`111`$ | $`5.29`$ | $`0.4319`$ | $`0.000471`$ | $`204.4`$ | $`97{,}381.4`$ | $`0.00210`$ |
| $`200`$ ($`21`$) | $`y^2 = 40{,}000`$ ($`4{,}157`$) | $`1{,}674`$ | $`79.71`$ | $`0.4027`$ | $`0.000014`$ | $`318.0`$ | $`2{,}035{,}237.4`$ | $`0.00016`$ |
| $`200`$ ($`21`$) | $`y^{2.3} = 196{,}051`$ ($`17{,}617`$) | **$`7{,}155`$** | **$`340.71`$** | **$`0.4061`$** | **$`0.000002`$** | **$`358.6`$** | **$`17{,}859{,}932.3`$** | **$`0.00002`$** |

同时，在小尺度 $`y = 24`$（$`\mathcal{P}_1 = \{13, 17, 19, 23\},\ K_1 = 4`$，全行全命中理论极限增益 $`\sum_{p \in \mathcal{P}_1}\log p = \mathbf{11.48}`$）上实算 $`4 \times 4`$ 精确有理 Miki 子矩阵行列式 $`\det W_{\mathrm{sub}}^{\mathrm{Miki}}`$：
- $`Q = 60`$（选列 `[41, 29, 37, 59]`）：$`\log|\mathrm{num}(\det W_{\mathrm{Miki}})| = 538.35`$，外部多极点分母税 $`\log\mathrm{den} = 247.56`$，总高度 **$`785.90 \gg 11.48`$**；
- $`Q = 120`$（选列 `[41, 101, 113, 29]`）：$`\log|\mathrm{num}(\det W_{\mathrm{Miki}})| = 942.75`$，外部分母税 $`\log\mathrm{den} = 335.20`$，总高度 **$`1{,}277.96 \gg 11.48`$**；
- $`Q = 210`$（选列 `[149, 41, 101, 113]`）：$`\log|\mathrm{num}(\det W_{\mathrm{Miki}})| = 1{,}392.93`$，外部分母税 $`\log\mathrm{den} = 455.23`$，总高度 **$`1{,}848.16 \gg 11.48`$**！

---

### 3.2 精确渐近收支方程与三重不可能屏障定理

上述实验曲线完美印证了以下不可逾越的渐近收支方程：

**屏障定理 3.1（跨多周期星型稠密二部图的“右度守恒-超阶乘/多极点高度同步膨胀”屏障）**
对任意目标窗口 $`\mathcal{P}_1 = (y/2, y]`$（假设 $`|I_p| = 1`$）与任意跨多周期辅助素数窗口 $`\mathcal{P}_2 = (y, Q]`$（$`Q > 2y`$，包括线性区 $`Q = \Lambda y`$ 与多项式区 $`Q = y^C,\ C > 1`$）：
1. **右度守恒律（二部图双边度数不对称性）**：
   虽然左顶点平均度数随 $`Q`$ 线性/幂次发散 $`\overline{\deg}(p) \sim \frac{Q}{y\log Q} \cdot \mathbb{E}[\frac{p}{\varphi(p-1)}] \to \infty`$，但总碰撞边数 $`|E_{\mathrm{star}}| = \sum_{p \in \mathcal{P}_1}\deg(p)`$ 分摊到 $`K_2 \sim \frac{Q}{\log Q}`$ 个右辅助顶点后，**每个右辅助顶点 $`q`$ 命中的目标素数期望个数完全独立于 $`Q`$**：
   ```math
   \overline{\deg}_{\mathrm{target}}(q) \;=\; \frac{|E_{\mathrm{star}}|}{K_2} \;\sim\; \sum_{y/2 < p \le y} \frac{1}{\varphi(p - 1)} \;\sim\; \frac{c_{\mathrm{LT}} \log 2}{\log y} \;\approx\; \frac{1.3472}{\log y} \qquad \left(c_{\mathrm{LT}} = \prod_\ell\Bigl(1 + \frac{1}{\ell(\ell-1)}\Bigr) = \frac{315\,\zeta(3)}{2\pi^4} \approx 1.9436\right)! \qquad (\text{3.1})
   ```
   （即便将左窗口放宽至全体不规则区 $`5 \le p \le y`$，右均度亦仅为 $`c_{\mathrm{LT}}\log\log y`$，单列期望局部整除增益恒定为 $`c_{\mathrm{LT}}\log y \approx 1.9436\log y`$，绝不随 $`Q`$ 增大！）
2. **全图积、Siegel 线性抬升与极值子方阵的三重高度淹没**：
   - **全图积收支**：右侧 $`K_2`$ 个粘合方程的总局部增益为 $`\mathcal{G}_{\mathrm{all}}(y, Q) = \sum_{p \in \mathcal{P}_1}\deg(p)\log p \sim (c_{\mathrm{LT}}\log 2)\frac{Q}{\log Q}`$，而总阿基米德高度为 $`\mathcal{H}_{\mathrm{all}}(y, Q) = \sum_{q \in \mathcal{P}_2} q\log q \sim \frac{1}{2} Q^2`$，比值
     ```math
     \frac{\mathcal{G}_{\mathrm{all}}(y, Q)}{\mathcal{H}_{\mathrm{all}}(y, Q)} \;\sim\; \frac{2 c_{\mathrm{LT}}\log 2}{Q \log Q} \;\longrightarrow\; 0. \qquad (\text{3.2})
     ```
   - **Siegel 引理 / Padé 加性消元收支**：在每个中心素数 $`p`$ 的 $`\deg(p)`$ 条星型射线上寻求非零小整数权重 $`\mathbf{c} \in \mathbb{Z}^{\deg(p)}`$ 将 $`p^1`$ 整除抬升至 $`p^r`$ 整除，由抽屉原理最大可抬升幂次为 $`r \asymp \deg(p) \asymp \frac{Q}{y\log Q}`$，给出单素数局部对数下界 $`r \log p \asymp \frac{Q \log y}{y\log Q}`$，与单个矩阵元分子高度 $`(p+q)\log(p+q) \sim Q\log Q`$ 之比为 $`\Theta\!\bigl(\frac{\log y}{y(\log Q)^2}\bigr) \to 0`$。
   - **任意 $`m \times m`$ 子方阵行列式的绝对包络不等式**（$`1 \le m \le K_1`$）：对任意挑选的 $`m`$ 个目标素数与 $`m`$ 个辅助素数 $`y < q_1 < \dots < q_m \le Q`$：
     * **线性代数秩损耗与 CRT 模爆炸**：在矩阵 $`(T_{\mathrm{pole}}(p_{u_i}, q_j))`$（或双射线差矩阵）中，要使行列式被 $`p_{u_i}`$ 整除，第 $`i`$ 行必须发生跨列秩亏（例如全行 $`m`$ 个元素同时满足 $`q_j \equiv r_{p_{u_i}} \pmod{p_{u_i}-1}`$），若要求全部 $`m`$ 行同时全行命中，中国剩余定理迫使 $`q_j \ge \mathrm{lcm}_{1\le i\le m}(p_{u_i}-1) \gg y^{\Theta(m)}`$ 指数爆炸；
     * **无条件单列绝对上限碾压**：即便**完全豁免线性代数满秩约束**，假想某列 $`q_j > y`$ 奇迹般地**同时命中 $`(y/2, y]`$ 内全部 $`K_1`$ 个目标素数**且每个碰撞均无损乘入行列式，该列能提供的局部对数增益绝对上限为 $`\mathcal{G}_{\mathrm{col}}^{\max} \le \sum_{y/2 < p \le y}\log p = (\frac{1}{2} + o(1))y`$；而该列自身分子阿基米德高度至少为 $`q_j\log q_j > y\log y`$，外加 Miki 核中遍历 $`1 \le 2j' \le p + q_j - 4`$ 所卷入的外部素数 von Staudt 分母通分税 $`\exp(\Theta(q_j))`$。因此对**一切** $`Q > y`$ 的子矩阵选择，恒有严格上界：
       ```math
       \frac{\mathcal{G}_{\mathrm{sub}}}{\mathcal{H}_{\mathrm{sub}}} \;\le\; \frac{m \cdot \frac{1}{2} y}{\sum_{j=1}^m q_j \log q_j} \;<\; \frac{1}{2 \log y} \;\longrightarrow\; 0 \qquad \left(\text{当 } q_j \asymp y^C \text{ 时为 } O\!\left(\frac{1}{y^{C-1}\log y}\right) \to 0\right)! \qquad (\text{3.3})
       ```

---

## 4. 终极物理与算术诊断：所有跨尺度高度测试的共同症结与真正出路

综合第 03、06、08、11、12 与本第 15 卷的严苛定量审计，我们现在可以从最高维视角看清“为什么无论单窗口、跨多周期星型图还是前缀积 Padé，只要把伯努利数 $`B_{2n}`$ 当作特征 0 全局大整数去比拼阿基米德高度 $`\log|B_{2n}| \sim 2n\log(2n)`$，就必然被分散单次命中模型 $`V_n`$ 挡住”的根本原因：

1. **大下标阿基米德体积的归宿（巨型素因子黑洞）**：
   当粘合指标推大到 $`2n \approx Q \gg y`$ 时，$`\log|\mathrm{num}(B_{2n})| \sim Q \log Q`$ 的算术质量中，属于目标区间 $`p \le y`$ 的份额**在真实伯努利数和在反例 $`V_n`$ 中都是完全一样的 $`\sim 2\bar{i}\log y`$**；其余 $`Q\log Q - O(\log y)`$（占比 $`99.999\%`$ 以上）的算术质量全部由 $`> y`$ 的高尺度素因子承载！因此，除非你的有理核在**特征 0**中具有像平滑伯努利 Hankel 行列式 $`\widetilde{\Delta}_N`$ 或 Seki–Bachmann 有限多重对数行列式那样的**微分方程/正交多项式超阶乘自相消（把 $`Q\log Q`$ 的巨型分子在特征 0 代数恒等约消为仅含小素数的有理数！）**，否则任何保留了 $`|B_{2n}| \sim (2n)!`$ 原始体积的行列式或线性型，都会在 $`Q`$ 增大时被 $`(p+q)\log(p+q)`$ 瞬间吞没！
2. **两条互不冲突的终极破局准则（缺一不可的交集）**：
   - **准则 A（特征 0 体积自毁核）**：构造的全局有理量**绝对不能**裸露未对消的高指标 $`B_{q-1}`$ 或 $`W_{\mathrm{Miki}}(p, q)`$，必须在特征 0 中满足高维积分表示（如二维/三维单纯形超几何核，见第 11 卷结论），使阿基米德高度从阶乘级 $`n \log n`$ 压回**线性级 $`O(n)`$**，同时避免一维多通道外积的模 $`p`$ 秩倍增；
   - **准则 B（纯有限域/分圆群环内的零高度代数矛盾）**：或者**彻底抛弃特征 0 阿基米德高度不等式**，直接在固定素数 $`p`$（或满足特定分圆阶耦合的素数族）的局部环 $`\mathbb{Z}/p^k\mathbb{Z}`$ 与本卷及第 12 卷建立的非线性循环卷积–Fermat 商二次对偶系统
     ```math
     \begin{cases}
     \sum_{j=1}^{m_p-1} b_j a^{-2j} \equiv q_p(a) + \frac{1}{2a} + w_p - 1 \pmod p, \\[4pt]
     2\delta_k \equiv (b *_{\mathrm{cyc}} b)_k + 2(1 - w_p)b_k - \frac{1}{4}\delta_{k,1} \pmod p, \\[4pt]
     2\sum_{k=1}^{m_p-1}\delta_k a^{-2k} \equiv q_p(a)q_p(p-a) - c_0(p) \pmod p
     \end{cases}
     ```
     与分圆单位 / Stickelberger 理想在 `ERH` 增长阶下的局部范数相容性结合，从代数结构（而非 $`|B_{2n}|`$ 大小）上进一步压缩高阶轨道不规则度。
