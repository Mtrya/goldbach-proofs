# 低窗 hlow 的绝对值障碍分析（2026-11-29）

## 设定

`wideAnnulusModelFloor_of_lowFloor`（WideRemainderOuterFloor.lean，HighWindow section 末尾）
把 `WideAnnulusModelFloor n e` 归约到前提 **hlow**：

```
∀ A, Qf n < A → A ≤ Q1f n →
  goldbachConv n n * (annInt 0 (remainderRegion n \ innerRegion n)).re − (e/7)*n
    ≤ ∑ q ∈ Finset.Ioc (Qf n) A, modelCoeff n q * annMassOuter n q
```

由于 `goldbachConv·annInt ≥ 0`（Gμ(B) = o(n) ≥ 0），充分条件是

  |Σ_{Q<q≤A} modelCoeff n q · annMassOuter n q| ≤ (e/7)·n。

## 已落地的两个组件（commit 019ec9e5）

* **H1** `annMassOuter_le_decay`：annMassOuter n q ≤ q·n^{5/6}/(2Q)。
* **H2** `modelCoeff_abs_le`：|modelCoeff n q| ≤ φ((q,n))/φ(q)²。
  （对 squarefree q 取等：modelCoeff = μ(q/(q,n))·φ((q,n))/φ(q)²，符号 = μ(q/(q,n))。）

## 绝对值路线的失败模式

合并 H1+H2，按 g=(q,n) 分层（q = gm，(m,n/g)=1，φ(q) ≥ φ(g)φ(m)）：

  |RHS| ≤ (n^{5/6}/(2Q)) · Σ_{g|n, g≤A} (g/φ(g)) · T(A/g)，
  T(Y) := Σ_{m≤Y} m/φ(m)² = O(log Y)（真常数 M = Π_p(1+2/(p(p-1))+1/(p(p-1)²)) ≈ 3.96）。

**失败案例 A（粗糙界）**：若用 Σ_{g|n} g/φ(g) ≤ 3^{ω(n)}，则对 primorial 型 n
（ω(n) ≈ ln n/ln ln n），3^{ω(n)} = e^{1.1 ln n/ln ln n} 增长快于任何 polylog，
而预算只有 n^{1/6}·Q/n^{5/6} 的余量 —— 粗界在 n ≳ e^{1000} 的 primorial 处爆掉。

**失败案例 B（边界，最要害）**：n = 2^29·3·5···29（ω=10，n ≈ 1.74·10^18，**注意其实 < 2^63 = 9.22·10^18**）。
A = n^{1/3} ≈ 1.20·10^6，Q = (log₂n)² ≈ 3672，n^{1/6} ≈ 1147。
所需不等式（M·(1+lnA) 提出后）：M · Σ_{g|n,g≤A} (g/φ(g))·ln(A/g) ≲ (2e/7)·Q·n^{1/6} ≈ 3.13·10^6。

【2026-11-29 更正】此前我用 squarefree 恒等式 Π(2p−1)/(p−1) ≈ 2824 估 Σ_{g|n}g/φ(g)，**错了**：
n 含 2^29，非 squarefree。正确公式（见 sum_div_totient_eq_prod_general）：
Σ_{g|n} g/φ(g) = Π_{p^a‖n}(1 + a·p/(p−1))，2^29 因子给 1+29·2 = 59（不是 3），
故 **Σ_{g|n}g/φ(g) = 59·Π_{p=3}^{29}(2p−1)/(p−1) ≈ 55536**（比 squarefree 值大 20 倍）。

因此：
- **不截断**（把 ln(A/g) 换成 ln A，对全体 g|n 求和）：55536·36·(1+ln A) ≈ 3.0·10^7 > 预算 3.13·10^6，
  **超 ~10 倍，失败**。即使 M ≤ 36 也救不了 —— 截断是本质的。
- **带 g≤A 截断 + M=36**：Σ_{g|n,g≤A}(g/φ(g))·36(1+ln(A/g)) ≈ 1.22·10^6 < 3.13·10^6，
  **通过（比值 0.39）**。
- 真值（T 用常数 ≈4.4）：≈ 1.54·10^5，比值 0.049。

ω=40（n = primorial(137) ≈ 3.2·10^46）时，用 Σ_{g|n}g/φ(g) 全体（≈1.5·10^12）也会爆 3.4×；
必须用 **g ≤ A 截断**（大除子的 T(A/g) = 0，因为 m ≥ 1 要求 A/g ≥ 1）——
primorial 的 ≤ n^{1/3} 除子只有 ~2^14 个，真值立刻降 6 个数量级。

## 结论

hlow 的绝对值证明要同时用到两个机制，缺一不可：
1. **幂次机制**：n 含高素数幂时 n^{1/6} 指数式大（如 n = 210^k，n^{1/6} = e^{0.89k}），
   压得住 3^{ω} 与 polylog；
2. **本原基机制**：n 是多素数之积时，必须用 g ≤ A = n^{1/3} 截断
   （等价于除子的子集和结构），否则 Σ_{g|n} g/φ(g) 爆炸。

一个统一的充分估计是：

  **Σ_{g|n, g ≤ n^{1/3}} (g/φ(g))·ln(n^{1/3}/g) ≤ C·n^{1/6}·(ln n)^K**（显式 C, K）。

在边界案例（ω=10 最小 n、ω=40 primorial、210^k）上数值都成立且裕量充足，
但初等证明需要控制「小除子的加权计数」——本质是子集和问题，没有现成的 Mathlib 工具。
另一条路是放弃绝对值、利用 μ(q/(q,n)) 的符号相消（与 P2/siegel-band 同深）。

## 数学上待形式化的两个中间引理（无论走哪条路都有用）

* T(Y) = Σ_{m≤Y} m/φ(m)² ≤ M·(1+ln Y)，M ≤ 185（双除数交换；
  若要 M ≤ 6 需 Σ_p 1/((p−1)√p) ≤ 1.9 的素数和估计）。
* Σ_{g|n} g/φ(g) = Π_{p∈n.primeFactors} (2p−1)/(p−1)（乘法性）。

### T 的可行证明链（M ≤ 36，已推演）

用恒等式 m/φ(m) = Σ_{d|m} μ²(d)/φ(d)（两侧乘性；p^k 处 1+1/(p−1) = p/(p−1)）：

1. m/φ(m)² = (1/m)·Σ_{d,e|m} μ²(d)μ²(e)/(φ(d)φ(e))；
2. Σ_{m≤N, k|m} 1/m = (1/k)·H(⌊N/k⌋) ≤ H(⌊N⌋)/[d,e]；
3. 1/[d,e] = (d,e)/(de) 且 (d,e) = Σ_{c|(d,e)} φ(c)（Nat.sum_totient）；
4. φ 超乘性（totient_super_multiplicative，Totient.lean:346）⇒ Σ_{c|d} μ²(d)/(φ(d)d) ≤ 4/(φ(c)c)，
   其中 Σ_l τ(l)/l² = ζ(2)² ≤ 4（1/n² ≤ 1/(n(n−1)) 伸缩级数）；
5. 余下 Σ_c 1/(φ(c)c²) ≤ Σ_c τ(c)/c³ = ζ(2)ζ(3) ≤ 9/4。
   总常数 ≤ 16·9/4 = 36。

Mathlib 现成工具（已侦察）：
- `Nat.totient_super_multiplicative`（Totient.lean:346）、
  `Nat.totient_eq_prod_factorization`（:286）、`Nat.sum_totient`（:163）
- `Nat.sum_divisors` / `Nat.sum_divisors_mul`（ArithmeticFunction/Misc.lean:253,456）——
  σ 的公式，但其证明模式 `IsMultiplicative.multiplicative_factorization` +
  `map_mul_of_coprime` 可移植到一般乘性函数的除子和
- `harmonic`（NumberTheory/Harmonic/Defs.lean:23，ℚ 值）
- `ArithmeticFunction.abs_moebius_le_one`（Moebius.lean:107）、
  `moebius_sq_eq_one_of_squarefree`、`moebius_eq_zero_of_not_squarefree`

Lean 语法陷阱（本轮踩过）：
- `(2:ℝ)^63` 是 ℕ-幂（Monoid.npow）而非 `Real.rpow`，涉及 `rpow_mul` 前需先
  `← Real.rpow_natCast`（其陈述为 `x ^ (n:ℝ) = x ^ n`）；
- `Nat.pow_pos (h : 0 < a)` 的指数是隐式参数；
- `Nat.log_pos (hb : 1 < b) (hbn : b ≤ n)` 两参均显式；
- `Nat.totient_pos` 是 iff（用 `.mpr`）；
- `Real.rpow_mul : x^(a*b) = (x^a)^b`（用 `←` 把 (x^a)^b 变 x^(a*b)）；
- docstring 之后不能直接跟 `set_option ... in`（会解析错误）。

## 顺带修复

上轮 commit 0bc6976b 的 `kernelMass_complement` 把 `set_option maxHeartbeats` 放在了
docstring 之后，导致 `lake build` 解析失败（此前 `lake env lean` 直查文件为何通过待查，
疑为当时验证的是未加 docstring 的版本）。已修复并重建 olean；
注意 `lake env lean <file>` 不会重建依赖 olean，跨文件引用前必须 `lake build`。

## 数值核验（2026-11-29，/tmp/hlow2.py、/tmp/verify_cases.py）

目标不等式（hlow 绝对值路线的充分条件）：

  Σ_{g|n, g≤n^{1/3}} (g/φ(g))·36·(1+ln(n^{1/3}/g)) ≤ (2e/7)·(log₂n)²·n^{1/6} =: B(n)

在宽 n 族上扫描（2^63 附近、primorial P#k、2^a·P#k、30^k、210^k），**全部通过**。
最坏点 n = 2^4·P#15 = 2^5·3·5···47（ln n = 43.7，ω = 15）：

| n | ln n | D_full(精确) | 截断+M=36 | B(n) | 比值 |
|---|---|---|---|---|---|
| 2^4·P#15 | 43.7 | 3.54e5 | 3.52e6 | 4.53e6 | **0.778** |
| P#16 | 44.9 | 1.95e5 | 2.12e6 | 5.83e6 | 0.364 |
| 2^8·P#18 | 58.7 | 5.02e6 | 4.29e7 | 9.81e7 | 0.437 |
| 案例 B | 42.0 | 5.55e4 | 1.22e6 | 3.13e6 | 0.390 |

用 T 的真常数（≈4.4·ln）代替 36·(1+ln) 时比值降到 0.05–0.10。
**结论：一致界为真，最坏区域是 ln n ≈ 44–60、ω ≈ 15–18。**

## 标准初等路线的定量失败（都在最坏点 2^4·P#15，目标 S/36 ≤ 1.257e5）

- 不截断（ln(A/g)→ln A，对全体 g|n 求和，用精确 D_full=3.54e5）：5.31e6，**超 42×**；
- √-权（1+ln x ≤ 2√x，Euler 积 Π_p(1+p/((p−1)(√p−1)))≈736）：1.31e6，**超 10.4×**；
- D(t) ≤ min(4t, D_full) + 积分 ⇒ S/36 ≤ D_full(2+ln(4A/D_full))：1.84e6，**超 14.6×**；
- 2^ω + Stirling/factorial 的 ω-阈值分治：只在 ln n ≳ 10^4 后闭合，中段（ln n ~ 44–60）有缺口。

真值 5.9e4（约为 D_full 的 1/6）。**要闭合需从 D_full 再压 ~6 倍**，即真正用上截断。
所有标准初等路线在最坏点差 10–42×，而真值有 ~10× 裕量。

## 已落地的精确公式

`sum_div_totient_eq_prod_general`（commit cd1251f7）：对 n ≠ 0，
Σ_{g|n} g/φ(g) = Π_{p^k‖n} (1 + k·p/(p-1))。
经 Dirichlet 卷积 totQuot * ζ 乘性 + `multiplicative_factorization` 归到素数幂。
**含素数幂时不能用 squarefree 的 (2p-1)/(p-1)**（案例 B 差 20 倍）。

## 结论（更新）

hlow 的绝对值证明同时需要两个机制，缺一不可：
1. **幂次机制**：n 含高素数幂时 n^{1/6} 指数式大，压得住 D_full 与 polylog；
2. **本原基/截断机制**：多素数时必须用 g ≤ A = n^{1/3} 截断。

统一充分估计仍是：Σ_{g|n, g≤n^{1/3}} (g/φ(g))·ln(n^{1/3}/g) ≤ C·n^{1/6}·(ln n)^K。
数值上成立且裕量充足，但初等证明需要控制「小除子加权计数」——本质是除子分布/子集和问题，
Mathlib 无现成工具。另一条路是 μ(q/(q,n)) 符号相消，但那需要 Mertens/siegel-band 型深层输入。

## 文献侦察结果（2026-11-29，子代理全库检索）

**核心负结果**：没有已发表定理给出 Σ_{g|n,g≤n^{1/3}}(g/φ(g))ln(en^{1/3}/g) ≤ C(ln n)^K n^{1/6}，
连 #{d|n : d ≤ n^{1/3}} ≪ n^{1/6}polylog 的均匀上界也没有。不要浪费时间再搜。

**Sawin 定理（MO #401034，2021，初等）**：d_k(n) := #{d|n : d < n^{1/k}}，则
τ(n) ≤ d₃(n)·(d₃(n)+5)。这是截断计数的**下界**（d₃ ≳ √τ），是障碍不是工具。
配合 τ(n) ≤ 2^{1.5379 ln n/ln ln n}（Nicolas–Robin）得 d₃(n) ≥ n^{0.269/ln ln n} ≪ n^{1/6}，
即我的 n^{1/6} 预算与这个必达下界相容（未被否定）。

**熵尺度**：squarefree 除子 = 素数子集积。子集和 ≤ t·总和 的子集数最大 ≈ 2^{H(t)·k}，
H(1/3) = 0.9183。对 ω(n) ≈ 15–18 预测截断计数在数千量级 —— 与我的数值吻合，解释了裕量。
窗口 (n^{1/6}, n^{1/3}] 内除子数 ≈ 2^{0.9183ω} ≈ n^{0.6364/ln ln n} ≈ n^{1/6}·小因子，
正好是预算 n^{1/6}(ln n)² 的形状。

**关键陷阱**：朴素熵界 #{S : Σ_S w_i ≤ t·Σw_i} ≤ 2^{H(t)k} 对**不等权是假的**（极小权会撑大计数）。
所以不能直接引用子集和引理；必须用素数特有结构（q_i ≥ i+1，或最大素因子递归）。

**n^{1/6} 拆分想法及其不足**：g ≤ n^{1/6} 的部分可用线性界 Σ_{g≤X}g/φ(g) ≤ 4X（不需除子结构），
但在最坏点它占预算的 ~68%（因为线性界把所有整数都算进去，而真正除子少得多），
留给上半段 (n^{1/6}, n^{1/3}] 的空间不够。**所以两段都需要除子结构**，没有免费午餐。

**可用的初等 τ(n) 显式界**（AM–GM，Lean 友好）：De Koninck–Letendre 2020 (arXiv:1812.09950)
Thm 3.1/3.3/3.4；Nicolas–Robin 1983（τ(n) ≤ 2^{1.5379 ln2 ln n/ln ln n}，在 n=6983776800 取等）；
Ramanujan 1915。这些是全 τ 界，单独用不够（n≈2^63 时 max τ ~1e5 ≫ n^{1/6}），
但可作分治 ingredient。**均不在 Mathlib**，需自证（其证明含小情形机检，需手工重推或用更弱的手证界）。

**其他**：Letendre 2025 (arXiv:2503.12146) 短区间除子均匀界（技术来源，非常数显式）；
Ford–Green–Koukoulopoulos 2023 (Inventiones, 开放获取) 除子集中度 = 立方体子集和集中度；
Rankin 初等光滑数计数可杀「lcm 型 n」的情形。

**证明路线图（子代理综合，非文献结果）**：
1. 权转换 g/φ(g) = Σ_{d|g} μ²(d)/φ(d)，把加权和化到内层除子计数；
2. 在 n^{1/6} 处拆分，小段用线性界（但数值上不够，见上）；
3. (n^{1/6}, n^{1/3}] 内每个除子至多 2 个素数幂因子 > n^{1/6}（3 个会 > n^{1/2} > n^{1/3}），
   Sawin 式初始段剥除 + 最大素因子递归 D(X,n) = D(X,n/P) + Σ_{P^j≤X} D(X/P^j, n/P)，
   终止条件 n ≥ X³（即素因子总 log 质量 ≥ 3 ln X）；极值是 primorial 型，熵指数 H(1/3)<1 给出多项式节省；
4. 常数用显式有理/ln 形式，模仿 De Koninck–Letendre 的 AM–GM。

**难点集中在第 3 步的熵/递归论证**：文献里没有现成的，不等权问题要求素数特有结构。
这是多日级形式化工作，风险高。若只求 (ln n)^4 版本会超出预算（预算只有 (ln n)²），
故必须把熵节省做实。

## 递归恒等式与势能上界落地（2026-11-29，commit 2e28266a）

把低窗和 `S(n,X) := Σ_{k|n, k≤X} (k/φ(k))·(1+ln(X/k))` 的两个结构定理形式化进
WideRemainderOuterFloor.lean 新 section `LowWindowSum`：

1. **`lowWindowSum_prime_pow_mul`（素数幂递归）**：`p ∤ m` 时
   S(p^a·m, X) = S(m, X) + (p/(p−1))·Σ_{j<a} S(m, X/p^{j+1})。
   证明 = 除子分解 (p^a·m).divisors = image((j,k)↦p^j·k) + 单射性 + 内层换元
   （X/p^j 与 k 的窗移位 + 权乘性 lowWt(p^j·k) = lowWt(p^j)·lowWt(k)）。
   这是 hlow 任何递归/熵论证的结构核心：hlow 的界可对 Ω(n) 归纳。
2. **`lowWindowSum_le_two_sqrt`（势能上界）**：S(n,X) ≤ 2√X·Σ_{k|n}√k/φ(k)。
   逐项用 1+ln t ≤ 2√t（ln u ≤ u−1 于 u=√t）+ √(X/k) = √X/√k。
   势能 Φ(n) := Σ_{k|n}√k/φ(k) 是乘性函数，素数幂处
   Φ(p^a) = (1 + √p/(p−1))·(...级数)，最坏点 Φ(2^6·P#14) ≈ 183.8，
   而目标只允许 ~73 —— **势能路线定量差 4–5×，确认死路**；
   hlow 必须用熵/Gaussian 尾论证（见「文献侦察」节）。

附注：`Nat.totient_pos` 在本 Mathlib 中存在且为 `0 < n → 0 < φ n` 形式（iff 的 mpr 方向即此）。
`Finset.sum_le_sum_of_subset_of_nonneg` 的第二个参数形为 `∀ i ∈ t, i ∉ s → 0 ≤ f i`
（三参 lambda，`hi` 直接是外层集合成员）。

## hlow 闭合路线确定（2026-11-29 深夜，数值扫描 /tmp/sweep3.py）

### 关键转折：T 常数 36 → 8

T 链的 36 = 16·(9/4) 两处都是松的：
- 内层 `Σ_{d: c|d, sqfree} 1/(φ(d)d) = (1/(φ(c)c))·Σ_{l sqfree, (l,c)=1} 1/(φ(l)l)`，
  后者 = Π_p(1+1/(p(p-1))) = **K ≈ 1.944**（不是 ζ(2)² = 2.705）。
  **K ≤ 2**：前 11 个素数（≤31）的乘积 = 1.93189，尾部 Σ_{p>31}1/(p(p-1)) ≤ Σ_{n≥32}1/(n(n-1)) = 1/31，
  e^{1/31} ≤ 31/30（ln(31/30) ≥ 1/31，由 ln x ≤ x−1 于 30/31），1.93189·1.0328 = 1.9952 ≤ 2。
- 外层 `Σ_c 1/(φ(c)c²) = Π_p(1 + p/((p-1)(p³-1))) ≈ 1.377`（不是 ζ(2)ζ(3) = 1.977），
  前 3 个素数乘积 1.3743，尾部 ≤ e^{0.039}，**≤ 1.43 ≤ 2**。
- 故 **T(N) ≤ 8·(1+ln N)**（4·2；若用 K ≤ 1.9441 的精确版可得 5.72，但需要更多素数计算）。

Lean 关键工具：**「素数幂 primorial 的除子和 = Euler 乘积」**——对乘性 F：
Σ_{d | Π_{p≤N} p^{e_p}} F(d) = Π_{p≤N} Σ_{j≤e_p} F(p^j)。
c ≤ N 的除子关系用 M_N = Π_{p≤N} p^{⌊log_p N⌋}（c 的每个素因子幂次 ≤ log_p N）。
K 的平方自由版与外层的非平方自由版都用它。

### √-势能在大幅长处失效，必须用 α=1/4

√-势能路线需要 Φ(n) ≤ (e/(7M))·Q，但 Φ(n) ≈ e^{2√L/ln L} 无界增长，
L ≳ 3000 后 blow up——**√-势能只对 L ≲ 3000 成立，不能证全范围 n ≥ 2^63**。
α=1/4 势能（已证，commit c4cdd3d0）带 n^{1/12} 因子：需要
G(n) := Σ_{k|n} k^{3/4}/φ(k) ≤ 0.0455·L²·n^{1/12}（真值），provable 目标（T=8, n=2^63）：
**G(n)/n^{1/12} ≤ 203.9 一致常数**。

### G-常数的有穷验证（逐素数极大值）

f_p(a) := G(p^a)/p^{a/12}。p ≥ 59 时 f_p(a) ≤ 1（a=1 处 1+p^{3/4}/(p−1) < p^{1/12}，
且逐 a 递减：G(p^{a+1})/G(p^a) ≤ 1.14 < p^{1/12}）。p ≤ 53 的极大值：
M_2=5.625(a=8) M_3=2.887(4) M_5=2.026(3) M_7=1.533(2) M_11=1.3145 M_13=1.2678
M_17=1.2029 M_19=1.1776 M_23=1.1375 M_29=1.0943 M_31=1.0800 M_37=1.0480
M_41=1.0302 M_43=1.0219 M_47=1.0083 M_53=1.0082(a=2)
全积 ≈ 179.5；保守放大约到 ~190 仍 ≤ 203.9（n=2^63 处裕量 ~7.5%，随 L 增大迅速变宽）。
f_p(a) 的显式检查用 G_∞(p)/p^{a/12} 截断：a 足够大时自动 ≤ M_p，
只需逐一检查 a ∈ [1, a_cut(p)]（合计 ~42 项，可脚本生成 norm_num 验证）。

### 数值扫描结论（exact G 与 exact S1）

链：S1 ≤ (4/e^{3/4})·A^{1/4}·G(n)，预算 (2e/(7M))·Q·n^{1/6}（M=9 或 8）。
- bd14/b9 最大 **0.479**（2^5·P#15，L=44.43）；bd14/b15 最大 0.799。
- 真值 S1/b9 最大 **0.196**（同一最坏点）；P#16: 0.093；2^8·P#18: 0.111。
- 素数幂族（210^k, 30^k, 3^k, 6^k, 12^k, 2^63, 10^30）全部 ≤ 0.03，极宽。
- 结论：**hlow 在 n ≥ 2^63 上以 ~2×（界）/5×（真值）裕量成立**，最坏区域 L ≈ 44–50。

### 剩余形式化清单（Route B）

1. Euler 乘积引理（primorial 除子和 = 局部和之积）——K 与外层共用。
2. K ≤ 2、外层 ≤ 2 → `tb_sum_totient_sq_le` 的常数 36 改 8（新定理，保留旧版）。
3. G-表：~42 项 norm_num 检查（脚本生成）+ p ≥ 59 的一致引理 → G(n) ≤ 203.9·n^{1/12}（n ≥ 2^63）。
4. 分层引理：Σ_{q∈Ioc Q A}|modelCoeff|·annMass ≤ (n^{5/6}/(2Q))·Σ_{g|n,g≤A}(g/φ(g))·T(A/g)
   （q = g·m 分解，φ(gm) ≥ φ(g)φ(m)，丢掉 q > Q 约束）。
5. hlow 装配：分层 + T ≤ 8 + lowWindowSum_le_quarter_pow + G-表 ⟹ hlow。


## 对角项障碍与 hlow 的渐近闭合（2026-11-30 凌晨）

### 诊断：固定 n=2^63 处 hlow 为假（对角项主导）

hlow 要求
`G(n)·μ(B) − (e/7)n ≤ Σ_{q∈Ioc(Qf,A)} modelCoeff·annMass`，
其中对角项 `G(n)·μ(B)`，`G(n) := goldbachConv n n = Σ_{i≤n} GW(i)GW(n−i)`。

- `G(n) ≈ 𝔖(n)·n`（经典奇异级数和；n=2^63 时 𝔖≈2C₂≈1.32）。
- `μ(B) ≈ Σ_{q≤Q1}(q+1)·2H/(qn) ≈ 2H·Q1/n = 512·Q1²·Qf/n = 512·ln²n/n^{1/3}`。
  n=2^63：Q1=2^21≈2.1e6，Qf=63²=3969，H=256·Q1·Qf≈2.1e12，
  μ(B)≈0.96 —— **宽弧区域在 2^63 处几乎覆盖全区间**。
- 于是对角项/n ≈ 1.32·0.96 ≈ 1.27，减去 e/7≈0.39 后 ≈ 0.88，
  而模型和上界/n ≤ 2000/Qf ≈ 0.50。0.88 > 0.50，**hlow@2^63 为假**。
- 数值上 G(n)·μ(B) ≈ n·𝔖(n)·0.59（0.96·1.32/2.16 折算），任何固定截断常数都压不住。

**结论**：Route B 第 5 步（固定 n 装配）在 2^63 处不可行；冻结任务系改取
**∃N 渐近式** `wideAnnulusModelFloor_asymptotic : 0 < e → ∃ N, ∀ n ≥ N, WideAnnulusModelFloor n e`。
渐近上 μ(B) = O(ln²n/n^{1/3}) → 0、模型和 = O(n/Qf) = O(n/ln²n) → 0，
两者都压得过对角项 O(n·𝔖(n)·μ(B)) = o(n)。

### 本轮渐近闭合的常数链（已形式化）

1. **模型和**（`modelAbs_le_const`，block1，已入主文件）：
   `Σ_{q∈Ioc(Qf n) A} |modelCoeff n q|·annMassOuter n q ≤ 2000·n/Qf n`（n≥2^63, A≤Q1f）。
   链条：`annMassOuter_le_decay`（annMass ≤ 4n^{1/6}/q²）+ `modelCoeff_abs_le`（≤ n^{2/3}/φ(q)）
   ⟹ 项界 4n^{5/6}/(φ(q)q²)；按 g=gcd(q,n) 分层（`layering_core`，q=g·m、φ 超乘性、
   Σ_{c}1/(φ(c)c²)≤2、Σ_{l sqfree}1/(φ(l)l)≤2 ⟹ T ≤ 8(1+ln(A/g))）
   ⟹ 总和 ≤ 8·(n^{5/6}/Q)·Σ_{g|n,g≤A} (g/φ(g))·(1+ln(A/g))
   ≤ 8·(n^{5/6}/Q)·(1/4)·A^{1/4}·G(n)（`lowWindowSum_le_quarter_pow`）
   ≤ 8·(n^{5/6}/Q)·(1/4)·n^{1/12}·(2039/5)·n^{1/12}（`goldG_bound`，p≤47 表 + p≥53 一致界）
   = 8·(2039/20)·n/Q ≤ 1631.2·n/Q ≤ 2000·n/Q（Q=Qf≥1，4/e^{3/4}≤2）。
2. **对角项**（`diag_annInt_le`，block2）：
   `G(n)·(annInt 0 B).re ≤ 1.1e10·n^{5/6}`（n≥2^63）。链条：
   G(n) ≤ (n+1)ln²n（GW ≤ ln n）；`(annInt 0 B).re = μ(B∩(0,1])`（`annInt_zero_re_eq`）
   ≤ μ(B) ≤ μ(wideArcs) ≤ Q1·4H/n = 1024·Q1²·Qf/n ≤ 16384·ln²n/n^{1/3}
   （Q1 ≤ n^{1/3}，Qf ≤ 16ln²n 由 log₂(n+2) ≤ 4ln n、ln⁴n ≤ 331776·n^{1/6}）
   ⟹ 对角项 ≤ 2n·ln²n·16384·ln²n/n^{1/3} = 32768·ln⁴n·n^{2/3}
   ≤ 32768·331776·n^{5/6} = 1.087e10·n^{5/6} ≤ 1.1e10·n^{5/6}。
3. **装配**（`wideAnnulusModelFloor_asymptotic`，block2）：取
   `K = 1200 + 40·⌈1/e⌉`、`N = 2^K`，则对一切 n ≥ N：
   (a) K² ≥ 28000/e ⟹ Qf(n) ≥ 28000/e ⟹ 2000n/Qf ≤ (e/14)n；
   (b) 38 + log₂(1/e) ≤ K/6 ⟹ 2^{K/6} ≥ 2^38·(1/e) ≥ 1.54e11/e ⟹ n^{1/6} ≥ 1.54e11/e
   ⟹ 1.1e10·n^{5/6} ≤ (e/14)n。
   两半相加恰好吃掉 (e/7)n，故 hlow 对每个截断 A∈(Qf, Q1] 成立，
   经 `wideAnnulusModelFloor_of_lowFloor` 得 `WideAnnulusModelFloor n e`。

### 形式化状态

- block1（key_frac / layering_core / modelAbs_le_layered / divisorsT_le_lowWindowSum /
  modelAbs_le_const）已并入 `Conjectures/Goldbach/WideRemainderOuterFloor.lean` 并通过编译。
- block2（div_le_iff_of_pos / log_two_gt_half / GW_le_log_of_le / goldbachConv_self_le /
  annInt_zero_re_eq / annInt_zero_re_le / volume_wideArcs_le / diag_annInt_le /
  wideAnnulusModelFloor_asymptotic）已并入并编译通过。
- Route B 清单第 1–4 项完成（Euler 乘积/常数 8/分层/G-上界，均并入 block1）；
  第 5 项按上述改为渐近式并完成。
- **未关闭**：冻结任务本身（even_part_bound 仍依赖 WideAnnulusP2 深输入开放命题）。
  本轮把 WideAnnulusModelFloor 从条件命题变为无条件渐近定理，
  冻结任务系此后只差 P2 一类深输入。
