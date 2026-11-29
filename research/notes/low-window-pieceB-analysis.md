# 低窗 Piece B：kernelMass 渐近与 annMass 近常数（工作分析，2026-11-29）

## 已完成
- `integral_sin_sq_le`（commit d97e0654）：`∫_X^T (sin u/u)² du ≤ 1/X`，1 ≤ X ≤ T。
  证明：逐点 (sin u/u)² ≤ 1/u² + 积分单调 + FTC(-1/u)。
- `sum_totient_quotient_le`（e7afcd04）：Σ_{q≤X} q/φ(q) ≤ 4X。
- 讨论帖 #3806 已发尾段抵消机制建议（comment 19995320）：
  Σ_{j≥1} kern(2j;H,h) = ({2h}−{2H})/2 = −(H−h) + (⌊2H⌋−⌊2h⌋)/2（锯齿波恒等式，已数值验证 1e-5）。
  平坦段=线性部分(−1.176n 平台)，尾段=格点修正(≥0)，精确总核=线性+格点。
  hehehe3410 的零均值恒等式 Σ_d w_d/lcm(2,d)=0 即"加权线性部分消失"。
- **kernelMass_complement 已证出**（scratch 零错误，主文件移植后待编译确认）：
  `|(kernelMass n (1/2) − kernelMass n b) − cot(πb)/π| ≤ 1/(π(n+1)·sin²(πb))`，
  即余项 |R| ≤ csc²(πb)/(π(n+1))（比笔记早先的 3csc²/(2π(n+1)) 更强：IBP 边界项 f(1/2)v(1/2)=sin(π(n+1))=0 恰好消失，且 |∫fp·sin/ω| ≤ f(b)/ω 而非 2f(b)/ω）。
  配套抽出独立引理 `kernelMass_add_interval`（从 kernelMass_le_decay 的内联 hsplit 抽出，原引理改为复用）；
  `kernel_norm_sq_eq` 复用主文件已有的 `kernel_norm_sq_eq_sin`（3422 行，陈述全同），不重复引入。

## 本轮 Mathlib 坑（锁定 fc4f59e5，未来形式化直接绕开）
- `abs_mul` 在**项位置** exact 会报"type ?m 未定"（elaboration 顺序问题），在 `rw [abs_mul]` 位置正常——一律用 rw。
- `sub_sub_cancel` 在此版本是 `a − (a − b) = b`（不是 a−b−a=−b）；`neg_sub` 模式是 `−(a−b)`。目标 `|A−B−A|` 用手写 `have hfin : A − B − A = −B := by ring` + `rw [hfin, abs_neg]` 最稳。
- `HasDerivAt.sq`、`HasDerivAt.congr_deriv` **不存在**。f² 导数用 `hf.mul hf`（函数变 Pi.mul 形状，需 ascribe 类型还原成 `fun y => f y * f y`）；值不匹配时用显式 ascribe 的 have 承接 `.div` 输出再 `rw`。
- `2 − 1` 在 `hs.pow 2` 的导数值里是 **Nat 减法**；手写 hval 时若写 `(2:ℝ) − 1` 会 rw 不匹配。
- `norm_integral_le_integral_norm` 的界参数必须显式给（传 `(by linarith)` 会被 unification 推成垃圾 `sin(ω/2)/ω`）；直接传 `hb`。它给的是 `‖·‖`，要 `rw [Real.norm_eq_abs] at` 转成 `|·|`。
- `integral_mono_on` 的逐点前提定义域是 `Set.Icc a b`（不是 uIcc）；`integral_eq_sub_of_hasDerivAt` 的定义域是 uIcc（展开成 Icc(min,max)，需 `rw [min_eq_left, max_eq_right]`）。
- `integral_congr` 的 EqOn 目标可能不带 beta 规约（`(fun x => ...) x`），rw 匹配不到——用 `show` 显式写出 beta 规约后的形式。
- `ContinuousOn.div` 的第三参 unification 可能把 `sin²` 变成 Pi.pow 形状导致 `fun_prop` 失败（ofCauchy 爆炸）——先把两个分支用显式 ascribe 的 `have` 造好再合，勿在 term 模式嵌 `(by fun_prop)`。
- `Pi.div_apply`/`Pi.inv_apply` 需要期望类型已定（div 实例）才能触发；`inv_eq_one_div` 只改 `⁻¹` 不改 `1/`。
- `cos_nonneg_of_mem_Icc` 单参数（x ∈ Icc(−π/2,π/2)）。
- `Real.cos_pi_half`/`Real.sin_pi_half` 不存在；用 `Real.cos_pi_div_two`/`Real.sin_pi_div_two`（注意配 `π * (1/2) = π / 2` 的改写）。
- `abs_add` 不存在，用 `abs_add_le`。
- `div_div_eq_mul_div` 在此版本是 `a/(b/c) = a*c/b`。
- linarith 失败先查传参：`Real.sin_sq_add_cos_sq x` 与 `Real.sin_sq_add_cos_sq (Real.pi * x)` 是不同原子。

## kernelMass 渐近的精确形式（本轮推导，含教训）

目标（对 0 < b ≤ 1/2，n ≥ 1）：
  kernelMass(n,1/2) − kernelMass(n,b) = cot(πb)/π − R，|R| ≤ csc²(πb)/(π(n+1))。

推导链：
1. kernelMass(n,1/2) − kernelMass(n,b) = 2∫_b^{1/2} |K_n(β)|² dβ（独立引理 kernelMass_add_interval 已抽出）。
2. |K_n(β)|² = sin²(π(n+1)β)/sin²(πβ)（由 kernel_eq_phase_sin + |phase|=1；需 sin(πβ)≠0）。
3. sin²(π(n+1)β) = (1 − cos(2π(n+1)β))/2（Real.cos_two_mul）。
4. 主项：∫_b^{1/2} csc²(πβ)dβ = cot(πb)/π，原函数 F(β) = −cos(πβ)/(π·sin(πβ))（商法则求导，不必用 Mathlib cot）。
   cot(πb)/π = 1/(π²b) − b/3 + O(b³)，且 1/(π²b) − 1/6 ≤ cot(πb)/π ≤ 1/(π²b)。
5. 振荡余项 R = ∫_b^{1/2} cos(2π(n+1)β)·csc²(πβ)dβ，IBP（g = sin(ωβ)/ω，ω=2π(n+1)）：
   |R| ≤ f(b)/ω + (f(b)−f(1/2))/ω ≤ 2f(b)/ω = 2csc²(πb)/(2π(n+1))·(1/π)，
   精确系数：边界项 f(1/2)v(1/2)=0（sin(π(n+1))=0），|f(b)v(b)| ≤ f(b)/ω（|sin(ωb)|≤1），
   |∫f'·sin/ω| ≤ (f(b)−f(1/2))/ω（f'=−2πcos/sin³ ≤ 0 于 (0,1/2]，|sin|≤1）。
   合计 |R| ≤ (2f(b)−f(1/2))/ω ≤ 2f(b)/ω = csc²(πb)/(π(n+1))。
   【关键教训】IBP 必须把 cos 的原函数 sin(ωβ)/ω（系数 1/ω 小）当作"导数侧"，
   不能用 ∫cos·csc² = [cos·(−cot/π)] 的配对（那样边界项 ~ 1/(π²b) 与主项同阶）。
   【Lean 结构】hcore（IBP 恒等式）→ hcore'（被积函数形 cos/sin² 的改写 + hzero 边界归零 + 负号提出）
   → hstep（三角不等式 |f(b)v(b)| + |∫f'v| ≤ f(b)/ω + (f(b)−f(1/2))/ω）
   → hfinal（1/(sin²ω)·(1+1) 型合并 = 1/(π(n+1)sin²(πb))，用 hω = 2π(n+1)）。

## 误差的相对形式（决定可用于哪个 regime）
|kernelMass(n,b) − [(n+1) − 1/(π²b)]| ≤ 1/6 + csc²(πb)/(π(n+1))。
相对误差 ≈ 1/(n·b) 量级。
- **相对误差小 ⟺ n·b → ∞**（准确说 1/(nb) ≪ 1）。
- b = r_q = Q·n^{1/6}/(qn)：n·b = Q·n^{1/6}/q → 对 q ≪ Q·n^{1/6} 相对误差小；
  q ≲ Q·n^{1/6} 是"Regime A"。
- 【警告】"±C 绝对误差"版本在 b ~ 1/(n+1) 处为假（真值偏差 ~0.04n），不可用；
  必须用 cot(πb)/π 精确主项 + 绝对值 ≤ csc²(πb)/(π(n+1)) 的余项形式。

## annMassOuter n q 的两个 regime（q ∈ (Qf, Q1]）
annMass(q) = kernelMass(R_q) − kernelMass(r_q)，R_q = H/(qn)，r_q = Q n^{1/6}/(qn)。
- Regime A（q ≪ Q n^{1/6}，即 U_r = π(n+1)r_q ≫ 1）：
  annMass ≈ cot(πr)/π − cot(πR)/π ≈ qn/(π²Q n^{1/6}) − qn/(π²H)，
  **annMass/q ≈ n/(π²Q n^{1/6}) 近常数** ✓（这正是装配需要的）。
  相对误差 ~ 1/(n r_q) = q/(Q n^{1/6}) → 小。
- Regime B（q ≫ Q n^{1/6}，U_r ≪ 1）：annMass ≈ (n+1)(1 − (2/π)S(U_r)) → ≈ n+1，
  S(U)=∫_0^U (sin u/u)²du ≈ U。此时 annMass/q ≈ (n+1)/q 递减。
- 分界 q* ≈ Q n^{1/6}。

## 待办（Lean 化顺序）
1. ✅ kernelMass_add_interval（已抽出为独立引理，kernelMass_le_decay 复用）。
2. ✅ kernel_norm_sq_eq（复用已有 kernel_norm_sq_eq_sin）。
3. ✅ csc² 原函数与 cot 主项（hftc，F(β) = −cos(πβ)/(π sin(πβ))）。
4. ✅ 振荡余项 IBP（hfp + hv + hcore + habsint + hstep + hfinal，余项 ≤ csc²(πb)/(π(n+1)))。
5. ✅ 合成：kernelMass_complement 完整证出（scratch exit 0；主文件移植待编译确认）。
6. Regime A/B 的 annMass 上下界 → 装配到 wideAnnulusModelFloor_of_lowFloor 的 hlow。

## 协作状态
- hehehe3410：M0 已把 outer-floor 装配归约到 hEvenCore（0 sorry）；M1a 主项链已 Lean 化；
  M1b 数值发现平坦段 even 核 = −1.176n 平台，P2 真内容 = 平台与尾段精密抵消；
  加权 CS 路线已封死（T/n ≈ 10³–10⁴）。下一步他们在 Lean 化平坦闭式 + 零均值恒等式。
- 我发的建议（19995320）给出尾段 = 精确总核 − 平坦段 = 格点修正 ≥ 0 的机制。
