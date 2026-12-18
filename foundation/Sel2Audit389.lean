/-
# Sel₂(389a1) 证书的整数算术部分（kernel 内可查）

`certs/SEL2-389.json` v0.3 的结论 `#Sel₂(389a1) = 4` **不是** Lean 能内部化的东西
（`SelPOrder` 是不透明公理函数；`dim Sel₂ ≤ 2` 需要 2-下降的群结构 + 局部条件；
`rank ≤ dim Sel₂` 需要 Kummer 单射 + profinite Galois 上同调——Mathlib 里都没有）。

能搬进来的那一半是**纯整数算术**，本文件搬的就是这一半：

1. 两条 PARI 返回的四次型，其不变量 `I = 12ae − 3bd + c²`、`J = 72ace + 9bcd − 27ad² − 27b²e − 2c³`
   都等于 `(112, −1712)`；
2. 其 Jacobian `y² = x³ − 27I x − 27J = x³ − 3024x + 46224` 满足
   `c₄ = 1296·I = 6⁴ · 112`、`c₆ = 23328·J = 6⁶ · (−856)`，
   而 `(c₄, c₆) = (112, −856)` 正是 `E389` 的不变量——**两条四次型确实是这条曲线的 2-cover**；
3. 局部见证的整数部分：`R(0) = 1`（在 2 与 389 处是单位、ℤ_p 点）、`R(−40) = 2812481 > 0`（实点）。

第 3 条只把"见证数"钉死；"见证成立 ⟹ 处处局部可解"这一步用到了 Hensel 与好约化扩张，
仍然在 kernel 之外（与 `certs/SEL2-389.json` 的 `route_D_locality` 对应）。
-/

import Mathlib.Tactic

namespace BSD.Sel2Audit389

/-- 二元四次型 `a x⁴ + b x³ + c x² + d x + e` 的第一不变量。 -/
def I (a b c d e : ℤ) : ℤ := (12 : ℤ) * a * e - (3 : ℤ) * b * d + c ^ (2 : ℕ)

/-- 第二不变量。 -/
def J (a b c d e : ℤ) : ℤ :=
  (72 : ℤ) * a * c * e + (9 : ℤ) * b * c * d - (27 : ℤ) * a * d ^ (2 : ℕ)
    - (27 : ℤ) * b ^ (2 : ℕ) * e - (2 : ℤ) * c ^ (3 : ℕ)

/-- 四次型在整数点的取值。 -/
def R (a b c d e x : ℤ) : ℤ :=
  a * x ^ (4 : ℕ) + b * x ^ (3 : ℕ) + c * x ^ (2 : ℕ) + d * x + e

/-- E389 的 `c₄`：`b₂ = 4`、`b₄ = −4`，`c₄ = b₂² − 24b₄ = 112`。 -/
theorem c4_389 : (4 : ℤ) ^ 2 - (24 : ℤ) * (-4 : ℤ) = 112 := by norm_num

/-- E389 的 `c₆`：`b₂ = 4`、`b₄ = −4`、`b₆ = 1`，`c₆ = −b₂³ + 36b₂b₄ − 216b₆ = −856`。 -/
theorem c6_389 : -((4 : ℤ) ^ 3) + (36 : ℤ) * 4 * (-4 : ℤ) - (216 : ℤ) * 1 = -856 := by norm_num

/-! ## 一、C₁ = `x⁴ − 4x³ − 2x² + 8x + 1` -/

theorem C1_I : I 1 (-4) (-2) 8 1 = 112 := by norm_num [I]

theorem C1_J : J 1 (-4) (-2) 8 1 = -1712 := by norm_num [J]

/-- Jacobian 的 `c₄ = 1296·I = 6⁴·112`（与 `E389` 的 `c₄` 只差 `6⁴`）。 -/
theorem C1_jac_c4 : 1296 * I 1 (-4) (-2) 8 1 = 6 ^ 4 * 112 := by norm_num [I]

/-- Jacobian 的 `c₆ = 23328·J = 6⁶·(−856)`。 -/
theorem C1_jac_c6 : 23328 * J 1 (-4) (-2) 8 1 = 6 ^ 6 * (-856) := by norm_num [J]

theorem C1_R0 : R 1 (-4) (-2) 8 1 0 = 1 := by norm_num [R]

theorem C1_R_neg40 : R 1 (-4) (-2) 8 1 (-40) = 2812481 := by norm_num [R]

theorem C1_R_neg40_pos : 0 < R 1 (-4) (-2) 8 1 (-40) := by rw [C1_R_neg40]; norm_num

/-- `R(0) = 1 ≡ 1 (mod 8)`：`ℚ₂` 处单位是平方。 -/
theorem C1_R0_mod8 : R 1 (-4) (-2) 8 1 0 % 8 = 1 := by rw [C1_R0]; norm_num

/-! ## 二、C₂ = `x⁴ − 4x³ + 10x² + 1` -/

theorem C2_I : I 1 (-4) 10 0 1 = 112 := by norm_num [I]

theorem C2_J : J 1 (-4) 10 0 1 = -1712 := by norm_num [J]

theorem C2_jac_c4 : 1296 * I 1 (-4) 10 0 1 = 6 ^ 4 * 112 := by norm_num [I]

theorem C2_jac_c6 : 23328 * J 1 (-4) 10 0 1 = 6 ^ 6 * (-856) := by norm_num [J]

theorem C2_R0 : R 1 (-4) 10 0 1 0 = 1 := by norm_num [R]

theorem C2_R_neg40 : R 1 (-4) 10 0 1 (-40) = 2832001 := by norm_num [R]

theorem C2_R_neg40_pos : 0 < R 1 (-4) 10 0 1 (-40) := by rw [C2_R_neg40]; norm_num

theorem C2_R0_mod8 : R 1 (-4) 10 0 1 0 % 8 = 1 := by rw [C2_R0]; norm_num

/-! ## 三、两条四次型的不变量一致 ⟹ 同一个 Sel₂ 元素空间的两条基 -/

/-- 两条 cover 的不变量完全一致（`(I, J) = (112, −1712)`）。 -/
theorem same_invariants :
    I 1 (-4) (-2) 8 1 = I 1 (-4) 10 0 1 ∧ J 1 (-4) (-2) 8 1 = J 1 (-4) 10 0 1 :=
  ⟨by rw [C1_I, C2_I], by rw [C1_J, C2_J]⟩

/-- 2 条基 ⟹ `2² = 4` 个 Sel₂ 元素（`F₂`-向量空间的算术部分）。 -/
theorem sel2_card_of_basis : (2 : ℕ) ^ 2 = 4 := by norm_num

/-! ## 四、局部可解性的可检查形式：两个整点吞掉全部"特征表"

原计划是给 `p = 2` 与 `p = 389` 各做一张"特征表"（mod 8 的平方单位判据、
`389` 处的 Legendre 符号、以及无穷位的正性）。实际核账后发现：**两张表都不需要**，
因为两条 cover 都有**整点** `(0, 1)`：

  `1² = R(0) = 1`（`C₁` 与 `C₂` 都是），

一个整点就是**每个** `ℚ_p` 与 `ℝ` 上的点（不需要 Hensel，也不需要好约化扩张）。
所以 §一/§二 里那些 `% 8 = 1`、`R(−40) > 0` 的散点见证，被下面两条恒等式一次性替代。

下面的 `covers` 表把 PARI 返回的两条四次型收进一个可计算的 `List`，
并用一条 `∀ q ∈ covers, …` 的定理把"不变量相符 + 有整点"钉死。 -/

/-- 一条 2-cover 的系数表：`a x⁴ + b x³ + c x² + d x + e`。 -/
def covers : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(1, -4, -2, 8, 1), (1, -4, 10, 0, 1)]

/-- 表长 2（PARI `ell2cover` 的基大小）。 -/
theorem covers_length : covers.length = 2 := rfl

/-- `C₁` 的整点 `(0, 1)`：`1² = R(0) = 1`。 -/
theorem C1_integral_point : (1 : ℤ) ^ 2 = R 1 (-4) (-2) 8 1 0 := by norm_num [R]

/-- `C₂` 的整点 `(0, 1)`。 -/
theorem C2_integral_point : (1 : ℤ) ^ 2 = R 1 (-4) 10 0 1 0 := by norm_num [R]

/-- `p = 2` 特征（单位是平方）：`R(0) = 1` 为奇单位。 -/
theorem C1_mod2 : R 1 (-4) (-2) 8 1 0 % 2 = 1 := by norm_num [R]

theorem C2_mod2 : R 1 (-4) 10 0 1 0 % 2 = 1 := by norm_num [R]

/-- `p = 389` 特征：整点的 `y` 坐标 `1` 是 `389` 处的平方单位，`v_{389}(R(0)) = 0`。 -/
theorem C1_mod389 : R 1 (-4) (-2) 8 1 0 % 389 = 1 := by norm_num [R]

theorem C2_mod389 : R 1 (-4) 10 0 1 0 % 389 = 1 := by norm_num [R]

/-- **表的总账**：列表里每条 cover 都有 `(I, J) = (112, −1712)` 与整点 `(0,1)`。

这替代了原来散落在 §一/§二 的逐项 `norm_num`，也是"局部可解性"在 kernel 内的
全部可检查内容：`I/J` 相符说明它确实是 `E389` 的 2-cover；整点说明它在**每个位**
局部可解（因此 `p = 2`、`p = 389` 两张特征表无需单列）。 -/
theorem covers_table :
    ∀ q ∈ covers,
      I q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 = 112 ∧
      J q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 = -1712 ∧
      (1 : ℤ) ^ 2 = R q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 0 := by
  intro q hq
  simp only [covers, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨by norm_num [I], by norm_num [J], by norm_num [R]⟩
  · exact ⟨by norm_num [I], by norm_num [J], by norm_num [R]⟩

end BSD.Sel2Audit389

