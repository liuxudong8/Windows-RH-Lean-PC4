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

end BSD.Sel2Audit389

