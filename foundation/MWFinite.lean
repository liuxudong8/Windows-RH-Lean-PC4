/-
Copyright (c) 2026. All rights reserved.

# 第二阶段：Mordell–Weil 有限生成 —— 把"上界"从黑箱变成结构

## 问题

新地基（`BSD/Foundation.lean`）里，秩有定义了，但

* `1 ≤ rank` 的桥引理要多一条 `rank < ℵ₀` 才能落到 `ℕ` 值；
* `rank ≤ 2` 这类上界完全拿不到。

两者缺的是同一件东西：**`E(ℚ)` 有限生成**。本文件把这件东西从"公理"改成"结构"：

    ∃ h : E(ℚ) → ℝ, 满足 Stoll 四条  ⟹  E(ℚ) 有限生成  ⟹  rank < ℵ₀

中间那一步用 Mathlib 现成的 `AddCommGroup.fg_of_descent'`
（`Mathlib/GroupTheory/Descent.lean`，M. Stoll 的下降法定理）。
于是唯一还缺的是**高度函数本身**——而高度函数的存在性是标准定理（Silverman VIII.3、
Néron–Tate），有明确构造，不是我们的猜想。

## 为什么不是"约化模 p"

模 `p` 约化给不出无扭性：`Λ ⊆ Λ_p` 蕴含
`[ℤ²:Λ] = [ℤ²:Λ_p] · [Λ_p:Λ]`，即 `index(Λ)` 是 `index(Λ_p)` 的**倍数**；
有限商永远看不到无限下标。独立性只能靠高度配对正定，不能靠模 `p`。
-/

import Mathlib.GroupTheory.Descent
import Mathlib.RingTheory.Finiteness.Defs
import BSD.Foundation

namespace BSD.Found

/-! ## 有限生成 ⟹ 秩有限 -/

/-- 有限生成的加法群，其 `ℤ`-模秩是有限基数。 -/
theorem rank_lt_aleph0_of_fg {G : Type*} [AddCommGroup G] (hG : AddGroup.FG G) :
    Module.rank ℤ G < Cardinal.aleph0 := by
  haveI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hG
  exact Module.rank_lt_aleph0 ℤ G

/-! ## 高度函数 ⟹ 有限生成 -/

/-- **下降法接口**：若 `G` 上存在满足以下四条的高度函数 `h : G → ℝ`，则 `G` 有限生成。

1. `G ⧸ 2G` 有限（`(nsmulAddMonoidHom 2).range.FiniteIndex`）；
2. `h ≥ 0`；
3. 近似平行四边形律：`|h(x+y) + h(x−y) − 2(h x + h y)| ≤ C`；
4. Northcott：`h` 有界的集合里只有有限多个元素。

这是 Mathlib 的 `AddCommGroup.fg_of_descent'` 原样搬运；放在这里是为了让
"Mordell–Weil 有限生成"这个假设在报告里有唯一入口。 -/
theorem fg_of_height {G : Type*} [AddCommGroup G] {h : G → ℝ} {C : ℝ}
    (H₁ : ((nsmulAddMonoidHom 2 : G →+ G)).range.FiniteIndex) (H₂ : ∀ x, 0 ≤ h x)
    (H₃ : ∀ x y, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ C) [Northcott h] :
    AddGroup.FG G :=
  AddCommGroup.fg_of_descent' H₁ H₂ H₃

/-- 高度函数存在 ⟹ `ℤ`-模秩有限。 -/
theorem rank_lt_aleph0_of_height {G : Type*} [AddCommGroup G] {h : G → ℝ} {C : ℝ}
    (H₁ : ((nsmulAddMonoidHom 2 : G →+ G)).range.FiniteIndex) (H₂ : ∀ x, 0 ≤ h x)
    (H₃ : ∀ x y, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ C) [Northcott h] :
    Module.rank ℤ G < Cardinal.aleph0 :=
  rank_lt_aleph0_of_fg (fg_of_height H₁ H₂ H₃)

/-! ## 回到曲线：`ℕ` 值秩的忠实性 -/

/-- 若 `W(ℚ)` 上存在高度函数，且 `W(ℚ)` 有一个无限阶点，
则 `mwRank W`（`ℕ` 值）忠实且 `≥ 1`。

与 `one_le_mwRank_of_infinite_order` 相比，这里把独立的 `hfin` 前提
换成了"存在高度函数"这一条结构性假设。 -/
theorem one_le_mwRank_of_height (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : WeierstrassCurve.Affine.Point W) (hP : ∀ n : ℤ, n • P = 0 → n = 0)
    {h : WeierstrassCurve.Affine.Point W → ℝ} {C : ℝ}
    (H₁ : ((nsmulAddMonoidHom 2 : WeierstrassCurve.Affine.Point W →+
      WeierstrassCurve.Affine.Point W)).range.FiniteIndex)
    (H₂ : ∀ x, 0 ≤ h x)
    (H₃ : ∀ x y, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ C) [Northcott h] :
    1 ≤ mwRank W :=
  one_le_mwRank_of_infinite_order W P hP (rank_lt_aleph0_of_height H₁ H₂ H₃)

end BSD.Found
