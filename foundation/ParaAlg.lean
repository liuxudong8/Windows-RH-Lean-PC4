/-
Copyright (c) 2026. All rights reserved.

# 准平行四边形律的代数半：`addSubMap` 在 389a1 上的显式验证

## 这是什么

`tri₂`（`hx(P+Q) ≤ 2hxP + 2hxQ + C`）和我们真正能拿到的**和形式**
`hx(P+Q) + hx(P−Q) ≤ 2hxP + 2hxQ + C`（准平行四边形律）都落在同一个代数事实上：

    (x(P+Q)·x(P−Q) : x(P+Q)+x(P−Q) : 1) = (A : B : D),

    A = x₁²x₂² + 4x₁x₂ − x₁ − x₂ + 3
    B = 2x₁²x₂ + 2x₁x₂² + 4x₁x₂ − 4x₁ − 4x₂ + 1
    D = (x₁−x₂)²

即 Mathlib 里 `WeierstrassCurve.addSubMap` 的三条公式在本曲线（`b₂=4, b₄=−4, b₆=1, b₈=−3`）
上取 `(s,t,u) = (x₁x₂, x₁+x₂, 1)` 后的值。Mathlib 侧这件事的几何含义还是
`AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean` 里的 `TODO: Show that the map really
does what it is claimed to do`；本文件把 **389a1 这一条曲线**上的这一半补上，并且是
纯 `x` 形式（`y` 已被曲线方程消掉）。

## 为什么能消掉 `y`

关键不是 `y² = x³+x²−2x−y`（这一条还会留 `y`），而是配方后的

    (2y+1)² = Ψ(x) = 4x³+4x²−8x+1,

于是 `(y₂−y₁)² + (y₁+y₂+1)² = 2(y₁²+y₂²) + 2(y₁+y₂) + 1`，把两条曲线方程加起来，
`y₁+y₂` 恰好抵消，只剩 `2x₁³+2x₁²−4x₁+2x₂³+2x₂²−4x₂+1`。这正是 `addSubMap` 里
`b`-不变量公式的来源（`b₂=4, b₄=−4, b₆=1, b₈=−3`）。

## 账

零 axiom（`propext, Classical.choice, Quot.sound`）。两条恒等式都是 `field_simp` +
`grind` 关掉的，没有引入任何假设，也没有把曲线方程当作 axiom：`e₁, e₂` 来自
`Nonsingular` 的 `.1` 加 `equation_iff`。
-/

import BSD.HeightDup

public section

set_option maxHeartbeats 4000000

namespace BSD.ParaAlg

open BSD.MordellWeil BSD.HeightNorthcott
open WeierstrassCurve

noncomputable section

variable {x₁ y₁ x₂ y₂ : ℚ}

/-- 389a1 的曲线方程，取 `P₁ = (x₁,y₁)`。 -/
lemma curve_eq₁ (h : E389.toAffine.Nonsingular x₁ y₁) :
    y₁ ^ 2 + y₁ = x₁ ^ 3 + x₁ ^ 2 - 2 * x₁ := by
  have h1 := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at h1
  have h1' : y₁ ^ 2 + y₁ = x₁ ^ 3 + x₁ ^ 2 + -(2 * x₁) := by simpa [E389] using h1
  rw [h1']; ring

/-- 389a1 的曲线方程，取 `P₂ = (x₂,y₂)`。 -/
lemma curve_eq₂ (h : E389.toAffine.Nonsingular x₂ y₂) :
    y₂ ^ 2 + y₂ = x₂ ^ 3 + x₂ ^ 2 - 2 * x₂ := by
  have h1 := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at h1
  have h1' : y₂ ^ 2 + y₂ = x₂ ^ 3 + x₂ ^ 2 + -(2 * x₂) := by simpa [E389] using h1
  rw [h1']; ring

/-- `x(P+Q)` 的斜率形式：`x₃ = ℓ² − 1 − x₁ − x₂`，`ℓ = (y₂−y₁)/(x₂−x₁)`。 -/
lemma xOf_add_eq (h₁ : E389.toAffine.Nonsingular x₁ y₁) (h₂ : E389.toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂) :
    xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      = ((y₂ - y₁) / (x₂ - x₁)) ^ 2 - 1 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  show E389.toAffine.addX x₁ x₂ (E389.toAffine.slope x₁ x₂ y₁ y₂) = _
  have hs : E389.toAffine.slope x₁ x₂ y₁ y₂ = (y₂ - y₁) / (x₂ - x₁) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    field_simp
    ring
  rw [WeierstrassCurve.Affine.addX, hs]
  simp only [E389, mul_zero, mul_one, add_zero, sub_zero]
  ring

/-- `x(P−Q)` 的斜率形式，注意 `−Q = (x₂, −y₂−1)`（`a₃ = 1`）。 -/
lemma xOf_sub_eq (h₁ : E389.toAffine.Nonsingular x₁ y₁) (h₂ : E389.toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂) :
    xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))
      = ((-y₂ - 1 - y₁) / (x₂ - x₁)) ^ 2 - 1 - x₁ - x₂ := by
  have hneg : -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      = WeierstrassCurve.Affine.Point.some x₂ (E389.toAffine.negY x₂ y₂) _ :=
    WeierstrassCurve.Affine.Point.neg_some h₂
  rw [hneg, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  show E389.toAffine.addX x₁ x₂ (E389.toAffine.slope x₁ x₂ y₁ (E389.toAffine.negY x₂ y₂)) = _
  have hs : E389.toAffine.slope x₁ x₂ y₁ (E389.toAffine.negY x₂ y₂)
      = (-y₂ - 1 - y₁) / (x₂ - x₁) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    simp only [E389, WeierstrassCurve.Affine.negY, mul_zero, mul_one, add_zero, sub_zero]
    field_simp
    ring
  rw [WeierstrassCurve.Affine.addX, hs]
  simp only [E389, mul_zero, mul_one, add_zero, sub_zero]
  ring

/-- `B = addSubMap` 的第二坐标：`D·(x(P+Q) + x(P−Q)) = B`。 -/
theorem addsub_sum (h₁ : E389.toAffine.Nonsingular x₁ y₁)
    (h₂ : E389.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    (x₁ - x₂) ^ 2 * (xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) +
        xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)))
      = 2 * x₁ ^ 2 * x₂ + 2 * x₁ * x₂ ^ 2 + 4 * x₁ * x₂ - 4 * x₁ - 4 * x₂ + 1 := by
  rw [xOf_add_eq h₁ h₂ hx, xOf_sub_eq h₁ h₂ hx]
  have e1 := curve_eq₁ h₁
  have e2 := curve_eq₂ h₂
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp
  grind

/-- `A = addSubMap` 的第一坐标：`D·(x(P+Q)·x(P−Q)) = A`。 -/
theorem addsub_prod (h₁ : E389.toAffine.Nonsingular x₁ y₁)
    (h₂ : E389.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    (x₁ - x₂) ^ 2 * (xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) *
        xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)))
      = x₁ ^ 2 * x₂ ^ 2 + 4 * x₁ * x₂ - x₁ - x₂ + 3 := by
  rw [xOf_add_eq h₁ h₂ hx, xOf_sub_eq h₁ h₂ hx]
  have e1 := curve_eq₁ h₁
  have e2 := curve_eq₂ h₂
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp
  grind

end

end BSD.ParaAlg

end
