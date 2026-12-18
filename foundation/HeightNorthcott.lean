/-
Copyright (c) 2026. All rights reserved.

# 仿射 `Point` 的 Northcott 实例（Mathlib 明文 TODO 的仿射版）

Mathlib `Height/Northcott.lean` 头部：

    * (TODO) for `Projectivization.mulHeight`,
    * (TODO) for `Projectivization.logHeight`.

本文件在**仿射** `Point` 上补上等价物：`hx P := logHeight₁ (x P)`（`O ↦ 0`）满足

    Northcott hx : ∀ B, {P | hx P ≤ B}.Finite

证明不碰射影化：固定 `x` 后 Weierstrass 方程对 `y` 是二次的，故纤维 ≤ 2；
外层用 `ℚ` 上 `logHeight₁` 自身的 Northcott（`NumberTheory/Height/NumberField.lean`）。

这是 `HeightDescent.HeightEst` 里 `hfin` 的全部内容：`mw_finite` 的三条假设中，
`hfin` 从此有 Lean 实体，且不引入任何 axiom。
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott
import Mathlib.Tactic

public section

namespace BSD.HeightNorthcott

open Height Polynomial

variable (W : WeierstrassCurve ℚ)

/-! ### 固定 `x`，`y` 的纤维有限 -/

/-- Weierstrass 方程作为 `y` 的二次多项式。 -/
noncomputable def quadPoly (x : ℚ) : ℚ[X] :=
  X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)

theorem quadPoly_ne_zero (x : ℚ) : quadPoly W x ≠ 0 := by
  intro h
  have h2 : (quadPoly W x).coeff 2 = 1 := by
    simp only [quadPoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  rw [h] at h2
  simp at h2

theorem equation_iff_isRoot (x y : ℚ) :
    W.toAffine.Equation x y ↔ (quadPoly W x).IsRoot y := by
  rw [WeierstrassCurve.Affine.equation_iff']
  simp only [quadPoly, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  constructor <;> intro h <;> linarith

/-- 固定 `x`，满足方程的 `y` 有限多个。 -/
theorem finite_y (x : ℚ) : Set.Finite {y : ℚ | W.toAffine.Equation x y} := by
  have h : {y : ℚ | W.toAffine.Equation x y} = {y : ℚ | (quadPoly W x).IsRoot y} := by
    ext y
    exact equation_iff_isRoot W x y
  rw [h]
  exact Polynomial.finite_setOfPred_isRoot (quadPoly_ne_zero W x)

/-! ### 方程点与仿射点 -/

/-- 方程点：`(x, y)` 加方程证明。 -/
abbrev EqPt := {xy : ℚ × ℚ // W.toAffine.Equation xy.1 xy.2}

/-- 非奇异点。 -/
abbrev NsPt := {xy : ℚ × ℚ // W.toAffine.Nonsingular xy.1 xy.2}

/-- 方程点的 `x`-高度水平集有限。 -/
theorem finite_eqPt (B : ℝ) : Set.Finite {p : EqPt W | Height.logHeight₁ p.1.1 ≤ B} := by
  have hxfin : Set.Finite {x : ℚ | Height.logHeight₁ x ≤ B} := Northcott.finite_le B
  have hset : {p : EqPt W | Height.logHeight₁ p.1.1 ≤ B}
      = ⋃ x ∈ {x : ℚ | Height.logHeight₁ x ≤ B}, {p : EqPt W | p.1.1 = x} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun hp => ⟨p.1.1, hp, rfl⟩, fun ⟨x, hx, hpx⟩ => hpx ▸ hx⟩
  rw [hset]
  refine hxfin.biUnion (fun x _ => ?_)
  have himg : (fun p : EqPt W => p.1.2) '' {p : EqPt W | p.1.1 = x}
      ⊆ {y : ℚ | W.toAffine.Equation x y} := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← hp]
    exact p.2
  have hfin : ((fun p : EqPt W => p.1.2) '' {p : EqPt W | p.1.1 = x}).Finite :=
    (finite_y W x).subset himg
  exact Set.Finite.of_finite_image hfin (by
    intro p hp q hq hpq
    exact Subtype.ext (Prod.ext (hp.trans hq.symm) hpq))

/-- 非奇异点（`Equation` 的子集）的水平集有限。 -/
theorem finite_nsPt (B : ℝ) : Set.Finite {p : NsPt W | Height.logHeight₁ p.1.1 ≤ B} := by
  have himg : (fun p : NsPt W =>
        (⟨p.1, p.2.1⟩ : EqPt W)) '' {p : NsPt W | Height.logHeight₁ p.1.1 ≤ B}
      ⊆ {p : EqPt W | Height.logHeight₁ p.1.1 ≤ B} := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  exact Set.Finite.of_finite_image ((finite_eqPt W B).subset himg) (by
    intro p _ q _ hpq
    exact Subtype.ext (congrArg (fun z => z.1) hpq))

/-! ### 仿射点上的高度 -/

/-- 仿射点的 `x`-坐标（`O ↦ 0`）。 -/
noncomputable def xOf : W.toAffine.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

/-- 仿射点上的实值高度 `logHeight₁ (x P)`。 -/
noncomputable def hx (P : W.toAffine.Point) : ℝ := Height.logHeight₁ (xOf W P)

theorem hx_zero : hx W .zero = 0 := by
  simp [hx, xOf]

theorem hx_some (x y : ℚ) (h : W.toAffine.Nonsingular x y) :
    hx W (.some x y h) = Height.logHeight₁ x := by
  simp [hx, xOf]

/-- **主定理**：`hx` 的水平集有限（`ℚ` 上仿射 `Point` 的 Northcott）。 -/
theorem finite_points (B : ℝ) : Set.Finite {P : W.toAffine.Point | hx W P ≤ B} := by
  have hsub : {P : W.toAffine.Point | hx W P ≤ B} ⊆
      ({(WeierstrassCurve.Affine.Point.zero : W.toAffine.Point)} : Set W.toAffine.Point) ∪
        ((fun p : NsPt W => (WeierstrassCurve.Affine.Point.some p.1.1 p.1.2 p.2 : W.toAffine.Point)) ''
          {p : NsPt W | Height.logHeight₁ p.1.1 ≤ B}) := by
    rintro (_ | ⟨x, y, h⟩) hp
    · exact Or.inl rfl
    · refine Or.inr ⟨⟨(x, y), h⟩, ?_, rfl⟩
      simpa [hx, xOf] using hp
  refine Set.Finite.subset ?_ hsub
  exact (Set.finite_singleton _).union ((finite_nsPt W B).image _)

/-- **Northcott 实例**：`logHeight₁ ∘ x` 在 `ℚ`-点上是 Northcott 的。 -/
theorem northcott_hx : Northcott (hx W) :=
  ⟨fun B => finite_points W B⟩

end BSD.HeightNorthcott

end

