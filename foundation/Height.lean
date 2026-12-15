/-
Copyright (c) 2026. All rights reserved.

# 第三阶段（上）：曲线上的点高度与 Northcott

## 位置

Stoll 的下降法（`AddCommGroup.fg_of_descent'`）要四条：

1. `G ⧸ 2G` 有限；
2. `h ≥ 0`；
3. 近似平行四边形律 `|h(P+Q) + h(P−Q) − 2(h P + h Q)| ≤ C`；
4. Northcott：`{x | h x ≤ B}` 有限。

本文件做 **2 与 4**：`pointHeight` 取坐标对数高度的最大值（`O` 取 `0`），并证明它满足 Northcott。

## 为什么需要自己做

Mathlib 的 `Height` 理论里 `Northcott` 只有**单元素**版本
（`Northcott (logHeight₁ : K → ℝ)`，见 `Mathlib/NumberTheory/Height/Northcott.lean`）；
**元组 / 射影版本在它自己的 TODO 里**（"Add instances for heights on projectivizations"）。
曲线上的点必须走坐标，所以这一格空着。

## 证明形状

    s = {P | pointHeight W P ≤ B}  ⊆  {O} ∪ φ '' (A ×ˢ A),   A = {q : ℚ | hQ q ≤ B}

`φ (x,y)` 取"若 `(x,y)` 在曲线上则是该点，否则 `O`"。单射性靠 `Point.some.injEq`
（坐标相等）与 `Nonsingular` 是 `Prop`（证明无关）。
`Equation ↔ Nonsingular` 用 `equation_iff_nonsingular_of_Δ_ne_zero`，
`Δ ≠ 0` 由 `[W.IsElliptic]` 的 `IsUnit W.Δ` 给出（ℚ 是域）。
-/

import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott
import BSD.Foundation
import BSD.MWFinite

namespace BSD.Found

open Height WeierstrassCurve

/-! ## 单个有理数的对数高度 -/

/-- ℚ 上的对数（朴素）高度：`logHeight₁ q`。用 `abbrev` 保证实例搜索能穿过它。 -/
noncomputable abbrev hQ (q : ℚ) : ℝ := Height.logHeight₁ q

/-- `Northcott (logHeight₁ : ℚ → ℝ)`，来自 Mathlib 的数域实例。 -/
instance : Northcott (Height.logHeight₁ (K := ℚ)) := inferInstance

lemma hQ_nonneg (q : ℚ) : 0 ≤ hQ q :=
  Real.log_nonneg (Height.one_le_mulHeight₁ q)

lemma finite_hQ_le (B : ℝ) : {q : ℚ | hQ q ≤ B}.Finite :=
  Northcott.finite_le B

/-! ## 曲线上的点高度 -/

/-- 仿射点的对数高度：坐标高度的最大值；`O` 取 `0`。 -/
noncomputable def pointHeight (W : WeierstrassCurve ℚ) : WeierstrassCurve.Affine.Point W → ℝ
  | .zero => 0
  | .some x y _ => max (hQ x) (hQ y)

@[simp] lemma pointHeight_zero (W : WeierstrassCurve ℚ) :
    pointHeight W (WeierstrassCurve.Affine.Point.zero (W' := W)) = 0 := rfl

lemma pointHeight_nonneg (W : WeierstrassCurve ℚ)
    (P : WeierstrassCurve.Affine.Point W) : 0 ≤ pointHeight W P := by
  cases P with
  | zero => exact le_refl 0
  | some x y _ => exact le_trans (hQ_nonneg x) (le_max_left _ _)

/-- `Δ ≠ 0`，由 `[W.IsElliptic]` 的 `IsUnit W.Δ` 得到（ℚ 是域）。 -/
lemma Δ_ne_zero (W : WeierstrassCurve ℚ) [W.IsElliptic] : W.Δ ≠ 0 :=
  isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W := W))

/-- **Northcott**：固定 `B`，高度不超过 `B` 的点只有有限多个。 -/
theorem finite_setOf_pointHeight_le (W : WeierstrassCurve ℚ) [W.IsElliptic] (B : ℝ) :
    {P : WeierstrassCurve.Affine.Point W | pointHeight W P ≤ B}.Finite := by
  classical
  have hΔ : W.Δ ≠ 0 := Δ_ne_zero W
  have hA : {q : ℚ | hQ q ≤ B}.Finite := finite_hQ_le B
  let φ : ℚ × ℚ → WeierstrassCurve.Affine.Point W := fun p =>
    if h : WeierstrassCurve.Affine.Equation W p.1 p.2 then
      .some p.1 p.2 ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp h)
    else .zero
  have hfin : (insert (WeierstrassCurve.Affine.Point.zero (W' := W))
      (φ '' ({q : ℚ | hQ q ≤ B} ×ˢ {q : ℚ | hQ q ≤ B}))).Finite :=
    ((hA.prod hA).image φ).insert _
  refine hfin.subset ?_
  · intro P hP
    cases P with
    | zero => exact Set.mem_insert_iff.mpr (Or.inl rfl)
    | some x y hns =>
      have hxy : hQ x ≤ B ∧ hQ y ≤ B := by
        have h := hP
        simp only [pointHeight, Set.mem_ofPred_eq] at h
        exact max_le_iff.mp h
      have heq : WeierstrassCurve.Affine.Equation W x y :=
        (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mpr hns
      refine Set.mem_insert_iff.mpr (Or.inr ?_)
      have hφ : φ (x, y) = WeierstrassCurve.Affine.Point.some x y hns := by
        dsimp only [φ]
        rw [dite_eq_left heq, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨rfl, rfl⟩
      rw [← hφ]
      exact Set.mem_image_of_mem φ (Set.mk_mem_prod hxy.1 hxy.2)


/-- `pointHeight` 满足 Northcott 性质（Stoll 四条中的第 4 条）。 -/
instance (W : WeierstrassCurve ℚ) [W.IsElliptic] : Northcott (pointHeight W) where
  finite_le := finite_setOf_pointHeight_le W

/-! ## 回到 Stoll：四条里只剩两条

有了 `pointHeight` 的非负性与 Northcott，`fg_of_height` 的四个前提里
**第 2、4 条已经由定义与定理提供**；剩下的只有第 1 条（`G ⧸ 2G` 有限，
即 `E(ℚ)/2E(ℚ)` 有限，2-下降）与第 3 条（近似平行四边形律）。 -/

/-- 只带**剩下两条**假设的秩下界定理。 -/
theorem one_le_mwRank_of_parallelogram (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : WeierstrassCurve.Affine.Point W) (hP : ∀ n : ℤ, n • P = 0 → n = 0) {C : ℝ}
    (H₁ : ((nsmulAddMonoidHom 2 : WeierstrassCurve.Affine.Point W →+
      WeierstrassCurve.Affine.Point W)).range.FiniteIndex)
    (H₃ : ∀ x y, |pointHeight W (x + y) + pointHeight W (x - y) -
      2 * (pointHeight W x + pointHeight W y)| ≤ C) :
    1 ≤ mwRank W :=
  one_le_mwRank_of_height W P hP H₁ (pointHeight_nonneg W) H₃

end BSD.Found
