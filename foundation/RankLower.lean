/-
# 秩下界：两点线性无关 ⟹ `2 ≤ MWRank`

把 `Sha11_389` 那条最模糊的挂账
`axiom rank_ge_two_of_points_Q : PointsIndependentQ389 → 2 ≤ Rank Curve389a1 ℚ`
换成**真证**，并把 `PointsIndependentQ389` 从"不透明命题公理"变成
对两个显式点（P₁ = (−1 : 1)、P₂ = (0 : −1)）的具体陈述：

    Indep389 : ∀ v : Fin 2 → ℤ, span2 P389 Q389 v = 0 → v = 0

即 `ℤ² ∋ (a,b) ↦ a•P₁ + b•P₂` 是单射。这是"独立"的精确内容；无限阶是它的推论。

数学路线（不需要高度配对，也不需要 `Module.Free`）：

1. `span2 P Q : (Fin 2 → ℤ) →ₗ[ℤ] M`，`v ↦ v 0 • P + v 1 • Q`；
2. `Module.le_rank_iff_exists_linearMap` ⟹ `2 ≤ Module.rank ℤ MW389`
   （域取 `Fin n → ℤ`，避开 `LinearMap.rank_le_of_injective` 的宇宙限制）；
3. `Cardinal.toNat_le_toNat` + `Module.rank_lt_aleph0`（要 `mw_finite`）⟹
   `2 ≤ Module.finrank ℤ MW389`；
4. `MWRank = torsionFreeRank MW389`（`MWRankBridge` §37.6），
   `torsionFreeRank M = finrank ℤ M`（`finrank_quotient_eq_of_le_torsion`）。

**代价**：下界同样要用 `mw_finite`（否则 `toNat` 在无限基数上取 0）。
这是标准 Mordell–Weil 有限生成，不是本条新增的缺口。
-/

import BSD.MWRankBridge
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

namespace BSD.RankLower

set_option linter.style.haveILetI false

open scoped TensorProduct nonZeroDivisors
open BSD.MordellWeil BSD.TwoTorsionQuotient

/-! ## 一、两个显式 ℚ-点 -/

/-- P₁ = (−1 : 1)：`1² + 1 = (−1)³ + (−1)² − 2(−1)`。 -/
noncomputable def P389 : MW389 :=
  WeierstrassCurve.Affine.Point.some (-1) 1 (by
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff]; norm_num [E389]
    · norm_num [E389])

/-- P₂ = (0 : −1)：`(−1)² + (−1) = 0`。 -/
noncomputable def Q389 : MW389 :=
  WeierstrassCurve.Affine.Point.some 0 (-1) (by
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff]; norm_num [E389]
    · norm_num [E389])

/-! ## 二、一般引理 -/

variable {M : Type*} [AddCommGroup M] [Module ℤ M]

/-- `(a, b) ↦ a•P + b•Q`，`Fin 2 → ℤ →ₗ[ℤ] M`。 -/
noncomputable def span2 (P Q : M) : (Fin 2 → ℤ) →ₗ[ℤ] M :=
  (LinearMap.toSpanSingleton ℤ M P).comp (LinearMap.proj (R := ℤ) (φ := fun _ => ℤ) 0) +
    (LinearMap.toSpanSingleton ℤ M Q).comp (LinearMap.proj (R := ℤ) (φ := fun _ => ℤ) 1)

/-- `P, Q` 的 ℤ-线性无关：`span2 P Q` 单射。 -/
def Indep (P Q : M) : Prop := ∀ v : Fin 2 → ℤ, span2 P Q v = 0 → v = 0

/-- ℤ-无关点对 ⟹ `2 ≤ rank ℤ M`。 -/
theorem two_le_rank_of_indep (P Q : M) (h : Indep P Q) :
    (2 : Cardinal) ≤ Module.rank ℤ M := by
  refine (Module.le_rank_iff_exists_linearMap (R := ℤ) (M := M) (n := 2)).mpr
    ⟨span2 P Q, ?_⟩
  intro v w hvw
  have h0 : span2 P Q (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  exact sub_eq_zero.mp (h (v - w) h0)

section InstFix

attribute [-instance] AddCommGroup.toIntModule

/-- 无挠商口径 = 原 `finrank`（`torsion ≤ torsion`）。 -/
theorem torsionFreeRank_eq_finrank : torsionFreeRank M = Module.finrank ℤ M := by
  rw [torsionFreeRank]
  exact finrank_quotient_eq_of_le_torsion (M' := Submodule.torsion ℤ M) le_rfl

end InstFix

/-! ## 三、389a1 的实例化 -/

/-- 两点的 ℤ-线性无关（唯一剩下的数据锚点）。 -/
def Indep389 : Prop := Indep P389 Q389

/-- `Indep389 ⟹ 2 ≤ MWRank`（真证；只慢在 `mw_finite` 上）。 -/
theorem two_le_MWRank_of_indep (h : Indep389) : 2 ≤ MWRank := by
  haveI := mw_finite
  have hrank : (2 : Cardinal) ≤ Module.rank ℤ MW389 := two_le_rank_of_indep P389 Q389 h
  have hfin : Module.rank ℤ MW389 < Cardinal.aleph0 := Module.rank_lt_aleph0 ℤ MW389
  have h2M : 2 ≤ Module.finrank ℤ MW389 := by
    have hnat := Cardinal.toNat_le_toNat hrank hfin
    simpa [Module.finrank] using hnat
  rw [← MWRankBridge.torsionFreeRank_MW389, torsionFreeRank_eq_finrank]
  exact h2M

end BSD.RankLower
