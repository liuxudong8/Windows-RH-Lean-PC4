/-
# 口径桥：`torsionFreeRank M = MWRank`

`torsionFreeRank M` 的定义是 `finrank ℤ (M ⧸ torsion M)`（实例钉死 `Quotient.module`），
`MWRank` 的定义是 `(rank ℚ (ℚ ⊗[ℤ] M)).toNat`。本文件证明两者相等，**无额外假设**，
于是 `#(M/2M) = 2 ^ MWRank` 这条链彻底打通。

三段链：
1. `finrank ℤ (M ⧸ torsion M) = finrank ℤ M`（`finrank_quotient_eq_of_le_torsion`，`M' ≤ torsion`）；
2. `finrank ℤ M = finrank ℤ (ℚ ⊗[ℤ] M)`
   （`IsLocalizedModule.finrank_eq`：`ℚ ⊗[ℤ] M` 是 `M` 在 `ℤ⁰` 处的局部化，
   实例 `IsLocalization.tensorProduct_isLocalizedModule`；**不需要** `Module.Free ℤ M`）；
3. `finrank ℤ (ℚ ⊗[ℤ] M) = finrank ℚ (ℚ ⊗[ℤ] M)`（`IsFractionRing.finrank_right_eq`，ℤ → ℚ）。
-/

import BSD.TwoTorsionQuotient
import BSD.MordellWeil
import BSD.WeakMW
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Localization.BaseChange

namespace BSD.MWRankBridge

open Submodule
open scoped TensorProduct nonZeroDivisors
open BSD.TwoTorsionQuotient BSD.MordellWeil

set_option linter.style.haveILetI false

section IntModuleInstFix

attribute [-instance] AddCommGroup.toIntModule

/-- 口径桥（对任意 `ℤ`-模、无假设）：无挠商的 `finrank` 等于 `ℚ ⊗` 的秩。 -/
theorem torsionFreeRank_eq_toNat_rank_tensor (M : Type*) [AddCommGroup M] [Module ℤ M] :
    torsionFreeRank M = (Module.rank ℚ (ℚ ⊗[ℤ] M)).toNat := by
  rw [torsionFreeRank]
  have : IsLocalizedModule (ℤ⁰ : Submonoid ℤ) (TensorProduct.mk ℤ ℚ M 1) :=
    IsLocalization.tensorProduct_isLocalizedModule (S := ℤ⁰) (R := ℤ) (A := ℚ) (M := M)
  have h1 : Module.finrank ℤ (M ⧸ Submodule.torsion ℤ M) = Module.finrank ℤ M :=
    finrank_quotient_eq_of_le_torsion (M' := Submodule.torsion ℤ M) le_rfl
  have h2 : Module.finrank ℤ M = Module.finrank ℤ (ℚ ⊗[ℤ] M) :=
    (IsLocalizedModule.finrank_eq (p := ℤ⁰) (f := TensorProduct.mk ℤ ℚ M 1) le_rfl).symm
  have h3 : Module.finrank ℤ (ℚ ⊗[ℤ] M) = Module.finrank ℚ (ℚ ⊗[ℤ] M) :=
    (IsFractionRing.finrank_right_eq ℤ ℚ (ℚ ⊗[ℤ] M)).symm
  rw [h1, h2, h3]
  exact rfl

end IntModuleInstFix

/-- `MWRank` 与无挠商口径一致：`torsionFreeRank MW389 = MWRank`。 -/
theorem torsionFreeRank_MW389 : torsionFreeRank MW389 = MWRank :=
  torsionFreeRank_eq_toNat_rank_tensor MW389

/-- 终点：`#(E(ℚ)/2E(ℚ)) = 2 ^ MWRank`（仅剩 `mw_finite` 这条外部定理作假设）。 -/
theorem card_quot_twoM_MW389 : Nat.card (MW389 ⧸ twoM MW389) = 2 ^ MWRank := by
  rw [← torsionFreeRank_MW389]
  have := mw_finite
  exact card_quot_twoM' two_torsion_eq_zero

end BSD.MWRankBridge
