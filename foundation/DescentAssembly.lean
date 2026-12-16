/-
# 弱 Mordell–Weil + 高度的下降装配（纯代数骨架）

目标：把 `axiom mw_finite : Module.Finite ℤ MW389` 从"一整块黑箱"拆成两块**各自具体**的东西：

* **算术输入**：`MW389 ⧸ 2·MW389` 有限（我们**已有定理** `card_twoM_eq_four : Nat.card = 4`）；
* **分析输入**：一个高度函数 `H : MW389 → ℕ`，满足
  1. `H` 的每条下水平集有限（ℚ 上就是 Northcott，Mathlib 有 `Height.Northcott`）；
  2. 除有限多个小高度点外，每点都能写成 `P = s + Q + Q`（`s` 取自固定有限集）且 `H Q < H P`。

        ⟹ `Module.Finite ℤ MW389`。

第 2 条就是"高度沿 2-下降严格变小"，来自近似平行四边形律
`|h(2Q) − 4h(Q)| ≤ C`（`Mathlib.NumberTheory.Height.EllipticCurve` 里
`abs_logHeight_addSubMap_sub_two_mul_logHeight_le` 是射影版；仿射版待接）。

本文件只做装配：强归纳 + `Submodule.fg` + 商群代表系。**不含任何数论假设。**
一律用加法写 `2•Q`（`Q + Q`），避开 `SMul ℤ M` 两个实例不匹配的陷阱。
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Module.NatInt
import BSD.MordellWeil
import BSD.TwoTorsionQuotient

set_option linter.style.haveILetI false

namespace BSD.DescentAssembly

open BSD.MordellWeil

variable {M : Type*} [AddCommGroup M] [Module ℤ M]

/-- **下降装配**：有限生成 `ℤ`-模的判定。

`S` 是 `M ⧸ 2M` 的代表系；`H` 是高度（取值自然数，故可用强归纳）；
`hfin` 是 Northcott（下水平集有限）；`hdesc` 是"高度沿 2-下降严格变小"。 -/
theorem module_finite_of_descent
    (S : Finset M)
    (H : M → ℕ)
    (hfin : ∀ B : ℕ, {P : M | H P ≤ B}.Finite)
    (B : ℕ)
    (hdesc : ∀ P : M, B < H P → ∃ s ∈ S, ∃ Q : M, P = s + Q + Q ∧ H Q < H P) :
    Module.Finite ℤ M := by
  classical
  set T : Finset M := (hfin B).toFinset with hT
  have hTmem : ∀ P : M, P ∈ T ↔ H P ≤ B := by
    intro P
    rw [hT, Set.Finite.mem_toFinset]
    rfl
  set G : Submodule ℤ M := Submodule.span ℤ (↑(S ∪ T) : Set M) with hG
  have hSG : ∀ s ∈ S, s ∈ G := fun s hs => Submodule.subset_span (by simp [hs])
  have hTG : ∀ P : M, H P ≤ B → P ∈ G := fun P hP =>
    Submodule.subset_span (by simp [(hTmem P).mpr hP])
  have key : ∀ n : ℕ, ∀ P : M, H P = n → P ∈ G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hPn
      by_cases hsmall : H P ≤ B
      · exact hTG P hsmall
      · push Not at hsmall
        obtain ⟨s, hs, Q, hP, hQ⟩ := hdesc P (by omega)
        have hQlt : H Q < n := by omega
        have hQG : Q ∈ G := ih (H Q) hQlt Q rfl
        rw [hP]
        exact G.add_mem (G.add_mem (hSG s hs) hQG) hQG
  have htop : G = ⊤ := by
    refine le_antisymm le_top ?_
    intro P _
    exact key (H P) P rfl
  have hfg : (⊤ : Submodule ℤ M).FG := by
    rw [← htop]
    exact Submodule.fg_span (s := (↑(S ∪ T) : Set M)) (S ∪ T).finite_toSet
  exact ⟨hfg⟩

/-! ## 从商群的有限性取出代表系 -/

/-- `M ⧸ p` 有限 ⟹ 存在有限代表系 `S`：每点模 `p` 都能被某个 `s ∈ S` 代表，
即 `P - s ∈ p`。 -/
theorem exists_finset_surj_of_finite_quot (p : Submodule ℤ M) [Finite (M ⧸ p)] :
    ∃ S : Finset M, ∀ P : M, ∃ s ∈ S, P - s ∈ p := by
  classical
  haveI : Fintype (M ⧸ p) := Fintype.ofFinite _
  let f : (M ⧸ p) → M := fun q => Quotient.out q
  have hf : ∀ q : M ⧸ p, Quotient.mk'' (f q) = q := fun q => Quotient.out_eq q
  refine ⟨Finset.univ.image f, ?_⟩
  intro P
  set s : M := f (Submodule.mkQ p P) with hs
  refine ⟨s, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
  have hcls : Submodule.mkQ p s = Submodule.mkQ p P := by
    rw [hs, Submodule.mkQ_apply, Submodule.mkQ_apply]
    exact hf _
  have hzero : Submodule.mkQ p (P - s) = 0 := by
    rw [map_sub, hcls, sub_self]
  exact (Submodule.Quotient.mk_eq_zero (p := p)).mp (by simpa using hzero)

/-! ## 接到 MW389 -/

/-- `389a1` 的弱 Mordell–Weil 输入：`MW389 ⧸ 2·MW389` 有限 ⟹ 代表系 `S`。

**不要**用 `card_twoM_eq_four` 喂这条：那条是 `mw_finite` 的**下游**
（`#print axioms` 实测其闭包含 `mw_finite`），用它证 `mw_finite` 是循环。
真正的算术输入是弱 Mordell–Weil（2-下降），比 `mw_finite` 弱。 -/
theorem exists_representatives_MW389_of_finite
    (hquot : Finite (MW389 ⧸ TwoTorsionQuotient.twoM MW389)) :
    ∃ S : Finset MW389, ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q := by
  haveI := hquot
  obtain ⟨S, hS⟩ := exists_finset_surj_of_finite_quot (M := MW389) (TwoTorsionQuotient.twoM MW389)
  refine ⟨S, fun P => ?_⟩
  obtain ⟨s, hs, hmem⟩ := hS P
  obtain ⟨Q, hQ⟩ := TwoTorsionQuotient.mem_twoM.mp hmem
  refine ⟨s, hs, Q, ?_⟩
  calc P = s + (P - s) := by abel
    _ = s + (Q + Q) := by rw [← hQ]
    _ = s + Q + Q := by abel

/-- **主定理**：给定高度数据（Northcott + 沿 2-下降严格变小）与一个完整的
`MW389 ⧸ 2·MW389` 代表系，`MW389` 作为 `ℤ`-模有限生成。 -/
theorem mw_finite_of_height
    (S : Finset MW389)
    (_hS : ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q)
    (H : MW389 → ℕ)
    (hfin : ∀ B : ℕ, {P : MW389 | H P ≤ B}.Finite)
    (B : ℕ)
    (hdesc : ∀ P : MW389, B < H P → ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q ∧ H Q < H P) :
    Module.Finite ℤ MW389 :=
  module_finite_of_descent S H hfin B hdesc

/-- 包好的版本：弱 Mordell–Weil（`MW389 ⧸ 2M` 有限）+ 高度递减 ⟹ `Module.Finite ℤ MW389`。

`mw_finite` 的全部内容就剩这几条假设：`hquot` 是弱 Mordell–Weil（比 `mw_finite` 弱，
可由 2-下降独立得到），`hfin` 是 Northcott，`hdesc` 是高度沿 2-下降严格变小。 -/
theorem mw_finite_of_height_auto
    (hquot : Finite (MW389 ⧸ TwoTorsionQuotient.twoM MW389))
    (H : MW389 → ℕ)
    (hfin : ∀ B : ℕ, {P : MW389 | H P ≤ B}.Finite)
    (B : ℕ)
    (hdesc : ∀ S : Finset MW389,
      (∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q) →
      ∀ P : MW389, B < H P → ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q ∧ H Q < H P) :
    Module.Finite ℤ MW389 := by
  obtain ⟨S, hS⟩ := exists_representatives_MW389_of_finite hquot
  exact module_finite_of_descent S H hfin B (hdesc S hS)

end BSD.DescentAssembly

