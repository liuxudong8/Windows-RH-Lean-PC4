/-
Copyright: 2026 liuxudong8.
-/
import BSD.WeakMWAxiom
import BSD.ParaFull
import BSD.DescentAssembly

/-!
# 弱 Mordell–Weil：`mw_finite` 的唯一残留

`BSD.ParaFull.mw_finite_of_hquot` 已把 `axiom mw_finite : Module.Finite ℤ MW389`
归约到单条算术输入

  `Finite (MW389 ⧸ 2·MW389)`（即 `#E(ℚ)/2E(ℚ) < ∞`，389a1 上等于 4）。

本文件把这条输入**命名、隔离、并给出它的等价覆盖形式**，使总账里
`mw_finite` 的全部剩余内容就是一个具名命题 `WeakMW`。

- `WeakMW`：`MW389 ⧸ 2·MW389` 有限。
- `weakMW_of_covering` / `covering_of_weakMW`：等价于"存在有限代表系 `S`
  使每点 `P = s + Q + Q`（`s ∈ S`）"。这一形式才是 2-下降真正要输出的东西。
- `mw_finite_of_weakMW`：`WeakMW ⟹ Module.Finite ℤ MW389`。

注意本文件不新增任何公理：`WeakMW` 目前既未证也未假设，它只是把
`mw_finite` 的剩余内容显式化。
-/

namespace BSD.ParaFull

open BSD.MordellWeil

/- 弱 Mordell–Weil 现在定义在低层 `BSD.WeakMWAxiom`（命名空间 `BSD.MordellWeil`），
因为它就是挂账公理 `weakMW_389` 的类型。此处只保留归约引理。 -/

/-- 有限商 ⟹ 有限覆盖（代表系）。 -/
theorem covering_of_weakMW (h : WeakMW) :
    ∃ S : Finset MW389, ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q :=
  BSD.DescentAssembly.exists_representatives_MW389_of_finite h

/-- 有限覆盖 ⟹ 有限商：代表系给商一个满射，源是有限集。 -/
theorem weakMW_of_covering (S : Finset MW389)
    (hS : ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q) : WeakMW := by
  classical
  refine Finite.of_surjective
    (fun s : S => (Submodule.mkQ (TwoTorsionQuotient.twoM MW389) (s : MW389) :
      MW389 ⧸ TwoTorsionQuotient.twoM MW389)) ?_
  intro q
  have hout : Submodule.mkQ (TwoTorsionQuotient.twoM MW389) (Quotient.out q) = q := by
    rw [Submodule.mkQ_apply]
    exact Quotient.out_eq q
  obtain ⟨s, hs, Q, hQ⟩ := hS (Quotient.out q)
  refine ⟨⟨s, hs⟩, ?_⟩
  rw [← hout]
  refine (Submodule.Quotient.eq (TwoTorsionQuotient.twoM MW389)).mpr ?_
  have hmem : s - Quotient.out q
      ∈ TwoTorsionQuotient.twoM MW389 := by
    rw [hQ]
    have heq : s - (s + Q + Q) = -(Q + Q) := by abel
    rw [heq]
    exact (TwoTorsionQuotient.twoM MW389).neg_mem
      (TwoTorsionQuotient.mem_twoM.mpr ⟨Q, rfl⟩)
  simpa [Submodule.mkQ_apply] using hmem

/-- 两种口径的等价。 -/
theorem weakMW_iff_covering :
    WeakMW ↔ ∃ S : Finset MW389,
      ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q :=
  ⟨covering_of_weakMW, fun ⟨S, hS⟩ => weakMW_of_covering S hS⟩

/-- **`mw_finite` 的全部剩余内容**：`Module.Finite ℤ MW389` 由 `WeakMW` 推出。 -/
theorem mw_finite_of_weakMW (h : WeakMW) : Module.Finite ℤ MW389 :=
  mw_finite_of_hquot h

end BSD.ParaFull

namespace BSD.MordellWeil

/-- **Mordell–Weil 有限生成（现在是定理，不是公理）**：
`MW389` 作为 `ℤ`-模有限生成。

`MW389` 沿 §37.21 的下降链（Northcott + `para` + `dup`）从唯一的挂账公理
`weakMW_389 : Finite (MW389 ⧸ 2·MW389)` 推出。 -/
theorem mw_finite : Module.Finite ℤ MW389 :=
  BSD.ParaFull.mw_finite_of_weakMW weakMW_389

end BSD.MordellWeil
