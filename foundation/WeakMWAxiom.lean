/-
Copyright: 2026 liuxudong8.
-/
import BSD.MordellWeil
import BSD.TwoTorsionQuotient

/-!
# 弱 Mordell–Weil 的挂账点（389a1）

**这是全仓库唯一的 Mordell–Weil 类公理。**

过去这里挂的是

  `axiom mw_finite : Module.Finite ℤ MW389`（"`E(ℚ)` 有限生成"，一整块黑箱）,

§37.21–§37.22 已把它归约到本文件这两行：

- 高度机器（`para` / `dup` / Northcott）已全部实体化、零自定义 axiom；
- `mw_finite` 由 `BSD/MWFiniteness`（即 `BSD/WeakMW.lean` 里的
  `BSD.MordellWeil.mw_finite`）从本公理**推出**，不再是一条假设。

本公理的内容是一个关于商群的具体有限性陈述，不再涉及"秩"或"生成元"：

  `WeakMW : Prop := Finite (MW389 ⧸ 2·MW389)`，389a1 上 `#E(ℚ)/2E(ℚ) = 4`。

Mathlib 侧同样止步于此：`Mathlib/GroupTheory/Descent.lean` 的
`AddCommGroup.fg_of_descent'` 也把 `Finite (G ⧸ 2•G)` 当假设。
-/

namespace BSD.MordellWeil

/-- 弱 Mordell–Weil：`E(ℚ)/2E(ℚ)` 有限。 -/
def WeakMW : Prop := Finite (MW389 ⧸ BSD.TwoTorsionQuotient.twoM MW389)

/-- **389a1 的弱 Mordell–Weil（外部定理，挂账）**：`MW389 ⧸ 2·MW389` 有限。

换成 `Module.Finite ℤ MW389` 需要 2-下降 + 高度机器，后者已在本仓库做完
（`BSD.ParaFull.mw_finite_of_hquot`），故本文件只挂这一条。 -/
axiom weakMW_389 : WeakMW

end BSD.MordellWeil
