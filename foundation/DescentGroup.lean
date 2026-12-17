/-
Copyright (c) 2026. All rights reserved.

# Kummer 单射的群层面形式，与 `sha_p_descent_order` 的机械化

`SelmerLayer.sha_p_descent_order` 现在是这幺一条**纯数值**的 axiom：

    ShaPOrder E p = SelPOrder E p / (p ^ Rank E Rat)

它把整个正合列 `0 → E(ℚ)/pE(ℚ) → Sel_p(E) → Ш[p] → 0` 的群内容压成一句话。
本文件把这条拆开：

1. 群层面数据 `DescentData Q`：`kummer : Q →+ Sel`（`Q = E(ℚ)/2E(ℚ)`）、`kummer_inj`、
   `coker : Sel ⧸ range kummer ≃+ Ш`；
2. **`card_sel`**：`#Sel = #Q · #Ш`（kernel–cokernel 计数的真定理，kernel 内）；
3. **`sha_order_389`**：代入 `#Q = 2^{MWRank}`（`MWRankBridge.card_quot_twoM_MW389`）得
   `#Sel₂ = 2^{rank} · #Ш[2]`，即 `sha_p_descent_order` 的 389a1 版。

所以 `sha_p_descent_order` 的"数值部分"不再需要挂账：**它由 Kummer 单射 + 余核识别
纯代数地推出**。仍然必须挂账的只有群层面的存在性（`descent_389_exists`），
而这一条正是原 axiom 里唯一有数学内容的部分。

边界：本文件**没有**构造 `H¹(ℚ, E[2])`，也没有定义局部条件。`Sel` 是一个抽象的有限
交换群 + 一条单射 + 一条余核同构；Kummer 单射的"真"命题就是这个 `Function.Injective`，
不是把它证出来了。
-/

import BSD.MWRankBridge
import BSD.TwoTorsionQuotient
import Mathlib.Tactic

public section

namespace BSD.DescentGroup

open BSD.MordellWeil BSD.TwoTorsionQuotient BSD.MWRankBridge

/-- 2-下降的群层面数据：`0 → Q → Sel → Ш → 0`。

`Q` 取 `E(ℚ)/2E(ℚ)`，`Sel` 取 `Sel₂(E)`，`Sha` 取 `Ш(E)[2]`。
`kummer_inj` 就是 Kummer 单射的命题形式。 -/
structure DescentData (Q : Type*) [AddCommGroup Q] where
  /-- `Sel₂(E)`。 -/
  Sel : Type*
  selGroup : AddCommGroup Sel
  selFinite : Finite Sel
  /-- `Ш(E)[2]`。 -/
  Sha : Type*
  shaGroup : AddCommGroup Sha
  shaFinite : Finite Sha
  /-- Kummer 映射 `E(ℚ)/2E(ℚ) → Sel₂(E)`。 -/
  kummer : Q →+ Sel
  /-- **Kummer 单射**（群层面的真命题，不是数值）。 -/
  kummer_inj : Function.Injective kummer
  /-- 余核同构 `Sel₂ / im(Kummer) ≅ Ш[2]`。 -/
  coker : (Sel ⧸ kummer.range) ≃+ Sha

attribute [instance] DescentData.selGroup DescentData.selFinite
  DescentData.shaGroup DescentData.shaFinite

variable {Q : Type*} [AddCommGroup Q]

/-- Kummer 像是 `Q` 的同构副本。 -/
theorem card_range (D : DescentData Q) : Nat.card D.kummer.range = Nat.card Q := by
  have hinj : Function.Injective D.kummer.rangeRestrict := by
    intro a b h
    exact D.kummer_inj (congrArg Subtype.val h)
  have hsurj : Function.Surjective D.kummer.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)).symm

/-- **主定理（计数）**：`#Sel₂ = #(E/2E) · #Ш[2]`。 -/
theorem card_sel (D : DescentData Q) :
    Nat.card D.Sel = Nat.card Q * Nat.card D.Sha := by
  have h1 : Nat.card D.Sel = Nat.card (D.Sel ⧸ D.kummer.range) * Nat.card D.kummer.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _
  have h2 : Nat.card (D.Sel ⧸ D.kummer.range) = Nat.card D.Sha :=
    Nat.card_congr D.coker.toEquiv
  have h3 := card_range D
  rw [h2, h3, Nat.mul_comm] at h1
  exact h1

/-- **主定理（除法形式）**：`#Ш[2] = #Sel₂ / #(E/2E)`。 -/
theorem card_sha (D : DescentData Q) (hQ : 0 < Nat.card Q) :
    Nat.card D.Sha = Nat.card D.Sel / Nat.card Q := by
  have h := card_sel D
  rw [h]
  exact (Nat.mul_div_cancel_left _ hQ).symm

/-- Kummer 单射的"可检索形式"：`Q` 中非零类的像非零。 -/
theorem kummer_ne_zero (D : DescentData Q) {x : Q} (hx : x ≠ 0) :
    D.kummer x ≠ 0 := by
  intro h
  exact hx (D.kummer_inj (by simpa using h))

/-! ### 389a1 的实例化 -/

/-- `389a1` 的 `E(ℚ)/2E(ℚ)`。 -/
abbrev Q389 := MW389 ⧸ twoM MW389

/-- **`sha_p_descent_order` 的 389a1 版（真定理）**：给定群层面数据，

    `#Sel₂ = 2^{rank} · #Ш[2]`。 -/
theorem sha_order_389 (D : DescentData Q389) :
    Nat.card D.Sel = 2 ^ MWRank * Nat.card D.Sha := by
  rw [card_sel D, card_quot_twoM_MW389]

/-- 除法形式：`#Ш[2] = #Sel₂ / 2^{rank}`。 -/
theorem sha_order_389_div (D : DescentData Q389) :
    Nat.card D.Sha = Nat.card D.Sel / 2 ^ MWRank := by
  have h := sha_order_389 D
  rw [h]
  exact (Nat.mul_div_cancel_left _ (pow_pos (by norm_num) MWRank)).symm

/-- **重推 `sel2_rank_bound`（不经数值 axiom）**：`#Ш[2] ≥ 1` ⟹ `2^{rank} ≤ #Sel₂`。 -/
theorem pow_rank_le_card_sel (D : DescentData Q389) (h : 0 < Nat.card D.Sha) :
    2 ^ MWRank ≤ Nat.card D.Sel := by
  rw [sha_order_389 D]
  exact Nat.le_mul_of_pos_right _ h

end BSD.DescentGroup
end


