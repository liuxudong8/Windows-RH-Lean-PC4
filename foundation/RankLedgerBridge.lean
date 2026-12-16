/-
# 账本桥（最终一步）：`MWRank = 2`、`#(E(ℚ)/2E(ℚ)) = 4`

`BSD/EulerSystem.lean`（2026-12-17）已把旧账本的 `Rank` 从公理改成定义，并在
`(Curve389a1, ℚ)` 这一点钉死到真地基：

    Rank Curve389a1 ℚ = MordellWeil.MWRank        -- `EulerSystem.Rank_Curve389a1_rat`（rfl 级）

于是 `Sha11_389.rank_389a1_Q : Rank Curve389a1 ℚ = 2` 的语义直接变成**真对象的等式**：

    MordellWeil.MWRank = 2

再并上 §37.6 的 `card_quot_twoM_MW389 : #(E/2E) = 2^MWRank`，得到 `#(E(ℚ)/2E(ℚ)) = 4`。

依赖（全部列出，无一隐藏）：
- `rank_389a1_Q` ← `rank_ge_two_of_points_Q`（axiom：两独立 ℚ-点 ⟹ 秩 ≥ 2）
  + `points_independent_q_389`（数据锚点）+ `sel2_order_four_389`（#Sel₂ = 4 数据锚点）
  + `sel2_rank_bound`（§37.7 已降为定理）+ `sha_p_descent_order` / `ShaPOrder_pos`；
- `card_quot_twoM_MW389` ← `mw_finite`（Mordell–Weil 有限生成，Silverman VIII.6）。
-/

import BSD.MWRankBridge
import BSD.Sha11_389

namespace BSD.RankLedgerBridge

open BSD.MordellWeil BSD.Sha11_389 BSD.TwoTorsionQuotient

/-- 真曲线 389a1 的 Mordell–Weil 秩（新地基口径）等于 2。 -/
theorem MWRank_eq_two : MWRank = 2 := by
  have h := rank_389a1_Q
  rw [EulerSystem.Rank_Curve389a1_rat] at h
  exact h

/-- `#(E(ℚ)/2E(ℚ)) = 2^MWRank = 4`。 -/
theorem card_twoM_eq_four : Nat.card (MW389 ⧸ twoM MW389) = 4 := by
  rw [MWRankBridge.card_quot_twoM_MW389]
  rw [MWRank_eq_two]
  norm_num

end BSD.RankLedgerBridge
