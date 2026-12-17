/-
Copyright (c) 2026. All rights reserved.

# `#Sel₂(389a1) ≥ 4`：把数值结论搬进 kernel 的第二座桥

数值侧无条件得到 `#Sel₂(E) ≥ 4`，但 kernel 里此前只有 `= 4` 这条**数据锚点**
（`Sha11_389.sel2_order_four_389`，其闭包含 `mw_finite`、`legacyRank` 等）。
本文件证**下界 4**，不用那条锚点，也不用 `Rank = 2` 的任何结论：

    4 = 2² ≤ 2^{rank} ≤ #Sel₂

左边由两点独立给 `rank ≥ 2`（`RankLower.two_le_MWRank_of_indep`），
右边是下降正合列的阶形式（`SelmerLayer.sel2_rank_bound`，本身已是定理）。

依赖的只有：两个显式点独立（`Indep389`）、`sha_p_descent_order`（正合列的阶形式）、
`ShaPOrder_pos`（单位类存在）、以及 `mw_finite`（`MWRank` 取 `toNat` 要用有限性，
属标准 Mordell–Weil，不是本条新增）。
-/

import BSD.RankLower
import BSD.SelmerLayer
import BSD.EulerSystem

public section

namespace BSD.Sel2LowerBound

open BSD.EulerSystem BSD.SelmerLayer BSD.RankLower

/-- **`#Sel₂(389a1) ≥ 4`**（下界，不依赖 `sel2_order_four_389`）。 -/
theorem four_le_sel2_order_389 (h : Indep389) : 4 ≤ SelPOrder Curve389a1 2 := by
  have hrank : 2 ≤ EulerSystem.Rank Curve389a1 Rat := by
    rw [EulerSystem.Rank_Curve389a1_rat]
    exact two_le_MWRank_of_indep h
  have hb : 2 ^ EulerSystem.Rank Curve389a1 Rat ≤ SelPOrder Curve389a1 2 :=
    sel2_rank_bound Curve389a1
  calc (4 : ℕ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ EulerSystem.Rank Curve389a1 Rat := Nat.pow_le_pow_right (by norm_num) hrank
    _ ≤ SelPOrder Curve389a1 2 := hb

end BSD.Sel2LowerBound

end

