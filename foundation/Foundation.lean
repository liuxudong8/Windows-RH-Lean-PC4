/-
Copyright (c) 2026. All rights reserved.

# 新地基：把 `Rank : Type → Type → ℕ` 换成真的 Mordell–Weil 秩

## 动机

旧地基里 `BSD.EulerSystem.Rank` 是一条吃裸 `Type` 的公理：

    axiom Rank (E : Type) (K : Type) : ℕ

它对 Lean 而言不可证伪：`Curve389a1` 可以是 `Unit`、可以是 `Empty`，
所有"关于 389a1 的秩"的陈述都只是在给一个符号命名，没有任何内容。

本文件把地基换成 Mathlib 的 `WeierstrassCurve ℚ` + `Affine.Point` + `Module.rank ℤ`：

* 曲线是一个具体的五项系数向量，方程由 `W.Equation` 判定；
* 点是一个具体的有理点 `(x, y)`，满足方程这一点由 kernel 检查（`norm_num`）；
* 秩是 `E(ℚ)` 作为 `ℤ`-模的秩——挠部分自动被杀掉，剩下的就是 Mordell–Weil 秩。

## 代价与收益（必须写在明面上）

收益：`Rank` 从"任意函数"变成"一个具体对象上的具体数值"。

代价：`Module.rank ℤ (E(ℚ))` 的**上界**仍然拿不到。上界需要 Mordell–Weil 有限生成，
它需要高度函数 + `E(ℚ)/2E(ℚ)` 有限性。Mathlib 现有下降法引擎
`AddCommGroup.fg_of_descent'`（`Mathlib.GroupTheory.Descent`，M. Stoll），
但那只是引擎，喂给它的原料还不存在。

因此在新地基下：

* **下界**（`1 ≤ rank`）由显式点给出，是定理（见 `one_le_rank_of_infinite_order`）；
* **上界**（`rank = 1`、`rank ≤ 2`）仍是公理，但已变成关于一条具体曲线的可证伪命题。

## 第二条代价：`toNat` 要求有限秩

`Cardinal.toNat` 对无限基数是 `0`。所以 `mwRank`（ℕ 值）在**有限秩成立之前**
严格来说不是"秩"，只是"有限时的秩"。故本文件同时给出 `mwRankCard`（Cardinal 值，
无条件正确）与 `mwRank`（ℕ 值，附带 `hfin` 前提的桥引理）。
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace BSD.Found

open WeierstrassCurve

/-! ## 两条曲线的具体模型 -/

/-- 37a1 的最小 Weierstrass 模型 `[a₁,a₂,a₃,a₄,a₆] = [0,0,1,-1,0]`，
即 `y² + y = x³ - x`，导子 `N = 37`。 -/
def W37 : WeierstrassCurve ℚ := ⟨0, 0, 1, -1, 0⟩

/-- 389a1 的最小 Weierstrass 模型 `[0,1,1,-2,0]`，
即 `y² + y = x³ + x² - 2x`，导子 `N = 389`。 -/
def W389 : WeierstrassCurve ℚ := ⟨0, 1, 1, -2, 0⟩

/-- 37a1 的判别式 `Δ = 37`，与导子相同（37 处 multiplicative 约化）。 -/
theorem W37_Δ : W37.Δ = 37 := by
  simp only [W37, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- 389a1 的判别式 `Δ = 389`，与导子相同（389 处 multiplicative 约化）。 -/
theorem W389_Δ : W389.Δ = 389 := by
  simp only [W389, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance : W37.IsElliptic :=
  ⟨by rw [W37_Δ]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

instance : W389.IsElliptic :=
  ⟨by rw [W389_Δ]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-! ## 显式有理点 -/

/-- `P₀ = (0,0) ∈ 37a1(ℚ)`：方程 `0² + 0 = 0³ - 0` 由 kernel 验过。 -/
def P0_37 : WeierstrassCurve.Affine.Point W37 :=
  WeierstrassCurve.Affine.Point.mk (W' := W37) (x := 0) (y := 0) (by
    rw [WeierstrassCurve.Affine.equation_iff']
    simp only [W37]
    norm_num)

/-- `(0,0) ∈ 389a1(ℚ)`：`0² + 0 = 0³ + 0² - 0`，同样由 kernel 验过。
PARI/GP `ellgenerators` 给出 389a1 的两个生成元正是 `(0,0)` 与 `(1,0)`。 -/
def O389 : WeierstrassCurve.Affine.Point W389 :=
  WeierstrassCurve.Affine.Point.mk (W' := W389) (x := 0) (y := 0) (by
    rw [WeierstrassCurve.Affine.equation_iff']
    simp only [W389]
    norm_num)

/-- `(1,0) ∈ 389a1(ℚ)`：`0² + 0 = 1 + 1 - 2`，由 kernel 验过。
与 `O389` 一起构成 389a1 的 `ℤ²` 基（`ellgenerators` 输出 `[[0,0],[1,0]]`）。 -/
def G389 : WeierstrassCurve.Affine.Point W389 :=
  WeierstrassCurve.Affine.Point.mk (W' := W389) (x := 1) (y := 0) (by
    rw [WeierstrassCurve.Affine.equation_iff']
    simp only [W389]
    norm_num)

/-! ## 新地基上的 Mordell–Weil 秩 -/

/-- `E(ℚ)` 的 Mordell–Weil 秩，基数版本：`E(ℚ)` 作为 `ℤ`-模的秩。
无条件正确（不预设有限生成）。 -/
noncomputable def mwRankCard (W : WeierstrassCurve ℚ) [W.IsElliptic] : Cardinal :=
  Module.rank ℤ (WeierstrassCurve.Affine.Point W)

/-- `E(ℚ)` 的 Mordell–Weil 秩，自然数版本。
**注意**：`Cardinal.toNat` 在无限基数上取 `0`，所以这个值等于真正的秩
当且仅当 `rank < ℵ₀`（即 Mordell–Weil 有限生成成立）。 -/
noncomputable def mwRank (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℕ :=
  (Module.rank ℤ (WeierstrassCurve.Affine.Point W)).toNat

/-! ## 桥引理：显式无限阶点 ⟹ 秩 ≥ 1 -/

/-- 若 `P` 在交换群 `M` 上无限阶，则 `M` 作为 `ℤ`-模的秩 `≥ 1`。

旧地基里这是公理 `rank_ge_one_of_infinite_point`；新地基里它就是定理：
`n ↦ n • P` 给出单射 `ℤ →ₗ M`，而 `Module.one_le_rank_iff` 说
单射 `R →ₗ M` 的存在性恰好等价于 `1 ≤ rank`。 -/
theorem one_le_rank_of_infinite_order {M : Type*} [AddCommGroup M]
    (P : M) (hP : ∀ n : ℤ, n • P = 0 → n = 0) :
    1 ≤ Module.rank ℤ M := by
  rw [Module.one_le_rank_iff]
  refine ⟨{ toFun := fun n => n • P
            map_add' := fun a b => add_smul a b P
            map_smul' := fun m n => mul_smul m n P }, ?_⟩
  intro a b hab
  have h0 : (a - b) • P = 0 := by
    rw [sub_smul]
    have hab' : a • P = b • P := hab
    rw [hab', sub_self]
  have hz : a - b = 0 := hP (a - b) h0
  omega

/-- 曲线版：`W(ℚ)` 上一个无限阶点 ⟹ `1 ≤ mwRankCard W`。 -/
theorem one_le_mwRankCard_of_infinite_order (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : WeierstrassCurve.Affine.Point W) (hP : ∀ n : ℤ, n • P = 0 → n = 0) :
    1 ≤ mwRankCard W :=
  one_le_rank_of_infinite_order P hP

/-- `ℕ` 值版本，附带有限秩前提（该前提即 Mordell–Weil 有限生成，当前未证）。 -/
theorem one_le_mwRank_of_infinite_order (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : WeierstrassCurve.Affine.Point W) (hP : ∀ n : ℤ, n • P = 0 → n = 0)
    (hfin : Module.rank ℤ (WeierstrassCurve.Affine.Point W) < Cardinal.aleph0) :
    1 ≤ mwRank W := by
  have h1 := one_le_rank_of_infinite_order P hP
  have h2 := Cardinal.toNat_le_toNat h1 hfin
  simpa [mwRank] using h2

end BSD.Found

