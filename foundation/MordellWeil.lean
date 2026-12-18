/-
Copyright (c) 2026. All rights reserved.

# Mordell–Weil 群对象：389a1 作为真的 `WeierstrassCurve ℚ`，而不是裸 `Type`

## 为什么要这个文件

库里的锚点层（`BSD/EulerSystem.lean`）把曲线写成 `axiom Curve389a1 : Type`，秩写成
`axiom Rank (E : Type) (K : Type) : ℕ`。这不是群也不是对象，`rank ≤ 2` 这条链因此
必须把"2-下降"整个用 axiom 包起来（`SelmerLayer.sel2_rank_bound`）。

Mathlib 里其实有真东西：`WeierstrassCurve.Affine.Point`，椭圆曲线上仿射点集，
带 `AddCommGroup` 实例。本文件把它接上 389a1：

* `E389 : WeierstrassCurve ℚ`，`a = [0, 1, 1, −2, 0]`（真实模型，可计算，非 axiom）；
* `E389_Δ : E389.Δ = 389`（真证，`norm_num`）；
* `instIsEllipticE389 : E389.IsElliptic`（真证）；
* `MW389 := E389.toAffine.Point`，`AddCommGroup MW389`（Mathlib 实例）；
* `two_torsion_eq_zero`：`2 • P = 0 → P = 0`（真证，走切线的垂直判据 + 三次式无有理根）。

## 口径

`E[2](ℚ) = 0` 这一条从今天起是**定理**，不再是 `sel2_rank_bound` 里的一件隐含事。
剩下的最硬一件仍是 Mordell–Weil 有限生成本身（`Module.Finite ℤ MW389`），
那是外部定理，见 §四的挂账说明。
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace BSD.MordellWeil

open WeierstrassCurve

/-! ## 一、模型 -/

/-- 389a1：`y² + y = x³ + x² − 2x`，`a₁ a₂ a₃ a₄ a₆ = 0 1 1 −2 0`。 -/
def E389 : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 1
  a₃ := 1
  a₄ := -2
  a₆ := 0

/-- 判别式：`Δ = 389`（与 PARI `ellinit([0,1,1,-2,0]).disc` 一致）。 -/
theorem E389_Δ : E389.Δ = 389 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, E389]
  norm_num

/-- 389a1 是椭圆曲线（`Δ ≠ 0`）。 -/
instance instIsEllipticE389 : E389.IsElliptic :=
  ⟨by rw [E389_Δ]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-! ## 二、Mordell–Weil 群对象 -/

/-- `MW389`：389a1 在 `ℚ` 上的仿射点集，带 Mathlib 的群结构。 -/
abbrev MW389 : Type := E389.toAffine.Point

instance : AddCommGroup MW389 := inferInstance

instance : Inhabited MW389 := ⟨0⟩

/-! ## 三、`E[2](ℚ) = 0`（真证） -/

/-- 本模型上的 `negY`：`negY x y = −y − 1`（`a₁ = 0`，`a₃ = 1`）。 -/
theorem E389_negY (x y : ℚ) : E389.toAffine.negY x y = -y - 1 := by
  simp [WeierstrassCurve.Affine.negY, E389]

/-- 切线的垂直判据：`P + P = 0` ⟺ `y = negY x y`（即 `2y + a₁x + a₃ = 0`）。 -/
theorem add_self_eq_zero_iff {x y : ℚ} {h : E389.toAffine.Nonsingular x y} :
    (WeierstrassCurve.Affine.Point.some x y h : MW389) +
      WeierstrassCurve.Affine.Point.some x y h = 0 ↔ y = E389.toAffine.negY x y := by
  constructor
  · intro hsum
    by_contra hne
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne] at hsum
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hsum
  · intro hy
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy

/-- 三次式 `4x³ + 4x² − 8x + 1` 无有理根（`E[2]` 的消除就靠这一条）。 -/
theorem cubic_no_rat_root (x : ℚ) : 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 ≠ 0 := by
  intro hx
  set p : ℤ := x.num with hp
  set q : ℕ := x.den with hq
  have hqpos : 0 < q := x.den_pos
  have hqne : (q : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hqpos
    positivity
  have hxq : x = (p : ℚ) / (q : ℚ) := by
    rw [hp, hq]
    exact (Rat.num_div_den x).symm
  rw [hxq] at hx
  field_simp at hx
  ring_nf at hx
  -- hx : 4*p^3 + 4*p^2*q − 8*p*q^2 + q^3 = 0（ℚ 上）
  have hZ : 4 * p ^ 3 + 4 * p ^ 2 * (q : ℤ) - 8 * p * (q : ℤ) ^ 2 + (q : ℤ) ^ 3 = 0 := by
    have hQ : ((4 * p ^ 3 + 4 * p ^ 2 * (q : ℤ) - 8 * p * (q : ℤ) ^ 2 + (q : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
      push_cast
      linear_combination hx
    exact_mod_cast hQ
  have hcop : p.natAbs.Coprime q := x.reduced
  -- `q ∣ 4p³`
  have hqdvd : (q : ℤ) ∣ 4 * p ^ 3 :=
    ⟨-(4 * p ^ 2 - 8 * p * (q : ℤ) + (q : ℤ) ^ 2), by linear_combination hZ⟩
  have hqdvd' : q ∣ 4 := by
    have h1 : q ∣ (4 * p ^ 3).natAbs := by
      have := (Int.natAbs_dvd_natAbs).mpr hqdvd
      simpa using this
    have h2 : q ∣ 4 * p.natAbs ^ 3 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    rw [mul_comm] at h2
    exact (hcop.symm.pow_right 3).dvd_of_dvd_mul_left h2
  -- `p ∣ q³`
  have hpdvd : p ∣ (q : ℤ) ^ 3 :=
    ⟨-(4 * p ^ 2 + 4 * p * (q : ℤ) - 8 * (q : ℤ) ^ 2), by linear_combination hZ⟩
  have hp1 : p.natAbs = 1 := by
    have h1 : p.natAbs ∣ q ^ 3 := by
      have := (Int.natAbs_dvd_natAbs).mpr hpdvd
      simpa using this
    have h2 : p.natAbs ∣ 1 := by
      have hc : Nat.Coprime p.natAbs (q ^ 3) := hcop.pow_right 3
      have hg : p.natAbs ∣ Nat.gcd p.natAbs (q ^ 3) := Nat.dvd_gcd dvd_rfl h1
      rwa [hc.gcd_eq_one] at hg
    exact Nat.dvd_one.mp h2
  have hqle : q ≤ 4 := Nat.le_of_dvd (by norm_num) hqdvd'
  have hpcase : p = 1 ∨ p = -1 := by
    have := Int.natAbs_eq p
    rw [hp1] at this
    simpa using this
  obtain hpv | hpv := hpcase
  · rw [hpv] at hZ
    interval_cases q <;> norm_num at hZ
  · rw [hpv] at hZ
    interval_cases q <;> norm_num at hZ

/-- **`E[2](ℚ) = 0`**：389a1 的 2-挠群共轭于平凡。 -/
theorem two_torsion_eq_zero (P : MW389) (hP : 2 • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [two_nsmul] at hP
    by_contra hne
    have hy : y = E389.toAffine.negY x y :=
      (add_self_eq_zero_iff (h := h)).mp hP
    rw [E389_negY] at hy
    have heq := (WeierstrassCurve.Affine.equation_iff (W := E389.toAffine) x y).mp h.1
    simp only [E389] at heq
    have hc : 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 = 0 := by nlinarith
    exact cubic_no_rat_root x hc

/-! ## 四、剩下的那件硬事：Mordell–Weil 有限生成

到这一步，`E[2](ℚ) = 0` 已经是定理（§三），`E(ℚ)` 也是真的 `AddCommGroup`
（`MW389`，群律由 Mathlib 提供）。`rank ≤ 2` 链条上还剩两件真外部事实：

1. **`E(ℚ)` 有限生成**（Mordell–Weil 定理）—— 本文件以一条 axiom 挂账；
2. `E(ℚ)/2E(ℚ) ↪ Sel₂`（Kummer 单射）—— 仍在 `BSD/SelmerLayer.lean` 一侧是 axiom。

两者与 §三 合起来，账比过去干净：`E[2](ℚ) = 0` + 有限生成 ⟹ 自由部分与挠部分分离，
`#(E(ℚ)/2E(ℚ)) = 2^{rank}` 变成**群论定理**，不再是 `sel2_rank_bound` 里的隐含条款。
要把它在 Lean 里落地，还差有限生成阿贝尔群的结构定理（Smith 标准形）那一段；
本文件先把**对象与秩定义**钉住，让"秩"不再是 `Type → Type → ℕ` 的空气函数。
-/

open scoped TensorProduct

/-- `E(ℚ)` 的秩：`ℚ ⊗_ℤ E(ℚ)` 的 `ℚ`-维数（有限生成时等于自由部分的秩）。 -/
noncomputable def MWRank : ℕ := (Module.rank ℚ (ℚ ⊗[ℤ] MW389)).toNat

/-
**`mw_finite` 已不在本文件挂账。**

§37.21–§37.22 之后，`Module.Finite ℤ MW389` 是**定理**：

  `BSD.MordellWeil.mw_finite`（定义在 `BSD/WeakMW.lean`）
  `:= BSD.ParaFull.mw_finite_of_weakMW weakMW_389`,

其中 `weakMW_389 : Finite (MW389 ⧸ 2·MW389)` 是 `BSD/WeakMWAxiom.lean` 里
唯一的 Mordell–Weil 类公理。使用 `mw_finite` 的文件应当 `import BSD.WeakMW`。
-/

end BSD.MordellWeil
