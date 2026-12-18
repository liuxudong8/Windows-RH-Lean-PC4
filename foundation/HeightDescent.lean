/-
Copyright (c) 2026. All rights reserved.

# 高度下降：把 `hdesc` 从"高度机器"里切出来

## 这是什么

`BSD/DescentAssembly.lean` 把 `mw_finite` 归到三条假设：弱 MW（`E/2E` 有限）、
Northcott（`hfin`）、高度沿 2-下降严格变小（`hdesc`）。本文件做 `hdesc` 这一条。

`hdesc` 的真实数学内容是**两条实值估计**，其余是初等换算：

    (准平行四边形律)  h(P + Q) + h(P − Q) ≤ 2·h(P) + 2·h(Q) + C
    (准倍增)          4·h(Q) − C ≤ h(Q + Q)

**为什么不是加法型准三角**：`|h(P+Q) − hP − hQ| ≤ C` 与准倍增在 `P = Q` 处联立会推出
`h(Q) ≤ C` 全局有界，整个下降空洞。根子是：加法型准三角只对**典范高度** ĥ 成立
（ĥ(2P) = 4ĥ(P) 精确），而这里只有朴素高度 `logHeight₁ ∘ x`。

**为什么是"和形式"而不是旧的 `tri₂`**：单根形式 `h(P+Q) ≤ 2hP + 2hQ + C` 从和形式
丢掉非负项 `h(P−Q)` 即得（`tri₂_upper`），反过来不行；而高度机器（Mathlib 的
`WeierstrassCurve.addSubMap` + `abs_logHeight_addSubMap_sub_two_mul_logHeight_le`）
只能produce对称组合 `(x(P+Q)x(P−Q), x(P+Q)+x(P−Q))` 的高度。所以和形式是唯一
有证明路线、又够用的那一版。代数半见 `BSD/ParaAlg.lean`。

由 `P = s + Q + Q` 与 `h(s) ≤ Cs`：

    h(Q + Q) = h(P + (−s)) ≤ 2·h(P) + 2·h(s) + C   （和形式取 `(P, −s)`，丢掉 `h(P+s) ≥ 0`）
    4·h(Q) ≤ h(Q + Q) + C                          （准倍增）
    ⟹  4·h(Q) ≤ 2·h(P) + 2·Cs + 2C
    ⟹  h(Q) ≤ (h(P) + Cs + C)/2 < h(P) − 1        （只要 h(P) > Cs + C + 2）

比率 1/2 < 1 是关键：下降成立，且余量 > 1，足够付 `⌊·⌋` 取整的 1。

## 边界

`HeightEst` 的 `para` / `dup` / `neg` 里，`nonneg`、`neg`、`dup` 已是定理
（`hx_nonneg`、`hx_neg`、`BSD/HeightDup.lean` 的 `exists_dup_const`），只剩 `para` 一条假设。
本文件证明的是：**这几条一旦给出，`hdesc` 及其 ℕ-版本、与 `hfin` 的对接全部自动成立**，
装配部分零风险。
-/

import BSD.DescentAssembly
import BSD.HeightNorthcott
import Mathlib.Tactic

public section

namespace BSD.HeightDescent

open BSD.MordellWeil BSD.TwoTorsionQuotient BSD.DescentAssembly

variable {h : MW389 → ℝ}

/-- 实值高度上的三条标准性质（因子 2 型准三角 + 准倍增 + 关于 `−` 不变）。 -/
structure HeightEst (h : MW389 → ℝ) where
  /-- 高度非负（`logHeight₁ ∘ x` 满足）。 -/
  nonneg : ∀ P : MW389, 0 ≤ h P
  /-- 常数。 -/
  C : ℝ
  C_nonneg : 0 ≤ C
  /-- **准平行四边形律（和形式）**：`h(P+Q) + h(P−Q) ≤ 2hP + 2hQ + C`。

  这是唯一有证明路线的那一版：Mathlib 的 `WeierstrassCurve.addSubMap` +
  `abs_logHeight_addSubMap_sub_two_mul_logHeight_le` 给的就是对称组合
  `(x(P+Q)x(P−Q), x(P+Q)+x(P−Q))` 的高度，而单根形式（旧的 `tri₂`）拿不到。
  它比 `tri₂` 强，但下降论证只用得到它（见 `tri₂_upper`）。 -/
  para : ∀ P Q : MW389, h (P + Q) + h (P - Q) ≤ 2 * h P + 2 * h Q + C
  /-- 准倍增：`4h(Q) − C ≤ h(Q + Q)`（`BSD/HeightDup.lean` 的 `exists_dup_const`）。 -/
  dup : ∀ Q : MW389, 4 * h Q - C ≤ h (Q + Q)
  /-- 关于取负不变。 -/
  neg : ∀ P : MW389, h (-P) = h P

/-- 从和形式丢非负项得到单根形式：`h(P+Q) ≤ 2hP + 2hQ + C`。 -/
theorem tri₂_upper (E : HeightEst h) (P Q : MW389) :
    h (P + Q) ≤ 2 * h P + 2 * h Q + E.C := by
  have h := E.para P Q
  have h0 := E.nonneg (P - Q)
  linarith

/-- **核心不等式**：`P = s + Q + Q`、`h s ≤ Cs` ⟹ `4·h(Q) ≤ 2·h(P) + 2·Cs + 2C`。 -/
theorem four_mul_height_le (E : HeightEst h) {P s Q : MW389} (hP : P = s + Q + Q)
    {Cs : ℝ} (hs : h s ≤ Cs) :
    4 * h Q ≤ 2 * h P + 2 * Cs + 2 * E.C := by
  have hsum : P + -s = Q + Q := by rw [hP]; abel
  have h2 : h (Q + Q) ≤ 2 * h P + 2 * h s + E.C := by
    have h := tri₂_upper E P (-s)
    rw [hsum, E.neg s] at h
    exact h
  have hdup := E.dup Q
  linarith

/-- **下降步（实值）**：高度超过 `Cs + C + 2` 时，代表系给出的 `Q` 满足 `h(Q) < h(P) − 1`。 -/
theorem hdesc_real (S : Finset MW389)
    (hS : ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q)
    (E : HeightEst h) (Cs : ℝ) (hCs : 0 ≤ Cs) (hs : ∀ s ∈ S, h s ≤ Cs) :
    ∀ P : MW389, Cs + E.C + 2 < h P →
      ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q ∧ h Q < h P - 1 := by
  intro P hP
  obtain ⟨s, hsS, Q, hQ⟩ := hS P
  refine ⟨s, hsS, Q, hQ, ?_⟩
  have h4 := four_mul_height_le E hQ (hs s hsS)
  linarith

/-- ℕ-值高度：`⌊h⌋`。 -/
noncomputable def HN (h : MW389 → ℝ) (P : MW389) : ℕ := Nat.floor (h P)

/-- 下降阈值的整数化。 -/
noncomputable def Bn (Cs C : ℝ) : ℕ := Nat.ceil (Cs + C + 2)

theorem le_Bn (Cs C : ℝ) : Cs + C + 2 ≤ (Bn Cs C : ℝ) := Nat.le_ceil _

/-- **下降步（ℕ-值）**：`hdesc` 在 `HN` 上的形式。 -/
theorem hdesc_nat (S : Finset MW389)
    (hS : ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q)
    (E : HeightEst h) (Cs : ℝ) (hCs : 0 ≤ Cs) (hs : ∀ s ∈ S, h s ≤ Cs) :
    ∀ P : MW389, Bn Cs E.C < HN h P →
      ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q ∧ HN h Q < HN h P := by
  intro P hP
  have hB := le_Bn Cs E.C
  have hhP : Cs + E.C + 2 < h P := by
    have hfloor : (HN h P : ℝ) ≤ h P := Nat.floor_le (E.nonneg P)
    have hcast : (Bn Cs E.C : ℝ) < (HN h P : ℝ) := by exact_mod_cast hP
    linarith
  obtain ⟨s, hsS, Q, hQ, hlt⟩ := hdesc_real S hS E Cs hCs hs P hhP
  refine ⟨s, hsS, Q, hQ, ?_⟩
  have hq : (HN h Q : ℝ) ≤ h Q := Nat.floor_le (E.nonneg Q)
  have hp : h P < (HN h P : ℝ) + 1 := Nat.lt_floor_add_one (h P)
  have hstep : (HN h Q : ℝ) < (HN h P : ℝ) := by linarith
  exact_mod_cast hstep

/-- **Northcott 的换算**：实值高度上的水平集有限 ⟹ `HN` 的水平集有限。 -/
theorem hfin_nat (E : HeightEst h)
    (hfin : ∀ B : ℝ, {P : MW389 | h P ≤ B}.Finite) :
    ∀ B : ℕ, {P : MW389 | HN h P ≤ B}.Finite := by
  intro B
  refine (hfin ((B : ℝ) + 1)).subset ?_
  intro P hP
  simp only [Set.mem_ofPred_eq] at hP ⊢
  have hcast : (HN h P : ℝ) ≤ (B : ℝ) := by exact_mod_cast hP
  have hfloor : (HN h P : ℝ) ≤ h P := Nat.floor_le (E.nonneg P)
  have hlt : h P < (HN h P : ℝ) + 1 := Nat.lt_floor_add_one (h P)
  linarith

/-- **合成**：代表系 + 三条实值性质 + 实值高度上的 Northcott ⟹ `Module.Finite ℤ MW389`。 -/
theorem mw_finite_of_height_estimates
    (S : Finset MW389)
    (hS : ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q)
    (E : HeightEst h) (Cs : ℝ) (hCs : 0 ≤ Cs) (hs : ∀ s ∈ S, h s ≤ Cs)
    (hfin : ∀ B : ℝ, {P : MW389 | h P ≤ B}.Finite) :
    Module.Finite ℤ MW389 :=
  module_finite_of_descent S (HN h) (hfin_nat E hfin) (Bn Cs E.C)
    (hdesc_nat S hS E Cs hCs hs)

/-! ### `hfin` 的 Lean 实体：仿射点上的 Northcott -/

/-- `HeightEst.hfin` 不再需要假设：`logHeight₁ ∘ x` 在 `MW389` 上就是 Northcott 的。 -/
theorem hfin_MW389 (B : ℝ) :
    {P : MW389 | HeightNorthcott.hx E389 P ≤ B}.Finite :=
  HeightNorthcott.finite_points E389 B

/-- **合成（`hfin` 自动版）**：代表系 + `HeightEst (logHeight₁ ∘ x)` + `Cs` 界

    ⟹ `Module.Finite ℤ MW389`。

`mw_finite` 的全部内容只剩：弱 MW（`hquot`）、准三角、准倍增。`hfin` 已由
`BSD/HeightNorthcott.lean` 证明（零 axiom）。 -/
theorem mw_finite_of_height_estimates_hx
    (S : Finset MW389)
    (hS : ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q)
    (E : HeightEst (HeightNorthcott.hx E389)) (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hs : ∀ s ∈ S, HeightNorthcott.hx E389 s ≤ Cs) :
    Module.Finite ℤ MW389 :=
  mw_finite_of_height_estimates S hS E Cs hCs hs (fun B => hfin_MW389 B)

/-- **`HeightEst.nonneg` 的实体**：`logHeight₁` 非负。 -/
theorem hx_nonneg (P : MW389) : 0 ≤ HeightNorthcott.hx E389 P := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [HeightNorthcott.hx, HeightNorthcott.xOf]
  · simp only [HeightNorthcott.hx, HeightNorthcott.xOf]
    exact Height.zero_le_logHeight₁ x

/-- **`HeightEst.neg` 的实体**：`x(−P) = x(P)`，故 `hx` 关于取负不变。 -/
theorem hx_neg (P : MW389) : HeightNorthcott.hx E389 (-P) = HeightNorthcott.hx E389 P := by
  rcases P with _ | ⟨x, y, h⟩
  · show HeightNorthcott.hx E389 (-(0 : MW389)) = HeightNorthcott.hx E389 (0 : MW389)
    simp [HeightNorthcott.hx, HeightNorthcott.xOf]
  · simp [HeightNorthcott.hx, HeightNorthcott.xOf, WeierstrassCurve.Affine.Point.neg_some]

end BSD.HeightDescent

end


