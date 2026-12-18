/-
Copyright (c) 2026. All rights reserved.

# 高度下降：把 `hdesc` 从"高度机器"里切出来

## 这是什么

`BSD/DescentAssembly.lean` 把 `mw_finite` 归到三条假设：弱 MW（`E/2E` 有限）、
Northcott（`hfin`）、高度沿 2-下降严格变小（`hdesc`）。本文件做 `hdesc` 这一条。

`hdesc` 的真实数学内容是**两条实值估计**，其余是初等换算：

    (准三角)   |h(P + Q) − h(P) − h(Q)| ≤ C
    (准倍增)   4·h(Q) − C ≤ h(Q + Q)          （即 `Q, −Q` 的平行四边形上界 + `h 0 = 0`）

由 `P = s + Q + Q` 与 `h(s) ≤ Cs`：

    h(Q + Q) = h(P + (−s)) ≤ h(P) + h(s) + C   （准三角，取 `(P, −s)`，用 `h(−s) = h(s)`）
    4·h(Q) ≤ h(Q + Q) + C                      （准倍增）
    ⟹  4·h(Q) ≤ h(P) + Cs + 2C
    ⟹  h(Q) < h(P) − 1                         （只要 h(P) > Cs + 2C + 4）

系数 1/4 < 1 是关键：下降成立，且余量 ≥ 3，足够付 `⌊·⌋` 取整的 1。

## 边界

`HeightEst` 的 `tri` / `dup` / `neg` 都还没有 Lean 实体（下一步：用
`BSD/PointHeight.lean` 的 `logHeight_addSubMap_sym2x_le` 与
`BSD/Bidegree11.lean` 的 bidegree (1,1) 界在 `h(P) := logHeight₁ (x P)` 上落地，
`neg` 来自 `x(−P) = x(P)`）。本文件证明的是：**这三条一旦给出，`hdesc` 及其 ℕ-版本、
与 `hfin` 的对接全部自动成立**，装配部分零风险。
-/

import BSD.DescentAssembly
import BSD.HeightNorthcott
import Mathlib.Tactic

public section

namespace BSD.HeightDescent

open BSD.MordellWeil BSD.TwoTorsionQuotient BSD.DescentAssembly

variable {h : MW389 → ℝ}

/-- 实值高度上的三条标准性质（双边准三角 + 准倍增 + 关于 `−` 不变）。 -/
structure HeightEst (h : MW389 → ℝ) where
  /-- 高度非负（`logHeight₁ ∘ x` 满足）。 -/
  nonneg : ∀ P : MW389, 0 ≤ h P
  /-- 常数。 -/
  C : ℝ
  C_nonneg : 0 ≤ C
  /-- 双边准三角不等式（Silverman 的标准形式）。 -/
  tri : ∀ P Q : MW389, |h (P + Q) - h P - h Q| ≤ C
  /-- 准倍增（平行四边形取 `Q, −Q`，用 `h 0 = 0`）。 -/
  dup : ∀ Q : MW389, 4 * h Q - C ≤ h (Q + Q)
  /-- 关于取负不变。 -/
  neg : ∀ P : MW389, h (-P) = h P

theorem tri_upper (E : HeightEst h) (P Q : MW389) : h (P + Q) ≤ h P + h Q + E.C := by
  obtain ⟨-, h2⟩ := abs_le.mp (E.tri P Q)
  linarith

/-- **核心不等式**：`P = s + Q + Q`、`h s ≤ Cs` ⟹ `4·h(Q) ≤ h(P) + Cs + 2C`。 -/
theorem four_mul_height_le (E : HeightEst h) {P s Q : MW389} (hP : P = s + Q + Q)
    {Cs : ℝ} (hs : h s ≤ Cs) :
    4 * h Q ≤ h P + Cs + 2 * E.C := by
  have hsum : P + -s = Q + Q := by rw [hP]; abel
  have h2 : h (Q + Q) ≤ h P + h s + E.C := by
    have h := tri_upper E P (-s)
    rw [hsum, E.neg s] at h
    exact h
  have hdup := E.dup Q
  linarith

/-- **下降步（实值）**：高度超过 `Cs + 2C + 4` 时，代表系给出的 `Q` 满足 `h(Q) < h(P) − 1`。 -/
theorem hdesc_real (S : Finset MW389)
    (hS : ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q)
    (E : HeightEst h) (Cs : ℝ) (hCs : 0 ≤ Cs) (hs : ∀ s ∈ S, h s ≤ Cs) :
    ∀ P : MW389, Cs + 2 * E.C + 4 < h P →
      ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q ∧ h Q < h P - 1 := by
  intro P hP
  obtain ⟨s, hsS, Q, hQ⟩ := hS P
  refine ⟨s, hsS, Q, hQ, ?_⟩
  have h4 := four_mul_height_le E hQ (hs s hsS)
  have hpos : 0 < h P := by linarith [E.C_nonneg]
  linarith

/-- ℕ-值高度：`⌊h⌋`。 -/
noncomputable def HN (h : MW389 → ℝ) (P : MW389) : ℕ := Nat.floor (h P)

/-- 下降阈值的整数化。 -/
noncomputable def Bn (Cs C : ℝ) : ℕ := Nat.ceil (Cs + 2 * C + 4)

theorem le_Bn (Cs C : ℝ) : Cs + 2 * C + 4 ≤ (Bn Cs C : ℝ) := Nat.le_ceil _

/-- **下降步（ℕ-值）**：`hdesc` 在 `HN` 上的形式。 -/
theorem hdesc_nat (S : Finset MW389)
    (hS : ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q)
    (E : HeightEst h) (Cs : ℝ) (hCs : 0 ≤ Cs) (hs : ∀ s ∈ S, h s ≤ Cs) :
    ∀ P : MW389, Bn Cs E.C < HN h P →
      ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q ∧ HN h Q < HN h P := by
  intro P hP
  have hB := le_Bn Cs E.C
  have hhP : Cs + 2 * E.C + 4 < h P := by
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

end BSD.HeightDescent

end


