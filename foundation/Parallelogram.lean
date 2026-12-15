/-
Copyright (c) 2026. All rights reserved.

# 近似平行四边形律（合成）

## 这是什么

把三个零件拼成 Stoll 的近似平行四边形律：

1. `BSD/AddSubSym2.lean`：`addSubMap (sym2x P Q) = d² • [x₊x₋ : x₊+x₋ : 1]`；
2. `BSD/Bidegree11.lean`：`h[ab:a+b:1] ≤ h₁a+h₁b+W·log2`（尖）与 `h₁a ≤ h[ab:a+b:1]+W·log2`（反向）；
3. Mathlib `abs_logHeight_addSubMap_sub_two_mul_logHeight_le`：
   `|h(addSubMap x) − 2h(x)| ≤ C₁`（`addSubMap` 是二次映射）。

记 `u = h₁x_P`、`v = h₁x_Q`、`s = h₁x(P+Q) + h₁x(P−Q)`、`mid = [x₊x₋ : x₊+x₋ : 1]`。
由 (1) 有 `h(addSubMap ∘ sym2x P Q) = h(mid)`，于是

    s ≤ 2·h(mid) + 2W·log2                       [反向界 ×2]
      = 2·h(addSubMap ∘ sym2x) + 2W·log2
      ≤ 4·h(sym2x) + 2|C₁| + 2W·log2             [Mathlib]
      ≤ 4(u+v) + 6W·log2 + 2|C₁|                 [正向尖界]

反方向（`s` 的下界）只用正向界与反向界

    u + v ≤ 2h(sym2x) + 2W·log2 ≤ h(mid) + |C₁| + 2W·log2 ≤ s + 3W·log2 + |C₁|.

**诚实口径**：拿到的是 `(u+v) − C ≤ s ≤ 4(u+v) + C`。真正的律是 `s = 2(u+v) + O(1)`，
这里系数损失了一半。差的那一半等价于**水平 0 的反向界** `h₁a ≤ h[ab:a+b:1]`（常数 0）：
我们的反向界常数是 `W·log2`，而逐位看来因子 2 是真的需要（阿基米德位只有 `|a|² ≤ 2|a|N`，
只能开出一个 `|a|`）。这是已知缺口，不是漏做。
-/

import BSD.PointHeight
import Mathlib.NumberTheory.Height.EllipticCurve

public section

namespace WeierstrassCurve

open Height

variable {K : Type*} [Field K] [DecidableEq K] [AdmissibleAbsValues K] (W : WeierstrassCurve K)
variable {x₁ y₁ x₂ y₂ : K}

omit [AdmissibleAbsValues K] [DecidableEq K] in
private lemma vec_swap (a b : K) :
    (![b * a, b + a, 1] : Fin 3 → K) = ![a * b, a + b, 1] := by
  funext i
  fin_cases i <;> simp [mul_comm, add_comm]

omit [AdmissibleAbsValues K] in
/-- `x(P+Q) = addX x₁ x₂ (slope x₁ x₂ y₁ y₂)`：群律 `add` 的定义与 `addX` 在 `x₁ ≠ x₂` 时对齐。 -/
theorem xRep_add_some_left (hx : x₁ ≠ x₂)
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂).xRep 0 =
      W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := fun h => hx h.1
  rw [WeierstrassCurve.Affine.Point.add_some (hxy := hxy),
    WeierstrassCurve.Affine.Point.xRep_some]
  rfl

omit [AdmissibleAbsValues K] in
/-- 同上，`P + (−Q)` 一侧。注意 `Point` 没有 `Sub` 实例，负点要显式走 `neg_some`。 -/
theorem xRep_add_neg_some_left (hx : x₁ ≠ x₂)
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (_h₂ : W.toAffine.Nonsingular x₂ y₂) :
    ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) +
        -(WeierstrassCurve.Affine.Point.some x₂ y₂ _h₂)).xRep 0 =
      W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  exact xRep_add_some_left W hx h₁ _

variable [W.IsElliptic]

/-- **上界一半**：`h(P+Q) + h(P−Q) ≤ 4(h P + h Q) + C`（系数损失见文件头）。 -/
theorem parallelogram_upper :
    ∃ C : ℝ, ∀ (x₁ y₁ x₂ y₂ : K) (_h₁ : W.toAffine.Nonsingular x₁ y₁)
      (_h₂ : W.toAffine.Nonsingular x₂ y₂), x₁ ≠ x₂ →
      Height.logHeight₁ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) +
          Height.logHeight₁
            (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) ≤
        4 * (Height.logHeight₁ x₁ + Height.logHeight₁ x₂) + C := by
  classical
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le (W := W)
  refine ⟨6 * ((totalWeight K : ℝ) * Real.log 2) + 2 * |C₁|, ?_⟩
  intro x₁ y₁ x₂ y₂ h₁ h₂ hx
  -- (1) s ≤ 2 h(mid) + 2Wlog2
  have hs : Height.logHeight₁ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) +
        Height.logHeight₁
          (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) ≤
      2 * Height.logHeight
          (![W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) *
              W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)),
            W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) +
              W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)),
            1] : Fin 3 → K) + 2 * ((totalWeight K : ℝ) * Real.log 2) := by
    have h1' := le_logHeight_three_mul_add
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)))
    have h2' := le_logHeight_three_mul_add
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)))
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
    rw [vec_swap] at h2'
    linarith
  -- (2) h(mid) = h(addSubMap ∘ sym2x) ≤ 2 h(sym2x) + |C₁|
  have hmid : Height.logHeight
        (![W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) *
            W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)),
          W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) +
            W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)),
          1] : Fin 3 → K) ≤
      2 * Height.logHeight
          ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
            (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) + |C₁| := by
    rw [← logHeight_addSubMap_sym2x_eq W hx h₁ h₂]
    have := (abs_le.mp (hC₁ ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
      (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)))).2
    linarith [le_abs_self C₁]
  -- (3) h(sym2x) ≤ u + v + Wlog2
  have hsym : Height.logHeight
        ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
          (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) ≤
      Height.logHeight₁ x₁ + Height.logHeight₁ x₂ + (totalWeight K : ℝ) * Real.log 2 := by
    rw [WeierstrassCurve.Affine.Point.sym2x_some_some (h := h₁) (h' := h₂)]
    linarith [logHeight_three_mul_add_le x₁ x₂]
  linarith

/-- **下界一半**：`h P + h Q ≤ h(P+Q) + h(P−Q) + C`（系数损失见文件头）。 -/
theorem parallelogram_lower :
    ∃ C : ℝ, ∀ (x₁ y₁ x₂ y₂ : K) (_h₁ : W.toAffine.Nonsingular x₁ y₁)
      (_h₂ : W.toAffine.Nonsingular x₂ y₂), x₁ ≠ x₂ →
      Height.logHeight₁ x₁ + Height.logHeight₁ x₂ ≤
        Height.logHeight₁ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) +
            Height.logHeight₁
              (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) +
          C := by
  classical
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le (W := W)
  refine ⟨3 * ((totalWeight K : ℝ) * Real.log 2) + |C₁|, ?_⟩
  intro x₁ y₁ x₂ y₂ h₁ h₂ hx
  -- (a) u + v ≤ 2 h(sym2x) + 2Wlog2
  have hrev : Height.logHeight₁ x₁ + Height.logHeight₁ x₂ ≤
      2 * Height.logHeight
          ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
            (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) +
        2 * ((totalWeight K : ℝ) * Real.log 2) := by
    have h2' := le_logHeight_three_mul_add x₂ x₁
    rw [vec_swap] at h2'
    rw [WeierstrassCurve.Affine.Point.sym2x_some_some (h := h₁) (h' := h₂)]
    linarith [le_logHeight_three_mul_add x₁ x₂]
  -- (b) 2h(sym2x) − |C₁| ≤ h(addSubMap ∘ sym2x)
  have hlow : 2 * Height.logHeight
          ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
            (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) - |C₁| ≤
      Height.logHeight
        (fun i : Fin 3 => (addSubMap W i).eval
          ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
            (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))) := by
    have := (abs_le.mp (hC₁ ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
      (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)))).1
    linarith [le_abs_self C₁]
  have heq : Height.logHeight
        (fun i : Fin 3 => (addSubMap W i).eval
          ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
            (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))) =
      Height.logHeight
        (![W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) *
            W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)),
          W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) +
            W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)),
          1] : Fin 3 → K) :=
    logHeight_addSubMap_sym2x_eq W hx h₁ h₂
  -- (c) h(mid) = h(addSubMap ∘ sym2x) ≤ s + Wlog2
  have hfw : Height.logHeight
        (fun i : Fin 3 => (addSubMap W i).eval
          ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
            (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))) ≤
      Height.logHeight₁ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) +
          Height.logHeight₁
            (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) +
        (totalWeight K : ℝ) * Real.log 2 := by
    rw [logHeight_addSubMap_sym2x_eq W hx h₁ h₂]
    have := logHeight_three_mul_add_le
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)))
    linarith
  linarith [heq]

end WeierstrassCurve

end
