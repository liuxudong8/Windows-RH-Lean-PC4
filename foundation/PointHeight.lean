/-
Copyright (c) 2026. All rights reserved.

# 点高度：`sym2x` 的 `addSubMap` 像的高度界

## 这是什么

`BSD/AddSubSym2.lean` 证明了（Stoll 的 TODO）

    addSubMap (sym2x P Q) = d² • ![ x(P+Q)·x(P−Q), x(P+Q)+x(P−Q), 1 ],   d = x_Q − x_P.

`BSD/Bidegree11.lean` 证明了尖锐的 bidegree (1,1) 界

    h[ab : a+b : 1] ≤ h₁(a) + h₁(b) + totalWeight·log 2.

把两件事拼起来：`d²` 是公共因子，在射影高度里直接约掉（`logHeight_smul_eq_logHeight`），
于是

    h(addSubMap ∘ sym2x P Q) = h[x(P+Q)·x(P−Q) : x(P+Q)+x(P−Q) : 1]
                             ≤ h₁(x(P+Q)) + h₁(x(P−Q)) + totalWeight·log 2.

这就是 Stoll 近似平行四边形律里 `h(P+Q) + h(P−Q)` 那一项的上界，系数 1、常数 `log 2`
（`K = ℚ`）。反向（下界）见 `Bidegree11.lean` 的 `le_logHeight_three_mul_add`。

注：这里保留 `[DecidableEq K]`，因为 `Affine.slope` 的**陈述**就要它（`if x₁ = x₂`）。
-/

import BSD.Bidegree11
import BSD.AddSubSym2
import Mathlib.NumberTheory.Height.Projectivization

public section

namespace WeierstrassCurve

open Height

variable {K : Type*} [Field K] [DecidableEq K] [AdmissibleAbsValues K] (W : WeierstrassCurve K)
variable {x₁ y₁ x₂ y₂ : K}

omit [DecidableEq K] [AdmissibleAbsValues K] in
/-- 内部：三个坐标函数（去 `d²` 之前）不为零，因为第三个坐标是 `(x₂−x₁)²`。 -/
private lemma sym2x_addSubMap_ne_zero (hx : x₁ ≠ x₂)
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    (fun i : Fin 3 => (addSubMap W i).eval
        ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
          (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))) ≠ 0 := by
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  intro h
  have hlast := congrFun h 2
  rw [WeierstrassCurve.Affine.Point.sym2x_some_some (h := h₁) (h' := h₂),
    addSubMap_two_eval_sym2x] at hlast
  refine hd (mul_self_eq_zero.mp ?_)
  rwa [pow_two] at hlast

/-- **主定理（Stoll 第 3 条，正向 + `d²` 约掉）**：
`sym2x P Q` 在 `addSubMap` 下的像的高度，不超过 `x(P+Q)`、`x(P−Q)` 两个高度之和加
`totalWeight·log 2`。 -/
theorem logHeight_addSubMap_sym2x_le (hx : x₁ ≠ x₂)
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    Height.logHeight (fun i : Fin 3 => (addSubMap W i).eval
        ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
          (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))) ≤
      (totalWeight K : ℝ) * Real.log 2 +
        Height.logHeight₁ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) +
        Height.logHeight₁
          (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) := by
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [addSubMap_sym2x_some_some W hx h₁ h₂]
  set A : K := W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)
  set B : K := W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))
  have hvec : (![A * B * (x₂ - x₁) ^ 2, (A + B) * (x₂ - x₁) ^ 2, (x₂ - x₁) ^ 2] :
        Fin 3 → K) =
      (x₂ - x₁) ^ 2 • (![A * B, A + B, 1] : Fin 3 → K) := by
    funext i
    fin_cases i <;> simp <;> ring
  rw [hvec, logHeight_smul_eq_logHeight _ (pow_ne_zero 2 hd)]
  exact logHeight_three_mul_add_le A B

/-- 向量层的等式：`addSubMap ∘ sym2x` 的高度 = `[x₊x₋ : x₊+x₋ : 1]` 的高度（`d²` 约掉）。 -/
theorem logHeight_addSubMap_sym2x_eq (hx : x₁ ≠ x₂)
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    Height.logHeight (fun i : Fin 3 => (addSubMap W i).eval
        ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
          (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))) =
      Height.logHeight (![W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) *
            W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)),
          W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) +
            W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)),
          1] : Fin 3 → K) := by
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [addSubMap_sym2x_some_some W hx h₁ h₂]
  set A : K := W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)
  set B : K := W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))
  have hvec : (![A * B * (x₂ - x₁) ^ 2, (A + B) * (x₂ - x₁) ^ 2, (x₂ - x₁) ^ 2] :
        Fin 3 → K) =
      (x₂ - x₁) ^ 2 • (![A * B, A + B, 1] : Fin 3 → K) := by
    funext i
    fin_cases i <;> simp <;> ring
  rw [hvec, logHeight_smul_eq_logHeight _ (pow_ne_zero 2 hd)]

/-- 射影形式：`addSubMap ∘ sym2x` 在 `ℙ²` 上的高度，就是 `[x₊x₋ : x₊+x₋ : 1]` 的（仿射）高度
—— `d²` 在射影化后彻底消失。 -/
theorem proj_logHeight_addSubMap_sym2x (hx : x₁ ≠ x₂)
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    Projectivization.logHeight
        (Projectivization.mk K
          (fun i : Fin 3 => (addSubMap W i).eval
            ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
              (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)))
          (sym2x_addSubMap_ne_zero W hx h₁ h₂)) =
      Height.logHeight (![W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) *
            W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)),
          W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) +
            W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)),
          1] : Fin 3 → K) := by
  rw [Projectivization.logHeight_mk, logHeight_addSubMap_sym2x_eq W hx h₁ h₂]

end WeierstrassCurve

end
