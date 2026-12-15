/-
Copyright (c) 2026. All rights reserved.

# `addSubMap` 真的算的是 `(x(P+Q)x(P−Q), x(P+Q)+x(P−Q), 1)`

Mathlib 的 `WeierstrassCurve.addSubMap`
（`AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean`）定义了一个 `ℙ²` 的自同态，
docstring 宣称它把 `(x(P)x(Q) : x(P)+x(Q) : 1)` 送到
`(x(P+Q)x(P−Q) : x(P+Q)+x(P−Q) : 1)`，但该文件自己留了 TODO：
"Show that the map really does what it is claimed to do"。本文件把它做掉。

## 为什么这一步是关键

近似平行四边形律的现成机器（`NumberTheory/Height/EllipticCurve.lean`）只给了
`|h(F x) − 2 h(x)| ≤ C`，其中 `F = addSubMap`。要把它翻译成点上的
`|h(P+Q) + h(P−Q) − 2(h P + h Q)| ≤ C`，唯一缺口就是：`F` 作用在
`sym2x P Q = (x_P x_Q, x_P + x_Q, 1)` 上到底是哪三个数。

## 三条标量恒等式

设 `d = x₂ − x₁ ≠ 0`，`ℓ = slope x₁ x₂ y₁ y₂`，`ℓ' = slope x₁ x₂ y₁ (negY x₂ y₂)`，
`x₊ = addX x₁ x₂ ℓ`（即 `x(P+Q)`），`x₋ = addX x₁ x₂ ℓ'`（即 `x(P−Q)`），
`t = x₁+x₂`，`v = x₁x₂`。则

* `(addSubMap W 2).eval (x₁x₂, t, 1) = d²`（公分母）
* `(addSubMap W 1).eval (x₁x₂, t, 1) = x₊ + x₋`
* `(addSubMap W 0).eval (x₁x₂, t, 1) = x₊ · x₋ · d²`

即射影地 `(x₊x₋ : x₊+x₋ : 1) = F (x_P x_Q : x_P+x_Q : 1)`，
`F = addSubMap`——docstring 的断言。

## 证书

符号侧：`certs/check_addsub_identity.py`（sympy）在一般 `(a₁,…,a₆)` 的商环
`ℚ[a,x,y]/(h₁,h₂)` 里把两个差式化成 0，并给出 `linear_combination` 用的余因子
（求和那条是两个常数 `2, 2`；乘积那条见脚本输出）。数值侧：389a1 上 5 组精确有理点对。
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

set_option maxHeartbeats 2000000
-- Fin 3 的具体化简在各分支里用到的 simp 引理不完全一致，逐条核对成本高于收益：
set_option linter.unusedSimpArgs false

namespace WeierstrassCurve

open MvPolynomial

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-! ## 三个分量在一般点上的取值 -/

lemma addSubMap_eval_zero (x : Fin 3 → R) :
    (addSubMap W 0).eval x =
      x 0 ^ 2 - W.b₄ * (x 0 * x 2) - W.b₆ * (x 1 * x 2) - W.b₈ * x 2 ^ 2 := by
  simp only [addSubMap]
  simp
  ring

lemma addSubMap_eval_one (x : Fin 3 → R) :
    (addSubMap W 1).eval x =
      2 * (x 1 * x 0) + W.b₂ * (x 0 * x 2) + W.b₄ * (x 1 * x 2) + W.b₆ * x 2 ^ 2 := by
  simp only [addSubMap]
  simp
  ring

lemma addSubMap_eval_two (x : Fin 3 → R) :
    (addSubMap W 2).eval x = x 1 ^ 2 - 4 * (x 0 * x 2) := by
  simp only [addSubMap]
  simp
  ring

/-! ## 在 `sym2x` 上取值 -/

/-- 第三个分量（公分母）：`(x₂−x₁)²`。 -/
lemma addSubMap_two_eval_sym2x (x₁ x₂ : R) :
    (addSubMap W 2).eval ![x₁ * x₂, x₁ + x₂, (1 : R)] = (x₂ - x₁) ^ 2 := by
  rw [addSubMap_eval_two]
  simp
  ring

/-- 第一个分量（分子）：`x₊x₋ · d²`。 -/
lemma addSubMap_zero_eval_sym2x (x₁ x₂ : R) :
    (addSubMap W 0).eval ![x₁ * x₂, x₁ + x₂, (1 : R)] =
      (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈ := by
  rw [addSubMap_eval_zero]
  simp

/-- 第二个分量（分子）：`x₊ + x₋`。 -/
lemma addSubMap_one_eval_sym2x (x₁ x₂ : R) :
    (addSubMap W 1).eval ![x₁ * x₂, x₁ + x₂, (1 : R)] =
      2 * ((x₁ + x₂) * (x₁ * x₂)) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆ := by
  rw [addSubMap_eval_one]
  simp

/-! ## 几何部分：清分母后的闭形式与求和恒等式 -/

section field

variable {K : Type*} [Field K] [DecidableEq K]
variable (W : WeierstrassCurve K)
variable {x₁ x₂ y₁ y₂ : K}

/-- `addX` 乘上 `d² = (x₂−x₁)²` 之后清掉分母，得到只含 `x_i, y_i` 的多项式。 -/
lemma addX_mul_sq (hx : x₂ - x₁ ≠ 0) :
    W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) * (x₂ - x₁) ^ 2 =
      (y₂ - y₁) ^ 2 + W.a₁ * (y₂ - y₁) * (x₂ - x₁) - (W.a₂ + x₁ + x₂) * (x₂ - x₁) ^ 2 := by
  have hx' : x₁ ≠ x₂ := fun h => hx (by rw [h]; ring)
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx']
  simp only [WeierstrassCurve.Affine.addX]
  field_simp
  ring

/-- 同上，但斜率是 `P − Q` 用的那条（`y₂ ↦ negY x₂ y₂`）。 -/
lemma addX_negY_mul_sq (hx : x₂ - x₁ ≠ 0) :
    W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) *
        (x₂ - x₁) ^ 2 =
      (W.toAffine.negY x₂ y₂ - y₁) ^ 2 + W.a₁ * (W.toAffine.negY x₂ y₂ - y₁) * (x₂ - x₁) -
        (W.a₂ + x₁ + x₂) * (x₂ - x₁) ^ 2 := by
  have hx' : x₁ ≠ x₂ := fun h => hx (by rw [h]; ring)
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx']
  simp only [WeierstrassCurve.Affine.addX]
  field_simp
  ring

/-- **求和恒等式**：`addSubMap` 的第二个分量等于 `(x(P+Q) + x(P−Q)) · d²`。
曲线方程用两次（系数 `2, 2`，这是 sympy 证书给出的余因子）。 -/
lemma addX_add_addX_mul_sq (hx : x₂ - x₁ ≠ 0)
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂) :
    (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) +
        W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) *
        (x₂ - x₁) ^ 2 =
      2 * ((x₁ + x₂) * (x₁ * x₂)) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆ := by
  have e₁ := addX_mul_sq (W := W) (y₁ := y₁) (y₂ := y₂) hx
  have e₂ := addX_negY_mul_sq (W := W) (y₁ := y₁) (y₂ := y₂) hx
  have hh₁ := (WeierstrassCurve.Affine.equation_iff (W := W.toAffine) x₁ y₁).mp h₁
  have hh₂ := (WeierstrassCurve.Affine.equation_iff (W := W.toAffine) x₂ y₂).mp h₂
  have key : (y₂ - y₁) ^ 2 + W.a₁ * (y₂ - y₁) * (x₂ - x₁) - (W.a₂ + x₁ + x₂) * (x₂ - x₁) ^ 2 +
      ((W.toAffine.negY x₂ y₂ - y₁) ^ 2 + W.a₁ * (W.toAffine.negY x₂ y₂ - y₁) * (x₂ - x₁) -
        (W.a₂ + x₁ + x₂) * (x₂ - x₁) ^ 2) =
      2 * ((x₁ + x₂) * (x₁ * x₂)) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆ := by
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.toAffine]
    linear_combination 2 * hh₁ + 2 * hh₂
  have hsum : (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) +
      W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) *
        (x₂ - x₁) ^ 2 =
      2 * ((x₁ + x₂) * (x₁ * x₂)) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆ := by
    rw [add_mul, e₁, e₂]
    exact key
  exact hsum

/-- **乘积恒等式**：`addSubMap` 的第一个分量等于 `x(P+Q) · x(P−Q) · d²`。
余因子由 `certs/check_addsub_identity.py` 在 `ℚ[a,x,y]/(h₁,h₂)` 里算出。 -/
lemma addX_mul_addX_mul_sq (hx : x₂ - x₁ ≠ 0)
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂) :
    W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) *
        W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) *
        (x₂ - x₁) ^ 2 =
      (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈ := by
  have e₁ := addX_mul_sq (W := W) (y₁ := y₁) (y₂ := y₂) hx
  have e₂ := addX_negY_mul_sq (W := W) (y₁ := y₁) (y₂ := y₂) hx
  have hh₁ := (WeierstrassCurve.Affine.equation_iff (W := W.toAffine) x₁ y₁).mp h₁
  have hh₂ := (WeierstrassCurve.Affine.equation_iff (W := W.toAffine) x₂ y₂).mp h₂
  have key : ((y₂ - y₁) ^ 2 + W.a₁ * (y₂ - y₁) * (x₂ - x₁) - (W.a₂ + x₁ + x₂) * (x₂ - x₁) ^ 2) *
      ((W.toAffine.negY x₂ y₂ - y₁) ^ 2 + W.a₁ * (W.toAffine.negY x₂ y₂ - y₁) * (x₂ - x₁) -
        (W.a₂ + x₁ + x₂) * (x₂ - x₁) ^ 2) =
      ((x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈) * (x₂ - x₁) ^ 2 := by
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.toAffine]
    linear_combination
      (W.a₁ ^ 2 * x₁ * x₂ - W.a₁ ^ 2 * x₂ ^ 2 + W.a₁ * W.a₃ * x₁ - W.a₁ * W.a₃ * x₂ +
        W.a₁ * x₁ * y₁ - 2 * W.a₁ * x₂ * y₂ - W.a₂ * x₁ ^ 2 + 4 * W.a₂ * x₁ * x₂ -
        2 * W.a₂ * x₂ ^ 2 + W.a₃ * y₁ - 2 * W.a₃ * y₂ + W.a₄ * x₁ + W.a₆ - x₁ ^ 3 +
        2 * x₁ ^ 2 * x₂ + 2 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3 + y₁ ^ 2 - 2 * y₂ ^ 2) * hh₁ +
      (-W.a₁ ^ 2 * x₁ ^ 2 + W.a₁ ^ 2 * x₁ * x₂ - W.a₁ * W.a₃ * x₁ + W.a₁ * W.a₃ * x₂ +
        W.a₁ * x₂ * y₂ - 4 * W.a₂ * x₁ ^ 2 + 4 * W.a₂ * x₁ * x₂ - W.a₂ * x₂ ^ 2 + W.a₃ * y₂ -
        2 * W.a₄ * x₁ + W.a₄ * x₂ - W.a₆ - 4 * x₁ ^ 3 + 2 * x₁ ^ 2 * x₂ + 2 * x₁ * x₂ ^ 2 -
        x₂ ^ 3 + y₂ ^ 2) * hh₂
  have h4 : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) *
        W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) *
        (x₂ - x₁) ^ 2 * (x₂ - x₁) ^ 2 =
      ((x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈) * (x₂ - x₁) ^ 2 := by
    calc W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) *
          W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) *
          (x₂ - x₁) ^ 2 * (x₂ - x₁) ^ 2
        = (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) * (x₂ - x₁) ^ 2) *
          (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) *
            (x₂ - x₁) ^ 2) := by ring
      _ = ((x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈) * (x₂ - x₁) ^ 2 := by
          rw [e₁, e₂]
          exact key
  exact mul_right_cancel₀ (pow_ne_zero 2 hx) h4

/-- **Stoll 的 TODO（点形式）**：`addSubMap` 作用在 `sym2x P Q` 上，射影地就是
`(x(P+Q)·x(P−Q) : x(P+Q)+x(P−Q) : 1)`。

这里写的是去掉公共因子 `d²` 之前的标量形式：三个分量依次是
`x₊x₋·d²`、`(x₊+x₋)·d²`、`d²`，其中 `x₊ = x(P+Q)`、`x₋ = x(P−Q)` 由 `addX` 给出，
`d = x₂ − x₁`。除以 `d²` 就是射影断言。 -/
theorem addSubMap_sym2x_some_some {x₁ y₁ x₂ y₂ : K} (hx : x₁ ≠ x₂)
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) :
    (fun i : Fin 3 => (addSubMap W i).eval
        ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
          (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))) =
      ![W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) *
          W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) *
          (x₂ - x₁) ^ 2,
        (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) +
          W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) *
          (x₂ - x₁) ^ 2,
        (x₂ - x₁) ^ 2] := by
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have he₁ : W.toAffine.Equation x₁ y₁ :=
    ((WeierstrassCurve.Affine.nonsingular_iff (W := W.toAffine) x₁ y₁).mp h₁).1
  have he₂ : W.toAffine.Equation x₂ y₂ :=
    ((WeierstrassCurve.Affine.nonsingular_iff (W := W.toAffine) x₂ y₂).mp h₂).1
  rw [WeierstrassCurve.Affine.Point.sym2x_some_some (h := h₁) (h' := h₂)]
  funext i
  fin_cases i
  · simp only [Matrix.cons_val_zero, Fin.zero_eta]
    rw [addSubMap_zero_eval_sym2x, addX_mul_addX_mul_sq W hd he₁ he₂]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Fin.zero_eta, Fin.reduceFinMk]
    rw [addSubMap_one_eval_sym2x, addX_add_addX_mul_sq W hd he₁ he₂]
  · simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.reduceFinMk]
    rw [addSubMap_two_eval_sym2x]

end field

end WeierstrassCurve
