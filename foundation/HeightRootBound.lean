/-
Copyright (c) 2026. All rights reserved.

# 根界：`h x + h y ≤ h(xy, x+y, 1) + C`（§37.18.4 第 2 条）

## 这是什么

`para` 的最后一块。给定两点 x 坐标 `x, y`，要证

    logHeight₁ x + logHeight₁ y  ≤  logHeight ![x*y, x+y, 1] + totalWeight K * log 2

即"两根的高度 ≤ 它们初等对称函数的高度 + 常数"，逐位乘积论证：

* **非阿基米德位**：`max(a,1)·max(b,1) ≤ max(ab, max(a,b), 1)`，**系数 1**。
  两个都 `>1` 时左端 `= ab` 恰好等于右端的一项；
  `a>1≥b` 时 `a = |(a+b) + (−b)| ≤ max(|a+b|, b) ≤ max(|a+b|, 1)`（强三角）。
  这里"`|x|>1 ⟹ |x| ≥ 2`"用不着——那一笔 2 是留给阿基米德位的。
* **阿基米德位**：只能给 `max(a,1)·max(b,1) ≤ 2·max(ab, max(a,b), 1)`，
  那一份 `2` 来自普通三角不等式 `a ≤ |a+b| + b`。`archAbsVal` 有多少个位，就付多少次
  `log 2`，所以常数是 `totalWeight K · log 2`。

局部不等式乘起来取对数即得全局式。整条链只用 `Multiset.prod_map_le_prod_map₀`、
`finprod_le_finprod` 两个积单调性，与 `Height.mulHeight₁_sum_le` 的骨架一致。

## 账

零 axiom。
-/

import Mathlib.NumberTheory.Height.MvPolynomial

public section

set_option maxHeartbeats 1000000

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

open AdmissibleAbsValues Real

/-!
### 逐位不等式
-/

/-- 阿基米德位：`max a 1 · max b 1 ≤ 2 · max(ab, a+b, 1)`（差一个常数因子 2）。 -/
lemma max_mul_max_le_sup_abv (v : AbsoluteValue K ℝ) (x y : K) :
    max (v x) 1 * max (v y) 1 ≤ 2 * ⨆ i : Fin 3, v (![x * y, x + y, 1] i) := by
  set M : ℝ := ⨆ i : Fin 3, v (![x * y, x + y, 1] i) with hM
  have hP : v (x * y) ≤ M := by
    simpa using Finite.le_ciSup_of_le (f := fun i : Fin 3 => v (![x * y, x + y, 1] i))
      (0 : Fin 3) le_rfl
  have hS : v (x + y) ≤ M := by
    simpa using Finite.le_ciSup_of_le (f := fun i : Fin 3 => v (![x * y, x + y, 1] i))
      (1 : Fin 3) le_rfl
  have h1 : (1 : ℝ) ≤ M := by
    simpa using Finite.le_ciSup_of_le (f := fun i : Fin 3 => v (![x * y, x + y, 1] i))
      (2 : Fin 3) le_rfl
  have hAB : v (x * y) = v x * v y := map_mul ..
  rcases le_or_gt (v x) 1 with hx | hx
  · rcases le_or_gt (v y) 1 with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]; nlinarith
    · rw [max_eq_right hx, max_eq_left hy.le, one_mul]
      have e : (x + y) - x = y := by ring
      have hb : v y ≤ M + 1 := by
        calc v y = v ((x + y) - x) := by rw [e]
          _ ≤ v (x + y) + v x := AbsoluteValue.sub_le_add v _ _
          _ ≤ M + 1 := by linarith
      linarith
  · rcases le_or_gt (v y) 1 with hy | hy
    · rw [max_eq_left hx.le, max_eq_right hy, mul_one]
      have e : (x + y) - y = x := by ring
      have hb : v x ≤ M + 1 := by
        calc v x = v ((x + y) - y) := by rw [e]
          _ ≤ v (x + y) + v y := AbsoluteValue.sub_le_add v _ _
          _ ≤ M + 1 := by linarith
      linarith
    · rw [max_eq_left hx.le, max_eq_left hy.le, ← hAB]
      linarith

/-- 非阿基米德位：`max a 1 · max b 1 ≤ max(ab, a+b, 1)`，**系数 1**。 -/
lemma max_mul_max_le_sup_abv_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (x y : K) :
    max (v x) 1 * max (v y) 1 ≤ ⨆ i : Fin 3, v (![x * y, x + y, 1] i) := by
  set M : ℝ := ⨆ i : Fin 3, v (![x * y, x + y, 1] i) with hM
  have hP : v (x * y) ≤ M := by
    simpa using Finite.le_ciSup_of_le (f := fun i : Fin 3 => v (![x * y, x + y, 1] i))
      (0 : Fin 3) le_rfl
  have hS : v (x + y) ≤ M := by
    simpa using Finite.le_ciSup_of_le (f := fun i : Fin 3 => v (![x * y, x + y, 1] i))
      (1 : Fin 3) le_rfl
  have h1 : (1 : ℝ) ≤ M := by
    simpa using Finite.le_ciSup_of_le (f := fun i : Fin 3 => v (![x * y, x + y, 1] i))
      (2 : Fin 3) le_rfl
  have hAB : v (x * y) = v x * v y := map_mul ..
  rcases le_or_gt (v x) 1 with hx | hx
  · rcases le_or_gt (v y) 1 with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]; linarith
    · rw [max_eq_right hx, max_eq_left hy.le, one_mul]
      have e : (x + y) + -x = y := by ring
      calc v y = v ((x + y) + -x) := by rw [e]
        _ ≤ max (v (x + y)) (v (-x)) := hv _ _
        _ ≤ max M 1 := by simp only [AbsoluteValue.map_neg]; exact max_le_max hS hx
        _ ≤ M := max_le le_rfl h1
  · rcases le_or_gt (v y) 1 with hy | hy
    · rw [max_eq_left hx.le, max_eq_right hy, mul_one]
      have e : (x + y) + -y = x := by ring
      calc v x = v ((x + y) + -y) := by rw [e]
        _ ≤ max (v (x + y)) (v (-y)) := hv _ _
        _ ≤ max M 1 := by simp only [AbsoluteValue.map_neg]; exact max_le_max hS hy
        _ ≤ M := max_le le_rfl h1
    · rw [max_eq_left hx.le, max_eq_left hy.le, ← hAB]
      exact hP

/-!
### 全局不等式
-/

open Multiset in
/-- **根界（乘性）**：`h₁ x · h₁ y ≤ 2 ^ totalWeight · h(xy, x+y, 1)`。 -/
theorem mulHeight₁_mul_le_root (x y : K) :
    mulHeight₁ x * mulHeight₁ y ≤
      (2 : ℝ) ^ totalWeight K * mulHeight (fun i : Fin 3 => ![x * y, x + y, 1] i) := by
  classical
  have hne : (fun i : Fin 3 => ![x * y, x + y, 1] i) ≠ 0 := by
    intro h
    have := congrFun h 2
    simp at this
  have hMnn (w : AbsoluteValue K ℝ) : (0 : ℝ) ≤ ⨆ i : Fin 3, w (![x * y, x + y, 1] i) :=
    Real.iSup_nonneg_of_nonnegHomClass w _
  have harch : (archAbsVal.map fun v => max (v x) 1 * max (v y) 1).prod ≤
      (archAbsVal.map fun v => (2 : ℝ) *
        ⨆ i : Fin 3, v (![x * y, x + y, 1] i)).prod :=
    prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun v _ =>
      max_mul_max_le_sup_abv v x y
  have hnonarch :
      (∏ᶠ v : nonarchAbsVal, max (v.val x) 1 * max (v.val y) 1) ≤
        ∏ᶠ v : nonarchAbsVal, ⨆ i : Fin 3, v.val (![x * y, x + y, 1] i) := by
    refine finprod_le_finprod (by fun_prop) (fun _ => by positivity) (by fun_prop) fun v => ?_
    exact max_mul_max_le_sup_abv_of_isNonarchimedean (isNonarchimedean _ v.prop) x y
  have e1 : (archAbsVal.map fun v => max (v x) 1).prod *
        (∏ᶠ v : nonarchAbsVal, max (v.val x) 1) *
        ((archAbsVal.map fun v => max (v y) 1).prod *
          ∏ᶠ v : nonarchAbsVal, max (v.val y) 1) =
      ((archAbsVal.map fun v => max (v x) 1).prod *
        (archAbsVal.map fun v => max (v y) 1).prod) *
        ((∏ᶠ v : nonarchAbsVal, max (v.val x) 1) *
          ∏ᶠ v : nonarchAbsVal, max (v.val y) 1) := by ring
  have hstep : (archAbsVal.map fun v => max (v x) 1).prod *
        (∏ᶠ v : nonarchAbsVal, max (v.val x) 1) *
        ((archAbsVal.map fun v => max (v y) 1).prod *
          ∏ᶠ v : nonarchAbsVal, max (v.val y) 1) =
      (archAbsVal.map fun v => max (v x) 1 * max (v y) 1).prod *
        ∏ᶠ v : nonarchAbsVal, (max (v.val x) 1 * max (v.val y) 1) := by
    rw [e1, ← prod_map_mul, ← finprod_mul_distrib (by fun_prop) (by fun_prop)]
  have htwo : (archAbsVal.map fun _ : AbsoluteValue K ℝ => (2 : ℝ)).prod =
      (2 : ℝ) ^ totalWeight K := by
    simp only [show (fun _ : AbsoluteValue K ℝ => (2 : ℝ)) = Function.const _ 2 from rfl,
      Multiset.map_const, Multiset.prod_replicate, totalWeight]
  have hpos1 : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal, (max (v.val x) 1 * max (v.val y) 1) :=
    finprod_nonneg fun _ => by positivity
  calc mulHeight₁ x * mulHeight₁ y
      = (archAbsVal.map fun v => max (v x) 1).prod *
        (∏ᶠ v : nonarchAbsVal, max (v.val x) 1) *
        ((archAbsVal.map fun v => max (v y) 1).prod *
          ∏ᶠ v : nonarchAbsVal, max (v.val y) 1) := by
        rw [mulHeight₁_eq, mulHeight₁_eq]
    _ = (archAbsVal.map fun v => max (v x) 1 * max (v y) 1).prod *
        ∏ᶠ v : nonarchAbsVal, (max (v.val x) 1 * max (v.val y) 1) := hstep
    _ ≤ (archAbsVal.map fun v => (2 : ℝ) *
          ⨆ i : Fin 3, v (![x * y, x + y, 1] i)).prod *
        ∏ᶠ v : nonarchAbsVal, ⨆ i : Fin 3, v.val (![x * y, x + y, 1] i) :=
        mul_le_mul harch hnonarch hpos1 (Multiset.prod_map_nonneg (s := archAbsVal) (f := fun (v : AbsoluteValue K ℝ) => (2 : ℝ) * ⨆ i : Fin 3, v (![x * y, x + y, 1] i)) fun v _ => mul_nonneg (by norm_num) (hMnn v))
    _ = (2 : ℝ) ^ totalWeight K * mulHeight (fun i : Fin 3 => ![x * y, x + y, 1] i) := by
        rw [mulHeight_eq hne, prod_map_mul, htwo]
        simp only [totalWeight]
        ring

/-- **根界（对数）**：`h x + h y ≤ totalWeight K · log 2 + h(xy, x+y, 1)`。 -/
theorem logHeight₁_mul_le_root (x y : K) :
    logHeight₁ x + logHeight₁ y ≤
      totalWeight K * log 2 + logHeight (fun i : Fin 3 => ![x * y, x + y, 1] i) := by
  have h := mulHeight₁_mul_le_root (K := K) x y
  have hp : 0 < mulHeight₁ x * mulHeight₁ y := by
    have := mulHeight₁_pos x; have := mulHeight₁_pos y; positivity
  calc logHeight₁ x + logHeight₁ y = log (mulHeight₁ x * mulHeight₁ y) := by
        simp only [logHeight₁_eq_log_mulHeight₁]
        rw [← log_mul (by positivity) (by positivity)]
    _ ≤ log ((2 : ℝ) ^ totalWeight K *
          mulHeight (fun i : Fin 3 => ![x * y, x + y, 1] i)) := log_le_log hp h
    _ = totalWeight K * log 2 + logHeight (fun i : Fin 3 => ![x * y, x + y, 1] i) := by
        rw [log_mul (by positivity) (by positivity), log_pow]
        push_cast
        rfl

/-- 常数：`totalWeight K · log 2`。 -/
noncomputable def Croot : ℝ := totalWeight K * log 2

/-- **根界**（带命名常数，`para` 所需的形式）。 -/
theorem logHeight₁_add_le_root (x y : K) :
    logHeight₁ x + logHeight₁ y ≤
      logHeight (fun i : Fin 3 => ![x * y, x + y, 1] i) + Croot (K := K) := by
  rw [Croot]
  linarith [logHeight₁_mul_le_root (K := K) x y]

end Height

end












