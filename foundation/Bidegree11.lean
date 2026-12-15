/-
Copyright (c) 2026. All rights reserved.

# 尖锐的双次数 (1,1) 界

## 这是什么

对 `x = ![a * b, a + b, 1]`（即射影点 `[ab : a+b : 1]`）证明

    logHeight ![a*b, a+b, 1] ≤ totalWeight K * log 2 + logHeight₁ a + logHeight₁ b

即：**两个点的 x-坐标的"和-积"点，其高度不超过两个高度之和加常数，系数是 1**。

## 为什么系数必须是 1

Stoll 的近似平行四边形律

    |h(P+Q) + h(P−Q) − 2(h P + h Q)| ≤ C

左边第一项就是 `h[ x(P+Q)x(P−Q) : x(P+Q)+x(P−Q) : 1 ]`，而这两个坐标正是
`x(P+Q)·x(P−Q) = c₀/d²`、`x(P+Q)+x(P−Q) = c₁/d²`（见 `BSD/AddSubSym2.lean`）。
要得到 `≤ 2hP + 2hQ + C`，这里必须是 `hP + hQ`，系数各 1。
若用"每个坐标 ≤ h₁+h₂ 再求和"的粗糙做法（先把 `⨆` 拆成两项分别估），得到 `2hP + 2hQ`，
整条链给出 `4(hP+hQ)`，**对下降法无用**。

因此必须逐位估计：对每个位 `v`，直接把 `max(|ab|, |a+b|, 1)` 与
`max(|a|,1)·max(|b|,1)` 比，只在阿基米德位多出因子 `2`（来自 `|a+b| ≤ |a|+|b|`），
再对位求积 —— 这正是 `prod_map_le_prod_map₀`（阿基米德多重集）+ `finprod_le_finprod`
（非阿基米德有限乘积）两步。

## 常数的尖锐性（数值证书）

`certs/check_bideg_constant.py`：4032 个样本（含 389a1 上 `1P…8P`、`1Q…8Q` 之间所有真实
x-坐标对），`logHeight[ab,a+b,1] − (h₁a + h₁b) ≤ log 2` 全部成立，且在 `(a,b) = (1,1)` 处
**恰好取等**（`logHeight[1,2,1] = log 2`）；同时 `h₁a + h₁b` 本身在 1500 个样本上不够
（最大差 0.381）。所以 `log 2` 既充分又是必需的。对 `K = ℚ`，`totalWeight = 1`。
-/

import Mathlib.NumberTheory.Height.Basic

namespace Height

open AdmissibleAbsValues Real Function

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-! ## 一、逐位（局部）估计

三个分量：`v (a*b) = v a * v b`、`v (a+b) ≤ v a + v b`（阿基米德）或 `≤ v a ⊔ v b`
（非阿基米德）、`v 1 = 1`。取 `⨆` 后与 `2 * max(v a) 1 * max(v b) 1`（阿基米德）
或 `max(v a) 1 * max(v b) 1`（非阿基米德）比较。 -/

omit [AdmissibleAbsValues K] in
private lemma iSup_three_le_arch (v : AbsoluteValue K ℝ) (a b : K) :
    ⨆ i : Fin 3, v (![a * b, a + b, 1] i) ≤ 2 * max (v a) 1 * max (v b) 1 := by
  have hA : (1 : ℝ) ≤ max (v a) 1 := le_max_right _ _
  have hB : (1 : ℝ) ≤ max (v b) 1 := le_max_right _ _
  have hva : v a ≤ max (v a) 1 := le_max_left _ _
  have hvb : v b ≤ max (v b) 1 := le_max_left _ _
  have hza : (0 : ℝ) ≤ v a := v.nonneg a
  have hzb : (0 : ℝ) ≤ v b := v.nonneg b
  refine ciSup_le fun i => ?_
  fin_cases i
  · simp
    nlinarith [mul_nonneg hza hzb]
  · simp
    nlinarith [v.add_le a b]
  · simp
    nlinarith

omit [AdmissibleAbsValues K] in
private lemma iSup_three_le_nonarch (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (a b : K) :
    ⨆ i : Fin 3, v (![a * b, a + b, 1] i) ≤ max (v a) 1 * max (v b) 1 := by
  have hA : (1 : ℝ) ≤ max (v a) 1 := le_max_right _ _
  have hB : (1 : ℝ) ≤ max (v b) 1 := le_max_right _ _
  have hva : v a ≤ max (v a) 1 := le_max_left _ _
  have hvb : v b ≤ max (v b) 1 := le_max_left _ _
  have hza : (0 : ℝ) ≤ v a := v.nonneg a
  have hzb : (0 : ℝ) ≤ v b := v.nonneg b
  refine ciSup_le fun i => ?_
  fin_cases i
  · simp
    nlinarith [mul_nonneg hza hzb]
  · simp
    have h1 : v (a + b) ≤ max (v a) (v b) := hv a b
    have h2 : max (v a) (v b) ≤ max (v a) 1 * max (v b) 1 := by
      rw [max_le_iff]
      constructor <;> nlinarith
    linarith
  · simp
    nlinarith

/-! ## 二、退化情形：某个坐标为 0 时高度塌缩成单元素高度 -/

private lemma mulHeight_zero_cons_one (x : K) :
    mulHeight (![0, x, 1] : Fin 3 → K) = mulHeight₁ x := by
  have h : (![0, x, 1] : Fin 3 → K) = Matrix.vecCons 0 (![x, 1] : Fin 2 → K) := rfl
  rw [h, mulHeight_cons_zero, mulHeight₁_eq_mulHeight]

private lemma mulHeight_cons_zero_cons_one (x : K) :
    mulHeight (![x, 0, 1] : Fin 3 → K) = mulHeight₁ x := by
  have h : (![x, 0, 1] : Fin 3 → K) = Matrix.vecCons x (Matrix.vecCons 0 (![1] : Fin 1 → K)) :=
    rfl
  rw [h, mulHeight_cons_cons_zero]
  have h2 : (Matrix.vecCons x (![1] : Fin 1 → K) : Fin 2 → K) = ![x, 1] := rfl
  rw [h2, mulHeight₁_eq_mulHeight]

/-! ## 三、组装：对位求积 -/

/-- 乘法高度的尖锐上界：`[ab : a+b : 1]` 的乘法高度不超过
`2 ^ totalWeight · h₁(a) · h₁(b)`。阿基米德位每处多出因子 `2`，非阿基米德位无损失。 -/
theorem mulHeight_three_mul_add_le (a b : K) :
    mulHeight (![a * b, a + b, 1] : Fin 3 → K) ≤
      2 ^ (totalWeight K) * mulHeight₁ a * mulHeight₁ b := by
  have hX : (![a * b, a + b, 1] : Fin 3 → K) ≠ 0 := by
    intro h
    have h2 := congrFun h 2
    simp at h2
  -- 非阿基米德位的支撑集：`max (v x) 1 ≠ 1` 蕴含 `v x ≠ 1`，故支撑集包含于 `x` 的支撑集
  have hfin_max : ∀ x : K, x ≠ 0 →
      (fun v : nonarchAbsVal => max (v.val x) 1).HasFiniteMulSupport := by
    intro x hx
    refine (hasFiniteMulSupport (x := x) hx).subset ?_
    intro v hv
    have hv' : max (v.val x) 1 ≠ 1 := hv
    rcases lt_trichotomy (v.val x) 1 with h | h | h
    · exact absurd (by rw [max_eq_right h.le]) hv'
    · exact absurd (by rw [h, max_self]) hv'
    · exact ne_of_gt h
  -- 主情形（三个坐标都非零）：`⨆` 的支撑集是三个坐标支撑集的并
  have hfinX : ∀ (a b : K), a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
      (fun v : nonarchAbsVal =>
        ⨆ i : Fin 3, v.val (![a * b, a + b, 1] i)).HasFiniteMulSupport := by
    intro a b ha hb hab
    refine HasFiniteMulSupport.iSup
      (f := fun i (v : nonarchAbsVal) => v.val (![a * b, a + b, 1] i)) ?_
    intro i
    fin_cases i
    · simpa using hasFiniteMulSupport (x := a * b) (mul_ne_zero ha hb)
    · simpa using hasFiniteMulSupport (x := a + b) hab
    · simpa using hasFiniteMulSupport (x := (1 : K)) one_ne_zero
  have h2W : (1 : ℝ) ≤ 2 ^ (totalWeight K) := one_le_pow₀ (by norm_num)
  rcases eq_or_ne a 0 with ha | ha
  · subst ha
    rw [zero_mul, zero_add, mulHeight_zero_cons_one, mulHeight₁_zero, mul_one]
    exact le_mul_of_one_le_left (mulHeight₁_pos b).le h2W
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [mul_zero, add_zero, mulHeight_zero_cons_one, mulHeight₁_zero, mul_one]
    exact le_mul_of_one_le_left (mulHeight₁_pos a).le h2W
  rcases eq_or_ne (a + b) 0 with hab | hab
  · have hb' : b = -a := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hab
    subst hb'
    rw [add_neg_cancel, mulHeight_cons_zero_cons_one]
    calc mulHeight₁ (a * -a) ≤ mulHeight₁ a * mulHeight₁ (-a) := mulHeight₁_mul_le a (-a)
      _ ≤ 2 ^ (totalWeight K) * (mulHeight₁ a * mulHeight₁ (-a)) :=
          le_mul_of_one_le_left (by positivity) h2W
      _ = 2 ^ (totalWeight K) * mulHeight₁ a * mulHeight₁ (-a) := by ring
  have hfinG : (fun v : nonarchAbsVal =>
      max (v.val a) 1 * max (v.val b) 1).HasFiniteMulSupport :=
    (hfin_max a ha).mul (hfin_max b hb)
  have step1 : mulHeight (![a * b, a + b, 1] : Fin 3 → K) ≤
      ((archAbsVal (K := K)).map (fun v => 2 * max (v a) 1 * max (v b) 1)).prod *
        ∏ᶠ v : nonarchAbsVal, (max (v.val a) 1 * max (v.val b) 1) := by
    rw [mulHeight_eq hX]
    refine mul_le_mul ?_ ?_ ?_ ?_
    · exact Multiset.prod_map_le_prod_map₀ _ _
        (fun v _ => iSup_nonneg fun i => v.nonneg _)
        (fun v _ => iSup_three_le_arch v a b)
    · exact finprod_le_finprod (hfinX a b ha hb hab)
        (fun v => iSup_nonneg fun i => v.val.nonneg _) hfinG
        (fun v => iSup_three_le_nonarch v.val (isNonarchimedean _ v.prop) a b)
    · exact finprod_nonneg fun v => iSup_nonneg fun i => v.val.nonneg _
    · exact Multiset.prod_map_nonneg fun v _ => by positivity
  have step2 : ((archAbsVal (K := K)).map (fun v => 2 * max (v a) 1 * max (v b) 1)).prod *
        ∏ᶠ v : nonarchAbsVal, (max (v.val a) 1 * max (v.val b) 1) =
      2 ^ (totalWeight K) * mulHeight₁ a * mulHeight₁ b := by
    rw [mulHeight₁_eq, mulHeight₁_eq, totalWeight,
      finprod_mul_distrib (by fun_prop) (by fun_prop),
      Multiset.prod_map_mul (f := fun v : AbsoluteValue K ℝ => 2 * max (v a) 1)
        (g := fun v => max (v b) 1),
      Multiset.prod_map_mul (f := fun _ : AbsoluteValue K ℝ => (2 : ℝ))
        (g := fun v => max (v a) 1),
      Multiset.map_const', Multiset.prod_replicate]
    ring
  exact step1.trans_eq step2

/-- 对数版本的尖锐上界。 -/
theorem logHeight_three_mul_add_le (a b : K) :
    logHeight (![a * b, a + b, 1] : Fin 3 → K) ≤
      (totalWeight K : ℝ) * log 2 + logHeight₁ a + logHeight₁ b := by
  have hX : (![a * b, a + b, 1] : Fin 3 → K) ≠ 0 := by
    intro h
    have h2 := congrFun h 2
    simp at h2
  have h2pos : (0 : ℝ) < 2 ^ (totalWeight K) := by positivity
  have hA : (0 : ℝ) < mulHeight₁ a := mulHeight₁_pos a
  have hB : (0 : ℝ) < mulHeight₁ b := mulHeight₁_pos b
  have hpos : (0 : ℝ) < mulHeight (![a * b, a + b, 1] : Fin 3 → K) :=
    mulHeight_pos ![a * b, a + b, 1]
  have h1 : Real.log (mulHeight (![a * b, a + b, 1] : Fin 3 → K)) ≤
      Real.log (2 ^ (totalWeight K) * mulHeight₁ a * mulHeight₁ b) :=
    log_le_log hpos (mulHeight_three_mul_add_le a b)
  rw [logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight (![a * b, a + b, 1] : Fin 3 → K))
      ≤ Real.log (2 ^ (totalWeight K) * mulHeight₁ a * mulHeight₁ b) := h1
    _ = (totalWeight K : ℝ) * log 2 + logHeight₁ a + logHeight₁ b := by
        rw [log_mul (by positivity) hB.ne', log_mul h2pos.ne' hA.ne', log_pow,
          ← logHeight₁_eq_log_mulHeight₁, ← logHeight₁_eq_log_mulHeight₁]

end Height
