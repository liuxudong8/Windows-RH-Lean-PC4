/-
Copyright (c) 2026. All rights reserved.

# 对称函数的高度上界（系数 1）

## 这是什么

`para`（准平行四边形律）的链条是

    hx(P+Q) + hx(P−Q)  ≤  h(x₃x₄, x₃+x₄)  ≤  2·h(x₁x₂, x₁+x₂)  ≤  2(hx₁ + hx₂) + C
      ↑ 根界（未做）          ↑ ParaAlg 投影恒等式 + Stoll   ↑ **本文件**

本文件做最后一格：`logHeight ![x₁x₂, x₁+x₂, 1] ≤ hx₁ + hx₂ + 常数`，**系数必须是 1**。
用 `logHeight₁_mul_le` / `logHeight₁_add_le` 直接拼是系数 2（`h(x₁x₂) ≤ hx₁+hx₂`，
`h(x₁+x₂) ≤ hx₁+hx₂+log2`，再要一次"向量的高度 ≤ 各分量高度之和"），最后链条变成 4，
刚好把下降的比率顶到 1，作废。

## 怎么做到系数 1

张量：`(x₁,1) ⊗ (x₂,1) = (x₁x₂, x₁, x₂, 1)`，而
`Height.logHeight_fun_mul_eq` 给 `h(张量) = hx₁ + hx₂`（**等式**，不是不等式）。
`(x₁x₂, x₁+x₂, 1)` 是这个张量向量经常数矩阵 `A` 的线性像，喂给
`Height.logHeight_linearMap_apply_le`：

    h(A·y) ≤ totalWeight ℚ · log(Nat.card ι) + h(A) + h(y)

`ι = Fin 2 × Fin 2`（`Nat.card = 4`），`A` 的元素只有 0/1，所以 `h(A)` 是个只依赖曲线的
数值常数。总常数 `Csym := totalWeight ℚ · log 4 + h(A)`——没有用 `Classical.choose`，
是显式的（`h(A) = 0` 那条没做完：`⨆ i, v (A i)` 在 Fintype 上的归约不好推，暂留符号）。

## 账

零 axiom（`propext, Classical.choice, Quot.sound`）。
-/

import BSD.ParaAlg
import Mathlib.NumberTheory.Height.MvPolynomial

public section

set_option maxHeartbeats 1000000

namespace BSD.Sym2Height

open BSD.MordellWeil BSD.HeightNorthcott

noncomputable section

/-- 常数矩阵：把张量向量 `(x₁x₂, x₁, x₂, 1)`（下标 `Fin 2 × Fin 2`）送到
`(x₁x₂, x₁+x₂, 1)`。 -/
def A : Fin 3 × (Fin 2 × Fin 2) → ℚ
  | (0, (0, 0)) => 1
  | (1, (0, 1)) => 1
  | (1, (1, 0)) => 1
  | (2, (1, 1)) => 1
  | _ => 0

/-- 常数：`totalWeight ℚ · log 4 + h(A)`。 -/
noncomputable def Csym : ℝ :=
  Height.totalWeight ℚ * Real.log (Nat.card (Fin 2 × Fin 2)) + Height.logHeight A

/-- **对称函数的高度上界**（系数 1）：`h(x₁x₂, x₁+x₂, 1) ≤ hx₁ + hx₂ + Csym`。

路线：张量 `(x₁,1) ⊗ (x₂,1) = (x₁x₂, x₁, x₂, 1)` 的高度恰好是 `hx₁ + hx₂`
（`logHeight_fun_mul_eq`），而 `(x₁x₂, x₁+x₂, 1)` 是它经常数矩阵 `A` 的线性像，
用 `logHeight_linearMap_apply_le` 付 `totalWeight·log(4) + h(A)` 的常数。 -/
theorem sym2_logHeight_le (x₁ x₂ : ℚ) :
    Height.logHeight (fun i : Fin 3 => ![x₁ * x₂, x₁ + x₂, 1] i) ≤
      Height.logHeight₁ x₁ + Height.logHeight₁ x₂ + Csym := by
  classical
  have hu : (![x₁, (1 : ℚ)]) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this
  have hv : (![x₂, (1 : ℚ)]) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this
  have hten : Height.logHeight
      (fun p : Fin 2 × Fin 2 => (![x₁, (1 : ℚ)]) p.1 * (![x₂, (1 : ℚ)]) p.2)
      = Height.logHeight₁ x₁ + Height.logHeight₁ x₂ := by
    rw [Height.logHeight_fun_mul_eq hu hv, Height.logHeight₁_eq_logHeight,
      Height.logHeight₁_eq_logHeight]
  have hlin := Height.logHeight_linearMap_apply_le (K := ℚ) A
    (fun p : Fin 2 × Fin 2 => (![x₁, (1 : ℚ)]) p.1 * (![x₂, (1 : ℚ)]) p.2)
  have heval : (fun j : Fin 3 => ∑ i, A (j, i) *
      ((fun p : Fin 2 × Fin 2 => (![x₁, (1 : ℚ)]) p.1 * (![x₂, (1 : ℚ)]) p.2) i))
      = (fun i : Fin 3 => ![x₁ * x₂, x₁ + x₂, 1] i) := by
    funext j
    fin_cases j <;>
      simp [A, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
  rw [heval, hten] at hlin
  have : Csym = Height.totalWeight ℚ * Real.log (Nat.card (Fin 2 × Fin 2)) +
      Height.logHeight A := rfl
  linarith

end

end BSD.Sym2Height

end
