/-
Copyright (c) 2026. All rights reserved.

# `para` 的装配（`x(P) ≠ x(Q)` 的情形）

## 这是什么

`HeightEst.para` 的实体。三条输入都在手：

* `Height.logHeight₁_add_le_root`（`BSD/HeightRootBound.lean`）：根界，付 `Croot = totalWeight·log 2`；
* `Sym2Height.sym2_logHeight_le`（`BSD/Sym2Height.lean`）：`h(x₁x₂, x₁+x₂, 1) ≤ hx₁+hx₂+Csym`；
* `WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le`（Stoll，Mathlib）：
  `|h(addSubMap (s,t,u)) − 2h(s,t,u)| ≤ C`。

## 关键：`addSubMap` 的变量是**对称函数**

`addSubMap` 的输入不是 `(x₁, x₂, 1)` 而是 `(x₁x₂, x₁+x₂, 1)`（`s := X 0, t := X 1, u := X 2`）。
在 `E389` 上（`b₂=4, b₄=−4, b₆=1, b₈=−3`）代入 `s = x₁x₂, t = x₁+x₂, u = 1` 得

    (x₁²x₂²+4x₁x₂−x₁−x₂+3,  2x₁²x₂+2x₁x₂²+4x₁x₂−4x₁−4x₂+1,  (x₁+x₂)²−4x₁x₂)
      = (D·x₃x₄,  D·(x₃+x₄),  D),      D = (x₁−x₂)²

第三坐标 `t² − 4su` 正好是 `D`——这就是为什么这个映射的变量必须是对称的那一对。
前两个坐标由 `ParaAlg.addsub_prod/addsub_sum` 给出。于是

    h(x₃x₄, x₃+x₄, 1) = h(addSubMap ⦃x₁x₂, x₁+x₂, 1⦆) ≤ 2h(x₁x₂,x₁+x₂,1) + C ≤ 2(hx₁+hx₂+Csym) + C.

整条链：

    hx(P+Q)+hx(P−Q) ≤ h(x₃x₄,x₃+x₄,1) + Croot          ← 根界
                    = h(addSubMap ⦃x₁x₂,x₁+x₂,1⦆)        ← 标度不变 + 上面的恒等式
                    ≤ 2h(x₁x₂,x₁+x₂,1) + Cstoll          ← Stoll
                    ≤ 2(hx₁+hx₂+Csym) + Cstoll           ← 系数 1 上界
                    = 2hx(P)+2hx(Q) + (2Csym+Cstoll)     ← 定义

## 边界

只做 `x₁ ≠ x₂`（于是 `P ≠ ±Q`，两边都是仿射点）。`x₁ = x₂` 时 `Q = ±P`，
链上第一步的 `D = 0` 退化，需要另一条估计 `hx(2P) ≤ 4hxP + C`（dup 的**上界**方向，
现有 `HeightDup` 只有下界）。那一条尚未落地，见 §37.21。

零 axiom。
-/

import BSD.ParaAlg
import BSD.Sym2Height
import BSD.HeightRootBound
import Mathlib.NumberTheory.Height.EllipticCurve

public section

set_option maxHeartbeats 2000000

namespace BSD.ParaProof

open BSD.MordellWeil BSD.HeightNorthcott BSD.ParaAlg
open WeierstrassCurve Height

variable {x₁ y₁ x₂ y₂ : ℚ}

/-- Stoll 常数（取绝对值以保证非负）。 -/
noncomputable def Cstoll : ℝ :=
  |Classical.choose (WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le
    (W := E389) (K := ℚ))|

theorem Cstoll_spec (x : Fin 3 → ℚ) :
    |Height.logHeight (fun i => (WeierstrassCurve.addSubMap E389 i).eval x) -
        2 * Height.logHeight x| ≤ Cstoll := by
  have h := Classical.choose_spec
    (WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le (W := E389) (K := ℚ)) x
  exact le_trans h (le_abs_self _)

theorem Cstoll_nonneg : 0 ≤ Cstoll := abs_nonneg _

/-- `para` 的常数：`2·Csym + Croot + Cstoll`。 -/
noncomputable def Cpara : ℝ := 2 * Sym2Height.Csym + Height.Croot (K := ℚ) + Cstoll

theorem totalWeight_nonneg : (0 : ℝ) ≤ (Height.totalWeight ℚ : ℝ) := Nat.cast_nonneg _

theorem Cpara_nonneg : 0 ≤ Cpara := by
  have h4 : (0 : ℝ) ≤ Real.log (Nat.card (Fin 2 × Fin 2)) := Real.log_nonneg (by norm_num)
  have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : (0 : ℝ) ≤ Height.logHeight Sym2Height.A := Height.logHeight_nonneg _
  simp only [Cpara, Sym2Height.Csym, Height.Croot]
  nlinarith [Cstoll_nonneg, h4, h2, hA, totalWeight_nonneg]

/-- `E389` 的 `b`-不变量（`b₂=4, b₄=−4, b₆=1, b₈=−3`）。 -/
theorem E389_b₂ : E389.b₂ = 4 := by norm_num [E389, WeierstrassCurve.b₂]
theorem E389_b₄ : E389.b₄ = -4 := by norm_num [E389, WeierstrassCurve.b₄]
theorem E389_b₆ : E389.b₆ = 1 := by norm_num [E389, WeierstrassCurve.b₆]
theorem E389_b₈ : E389.b₈ = -3 := by norm_num [E389, WeierstrassCurve.b₈]

/-!
### `addSubMap` 在对称点上的值
-/

/-- **核心恒等式**：`addSubMap` 在 `⦃x₁x₂, x₁+x₂, 1⦆` 上的值 `= D • ⦃x₃x₄, x₃+x₄, 1⦆`，
`D = (x₁−x₂)²`，`x₃ = x(P+Q)`，`x₄ = x(P−Q)`。 -/
theorem addSubMap_eval_eq (h₁ : E389.toAffine.Nonsingular x₁ y₁)
    (h₂ : E389.toAffine.Nonsingular x₂ y₂) (hxne : x₁ ≠ x₂) :
    (fun i : Fin 3 =>
        (WeierstrassCurve.addSubMap E389 i).eval ![x₁ * x₂, x₁ + x₂, (1 : ℚ)])
      = (x₁ - x₂) ^ 2 •
        ![xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) *
            xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)),
          xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) +
            xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)), 1] := by
  generalize h3 : xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) = u₃
  generalize h4 : xOf E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) = u₄
  funext i
  fin_cases i
  · dsimp only
    simp only [Fin.reduceFinMk]
    have h0 : (WeierstrassCurve.addSubMap E389 (0 : Fin 3)).eval
        ![x₁ * x₂, x₁ + x₂, (1 : ℚ)]
        = x₁ ^ 2 * x₂ ^ 2 + 4 * x₁ * x₂ - x₁ - x₂ + 3 := by
      simp [WeierstrassCurve.addSubMap, E389_b₂, E389_b₄, E389_b₆, E389_b₈]
      ring
    have hp : ((x₁ - x₂) ^ 2 • ![u₃ * u₄, u₃ + u₄, (1 : ℚ)]) (0 : Fin 3)
        = (x₁ - x₂) ^ 2 * (u₃ * u₄) := by simp
    rw [hp, h0, ← h3, ← h4]
    exact (addsub_prod h₁ h₂ hxne).symm
  · dsimp only
    simp only [Fin.reduceFinMk]
    have h1' : (WeierstrassCurve.addSubMap E389 (1 : Fin 3)).eval
        ![x₁ * x₂, x₁ + x₂, (1 : ℚ)]
        = 2 * x₁ ^ 2 * x₂ + 2 * x₁ * x₂ ^ 2 + 4 * x₁ * x₂ - 4 * x₁ - 4 * x₂ + 1 := by
      simp [WeierstrassCurve.addSubMap, E389_b₂, E389_b₄, E389_b₆, E389_b₈]
      ring
    have hp : ((x₁ - x₂) ^ 2 • ![u₃ * u₄, u₃ + u₄, (1 : ℚ)]) (1 : Fin 3)
        = (x₁ - x₂) ^ 2 * (u₃ + u₄) := by simp
    rw [hp, h1', ← h3, ← h4]
    exact (addsub_sum h₁ h₂ hxne).symm
  · dsimp only
    simp only [Fin.reduceFinMk]
    have h2' : (WeierstrassCurve.addSubMap E389 (2 : Fin 3)).eval
        ![x₁ * x₂, x₁ + x₂, (1 : ℚ)] = (x₁ - x₂) ^ 2 := by
      simp [WeierstrassCurve.addSubMap, E389_b₂, E389_b₄, E389_b₆, E389_b₈]
      ring
    have hp : ((x₁ - x₂) ^ 2 • ![u₃ * u₄, u₃ + u₄, (1 : ℚ)]) (2 : Fin 3)
        = (x₁ - x₂) ^ 2 * 1 := by simp
    rw [hp, h2']
    ring

/-!
### 主定理
-/

/-- **`para`（`x₁ ≠ x₂` 情形）**。 -/
theorem para_of_x_ne (h₁ : E389.toAffine.Nonsingular x₁ y₁)
    (h₂ : E389.toAffine.Nonsingular x₂ y₂) (hxne : x₁ ≠ x₂) :
    hx E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) +
      hx E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))
      ≤ 2 * hx E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
        2 * hx E389 (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) + Cpara := by
  classical
  set P : MW389 := WeierstrassCurve.Affine.Point.some x₁ y₁ h₁
  set Q : MW389 := WeierstrassCurve.Affine.Point.some x₂ y₂ h₂
  set x₃ : ℚ := xOf E389 (P + Q) with hx₃
  set x₄ : ℚ := xOf E389 (P + -Q) with hx₄
  -- 1. 根界
  have hroot : hx E389 (P + Q) + hx E389 (P + -Q) ≤
      Height.logHeight (fun i : Fin 3 => ![x₃ * x₄, x₃ + x₄, 1] i) +
        Height.Croot (K := ℚ) := by
    have h := Height.logHeight₁_add_le_root (K := ℚ) x₃ x₄
    simpa [hx, hx₃, hx₄] using h
  -- 2. 与 addSubMap 的值相同（标度不变）
  have hscaled : Height.logHeight (fun i : Fin 3 => ![x₃ * x₄, x₃ + x₄, 1] i) =
      Height.logHeight (fun i : Fin 3 =>
        (WeierstrassCurve.addSubMap E389 i).eval ![x₁ * x₂, x₁ + x₂, (1 : ℚ)]) := by
    rw [addSubMap_eval_eq h₁ h₂ hxne]
    exact (Height.logHeight_smul_eq_logHeight
      (fun i : Fin 3 => ![x₃ * x₄, x₃ + x₄, 1] i)
      (pow_ne_zero 2 (sub_ne_zero.mpr hxne))).symm
  -- 3. Stoll
  have hstoll : Height.logHeight (fun i : Fin 3 =>
        (WeierstrassCurve.addSubMap E389 i).eval ![x₁ * x₂, x₁ + x₂, (1 : ℚ)])
      ≤ 2 * Height.logHeight (fun i : Fin 3 => ![x₁ * x₂, x₁ + x₂, (1 : ℚ)] i) +
        Cstoll := by
    have h := (abs_le.mp (Cstoll_spec ![x₁ * x₂, x₁ + x₂, (1 : ℚ)])).2
    linarith
  -- 4. 系数 1 的对称上界
  have hsym : Height.logHeight (fun i : Fin 3 => ![x₁ * x₂, x₁ + x₂, (1 : ℚ)] i) ≤
      Height.logHeight₁ x₁ + Height.logHeight₁ x₂ + Sym2Height.Csym :=
    Sym2Height.sym2_logHeight_le x₁ x₂
  have hP : hx E389 P = Height.logHeight₁ x₁ := hx_some E389 x₁ y₁ h₁
  have hQ : hx E389 Q = Height.logHeight₁ x₂ := hx_some E389 x₂ y₂ h₂
  simp only [Cpara]
  linarith

end BSD.ParaProof

end









