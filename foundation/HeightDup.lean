/-
Copyright (c) 2026. All rights reserved.

# 准倍增：`4·h(Q) − C ≤ h(Q+Q)`

## 这是什么

`HeightDescent.HeightEst.dup` 那条 `4 * h Q - C ≤ h (Q + Q)` 的 Lean 实体。
`h = logHeight₁ ∘ x`。这一步是"高度下降"的下坡方向：它说倍增**不会**把高度摔掉
超过一个可加常数，这是 Mordell–Weil 下降论证（Silverman VIII.3.1 的反向不等式）里
唯一非平凡的一半。

## 为什么不是"次数 4 的上界"

朴素高度上，`x(2P) = Φ(x)/Ψ(x)` 是既有 4 次分子又有 3 次分母的有理函数。上界
`h(2P) ≤ 4h(P) + C` 是平凡的（`logHeight₁_mul_le` / `_add_le` 直接给）。真正的下界
`4h(P) ≤ h(2P) + C` 需要**分子分母没有公共零点**：否则两者可以同时变小。这里的工具是
Mathlib 的 `Height.logHeight_eval_ge`：只要给出齐次 Bézout 恒等式

    q₀(a,b)·Φ̃(a,b) + q₁(a,b)·Ψ̃(a,b) = a⁷,      q₀'·Φ̃ + q₁'·Ψ̃ = b⁷,

（`Φ̃`、`Ψ̃` 都是 4 次齐次形式，`q` 都是 3 次齐次形式，即 `N = 4, M = 3, M+N = 7`），
就有 `N·h(P) ≤ h(2P) + const`。系数分母都是 389（曲线的导子），这不是巧合：
`Res_b(Φ̃, Ψ̃) = 151321 a¹⁶ = 389²·a¹⁶`。

## 实现口径

Bézout 系数在 ℚ 上带 `1/389`。为了让 `ring` 真能关掉恒等式，本文件把恒等式拆成两层：

* 整系数版 `bezout_a_int` / `bezout_b_int`：`Q·Φ + Q'·Ψ = 389·a⁷`（`ring` 直接过）；
* 有理系数版 `bezout_a` / `bezout_b`：两边乘 `C (1/389)`，只多一步 `C_mul` 收尾。

（`ring` 在 `MvPolynomial` 上只能处理数值系数；`C a * C b` 这类乘积它不会合并，
所以整系数层必须用自然数字面量写，不能写成 `C 389`。）

## 账

本文件零 axiom（只有 `propext, Classical.choice, Quot.sound`）。常数是存在性的
（`logHeight_eval_ge'` + `Classical.choose`，记为 `Cbez`），不是显式的——与 `Bidegree11`
里那条显式 `log 2` 不同。显式常数要算 `mulHeightBound qfun`，留给后续。
-/

import BSD.HeightDescent
import Mathlib.NumberTheory.Height.MvPolynomial

public section

set_option maxHeartbeats 2000000

namespace BSD.HeightDup

open BSD.MordellWeil BSD.HeightNorthcott
open WeierstrassCurve

noncomputable section

/-! ## 一、倍增的坐标公式 -/

/-- **倍增公式**：`x(2P) = (x⁴+4x²−2x+3)/(4x³+4x²−8x+1)`。

推导：`addX x x ℓ = ℓ² − 1 − 2x`，`slope x x y y = (3x²+2x−2)/(2y+1)`，
`(2y+1)² = 4(y²+y)+1 = 4x³+4x²−8x+1`（方程），分子
`(3x²+2x−2)² − (1+2x)(4x³+4x²−8x+1) = x⁴+4x²−2x+3` 是纯多项式恒等式。 -/
theorem dbl_x_eq {x y : ℚ} (h : E389.toAffine.Nonsingular x y)
    (hy : y ≠ E389.toAffine.negY x y) :
    xOf E389
        (WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h)
      = (x ^ 4 + 4 * x ^ 2 - 2 * x + 3) / (4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1) := by
  have heq : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x := by
    have h1 := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at h1
    have h1' : y ^ 2 + y = x ^ 3 + x ^ 2 + -(2 * x) := by simpa [E389] using h1
    rw [h1']
    ring
  have hneg : E389.toAffine.negY x y = -y - 1 := by
    simp [WeierstrassCurve.Affine.negY, E389]
  have hd : 2 * y + 1 ≠ 0 := by
    intro hh
    apply hy
    rw [hneg]
    linarith
  have hd2 : (2 * y + 1) ^ 2 = 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 := by
    nlinarith [heq]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
  show E389.toAffine.addX x x (E389.toAffine.slope x x y y) = _
  have hslope : E389.toAffine.slope x x y y = (3 * x ^ 2 + 2 * x - 2) / (2 * y + 1) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    simp only [E389, WeierstrassCurve.Affine.negY, mul_zero, sub_zero]
    congr 1 <;> ring
  rw [WeierstrassCurve.Affine.addX, hslope]
  simp only [E389, mul_zero, mul_one, add_zero, sub_zero, zero_mul, pow_one]
  rw [div_pow, hd2]
  have hPsi : 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 ≠ 0 := by
    rw [← hd2]
    exact pow_ne_zero 2 hd
  have hnum : (3 * x ^ 2 + 2 * x - 2) ^ 2 =
      (x ^ 4 + 4 * x ^ 2 - 2 * x + 3) +
        (1 + 2 * x) * (4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1) := by ring
  rw [hnum, add_div, mul_div_cancel_right₀ _ hPsi]
  ring

/-! ## 二、齐次形式与 Bézout 恒等式 -/

open MvPolynomial

/-- 二元多项式环 `ℚ[a,b]`（`a = X 0`、`b = X 1`）。 -/
abbrev F2 := MvPolynomial (Fin 2) ℚ

/-- 分子形式 `Φ̃(a,b) = a⁴ + 4a²b² − 2ab³ + 3b⁴`（整系数、4 次齐次）。 -/
def Phi : F2 :=
  (X 0) ^ 4 + 4 * ((X 0) ^ 2 * (X 1) ^ 2) - 2 * ((X 0) * (X 1) ^ 3) + 3 * ((X 1) ^ 4)

/-- 分母形式 `Ψ̃(a,b) = b·(4a³ + 4a²b − 8ab² + b³)`（整系数、4 次齐次，已乘上分母的 `b`）。 -/
def Psi : F2 :=
  4 * ((X 0) ^ 3 * (X 1) ^ 1) + 4 * ((X 0) ^ 2 * (X 1) ^ 2) -
    8 * ((X 0) ^ 1 * (X 1) ^ 3) + (X 1) ^ 4

/-- Bézout 系数的整数化：`389·q₀₀ = 389a³ + 188a²b − 520ab² + 66b³`（3 次齐次）。 -/
def Q00 : F2 :=
  389 * (X 0 ^ 3 * X 1 ^ 0) + 188 * (X 0 ^ 2 * X 1 ^ 1) -
    520 * (X 0 ^ 1 * X 1 ^ 2) + 66 * (X 0 ^ 0 * X 1 ^ 3)

/-- Bézout 系数的整数化：`389·q₀₁ = −47a³ − 212a²b + 108ab² − 198b³`。 -/
def Q01 : F2 :=
  -47 * (X 0 ^ 3 * X 1 ^ 0) - 212 * (X 0 ^ 2 * X 1 ^ 1) +
    108 * (X 0 ^ 1 * X 1 ^ 2) - 198 * (X 0 ^ 0 * X 1 ^ 3)

/-- Bézout 系数的整数化：`389·q₁₀ = −48a²b − 32ab² + 144b³`。 -/
def Q10 : F2 :=
  -48 * (X 0 ^ 2 * X 1 ^ 1) - 32 * (X 0 ^ 1 * X 1 ^ 2) + 144 * (X 0 ^ 0 * X 1 ^ 3)

/-- Bézout 系数的整数化：`389·q₁₁ = 12a³ − 4a²b + 40ab² − 43b³`。 -/
def Q11 : F2 :=
  12 * (X 0 ^ 3 * X 1 ^ 0) - 4 * (X 0 ^ 2 * X 1 ^ 1) +
    40 * (X 0 ^ 1 * X 1 ^ 2) - 43 * (X 0 ^ 0 * X 1 ^ 3)

/-- 有理 Bézout 系数 `q₀₀ = Q00/389`。 -/
def q00 : F2 := C (1 / 389) * Q00

/-- 有理 Bézout 系数 `q₀₁ = Q01/389`。 -/
def q01 : F2 := C (1 / 389) * Q01

/-- 有理 Bézout 系数 `q₁₀ = Q10/389`。 -/
def q10 : F2 := C (1 / 389) * Q10

/-- 有理 Bézout 系数 `q₁₁ = Q11/389`。 -/
def q11 : F2 := C (1 / 389) * Q11

/-- 单项式簇 `C c · a^i b^j` 是 `i+j` 次齐次的。 -/
private lemma isHom_term (c : ℚ) (i j : ℕ) :
    (C c * (X 0 ^ i * X 1 ^ j) : F2).IsHomogeneous (i + j) := by
  have h : (X 0 ^ i * X 1 ^ j : F2).IsHomogeneous (i + j) := by
    simpa [one_mul] using
      (((isHomogeneous_X ℚ (0 : Fin 2)).pow i).mul ((isHomogeneous_X ℚ (1 : Fin 2)).pow j))
  simpa using h.C_mul c

/-- 整系数项 `n · a^i b^j` 是 `i+j` 次齐次的（`n` 写成自然数字面量）。 -/
private lemma hom_num_mul (n : ℕ) (i j : ℕ) :
    ((n : F2) * (X 0 ^ i * X 1 ^ j)).IsHomogeneous (i + j) := by
  have hc : ((n : F2)) = C ((n : ℕ) : ℚ) := (C_eq_coe_nat n).symm
  rw [hc]
  exact isHom_term _ i j

private lemma Q00_hom : Q00.IsHomogeneous 3 := by
  unfold Q00
  exact (((hom_num_mul 389 3 0).add (hom_num_mul 188 2 1)).sub
    (hom_num_mul 520 1 2)).add (hom_num_mul 66 0 3)

private lemma Q01_hom : Q01.IsHomogeneous 3 := by
  unfold Q01
  simpa using (((hom_num_mul 47 3 0).neg.sub (hom_num_mul 212 2 1)).add
    (hom_num_mul 108 1 2)).sub (hom_num_mul 198 0 3)

private lemma Q10_hom : Q10.IsHomogeneous 3 := by
  unfold Q10
  simpa using ((hom_num_mul 48 2 1).neg.sub (hom_num_mul 32 1 2)).add (hom_num_mul 144 0 3)

private lemma Q11_hom : Q11.IsHomogeneous 3 := by
  unfold Q11
  exact (((hom_num_mul 12 3 0).sub (hom_num_mul 4 2 1)).add
    (hom_num_mul 40 1 2)).sub (hom_num_mul 43 0 3)

/-- **Bézout 恒等式（第一式，整系数）**：`Q00·Φ + Q01·Ψ = 389·a⁷`。 -/
theorem bezout_a_int : Q00 * Phi + Q01 * Psi = ((389 : F2)) * X 0 ^ 7 := by
  unfold Q00 Q01 Phi Psi
  ring

/-- **Bézout 恒等式（第二式，整系数）**：`Q10·Φ + Q11·Ψ = 389·b⁷`。 -/
theorem bezout_b_int : Q10 * Phi + Q11 * Psi = ((389 : F2)) * X 1 ^ 7 := by
  unfold Q10 Q11 Phi Psi
  ring

/-- `389`（自然数转进 `ℚ[a,b]`）就是常多项式 `C 389`。 -/
private lemma natCast389 : ((389 : F2)) = C (389 : ℚ) := (C_eq_coe_nat 389).symm

/-- `C (1/389) · (389 · p) = p`。 -/
private lemma inv389_mul_389_mul (p : F2) :
    C (1 / 389) * (((389 : F2)) * p) = p := by
  rw [natCast389, ← mul_assoc, ← C_mul]
  norm_num

/-- **Bézout 恒等式（第一式）**：`q00·Φ + q01·Ψ = a⁷`。 -/
theorem bezout_a : q00 * Phi + q01 * Psi = X 0 ^ 7 := by
  have hfac : q00 * Phi + q01 * Psi = C (1 / 389) * (Q00 * Phi + Q01 * Psi) := by
    unfold q00 q01
    ring
  rw [hfac, bezout_a_int]
  exact inv389_mul_389_mul _

/-- **Bézout 恒等式（第二式）**：`q10·Φ + q11·Ψ = b⁷`。 -/
theorem bezout_b : q10 * Phi + q11 * Psi = X 1 ^ 7 := by
  have hfac : q10 * Phi + q11 * Psi = C (1 / 389) * (Q10 * Phi + Q11 * Psi) := by
    unfold q10 q11
    ring
  rw [hfac, bezout_b_int]
  exact inv389_mul_389_mul _

/-- 系数族 `q : Fin 2 × Fin 2 → ℚ[a,b]`。 -/
def qfun : Fin 2 × Fin 2 → F2 := fun a => (![![q00, q01], ![q10, q11]] : Fin 2 → Fin 2 → F2) a.1 a.2

/-- 形式族 `p : Fin 2 → ℚ[a,b]`，`p₀/p₁ = x(2P)`。 -/
def pfam : Fin 2 → F2 := ![Phi, Psi]

private lemma q00_hom : q00.IsHomogeneous 3 := by
  unfold q00
  exact Q00_hom.C_mul _

private lemma q01_hom : q01.IsHomogeneous 3 := by
  unfold q01
  exact Q01_hom.C_mul _

private lemma q10_hom : q10.IsHomogeneous 3 := by
  unfold q10
  exact Q10_hom.C_mul _

private lemma q11_hom : q11.IsHomogeneous 3 := by
  unfold q11
  exact Q11_hom.C_mul _

private lemma qfun_hom : ∀ a : Fin 2 × Fin 2, (qfun a).IsHomogeneous 3 := by
  rintro ⟨k, j⟩
  fin_cases k <;> fin_cases j <;>
    simp [qfun, q00_hom, q01_hom, q10_hom, q11_hom]

/-! ## 三、高度：`4h(P) − C ≤ h(2P)` -/

/-- **准倍增（一般点，常数参数化）**：若 `C` 满足 `logHeight_eval_ge'` 的规格
（对形式族 `p` 的下界），则 `4h(P) − C ≤ h(2P)`。 -/
theorem dbl_height_ge_of_bound (C : ℝ)
    (hC : ∀ (p : Fin 2 → F2) {x : Fin 2 → ℚ},
      (∀ k, ∑ j, (qfun (k, j)).eval x * (p j).eval x = (x k) ^ (3 + 4)) →
      C + 4 * Height.logHeight x ≤ Height.logHeight (fun j => (p j).eval x))
    {x y : ℚ} (h : E389.toAffine.Nonsingular x y)
    (hy : y ≠ E389.toAffine.negY x y) :
    C + 4 * Height.logHeight₁ x ≤
      Height.logHeight₁ (xOf E389
        (WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h)) := by
  have hsum0 : (∑ j : Fin 2, qfun ((0 : Fin 2), j) * pfam j) = X 0 ^ (3 + 4) := by
    simp only [Fin.sum_univ_two, qfun, pfam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
    exact bezout_a
  have hsum1 : (∑ j : Fin 2, qfun ((1 : Fin 2), j) * pfam j) = X 1 ^ (3 + 4) := by
    simp only [Fin.sum_univ_two, qfun, pfam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
    exact bezout_b
  have hbez : ∀ k : Fin 2, ∑ j : Fin 2, (qfun (k, j)).eval ![x, 1] * (pfam j).eval ![x, 1] =
      (![x, 1] k) ^ (3 + 4) := by
    intro k
    fin_cases k
    · have := congrArg (MvPolynomial.eval ![x, 1]) hsum0
      simpa [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_pow] using this
    · have := congrArg (MvPolynomial.eval ![x, 1]) hsum1
      simpa [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_pow] using this
  have hmain := hC pfam hbez
  -- `hmain : C + 4 * logHeight ![x,1] ≤ logHeight (fun j => (pfam j).eval ![x,1])`
  rw [← Height.logHeight₁_eq_logHeight x] at hmain
  have hval0 : (pfam 0).eval ![x, 1] = x ^ 4 + 4 * x ^ 2 - 2 * x + 3 := by
    simp [pfam, Phi, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hval1 : (pfam 1).eval ![x, 1] = 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 := by
    simp [pfam, Psi, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (fun j : Fin 2 => (pfam j).eval ![x, 1]) = ![x ^ 4 + 4 * x ^ 2 - 2 * x + 3,
    4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1] from by
    funext j
    fin_cases j
    · simpa using hval0
    · simpa using hval1] at hmain
  rw [← Height.logHeight₁_div_eq_logHeight (x ^ 4 + 4 * x ^ 2 - 2 * x + 3)
    (4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1)] at hmain
  rwa [dbl_x_eq h hy]

/-- `Ψ(x) = 4x³+4x²−8x+1` 的根集有限。 -/
private lemma finite_psi_roots :
    {x : ℚ | 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 = 0}.Finite := by
  have hp : (4 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 - 8 * Polynomial.X + 1 :
      Polynomial ℚ) ≠ 0 := by
    intro h
    have h1 := congrArg (fun p : Polynomial ℚ => p.eval 1) h
    norm_num at h1
  have h : {x : ℚ | 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 = 0} =
      {x : ℚ | (4 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 - 8 * Polynomial.X + 1 :
        Polynomial ℚ).IsRoot x} := by
    ext x
    simp [Polynomial.IsRoot]
  rw [h]
  exact Polynomial.finite_setOfPred_isRoot hp

/-- 记 `Ψ` 的根上的 `4h` 的上确界（2-挠点情形的常数）。 -/
def Ctors : ℝ :=
  sSup ((fun x : ℚ => 4 * Height.logHeight₁ x) ''
    {x : ℚ | 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 = 0})

private lemma bddAbove_tors : BddAbove
    ((fun x : ℚ => 4 * Height.logHeight₁ x) ''
      {x : ℚ | 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 = 0}) :=
  (finite_psi_roots.image _).bddAbove

/-- 一元三次 `4x³+4x²−8x+1` 的根上的高度都有界（用于 2-挠点情形）。 -/
private lemma tors_le_Ctors {x : ℚ} (hx : 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 = 0) :
    4 * Height.logHeight₁ x ≤ Ctors :=
  le_csSup bddAbove_tors ⟨x, hx, rfl⟩

/-- **准倍增**：`4·hx(Q) − C ≤ hx(Q+Q)`，常数存在。 -/
theorem exists_dup_const :
    ∃ C : ℝ, ∀ Q : MW389, 4 * hx E389 Q - C ≤ hx E389 (Q + Q) := by
  classical
  obtain ⟨Cbez, hCbez⟩ := Height.logHeight_eval_ge' (K := ℚ) (ι := Fin 2) (ι' := Fin 2)
    (M := 3) (N := 4) (q := qfun) qfun_hom
  refine ⟨max (max (-Cbez) Ctors) 0, ?_⟩
  rintro (_ | ⟨x, y, h⟩)
  · -- `O`：`hx O = 0`、`O + O = O`
    have hO : hx E389 WeierstrassCurve.Affine.Point.zero = 0 := by simp [hx, xOf]
    have hzz : (WeierstrassCurve.Affine.Point.zero + WeierstrassCurve.Affine.Point.zero :
        MW389) = WeierstrassCurve.Affine.Point.zero := rfl
    rw [hzz, hO]
    have hC : (0 : ℝ) ≤ max (max (-Cbez) Ctors) 0 := le_max_right _ _
    linarith
  · by_cases hy : y = E389.toAffine.negY x y
    · -- 2-挠点：`P + P = 0`，且 `x` 是 `Ψ` 的根
      have hzero : (WeierstrassCurve.Affine.Point.some x y h) +
          (WeierstrassCurve.Affine.Point.some x y h) = 0 :=
        WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
      have hPsi0 : 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 = 0 := by
        have heq : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x := by
          have h1 := h.1
          rw [WeierstrassCurve.Affine.equation_iff] at h1
          have h1' : y ^ 2 + y = x ^ 3 + x ^ 2 + -(2 * x) := by simpa [E389] using h1
          rw [h1']
          ring
        have hneg : E389.toAffine.negY x y = -y - 1 := by
          simp [WeierstrassCurve.Affine.negY, E389]
        rw [hneg] at hy
        have h2 : 2 * y + 1 = 0 := by linarith
        nlinarith [heq, h2]
      rw [hzero]
      have hP : hx E389 (WeierstrassCurve.Affine.Point.some x y h) = Height.logHeight₁ x := by
        simp [hx, xOf]
      have hO : hx E389 (0 : MW389) = 0 := by simp [hx, xOf]
      rw [hP, hO]
      have h1 : 4 * Height.logHeight₁ x ≤ Ctors := tors_le_Ctors hPsi0
      have h2 : Ctors ≤ max (max (-Cbez) Ctors) 0 :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    · -- 一般情形
      have hmono : Cbez + 4 * Height.logHeight₁ x ≤
          Height.logHeight₁ (xOf E389 (WeierstrassCurve.Affine.Point.some x y h +
            WeierstrassCurve.Affine.Point.some x y h)) :=
        dbl_height_ge_of_bound Cbez hCbez h hy
      have hP : hx E389 (WeierstrassCurve.Affine.Point.some x y h) = Height.logHeight₁ x := by
        simp [hx, xOf]
      have hQ : hx E389 (WeierstrassCurve.Affine.Point.some x y h +
          WeierstrassCurve.Affine.Point.some x y h) =
          Height.logHeight₁ (xOf E389 (WeierstrassCurve.Affine.Point.some x y h +
            WeierstrassCurve.Affine.Point.some x y h)) := by
        simp [hx]
      rw [hP, hQ]
      have hle : -Cbez ≤ max (max (-Cbez) Ctors) 0 :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      linarith

/-- **合成（`dup` 已实体化版）**：代表系 + `para` ⟹ `Module.Finite ℤ MW389`。

`HeightEst` 的六个字段里，`nonneg`（`hx_nonneg`）、`neg`（`hx_neg`）、`dup`
（本文件的 `exists_dup_const`）都已是定理，只剩 `para`（准平行四边形律，和形式）
一条是假设——它比旧的 `tri₂` 强，但只有它有证明路线（`BSD/ParaAlg.lean` 给代数半）。 -/
theorem mw_finite_of_para
    (S : Finset MW389)
    (hS : ∀ P : MW389, ∃ s ∈ S, ∃ Q : MW389, P = s + Q + Q)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (para : ∀ P Q : MW389, hx E389 (P + Q) + hx E389 (P - Q) ≤
      2 * hx E389 P + 2 * hx E389 Q + C₁)
    {Cs : ℝ} (hCs : 0 ≤ Cs) (hs : ∀ s ∈ S, hx E389 s ≤ Cs) :
    Module.Finite ℤ MW389 := by
  classical
  obtain ⟨C₂, hC₂⟩ := exists_dup_const
  refine HeightDescent.mw_finite_of_height_estimates_hx S hS
    { nonneg := fun P => HeightDescent.hx_nonneg P
      C := max C₁ (max C₂ 0)
      C_nonneg := le_trans (le_max_right C₂ 0) (le_max_right C₁ (max C₂ 0))
      para := ?_
      dup := ?_
      neg := fun P => HeightDescent.hx_neg P } Cs hCs hs
  · intro P Q
    have h1 : C₁ ≤ max C₁ (max C₂ 0) := le_max_left _ _
    linarith [para P Q]
  · intro Q
    have h1 : C₂ ≤ max C₁ (max C₂ 0) :=
      le_trans (le_max_left C₂ 0) (le_max_right C₁ (max C₂ 0))
    linarith [hC₂ Q]

end

end BSD.HeightDup

