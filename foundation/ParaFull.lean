import BSD.ParaProof
import BSD.HeightDup
import Mathlib.NumberTheory.Height.MvPolynomial

/-!
# §37.21 dup 的上界方向：`h_x(2P) ≤ 4 h_x(P) + C`

`para` 只剩 `x₁ = x₂`（即 `Q = ±P`）这一支：此时 `D = (x₁−x₂)² = 0`，`addSubMap` 那条链退化，
`h_x(P+Q) + h_x(P−Q) = h_x(2P)`，必须用倍增的**上界**。

做法：`dbl_x_eq` 给出 `x(2P) = Num/Den`，`Num = x⁴+4x²−2x+3`、`Den = 4x³+4x²−8x+1`。
把这一对看成 `(x, 1)` 的 **4 次齐次**多项式族的取值，喂 `logHeight_eval_le'`（`N = 4`）：

    h_x(2P) = logHeight₁ (Num/Den) = logHeight ⦃Num, Den⦆
            ≤ C + 4 · logHeight ⦃x, 1⦆ = C + 4 · h_x(P)。

系数 4 不是选的：下界 `4h − C ≤ h(2Q)` 已经钉死了同一个 4。
-/

namespace BSD
namespace ParaFull

open BSD.MordellWeil BSD.HeightNorthcott
open WeierstrassCurve Height
open MvPolynomial

/-- 分子 `x⁴+4x²−2x+3` 作为 `(x,1)` 的 4 次齐次多项式。 -/
noncomputable def dupNum : MvPolynomial (Fin 2) ℚ :=
  (X 0) ^ 4 + C 4 * (X 0) ^ 2 * (X 1) ^ 2 - C 2 * X 0 * (X 1) ^ 3 + C 3 * (X 1) ^ 4

/-- 分母 `4x³+4x²−8x+1` 作为 `(x,1)` 的 4 次齐次多项式。 -/
noncomputable def dupDen : MvPolynomial (Fin 2) ℚ :=
  C 4 * (X 0) ^ 3 * (X 1) + C 4 * (X 0) ^ 2 * (X 1) ^ 2 - C 8 * X 0 * (X 1) ^ 3 + (X 1) ^ 4

/-- 多项式族（用 `if` 而非向量，避免 `![…] i` 的投影）。 -/
noncomputable def dupP (i : Fin 2) : MvPolynomial (Fin 2) ℚ :=
  if i = 0 then dupNum else dupDen

lemma dupP_zero : dupP 0 = dupNum := by simp [dupP]
lemma dupP_one : dupP 1 = dupDen := by simp [dupP]

lemma dupNum_homog : dupNum.IsHomogeneous 4 := by
  have h1 : ((X (0 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℚ)).IsHomogeneous 4 :=
    isHomogeneous_X_pow (0 : Fin 2) 4
  have h2 : (C (4 : ℚ) * X (0 : Fin 2) ^ 2 * X (1 : Fin 2) ^ 2 :
      MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 := by
    have h : ((X (0 : Fin 2) ^ 2 * X (1 : Fin 2) ^ 2) : MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 :=
      (isHomogeneous_X_pow (0 : Fin 2) 2).mul (isHomogeneous_X_pow (1 : Fin 2) 2)
    simpa [mul_assoc] using IsHomogeneous.C_mul (R := ℚ) h (4 : ℚ)
  have h3 : (C (2 : ℚ) * X (0 : Fin 2) * X (1 : Fin 2) ^ 3 :
      MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 := by
    have h : ((X (0 : Fin 2) * X (1 : Fin 2) ^ 3) : MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 :=
      (isHomogeneous_X (σ := Fin 2) (R := ℚ) 0).mul (isHomogeneous_X_pow (1 : Fin 2) 3)
    simpa [mul_assoc] using IsHomogeneous.C_mul (R := ℚ) h (2 : ℚ)
  have h4 : (C (3 : ℚ) * X (1 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 := by
    have h : ((X (1 : Fin 2) ^ 4) : MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 :=
      isHomogeneous_X_pow (1 : Fin 2) 4
    simpa using IsHomogeneous.C_mul (R := ℚ) h (3 : ℚ)
  have h5 : ((X (0 : Fin 2) ^ 4 + C (4 : ℚ) * X (0 : Fin 2) ^ 2 * X (1 : Fin 2) ^ 2 -
      C (2 : ℚ) * X (0 : Fin 2) * X (1 : Fin 2) ^ 3) : MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 :=
    (h1.add h2).sub h3
  exact h5.add h4

lemma dupDen_homog : dupDen.IsHomogeneous 4 := by
  have h1 : (C (4 : ℚ) * X (0 : Fin 2) ^ 3 * X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 := by
    have h : ((X (0 : Fin 2) ^ 3 * X (1 : Fin 2)) : MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 :=
      (isHomogeneous_X_pow (0 : Fin 2) 3).mul (isHomogeneous_X (σ := Fin 2) (R := ℚ) 1)
    simpa [mul_assoc] using IsHomogeneous.C_mul (R := ℚ) h (4 : ℚ)
  have h2 : (C (4 : ℚ) * X (0 : Fin 2) ^ 2 * X (1 : Fin 2) ^ 2 :
      MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 := by
    have h : ((X (0 : Fin 2) ^ 2 * X (1 : Fin 2) ^ 2) : MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 :=
      (isHomogeneous_X_pow (0 : Fin 2) 2).mul (isHomogeneous_X_pow (1 : Fin 2) 2)
    simpa [mul_assoc] using IsHomogeneous.C_mul (R := ℚ) h (4 : ℚ)
  have h3 : (C (8 : ℚ) * X (0 : Fin 2) * X (1 : Fin 2) ^ 3 :
      MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 := by
    have h : ((X (0 : Fin 2) * X (1 : Fin 2) ^ 3) : MvPolynomial (Fin 2) ℚ).IsHomogeneous 4 :=
      (isHomogeneous_X (σ := Fin 2) (R := ℚ) 0).mul (isHomogeneous_X_pow (1 : Fin 2) 3)
    simpa [mul_assoc] using IsHomogeneous.C_mul (R := ℚ) h (8 : ℚ)
  have h4 : ((X (1 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℚ)).IsHomogeneous 4 :=
    isHomogeneous_X_pow (1 : Fin 2) 4
  exact ((h1.add h2).sub h3).add h4

lemma dupP_homog : ∀ i, (dupP i).IsHomogeneous 4 := by
  intro i
  fin_cases i
  · dsimp only
    simp only [Fin.reduceFinMk]
    rw [dupP_zero]; exact dupNum_homog
  · dsimp only
    simp only [Fin.reduceFinMk]
    rw [dupP_one]; exact dupDen_homog

/-- 求值：`(dupP j).eval ⦃x,1⦆` 就是 `(Num, Den)`。 -/
lemma dupP_eval (x : ℚ) :
    (fun j : Fin 2 => (dupP j).eval ![x, (1 : ℚ)]) =
      ![x ^ 4 + 4 * x ^ 2 - 2 * x + 3, 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1] := by
  funext j
  fin_cases j
  · simp [dupP, dupNum]
  · simp [dupP, dupDen]

/-!
### 倍增的上界
-/

open BSD.HeightNorthcott in
/-- **`h_x(2P) ≤ 4 h_x(P) + C`**，常数非负。 -/
theorem dup_height_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : MW389, hx E389 (P + P) ≤ 4 * hx E389 P + C := by
  classical
  obtain ⟨C₀, hC₀⟩ := Height.logHeight_eval_le' (K := ℚ) (N := 4) (p := dupP) dupP_homog
  refine ⟨max C₀ 0, le_max_right _ _, ?_⟩
  intro P
  have hC : (0 : ℝ) ≤ max C₀ 0 := le_max_right _ _
  rcases P with (_ | ⟨x, y, h⟩)
  · have hz : (WeierstrassCurve.Affine.Point.zero + WeierstrassCurve.Affine.Point.zero : MW389)
        = WeierstrassCurve.Affine.Point.zero := rfl
    rw [hz, hx_zero]
    linarith [hC]
  · by_cases hy : y = E389.toAffine.negY x y
    · have hz : (WeierstrassCurve.Affine.Point.some x y h +
          WeierstrassCurve.Affine.Point.some x y h : MW389) = WeierstrassCurve.Affine.Point.zero :=
        WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
      rw [hz, hx_zero]
      have hP : 0 ≤ hx E389 (WeierstrassCurve.Affine.Point.some x y h) := by
        rw [hx_some E389 x y h]
        exact Real.log_nonneg (Height.one_le_mulHeight₁ x)
      linarith
    · have hdbl := BSD.HeightDup.dbl_x_eq h hy
      have e1 : hx E389 (WeierstrassCurve.Affine.Point.some x y h +
            WeierstrassCurve.Affine.Point.some x y h)
          = Height.logHeight
              ![x ^ 4 + 4 * x ^ 2 - 2 * x + 3, 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1] := by
        show Height.logHeight₁ (xOf E389 (WeierstrassCurve.Affine.Point.some x y h +
          WeierstrassCurve.Affine.Point.some x y h)) = _
        rw [hdbl, Height.logHeight₁_div_eq_logHeight]
      have e2 : hx E389 (WeierstrassCurve.Affine.Point.some x y h)
          = Height.logHeight ![x, (1 : ℚ)] := by
        rw [hx_some E389 x y h, Height.logHeight₁_eq_logHeight]
      have hb := hC₀ ![x, (1 : ℚ)]
      rw [dupP_eval x] at hb
      rw [e1, e2]
      have hC₀le : C₀ ≤ max C₀ 0 := le_max_left _ _
      have hb' : Height.logHeight
            ![x ^ 4 + 4 * x ^ 2 - 2 * x + 3, 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1]
          ≤ 4 * Height.logHeight ![x, (1 : ℚ)] + max C₀ 0 := by
        have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
        rw [h4] at hb
        linarith
      linarith

/-!
### `hx` 的几条基本性质
-/

open BSD.HeightNorthcott in
theorem hx_nonneg (P : MW389) : 0 ≤ hx E389 P := by
  rcases P with (_ | ⟨x, y, h⟩)
  · simp [hx, xOf]
  · rw [hx_some E389 x y h]
    exact Real.log_nonneg (Height.one_le_mulHeight₁ x)

open BSD.HeightNorthcott in
theorem hx_neg (P : MW389) : hx E389 (-P) = hx E389 P := by
  rw [WeierstrassCurve.Affine.Point.neg_def]
  rcases P with (_ | ⟨x, y, h⟩) <;> simp [hx, xOf, WeierstrassCurve.Affine.Point.neg]

/-!
### `para` 的全量版本：`x₁ = x₂` 的退化支
-/

open BSD.HeightNorthcott in
/-- `x₁ = x₂` 时 `Q = ±P`，两支都归到 `h_x(2P) ≤ 4h_xP + C`。 -/
theorem para_same_x (Cd : ℝ) (hCd : ∀ P : MW389, hx E389 (P + P) ≤ 4 * hx E389 P + Cd)
    (x₁ y₁ x₂ y₂ : ℚ) (h₁ : E389.toAffine.Nonsingular x₁ y₁)
    (h₂ : E389.toAffine.Nonsingular x₂ y₂) (hxx : x₁ = x₂) :
    hx E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) +
      hx E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))
      ≤ 2 * hx E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
        2 * hx E389 (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) + Cd := by
  subst hxx
  -- 两条曲线方程 ⇒ `y₂² + y₂ = y₁² + y₁`
  have heq : y₂ ^ 2 + y₂ = y₁ ^ 2 + y₁ := by
    have e1 := h₁.1
    have e2 := h₂.1
    rw [WeierstrassCurve.Affine.equation_iff] at e1 e2
    simp only [E389] at e1 e2
    linarith
  have hfac : (y₂ - y₁) * (y₂ + y₁ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with hc | hc
  · -- Q = P
    have hy : y₂ = y₁ := by linarith
    subst y₂
    have hQ : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₂ : MW389) =
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by simp
    have hsum : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₂ : MW389) =
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by rw [hQ]
    have hdiff : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₂) : MW389) = 0 := by
      rw [hQ, add_neg_cancel]
    rw [hsum, hdiff, hQ]
    have hz : hx E389 (0 : MW389) = 0 := by
      rw [show (0 : MW389) = WeierstrassCurve.Affine.Point.zero from rfl, hx_zero]
    rw [hz]
    linarith [hCd (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁)]
  · -- Q = −P
    have hnegY : E389.toAffine.negY x₁ y₁ = -y₁ - 1 := by
      simp [WeierstrassCurve.Affine.negY, E389]
    have hy : y₂ = E389.toAffine.negY x₁ y₁ := by rw [hnegY]; linarith
    subst y₂
    have hQ : (WeierstrassCurve.Affine.Point.some x₁ (E389.toAffine.negY x₁ y₁) h₂ : MW389) =
        -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
    have hsum : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₁ (E389.toAffine.negY x₁ y₁) h₂ : MW389) = 0 := by
      rw [hQ, add_neg_cancel]
    have hdiff : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        -(WeierstrassCurve.Affine.Point.some x₁ (E389.toAffine.negY x₁ y₁) h₂) : MW389) =
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by
      rw [hQ, neg_neg]
    rw [hsum, hdiff]
    have hz : hx E389 (0 : MW389) = 0 := by
      rw [show (0 : MW389) = WeierstrassCurve.Affine.Point.zero from rfl, hx_zero]
    rw [hz]
    have hQ2 : hx E389 (WeierstrassCurve.Affine.Point.some x₁ (E389.toAffine.negY x₁ y₁) h₂)
        = hx E389 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) := by rw [hQ, hx_neg]
    rw [hQ2]
    linarith [hCd (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁)]

/-!
### `para` 全量
-/

open BSD.HeightNorthcott in
/-- **`para` 的全量版本**（零 axiom）。 `C := max Cpara Cdup`。 -/
theorem para_all :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : MW389,
      hx E389 (P + Q) + hx E389 (P + -Q) ≤ 2 * hx E389 P + 2 * hx E389 Q + C := by
  classical
  obtain ⟨Cd, hCd0, hCd⟩ := dup_height_upper
  refine ⟨max BSD.ParaProof.Cpara Cd, ?_, ?_⟩
  · exact le_trans BSD.ParaProof.Cpara_nonneg (le_max_left _ _)
  have hCle : BSD.ParaProof.Cpara ≤ max BSD.ParaProof.Cpara Cd := le_max_left _ _
  have hCdle : Cd ≤ max BSD.ParaProof.Cpara Cd := le_max_right _ _
  have hCnn : (0 : ℝ) ≤ max BSD.ParaProof.Cpara Cd :=
    le_trans BSD.ParaProof.Cpara_nonneg hCle
  intro P Q
  rcases P with (_ | ⟨x₁, y₁, h₁⟩)
  · have h1 : (WeierstrassCurve.Affine.Point.zero + Q : MW389) = Q := rfl
    have h2 : (WeierstrassCurve.Affine.Point.zero + -Q : MW389) = -Q := rfl
    rw [h1, h2, hx_neg, hx_zero]
    linarith [hx_nonneg Q]
  rcases Q with (_ | ⟨x₂, y₂, h₂⟩)
  · have h1 : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.zero : MW389) =
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := rfl
    have h0 : (-(WeierstrassCurve.Affine.Point.zero) : MW389) =
        WeierstrassCurve.Affine.Point.zero := rfl
    have h2 : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        -(WeierstrassCurve.Affine.Point.zero) : MW389) =
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by
      rw [h0]
      exact h1
    rw [h1, h2, hx_zero]
    linarith [hCnn]
  · by_cases hxx : x₁ = x₂
    · have h := para_same_x Cd hCd x₁ y₁ x₂ y₂ h₁ h₂ hxx
      linarith
    · have h := BSD.ParaProof.para_of_x_ne h₁ h₂ hxx
      linarith [hCd0]

/-!
### `HeightEst` 的实体
-/

open BSD.HeightNorthcott BSD.HeightDescent in
/-- **`HeightEst` 的实体**：五个字段全是定理，`para` 不再是假设。 -/
noncomputable def heightEst : BSD.HeightDescent.HeightEst (BSD.HeightNorthcott.hx E389) :=
  let Cp := Classical.choose para_all
  let hCp := Classical.choose_spec para_all
  let Cu := Classical.choose BSD.HeightDup.exists_dup_const
  let hCu := Classical.choose_spec BSD.HeightDup.exists_dup_const
  { nonneg := hx_nonneg
    C := Cp + |Cu|
    C_nonneg := by
      have h1 : 0 ≤ Cp := hCp.1
      have h2 : (0 : ℝ) ≤ |Cu| := abs_nonneg _
      linarith
    para := by
      intro P Q
      show hx E389 (P + Q) + hx E389 (P + -Q) ≤
        2 * hx E389 P + 2 * hx E389 Q + (Cp + |Cu|)
      have h := hCp.2 P Q
      have h2 : (0 : ℝ) ≤ |Cu| := abs_nonneg _
      linarith
    dup := by
      intro Q
      have h := hCu Q
      have h1 : Cu ≤ |Cu| := le_abs_self Cu
      have h2 : (0 : ℝ) ≤ Cp := hCp.1
      linarith
    neg := hx_neg }

/-!
### 收口：`mw_finite` 只剩弱 Mordell–Weil
-/

open BSD.HeightNorthcott BSD.HeightDescent in
/-- **`Module.Finite ℤ MW389` 由弱 Mordell–Weil 推出**。

`mw_finite` 这条大 axiom 的内容是：`MW389` 作为 `ℤ`-模有限生成。
本定理把它归约到唯一一条独立的算术输入

    hquot : Finite (MW389 ⧸ 2·MW389)      （2-下降：E(ℚ)/2E(ℚ) 有限，此处 #=4）

其余全部是定理：代表系（`exists_representatives_MW389_of_finite`）、Northcott
（`HeightNorthcott.finite_points`）、高度五性质（`heightEst`，其中 `para` 就是
`para_all`，本文件 §37.21 的实体）。零 axiom。 -/
theorem mw_finite_of_hquot
    (hquot : Finite (MW389 ⧸ TwoTorsionQuotient.twoM MW389)) :
    Module.Finite ℤ MW389 := by
  classical
  obtain ⟨S, hS⟩ := BSD.DescentAssembly.exists_representatives_MW389_of_finite hquot
  refine BSD.HeightDescent.mw_finite_of_height_estimates_hx S hS heightEst
    (∑ s ∈ S, hx E389 s) ?_ ?_
  · exact Finset.sum_nonneg fun s _ => hx_nonneg s
  · intro s hs
    exact Finset.single_le_sum (f := fun t => hx E389 t)
      (fun t _ => hx_nonneg t) hs

end ParaFull
end BSD




