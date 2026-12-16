/-
Copyright (c) 2026. All rights reserved.

# 两下降的群论核：`M[2] = 0` + 有限生成 ⟹ `#(M/2M) = 2^rank`

目标：把「`#(E(ℚ)/2E(ℚ)) = 2^rank`」从 `SelmerLayer.sel2_rank_bound` 那条大 axiom
里拆出来，变成纯群论。

## 已完成（本文件，无 axiom、无 `sorry`）

* `twoM : Submodule ℤ M`：`2M = range (id + id)`，`x ∈ twoM ↔ ∃ y, y + y = x`；
* `mem_twoM_of_nsmul_eq_zero`：`M[2] = 0` 且 `n • x = 0`、`n ≠ 0` ⟹ `x ∈ 2M`。
  **不需要**挠部分有限：对 `n` 强归纳，`n = 2m` 时 `m • x` 是 2-挠故为 0，归约到 `m`；
  `n` 奇时 `x = -(k • x) + -(k • x)`，直接落在 `2M` 里；
* `mem_twoM_of_isOfFinAddOrder`：上一条的 `ℕ` 版接口。

## 未完成（两条待办，见文件末 TODO）

1. `torsion_le_twoM`：`Submodule.torsion ℤ M ≤ 2M`。数学上一行（2 在奇阶有限群上可逆），
   卡在 `ℤ` 标量实例上，不是卡在数学上；
2. `card_quot_twoM`：主定理，需要 PID 结构定理（`M ≅ ℤ^r ⊕ T`）。

## 踩坑记录（重要，别人复算必踩）

`ℤ` 标量在本环境里有两个不同的 `SMul` 实例：
`ZSMul.toSMul`（来自 `AddCommGroup`）与 `Module.toDistribSMul.toSMul`（来自 `Module ℤ M`），
两者**不是 definitional 相等**的。后果：

* 在目标里新写一个字面的 `(a : ℤ) • x` 会挑到 `ZSMul` 实例；
* 而 `Nat.cast_smul_eq_nsmul` / `Int.cast_smul_eq_zsmul` / `neg_smul` 这些引理里的 `•`
  用的是 `Module` 侧实例，于是 `rw` 会报
  “synthesized type class instance is not definitionally equal …”；
* 只在**假设上**做 `rw` 有时能过（实例由该假设固定），在**目标里**几乎必挂。
  所以本文件的定义一律用加法写（`y + y = x`），只在 `ℕ` 标量层面做归纳。
-/

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ZMod.Basic

namespace BSD.TwoTorsionQuotient

set_option linter.style.haveILetI false

open Submodule

variable {M : Type*} [AddCommGroup M] [Module ℤ M]

/-! ## 一、`2M` 与「挠 ⊆ 2M」 -/

/-- `2M`：写成 `range (id + id)`，即 `y ↦ y + y` 的像。 -/
def twoM (M : Type*) [AddCommGroup M] [Module ℤ M] : Submodule ℤ M :=
  LinearMap.range ((LinearMap.id : M →ₗ[ℤ] M) + LinearMap.id)

@[simp]
lemma mem_twoM {x : M} : x ∈ twoM M ↔ ∃ y : M, y + y = x := by
  simp [twoM, LinearMap.mem_range]

/-- 强归纳的算术部分：`n ≠ 0`、`n • x = 0`、`M[2] = 0` ⟹ `x ∈ 2M`。 -/
theorem mem_twoM_of_nsmul_eq_zero (h2 : ∀ y : M, y + y = 0 → y = 0) :
    ∀ (n : ℕ) (x : M), n ≠ 0 → n • x = 0 → x ∈ twoM M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hnx
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · -- `n = k + k`
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hn hk
      have hsplit : k • x + k • x = 0 := by
        rw [← add_nsmul, ← hk]
        exact hnx
      have hkx : k • x = 0 := h2 _ hsplit
      exact ih k (by omega) x hk0 hkx
    · -- `n = 2 * k + 1`
      have hk' : n = k + k + 1 := by omega
      refine mem_twoM.mpr ⟨-(k • x), ?_⟩
      have hneg : -(k • x) + -(k • x) = -((k • x) + (k • x)) := by abel
      rw [hneg]
      have hzero : (k • x + k • x) + x = 0 := by
        have hsplit : n • x = (k • x + k • x) + x := by
          rw [hk', add_nsmul, add_nsmul, one_nsmul]
        rw [← hsplit]
        exact hnx
      exact neg_eq_of_add_eq_zero_right hzero

/-- `ℕ` 版接口：有限阶元素（`AddGroup` 意义下）落在 `2M` 里。 -/
theorem mem_twoM_of_isOfFinAddOrder (h2 : ∀ y : M, y + y = 0 → y = 0)
    {x : M} (hx : IsOfFinAddOrder x) : x ∈ twoM M := by
  obtain ⟨n, hn0, hn⟩ := hx.exists_nsmul_eq_zero
  exact mem_twoM_of_nsmul_eq_zero h2 n x (ne_of_gt hn0) hn

/-- **挠 ⊆ 2M**：`M[2] = 0` 时挠子模落在 `2M` 里。

桥接链条（这一条踩了一串实例坑才走通，别人复算必踩）：
`Submodule.mem_torsion_iff` 给出 `a • x = 0`（`a : ℤ⁰`，`Submonoid.smul` 实例，
其底层 `SMul ℤ M` 是 `Module` 侧的 `DistribMulAction.toDistribSMul`）；
`Submonoid.smul_def` 必须用 `@` 显式传实例才 `rw` 得动（否则 `rw` 会去合成 `ZSMul`
那一支，两边实例不 definitional 相等，直接报 “synthesized type class instance …”）；
再用 `Int.cast_smul_eq_zsmul` 从 `Module` 侧换到 `ZSMul` 侧（注意它给的形状是
`↑↑a`，要先用 `Int.cast_id` 压成 `↑a`）；
最后 `natAbs_nsmul_eq_zero.mpr` 落到 `ℕ` 标量。 -/
theorem torsion_le_twoM (h2 : ∀ y : M, y + y = 0 → y = 0) :
    Submodule.torsion ℤ M ≤ twoM M := by
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff (R := ℤ) (M := M) x).mp hx
  have ha0 : (a : ℤ) ≠ 0 := fun h => (mem_nonZeroDivisors_iff_ne_zero.mp a.2) h
  have haD := ha
  rw [@Submonoid.smul_def ℤ M _ DistribMulAction.toDistribSMul.toSMul (nonZeroDivisors ℤ) a x]
    at haD
  have hb := Int.cast_smul_eq_zsmul ℤ ((a : ℤ)) x
  rw [Int.cast_id] at hb
  have haZ := hb ▸ haD
  have hnat : (a : ℤ).natAbs • x = 0 := natAbs_nsmul_eq_zero.mpr haZ
  have hn0 : (a : ℤ).natAbs ≠ 0 := fun h => ha0 (Int.natAbs_eq_zero.mp h)
  exact mem_twoM_of_nsmul_eq_zero h2 _ x hn0 hnat


/-! ## 二、自由情形：坐标模 2 映射

对自由模 `Q` 与基 `b : Basis ι ℤ Q`，坐标模 2 得满射 `Q → (ι → ZMod 2)`，核恰是 `2Q`，
于是 `Q ⧸ 2Q ≃ (ι → ZMod 2)`，基数为 `2 ^ #ι`。 -/

section ModTwo

variable {Q : Type*} [AddCommGroup Q] [Module ℤ Q]

/-- 相对于基 `b` 的「坐标模 2」映射：`x ↦ (i ↦ bᵢ(x) mod 2)`。 -/
noncomputable def modTwo {ι : Type*} (b : Module.Basis ι ℤ Q) : Q →ₗ[ℤ] (ι → ZMod 2) :=
  LinearMap.pi fun i => (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap.comp (b.coord i)

@[simp]
lemma modTwo_apply {ι : Type*} (b : Module.Basis ι ℤ Q) (x : Q) (i : ι) :
    modTwo b x i = ((b.coord i) x : ZMod 2) := by
  simp [modTwo]

/-- `ZMod 2` 里 `a + a = 0`。 -/
lemma add_self_zmod2 (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 from by decide, zero_mul]

/-- 核：坐标全为偶 ⟺ 落在 `2Q` 里。 -/
lemma mem_ker_modTwo {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ Q) {x : Q} :
    x ∈ (modTwo b).ker ↔ x ∈ twoM Q := by
  classical
  constructor
  · intro hx
    have hd : ∀ i, (2 : ℤ) ∣ b.equivFun x i := by
      intro i
      have h1 : modTwo b x i = 0 := by
        have h := LinearMap.mem_ker.mp hx
        rw [h]; rfl
      rw [modTwo_apply, Module.Basis.coord_apply] at h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h1
    choose d hd using hd
    refine mem_twoM.mpr ⟨b.equivFun.symm d, ?_⟩
    have hy : b.equivFun (b.equivFun.symm d) = d := LinearEquiv.apply_symm_apply _ _
    calc b.equivFun.symm d + b.equivFun.symm d
        = b.equivFun.symm (b.equivFun (b.equivFun.symm d) + b.equivFun (b.equivFun.symm d)) := by
          rw [map_add, LinearEquiv.symm_apply_apply]
      _ = b.equivFun.symm (d + d) := by rw [hy]
      _ = x := by
          rw [← LinearEquiv.symm_apply_apply b.equivFun x]
          congr 1
          funext i
          have hx' := hd i
          show d i + d i = b.equivFun x i
          omega
  · intro hx
    obtain ⟨y, hy⟩ := mem_twoM.mp hx
    subst hy
    rw [LinearMap.mem_ker]
    change modTwo b (y + y) = 0
    funext i
    rw [modTwo_apply, map_add]
    rw [show (((b.coord i) y + (b.coord i) y : ℤ) : ZMod 2)
        = ((b.coord i) y : ZMod 2) + ((b.coord i) y : ZMod 2) from by push_cast; ring]
    exact add_self_zmod2 _

/-- 满射：`ZMod 2` 的每个元素都是某个整数的像。 -/
lemma surjective_modTwo {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ Q) :
    Function.Surjective (modTwo b) := by
  classical
  intro f
  choose c hc using fun i => ZMod.intCast_surjective (n := 2) (f i)
  refine ⟨b.equivFun.symm c, ?_⟩
  have hy : b.equivFun (b.equivFun.symm c) = c := LinearEquiv.apply_symm_apply _ _
  have hrep : ∀ i, (b.repr (b.equivFun.symm c)) i = c i := by
    intro i
    exact (congrFun (Module.Basis.equivFun_apply b (b.equivFun.symm c)) i).symm.trans
      (congrFun hy i)
  funext i
  rw [modTwo_apply, Module.Basis.coord_apply, hrep i]
  exact hc i

/-- 自由情形的主计数：`#(Q/2Q) = 2 ^ #ι`。 -/
theorem card_quot_twoM_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ Q) :
    Nat.card (Q ⧸ twoM Q) = 2 ^ Fintype.card ι := by
  have hker : (modTwo b).ker = twoM Q := by
    ext x
    exact mem_ker_modTwo b
  have e :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective _ (surjective_modTwo b))
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]

/-- 自由有限生成情形：`#(Q/2Q) = 2 ^ finrank`。 -/
theorem card_quot_twoM_of_free [Module.Finite ℤ Q] [Module.Free ℤ Q] :
    Nat.card (Q ⧸ twoM Q) = 2 ^ Module.finrank ℤ Q := by
  rw [card_quot_twoM_basis (Module.Free.chooseBasis ℤ Q),
    Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ Q)]

end ModTwo

/-! ## 三、主定理

一般 `M`：先商掉挠部分（`torsion ≤ 2M`，故 `2M` 在商里原样穿过），商模自由有限生成，
自由情形计数。`rank` 取 `Module.finrank ℤ (M ⧸ torsion ℤ M)`。

## 关键技巧：关掉默认的 ℤ-模实例

`M ⧸ T` 上 `Quotient.module T`（semiring 取 `Int.instRing.toSemiring`）与默认
`AddCommGroup.toIntModule`（取 `Int.instSemiring`）**不是 definitional 相等**，
于是 `T.mkQ : M →ₗ[ℤ] M ⧸ T` 与「默认实例下的 `twoM (M ⧸ T)`」会撞车，
连 `Module.finrank ℤ (M ⧸ T)` 都会解析成默认那一支。

本段用 `attribute [-instance] AddCommGroup.toIntModule` 在 section 内**关掉**那个默认实例，
让 `M ⧸ T` 的 `ℤ`-模结构统一走 mathlib 原生的 `Quotient.module`：
`mkQ` / `QuotientTorsion.instIsTorsionFree` / `free_of_finite_type_torsion_free'`
才能正常合成，`Module.finrank` 也就不再有歧义。
（`M` 自身走的是 hypothesis 实例，是 local instance，优先级更高，不受影响。） -/

section IntModuleInstFix

attribute [-instance] AddCommGroup.toIntModule

theorem card_quot_twoM [Module.Finite ℤ M] (h2 : ∀ y : M, y + y = 0 → y = 0) :
    Nat.card (M ⧸ twoM M) = 2 ^ Module.finrank ℤ (M ⧸ Submodule.torsion ℤ M) := by
  classical
  set T := Submodule.torsion ℤ M
  have hTM : T ≤ twoM M := torsion_le_twoM h2
  -- `2M` 原样穿过商映射
  have hmap : twoM (M ⧸ T) = (twoM M).map T.mkQ := by
    refine le_antisymm ?_ ?_
    · rintro x ⟨y, hy⟩
      obtain ⟨z, hz⟩ := T.mkQ_surjective y
      refine Submodule.mem_map.mpr ⟨z + z, mem_twoM.mpr ⟨z, rfl⟩, ?_⟩
      rw [← hy, ← hz, map_add]
      rfl
    · rintro x ⟨z, hz, rfl⟩
      obtain ⟨y, hy⟩ := mem_twoM.mp hz
      exact mem_twoM.mpr ⟨T.mkQ y, by rw [← map_add, hy]⟩
  have hfin : Module.Finite ℤ (M ⧸ T) :=
    Module.Finite.of_surjective (σ := RingHom.id ℤ) T.mkQ T.mkQ_surjective
  haveI := hfin
  have hfree : Module.Free ℤ (M ⧸ T) := Module.free_of_finite_type_torsion_free'
  haveI := hfree
  calc Nat.card (M ⧸ twoM M)
      = Nat.card ((M ⧸ T) ⧸ (twoM M).map T.mkQ) :=
        (Nat.card_congr (Submodule.quotientQuotientEquivQuotient T (twoM M) hTM).toEquiv).symm
    _ = Nat.card ((M ⧸ T) ⧸ twoM (M ⧸ T)) := by rw [← hmap]
    _ = 2 ^ Module.finrank ℤ (M ⧸ T) := card_quot_twoM_of_free

end IntModuleInstFix

/-- 无挠商模的秩：`finrank ℤ (M ⧸ torsion ℤ M)`，实例钉死为 `Quotient.module`。
这是「rank」的公开口径（`IntModuleInstFix` 外面用它，避免撞上默认的
`AddCommGroup.toIntModule` 实例）。 -/
noncomputable def torsionFreeRank (M : Type*) [AddCommGroup M] [Module ℤ M] : ℕ :=
  @Module.finrank ℤ (M ⧸ Submodule.torsion ℤ M) _ _ (Quotient.module (Submodule.torsion ℤ M))

/-- 下游友好入口：`#(M/2M) = 2 ^ torsionFreeRank M`。 -/
theorem card_quot_twoM' [Module.Finite ℤ M] (h2 : ∀ y : M, y + y = 0 → y = 0) :
    Nat.card (M ⧸ twoM M) = 2 ^ torsionFreeRank M :=
  card_quot_twoM h2

end BSD.TwoTorsionQuotient


