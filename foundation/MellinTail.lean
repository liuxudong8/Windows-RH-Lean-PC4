/-
Copyright (c) 2026. All rights reserved.

# Mellin 尾界（环 1）的可机械化部分

## 先说清楚：哪一半能进 Lean，哪一半进不来

G5 框架里环 1 是"`|S(x)| ≤ C₁√x (log x)^k`"，环 2 把它换成
`|L″(1)/2| ≤ M(t₀) + E(t₀)`，`E(t₀) = C₁·2^{k+3}(k+2)!/(2√t₀)`。
这三件事的可机械化程度完全不同：

| 环节 | 内容 | 能否 kernel |
|---|---|---|
| (a) 系数界 | `|a_n| ≤ d(n)√n`（已由 `ChebyshevBound`/`CoefMultSharp` 机械化） | **能** |
| (b) `S(x)` 的 `√x` 节省 | `|Σ_{n≤x} a_n| ≤ C₁√x log²x` | **不能**：需要显式公式 + 无零点区（mathlib 无） |
| (c) Mellin 积分恒等式 | `L″/2 = ½∫₁^∞ S(x)x^{−2}((log x)²−2log x)dx` | **不能**：mathlib 无自守 L 函数的 Mellin 变换 |
| (d) `M(t₀)` 的数值 | `M(10⁷) = 0.76121`（10⁷ 项求和） | **不能**：kernel 不可能求和 10⁷ 项 |
| (e) `E(t₀)` 的算术 | 由 `C₁` 与 `t₀` 算出的显式常数 | **能** |

本模块只做 (e)，并把 (b) 的**容许常数**反过来算出来。

## 反过来算的意义

原来 `Mbound389 = 0.857` 是"取最紧组合"得到的数，它隐含 `C₁ ≈ 0.807`——
即 GRH 下的锐常数，几乎不可有条件证。但链上真正用到的只是
`M + E < 2·Ω·Reg_min`。把 `M = 0.76121` 固定，解出

```
C₁ < (2·0.7593165 − 0.76121) / 0.12143 ≈ 6.24
```

也就是说 **`C₁ ≤ 5` 就够**，比锐常数宽六倍。模块里把这条推成定理
（`sha_le_one_of_tail`），于是公理要断言的从 `|L″/2| ≤ 0.857` 退到
`|L″/2| ≤ 1.368`——**假设变弱，结论不变**。

这不是把 (b) 证出来了，是把"要证多强"说准了：将来谁去做 (b)，
不必去碰 `C₁ ≈ 0.8` 的高墙，`C₁ = 5` 就够用。
-/

import BSD.Numeric

namespace BSD.MellinTail

open BSD.Numeric (omega389 reg389)

/-- 尾界常数 `E(t₀) = C₁ · 2^{k+3} (k+2)! / (2√t₀)`，取 `k = 2`、`t₀ = 10⁷`。

    来源：把 `L″(1)/2` 写成 `½∫₁^∞ S(x)x^{−2}((log x)² − 2log x)dx` 后离散化，
    尾部 `x ≥ t₀` 用 `|S(x)| ≤ C₁√x (log x)²` 积分——两次分部积分把
    `∫_{t₀}^∞ x^{−3/2}(log x)²` 变成 `2^{k+3}(k+2)!/(2√t₀)` 的形式（`k = 2`）。 -/
noncomputable def E389 (C1 : ℝ) : ℝ := C1 * (2 : ℝ) ^ 5 * 24 / (2 * Real.sqrt (10 ^ 7))

/-- `√(10⁷) > 3162`：kernel 证（`3162² = 9998244 < 10⁷`）。 -/
theorem sqrt_ten7_ge : (3162 : ℝ) ≤ Real.sqrt (10 ^ 7) := by
  have hsq : (3162 : ℝ) ^ 2 ≤ 10 ^ 7 := by norm_num
  have hnn : (0 : ℝ) ≤ 10 ^ 7 := by norm_num
  have h := Real.sq_sqrt hnn
  nlinarith [Real.sqrt_nonneg (10 ^ 7 : ℝ)]

/-- `E389` 的显式上界：`C₁ ≤ 5 ⟹ E389 C₁ ≤ 3840/6324 = 0.60722…`。
    分母用 `√t₀ ≥ 3162` 放缩——这是整个模块唯一用到 `√` 的地方，方向要朝"变小"。 -/
theorem E389_le_of_C1 {C1 : ℝ} (h0 : 0 ≤ C1) (hC : C1 ≤ 5) :
    E389 C1 ≤ 3840 / 6324 := by
  have hs := sqrt_ten7_ge
  have hpos : (0 : ℝ) < 2 * Real.sqrt (10 ^ 7) := by nlinarith
  have hden : (2 : ℝ) * 3162 ≤ 2 * Real.sqrt (10 ^ 7) := by linarith
  have hnum : C1 * (2 : ℝ) ^ 5 * 24 ≤ 5 * 32 * 24 := by nlinarith
  have h1 : C1 * (2 : ℝ) ^ 5 * 24 / (2 * Real.sqrt (10 ^ 7))
      ≤ C1 * (2 : ℝ) ^ 5 * 24 / (2 * 3162) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have h2 : C1 * (2 : ℝ) ^ 5 * 24 / (2 * 3162) ≤ 5 * 32 * 24 / (2 * 3162) :=
    div_le_div_of_nonneg_right hnum (by norm_num)
  have h3 : 5 * 32 * 24 / (2 * 3162) = 3840 / 6324 := by norm_num
  unfold E389
  linarith [h1, h2, h3]

/-- `E389 5 ≤ 0.6073`（十进制版，用于对外表述）。 -/
theorem E389_five_le : E389 5 ≤ 6073 / 10000 := by
  have := E389_le_of_C1 (by norm_num) (le_refl (5 : ℝ))
  have : (3840 : ℝ) / 6324 ≤ 6073 / 10000 := by norm_num
  linarith

/-- `M(t₀)` 的上取整：`0.76122 ≥ M(10⁷) = 0.76121001436094796273…`。

    方向是有意的——Lean 侧必须取**上界**，否则 `Mbound389` 会低估真实尾界，
    那条 axiom 就变成假的。真值与来源由 `certs/MELLIN-389.json` 负责
    （PARI `lfunan` 取 `a_n`，分部求和单扫描，`t₀ = 10⁵/10⁶/10⁷` 三点）。
    g5 判定表里的 `0.76121` 与真值差 `1.4×10⁻⁸`，是表里只写了 5 位小数的截断。 -/
noncomputable def Mnum389 : ℝ := 76122 / 100000

/-- 组合尾界：`M(10⁷) + E(10⁷)`，`C₁ = 5`。 -/
noncomputable def mbound389 : ℝ := Mnum389 + E389 5

/-- `M + E ≤ 1.3684`（`0.76121 + 0.60722`）。 -/
theorem mbound389_le : mbound389 ≤ 13686 / 10000 := by
  have h := E389_five_le
  unfold mbound389 Mnum389
  linarith

/-- **尖锐化阈值**：`(M+E) / (Ω·Reg)_min < 2`，其中 `(Ω·Reg)_min` 是
    `Numeric` 层两个下端点的积 `0.759316500288192…`。

    商 `1.8022…`，比原来的 `1.12864…` 宽，但离 2 仍有 0.2 的余量——
    这 0.2 就是"容许 `C₁` 宽六倍"的全部空间。 -/
theorem n0_lt_two_tail :
    mbound389 / ((759316500288192074954701 / 10 ^ 24 : ℚ) : ℝ) < 2 := by
  have h := mbound389_le
  have hpos : (0 : ℝ) < ((759316500288192074954701 / 10 ^ 24 : ℚ) : ℝ) := by norm_num
  rw [div_lt_iff₀ hpos]
  nlinarith

/-- **环 1 的容许常数（主定理）**：若

    * `#Ш = n`、`Ω`、`Reg` 满足精细 BSD 的乘积式 `n·Ω·Reg = L″/2`；
    * `Ω`、`Reg` 落在 `Numeric` 层的盒里；
    * `|L″/2| ≤ M(10⁷) + E(C₁)`，且 `C₁ ≤ 5`；

    则 `n ≤ 1`。

    结论与 `GrHChain389.sha_bound_one_from_chain` 相同，但**输入弱得多**：
    原来要求 `|L″/2| ≤ 0.857`（隐含 `C₁ ≈ 0.807`），现在只要求 `≤ 1.3684`
    （即 `C₁ ≤ 5`）。这条定理不依赖 `hyp389`，只依赖 `Numeric` 的端点：
    它是纯算术 + 区间，任何 `Ω`、`Reg`、`n` 都能套。 -/
theorem sha_le_one_of_tail
    (n : ℕ) (Omega Reg Lpp : ℝ)
    (hOm_lo : (omega389.lo : ℝ) ≤ Omega)
    (hReg_lo : (reg389.lo : ℝ) ≤ Reg)
    (hbsd : (n : ℝ) * (Omega * Reg) = Lpp)
    (htail : |Lpp| ≤ Mnum389 + E389 5) :
    n ≤ 1 := by
  -- 分母正
  have hOpos : (0 : ℝ) < Omega :=
    lt_of_lt_of_le (by norm_num [omega389] : (0 : ℝ) < (omega389.lo : ℝ)) hOm_lo
  have hRpos : (0 : ℝ) < Reg :=
    lt_of_lt_of_le (by norm_num [reg389] : (0 : ℝ) < (reg389.lo : ℝ)) hReg_lo
  have hprod_pos : 0 < Omega * Reg := mul_pos hOpos hRpos
  have hmin : ((759316500288192074954701 / 10 ^ 24 : ℚ) : ℝ) ≤ Omega * Reg := by
    have := mul_le_mul hOm_lo hReg_lo
      (by norm_num [reg389] : (0 : ℝ) ≤ (reg389.lo : ℝ)) (le_of_lt hOpos)
    have heq : (omega389.lo : ℝ) * (reg389.lo : ℝ)
        = ((759316500288192074954701 / 10 ^ 24 : ℚ) : ℝ) := Numeric.omega_reg_min389.symm
    linarith [this, heq]
  -- Lpp ≥ 0，故 |Lpp| = Lpp
  have hLpp_nonneg : 0 ≤ Lpp := by
    rw [← hbsd]
    exact mul_nonneg (Nat.cast_nonneg n) (le_of_lt hprod_pos)
  have hLpp_le : Lpp ≤ Mnum389 + E389 5 := by
    have := htail
    rwa [abs_of_nonneg hLpp_nonneg] at this
  -- n · Ωmin ≤ n · (Ω·Reg) = Lpp ≤ M + E
  have hnmul : (n : ℝ) * ((759316500288192074954701 / 10 ^ 24 : ℚ) : ℝ)
      ≤ (n : ℝ) * (Omega * Reg) :=
    mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg n)
  have hbound : (n : ℝ) * ((759316500288192074954701 / 10 ^ 24 : ℚ) : ℝ)
      ≤ Mnum389 + E389 5 := by
    calc (n : ℝ) * ((759316500288192074954701 / 10 ^ 24 : ℚ) : ℝ)
        ≤ (n : ℝ) * (Omega * Reg) := hnmul
      _ = Lpp := hbsd
      _ ≤ Mnum389 + E389 5 := hLpp_le
  -- 除以 Ωmin，用 < 2
  have hmin_pos : (0 : ℝ) < ((759316500288192074954701 / 10 ^ 24 : ℚ) : ℝ) := by norm_num
  have hn_le : (n : ℝ) ≤ (Mnum389 + E389 5)
      / ((759316500288192074954701 / 10 ^ 24 : ℚ) : ℝ) :=
    (le_div_iff₀ hmin_pos).mpr hbound
  have hlt : (Mnum389 + E389 5)
      / ((759316500288192074954701 / 10 ^ 24 : ℚ) : ℝ) < 2 := by
    have := n0_lt_two_tail
    unfold mbound389 at this
    exact this
  have hn_lt2 : (n : ℝ) < 2 := lt_of_le_of_lt hn_le hlt
  have hn_lt2_nat : n < 2 := by exact_mod_cast hn_lt2
  exact Nat.lt_succ_iff.mp hn_lt2_nat

end BSD.MellinTail
