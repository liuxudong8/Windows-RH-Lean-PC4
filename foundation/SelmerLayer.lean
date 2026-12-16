import BSD.EulerSystem

open BSD.EulerSystem

namespace BSD.SelmerLayer

/-!
# 抽象 Selmer / Ш 层（2026-11-27 从 `Sha11_389` 下沉）

本文件只放**与具体曲线无关**的 Selmer/Ш 对象与其结构 axiom，不含任何 `Curve389a1`
常量。下沉动机（剥 `rank_389a1` 环债）：

  `sha11_order_one_of_sel11` 原先 `rw … rank_389a1`（`EulerSystem` 的 axiom，秩 = 2 over K），
  而真证的 `RankTwo389.rank_two_389` **无法**被 `Sha11_389` 引用——因为
  `RankTwo389` 反向 `import BSD.Sha11_389`，一用即环。环的成因是 `SelPOrder`/`ShaPOrder`
  等对象被写死在 `Sha11_389` 里，导致"秩的真证"必须长在它上面。

  ✔ 与本文件解耦后：`Sha11_389` 可以吃 `sel2_rank_bound`（在 `EulerSystem` 之上、
    `Sha11_389` 之下），从而在 ℚ 侧自证 `Rank Curve389a1 ℚ = 2`
    （`2^rank ≤ #Sel₂ = 4` 给上界，两独立 ℚ-点给下界），
    `sha11_order_one_389` 的闭包因此**不再含 `rank_389a1`**。

  说明：`Sha11_389` 保留了同名 `abbrev` 别名（`SelDim`、`SelPOrder` 等），
  所以 `BSD.Sha11_389.SelPOrder` 这类旧路径仍然可用。
-/

/-- dim_{ℚ_p} Sel(ℚ, V_pE)：p-adic Selmer 群的 ℚ_p-维数。
    2026-12-01（C 收口）：补上 `p` 形参。原本不带 `p`，却出现在对所有 `p` 成立的
    等式 `SelDim E = Rank E K + ShaCorank E p` 里，形式上等价于"corank 与 p 无关"，
    真实对象上为假（不同 p 的 p-primary corank 本就不同）。 -/
axiom SelDim (E : Type) (p : ℕ) : ℕ

/-- corank_{ℤ_p} Ш[p^∞](E/ℚ)：Tate–Shafarevich p-primary 部分的 corank。 -/
axiom ShaCorank (E : Type) (p : ℕ) : ℕ

/-- Ш[p^∞](E/ℚ) 有限 ⟺ corank = 0。 -/
def ShaFinite (E : Type) (p : ℕ) : Prop := ShaCorank E p = 0

/-- #Ш[p](E/ℚ)：Tate–Shafarevich 群 p-torsion 部分的阶（有限时取数值；与 `ShaCorank`
    （p-primary corank）不同对象）。 -/
axiom ShaPOrder (E : Type) (p : ℕ) : ℕ

/-- #Sel_p(E/ℚ)：p-Selmer 群（E(ℚ)[p] 上的全局 descent 对象）的阶。 -/
axiom SelPOrder (E : Type) (p : ℕ) : ℕ

/-- descent 序列（ℚ 侧）：0 → E(ℚ)⊗ℚ_p → Sel(ℚ,V_pE) → T_p(Ш)⊗ℚ_p → 0
    的维数形式。
    2026-12-01（C 收口）：**去掉 `K` 形参，秩固定按 ℚ 计**。原式
    `SelDim E = Rank E K + ShaCorank E p` 对**所有** `K` 成立，形式上等价于
    "秩不随扩域增长"（`E: y² = x³ − x` 在 ℚ(i) 上秩从 0 升到 2），真实对象上为假。
    `SelDim` 同时补 `p`，使等式两侧的 p 依赖对上。 -/
axiom sel_dim_eq_rank_add_sha_corank (E : Type) (p : ℕ) :
    SelDim E p = Rank E Rat + ShaCorank E p

/-- descent 正合列 0 → E(ℚ)/pE(ℚ) → Sel_p(E) → Ш[p] → 0 的阶形式：
    E[p](ℚ) = 0 时 E(ℚ)/pE(ℚ) ≅ (ℤ/p)^rank，故 #Ш[p] = #Sel_p / p^rank。
    2026-12-01（C 收口）：去掉 `K` 形参。理由同上——右侧 `Rank E K` 随 `K` 变，
    左侧 `ShaPOrder E p` 不变，`∀K` 形式为假。 -/
axiom sha_p_descent_order (E : Type) (p : ℕ) :
    ShaPOrder E p = SelPOrder E p / (p ^ Rank E Rat)

/-- Selmer 群阶与维数的桥（结构 axiom，定理级）：Ш 的 p-部分 corank = 0 时，
    #Sel_p = p^{dim Sel(ℚ,V_pE)}。
    依据：E[p](ℚ) = 0 且 corank_{ℤ_p} Ш = 0 时，Sel_p(E) 是 F_p-向量空间、
    且 Sel(V_pE) = Sel_p(E) ⊗ ℚ_p，故 #Sel_p = p^dim（Silverman X §4 /
    Greenberg 控制定理的有限层版本；mathlib 无 Selmer 理论故挂账）。
    2026-12-01（C 收口）：去掉 `K`（本式两侧本就不含 `K`，原形参是死参数），
    `SelDim` 补 `p`，使 `p ^ SelDim E p` 的指数有 p 依赖。 -/
axiom sel_p_order_eq_p_pow_dim (E : Type) (p : ℕ) :
    ShaCorank E p = 0 → SelPOrder E p = p ^ SelDim E p

/-- Ш[p] 至少含单位类：`#Ш[p] ≥ 1`。

    2026-12-16：**新加，用来替换 `sel2_rank_bound` 那条 axiom**。理由见下方
    `sel2_rank_bound` 的 docstring：上界本身是 `sha_p_descent_order` 的推论，
    真正需要的外部输入只剩「Ш[p] 非空（0 在里面）」这一条，它比原来那条把
    Kummer 像落进 Sel₂ 的全套局部条件都吞掉的 axiom 弱得多。 -/
axiom ShaPOrder_pos (E : Type) (p : ℕ) : 0 < ShaPOrder E p

/-- 2-descent 阶上界：E(ℚ) 无 2-扭 ⟹ 2^rank(E/ℚ) ≤ #Sel₂(E)。
    数学来源：0 → E(ℚ)/2E(ℚ) → Sel₂(E) → Ш[2] → 0，
    |E(ℚ)/2E(ℚ)| = 2^{rank + dim E(ℚ)[2]}；E(ℚ)[2] = 0 ⟹ 2^rank | #Sel₂。
    2026-12-01（C 收口）：**去掉 `K` 形参，秩固定按 ℚ 计**。原式 `∀E ∀K` 是假陈述
    （旧 docstring 自认：取 `K` = 大扩域时 `2^rank(E/K)` 可能超过 `#Sel₂(E/ℚ)`）。
    收紧后该缺口消失；调用点（37a1、389a1）本就传 ℚ，语义不变。

    2026-12-16（**降级为定理**）：原为 axiom。它其实是 `sha_p_descent_order` 的推论：
    `#Ш[p] = #Sel_p / p^rank` 已是下降正合列 `0 → E/pE → Sel_p → Ш[p] → 0` 的阶形式
    （Kummer 单射 + 余核 Ш[p] 一并编码），于是只需 `#Ш[p] ≥ 1`（单位类存在）即得
    `p^rank ≤ #Sel_p`。故本条**不再单独挂账**，改由 `ShaPOrder_pos` 支撑。
    注意：这不是"证出了 Kummer 单射"——`sha_p_descent_order` 仍然把正合列当作假设，
    只是把重复记账的那一份去掉了。 -/
theorem sel2_rank_bound (E : Type) : 2 ^ Rank E Rat ≤ SelPOrder E 2 := by
  have h := sha_p_descent_order E 2
  have hq : 0 < SelPOrder E 2 / 2 ^ Rank E Rat := by
    rw [← h]
    exact ShaPOrder_pos E 2
  exact le_trans (Nat.le_mul_of_pos_right (2 ^ Rank E Rat) hq) (Nat.mul_div_le _ _)

end BSD.SelmerLayer
