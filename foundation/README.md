# 基础重构摘要 — 2026-12-15

一句话：把 `axiom Rank (E : Type) (K : Type) : ℕ` 换成 `Module.rank ℤ E(ℚ)`，
让 37a1 与 389a1 从"抽象占位类型"变成**具体 Weierstrass 曲线 + 被 kernel 验证的有理点**。

## 1. 改了什么

| 文件 | 内容 |
|---|---|
| `foundation/Foundation.lean` | 两条曲线的具体模型、判别式、显式点、`mwRankCard`/`mwRank`、桥引理 |
| `foundation/MWFinite.lean` | 高度函数 ⟹ 有限生成 ⟹ 秩有限的下降法接口 |
| `foundation/_check_foundation.lean` | 12 条 `#print axioms`，可复跑 |
| `foundation/AddSubSym2.lean` | 2026-12-16：补 Mathlib `AddSubMap.lean:22` 的 TODO，见 §新增 |
| `certs/gen_indep389.py` | 389a1 两点 ℤ-无关性的高度矩阵证书 |
| `certs/aE389_indep_cert.json` | 上述证书（200 位精度，`bsd-indep-cert/1.0`） |

本目录的 `.lean` 是数学工程（`C:\proj2`，Lean `v4.34.0-rc2` + Mathlib）的**摘录**，
不在本仓库的 lakefile 目标里，因此不参与 `lake build`；复跑需放回数学工程。

## 2. 关键数字

```
Δ(W37)  = 37        37a1: [0,0,1,-1,0],  y² + y = x³ - x
Δ(W389) = 389      389a1: [0,1,1,-2,0],  y² + y = x³ + x² - 2x
```

两者判别式均等于导子（素数级 multiplicative 约化）。

闭包：**12 条声明全部只依赖 `propext` / `Classical.choice` / `Quot.sound`**，
零数学公理、零 `native_decide`。

```
one_le_rank_of_infinite_order : 无限阶点 ⟹ 1 ≤ Module.rank ℤ M
```

这条在旧工程里是公理（`rank_ge_one_of_infinite_point`），现在是定理：走
`Module.one_le_rank_iff`（`1 ≤ rank ↔ ∃ 单射 R →ₗ M`），取 `n ↦ n • P`。

## 3. 高度矩阵证书（389a1）

生成元 `P = (0,0)`、`Q = (1,0)`（PARI `ellgenerators` 给出），Néron–Tate 高度矩阵：

```
H = [[0.3270007737, 0.0585226748],
     [0.0585226748, 0.4767116593]]
det H   = 0.1524601779431437516…      (200 位十进制)
eig_min = 0.3068391612…
```

`eig_min > 0` ⟹ `P, Q` 在 `E(ℚ)/tors` 中 ℤ-无关 ⟹ `rank 389a1 ≥ 2`。

**交叉验证**：`det H` 就是 389a1 的调节子（挠平凡），且落在旧工程里手工填写的括号内：

```
0.1524600  ≤  0.15246017794…  ≤  0.1524602
```

该常数因此第一次有了独立来源：不再是抄来的数，而是两个生成元高度矩阵的行列式。

## 4. 一条被否掉的路线（留档）

曾设想用"模 p 约化的关系格下标 gcd = 1"证明两点无关。**这是错的。**

设 `Λ = {(a,b) : aP + bQ = 0} ⊆ ℤ²`，`Λ_p` 为模 p 的关系格。`Λ ⊆ Λ_p` 只给出

```
[ℤ²:Λ] = [ℤ²:Λ_p] · [Λ_p:Λ]
```

即 `index(Λ)` 是 `index(Λ_p)` 的**倍数**；独立要 `index(Λ) = ∞`，而模 p 的商有限。
**有限商永远推不出无限下标。** 独立性只能靠高度配对正定。

## 5. 还缺什么

1. **上界 `rank ≤ 2` 没有**：高度矩阵只给下界；上界要 `E(ℚ)/2E(ℚ)` 有限 + 生成元覆盖。
2. **高度函数本身未在 Lean 中构造**：`fg_of_height` 只接受 `∃h` 作为参数；
   Néron–Tate 高度（局部高度 + 交截理论）是唯一的结构性缺口。
3. **`mwRank`（ℕ 值）的忠实性依赖 (2)**：`Cardinal.toNat` 在无限基数上取 `0`，
   在此之前只能用 `mwRankCard`（`Cardinal`，无条件正确）。
4. **数值证书不是 Lean 证明**：`det H > 0` 是 200 位浮点判定，
   严格化需构造高度并证明正定，或用区间算术围死误差。

## 6. 如何复跑

在数学工程（含 `BSD` 库、Mathlib 已构建）里：

```powershell
lake build BSD
lake env lean foundation\_check_foundation.lean   # 12 条闭包，应全为 3 条逻辑公理
```

证书（需 PARI/GP 2.19.x，`GP` 环境变量指向 `gp.exe`）：

```powershell
python certs\gen_indep389.py            # 打印
python certs\gen_indep389.py --verify   # 与已存 JSON 核对
```

## 7. 追加（阶段三上）：点高度 —— Stoll 四条里补上两条

新增 `foundation/Height.lean`（namespace `BSD.Found`）：

- `hQ := Height.logHeight₁`（`abbrev`，否则 `Northcott` 实例搜不到），`hQ_nonneg`、
  `finite_hQ_le`；
- `pointHeight W : W.Point → ℝ`，`O ↦ 0`、`some x y ↦ max (hQ x) (hQ y)`；
  `pointHeight_zero`、`pointHeight_nonneg` ⟹ **第 2 条 `h ≥ 0`**；
- `Δ_ne_zero`、`finite_setOf_pointHeight_le`（经 `ℚ × ℚ → W.Point` 的显式满射，
  用 `equation_iff_nonsingular_of_Δ_ne_zero` 把 `Nonsingular` 掰回 `Equation`）、
  `instance Northcott (pointHeight W)` ⟹ **第 4 条 Northcott**；
- `one_le_mwRank_of_parallelogram`：只吃 H₁（`G ⧸ 2G` 有限）与 H₃（平行四边形律）。

**净效果**：`fg_of_height` 的四个前提从 4 条降到 2 条——第 2、4 条已是定理。
16 条声明闭包全部 `[propext, Classical.choice, Quot.sound]`。

**剩下两条的真实难度**：

1. `E(ℚ)/2E(ℚ)` 有限（2-下降）—— 未动。
2. 近似平行四边形律 —— Mathlib 已有 `abs_logHeight_addSubMap_sub_two_mul_logHeight_le`
   （`[2]` 的射影形式）与 `Affine.Point.sym2x`（`Sym² W → ℙ²`，`![x_P x_Q, x_P+x_Q, 1]`），
   缺的是 `Height.logHeight_eval_le'` 的**双变量（bidegree）版**：
   现版只吃单一分级的 `IsHomogeneous N`，而 `x(P+Q) ± x(P−Q)`、两者之积在
   `(x_P,y_P,x_Q,y_Q)` 里是双次数 (2,2)。补这条引理对 Mathlib 也有独立价值，估 1–2 天。

## 8. 追加（2026-12-16）：上一条的诊断要改写 —— 真正的洞是 Stoll 自己的 TODO

`foundation/AddSubSym2.lean`（对应数学工程 `BSD/AddSubSym2.lean`）证明：

```
(fun i => (addSubMap W i).eval (sym2x P Q)) = ![x₊x₋·d², (x₊+x₋)·d², d²]     d = x₂ − x₁
```

即 `Mathlib/AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean:22`
那句 `TODO: Show that the map really does what it is claimed to do` 现在是定理。

**为什么这改变了上面的判断**：`abs_logHeight_addSubMap_sub_two_mul_logHeight_le` 是 ℙ² 上的陈述，
要用到点上必须先有"`addSubMap ∘ sym2x` 给出 `(x₊x₋ : x₊+x₋ : 1)`"这一步，
而它 Mathlib 从未证。**这个洞不需要 bidegree 理论**。三层：

1. 分量层（任意 `CommRing`）：`addSubMap_{zero,one,two}_eval_sym2x` 在 `![x₁x₂, x₁+x₂, 1]` 上取值
   等于 `c₀ = s²−b₄su−b₆tu−b₈u²`、`c₁ = 2ts+b₂su+b₄tu+b₆u²`、`c₂ = t²−4su`；
2. 清分母层（`Field`）：`x_±·d²` 闭形式、`(x₊+x₋)d² = c₁`、`x₊x₋d² = c₀`（`linear_combination`）；
3. 点层：上面的主定理。

`certs/check_addsub_identity.py` 是对应的 sympy 证书：在 `ℚ[a₁…a₆,x,y]/(h₁,h₂)` 里
`A·B − c₀·c₂` 与 `A+B − c₁` 的 remainder 均为 0，并打印 Lean 里照抄的余因子；退出码 0 = 成立。

6 条声明闭包全为 `[propext, Classical.choice, Quot.sound]`，**连 `Curve389a1` 都不沾**——
这是对任意 Weierstrass 曲线的定理。`lake build BSD` 8852 jobs 通过。

第 3 条剩下的真实缺口只有一块：bidegree (1,1) 的**尖锐**上界
`h(sym2x P Q) ≤ h(P) + h(Q) + O(1)`（系数必须是 1；"每坐标 ≤ h₁+h₂ 再求和"给 3 倍，无用）。
反向界走"`x_P` 是 `X² − tX + s` 的根"即可。


## 9. 追加（2026-12-16 晚）：双次数 (1,1) 的尖锐界，第 3 条的块 (ii) 已闭

`foundation/Bidegree11.lean`（namespace `Height`，任意 `[Field K] [AdmissibleAbsValues K]`）：

```
mulHeight_three_mul_add_le : mulHeight ![a*b, a+b, 1] ≤ 2 ^ totalWeight K * mulHeight₁ a * mulHeight₁ b
logHeight_three_mul_add_le : logHeight ![a*b, a+b, 1] ≤ totalWeight K * log 2 + logHeight₁ a + logHeight₁ b
```

**系数是 1**，对 `K = ℚ` 常数就是 `log 2 = 0.6931…`。公理闭包
`[propext, Classical.choice, Quot.sound]`，无自定义公理、不沾 `Curve389a1`。

证明要点（三个坑，别人要复刻会踩）：
1. 不能"分坐标估"：先拆 `⨆ᵢ` 再相加会得到 `2(h₁a+h₁b)`，整条链变成 `4(hP+hQ)`，对下降法无用。
   必须逐位先合并 `⨆`，再对位求积（`prod_map_le_prod_map₀` + `finprod_le_finprod`）。
2. 阿基米德位因子 `2`（`|a+b| ≤ |a|+|b|`），非阿基米德位因子 `1`（`v(a+b) ≤ max`）。
3. `hasFiniteMulSupport` 类字段只对 `x ≠ 0` 给有限性 ⇒ `a=0 / b=0 / a+b=0` 三支必须前置单独收，
   且退化引理要在**乘法层**（`mulHeight_cons_zero`），写对数层会因定理是乘法形而 rw 失败。

证书 `certs/check_bideg_constant.py`：4032 样本（随机有理数 + 389a1 真实点对的 x-坐标），
退出码 0；`h₁a+h₁b` 在 1500 样本上不够（最大差 0.381）；`(a,b)=(1,1)` 处取等 ⇒ `log 2` 既充分又必需。

剩下：`d²` 公共因子的射影高度不变性（把 §8 的 `addSubMap ∘ sym2x = d²·(c₀,c₁,c₂)` 接回点）
+ 反向界 `h(P) ≤ h(sym2x P Q) + O(1)`。两块都是初等搬运，不是分析缺口。

## 10. 追加（2026-12-16 夜）：块 (i′)(iii) 收尾，第 3 条全闭

`foundation/Bidegree11.lean` 新增反向界与两面夹，`foundation/PointHeight.lean` 新文件把
`sym2x` 接回 `Projectivization.logHeight`。九条定理，公理闭包全部 `[propext, Classical.choice, Quot.sound]`：

```
mulHeight_three_mul_add_le        h[ab:a+b:1] ≤ 2^W · h₁a · h₁b
logHeight_three_mul_add_le        ≤ W·log2 + h₁a + h₁b
le_mulHeight_three_mul_add        h₁a ≤ 2^W · h[ab:a+b:1]        (a,b,a+b ≠ 0)
le_logHeight_three_mul_add        h₁a ≤ W·log2 + h[ab:a+b:1]
logHeight_three_mul_add_sandwich  h₁a + h₁b ≤ 2h[ab:a+b:1] + 2W·log2
logHeight_mk_smul                 h[c•x] = h[x]                  (c ≠ 0)
logHeight_addSubMap_sym2x_eq      h(addSubMap ∘ sym2x P Q) = h[x₊x₋ : x₊+x₋ : 1]
logHeight_addSubMap_sym2x_le      ≤ h₁x(P+Q) + h₁x(P−Q) + W·log2
proj_logHeight_addSubMap_sym2x    同上，射影版（Projectivization.logHeight_mk）
```

反向界的来源：`a` 是 `X² − (a+b)X + ab` 的根，逐位 `|a|² ≤ 2|a|N`（阿基米德）/
`|a|² ≤ |a|N`（非阿基米德，平方根被 `N ≥ 1` 吃掉），开掉一个 `|a|` 即得。

复刻会踩的三个坑（新）：
1. `⨆` 的**下界**必须 `le_ciSup hbd i` 并显式给 `hbd : BddAbove (Set.range f)`
   （`(Set.finite_range _).bddAbove`）。用 `le_iSup` 会要 `CompleteLattice ℝ`（不存在），
   `le_ciSup ⟨_,_⟩` 会撞实例菱形。上界方向 `ciSup_le` 无此问题。
2. `le_or_lt` 在本 toolchain 不存在，用 `le_or_gt`。
3. `logHeight_smul_eq_logHeight` 的模式是 `c • x`；把向量写成 `fun i => c * x i` 会 rw 不上，
   必须陈述 `= c • ![·,·,1]`。

证书 `certs/check_bideg_constant.py` 扩展到四项断言（正向上界、`log 2` 必要性、反向界、两面夹），
退出码仍为 0。注意口径：正向界在 `(a,b)=(1,1)` 处**取等**（尖）；反向界在样本上最坏差 `−log 2`，
即我们声称的常数是**保守**的，不声称最优。

## §11 块 (i′) 收尾：群律对齐 + 平行四边形两面夹

`foundation/Parallelogram.lean`（163 行，`namespace WeierstrassCurve`）：

| 定理 | 内容 |
|---|---|
| `xRep_add_some_left` | `x(P+Q) = addX x₁ x₂ (slope x₁ x₂ y₁ y₂)`（`x₁ ≠ x₂`） |
| `xRep_add_neg_some_left` | `P + (−Q)` 一侧（`neg_some` 归约后同上） |
| `parallelogram_upper` | `∃ C, s ≤ 4(u+v) + C`，`C = 6·W·log2 + 2|C₁|` |
| `parallelogram_lower` | `∃ C, u+v ≤ s + C`，`C = 3·W·log2 + |C₁|` |

`s = h₁x(P+Q) + h₁x(P−Q)`、`u,v` 为 `x_P,x_Q` 的对数高度，`C₁` 来自 Mathlib
`abs_logHeight_addSubMap_sub_two_mul_logHeight_le`。四条定理的 `#print axioms` 全为
`[propext, Classical.choice, Quot.sound]`（`foundation/_check_parallelogram.lean`）。
`lake build BSD` 8855 jobs 通过；`BSD/Main.lean` 已 import。

**口径（必须原样对外）**：这是 `(u+v) − C ≤ s ≤ 4(u+v) + C`，**系数损失一半**，
不是经典平行四边形律 `s = 2(u+v) + O(1)`。缺口等价于水平 0 的反向界
`h₁a ≤ h[ab:a+b:1]`（常数 0）；逐位看因子 2 是真的需要（阿基米德位只有 `|a|² ≤ 2|a|N`）。

复现要点：

1. 改了被 import 的 `.lean` 源码后，`lake env lean` 仍用旧 olean——先 `lake build BSD.<Module>` 再看报错。
2. `set P := some x₁ y₁ h₁` 之后 `rw [sym2x_some_some]` 匹配不上 `P.sym2x Q`（`set` 的 fvar 不 zeta 展开），
   把 `some …` 字面写进 `have` 陈述。
3. 上下界两块分处两个 `have` 时，`linarith` 看不见 `h(mid)` 与 `h(addSubMap∘sym2x)` 相等，
   要显式给等式（`logHeight_addSubMap_sym2x_eq`）。
4. `abs_le.mp` 的 `.1` 配 `le_abs_self`，不要用 `neg_abs_le`（方向反）。

## §12 Stoll 第 1 条的拆账：候选集有限性是定理，其余仍是 axiom

`foundation/DescentBound.lean`。Stoll 第 1 条（`E(ℚ)/2E(ℚ)` 有限 + 2-下降）在库里被压成
一条 axiom `SelmerLayer.sel2_rank_bound (E) : 2 ^ Rank E ℚ ≤ SelPOrder E 2`，它同时装着
`E[2](ℚ)=0`、Kummer 单射、`Sel₂` 有限三件事。本文件只把第三件的算术内核做成定理：

* `cand S := S.powerset.image (fun T => T.prod id)`（`∏_{p∈T} p`，`T ⊆ S`）；
* `mem_cand_of_squarefree`：无平方因子 + 素支撑 ⊆ `S` ⟹ `n ∈ cand S`（`#print axioms` 只有逻辑公理）；
* `sunit_squareclass_finite`：`∃ L, #L ≤ 2^|S|` 且所有 S-无平方数都在 `L` 里（同上）；
* `rank_le_of_sel_cand`：`SelPOrder E 2 ≤ 2·#(cand S)` ⟹ `Rank E ℚ ≤ |S|+1`；
* `rank_le_three_389`：389a1 上 `S = {2,389}`（`2N = 778`）⟹ `rank ≤ 3`。

**口径**：候选集只给到 `rank ≤ 3`。`8 → 4` 要 `p = 2, 389, ∞` 的局部可解性（Hilbert 符号 /
`ℚ₂` 四次型），是计算而不是纯算术，得走外部证书。现有 `rank ≤ 2` 仍走
`sel2_order_four_389`（精确 `#Sel₂ = 4`，数据锚点），本文件不替代它，只把"有限性"从 axiom
里挪出一半。剩余真缺口：Mordell–Weil 群对象（`Rank` 是裸 axiom 函数）、
`H¹(ℚ, E[2])` 的 Kummer 正合列、以及 8→4 的局部可溶性证书。
### §12.1 勘误（2026-12-16）：`8 → 4` 这条路不存在

上面"`8 → 4` 要 `p = 2, 389, ∞` 的局部可解性"这句**作废**。`d | 2N` 的 8 个 `ℚ*/ℚ*²` 类
属于**有有理 2-挠**的曲线的 2-同源下降，而 389a1 的 `E[2](ℚ) = 0`（`4x³+4x²−8x+1` 无有理根）。
正确对象是 2-cover 四次型 `y² = R(x)`，构成 `𝔽₂`-向量空间，`PARI` 的 `ell2cover` 给**基**：

* `#ell2cover(389a1) = 2` ⟹ `#Sel₂ = 4`，与 `ellrank(E,2)` 的 `s = 2` 互证（两条独立路线）；
* 8 个二次扭的 `Sel₂` 阶表：`d = 1, −1, 2, −2, 389, −389, 778, −778` 对应
  `4, 2, 2, 1, 2, 4, 2, 1`（`−2` 与 `−778` 平凡 ⟹ 秩 0）；
* 证书 `certs/SEL2-389.json` v0.2 + `certs/check_sel2.py`（含自写 `ℚ_p` 四次型局部可解性判据，
  8 条 PARI 保证的四次型 × 3 处全部给见证，两组对照被正确拒掉）。

本文件（`foundation/DescentBound.lean`）的定理**不受影响**：它们是纯算术或条件式，
与 389a1 的 `Sel₂` 是否等于 4 无关。`rank_le_three_389` 一律按条件式读，
其假设对 389a1 未获证、也不再被解释成"8 类候选"。
真缺口变成：2-cover 的**群律**（"哪个元素对哪个四次型"），`PARI` 未公开。

## §13 换地基第一块：`MW389` 群对象 + `E[2](ℚ) = 0`（`foundation/MordellWeil.lean`）

`foundation/DescentBound.lean` 拆的是"`Sel₂` 有限"那一半；本文件拆的是更前面的一件：
**曲线本身不是对象**。锚点层写的是 `axiom Curve389a1 : Type`、`axiom Rank (E : Type) (K : Type) : ℕ`，
于是 2-下降只能整包成 `sel2_rank_bound`。这里换成真的 `WeierstrassCurve ℚ`：

| 条目 | 内容 | 闭包 |
|---|---|---|
| `E389` | `a = [0,1,1,−2,0]`，真模型 | — |
| `E389_Δ` | `E389.Δ = 389`（与 PARI `disc` 一致） | 逻辑公理 |
| `instIsEllipticE389` | `Δ ≠ 0` ⟹ `IsElliptic` | 逻辑公理 |
| `MW389` | `E389.toAffine.Point`，`AddCommGroup` 由 Mathlib 给 | — |
| `cubic_no_rat_root` | `4x³+4x²−8x+1 ≠ 0` on `ℚ`（有理根定理：`q ∣ 4`，`p.natAbs = 1`） | 逻辑公理 |
| `add_self_eq_zero_iff` | `P+P = 0 ⟺ y = negY x y` | 逻辑公理 |
| `two_torsion_eq_zero` | `∀ P, 2 • P = 0 → P = 0`，即 `E[2](ℚ) = 0` | 逻辑公理 |

挂账只有一条，且是标准陈述：`mw_finite : Module.Finite ℤ MW389`（Mordell–Weil 定理）。
秩现在有真定义：`MWRank := (Module.rank ℚ (ℚ ⊗[ℤ] MW389)).toNat`，
但**尚未**与锚点层的 `Rank _ _` 搭桥，两个"rank"在文档里不要混用。

下一块（本条主线最硬）：`E[2](ℚ)=0` + 有限生成 ⟹ `#(E(ℚ)/2E(ℚ)) = 2^rank`，
需要有限生成阿贝尔群的结构定理（Smith 标准形）。落地之后 `sel2_rank_bound` 才能退役。
