# 全库输入审计 · 铺开第一份总账（2026-12-14）

工具：`Windows-RH-Lean-PC4/lia.py`（v0.1，schema `lia-report/0.1`）
对象：`C:\proj2` 全部 22 个 BSD 模块，toolchain `leanprover/lean4:v4.34.0-rc2`
规模：**735 条定理 + 323 条手写 axiom + 221 条 native 派生 axiom**
耗时：735 个目标 235.6 s（含 `lake env lean` 一次编译）

---

## 0. 一句话结论

全库 735 条定理里，**501 条零数学假设、228 条带假设、6 条陈述层踩到退化定义**；而这 6 条全部汇到**同一个根**——`BSD.GrHChain389.prodC389 : ℝ := 1`。也就是说：这个库的"陈述层污染面"在最粗粒度上只有一个点，且它有文档、数值为真、但不是定理。这条结论上一轮只能对 4 个靶子说，现在能对全库说。

---

## 1. 为什么要先让 Lean 自己报名字

铺开的第一步不是跑工具，是**拿到正确的目标名**。我第一版用正则扫源码（剥离块注释与行注释、手工维护 `namespace`/`end` 栈）得到"306 条定理 / 323 条 axiom"。跑下去 64 条 `fail`——不是工具错，是我的栈算错了命名空间，例如 `L_E5_series_split` 的真名是 `BSD.LSeries5.L_E5_series_split`。

改用 Lean 自己在环境里枚举（`env.constants` 按模块前缀过滤，按 `thmInfo`/`axiomInfo`/`defnInfo` 分类）后：

| 口径 | 定理 | 手写 axiom | native 派生 |
|---|---:|---:|---:|
| 正则扫源码 | 306 | 323 | 未计 |
| Lean 环境枚举 | **735** | **323** | **221** |

**定理数差了 429 条（少算 58%）。** 原因是正则只认行首 `theorem`/`lemma`，漏掉了 `native_decide` 派生出的 `_native.*` 定理、结构体自动生成的投影与 `mk.inj`/`eq_1`/`sizeOf_spec`、以及 `where` 子句里的局部引理。

手写 axiom 两项**完全一致（323 = 323，逐名比对无差异）**——这条比定理数重要：正则普查在 axiom 这一栏是可信的，我上一轮据此做的文档对账（`LSeries5.lean` 7 条、`GrHChain389.lean` 1 条）现在有了第二个独立来源。

代价：正则普查的可信区只在"手写 axiom"，不在"定理覆盖"。**审计面要铺开，名字必须从 Lean 拿，不能从文本猜。**

---

## 2. 全库账

| 模块 | 定理 | trusted | open | suspicious | 手写 axiom | native 信任 |
|---|---:|---:|---:|---:|---:|---:|
| `BSD.LSeries5_43` | 215 | 213 | 2 | 0 | 3 | 57 |
| `BSD.LSeries5` | 196 | 162 | 34 | 0 | 7 | 58 |
| `BSD.LPrime` | 67 | 67 | 0 | 0 | 0 | 104 |
| `BSD.GrHChain389` | 33 | 7 | 20 | 6 | 1 | 0 |
| `BSD.Stage2` | 23 | 0 | 23 | 0 | 13 | 0 |
| `BSD.SymmetryFormula4` | 22 | 0 | 22 | 0 | 25 | 0 |
| `BSD.PositivityGRH` | 21 | 1 | 20 | 0 | 18 | 0 |
| `BSD.Positivity` | 19 | 2 | 17 | 0 | 78 | 0 |
| `BSD.Probe389` | 18 | 4 | 14 | 0 | 17 | 0 |
| `BSD.Probe5077` | 18 | 3 | 15 | 0 | 13 | 0 |
| `BSD.LeibnizReduction` | 16 | 8 | 8 | 0 | 1 | 0 |
| `BSD.ShaFreeLayer` | 15 | 14 | 1 | 0 | 17 | 0 |
| `BSD.ExclusionReduction` | 11 | 6 | 5 | 0 | 2 | 0 |
| `BSD.Sha11_389` | 11 | 0 | 11 | 0 | 30 | 0 |
| （根命名空间：Main 等） | 10 | 1 | 9 | 0 | 8 | 0 |
| `BSD.SymmetryClosure` | 7 | 1 | 6 | 0 | 22 | 0 |
| `BSD.PStarOr` | 5 | 0 | 5 | 0 | 3 | 0 |
| `BSD.SymmetryReduction` | 5 | 0 | 5 | 0 | 12 | 0 |
| `BSD.Curve37a1` | 4 | 4 | 0 | 0 | 0 | 0 |
| `BSD.Twist5` | 4 | 4 | 0 | 0 | 0 | 0 |
| `BSD.RankTwo389` | 3 | 0 | 3 | 0 | 3 | 0 |
| `BSD.Count37a1` | 3 | 3 | 0 | 0 | 0 | 2 |
| `BSD.ZeroGap` | 3 | 0 | 3 | 0 | 17 | 0 |
| `BSD.SelmerDescent` | 2 | 0 | 2 | 0 | 7 | 0 |
| `BSD.EulerSystem` | 2 | 0 | 2 | 0 | 18 | 0 |
| 其余零散命名空间 | 3 | 2 | 1 | 0 | 0 | 0 |
| **合计** | **735** | **501** | **228** | **6** | **323** | **221** |

按"依赖的是什么"重排（这才是审计想要的切法）：

| 类别 | 定理数 | 含义 |
|---|---:|---|
| 零洞零 native | 334 | 只花内核逻辑，真定理 |
| 零洞但有 native | 167 | 真定理，但陈述/证明里嵌了 `native_decide` 的编译期计算（计算信任，不是数学假设） |
| ≥1 条手写 axiom | 228 | 陈述依赖外部假设（其中 223 条同时没有退化定义，5 条另有退化定义） |
| 陈述层踩退化定义 | 6 | 不是"依赖假设"，是**假设里的常数本身是写死的**（5 条还带 axiom 洞，1 条纯结构引理） |

（334 + 167 = 501 = trusted；228 + 6 = 234；501 + 234 = 735。）

`Main` 的 8 条 axiom 与手工账 §1 逐条吻合（`analyticRank`、`InfinitePointWitness`、`has_infinite_point_37a1`、`sel2_order_two_37a1`、`analytic_rank_K_eq_one_of_LK_prime_ne_zero`、`rank_ge_one_of_infinite_point`、`rank_E5_Q_eq_zero_of_L_E5_ne_zero`、`twist_decomposition`），8 = 8，无增无减。

---

## 3. 六个 suspicious：同一个根

工具报的 6 条全在 `BSD.GrHChain389`，全部由 `prodC389` 触发：

```
BSD.GrHChain389.GrHChainHyp389.fine_bsd     <= prodC389 def 59  OfNat.ofNat 1 (One.toOfNat1)
BSD.GrHChain389.GrHChainHyp389.mk.inj       <= 同上
BSD.GrHChain389.GrHChainHyp389.mk.injEq     <= 同上
BSD.GrHChain389.GrHChainHyp389.mk.sizeOf_spec <= 同上
BSD.GrHChain389.OmegaReg389.eq_1            <= 同上
BSD.GrHChain389.prodC389.eq_1               <= 同上
```

源码原文：

```lean
/-- ∏c_p = 1（389 半稳定：c₃₈₉ = 1，其余无）。 -/
def prodC389 : ℝ := 1
```

人判（工具不判，这一步必须人做）：**这不是 10-16 那次 `OmegaReg389 := 0` 的空壳，但也不是零风险。**

- 它不是占位符冒充：`∏c_p = 1` 对 389a1 是**真命题**（半稳定、导子 389 素数、`c₃₈₉ = 1`），写死 1 与真值一致。
- 它是**未证事实以定义形状进入公式**：`fine_bsd` 那条（`#Ш · ΩReg = L″/2`）里 `ΩReg = Ω · Reg · prodC389`，常数一错，等式静默平移。工具按"陈述层出现 `:= 1` 形状的 def"报出，判得对——它报的是**形状**，不是**错误**。
- 处置建议（不由我改）：改成 `axiom prodC389_eq_one : prodC389 = 1` 或直接 `axiom prodC389 : ℝ := 1` 的同口径不透明对象，让"`∏c_p = 1` 是假设"这件事在 axiom 账上可见。现状是它藏在一个 `def` 里，任何只数 axiom 的审计都数不到它。

顺带说明工具的一个真噪声：6 条里 5 条是结构体自动生成的引理（`mk.inj`、`mk.injEq`、`mk.sizeOf_spec`、`eq_1`），它们继承字段类型，所以一起被标红。这是"报得全"的代价，不是误判——它们确实是 `prodC389` 出现在陈述层的证据。

---

## 4. 假设质量：323 条 axiom 的陈述层是干净的

对 323 条手写 axiom 逐条做陈述层扫描：

- **shells = 0**。全库没有一条 axiom 的陈述里出现 `:= 0` / `:= 1` / `True.intro` / `PUnit.unit` 这类占位定义。10-16 事故那一类（假设写在空壳上）在 axiom 层已经清干净。
- **`open` 是 323/323**，这不是警报：一条 axiom 的传递闭包按定义就是它自己，工具如实报自己是洞。
- **178 条 axiom 的陈述里出现另一条 axiom**（占 55%）。这是分层结构，不是循环：`axiom sha11_one_of_grh_fine_bsd_389 : GrHChainHyp389 → ...` 这种"给定假设结构，则结论"的写法，让"假设 → 结论"的方向在类型里可见。最深的一条是 `BSD.Sha11_389.sel_dim_two_of_kato_nonzero`，参数化深度 8 层。
- `bsd_parity_f4`、`zeroOrderE_f4`、`Curve389a1`、`ShaPOrder` 这类**对象/函数声明型 axiom**（不透明函数、不透明类型）与"命题型 axiom"混在同一账上。工具分不出这两类——它只看陈述层有没有退化形状。这是下一版要加的语义分类（对象声明 ≠ 数学假设，`GrHChain389` 的文档已经这么论证过）。

---

## 5. 假设质量排名（按"被多少条定理当洞"）

| 次数 | axiom | 位置 |
|---:|---|---|
| 38 | `BSD.EulerSystem.Curve389a1` | 对象声明 |
| 34 | `BSD.Positivity.zeroOrderE5` / `zeroOrderE` | 解析阶 |
| 32 | `BSD.LSeries5.ap_E` | 系数函数 |
| 28 | `BSD.SelmerLayer.ShaPOrder` | 不透明函数（无群、无基数） |
| 26 | `BSD.LSeries5.ap_E_values` | 系数表 |
| 25 | `BSD.LSeries5.Lambda_E5` | 完整 L 函数 |
| 23 | `BSD.Positivity.Lprime_E_one` / `Lprime_E5_one` / `Lprimeprime_E_one` / `Lprimeprime_E5_one` | 导数非零 |
| 21 | `BSD.EulerSystem.Rank` | 代数秩 |

按**单条定理的假设质量**排（不是频次）：

| 洞数 | 定理 |
|---:|---|
| 62 | `BSD.PStarOr.p_star_or` |
| 45 | `BSD.SymmetryReduction.symmetry_closure_11` |
| 41 | `BSD.Positivity.p_star` / `BSD.LeibnizReduction.p_star_via_leibniz` |
| 35 | `BSD.PositivityGRH.p_star_uncond` |

`p_star_or` 挂 62 条 axiom——它是全库假设最重的一条。它承的是"P★ 或 uncond"的析取，两条腿都是租的。这个数字以前没人算过，因为它需要把整棵闭包展开再计数。

native 信任的分布很集中：`LPrime`（104）、`LSeries5`（58）、`LSeries5_43`（57）占了 221 条里的 219 条，全部来自 `native_decide` 的编译期数值检查（如 `aE_bound._native.native_decide.ax_1_71..75`）。这类不是数学假设，是"我信 Lean 编译器的 `ofReduceBool`"——换成 `decide` 会慢几个数量级，是明确的工程折衷。

---

## 6. 与手工账对账

`BSD/BSD_axiom_audit.md` §1 的分模块账 vs Lean 枚举的 323 条，逐模块比：

- **吻合**：Main 8、SelmerLayer 8、Sha11_389 30、EulerSystem 18、RankTwo389 3、Positivity 78、SymmetryFormula4 25、ShaFreeLayer 17、LSeries5_43 3、LPrime 0、Count37a1 0。
- **不吻合 2 处，均为文档过期，源码为准**：
  - `LSeries5.lean`：源码/枚举 **7** 条（`ap_E`、`ap_E_values`、`ramanujan_ap_E`、`ap5_satake`、`GammaUpper`、`Lambda_E5`、`L_E5_series_split`），§1 记 9。
  - `GrHChain389.lean`：源码/枚举 **1** 条（`hyp389 : GrHChainHyp389`），§1 记 9。

第二处是方法论上最值得记的一笔：**axiom 条数从 9 降到 1，假设质量没有变**。9 条声明（3 数值对象 + 2 区间锚点 + 4 断言）被装进一个结构体，账面上"少了 8 条"，实际是把分散的账合成了一张单子。只数 axiom 条数的审计会把这次改动读成"进步 8 条"，这是错的。工具的 `suspicious` 在这一点上比数条数更有用：它穿过结构体，看见了里面的 `prodC389 := 1`。

我没有改 `BSD_axiom_audit.md`（那是你的账本）。此处只留勘误，改不改你定。

---

## 7. 这份报告不能说明什么

1. **不判真假。** 501 条 trusted 里包括"假设为真则结论为真"的空转，也包括 `0 = 0` 一类的平凡真。工具只查依赖形状。
2. **只挖一层。** 陈述层常量看一层、axiom 的类型再看一层，到此为止。`prodC389` 能被抓到是因为它直接在 `OmegaReg389` 的定义体里；如果它埋在两层 def 之后就会漏。这是刻意的取舍（全展开一次首跑的噪声是 174 洞 vs 真值 13 洞，见 `_lia_crosscheck_20261214.md`）。
3. **不区分"对象声明"与"数学假设"。** 见 §4 末。
4. **native 只计数，不核验。** 221 条 native axiom 背后是 221 段编译期计算，工具信 `ofReduceBool`，不重算。
5. **不覆盖 QRH / A5CharQ5 两个 lib。** 本次范围是 22 个 `BSD.*` 模块。

---

## 8. 复现

```powershell
cd C:\proj2
lake build BSD.EulerSystem BSD.ExclusionReduction BSD.GrHChain389 BSD.LSeries5 BSD.LSeries5_43 `
  BSD.LeibnizReduction BSD.Main BSD.PStarOr.PStarOr BSD.Positivity.Positivity `
  BSD.PositivityGRH.PositivityGRH BSD.Probe389.Probe389 BSD.Probe5077.Probe5077 `
  BSD.RankTwo389 BSD.SelmerDescent BSD.SelmerLayer BSD.Sha11_389 BSD.ShaFreeLayer `
  BSD.Stage2.RankTwoExclusion BSD.SymmetryClosure BSD.SymmetryFormula4 `
  BSD.SymmetryReduction BSD.ZeroGap.ZeroGap

python <PC4>\lia.py -t _lia_targets_theorems.txt -o _lia_theorems_audit   # 735 定理
python <PC4>\lia.py -t _lia_targets_axioms.txt   -o _lia_axioms_audit     # 323 axiom
```

targets 两份文件已由枚举生成（`enumerate_targets.py`，见 §9）；`_lia_enum.lean` 是本轮临时用的等价脚本，可删。

产物：`_lia_theorems_audit.md/.json`、`_lia_axioms_audit.md/.json`、`_lia_enum_theorems.txt`、`_lia_enum_axioms.txt`、`_lia_enum_defs.txt`、`_lia_enum.lean`（枚举脚本）。

---

## 9. 工具侧：枚举已进仓库

本轮 64 个 `fail` 全由"猜命名空间"引起，所以把枚举做成工具的一部分并推送（PC4 `f4a6c54`，CI 3.10/3.12 双绿）：

```powershell
python enumerate_targets.py -m BSD.Main -o targets.txt          # 按声明所在模块枚举
python enumerate_targets.py -m BSD.GrHChain389 --kind axiom --no-native -o ax.txt
python lia.py -t targets.txt -o audit-report
```

按**声明来源模块**筛选（`env.getModuleIdxFor?` 查 `header.moduleNames`），不是按名字前缀，所以根命名空间里的 `weak_BSD_37a1`、`BSD.analyticRank` 这类也能一次拿到。实测：`-m BSD.Main` → 20 定理 + 8 axiom + 27 def（8 axiom 与手工账逐条一致）；`-m BSD.GrHChain389 --no-native` → 33 定理 + 1 axiom + 19 def（与 §2 表同）。CI 新增一步：在 `examples/omega_shell` 上只用枚举、不给人写任何名字，要求工具自己重新发现 `OmegaReg` 与 `main_result` 并判 suspicious。

---

## 10. 仍待定（未动）

1. axiom 陈述层加语义分类：对象声明 / 函数声明 / 命题假设三分，`ShaPOrder`、`Curve389a1` 这类不再与 `fine_bsd` 混账。
2. `prodC389 := 1` 是否升为 axiom——人判，涉及 389a1 主链陈述。
3. `p_star_or` 的 62 条假设是否可拆（当前它一个名字吃下全库最重的闭包）。
4. `BSD_axiom_audit.md` §1 两行勘误是否落到文档（本文件 §6 已记录，原件未改）。

---

## 11. 第四档落地：无约束裸函数 axiom（工具 v0.2）

§10 第 1 条已做。`lia` 新增一档：**声明了对象、但全库没有任何等式钉住它**的 axiom。判定不用语法猜命题，用 `Lean.Meta.isProp` 推断；"钉住"取等式两侧的**头常量**（不是"名字在等式里露面"），再顺其定义跳一层。

工具：PC4 `lia.py` v0.2 / `report.schema.json` `lia-report/0.2`，自检 7 闸（新增 `unpinned seen` 与 `pinned control`）。

### 389a1 三个对象，现在被钉在报告上

| 靶子 | 洞 | unpinned |
|---|---|---|
| `Probe389.LDoublePrime389_nonzero` | 2 | **`LDoublePrime389` [fn]** |
| `GrHChain389.fine_bsd_389` | 3 | **`Curve389a1` [obj]**, `GrHChain389.hyp389` [obj] |
| `GrHChain389.sha11_one_of_grh_fine_bsd_389` | 3 | **`Curve389a1` [obj]**, `hyp389` [obj] |
| `Sha11_389.sha11_order_one_389` | 29 | `Curve389a1`, **`ShaCorank` [fn]**, `KatoNonzero389`, `LEKChi2Nonzero389`, `LTwistNonzero389`, `NSquarefree389`, `PointsIndependentQ389`, `RamifiedAtQ389`, `ResidualIrreducible389`, `ThetaOrderTwo389` |
| `weak_BSD_37a1` | 13 | **`InfinitePointWitness` [fn]** |
| `LSeries5.L_E5_one_ne_zero` | 2 | **（空）** |
| `Probe389.analyticRankE389_eq_two` | 2 | （空） |
| `Probe389.kolyvaginBound389_eq_zero` | 2 | （空） |

### 三个必须记下来的事实

1. **1.0 与 0.5 的差别被机器判出来了。** 37a1 的 `Lambda_E5` 被 `L_E5_series_split : L_E5 1 = 2∑…` 钉住，所以 `L_E5_one_ne_zero` 的 unpinned 是空；389a1 的 `LDoublePrime389` 是裸 `ℝ → ℝ`，被点名。同判 `open`，性质不同——这就是"证明欠账"和"对象欠账"的分界。
2. **`Curve389a1` 本身也是无约束的。** 它是一条 axiom，全库没有任何等式把 389a1 的曲线方程/系数定下来。以前只数 axiom 条数，看不见这一层；现在它在两个主链靶子上都露出来。
3. **源码里 `LDoublePrime389_nonzero` 写的是 `!= 0`，elaborate 成 `(bne (L 1) 0) = true`。** 这是 Bool 层比较，不是 `≠`，更不是关于 `L` 的等式。第一版把它当"Eq 型陈述"从而错判 `LDoublePrime389` 为已钉住——这是工具侧真正修掉的 bug，也说明"看起来像等式"与"钉住"是两回事。

`ShaPOrder` 不在此档：它被 `sha_p_descent_order : ShaPOrder E p = SelPOrder E p / p^Rank E ℚ` 钉住（头常量命中）。等式是假的、对象是有的——那是另一类问题（假设质量），不是"无约束"。

产物：`_lia_targets_unpinned.txt`、`_lia_unpinned_probe.md/.json`（0.2 版式）、本文件 §11。

---

## 12. 路线 A 第 1 步：换对象（2026-12-14）

目标：把 `axiom LDoublePrime389 : ℝ → ℝ`（裸函数符）换成真对象。**已做，全库 8834 jobs 构建通过。**

### 做了什么

| 新增文件 | 内容 |
|---|---|
| `BSD/Probe389/gen_aE389_table.py` | 生成器：p ≤ 800 精确数点（E: y²+y = x³+x²−2x）→ a_p；Hecke 递推 → a_{p^k}；乘性组装 → a_n。三条自检 |
| `BSD/aE389_table.lean` | `aE389_raw` 前 800 项 + `aE389` wrapper（表外 0），809 行，自动生成 |
| `BSD/LSeries389.lean` | `alphaE389`、`Lambda_E389`（唯一解析黑盒）、`L_E389`、`fE389`、`L_E389_series_split`（钉住等式）、`coefficient_bound_aE389`、`summable_fE389`（后两条是 theorem）、`LDoublePrime389 := iteratedDeriv 2 L_E389` |

`Probe389.lean` 里原来的 `axiom LDoublePrime389` 已删除，改为 `import BSD.LSeries389` + `open`；`LDoublePrime389_nonzero` 仍在，但它现在陈述的是**真对象**的二阶导数。

### 生成器的端到端自检（这是关键，不是抄表）

```
a_389 = +1                     乘法约化 ✓
|a_n| <= tau(n)sqrt(n)         全 800 项 ✓
L(1)    = +1.371443e-09        (应 ~ 0)
L''(1)  = +1.519301166         (Sage/Dokchitser 1.518633001；差即 h=1e-3 差分误差)
```

曲线方程、系数表、反射公式三者互相印证到 5 位：**换成的是真对象，不是又一层占位。**

### 审计口径的前后对照（`lia` v0.2）

| 靶子 | 换之前 | 换之后 |
|---|---|---|
| `Probe389.LDoublePrime389_nonzero` | 洞 2，unpinned = **`LDoublePrime389` [fn]** | 洞 2，unpinned = **（空）** |
| `LSeries389.LDoublePrime389` | —（不存在） | open，洞 1 = `Lambda_E389`，unpinned = 空 |
| `LSeries389.Lambda_E389` | — | open，洞 1 = 自己，unpinned = 空（被 `L_E389_series_split` 钉住） |
| `LSeries389.coefficient_bound_aE389` | — | **trusted** |
| `LSeries389.summable_fE389` | — | **trusted** |

即：**对象债归零，分析债显形。** 剩下的一条洞是 `Lambda_E389`——反射公式（解析延拓 + 函数方程），
mathlib 没有自守 L 理论，这是这类形式化的公共边界，不是我们这边的疏忽。

### 仍然欠的（第 2 步及之后）

1. **二阶导数尾界**：`L''(1)` 的区间算术。这是唯一需要新数学的部分（估计 Σ_{n>N} 的二阶导尾）。
2. `L_E389_series_split` 的证明：反射公式在 s = 1 展开 + Γ(1) = 1（mathlib 有 Γ(1)）。
3. `LDoublePrime389_nonzero` 升级为定理（做完 1 即可）。
4. 陈述层面的降级仍未做：`analyticRankE389_eq_two`（"阶恰为 2"）在 sign = +1 下不能由函数方程免费得到，
   能机械闭合的只有 `L''(1) ≠ 0`。第 1 步做完后，这条 axiom 与 L 对象的联系依然只是**数值**的（1.5186 ≠ 0）。
5. `Curve389a1` 仍是**无约束对象**，而且它是 `axiom Curve389a1 : Type`——曲线本身是一个不透明**类型**，
   所以 `Rank Curve389a1 K`、`SelmerLayer` 那一层的一切都悬在它上面。这是比 `LDoublePrime389` 更深一层的对象债，
   本步未动（要动它等于把曲线换成真的 `WeierstrassCurve` 实例，工作量与第 1 步同级甚至更大）。

新增审计产物：`_lia_targets_ls389.txt`、`_lia_ls389_audit.md/.json`。

---

## 13. 路线 A 第 2 步：L''(1) 的展开式与二阶导尾界（2026-12-14）

`LDoublePrime389_nonzero` **已从 axiom 改为 theorem**（`BSD/Probe389/Probe389.lean:144`），全库 8834 jobs 构建通过。

### 13.1 手算出来的展开式（第 2 步的全部数学）

L(s) = φ(s)Λ(s)，φ(s) = α^s/Γ(s)，α = 2π/√389，b_n = αn，
Λ(s) = Σ a_n [ b_n^{s−2}Γ(2−s,b_n) + b_n^{−s}Γ(s,b_n) ]。记
J(b) = ∫_b^∞ log t·e^{−t}dt，K(b) = ∫_b^∞ (log t)²·e^{−t}dt。对每项微分两次、取 s = 1：

```
T_n(1)   = 2 b_n^(−1) e^(−b_n)
T_n'(1)  = 0                      ← 两个 log b_n 项精确抵消
T_n''(1) = 2 b_n^(−1) [ (log b_n)² e^(−b_n) − 2 log b_n J(b_n) + K(b_n) ]
```

因 Λ'(1) = Σ a_n T_n'(1) = 0，中间项消失：

```
L''(1) = C·L(1) + 2 Σ_(n≥1) (a_n/n) [ (log b_n)² e^(−b_n) − 2 log b_n J(b_n) + K(b_n) ]
C = φ''(1)/φ(1) = (log α + γ)² + π²/6 = 1.96607948922
```

**交叉项是减号。** 第一次写成了加号，`mid` 算出 1.9482438 而不是 1.51863——两种算法对不上才发现：
∂_sΓ(s,b)|_{s=1} = +J（被积函数 t^{s−1}log t·e^{−t} 在 b 上为正），而 Γ(2−s,b) 一侧带 −J，
两边相加得 −2log b·J。这个符号错误只靠"看起来对"是查不出来的，必须让两个独立算法互相咬。

### 13.2 数值证书（`BSD/Probe389/verify_double_split.py`，mpmath dps = 40）

```
alpha = 0.318570140967      C = 1.96607948922
L(1)  = −5.36e−42           （秩 2）
mid  (N = 800) = 1.5186330005768535405
tail (N = 800) = 1.03019e−114
(A) 展开式右端   = 1.5186330005768535405
(B) F''(1) 差分   = 1.5186330005764665218     （h = 1e−6）
差 (A)−(B)      = 3.87e−13                  （纯差分截断误差）
```

(A) 与 (B) 是两条互不依赖的算法：(A) 只用系数表 + J/K 积分 + 展开式，(B) 完全不碰展开式，
直接在反射级数上做二阶中心差分。(A) 与 Sage/Dokchitser 的 1.51863300057685 相符到 15 位。

### 13.3 Lean 结构（债的分层）

| 名字 | 形态 | 内容 |
|---|---|---|
| `logMoment k b` | **def** | ∫_(b,∞) (log t)^k e^(−t)，真积分 |
| `logMoment_zero` | **theorem** | k = 0 时 = e^(−b)（直接吃 Mathlib 的 `integral_exp_neg_Ioi`） |
| `phi389`、`cGamma389` | **def** | `cGamma389 = iteratedDeriv 2 phi389 1 / α`，不引入 trigamma |
| `gE389 n` | **def** | 上式方括号项，含真系数表 |
| `tailE389 N` | **def** | 4e^(−(α/2)N)，尾界常数 |
| `LDoublePrime389_double_split` | axiom | 展开式（解析等式，二阶层） |
| `gE389_tail_bound` | axiom | **第 2 步的核心估计**：尾 ≤ 4e^(−(α/2)N) |
| `midE389_800` | axiom | N = 800 有限和 ≥ 1.5（实值 1.51863） |
| `tailE389_800_lt` | **theorem** | 4e^(−127.4) < 1.5（纯初等：−(α/2)·800 ≤ −2，`exp_neg_one_lt_half`） |
| `LDoublePrime389_interval` | **theorem** | 展开式 + 尾界 ⟹ \|L''(1) − mid\| ≤ T |
| `LDoublePrime389_ne_zero_of_bounds` | **theorem** | mid > T ⟹ L''(1) ≠ 0 |
| `LDoublePrime389_nonzero` | **theorem** | 上面三条一装 ⟹ L''(1) ≠ 0 |

`lia` 判：`LDoublePrime389_nonzero` = open，**洞 4 条，无一 unpinned**：
`Lambda_E389`、`LDoublePrime389_double_split`、`gE389_tail_bound`、`midE389_800`。
`logMoment`、`phi389`、`cGamma389`、`gE389`、`tailE389`、`logMoment_zero`、`tailE389_800_lt` 全部 **trusted**。

### 13.4 顺手修的陈述错误

原来的 `axiom LDoublePrime389_nonzero : LDoublePrime389 1 != 0` 里 `!=` 是 Bool 层的 `bne`
（elaborate 成 `(bne (LDoublePrime389 1) 0) = true`），不是 `≠`。升级为 theorem 时改成 Prop 的 `≠ 0`。
这是 §11 里同一类病（"看起来像命题，其实是 Bool 测试"）的第二次现身。

### 13.5 还剩什么（第 2 步没做完的部分）

1. `gE389_tail_bound` 的证明。路线已通：分部积分 + `integral_exp_neg_Ioi` 得
   J ≤ e^(−b)(log b + 1/b)、K ≤ e^(−b)((log b)² + 2log b/b + 2/b²)；
   再用 (log x)² ≤ C_ε x^ε 与 e^(−αn) 合成几何衰减 `e^(−(α/2)N)`。缺的件是 Ioi 上的分部积分与
   (log x)² 的多项式—指数比较，Mathlib 都有的部件（`integral_Ioi_mul_deriv_eq_deriv_mul` 需要自己拼）。
2. `midE389_800` 的机制化：把 800 项逐项夹成有理区间（37a1 侧 `term_1 … term_800` 的同一套活），
   外加 log/exp 的区间算术。这是纯体力，不涉及新数学。
3. `LDoublePrime389_double_split` 的证明：反射公式必须在 Lean 里先被定义出来（现在是 axiom），
   即自守 L 理论——公共边界，与 `Lambda_E389` 同一笔债，不因本步而变化。

产物：`_lia_targets_ls389d.txt`、`_lia_ls389d_audit.md/.json`、`BSD/LSeries389Deriv.lean`、
`BSD/Probe389/verify_double_split.py`。

---

## §14 2026-12-14（续）— `gE389_tail_bound` 证完：第 2 步收口

§13.5 的第 1 条债务已清。`gE389_tail_bound` 从 axiom 变成**定理**，`lia` 判 **trusted，零洞**。
全库 `lake build BSD` 8834 jobs 通过；模块 `lake build BSD.LSeries389Deriv` 2774 jobs 通过。

### 14.1 证明链（全部在 `BSD/LSeries389Deriv.lean`，无新数学，但装配是真功夫）

| 名字 | 形态 | 内容 |
|---|---|---|
| `alphaE389_pos` | theorem | α = 2π/√389 > 0 |
| `integral_shift_one` | theorem | ∫_b^∞ (t−b)e^(−t) = e^(−b)（原函数 −e^(−t)(t−b+1)，FTC on Ioi） |
| `integrableOn_shift_two` | theorem | (t−b)²e^(−t) ∈ L¹(Ioi b)（Γ 积分 s = 3 限制） |
| `integral_shift_two` | theorem | ∫_b^∞ (t−b)²e^(−t) = 2e^(−b) |
| `abs_log_le` | theorem | \|log t\| ≤ \|log b\| + (t−b)/b（t ≥ b > 0） |
| `integrableOn_log_mul_exp` | theorem | log t·e^(−t) ∈ L¹(Ioi b) |
| `integrableOn_logsq_mul_exp` | theorem | (log t)²e^(−t) ∈ L¹(Ioi b)（(x+y)² ≤ 2x²+2y²） |
| `logMoment_combo` | **theorem** | (log b)²e^(−b) − 2log b·J + K = ∫_b^∞ (log(t/b))²e^(−t)dt |
| `logSq_int_le` | theorem | 上式 ≤ 2e^(−b)/b²（log(t/b) ≤ (t−b)/b + 积分单调） |
| `gE389_abs_le` | theorem | \|g_n\| ≤ 4e^(−b)/b²，b = α(n+1) |
| `tsum_geom_bound` | theorem | ‖Σ f‖ ≤ A/(1−c)，‖f n‖ ≤ A·c^n |
| `tail_geom_bound` | theorem | ‖f n‖ ≤ 4e^(−α(n+1))/(α(n+1))² ⟹ 尾 ≤ (8/α²)e^(−α(N+1))/(1−e^(−α)) |
| `gE389_tail_bound` | **theorem（原 axiom）** | \|2Σ_n g(n+N)\| ≤ tailE389 N |

关键一步是 `logMoment_combo`：它把 J、K 的**线性组合**换成一个**非负**的被积函数。
不做这一步，就得分别估 J 和 K，会带出 (log b)² 这种无界因子；做完之后尾界只剩几何级数。

### 14.2 `tailE389` 换了形状（诚实修正）

旧 `tailE389 N := 4·e^(−(α/2)N)`，坐标是 N 而不是 b，常数 4 偏小——**N = 0 处不成立**
（真值约 210 > 4）。证明过程自然长出来的形状是

    tailE389 N := (8/α²)·e^(−α(N+1)) / (1 − e^(−α))

它对**所有** N 成立，且 N = 800 时 = **4.36×10⁻¹⁰⁹**（旧的 4e^(−127.4) = 1.82×10⁻⁵⁵），
比实测尾 1.03×10⁻¹¹⁴ 只松 5.6 个数量级——旧界松 41 个数量级。

`tailE389_800_lt` 重证：0.3 < α < 0.34（`pi_gt_three` / `pi_lt_d4` + √389 的 19/20 夹逼）
⟹ 8/α² ≤ 89、1/(1−e^(−α)) ≥ 0.15（由 `Real.add_one_le_exp`）⟹ 商 ≤ 593.4；
再 e^(−801α) ≤ e^(−240) = (e^(−1))^240 ≤ (1/2)^240；合起来 ≤ 593.4·2^(−240) < 1.5（`norm_num`）。

### 14.3 审计前后（同一把尺，v0.2）

| 靶子 | 之前 | 现在 |
|---|---|---|
| `gE389_tail_bound` | open，洞 1（自身）+ unpinned 0 | **trusted，洞 0** |
| `LDoublePrime389_nonzero` | open，**洞 4** | open，**洞 3** |
| `LDoublePrime389_interval` | open，洞 2 | open，洞 2 |
| `midE389_800` | open，洞 2 | open，洞 2 |

`LDoublePrime389_nonzero` 剩下的 3 个洞，全部有名有姓：
`BSD.LSeries389.Lambda_E389`、`LDoublePrime389_double_split`、`midE389_800`。
本模块 21 个人写声明里 **16 trusted / 5 open**，无 fail、无 unpinned。

### 14.4 数值证书（`BSD/Probe389/verify_double_split.py`，mpmath dps = 40，新增两节）

(C) `logMoment_combo` 的两条独立路径（J/K 的闭式 vs 真积分 `mp.quad`）对到 **5.7×10⁻⁴²**：
    n = 1, 2, 5, 20, 100 全到机器精度；n = 389（b = 124）处被 mpmath 在 1e-57 量级的相对精度限制。
(D) 已证尾界 4.36375×10⁻¹⁰⁹ vs 实测 |tail| = 1.03019×10⁻¹¹⁴，比值 4.2×10⁵。

### 14.5 口径警告（必须写进任何对外文本）

`coefficient_bound_aE389 : ∀ n, |a_n| ≤ 2n` 在 n > 800 处是**空真**的（表外 a_n = 0）。
所以 `gE389_tail_bound` 形式上是"我们的截断级数"的尾界。它的数学内容在分析那一半：
对**任何**满足 |a_n| ≤ 2n 的系数序列，同一条界成立，且这条链**不碰任何 axiom**。
对真 L 函数，"|a_n| ≤ 2n" 由 Hasse + 乘性给出（本库未形式化）。
换句话说：这一轮把"分析债"清零了，"系数债"（真实 a_n 全部项）仍在，且它现在被隔离在
`coefficient_bound_aE389` 这一个点名的地方，而不是藏在尾界内部。

### 14.6 下一步

1. `midE389_800` 机制化：800 项逐项有理夹逼 + log/exp 区间算术（纯体力，37a1 侧 `term_1…term_800` 同款）。
2. `LDoublePrime389_double_split`：反射公式要在 Lean 里先被定义（自守 L 理论，公共边界）。
3. 若要连"系数债"一起清：把 Hasse 界形式化，或把 `aE389` 换成"真系数 + 有限表"的两段式接口。

产物：`BSD/LSeries389Deriv.lean`（重写，±700 行）、`BSD/Probe389/verify_double_split.py`（+2 节）、
`_lia_targets_ls389d_v2.txt`、`_lia_ls389d_audit_v2.md/.json`。


---
## §15 系数债收口：`aE389` 从"表 + 表外 0"换成"乘性组装 + 素数数据"（2026-12-15）

### 15.1 动的是什么

旧对象：`BSD/aE389_table.lean` 的
`aE389 n = if n <= 800 then aE389_raw n else 0`。
后果：`coefficient_bound_aE389 : ∀ n, |a_n| ≤ 2n` 在 n > 800 处空真（§14.5 的口径警告）。

新对象：两份文件。

| 文件 | 内容 | 性质 |
|---|---|---|
| `BSD/CoefMult.lean` | `ppSeq`（素数幂递推）、`aMult`（乘性组装，对所有 n 有定义）、`ppSeq_abs_le`、`aMult_abs_le_of_supp`、`aMult_abs_le` | 通**用接口**，不认任何曲线 |
| `BSD/CoefMult389.lean` | `aP389`（素数数据取自数点表）、`aMult389_eq_table`、`hasse389_int`、`hasse389`、`aE389_bound_of_supp` | 389a1 **实例化 + 可验性核对** |

定义（不是表）：
`b_0 = 1`，`b_1 = a_p`，`b_{k+2} = a_p·b_{k+1} − p·b_k`（Euler 因子的标准递推）；
`a_n = ∏_p b_{v_p(n)}(p)`。

### 15.2 三条新定理（全部 trusted，无 axiom）

| 定理 | 断言 | 证明方式 |
|---|---|---|
| `ppSeq_abs_le` | \|a_p\| ≤ 2√p ⟹ \|a_{p^k}\| ≤ (3√p)^k | 两步递推 + 三角不等式；常数 7 ≤ 9 是关键 |
| `aMult_abs_le_of_supp` | 素数因子上的 Hasse 型输入 ⟹ \|a_n\| ≤ n²√n | 3^{v_p} ≤ p^{2v_p}（p ≥ 2）与 ∏p^{v_p/2} = √n 合并 |
| `aMult_abs_le` | 所有素数都给 Hasse ⟹ 界对**所有 n** 成立 | 上一行的全局版，不认表 |

`aE389_bound_of_supp`：1 ≤ n ≤ 800 时 \|a_n\| ≤ n²√n，链条 =
`aMult389_eq_table`（表 ≡ 乘性组装）+ `aMult_abs_le_of_supp`（Hasse ⟹ 界）。

### 15.3 可验性（这是这一轮真正换来的东西）

* `aMult389_eq_table`：`native_decide` 逐项核对 **aMult aP389 m = aE389_raw m，m = 1..800**。
  两条独立路径（生成器逐项数点 + Euler 因子递推）在 800 个点上钉死。
  任何一项错位，此处立即失败 —— 不是"抄表"，是"表被验证"。
* `hasse389_int`：`native_decide` 核对表域内 139 个素数的 **a_p² ≤ 4p**（整数式）。
  这一步是**检查**而非输入：Hasse 型不等式在表域内被机器确认，不是假设。
* 界从"表外恒为 0"升级为"Hasse + 乘性 ⟹ 全局多项式界"。空真点消失。

### 15.4 口径（对外文本必须带）

1. `aP389` 在 p > 800 处取 0（本库未数点），故 `aE389_bound_of_supp` 覆盖 1 ≤ n ≤ 800。
   这不再是新的空真：`aMult_abs_le` 对**所有素数**陈述，一旦 p > 800 的素数数据被真数据填上，
   界自动延伸到全部 n，**证明一行不改**。这就是"可灌"。
2. 界是 n²√n 而不是 2n。2n 需要 Chebyshev 型**尖锐**素数幂界 \|a_{p^k}\| ≤ (k+1)p^{k/2}；
   初等两步递推只能给 3^k 型常数（要做尖锐需特征根/三角参数化）。n²√n 对尾界完全够用
   （指数衰减吃任意多项式），故先取初等版。
3. **分析侧尚未改挂**：`gE389` / `fE389` / `tailE389` 仍以表对象 `aE389` 定义，
   `gE389_tail_bound` 仍走 \|a_n\| ≤ 2n 那条链。把尾界挂到 `aMult` 接口上（常数按 n^{5/2} 重算）
   是下一轮的事，不在本轮宣称范围内。

### 15.5 审计（`_lia_coefmult_audit.md`，lia v0.2）

11 个靶子全部 **trusted，0 洞，0 unpinned**：

```
BSD.CoefMult.ppSeq / aMult / sqrt_pow' / ppSeq_abs_le / aMult_abs_le_of_supp / aMult_abs_le    native=0
BSD.CoefMult.aP389                                                                            native=0
BSD.CoefMult.aMult389_eq_table / hasse389_int / hasse389                                       native=1
BSD.CoefMult.aE389_bound_of_supp                                                              native=2
```

`native=k` 是 `native_decide` 留下的求值痕迹（`ofReduceBool`），不是洞：它记的是
"这条命题由编译器求值核对过"，而不是"有一步没证"。前 8 条连这一项都没有，全是纯证明项。
全库 `lake build BSD` 8834 jobs 通过；`lake build BSD.CoefMult BSD.CoefMult389` 3050 jobs 通过。

### 15.6 下一步（按价值排序）

1. 把 `fE389` / `gE389` 的定义换成 `aMult aP389`，重推 `gE389_abs_le`（常数从 4 变到含 (n+1)√(n+1)）
   与 `tail_geom_bound`（要 Σ√m e^{−αm} ≤ C e^{−αN/2}）—— 让尾界挂在接口上，彻底关掉 §14.5。
2. 素数数据扩域：p ≤ 800 → p ≤ 某个 N，只需重生成 `aP389` 与 `hasse389_int`，证明不改。
3. 尖锐化：\\(a_{p^k}\\) ≤ (k+1)p^{k/2}（特征根参数化），把界从 n²√n 降到 d(n)√n，甚至 2n。


---
## §16 分析侧接口化：尾界挂在乘法组装上（第 3 项债收口，2026-12-15 下午）

### 16.1 入口只有一个

旧链：`gE389_abs_le` → `tail_geom_bound` → `gE389_tail_bound`。
系数界**只在一处**进入分析：`gE389_abs_le` 里的
`hcoef : |a_{n+1}|/(n+1) ≤ 2`（来自 `coefficient_bound_aE389`，表外空真）。
`tail_geom_bound` 本身已经对 f 完全通用。所以"挂上接口"= 只换 `hcoef` 的输入形状。

### 16.2 新模块 `BSD/LSeries389Gen.lean`（7 条，全 trusted、0 洞）

| 名字 | 断言 | native |
|---|---|---|
| `CubicBound a C` | 定义：∀ m ≥ 1, \|a m\| ≤ C·m²√m | 0 |
| `gGen a n` | 通用截断项（把 gE389 的系数因子换成 a，`gGen ↑aE389 = gE389` 是 **rfl**） | 0 |
| `gGen_abs_le` | CubicBound a C ⟹ \|g_n\| ≤ (2C/α²)e^{−α(n+1)} | 0 |
| `gen_tail_bound` | ⟹ ‖2Σ_n g(n+N)‖ ≤ (4C/α²)e^{−α(N+1)}/(1−e^{−α}) | 0 |
| `aE389_cubic_bound` | 389a1 系数满足 CubicBound，C = 1 | 2 |
| `gE389_tail_bound_v2` | 389a1 尾界，常数 **4/α²** | 2 |
| `gE389_tail_bound_of_mult` | 旧形状 8/α² 也从接口链推出 | 2 |

`native=2` 全部来自 `aE389_bound_of_supp` 里的两次 `native_decide`（表核对 + Hasse 核对），
不是洞。前四条 `native=0`：**通用链是纯证明项**。

### 16.3 数学内容

推导只有一步实质：系数因子 |a_{n+1}|/(n+1) ≤ C(n+1)√(n+1)，乘方括号界 2e^{−b}/b²，
得 |g_n| ≤ 2C(n+1)√(n+1)e^{−b}/(α²(n+1)²) = (2C/α²)·e^{−b}/√(n+1) ≤ (2C/α²)e^{−b}。
多出来的 √(n+1) 被 `1/√(n+1) ≤ 1` 吃掉，于是尾界常数从 8/α² **降到 4/α²**。

数值（mpmath dps=30，α = 0.318570140966745）：

```
N = 800   新界 v2 = 2.181875e-109   旧界 v1 = 4.363749e-109   比值 = 2.0000
          实测 |tail| = 1.03019e-114
```

即新界松 2.12×10⁵ 倍（旧界松 4.24×10⁵ 倍），仍是 1.5 阈值之外的 10¹⁰⁹ 倍安全。

### 16.4 这一轮到底关掉了什么

关掉的是"分析依赖表"这一条：尾界现在陈述为
**"任何满足 CubicBound 的系数序列，其 g 尾 ≤ (4C/α²)…"**，
389a1 只是把 `aE389_cubic_bound` 喂进去。而 `aE389_cubic_bound` 的表域内部分走的是
`CoefMult389.aE389_bound_of_supp`（Hasse 机器核对 + 乘性组装），不是"表外为 0"。

**没有关掉的**（说清楚，别过度宣称）：表外 n > 800 处 `aE389 = 0` 这一事实仍在，
所以 389a1 的"真 L 函数"与"我们的截断级数"之间那一步仍靠 `L_E389_series_split` 的
口径约定。区别在于：以前这一步的空真藏在尾界的证明里，现在它被赶到接口之外——
只要把 p > 800 的素数数据填上（`aP389` 换真值，`aE389` 换 `aMult aP389`），
尾界连同 `CubicBound` 一行不改就延伸到全部 n。

### 16.5 待办（更新 §15.6）

1. ~~把尾界挂到接口上~~ —— 本轮完成（`LSeries389Gen.lean`）。
2. 可选：把 `LDoublePrime389_interval` 切到 `gE389_tail_bound_v2`（常数好一倍，数值无感）。
3. 素数数据扩域 p ≤ 800 → 更大域；`hasse389_int` 与 `aMult389_eq_table` 重跑即可。
4. ~~尖锐化到 (k+1)p^{k/2}（素数幂层）~~ —— §17 完成；全局 d(n)√n 层见 §17.6 第 3 条。

---

## §17 Chebyshev 尖锐化：素数幂界从 (3√p)^k 压到 (k+1)(√p)^k（2026-12-15）

### 17.1 新增模块

`BSD/ChebyshevBound.lean`（独立文件，只做纯算术 + 三角，不 import 任何 L 函数模块；
反向依赖 `BSD.CoefMult` 以复用 `ppSeq`）。两个命名空间：

- `BSD.Cheb`：第二类 Chebyshev 序列与界（自足，可单独复用）。
- `BSD.CoefMult`：在既有 `ppSeq` 上追加缩放恒等式与尖锐界（原文件一行未改）。

### 17.2 证明骨架（三角参数化，不是归纳硬凑）

序列层：
1. `chebSeq t`：c₀ = 1，c₁ = t，c_{k+2} = t·c_{k+1} − c_k。
2. `sin_add_sin_sub`：sin(x+y) + sin(x−y) = 2 sin x cos y（由 `Real.sin_add`/`sin_sub` + ring）。
3. `sin_step`：sin((k+3)θ) = 2cosθ·sin((k+2)θ) − sin((k+1)θ)。
4. `chebSeq_two_cos`：chebSeq (2cosθ) k · sinθ = sin((k+1)θ)，用 `Nat.twoStepInduction`，
   步进恰好是 `sin_step`。
5. `sin_abs_le_nat_mul`：|sin(nθ)| ≤ n|sinθ|（对 n 归纳 + `Real.abs_cos_le_one`）。
6. `chebSeq_abs_le`：|t| ≤ 2 ⟹ |c_k| ≤ k+1。分两支：
   |t| < 2 取 θ = arccos(t/2)（`Real.cos_arccos`），由 (4)(5) 得
   |c_k|·sinθ ≤ (k+1)·sinθ，再除掉 sinθ = √(1−(t/2)²) > 0；|t| = 2 时 c_k(2) = k+1、
   c_k(−2) = (−1)^k(k+1)，各自归纳。

系数层：
7. `ppSeq_eq_cheb`：b_k = (√p)^k · c_k(a_p/√p)。关键恒等式 √p·√p = p 把
   递推 b_{k+2} = a_p·b_{k+1} − p·b_k 与 c 的递推对齐。
8. `ppSeq_abs_le_sharp`：|a_p| ≤ 2√p ⟹ |b_k| ≤ (k+1)(√p)^k。
   |a_p|/√p ≤ 2 → 用 (6) → 乘 (√p)^k。
9. `ppSeq_abs_le_of_sharp`：尖锐界 ⟹ 旧界 (3√p)^k（一致性检查，防止两层定义漂移）。

### 17.3 数值对照

p = 13，a_p = 4（|4| ≤ 2√13 ≈ 7.211）：

| k | b_k（`#eval` 实测） | 尖锐界 6·13²·√13 ≈ 3656.0（k=5） |
|---|---|---|
| 0 | 1 | 1 |
| 1 | 4 | 4 |
| 2 | 3 | — |
| 3 | −40 | — |
| 4 | −199 | — |
| 5 | −276 | 3656.0 |

`#eval` 输出 −276，与手算一致（b₂ = 4·4−13 = 3，b₃ = 12−52 = −40，b₄ = −160−39 = −199，
b₅ = −796+520 = −276）。这条 `#eval` 留在文件末尾当"编译期冒烟测试"。

### 17.4 审计

`_lia_cheb_audit.md` / `.json`：**10 靶全部 trusted，洞 0，native 0，unpinned 0**。

靶子：`chebSeq`、`sin_add_sin_sub`、`sin_step`、`chebSeq_two_cos`、`sin_abs_le_nat_mul`、
`chebSeq_abs_le`、`ppSeq_eq_cheb`、`ppSeq_abs_le_sharp`、`ppSeq_abs_le_of_sharp`、`ppSeq_abs_le`。

注意最后一条 `ppSeq_abs_le` 也在靶里，且仍 trusted —— 说明尖锐化是**纯增量**，
没有把旧定理变成"由新定理反推"的循环。

### 17.5 口径声明（对外必须带）

1. **只有素数幂层尖锐了**。全局层 `aMult_abs_le`（|a_n| ≤ n²√n）本轮**未改**，仍是 3^k 常数
   经 ∏ 得 n²√n。把它压到 d(n)√n 需要额外一步 ∏(v_p+1)·p^{v_p/2} = d(n)·√n，
   本轮没写（见 17.6）。
2. `CubicBound` 的 C 仍是 1（n²√n）。尾界常数 4/α² 因此不变，N=800 处 2.181875e-109 不变。
3. 尖锐界的输入与旧界**完全相同**（|a_p| ≤ 2√p，`hasse389` 已给），所以把全局层换掉
   只是一行引用的替换，不需要任何新的数点数据。
4. 本模块不引入 axiom、不用 `native_decide`：10 靶 native 计数为 0，比 CoefMult389 那批更干净。

### 17.6 待办（更新 §16.5）

1. ~~把尾界挂到接口上~~ —— §16 完成。
2. ~~尖锐化到 (k+1)p^{k/2}（素数幂层）~~ —— **本轮完成**（§17）。
3. 全局层尖锐化：新增 `aMult_abs_le_sharp : |aMult f n| ≤ d(n)·√n`（输入同 `aMult_abs_le_of_supp`），
   再让 `CubicBound` 的 C 从 1 降到"d(n) 相关的 C"——这一步要把 `CubicBound` 的常数结构改成
   "带除数函数因子"，属于接口改动，需要重新审计 `LSeries389Gen` 那 7 个靶。
4. `LDoublePrime389_interval` 切到 `gE389_tail_bound_v2`（常数好一倍，数值无感）—— 仍未动。
5. 素数数据扩域 p ≤ 800 → 更大域；`hasse389_int` 与 `aMult389_eq_table` 重跑即可。


---

## §18 计算信任公理降债：161 → 57（2026-12-15）

### 18.1 一句话

`aE_bound` 那 101 条 `native_decide.ax_*` 和 `part3_eq` 的 3 条，全换成 `decide`。
`weak_BSD_37a1` 端到端闭包从 **177 项降到 73 项**（13 数学 + 3 逻辑 + **57** native）。

### 18.2 为什么能换

`native_decide` 把判定交给编译后的本地代码，为安全起见在证明里留下
`Lean.ofReduceBool` 形态的信任公理（每个 case 一条）。
`decide` 走的是 **kernel 归约**：`Decidable` 实例直接 whnf 到 `Bool`，不产生任何公理。

`aE_bound` 的目标是

    |aE m| ≤ 2 * (m : ℤ)     （m ≤ 100，`interval_cases` 拆成 101 个 case）

每个 case 里 `aE m` 是具体整数、`2*m` 是具体整数，判定只是整数比较——
kernel 归约毫无障碍。所以这 101 条公理**本来就不需要存在**，是 `native_decide` 的副作用。

`part3_eq` 里 `aE 1 = 1`、`aE 2 = -2`、`aE 3 = -3` 同理。

### 18.3 证据

`_lia_lprime_audit.md`（5 靶全 trusted）：

| target | holes | native | logic |
|---|---|---|---|
| `aE_bound` | 0 | **0** | 1（`propext`） |
| `aE_bound_all` | 0 | 0 | 3 |
| `aE_bound_unbounded` | 0 | 0 | 3 |
| `part3_eq` | 0 | 0 | 3 |
| `lprime1_summable` | 0 | 0 | 3 |

注意 `aE_bound` 的闭包只剩 `propext`，连 `Classical.choice` 都不需要——
它是纯构造性的有限计算，这在宣传口径上比"trusted"更强。

`#print axioms BSD.weak_BSD_37a1` 前后对照：

| 项 | 改前 | 改后 |
|---|---|---|
| 数学 axiom | 13 | 13 |
| 逻辑公理 | 3 | 3 |
| native 计算信任 | 161 | **57** |
| 合计 | 177 | **73** |

native 57 的构成（全部含不可计算对象，kernel 无法归约）：

| 来源 | 条数 | 内容 | 为何留 |
|---|---|---|---|
| `LSeries5.term_1..50` | 50 | 部分和逐项数值界 | 含 `E1`（积分）、`Real.exp` |
| `LSeries5.crude50_ge_R` | 5 | 粗界数值比较 | 含 `Real.sqrt`/`exp` |
| `LSeries5.coefficient_bound_aE5` | 1 | aE5 系数界 | 同上（可另用 CoefMult 尖锐界替代，见 18.5） |
| `LSeries5.exp_neg_alpha_51_lt` | 1 | `exp` 数值界 | `Real.exp` |

### 18.4 回归

- `lake env lean BSD/LPrime.lean`：18.2 s 通过（**比 native 版本快**，省掉 C 代码生成与编译），仅遗留
  `if_pos`/`if_neg` 的 deprecated 警告（与本改动无关）。
- `lake build BSD`：8834 jobs 全部通过。
- 数值结论（`Lprime1 > 0`、`0.1337 ≤ E1(b1)` 等）一个都没动：只改证明策略，不改定义、不改表。

### 18.5 口径（对外必须准确）

1. 不能说"161 条全是数学假设"——它们本来就是计算信任，不是数学假设；
   也不能说"全消掉了"——**57 条还在**，且都是含不可计算实分析对象的数值断言。
2. 准确说法：**"端到端闭包的信任面从 177 项降到 73 项，其中 104 条因证明策略从
   `native_decide` 改为 kernel `decide` 而消失，且 13 条数学 axiom 一条未减。"**
3. 剩下 57 条再降需要区间算术框架（把 `term_i` 的数值断言换成有理区间证书），
   成本远高于收益；`coefficient_bound_aE5` 那 1 条可用 §17 的尖锐界替代，但只有 1 条，纯洁癖。
4. 这次降债没有引入任何新假设、没有改任何数值、没有削弱任何定理——
   **papered 的定理集合完全不变，只是"证明的依赖合同"变干净了**。这正是"在证明过剩的世界里提供检验"该有的动作。

---

## §19 把"表"变成"证书"：389a1 系数表的可复算化（2026-12-15）

### 19.1 问题

`aE389_raw` 是 801 行硬编码表。它在 Lean 里的样子和一条 axiom 没有区别：
可读、可用、不可查。§18 降的是**逻辑层**的信任面（161 → 57）；
这一节降的是**数据层**的洞——lia.py 那类工具看不见它，因为 `#print axioms` 不会说"这张表对不对"。

### 19.2 结构性洞察：信息量只在 139 个素数

`aMult389_eq_table : ∀ m ∈ [1,800], aMult aP389 m = aE389_raw m` 已经证明：
表在合数处与 Hecke 递推完全一致。于是

> 表的全部独立信息量集中在 139 个 `a_p` 上；其余 661 个合数项是递推（定理）的必然结果。

这条把"801 个数的信任"压缩成"139 个数的信任"，且 Lean 侧零改动——
`aMult389_eq_table` 本来就在做这件事，只是此前没人把它读成这个意思。

### 19.3 139 个 `a_p`：三条路径 + 一条独立判据

| 范围 | 方法 | 依据 |
|---|---|---|
| 138 个好素数 | `legendre`：`a_p = −Σ_x χ(4f(x)+1)` | 欧拉判别法 |
| 同上 | `ytable`：预建 `cnt[R]=#{y:y²+y≡R}`，再 `a_p = p − Σ_x cnt[f(x)]` | 直接计数（实现完全不同） |
| 同上（可选） | `pari`：`ellcard(ellinit(...))` | 外部第三方实现 |
| p = 389 | `cone_split` 切锥判据 | Tate 局部因子 |

前两条必须逐项相等，否则脚本退出码 2。

**p = 389 必须单列**：曲线在 F₃₈₉ 上奇异，点计数公式不适用。两路一致只说明它们算的是
同一个"非奇异部分点数"，不构成论证。正确判据：

```
奇点：2y+1=0 ⟹ y₀=(p−1)/2 且 3x₀²+2x₀−2 ≡ 0
切锥：u² = c·v²，c = 3x₀+1
分裂 ⟺ c 是 QR ⟺ a_p = +1
```

算出 `a_389 = +1`（split multiplicative），与表一致。

调试记录：第一版 `legendre` 直接用了 `f(x)` 当判别式，忘了曲线是 `y²+y=f(x)`（不是 `y²=f(x)`），
正确判别式是 `4f(x)+a₃² = 4f(x)+1`。两路立即报分歧（p=2 起），修正是本轮的实际收益之一——
**这正是"两条路径"存在的意义：单路径的错误无人发现，双路径的错误会在第一秒爆出来。**

### 19.4 结果

```
[1/4] 138 个好素数：legendre + ytable  0.0s
[1b] p=389（乘法约化，切锥判据）：a_p = +1  split multiplicative
[2/4] Hecke 递推组装 a_n，n ≤ 800
[3/4] |a_p| ≤ 2√p（139 个素数）通过
[4/4] a_n 哈希 sha256 = 9b69f923f824b0c6e553b8a490284512b25b8c89ff9a7455f317938f77857e60
VERIFY OK：a_n 哈希一致
VERIFY OK：139 个素数三元组一致
Lean 表 ↔ 证书：1..800 共 800 项逐项一致  ✓
```

全套 **0.1 秒**，纯整数、纯标准库、无网络。`--check-lean` 反向解析 Lean 源，与证书 800/800 一致。

### 19.5 落地位置

- 数学本体：`C:\proj2\certs\`（`gen_aE389_cert.py`、`aE389_cert.json` 21 KB、`aE389_cert.csv`、`SHA256SUMS`、`README.md`）。
- 对外仓库：`Windows-RH-Lean-PC4/certs/`（同一套；PC4 内无 Lean 表时 `--check-lean` 优雅跳过）。
- `BSD/CoefMult389.lean` 的模块 docstring 已加一节指向证书；11 靶重审计全 trusted。
- PC4 `README.md` 新增 "Companion: coefficient certificates" 一节。

### 19.6 口径边界（对外必须带）

1. **表只覆盖 n ≤ 800**。表外 `aE389 n = 0` 是截断级数口径，不是真系数为 0；
   真 L 与截断级数的差额由 `L_E389_series_split` 的口径声明承担。
2. **证书证明的是"从 [0,1,1,−2,0] 出发数点得这些数"**。曲线识别（它确为 389a1）靠
   导子 389 + 秩 2 + L''(1) ≈ 1.518633 的端到端复算，不在这份证书范围内。
3. `legendre` 与 `ytable` 是同一恒等式的两种实现，**不是两个独立数学命题**；
   真正的外部独立性来自 `pari` 路径。本机无 `gp`，故 `pari` 未跑（JSON 中 `pari_agrees: null`）。
4. 证书不改变任何 Lean 证明：`aMult389_eq_table` 仍是 native_decide，仍是 1 条 native 计数。

### 19.7 剩余

- 37a1 的表（`aE_table.lean`，101 项）可同法证书化：p ≤ 100 只有 25 个素数，脚本照抄，约半小时。
- 若要彻底消掉 `aMult389_eq_table` 的 native：实测单项 `decide` 需 `maxRecDepth 20000`、约 1 秒，
  800 项不可行（牵涉 `Nat.factorization` 的 kernel 归约）。保留 native 是正确选择。

---

## §20 37a1 表补证 + 切锥公式的两处硬编码被抓获（2026-12-15）

### 20.1 第二条证书记录下来

`certs/gen_aE37_cert.py` + `aE37_cert.json`：37a1（`y²+y = x³−x`，N = 37，rank 1），
25 个素数 / 100 项，哈希 `e62da89c7cdad738…`，`--check-lean` 100/100 一致。

| 曲线 | 素数 | 项数 | a_N 类型 | 哈希 |
|---|---|---|---|---|
| 389a1 | 139 | 800 | **+1** split | `9b69f923…` |
| 37a1 | 25 | 100 | **−1** non-split | `e62da89c…` |

### 20.2 复制脚本抓出两个潜伏 bug

`ap_conductor`（切锥判据）里我此前写了两处硬编码，389a1 因为 a₂ = 1 恰好掩盖，37a1（a₂ = 0）立刻暴露：

| 位置 | 错写 | 正确 | 症状 |
|---|---|---|---|
| 切锥系数 | `c = 3x₀ + 1` | `c = 3x₀ + a₂`（= f''(x₀)/2） | 37 得 +1，表为 −1 |
| 判别式 | `disc = 4 − 12a₄` | `disc = 4a₂² − 12a₄` | 奇点 x₀ 解错，连带 c 错 |

第一次跑 37a1 就报：

```
!! Lean 表与证书分歧 2 项：[(37, -1, 1), (74, 2, -2)]
```

两项是连锁的：a_37 错 ⟹ a_74 = a_2·a_37 = (−2)(−1) = 2 也错成 −2。修完两条，37a1 得
`a_37 = −1`（non-split multiplicative），100/100 一致；389a1 哈希不变（`3x₀+a₂` 在 a₂=1 时
退化回 `3x₀+1`，`4a₂²=4`）。

**教训写进 README 了**：单曲线单路径的 bug 无人发现；单曲线双路径只能抓"同一恒等式的两种实现"
之间的错；**跨曲线的同构代码**才能抓出"参数被硬编码"这一类错。这也是本轮"顺手补 37a1"
真正的收益——不是多一张证书，是多一个测试用例。

### 20.3 落点

- `C:\proj2\certs\`：`gen_aE37_cert.py`、`aE37_cert.json`（3.9 KB）、`aE37_cert.csv`、`SHA256SUMS.aE37`、README 改为双曲线版。
- `PC4/certs/`：同套已同步；PC4 `README.md` 的证书一节改为两行表格。
- PC4 内无 Lean 表时，两个脚本的 `--check-lean` 均优雅跳过并 `exit 0`（已实测）。

### 20.4 仍未做

- `pari` 路径：本机无 `gp`，两曲线的 `pari_agrees` 都是 `null`。装上 PARI 后跑一次即可把
  外部独立性这一栏补成 `true`。
- 若日后把 `aE389 n`（n > 800）与 `aE n`（n > 100）的截断改成真系数，两张表都要扩域，
  证书脚本改 `NMAX` 即可重生成。

---

## §21 全局层尖锐化：n²√n → d(n)√n → 2n，尾界常数再除 (N+1)²（2026-12-15）

§17 只尖锐了素数幂层，全局层仍是 3^{v_p} 经 ∏ 得 n²√n。本节把全局层补完，并再往下一层压到线性。

### 21.1 三层界

| 层 | 定理 | 界 | 相对上一层的来源 |
|---|---|---|---|
| 素数幂 | `ppSeq_abs_le_sharp`（§17） | \|a_{p^k}\| ≤ (k+1)p^{k/2} | 三角参数化 |
| 全局 | **`aMult_abs_le_sharp`** | \|a_n\| ≤ d(n)√n | ∏(v_p+1)·p^{v_p/2} = d(n)√n |
| 线性 | **`aMult_abs_le_linear`** | \|a_n\| ≤ 2n | d(n) ≤ 2√n（约数配对） |

`d(n)` 即 `(Nat.divisors n).card`。三层是**同一输入的逐级收紧**：都只要 `|a_p| ≤ 2√p`
（`hasse389`），不需要任何新的数点数据。

### 21.2 新文件（全部纯增量）

| 文件 | 内容 | 行数 |
|---|---|---|
| `BSD/CoefMultSharp.lean` | `aMult_abs_le_of_supp_sharp` / `aMult_abs_le_sharp` / 与旧界的一致性 | ~115 |
| `BSD/CoefMult389Sharp.lean` | `aE389_bound_of_supp_sharp`（1..800 域内） | ~80 |
| `BSD/CoefMultLinear.lean` | `card_divisors_le_two_sqrt` + 线性界 + 389 版 | ~185 |
| `BSD/CoefMultLinearTail.lean` | `LinearBound` / `gGen_abs_le_linear` / `gen_tail_bound_quad` / 尾界线性版 | ~200 |

原有文件**一行未改**：`CoefMult.lean`、`CoefMult389.lean`、`LSeries389Gen.lean`、
`ChebyshevBound.lean` 全部保持原样，新旧两链并存可交叉核对。

### 21.3 唯一非平凡的新数学：d(n) ≤ 2√n

约数成对 `d ↔ n/d` 关于 √n 对称：令 A = {d ∣ n : d² ≤ n}、B = {d ∣ n : d² > n}，则

- A ⊆ [1, ⌊√n⌋] ⟹ |A| ≤ √n（`Nat.le_sqrt`）；
- `d ↦ n/d` 是 B → A 的单射（d² > n 且 d ∣ n ⟹ n/d < d 且 (n/d)² < n），故 |B| ≤ |A|。

于是 d(n) = |A| + |B| ≤ 2√n。Lean 侧 `card_divisors_filter_not_le_sqrt` 是这条单射，
`card_divisors_le_two_sqrt` 由 `omega` 收口。Mathlib 只有 `card_divisors_le_self`（d(n) ≤ n），
**没有 `2√n` 这个界**——这是本节唯一需要自己证的算术。

### 21.4 尾界：丢掉的 1/√m 换成了 1/m²

`gGen_abs_le` 里有一处 `√m/m ≤ 1`（原第 99–100 行），把 1/√m 丢掉了。线性界不再需要这一步：
\|a_m\|/m ≤ C 直接给

  \|g_n\| ≤ (2C/α²)·e^{−α(n+1)}/(n+1)²

再对尾巴用 `(n+N+1)² ≥ (N+1)²` 提出常数，得

  \|2Σ g_{n+N}\| ≤ (4C/α²)·e^{−α(N+1)} / ((N+1)²(1−e^{−α}))

C = 2（`aE389_linear_bound`），故 `gE389_tail_bound_linear` 常数 8/α²。

| N = 800 | 值 |
|---|---|
| `gE389_tail_bound_v2`（4/α²） | 2.181875e−109 |
| **`gE389_tail_bound_linear`（8/α²/(N+1)²）** | **6.801344e−115** |
| 改善 | ×320800.5 = (801)²/2 |

改善因子恰为 (N+1)²/2：平方来自 1/m²，那个 2 来自 C 从 1 涨到 2（线性界的 C = 2）。

### 21.5 审计（12 靶，全 trusted）

| 靶 | native | 说明 |
|---|---|---|
| `aMult_abs_le_of_supp_sharp` / `aMult_abs_le_sharp` / `aMult_abs_le_of_sharp` / `card_divisors_le_self_real` | 0 | 纯抽象 |
| `aE389_bound_of_supp_sharp` / `_sharp_implies_old` / `aE389_bound_linear` / `_linear_implies_old` | 2 | 继承表本身的 native |
| `card_divisors_le_sqrt_of_sq_le` / `card_divisors_filter_not_le_sqrt` / `card_divisors_le_two_sqrt` / `card_divisors_le_two_sqrt_real` | 0 | 纯算术 |
| `gGen_abs_le_linear` / `gen_tail_bound_quad` | 0 | 纯分析 |
| `gE389_tail_bound_linear` | 2 | 继承表 |

**信任面零增长**：两条 389 界的 native 全是 2，与旧版 `aE389_bound_of_supp` /
`gE389_tail_bound_v2` 完全相同——尖锐化和线性化都没有引入一条新的信任公理。

### 21.6 口径声明

1. **`CubicBound` 没动**。§17.6 第 3 条原本设想把 `CubicBound` 的常数结构改成带 d(n) 因子，
   那要重审 `LSeries389Gen` 的 7 个靶。实际走的是**旁路**：新定义 `LinearBound`（\|a_m\| ≤ C·m），
   新文件里另起一条链，旧链一字不改。代价是两个接口并存；收益是旧尾界的每一条都还能独立站住。
2. **`tailE389`、`LDoublePrime389_interval` 没切**。数值上新尾界好 5 个量级，但下游区间估计
   （`L''(1)` 的区间）还挂在 `gE389_tail_bound_v2` 上。切换是纯替换，应在下一轮单独做并重跑
   区间数值，避免把"界更紧"和"区间变窄"两件事混成一次提交。
3. **d(n) 的尾部求和没有做**。若哪天要用 \|a_n\| ≤ d(n)√n 而不经过 2n，需要注意
   Σ d(m) e^{−αm} 本身不是几何级数（d 增长慢于任何指数，但仍要一条"d(m) ≤ 2√m"之类的
   初等界把它压回几何形状）。本文件正是用 d(n) ≤ 2√n 一步跳到线性，绕开了这个问题。
4. **表外仍是截断**。`aE389 m = 0`（m > 800）让线性界在表外平凡成立（0 ≤ 2m），
   这不是关于真系数的陈述，见 `certs/README.md` §6 第 1 条。

---

# 22. 换地基：Rank 从公理变成定义（2026-12-15）

## 22.1 先否掉一个错误论证（记在账上）

上一轮我提出"用模 p 约化的关系格下标 gcd = 1 证明两点 ℤ-无关"。**这是错的。**

设 `Λ = {(a,b) : aP + bQ = 0} ⊆ ℤ²`，`Λ_p` 为模 p 的关系格。`Λ ⊆ Λ_p` 只给出

```
[ℤ²:Λ] = [ℤ²:Λ_p] · [Λ_p:Λ]
```

即 `index(Λ)` 是 `index(Λ_p)` 的**倍数**。独立要的是 `index(Λ) = ∞`，
而 `index(Λ_p)` 有限。**有限商永远推不出无限下标**；取 gcd 得到的是
"gcd | index(Λ)"，与 `Λ = 0` 无关。

正确工具是 Néron–Tate 高度配对正定：`ĥ(P) = 0 ⟺ P` 挠，
`P₁,…,P_r ℤ-无关 ⟺ det(⟨P_i,P_j⟩) > 0`。第二阶段的证书因此改走高度矩阵。

## 22.2 地基文件（`BSD/Foundation.lean`，namespace `BSD.Found`）

| 对象 | 内容 | 闭包 |
|---|---|---|
| `W37` | `[0,0,1,-1,0]`，`y²+y = x³−x` | — |
| `W389` | `[0,1,1,-2,0]`，`y²+y = x³+x²−2x` | — |
| `W37_Δ` / `W389_Δ` | `Δ = 37` / `Δ = 389`（均等于导子） | 3 逻辑 |
| `P0_37` / `O389` / `G389` | `(0,0)` / `(0,0)` / `(1,0)`，方程由 `norm_num` 验 | 3 逻辑 |
| `mwRankCard` | `Module.rank ℤ (W.Point)`（`Cardinal`，无条件正确） | — |
| `mwRank` | 上者的 `.toNat`（`ℕ`，仅当秩有限时忠实） | — |
| `one_le_rank_of_infinite_order` | 无限阶点 ⟹ `1 ≤ rank` | 3 逻辑 |

`one_le_rank_of_infinite_order` 用到 `Module.one_le_rank_iff`
（`1 ≤ rank ↔ ∃ 单射 R →ₗ M`），取 `n ↦ n • P`，注入性即"无限阶"。
旧地基里这条是公理 `rank_ge_one_of_infinite_point`。

**命名冲突**：`BSD.Main` 已有 `mwRank (E K : Type) : ℕ`，所以新东西一律放
`namespace BSD.Found`，第一次裸放导致 `import BSD.Main` 报
`environment already contains 'BSD.mwRank.eq_1'`。

## 22.3 第二阶段文件（`BSD/MWFinite.lean`）

把"`E(ℚ)` 有限生成"从公理改成结构：

```
∃ h : E(ℚ) → ℝ 满足 Stoll 四条  ⟹  AddGroup.FG E(ℚ)  ⟹  rank < ℵ₀
```

| 定理 | 陈述 | 闭包 |
|---|---|---|
| `rank_lt_aleph0_of_fg` | `AddGroup.FG G → Module.rank ℤ G < ℵ₀`（经 `Module.Finite.iff_addGroup_fg`） | 3 逻辑 |
| `fg_of_height` | Stoll 四条 ⟹ `AddGroup.FG G`（转调 Mathlib `AddCommGroup.fg_of_descent'`） | 3 逻辑 |
| `rank_lt_aleph0_of_height` | 上两者复合 | 3 逻辑 |
| `one_le_mwRank_of_height` | 高度函数存在 + 无限阶点 ⟹ `1 ≤ mwRank W`（`ℕ` 值，`hfin` 由高度函数导出） | 3 逻辑 |

十二个声明闭包全部为 `[propext, Classical.choice, Quot.sound]`：**零数学公理、零 native**。

## 22.4 高度矩阵证书（`certs/gen_indep389.py`）

`certs/aE389_indep_cert.json`，schema `bsd-indep-cert/1.0`，200 位十进制精度：

```
H = [[0.3270007737, 0.0585226748],
     [0.0585226748, 0.4767116593]]
det H  = 0.1524601779431437516…
eig_min= 0.3068391612…
```

`eig_min > 0` ⟹ `P=(0,0)`、`Q=(1,0)` 在 `E(ℚ)/tors` 中 ℤ-无关 ⟹ `rank 389a1 ≥ 2`。

**交叉验证（意外收获）**：`det H` 就是 389a1 的调节子（torsion 平凡），
其值与 `GrHChain389.lean` 里硬编码的括号 `0.1524600 ≤ Reg389 ≤ 0.1524602` 相容：

```
0.1524600 ≤ 0.15246017794… ≤ 0.1524602   ✓
```

也就是说该括号第一次有了独立来源——不再是手填常数，而是两个生成元的高度矩阵行列式。

## 22.5 剩余缺口（不许含混）

1. **上界 `rank ≤ 2` 没有**。高度矩阵只给下界；上界要 `E(ℚ)/2E(ℚ)` 有限 + 显式生成元覆盖，
   仍缺 `E(ℚ)/2E(ℚ)` 有限性这一块原料。
2. **高度函数本身没在 Lean 里构造**。`fg_of_height` 只是把 `∃h` 当参数；
   Néron–Tate 高度的构造（局部高度 + 交截理论）没做，这是目前唯一的结构性缺口。
3. **`mwRank`（ℕ）的忠实性依赖 (2)**。在 (2) 之前，`Cardinal.toNat` 在无限基数上取 0，
   `ℕ` 值秩不可信；`mwRankCard` 无此问题。
4. **数值证书不是 Lean 证明**。`det H > 0` 是 200 位浮点判定；
   严格化需要在 Lean 里构造高度并证明正定，或改用区间算术把误差围死。

## 23. 第三阶段（上）：点高度、Northcott、四条里补上两条

目标：Stoll 四条前提（`fg_of_height` 的输入）逐条落地。

### 23.1 做了什么

`BSD/Height.lean`（namespace `BSD.Found`，约 175 行）：

| 声明 | 内容 | 对应 Stoll |
|---|---|---|
| `hQ : ℚ → ℝ` (`abbrev`) | `Height.logHeight₁` | 原料 |
| `hQ_nonneg` | `0 ≤ hQ q`（实为 `0 < …`） | — |
| `finite_hQ_le` | 单变量 Northcott | 原料 |
| `pointHeight W : W.Point → ℝ` | `O ↦ 0`，`some x y ↦ max (hQ x) (hQ y)` | 原料 |
| `pointHeight_zero / _nonneg` | — | **第 2 条 `h ≥ 0`** |
| `Δ_ne_zero` | `W.Δ ≠ 0 ↔ IsElliptic` | 原料 |
| `finite_setOf_pointHeight_le` | 有限性（经 `ℚ×ℚ → Point` 的显式满射论证） | **第 4 条 Northcott** |
| `instance Northcott (pointHeight W)` | 类实例化 | 同上 |
| `one_le_mwRank_of_parallelogram` | 只吃 H₁（`G ⧸ 2G` 有限）、H₃（平行四边形律） | 收口 |

### 23.2 闭包（kernel 验，16 条）

`_check_foundation.lean` 重跑，16 条声明全部 `[propext, Classical.choice, Quot.sound]`，
无 `sorryAx`、无自定义 `axiom`。`lake build BSD` 8848 jobs 通过。

### 23.3 关键结论：四条 → 两条

`fg_of_height` 的四个前提里，第 2、4 条现在是**定理**，不是假设。
剩下的：

1. **第 1 条 `E(ℚ)/2E(ℚ)` 有限（2-下降）** —— 完全没做。
2. **第 3 条近似平行四边形律** —— 需要 bidegree (2,2) 的高度比较。

对第 3 条摸到的实情：Mathlib 有
`abs_logHeight_addSubMap_sub_two_mul_logHeight_le`（单变量 `Fin 3 → K`，
`|h(Fx) − 2h(x)| ≤ C`，F = `WeierstrassCurve.addSubMap`，即 [2] 的射影形式），
也有 `WeierstrassCurve.Affine.Point.sym2x`（`Sym² W → Sym² ℙ¹ ≃ ℙ²`，
`![x_P x_Q, x_P + x_Q, 1]`）——平行四边形的**几何发动机**其实已就位。

真正缺的是 `Height.logHeight_eval_le'` 的**双变量版**：
现版本只吃 `IsHomogeneous N`（单一分级），而 `x(P+Q)+x(P−Q)`、`x(P+Q)·x(P−Q)`
在 `(x_P, y_P, x_Q, y_Q)` 里是双次数 (2,2)，证不了。这是给 Mathlib 补一条可复用引理的活，
不是本项目内部的三行 glue。估计 1–2 天。

### 23.4 仍未做

- `rank ≤ 2` 上界（要第 1 条 + 显式生成元覆盖）。
- `mwRank : ℕ` 的 `hfin` 口径未改（`mwRankCard` 无条件正确）。
- `det H > 0` 仍是 200 位浮点判定。

## 24. 陈述对齐（第二件）：主语钉死，数值分账

产出三件：

1. `BSD/StmtAlign.lean`（namespace `BSD.Stmt`，约 105 行）：
   - 十项系数 `rfl`；`Δ` 沿用 `W389_Δ` / `W37_Δ`；
   - `W389_equation` / `W37_equation`：`Affine.Equation W x y ↔` 具体方程（`linarith` 收口）；
   - `points_on_curve`：(0,0)、(1,0) 在曲线上，kernel 验，不引 `ellgenerators`；
   - `claim_rank389` / `claim_rank37`：命名过的 `Prop`，秩的 **Cardinal 口径**；
   - `mwRank_eq_toNat : mwRank W = (mwRankCard W).toNat`（`rfl`）——`toNat` 陷阱的可核版本。
   闭包：3 条逻辑公理，无 `sorry`。`lake build BSD` 8849 jobs 通过。

2. `certs/gen_stmt_align.py` + `certs/STMT-ALIGN.json`：PARI 复算导子/极小性/挠/秩/生成元/
   `a_p`/调节子，`--emit --verify` 双通。389a1：N=389、Δ=389、极小、挠 1、秩 2、
   生成元 `[[0,0],[1,0]]` 与声称一致、`det H = 0.152460177943143751624…`；
   37a1：N=37、秩 1、生成元 `[[0,0]]`、`det H = 0.051111408239968840235…`。

3. `STMT-ALIGN.md`：逐项并排列"这一项由谁验"。核心结论：
   - **定理（kernel）**：系数、方程、判别式、点在曲线上；
   - **Lean 无对象**：导子、挠结构；
   - **未证**：秩 = 2（`claim_rank389` 只是个 `Prop`）；
   - **引用**：`Ω`、`#Ш`、`Lpp`。

两处必须记住的细节：

- `(1,0) ≠ (−1,1)`，但 `(−1,1) = −(0,0) + (1,0)`（PARI 验），两组生成同一个格。
  对外要比生成元列表时先写这句，否则第一轮核对就卡在名词上。
- `Reg_PARI × Ω_引用 = 0.759317` 对硬编码 `Lpp = 0.759316500288`，差 `4.1e−13`，
  正好是 `Ω` 截断到 12 位的量级。这条恒等式现在是"两源交叉"，`Ω` 与 `#Ш` 仍单源。

仍未做：`389.a1` 的 LMFDB 行没有逐字拉到（本机访问受限），表里第 1/3/7 行的外部来源
换成 Sage 文档 + arXiv:1610.08729 + Stein 讲义，已注明。要补齐需要能打开 LMFDB 的人核一遍。

### 24.1 补记：LMFDB 其实抓得到（2026-12-15）

上一节写"`389.a1` 的 LMFDB 行没拉到"——错在路径，不在网络。`/api/...` 被合规拦截，
但曲线详情页 `https://www.lmfdb.org/EllipticCurve/Q/389/a/1` 与 `/37/a/1` 直接可抓，
公式以 LaTeX + 纯文本双份出现，纯文本那份可解析。两条曲线的行已逐字读到。

由此多出三条外部锚，且都做成机器核对（`gen_stmt_align.py` 内置 `LMFDB` 表，19 项 ✓）：

1. **高度矩阵第二条来路**。LMFDB 给 ĥ(0,0)=0.327000773652、ĥ(−1,1)=0.686667083306，
   平行四边形律反解 ⟨P,Q⟩ = (ĥ(P)+ĥ(Q)−ĥ(Q−P))/2 = 0.058522674847，对我们 `H[0][1]`
   一致到 10 位；再由两个高度算 det H = 0.1524601779，对 LMFDB Reg 差 1.4e−11。
   这条**不经过 PARI 的高度配对**，是真正独立的第二源。
2. **37a1 的 BSD 恒等式可完整验**（该曲线 `#Ш=1` 是 exact）：
   Reg × Ω × ∏c / #tors² = 0.305999773834 = L′(1)，差 5.2e−14。
3. **`Ω` 的因子 2**。PARI `E.omega[1]` 是恒等分支周期，LMFDB "Real period" 是全实轨道
   （Δ>0 两分支）即 `2·omega[1]`。我们的 `Omega389 ∈ [4.9804,4.9805]` 用的是后者，正确；
   但任何人拿 `omega[1]` 去核会差一个 2 并误判 `Lpp`。此条与 `toNat` 并列进对外口径。

`STMT-ALIGN.json` 的 sha256 变为 `2d9f3500a5df327a…`（新增 `lmfdb_anchors`、
`real_period_full`、`claim_heights`、`height_matrix_entries`）。

## 25. 第三件：数值常数改成"有理区间端点 + kernel 验"

思路：Lean 证不了 `Ω = 4.9804251217101…`（解析对象，无定义），但能证**端点之间**的一切。
所以把三件事拆开：端点用 `ℚ` 精确写、真值包含关系交给外部证书、推论全部 `norm_num`。

新增 `BSD/Numeric.lean`（`namespace BSD.Numeric`）：

- `RatBox`（`lo hi : ℚ` + `lo ≤ hi`）与 `Contains`；常数盒 `omega389` `reg389`
  `prodC389` `mbound389` `shaLower389`。
- `Ω` 盒 `[4.980425121710, 4.980425121711]`（半宽 1e−12，原来 5e−5）；
  `Reg` 盒 `[0.1524601779431, 0.1524601779432]`（半宽 1e−13，原来 2e−7）。
- kernel 推论：`omega_reg_min389`（端点积 = `759316500288192074954701/10^24`，精确）、
  `omega_reg_max389`、`omega_reg_width389`（宽 < 7e−13）、`n0_lt_two`（`M/Ωmin < 2`）、
  `lpp_digits_below_389` / `lpp_digits_gap389`（12 位硬编码在下端左侧、差 1.92e−13）。

新增 `certs/verify_boxes.py` + `certs/NUMERIC-389.json`：

- 从 **Lean 源码正则解析**端点（不手抄，两边不可能不一致）；
- PARI 90 位复算 `Ω = 2·omega[1]`、`Reg = det H`，检查端点严格包含真值并打印余量；
- LMFDB 12 位值与真值在源精度内比对（**注意**：LMFDB 是截断，`Reg` 的 12 位值落在盒左侧
  1e−13，这不是矛盾；正确判据是"差 < 末位单位"，写错判据会误报失败——本轮踩过一次）；
- 用 `Fraction` 精确复核 Lean 声称的五个算术事实；
- 任一条不成立非零退出。当前：全部通过，sha256 `0198327f01891c98…`。

### 25.1 顺带的实质简化：`#Ш = 1` 不再需要 Cassels 平方性

旧链阈值 `0.759291598` 只支撑 `M/Ωmin = 1.1286 < 4`，所以只能得 `#Ш ≤ 3`，
必须再借 `sha_square`（Cassels）排除 `{2,3}`。端点收紧后 `Ωmin` 变成端点积，
`M/Ωmin = 1.1286466 < 2` 直接成立：

- 新定理 `sha_bound_one_from_chain : ShaPOrder Curve389a1 11 ≤ 1`；
- `sha11_one_of_grh_fine_bsd_389` 改为 `Nat.le_antisymm`（`≤1` 与 `1≤`）两行收口；
- **`GrHChainHyp389` 的 `sha_square` 字段删除**，假设字段 11 → 10；
- 旧名 `sha_bound_three_from_chain` 保留为 `≤1` 的推论，历史脚本不用改。

口径要说准：账本上 `axiom` 条数**没有下降**（`hyp389` 仍是一条），
降的是这条公理**断言的内容**（11 个字段 → 10 个）。`lia.py` 数的是声明，不是字段。

### 25.2 验收

- `lake build BSD` 8850 jobs 通过；`BSD._check_g389_l1` 全部闭包仍是
  `[propext, Classical.choice, Quot.sound] + Curve389a1 + hyp389 + ShaPOrder`，无新增公理。
- `certs/verify_boxes.py --emit` 全绿。

## 26. 第四件：环 1 的 C₁ —— 把"要证多强"算清楚

问的是"`Mbound = 0.857` 没有 Lean 依据，能不能机械化"。先把四件事分开：

| 环节 | 内容 | 能否 kernel |
|---|---|---|
| (a) 系数界 | `|a_n| ≤ d(n)√n` | **能**（`ChebyshevBound` / `CoefMult389Sharp` 已做） |
| (b) `S(x)` 的 √x 节省 | `|Σ_{n≤x} a_n| ≤ C₁√x log²x` | **不能**（要显式公式 + 无零点区，mathlib 无） |
| (c) Mellin 恒等式 | `L″/2 = ½∫₁^∞ S(x)x^{−2}((log x)²−2log x)dx` | **不能**（无自守 L 的 Mellin 变换） |
| (d) `M(10⁷) = 0.76121` | 10⁷ 项求和 | **不能** |
| (e) `E(t₀)` 的算术 | `C₁·2^{k+3}(k+2)!/(2√t₀)` | **能** ← 本轮做的 |

- `BSD/MellinTail.lean`：`E389 C1 := C1·2⁵·4!/(2√10⁷)`；
  `sqrt_ten7_ge`（`3162 ≤ √10⁷`，`nlinarith` 收口）；
  `E389_le_of_C1 : C₁ ≤ 5 ⟹ E389 C₁ ≤ 3840/6324`；`E389_five_le ≤ 0.6073`。
- 主定理 `sha_le_one_of_tail`：**不依赖 `hyp389`**。给任意 `n`、`Ω`、`Reg`，
  若 `Ω`、`Reg` 落在盒里、`n·Ω·Reg = Lpp`、`|Lpp| ≤ M(10⁷) + E(5)`，则 `n ≤ 1`。

### 26.1 反解出来的容许常数

链上真正要的只是 `M + E < 2·Ω·Reg_min = 1.518633`。固定 `M = 0.76121`、`E = 0.12143·C₁`：

```
C₁ < (1.518633 − 0.76121) / 0.12143 ≈ 6.24
```

所以 **`C₁ ≤ 5` 就够**，比锐常数 `C₁ ≈ 0.807` 宽六倍。于是把环 2 的断言从
`|L″/2| ≤ 0.857`（隐含 0.807）退到 `|L″/2| ≤ 1.3686`（隐含 5）：

- `Mbound389` 改为 `MellinTail.mbound389 = 0.76121 + E389 5 ≤ 1.3686`；
- `N₀ = 1.3686 / 0.7593165 = 1.8022 < 2`，`#Ш ≤ 1` 不变；
- `hyp389.mellin` 仍是那一条 axiom，但**它现在断言的东西弱了 60%**——这是本轮唯一
  真正"账变好"的地方：不是公理条数降，是公理强度降。

诚实边界：`C₁ ≤ 5` 依然是 (b)，依然证不了。本轮的价值是把它从"要 0.807"降到"要 5"，
并把这个数字做成 kernel 里的显式不等式，而不是藏在 `857/1000` 里当黑箱。

### 26.2 验收

- `lake build BSD` 8851 jobs 通过；`sha_bound_one_from_chain`、`sha11_one_of_grh_fine_bsd_389`
  闭包仍为 `[propext, Classical.choice, Quot.sound] + Curve389a1 + hyp389 + ShaPOrder`。

## §27 M(10⁷) 也做成证书（环 2 的 (d) 消掉）

§26 里 `M = 0.76121` 还只是一个从 g5 判定表抄来的字面量。现在它和 `Ω`、`Reg` 同级：
**外部复算 + JSON 证书 + Lean 侧只保留一个上界字面量**。

### 27.1 数学口径

Mellin 尾界里的 `M` 是

```
M(t₀) = ½ ∫₁^{t₀} S(x) d((log x)²/x)  = ½ Σ_{n<t₀} S(n) w(n),   S(n)=Σ_{m≤n} a_m
```

其中 `w(n) = f(n) − f(n+1)`、`f(x) = (log x)²/x`。关键实现选择：用望远镜

```
Σ_{n<t₀} S(n)(f(n) − f(n+1)) = Σ_{m<t₀} a_m (f(m) − f(t₀))
```

把"先求前缀和再逐点加权"变成**单次扫描**，每项一次 `log`。`a_n` 来自 PARI
`lfunan(lfuncreate(E), 10^7)`（约 8.4 秒；抽查 `a₅=−3, a₇=−5, a₁₃=−3, a₃₈₉=+1` 全对）。

### 27.2 三个 checkpoint（同一遍扫描同时取）

| t₀ | M(t₀) | S(t₀−1) |
|---|---|---|
| 10⁵ | 0.78292811389264775829 | −15,242 |
| 10⁶ | 0.75816566043168689900 | 31,628 |
| 10⁷ | 0.76121001436094796273 | 235,509 |

- 与 g5 表 `0.76121` 差 **+1.44×10⁻⁸**（表值只写到 5 位小数）；
- 相邻差分 `M(10⁶)−M(10⁵) = −0.024762`、`M(10⁷)−M(10⁶) = +0.003044`，与
  `O((log t₀)²/√t₀)` 的收敛速率同量级；
- 经验上界 `C₁^emp = sup_{m≥3} |S(m)|/(√m log²m) = 1.4350654947353937`，
  三个 checkpoint 数值相同 ⇒ 最大值在很早期就达到，`C₁ ≤ 5` 有 3.5 倍余量。

### 27.3 一个必须改的方向问题

真值 `0.7612100143…` **严格大于** `0.76121`。Lean 侧原来是 `Mnum389 := 76121/100000`，
这会把 `Mbound389` 低估一点（虽然结论仍成立），但方向是错的——上界不能往下取整。
已改为 **`76122/100000`**（上取整）：

```
M + E(5) ≤ 0.76122 + 0.6073 = 1.36852 ≤ 1.3686,   N₀ = 1.8024 < 2,   #Ш ≤ 1
```

docstring 里写明"方向是有意的"，免得以后有人看到 `76122` 以为是手抖。

### 27.4 产物与验收

- `certs/gen_mellin.py`（`--emit` 写 JSON，`--skip-compute` 复用 `certs/MELLIN-389.raw.txt`）；
- `certs/MELLIN-389.json`，schema `bsd-mellin-m/0.1`，与 `NUMERIC-389.json` 同规格
  （marks + chosen + 四项 check + 自哈希），`sha256` 前缀 `4c5d23f6c341db71…`；
- 四项 check 全绿：`M < 0.76122`、`|M−0.76121| < 1e−5`、`M+E < 2·Ω·Reg_min`、`C₁^emp < 5`；
- Lean 侧改动仅一个数字 + docstring；`lake build BSD` 8851 jobs 通过，
  `sha_bound_one_from_chain` / `sha11_one_of_grh_fine_bsd_389` 闭包不变
  （`[propext, Classical.choice, Quot.sound] + Curve389a1 + hyp389 + ShaPOrder`）。

### 27.5 环 2 现在的欠账清单

| 输入 | 状态 |
|---|---|
| `Ω`、`Reg` 的数值 | **已证书化**（`NUMERIC-389.json`，有理端点 + kernel 验） |
| `M(10⁷)` | **已证书化**（`MELLIN-389.json`，本 §） |
| (b) `|Σ_{n≤x}a_n| ≤ C₁√x log²x` | 真·分析缺口，mathlib 无显式公式/无零点区 |
| (c) Mellin 积分恒等式 | 真·分析缺口，mathlib 无自守 L 的 Mellin 变换 |

即：三个数值输入全部落地为可复算证书，剩下两个是纯分析，**不再是"数从哪来"的问题**。

### 27.6 两个 GP 坑（记下来免得再踩）

- `for(...)` **必须写在一行内**；跨行会被 GP 当成语句结束，报
  `syntax error, unexpected end of file`，而 `gp -q` 的退出码仍是 0，脚本只会看到"没有 MARK 行"。
- `Strprintf` + `fileopen` 用反斜杠路径会出错；改 `print("MARK ...")` 到 stdout 由 PowerShell 捕获。
## 28. Stoll TODO 落地：`addSubMap(sym2x P Q) ∝ (x_+x_-, x_++x_-, 1)`

**日期**：2026-12-16　**模块**：`BSD/AddSubSym2.lean`（新建，约 232 行，namespace `WeierstrassCurve`）

### 28.1 为什么做这个（结论先写）

`Mathlib/NumberTheory/Height/EllipticCurve.lean:45` 已有

```
∃ C, ∀ x : Fin 3 → K, |logHeight (F x) − 2·logHeight x| ≤ C
```

其中 `F = addSubMap W`，`isHomogeneous_addSubMap : (addSubMap W i).IsHomogeneous 2`。
但 `AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean:22` 自己写着
`TODO: Show that the map really does what it is claimed to do` ——
**从 ℙ² 坐标回到点 `(x_+, x_-, 1)` 的那一步 mathlib 从没证**。
第 3 条（近似平行四边形律）卡在这里，不是卡在"双变量高度界"上。
本节把这步补齐。

### 28.2 三个层次

1. **分量层（任意 `CommRing R`）**：`addSubMap W i` 在一般 `x : Fin 3 → R` 上的展开式；
   以及它在 `sym2x P Q = ![x₁x₂, x₁+x₂, 1]` 上取值等于
   `c₀ = s²−b₄su−b₆tu−b₈u²`、`c₁ = 2ts+b₂su+b₄tu+b₆u²`、`c₂ = t²−4su`
   （`u = 1, s = x₁x₂, t = x₁+x₂`）。
2. **清分母层（`[Field K] [DecidableEq K]`，`W : WeierstrassCurve K`）**：
   - `addX_mul_sq`、`addX_negY_mul_sq`：`x_± · d²` 的闭形式，`d = x₂ − x₁`；
   - `addX_add_addX_mul_sq`：`(x₊ + x₋)·d² = c₁`；
   - `addX_mul_addX_mul_sq`：`x₊·x₋·d² = c₀`。
   两条恒等式都是 `linear_combination` 直接吃完 —— 余因子由 sympy 证书给出（见 28.5）。
3. **点层**：`addSubMap_sym2x_some_some`：

```
(fun i => (addSubMap W i).eval (sym2x P Q)) = ![x₊x₋·d², (x₊+x₋)·d², d²]
```

**这就是 TODO 的内容**：`addSubMap` 作用在 `sym2x` 上给出的正是
`d² · (x(P+Q)x(P−Q), x(P+Q)+x(P−Q), 1)`，一个公共因子 `d²` 之差。

### 28.3 关键 API 事实（踩过才记）

- `Matrix.vecHead_cons` / `Matrix.vecTail_cons` **不存在**；
  正确名字是 `Matrix.tail_cons`（`Data/VecNotation.lean:226`）、`Matrix.head_cons`（238）、
  `Matrix.cons_val_two`（272，`rfl` 形式，给出 `vecHead (vecTail u)`）。
- `sym2x_some_some` 的 `rw` **必须在 `funext i` 之前**，否则索引变成 `⟨0,⋯⟩` 匹配不上。
- 清分母收尾用 `mul_right_cancel₀ (pow_ne_zero 2 hd) h`；
  `mul_right_inj'` 是左乘语义，方向不对；`convert ... using 2 <;> ring` 会炸成 5 个子目标。
- `Equation` 从 `Nonsingular` 取：`(Affine.nonsingular_iff (W := W.toAffine) x y).mp h |>.1`。
- 大 `linear_combination` 需 `set_option maxHeartbeats 2000000`（文件头）。

### 28.4 公理闭包与构建

```
addSubMap_sym2x_some_some        : [propext, Classical.choice, Quot.sound]
addX_add_addX_mul_sq             : [propext, Classical.choice, Quot.sound]
addX_mul_addX_mul_sq             : [propext, Classical.choice, Quot.sound]
addSubMap_{zero,one,two}_eval_sym2x : [propext, Classical.choice, Quot.sound]
```

**无任何自定义公理**（连 `Curve389a1` 都不沾 —— 这是一条对任意 Weierstrass 曲线的定理）。
`BSD/Main.lean` 加 `import BSD.AddSubSym2`；`lake build BSD` **8852 jobs 通过**（基线 8851 + 1 模块）。

### 28.5 符号证书

`certs/check_addsub_identity.py`（sympy 1.14.0）：在 `ℚ[a₁…a₆,x,y]/(h₁,h₂)` 里归约
`G₁ = A·B − c₀·c₂` 与 `G₂ = A+B − c₁`（`A = x₊d²`、`B = x₋d²`、`c₂ = d²`），
两者 remainder 均为 0，并打印对应 `linear_combination` 的余因子 —— Lean 里照抄的就是这两串。
退出码 0 = 成立。数值侧另有 PARI 五点核对（`c₀/c₂ = x₊x₋`、`c₁/c₂ = x₊+x₋`，差全 0）。

### 28.6 还缺的三块（第 3 条的全貌）

| 块 | 内容 | 难度 |
|---|---|---|
| (i) | 本 §：`addSubMap ∘ sym2x = d²·(…)`，再借 `Projectivization.logHeight_mk` 与 `d²` 的高度不变性接回点 | **已完成** |
| (ii) | bidegree (1,1) 的**尖锐**上界 `h(sym2x P Q) ≤ h(P)+h(Q)+O(1)`（系数必须是 1；"每坐标 ≤ h₁+h₂ 再求和"给 3 倍，无用） | 逐位估计，`mulHeight_eq` + `prod_map_le_prod_map₀` / `finprod_le_finprod` 仿 `mulHeight_eval_le`；真活 |
| (iii) | 反向 `h(P) ≤ h(sym2x P Q)+O(1)`：`x_P` 是 `X² − tX + s` 的根 ⇒ 初等技巧 | 低 |

即：Stoll 第 3 条现在从"两步都缺"退到"只缺 (ii) 一块真分析"。


## 29. 双次数 (1,1) 的尖锐界（第 3 条的块 (ii)）

### 29.1 结论

`BSD/Bidegree11.lean`（namespace `Height`，约 200 行，参数化于任意 `[Field K] [AdmissibleAbsValues K]`）：

```
mulHeight_three_mul_add_le (a b : K) :
  mulHeight ![a*b, a+b, 1] ≤ 2 ^ totalWeight K * mulHeight₁ a * mulHeight₁ b

logHeight_three_mul_add_le (a b : K) :
  logHeight ![a*b, a+b, 1] ≤ totalWeight K * log 2 + logHeight₁ a + logHeight₁ b
```

对 `K = ℚ`（`totalWeight = 1`）：`h[ab : a+b : 1] ≤ h₁a + h₁b + log 2`，**系数是 1**。
这一步接上 §28 的 `addSubMap ∘ sym2x = d²·(c₀,c₁,c₂)`，就得到
`h(x₊x₋, x₊+x₋) ≤ hP + hQ + log 2`（差一个 `d²` 公共因子的高度不变性，见 29.5）。

### 29.2 为什么不能"分坐标估"

`h₁` 是乘法高度 `⨆ᵢ v(xᵢ)` 的乘积。若先把 `⨆` 拆成三个分量分别估再求和
（`h₁(ab) ≤ h₁a+h₁b` 之类），得到 `2(h₁a+h₁b)`；再经 `sym2x` 的两步，整条链
变成 `4(hP+hQ)` —— Stoll 的平行四边形律里这个系数必须是 `2`，所以那种做法整体无用。
必须**逐位**（per-place）先合并 `⨆`，再对位求积。

### 29.3 证明结构

1. **逐位估计**（`private`，`omit [AdmissibleAbsValues K]`，只用 `AbsoluteValue`）：
   - `iSup_three_le_arch : ⨆_{i<3} v(![ab, a+b, 1] i) ≤ 2 * max(v a) 1 * max(v b) 1`
     证据：`v(ab) = va·vb`；`v(a+b) ≤ va+vb ≤ 2·max(va,1)·max(vb,1)`（`v.add_le`）；`v 1 = 1`。
   - `iSup_three_le_nonarch : … ≤ max(va)1 * max(vb)1`，因子 **1**：
     `v(a+b) ≤ max(va,vb)`（`IsNonarchimedean`），无非阿基米德损失。
   两条都用 `ciSup_le` + `fin_cases i <;> simp` + `nlinarith`（避开 `le_ciSup` 在 ℝ 上的实例菱形）。
2. **退化情形**：`a=0 / b=0 / a+b=0`。类字段 `hasFiniteMulSupport` 只对 `x ≠ 0` 给有限性，
   所以这三支必须前置。用 `mulHeight_zero_cons_one`、`mulHeight_cons_zero_cons_one`
   （`h[0:x:1] = h₁x`、`h[x:0:1] = h₁x`，`rfl` 转 `vecCons` 后走 `mulHeight_cons_zero` /
   `mulHeight_cons_cons_zero`），再用 `1 ≤ 2^totalWeight` 和 `mulHeight₁_mul_le` 收掉。
   （注：初版写成对数版退化引理，编译直接报"找不到 `logHeight` 模式"——定理是乘法形，退化部分也得在乘法层做。）
3. **组装**：
   ```
   mulHeight x = (∏_{arch} ⨆v) * (∏ᶠ_{nonarch} ⨆v)          [mulHeight_eq hX]
     ≤ (∏_{arch} 2·max(va)1·max(vb)1) * ∏ᶠ (max(va)1·max(vb)1)
         [Multiset.prod_map_le_prod_map₀ + finprod_le_finprod]
     = 2^totalWeight * mulHeight₁ a * mulHeight₁ b            [prod_map_mul, map_const', prod_replicate, ring]
   ```
   非阿基米德侧需要 `HasFiniteMulSupport`：`max(va)1 ≠ 1 ⇒ va ≠ 1`（`lt_trichotomy` 三分，
   **不是** `le_or_lt` —— 该名字在本 toolchain 里不存在），故支撑集 ⊆ `x` 的支撑集
   （`HasFiniteMulSupport.subset`）；`⨆` 侧靠 `HasFiniteMulSupport.iSup` + 三个坐标各自的有限支撑。
4. **对数版**：`log_le_log` + `log_mul` + `log_pow`，末尾 `rw` 链**到点即止，不能再 `ring`**
   （会报 "No goals to be solved"）。

### 29.4 公理闭包与构建

```
Height.mulHeight_three_mul_add_le  : [propext, Classical.choice, Quot.sound]
Height.logHeight_three_mul_add_le  : [propext, Classical.choice, Quot.sound]
```

无自定义公理，不沾 `Curve389a1` / `hyp389`（对任意全局域的高度函数成立）。
`BSD/Main.lean` 加 `import BSD.Bidegree11`；`lake build BSD` **8853 jobs 通过**（8852 + 1）。

### 29.5 常数的尖锐性（证书）

`certs/check_bideg_constant.py`，4032 个样本（4000 组随机有理数 + 389a1 上
`1P…8P` × `1Q…8Q` 的真实 x-坐标对；`h₁` 用 `log max(|num|,den)`，三点高用
`max(1,|p|,|q|)·∏_p p^{−min(0,vp,vq)}`），退出码 0：

- 尖锐界 `h[ab:a+b:1] ≤ h₁a + h₁b + log 2` **全部成立**；
- 纯和界 `h₁a + h₁b` 在 1500 个样本上**不够**（最大差 0.381）；
- `(a,b) = (1,1)` 处**恰好取等**（`h[1:2:1] = log 2`）⇒ `log 2` 既充分又必需。

### 29.6 第 3 条剩余

| 块 | 状态 |
|---|---|
| (i) `addSubMap ∘ sym2x = d²·(c₀,c₁,c₂)` | 已完成（§28） |
| (ii) 尖锐 bidegree (1,1) 上界 | **本节完成** |
| (i') `d²` 公共因子的射影高度不变性 + `logHeight_mk` 接回点 | 未做（低难度，纯搬运） |
| (iii) 反向 `h(P) ≤ h(sym2x P Q) + O(1)`（`x_P` 是 `X²−tX+s` 的根） | 未做（低难度） |

## 30. 块 (i′)(iii) 收尾：`d²` 约掉、反向界、两面夹（第 3 条全闭）

### 30.1 结论一览

`BSD/Bidegree11.lean`（新增 §二、§六、§七）与 `BSD/PointHeight.lean`（新文件）合计九条定理，
公理闭包**全部**是 `[propext, Classical.choice, Quot.sound]`：

| 定理 | 内容 |
|---|---|
| `Height.mulHeight_three_mul_add_le` | 正向乘法形：`h[ab:a+b:1] ≤ 2^totalWeight · h₁a · h₁b` |
| `Height.logHeight_three_mul_add_le` | 正向对数形：`≤ totalWeight·log2 + h₁a + h₁b` |
| `Height.le_mulHeight_three_mul_add` | 反向乘法形：`h₁a ≤ 2^totalWeight · h[ab:a+b:1]`（`a,b,a+b ≠ 0`） |
| `Height.le_logHeight_three_mul_add` | 反向对数形：`h₁a ≤ totalWeight·log2 + h[ab:a+b:1]` |
| `Height.logHeight_three_mul_add_sandwich` | 两面夹：`h₁a + h₁b ≤ 2h[ab:a+b:1] + 2·totalWeight·log2` |
| `Height.logHeight_mk_smul` | 射影标量不变：`h[c•x] = h[x]`（`c ≠ 0`） |
| `WeierstrassCurve.logHeight_addSubMap_sym2x_eq` | **块 (i′)**：`h(addSubMap ∘ sym2x P Q) = h[x₊x₋ : x₊+x₋ : 1]` |
| `WeierstrassCurve.logHeight_addSubMap_sym2x_le` | 合体：`≤ h₁x(P+Q) + h₁x(P−Q) + totalWeight·log2` |
| `WeierstrassCurve.proj_logHeight_addSubMap_sym2x` | 射影版（走 `Projectivization.logHeight_mk`） |

`lake build BSD` **8854 jobs 通过**；`BSD/Main.lean` 加 `import BSD.PointHeight`。

### 30.2 反向界怎么来的（`a` 是 `X² − (a+b)X + ab` 的根）

逐位只用 `a·a = a·(a+b) + (−(a·b))` 与三角不等式：

- 阿基米德位：`|a|² ≤ |a|·N + |a|·N = 2|a|N` ⇒ 若 `|a| > 1` 则 `|a| ≤ 2N`；
- 非阿基米德位：`|a|² ≤ max(|a|N, |a||b|) ≤ |a|N` ⇒ `|a| ≤ N`（平方根被 `N ≥ 1` 吃掉，**无损**）。

两个技术点，都会让别人卡住：
1. `⨆` 的**下界**要 `le_ciSup`，并且必须显式传 `BddAbove`（`(Set.finite_range _).bddAbove`）。
   一旦写成 `le_ciSup ⟨_, _⟩ _` 或 `le_iSup`，立刻撞 ℝ 的实例菱形/`CompleteLattice ℝ` 缺失。
   （上界方向 `ciSup_le` 没这个问题 —— 所以正向那半很顺。）
2. `le_or_lt` 在本 toolchain **不存在**，要 `le_or_gt`。

### 30.3 块 (i′)：`d²` 为什么能约掉

`addSubMap_sym2x_some_some` 给的是 `![A·B·d², (A+B)·d², d²]`，而
`![A·B·d², (A+B)·d², d²] = d² • ![A·B, A+B, 1]`（`funext` + `fin_cases` + `simp; ring`）。
于是 `logHeight_smul_eq_logHeight _ (pow_ne_zero 2 hd)` 直接把它换成 `logHeight ![A·B, A+B, 1]`。
**注意**：`logHeight_smul_eq_logHeight` 的模式是 `c • x`，写成 `fun i => c * x i` 的 lambda
会 rw 不上；`hvec` 必须陈述成 `•` 形式。

射影版只需 `Projectivization.logHeight_mk`（`rfl`）+ 上式；非零性由第三坐标 `d² ≠ 0` 给出
（`addSubMap_two_eval_sym2x`）。

### 30.4 证书（`certs/check_bideg_constant.py`，扩展后仍退出 0）

4032 样本，四项断言全过：

```
max ( h[ab,a+b,1] - (log2 + h₁a + h₁b) )            = 0.000000   （在 (1,1) 处取等）
h₁a + h₁b 单独不够                                  : 有反例（最大差 0.381）
max ( h₁x - (log2 + h[ab,a+b,1]) )                  = -0.693147
max ( h₁a + h₁b - (2h + 2·log2) )                   = -1.386294
```

即：正向界**尖**（`(1,1)` 处取等，`log 2` 不可去掉）；反向界成立但在这批样本上没取到等
（最坏差 `−log 2`），所以我们的断言"反向常数 `log2` 充分"是**保守**的，不是最优声称。

### 30.5 第 3 条现在的状态

| 块 | 状态 |
|---|---|
| (i) `addSubMap ∘ sym2x = d²·(c₀,c₁,c₂)` | 已完成（§28） |
| (ii) 尖锐 bidegree (1,1) 上界 | 已完成（§29） |
| (i′) `d²` 约掉 + 接回 `Projectivization.logHeight` | **本节完成** |
| (iii) 反向 `h(P) ≤ h(sym2x P Q) + O(1)` | **本节完成**（常数 `totalWeight·log2`） |

Stoll 近似平行四边形律在 Mathlib 里原先缺的三块，至此都补上了 **并且都无自定义公理**。
剩下的不是数学：把 `x(P+Q) = addX x₁ x₂ (slope …)` 与群律里的 `Point.add` 定义对齐
（纯 API 搬运，`Affine.Point.add_some` 情形分裂），以及把两条界组合成
`|h(P+Q)+h(P−Q) − 2hP − 2hQ| ≤ C` 的最终陈述（代数组合，常数显式）。

## §31 块 (i′) 收尾：群律对齐 + 平行四边形两面夹（`BSD/Parallelogram.lean`，163 行）

§30 末尾留的两件"不是数学"的活，本节做完：把 `x(P+Q)` 与群律 `Point.add` 的定义对齐，
然后把 §29/§30 的两条界组合成 Stoll 的近似平行四边形律。`lake build BSD` 8855 jobs 通过。

### 31.1 四条定理

| 定理 | 陈述落点 |
|---|---|
| `xRep_add_some_left` | `x(P+Q) = addX x₁ x₂ (slope x₁ x₂ y₁ y₂)`，`x₁ ≠ x₂` |
| `xRep_add_neg_some_left` | 同上，`P + (−Q)` 一侧（`neg_some` 后归约） |
| `parallelogram_upper` | `∃ C, s ≤ 4(u+v) + C`，`C = 6·totalWeight·log2 + 2|C₁|` |
| `parallelogram_lower` | `∃ C, u+v ≤ s + C`，`C = 3·totalWeight·log2 + |C₁|` |

其中 `u = h₁x_P`、`v = h₁x_Q`、`s = h₁x(P+Q) + h₁x(P−Q)`，`C₁` 是 Mathlib
`abs_logHeight_addSubMap_sub_two_mul_logHeight_le` 的常数（`addSubMap` 二次性）。
四条定理的 axiom 闭包全为 `[propext, Classical.choice, Quot.sound]`（`BSD/_check_parallelogram.lean` 实测）。

### 31.2 两条链

上界：`s ≤ 2h(mid)+2Wlog2`（反向界 ×2，`vec_swap` 换序）→ `= 2h(addSubMap∘sym2x)+2Wlog2`
→ `≤ 4h(sym2x)+2|C₁|+2Wlog2`（`hC₁` 两分量）→ `≤ 4(u+v)+6Wlog2+2|C₁|`（正向尖界）。

下界：`u+v ≤ 2h(sym2x)+2Wlog2`（反向界 ×2）→ `≤ h(mid)+|C₁|+2Wlog2` → `≤ s+3Wlog2+|C₁|`。
关键一步是把 `h(mid)`（字面 `![x₊x₋, x₊+x₋, 1]`）与 `h(addSubMap∘sym2x)` 用
`logHeight_addSubMap_sym2x_eq` 铆成一条等式 `heq` 交给 `linarith`——两个 `have` 分处两侧时
`linarith` 看不见它们相等，必须显式给等式。

### 31.3 诚实口径（不得升级为"已证平行四边形律"）

拿到的是 `(u+v) − C ≤ s ≤ 4(u+v) + C`，即**系数损失一半**；真律是 `s = 2(u+v) + O(1)`。
差的那一半等价于**水平 0 的反向界** `h₁a ≤ h[ab:a+b:1]`（常数 0）：我们的反向界常数是
`W·log2 > 0`，且逐位看因子 2 是真的需要（阿基米德位只有 `|a|² ≤ 2|a|N`，只能开出一个 `|a|`）。
这是已知缺口，不是漏做。若下游下降法容不下这个 2，需要另找水平 0 反向界或改走 bidegree (2,2) 尖锐界。

### 31.4 本轮三个坑（复用价值高）

- **olean 陈旧**：改了 `BSD/Bidegree11.lean` 源码（去假设）后 `lake env lean X.lean` 仍拿到旧签名
  （`le_logHeight_three_mul_add` 显示成带 `a≠0, b≠0, a+b≠0`）。必须 `lake build BSD.Bidegree11`
  刷新 olean 再看报错，否则会照旧签名改出一堆假错。
- **`set` 的 fvar 不透 rw**：`set P : Point := some x₁ y₁ h₁` 之后 `rw [sym2x_some_some]` 匹配不上
  `P.sym2x Q`（`rw` 按语法匹配，不 zeta 展开局部定义）。改成把 `some x₁ y₁ h₁` 字面写进 `have` 的
  陈述与目标里，一条都不用 `set`。
- **`abs_le.mp` 两分量**：`.2` 是 `h − 2h ≤ C₁`（配 `le_abs_self C₁` 得 `≤ |C₁|`），
  `.1` 是 `−C₁ ≤ h − 2h`（同样配 `le_abs_self`，不是 `neg_abs_le`——`neg_abs_le` 给 `−|C₁| ≤ C₁`
  方向正好反）。

### 31.5 块状态表（更新）

| 块 | 状态 |
|---|---|
| (i) `addSubMap ∘ sym2x = d²·(c₀,c₁,c₂)` | 已完成（§28） |
| (ii) 尖锐 bidegree (1,1) 上界 | 已完成（§29） |
| (i′) `d²` 约掉 + 接回 `Projectivization.logHeight` | 已完成（§30） |
| (iii) 反向 `h₁(P) ≤ h(sym2x) + O(1)` | 已完成（§30） |
| (iv) 群律对齐 + 平行四边形两面夹 | **本节完成**（系数损失一半，见 31.3） |

`BSD/Main.lean` 已加 `import BSD.Parallelogram`。下一步（真正还挡路的）：`rank ≤ 2` 仍缺
Stoll 第 1 条（`E(ℚ)/2E(ℚ)` 有限，2-下降）与 Néron–Tate 高度在 Lean 里的构造。

## §32 Stoll 第 1 条拆账：把它的纯算术一半变成定理（`BSD/DescentBound.lean`）

Stoll 第 1 条（"`E(ℚ)/2E(ℚ)` 有限 + 2-下降"）在现有代码里被压成一条 axiom：

    `SelmerLayer.sel2_rank_bound (E) : 2 ^ Rank E ℚ ≤ SelPOrder E 2`

它同时装着三件互不相同的事：(i) `E[2](ℚ) = 0`（故 `#E(ℚ)/2E(ℚ) = 2^rank`）；
(ii) Kummer 单射 `E(ℚ)/2E(ℚ) ↪ Sel₂`；(iii) `Sel₂` 的有限性。
本节的判断：三件里只有 (iii) 的**算术内核**今天能真证，其余两件要 Mordell–Weil 群对象与
Galois 上同调，库内都没有。所以本节只做能做的，并把剩下两件的提及面写清楚。

### 32.1 四条定理（`namespace BSD.DescentBound`）

| 定理 | 内容 | 闭包 |
|---|---|---|
| `mem_cand_of_squarefree` | `Squarefree n` ∧ 素因子 ⊆ `S` ⟹ `n ∈ cand S` | 逻辑公理 |
| `sunit_squareclass_finite` | `∃ L, L.card ≤ 2^|S| ∧ 所有 S-无平方 `n` 都 ∈ L` | 逻辑公理 |
| `rank_le_of_sel_cand` | `SelPOrder E 2 ≤ 2·#(cand S)` ⟹ `Rank E ℚ ≤ |S|+1` | + `Rank`/`SelPOrder`/`sel2_rank_bound` |
| `rank_le_three_389` | `… ≤ 2·#(cand {2,389})` ⟹ `Rank 389a1 ℚ ≤ 3` | 同上 |

`cand S := S.powerset.image (fun T => T.prod id)`，即 `∏_{p∈T} p`（`T ⊆ S`）——平方类代表元候选集。

### 32.2 真内容在哪

`mem_cand_of_squarefree` 是唯一有数学内容的：无平方因子数等于其素因子之积
（`Nat.prod_primeFactors_of_squarefree`），而素支撑 ⊆ `S` ⟹ 该乘积就是 `S` 的某个子集的乘积。
这就是 "`ℚ*/ℚ*² ∩ S-单位` 有限" 的全部——唯一分解 + 无平方性，不需要类群或 Dirichlet。
`card_cand_le : #(cand S) ≤ 2^|S|` 是 `Finset.card_image_le ∘ Finset.card_powerset`。

### 32.3 口径（别把这条算成 Stoll 第 1 条）

- 候选集给 `#Sel₂ ≤ 2·#(cand S) ≤ 2^{|S|+1}`；389a1 上 `S = {2,389}`（`2N = 778`）⟹ `#Sel₂ ≤ 8`
  ⟹ `rank ≤ 3`。**不是 2。**
- 8 砍到 4 靠 `p = 2, 389` 与 `∞` 处的局部可解性（Hilbert 符号 / `ℚ₂` 上四次型可解性）。
  那是真计算，`ℚ₂` 的局部可解性在 Lean 里不可判定性地展开，只能走"外部证书 + 核验"。
- 现有的 `rank ≤ 2`（`RankTwo389.rank_le_two_389`）走的是另一条更省事的路：
  `sel2_order_four_389 : SelPOrder 389a1 2 = 4`（精确等式，数据锚点，G4 纯 Python 复算）。
  本节**不动**它，只是把"有限性"这一半从 axiom 里拿出来变成定理——axiom 条数不变（616），
  但 `sel2_rank_bound` 不再是"唯一的降落入口"。

### 32.4 剩下的真缺口（照实记）

1. `E[2](ℚ) = 0` 与 `#(E/2E) = 2^rank`：需要 Mordell–Weil 群对象（`Rank` 现在是裸 axiom 函数，
   库内没有 `E(ℚ)` 这个群）。等价工作量 = Néron–Tate 高度机器那条线。
2. Kummer 单射：需要 Galois 上同调 `H¹(ℚ, E[2])` 与 Kummer 正合列。
3. `Sel₂` 有限：本节给出了"候选集有限"（真定理）；"`Sel₂` 落进候选集"仍是 axiom，形状为
   `SelPOrder E 2 ≤ 2·#(cand S)`。
4. 389a1 的 8 → 4：局部可解性证书（PARI `ellrank`/`ell2cover` 或自写二次型判定），待做。

`lake build BSD` 8856 jobs 通过；`BSD/Main.lean` 已 import `BSD.DescentBound`。

## §33 `SEL2-389.json`：8 → 4 那一刀，能钉到哪一层

> **勘误（§34）**：本节"盲候选 8 类（`d | 2N`）"的模型作废——那要求 `E[2](ℚ) ≠ 0`，
> 389a1 不满足。8 → 4 这一刀不存在；`#Sel₂ = 4` 本身保留并加固为两条 PARI 路线互证。
> 以下 §33.1–33.4 保留原文以留痕，读的时候按 §34 的口径校正。

§32 留的开放项是"389a1 的 8 → 4：局部可解性证书"。本轮把它做成 `certs/SEL2-389.json`
（生成器/核验器 `certs/check_sel2.py`，与 `NUMERIC-389.json` 同规格：
`sha256_of_body` = 去掉该字段后 `json.dumps(..., sort_keys=True, indent=2)` 的哈希）。

### 33.1 证书内容

| 项目 | 值 | 依据 |
|---|---|---|
| 模型 | `y² + y = x³ + x² − 2x`（`a = [0,1,1,−2,0]`），`N = Δ = 389` | PARI `ellglobalred` |
| 根数 / 挠 | `ε = +1`，`#E(ℚ)_tors = 1` | `ellrootno` / `elltors` |
| 盲候选集 | 8 个类：`±1, ±2, ±389, ±778`（`d | 2N` 无平方，`S = {2,389,−1}`） | 组合 |
| 实位剪掉 | **0**（全部 8 类实位可解） | 逐类见证，见 33.2 |
| `#Sel₂` | **4**，即 `ellrank(E,2)` 第二分量 `s = 2` | PARI/GP 2.19.1 |
| 局部约化 | `2`：好约化；`389`：`I₁`（分裂乘法，`v(Δ)=1`） | `elllocalred` |

### 33.2 实位一个都不剪（这条自己就是个结论）

原模型的实点判据不是 `f(x) ≥ 0` 而是 `(2y+1)² = 4f(x)+1 ≥ 0`（因为 `a₃ = 1`，不是短形式）。
按这个判据逐类给见证：`d=1 → x=1`、`d=−1 → x=−1`、`d=2 → x=2`、`d=−2 → x=−2`、
`d=389 → x=389`、`d=778 → x=778`、`d=−389 → x=−389/400`（`t=1/20`）、
`d=−778 → x=−389/200`。全部 `4f(x)+1 > 0`，且 `x/d` 是有理平方（脚本逐项核验）。
**所以 8 → 4 这一刀完全落在 `p = 2` 与 `p = 389`，与 `∞` 无关。**

顺手记一个自己踩过的错：一开始用 `f(x) ≥ 0` 当实判据，那是 `y² = f(x)` 短形式的判据；
对 `y² + y = f(x)` 会把 `d = ±2` 之类误判。证书脚本里 `g(x) = 4f(x)+1` 是唯一判据。

### 33.3 能钉到哪一层，钉不到哪一层

- 钉住了（第三方、独立于 Probe389/G4 的纯 Python 复算）：`#Sel₂ = 2^s = 4`。
  于是 `2^rank ≤ 4 ⟹ rank ≤ 2`（`RankTwo389.rank_le_two_389` 的那条路），
  且它与 `Sha11_389.sel2_order_four_389 : SelPOrder 389a1 2 = 4` 一致——该锚点现在有
  Python + PARI 两个独立实现。
- **没钉住**：*哪* 4 个类。`ell2cover` 给出两族二院四次型（`x⁴−4x³−2x²+8x+1`、
  `x⁴−4x³+10x²+1`），原始输出已记账，但没有把它们解释成"每个 `d` 的局部可解性判定"。
  要补的是 `p = 2`（`ℚ₂` 上四次型可解性）与 `p = 389`（`I₁` 分裂乘法约化的二次特征）
  两张表；两张各是一个二次特征，`8 → 4` 正好是它们联立的结果。

### 33.4 与 Lean 侧的关系

Lean 侧不需要新定理：`BSD/DescentBound.lean` 吃的是"`Sel₂` 的阶上界"这一侧，
证书给的是同一侧的一个更紧的数（4 而不是 8）。`certs/check_sel2.py` 退出码 0。

---

## §34 自我审计：§32/§33 的"8 类候选"口径是错的，已撤（SEL2-389 v0.2）

这一节是本账里罕见的一次**自我否定**，单独记下来，因为它改的是"我们对外怎么讲 rank ≤ 2"。

### 34.1 错在哪

§32/§33 把 389a1 的 2-下降候选集写成"`ℚ*/ℚ*²` 中 `d | 2N` 的 8 个类
`{±1, ±2, ±389, ±778}`，再靠 `p = 2, 389` 的局部可解性砍到 4"。这个模型
**属于有有理 2-挠的曲线的 2-同源下降**，前提是 `E[2](ℚ) ≠ 0`。而

    389a1 的两分点：2y + 1 = 0 且 4x³ + 4x² − 8x + 1 = 0

该三次式无有理根（候选 `±1, ±1/2, ±1/4` 代入分别给 `1, 9, −3/2, 11/2, −11/16, 51/16`，无零），
故 `E[2](ℚ) = 0`。**前提不成立，8 那个数从未被证明**，它只是记账口径。
（注意 `f(x) = x³ + x² − 2x` 有三个有理根 `0, 1, −2`，那是短形式 `y² = f(x)` 的根，不是本模型的 2-挠。）

`PARI` 自己的口径（`?ell2cover`）写得很清楚：

    ell2cover(E): returns a basis of the set of every[where] locally soluble
    2-covers of the curve E. For each cover a pair [R,P] is returned where
    y^2 - R(x) is a quartic curve and P in E(k), k = Q(x)[y]/(y^2 - R(x)).

即正确的对象是**二次四次型** `y² = R(x)`，它构成一个 `𝔽₂`-向量空间，
`ell2cover` 给的是**基**，`#Sel₂ = 2^{#基}`。

### 34.2 撤了什么、留了什么

| 项 | 处置 |
|---|---|
| "389a1 盲候选 = 8 个 `d | 2N` 类" | **撤**（前提 `E[2](ℚ) ≠ 0` 不成立） |
| "8 → 4 靠 `p = 2, 389` 两张特征表" | **撤**（没有 8，谈不上砍） |
| `BSD/DescentBound.lean` 的四条定理 | **留**：它们是纯算术或条件式，与 `Sel₂` 无关地成立 |
| `rank_le_three_389` / `sel_order_le_eight_389` | **留但降格**：一律按条件式（假设 ⟹ 结论）读，假设对 389a1 未获证 |
| `#Sel₂(389a1) = 4` | **留且加固**：现在两条独立 PARI 路线互证（见 34.3） |
| `sel2_order_four_389` 锚点 | **留**：Python+PARI 两个独立实现给出同一个 4 |

Lean 侧一行数学都没改（文件里只改了文件头与 §三的口径注释），因为那些定理本来就没吃 389a1 的
解释，只吃"`SelPOrder ≤ 2·#(cand S)`"这个假设。

### 34.3 v0.2 换上的真数据

**阶，两条路线互证**：`#ell2cover(E) = 2`（基的个数）与 `ellrank(E,2)` 的第二分量 `s = 2`，
`2² = 4`。两条路一个走 torsor、一个走 Mordell–Weil 筛，独立。

**8 个二次扭的 `Sel₂` 阶表**（`elltwist` + `ell2cover`；`elltwist` 只吃基本判别式，
`d = 2, −2, −389, ±778` 要分别写 `8, −8, −1556, ±3112`）：

| `d` | `cond(E^{(d)})` | `#基` | `#Sel₂` | 备注 |
|---|---|---|---|---|
| 1 | 389 | 2 | 4 | 本曲线 |
| −1 | 6224 | 1 | 2 | 扭后的四次型 = `−R₁` |
| 2 | 24896 | 1 | 2 | |
| −2 | 24896 | **0** | **1** | `Sel₂` 平凡 ⟹ 秩 0，`Sha[2] = 0` |
| 389 | 151321 = 389² | 1 | 2 | 扭后 = `389·R₁` |
| −389 | 2421136 = 16·389² | 2 | 4 | |
| 778 | 9684544 = 64·389² | 1 | 2 | |
| −778 | 9684544 | **0** | **1** | `Sel₂` 平凡 |

这张表有两个用处：一是"扭类的阶"是真正可复算的 2-下降数据（Stoll 那条路线用的正是这类表）；
二是它给了一条独立旁证 —— 若我们的四次型记账口径自相矛盾，`d = −2` 与 `d = −778` 不会干净地给 0 元基。

**局部可解性 tester（自写，`ℚ_p` 上四次型）**：判据 `v_p(R(x))` 偶且单位部
`QR mod p`（`p` 奇）/ `≡ 1 mod 8`（`p = 2`）；实位则是"`∃x ∈ ℝ, R(x) ≥ 0`"（或实根）。
tester 的自检标准很硬：`PARI` 保证这 8 条四次型**到处**局部可解，所以 8 × 3 = 24 项必须全过；
对照组 `−x⁴ − 1`（实位恒负）与 `3x⁴ + 3`（`p = 2` 单位部 `3 ≢ 1 mod 8`）必须被拒。
本轮 24/24 通过、两组对照都被拒 —— tester 可信。

### 34.4 还剩的真缺口（更诚实的版本）

- **哪 4 个 Selmer 元素**：需要 2-cover 的**群律**（把基 `R₁, R₂` 组合成 `R₁ ⋆ R₂`），
  `PARI` 未公开该接口；自己实现 Jacobian 上的合成等于重写一遍 2-下降。记为 open，见 `certs/SEL2-389.json` 的 `open` 字段。
- **反向（障碍）判定**：tester 查不到点只记 `witness_found: false`，不是不可解证明。
- 阶这一层没有缺口了：两条路线 + `sel2_order_four_389` 锚点三者一致。

### 34.5 教训（写进流程）

1. 移植现成图景前先验它的**前提**：`d | 2N` 那套要求 `E[2](ℚ) ≠ 0`，这在本曲线上一行就能否掉。
2. 判据的可信度靠**外部保证 + 对照组**，不靠"看起来对"。本轮 tester 的两个对照组是同时设计的。
3. 记账里"哪个数是证明的、哪个数是占位的"必须逐格标。§33.1 那张表当时把"8"和"4"并排放，
   视觉上像同一等级的事实，实际上是"占位"与"PARI 复算"混排 —— 这是本轮真正的错误来源。

---

## §35 换地基第一块：`MW389` 群对象 + `E[2](ℚ) = 0` 成为定理（`BSD/MordellWeil.lean`）

用户点的方向是对的：`rank ≤ 2` 那条链的病根不是"少一个估计"，而是**曲线不是对象**。
锚点层里 `axiom Curve389a1 : Type`、`axiom Rank (E : Type) (K : Type) : ℕ`——`Rank` 是
`Type → Type → ℕ` 的空气函数，所以 2-下降只能整包成 `sel2_rank_bound`。本轮把它拆开。

### 35.1 拿到手的（全部 `#print axioms` 只有 `propext, Classical.choice, Quot.sound`）

| 条目 | 内容 |
|---|---|
| `E389 : WeierstrassCurve ℚ` | 真模型 `a = [0,1,1,−2,0]`，可计算，非 axiom |
| `E389_Δ : E389.Δ = 389` | 真证（`simp` + `norm_num`），与 PARI `disc` 一致 |
| `instIsEllipticE389` | `Δ ≠ 0` ⟹ `IsElliptic` |
| `MW389 := E389.toAffine.Point` | 点集，`AddCommGroup` 由 Mathlib 给 |
| `cubic_no_rat_root` | `4x³+4x²−8x+1 ≠ 0`（`x ∈ ℚ`），走有理根定理：`q ∣ 4`、`p.natAbs = 1`、6 个候选逐个 `norm_num` |
| `add_self_eq_zero_iff` | `P+P = 0 ⟺ y = negY x y`（切线垂直判据，两方向都用 Mathlib 的 `add_self_of_Y_eq/ne`） |
| `two_torsion_eq_zero` | `∀ P : MW389, 2 • P = 0 → P = 0`，即 **`E[2](ℚ) = 0`** |

最后一条是关键：它原来是 `sel2_rank_bound` 里的一件隐含事（"`E[2](ℚ)=0` 故
`#E(ℚ)/2E(ℚ) = 2^rank`"），现在独立成定理，且用的是真群对象上的 `2 • P`，
不是某个 `Type` 上的空谈。证明走的是：`P+P=0` 且 `P≠0` ⟹ `y = −1/2`（`negY x y = −y−1`）
⟹ 曲线方程给 `4x³+4x²−8x+1 = 0` ⟹ 矛盾。

### 35.2 账面变化（诚实版）

* 新 axiom 一条：`mw_finite : Module.Finite ℤ MW389` —— 这就是 **Mordell–Weil 定理**本身，
  一句标准数学陈述。（它比"`Rank Curve389a1 K389a1 = 2`"这种形式强得多，因为它断言的是
  一个真对象的性质，而不是给空气函数赋值。）
* 新定义 `MWRank : ℕ := (Module.rank ℚ (ℚ ⊗[ℤ] MW389)).toNat` —— 秩有了真定义
  （`ℚ ⊗_ℤ E(ℚ)` 的维数）。**尚未**与锚点层的 `Rank _ _` 挂钩，那条桥还没搭；
  搭桥之前不要在文档里混用两个"rank"。
* 还没进 Lean 的一段：`E[2](ℚ)=0` + 有限生成 ⟹ `#(E(ℚ)/2E(ℚ)) = 2^rank`。
  这需要有限生成阿贝尔群的结构定理（Smith 标准形）在 Mathlib 里的可用形态，
  是本条主线的**下一块**，比解析数论那边的任何一块都硬，但也最值钱：
  它一旦落地，`sel2_rank_bound` 就可以被"Kummer 单射 + 这条群论定理 + 2-Selmer 的阶"替掉。

### 35.3 为什么先做这块

`Curve389a1 : Type` 是整库最深的债：所有数值侧（Ω、Reg、L″(1)、Sha 阶）都挂在
"某个 Type 上的 `Rank`"这种接口上，任何"第三方复算"到这里都得先接受这条 axiom。
把它换成真 `WeierstrassCurve ℚ` 之后，第三方至少能对着 389a1 的方程自己算 Δ、自己验扭点、
自己验 2-挠 —— 这三件今天都能在 Lean 里核对了。

---

## 36. 换地基第二块：`BSD/TwoTorsionQuotient.lean`（`2M` + 挠 ⊆ 2M 已进 Lean）

### 36.1 账面变化

| 项 | 内容 | 状态 |
|---|---|---|
| `twoM` | `2M := range (id + id)`，`x ∈ 2M ↔ ∃ y, y + y = x` | 定义，无公理 |
| `mem_twoM_of_nsmul_eq_zero` | `M[2] = 0 ∧ n ≠ 0 ∧ n • x = 0 → x ∈ 2M` | **定理**（`propext, Classical.choice, Quot.sound`） |
| `mem_twoM_of_isOfFinAddOrder` | 上条的 `IsOfFinAddOrder` 接口 | 定理，同上 |
| `torsion_le_twoM` | `Submodule.torsion ℤ M ≤ 2M` | **定理**，同上 |

总账：`1168 文件 / 617 条`（分母 +1，分子 +0 —— 这个文件一条公理都不加），
manifest `3e32d848d80770af`。`BSD/Main.lean` 第 15 行挂了 import。

### 36.2 数学

`mem_twoM_of_nsmul_eq_zero` 的证明是纯算术，对 `n` 强归纳：

* `n = k + k`：`k • x + k • x = 0`，故 `k • x` 是 2-挠，由 `h2` 为 0，归约到 `k`；
* `n = 2k + 1`：`(k • x + k • x) + x = 0`，于是 `x = -((k • x) + (k • x)) = y + y`，
  `y = -(k • x)`，直接落在 `2M` 里。

注意这里**不需要**挠部分有限，也不需要 `M` 有限生成：任取一个零化子 `n` 即可。

`torsion_le_twoM` 的数学内容为零（2 在奇阶有限群上可逆），全部工作量在实例上。

### 36.3 踩坑：`ℤ` 标量的两个 `SMul` 实例

`ZSMul.toSMul`（来自 `AddCommGroup`）与 `Module.toDistribSMul.toSMul`（来自 `Module ℤ M`）
**不是** definitional 相等的。后果链条：

1. 在**目标**里新写一个字面的 `(a : ℤ) • x`，挑到 `ZSMul`；而
   `Nat.cast_smul_eq_nsmul` / `Int.cast_smul_eq_zsmul` / `neg_smul` 的 `•` 是 `Module` 侧的；
2. `Submonoid.smul` 把底层 `SMul` 当参数，于是 `Submodule.torsion` 给出的
   `a • x = 0`（`a : ℤ⁰`）与目标里的 `↑a • x` 差一个实例，`simpa`/`exact` 都挂；
3. 唯一走通的链条（见文件里 `torsion_le_twoM` 的注释）：

```
Submodule.mem_torsion_iff        -- a • x = 0, Submonoid.smul
  → @Submonoid.smul_def … (显式传 DistribMulAction.toDistribSMul.toSMul)   -- ↑a • x = 0
  → Int.cast_smul_eq_zsmul ℤ ↑a x  (再用 Int.cast_id 把 ↑↑a 压成 ↑a)      -- 换到 ZSMul 侧
  → natAbs_nsmul_eq_zero.mpr                                               -- a.natAbs • x = 0
```

第 2 步必须用 `@` 显式给实例；不给的话 `rw` 会自己合成 `ZSMul` 那一支，
报 `synthesized type class instance is not definitionally equal`。

### 36.4 还没进 Lean 的一段（本文件 §TODO 已写死）

`card_quot_twoM : Nat.card (M ⧸ twoM M) = 2 ^ r`（`r` = 自由部分的秩）。
Mathlib 现状：`Module.free_of_finite_type_torsion_free'` 只给 `M ⧸ torsion` 自由；
`Module.natCard_eq_pow_finrank` 只给域上向量空间；`AddSubgroup.index_eq_natAbs_det`
只给自由模的有限指数子群。**没有**「`#(M ⧸ n • ⊤) = n ^ finrank`」这种现成结论。
两条候选路线都写在该文件末尾：分裂正合列 `0 → T → M → Q → 0` 后算 `Q/2Q`；
或直接对 `Q ⧸ 2Q` 造满射到 `Fin r → ZMod 2` 走 `quotientKerEquivRange`。

## §37 `#(E/2E) = 2^rank` 群论核落地：`card_quot_twoM` 成为定理（`BSD/TwoTorsionQuotient.lean`）

### 37.1 拿到手的（`#print axioms` 全部只有 `propext, Classical.choice, Quot.sound`）

| 条目 | 内容 |
|---|---|
| `add_self_zmod2` | `ZMod 2` 里 `a + a = 0`（`show (2 : ZMod 2) = 0 from by decide`） |
| `modTwo b` | 坐标模 2 映射 `Q →ₗ[ℤ] (ι → ZMod 2)` |
| `mem_ker_modTwo` | `ker (modTwo b) = 2Q`（双向都真） |
| `surjective_modTwo` | 坐标模 2 满射 |
| `card_quot_twoM_basis` | `#(Q/2Q) = 2 ^ #ι`（`Q ⧸ 2Q ≃ₗ (ι → ZMod 2)`） |
| `card_quot_twoM_of_free` | `#(Q/2Q) = 2 ^ finrank ℤ Q`（自由有限生成） |
| `card_quot_twoM` | `#(M/2M) = 2 ^ finrank ℤ (M ⧸ torsion)`（`M[2]=0`、`M` 有限生成、商模自由有限生成） |

`lake build BSD` 全绿（8858 jobs），以上 7 条无一 `sorry`、无一新 `axiom`。

### 37.2 数学：为什么 `M[2]=0` 就够了

`2M = range (y ↦ y + y)`。若 `M[2] = 0`，则 `2M` 是「可除性」的唯一障碍：

* 若 `n • x = 0`、`n ≠ 0`，对 `n` 强归纳（奇支用 `x = (k•x + k•x) + x` 拆一次、偶支直接归约），
  得 `x ∈ 2M`——**不需要** `M` 有限生成，也不需要 `x` 阶有限；
* 于是 `Submodule.torsion ℤ M ≤ 2M`，`2M` 在 `M ⧸ torsion` 里原样穿过；
* `M ⧸ torsion` 有限生成自由 ⟹ `#(Q/2Q) = 2 ^ finrank ℤ Q`（坐标模 2）。

### 37.3 吃亏的地方（诚实记）

1. `[Module.Finite ℤ (M ⧸ torsion)]`、`[Module.Free ℤ (M ⧸ torsion)]` 现在是**显式假设**，
   不是从 `[Module.Finite ℤ M]` 自动推出来的。缺的是 PID 结构定理那一侧（`ℤ` 上 fg 无挠 ⟹ 自由）；
   `Module.free_of_finite_type_torsion_free'` 是 instance，但需要先有 `IsTorsionFree` 与 `Finite`
   在同一 `Module` 实例下——两者都卡在下面这个坑上。
2. **`ℤ` 商模的两个 `Module` 实例不等**（新坑，比 §36.3 更狠）：
   `Quotient.module T` 与默认 `AddCommGroup.toIntModule` 连 `Semiring ℤ` 都不同
   （`Int.instRing.toSemiring` vs `Int.instSemiring`），于是
   `T.mkQ : M →ₗ[ℤ] M ⧸ T` 与「默认实例下的 `twoM (M ⧸ T)`」类型即撞车，
   `have e : (Q ⧸ 2Q) ≃ₗ[ℤ] _` 也会因实例不等而 fail（`rfl` 不行、`exact` 不行）。
   本轮绕法：**商商同构只在 `AddSubgroup` 层面做**——`QuotientAddGroup.quotientQuotientEquivQuotient`
   不涉及 `Module` 实例，`twoM` 的两份（Submodule/AddSubgroup）在上面用 `mem_twoM` 逐点对齐即可。
   另有两个必须记住的细节：
   * `have e : (Q ⧸ 2Q) ≃ₗ[ℤ] _` 的类型注解里，`⧸` 的优先级比 `≃ₗ` 松，
     不加括号会被读成 `Q ⧸ (2Q ≃ₗ …)`，报 `HasQuotient Q (Type _)`；
   * `hmap` 的 `rw` 收尾后仍要补一句 `rfl`（两边表达式相同但不 defeq，`rw` 不自闭）。

### 37.4 下一步

1. 把 `[Module.Finite/Free (M ⧸ torsion)]` 从假设变成推论：路径是
   `Module.Finite.of_surjective`（用自造的 `mq : M →ₗ[ℤ] M ⧸ T`，值域走默认实例，
   `map_smul'` 用 `Int.cast_smul_eq_zsmul` + `QuotientAddGroup.mk_zsmul`）
   → 再补 `IsPrincipalIdealRing ℤ` 的实例（本文件 import 链里缺，`Module.free_of_finite_type_torsion_free'` 因此 synth 失败）。
2. `MWRank`（`ℚ ⊗[ℤ] MW389` 的 `Module.rank`）与 `Module.finrank ℤ (MW389 ⧸ torsion)`
   的口径桥接，仍未做；两个「rank」现在不能混用。
3. `SelmerLayer.sel2_rank_bound` 那条大 axiom 的退役前提是还差 **Kummer 单射**
   `E(ℚ)/2E(ℚ) ↪ Sel₂`，群论这一半现在有了。

### 37.5 假设已消除（同一轮追加）：`attribute [-instance] AddCommGroup.toIntModule`

§37.3 里那两个 `[Module.Finite ℤ (M ⧸ torsion)]`、`[Module.Free ℤ (M ⧸ torsion)]`
已经不是假设了。现在 `card_quot_twoM` 的签名只剩：

```
[Module.Finite ℤ M] (h2 : ∀ y : M, y + y = 0 → y = 0)
  ⊢ Nat.card (M ⧸ twoM M) = 2 ^ Module.finrank ℤ (M ⧸ Submodule.torsion ℤ M)
```

`#print axioms card_quot_twoM` 仍是 `[propext, Classical.choice, Quot.sound]`。

**关键技巧**：在 `section IntModuleInstFix` 内写

```
attribute [-instance] AddCommGroup.toIntModule
```

把「默认 `ℤ`-模实例」在本地关掉，于是 `M ⧸ T` 的 `ℤ`-模结构统一落到 mathlib 原生的
`Quotient.module T`（semiring 是 `Int.instRing.toSemiring`），`T.mkQ`、
`QuotientTorsion.instIsTorsionFree`、`Module.free_of_finite_type_torsion_free'`、
`Submodule.quotientQuotientEquivQuotient` 全部能正常合成，`Module.finrank` 也不再有歧义。
`M` 自身的实例来自 hypothesis（local instance，优先级更高），不受影响。

**代价（写清楚）**：定理结论里的 `Module.finrank ℤ (M ⧸ torsion)` 携带的是
`Quotient.module` 实例；**section 外面**默认解析成 `AddCommGroup.toIntModule`，
两者不可 `rfl` 互换。为此在同一文件里给了钉死实例的公开口径：

```
noncomputable def torsionFreeRank (M) : ℕ :=
  @Module.finrank ℤ (M ⧸ torsion ℤ M) _ _ (Quotient.module (torsion ℤ M))

theorem card_quot_twoM' [Module.Finite ℤ M] (h2 : …) :
    Nat.card (M ⧸ twoM M) = 2 ^ torsionFreeRank M
```

下游（`SelmerLayer`、`MWRank` 桥）请用 `card_quot_twoM'`。

**还要补的**：`torsionFreeRank MW389` 与 `MWRank`（`Module.rank ℚ (ℚ ⊗[ℤ] MW389)`）之间的
等式仍未证；这是「两个 rank 口径合一」那条待办的新形态（比原来干净：不再带实例歧义）。

## §37.6 口径桥落地：`torsionFreeRank MW389 = MWRank`（定理，无新公理）

**结论**：上节末尾那条待办已关闭。新增 `BSD/MWRankBridge.lean`（SHA256 前缀 `3D5A91CA`），
三条声明全部编译通过，`#print axioms` 结果：

| 声明 | 公理集 |
|---|---|
| `torsionFreeRank_eq_toNat_rank_tensor (M) : torsionFreeRank M = (rank ℚ (ℚ ⊗[ℤ] M)).toNat` | `propext, Classical.choice, Quot.sound` |
| `torsionFreeRank_MW389 : torsionFreeRank MW389 = MWRank` | 同上三条 |
| `card_quot_twoM_MW389 : Nat.card (MW389 ⧸ twoM MW389) = 2 ^ MWRank` | 同上 + `BSD.MordellWeil.mw_finite` |

### 数学内容（三段链，都不需要 `Module.Free ℤ M`）

`Module.finrank_baseChange` 走不通——它所在的 `section TensorProduct`
（`Mathlib/LinearAlgebra/Dimension/Constructions.lean`）假设 `[Module.Free S M']`，
而 `MW389` 只有 `MW389 ⧸ torsion` 自由。改走局部化路线：

1. `finrank ℤ (M ⧸ torsion ℤ M) = finrank ℤ M`
   （`finrank_quotient_eq_of_le_torsion`，`M' := torsion ℤ M`，`le_rfl`）；
2. `finrank ℤ M = finrank ℤ (ℚ ⊗[ℤ] M)`
   （`IsLocalizedModule.finrank_eq`，p := `ℤ⁰`，f := `TensorProduct.mk ℤ ℚ M 1`，`le_rfl`；
   局部化实例显式取 `IsLocalization.tensorProduct_isLocalizedModule`
   ——**typeclass 自动搜索在这一步会失败，必须显式传 `S/R/A/M`**）；
3. `finrank ℤ (ℚ ⊗[ℤ] M) = finrank ℚ (ℚ ⊗[ℤ] M)`（`IsFractionRing.finrank_right_eq ℤ ℚ _`）；
4. 末步 `finrank ℚ X = (rank ℚ X).toNat` 需在 `rw` 之后补一句 `exact rfl`（否则留 unsolved goal）。

### 实例口径（这次的第二个坑）

`torsionFreeRank` 的定义里 `finrank` 的 `Module` 实例钉死 `Quotient.module`，
而 section 外 `M ⧸ torsion` 默认解析成 `AddCommGroup.toIntModule`，二者不可 defeq。
故 `torsionFreeRank_eq_toNat_rank_tensor` 仍放在 `attribute [-instance] AddCommGroup.toIntModule`
的 section 内；`torsionFreeRank_MW389` / `card_quot_twoM_MW389` 放在 section 外，
直接用 `card_quot_twoM'`（默认实例侧）。

### 账务

- `lake build BSD` 全绿，**8859 jobs**（较上版多 1，即新模块）。
- PC3 `AXIOMS.md`：**1169 文件 / 617 条**，manifest `3f762af2fa317f38`
  （上版 1168 文件 / 617 条 / `0ee728137427c2c0`）。
  **条数不变、文件 +1**：本步没有新增假设，只是把「两个 rank 口径」从待办变成定理。
- 剩余外部输入：`mw_finite : Module.Finite ℤ MW389`（Mordell–Weil，Silverman VIII.6）；
  Kummer 单射 `E(ℚ)/2E(ℚ) ↪ Sel₂`（`SelmerLayer.sel2_rank_bound` 退役前提）。

## §37.7 `sel2_rank_bound` 从 axiom 降为定理（Kummer 那条为什么现在做不了）

### 做了什么

`BSD/SelmerLayer.lean`（SHA256 前缀 `2329C7C8`）：删掉 `axiom sel2_rank_bound`，
换成定理，并新增一条远比它弱的 `ShaPOrder_pos`：

```lean
axiom ShaPOrder_pos (E : Type) (p : ℕ) : 0 < ShaPOrder E p

theorem sel2_rank_bound (E : Type) : 2 ^ Rank E Rat ≤ SelPOrder E 2 := by
  have h := sha_p_descent_order E 2
  have hq : 0 < SelPOrder E 2 / 2 ^ Rank E Rat := by rw [← h]; exact ShaPOrder_pos E 2
  exact le_trans (Nat.le_mul_of_pos_right (2 ^ Rank E Rat) hq) (Nat.mul_div_le _ _)
```

`#print axioms BSD.SelmerLayer.sel2_rank_bound` →
`[propext, Rank, SelPOrder, ShaPOrder, ShaPOrder_pos, sha_p_descent_order]`（不再含自身）。

### 为什么这是真的降强度，而不是换皮

原 axiom 的内容：`0 → E/2E → Sel₂ → Ш[2] → 0` 正合 + Kummer 像的局部条件
⟹ `2^rank ≤ #Sel₂`。而 `sha_p_descent_order`（`#Ш[p] = #Sel_p / p^Rank`）
本来就是这条正合列的**阶形式**，已经内含 Kummer 单射与余核 `Ш[p]`。
于是上界是纯算术推论，唯一还需要的外部输入是 `#Ш[p] ≥ 1`（单位类在里面）。
**两条 axiom 记的是同一件事，现在只记一份。**

口径上要讲清：这**不是**证出了 Kummer 单射。正合列仍是假设，只是重复记账消除了；
`native 信任` 的那一份从「Kummer 像落进 Sel₂ 的全套局部条件」缩到「Ш[p] 非空」
（本质是「Ш 是群」，理应写进对象定义而非公理）。

### Kummer 单射本体为什么现在做不了

- `SelPOrder E 2` 现在是作用在不透明 `E : Type` 上的裸公理函数；
  库里没有 `H¹(G_ℚ, E[2])`、没有 `Sel₂ ⊂ H¹` 子群、没有 Kummer 映射 `δ`。
- Mathlib 缺 profinite / 连续 Galois 上同调整层；长正合列
  `0 → E[2] → E(ℚ̄) --2--> E(ℚ̄) → …` 需要先有 `E(ℚ̄)` 作为 `Gal(ℚ̄/ℚ)`-模，
  即代数闭包 + 群作用 + 连续上同调。这是**地基级**工程（周/月量级），不是补文件。

### 账务

- `lake build BSD` 全绿，**8859 jobs**。
- PC3 `AXIOMS.md`：1169 文件 / **617 条**，manifest `9e32e83497f9ad4e`
  （上版 `3f762af2fa317f38`）。手写假设仍 351：删 `sel2_rank_bound`、加 `ShaPOrder_pos`，
  **条数持平、强度下调**。
- 真正更值钱的下一步（比 Kummer 便宜得多）：旧账本 `Rank E K`（不透明 `Curve389a1 : Type`）
  与新地基 `MWRank`（真 `WeierstrassCurve` + `Point`）之间**没有任何桥**。
  在 Kummer 做出来之前，`sel2_rank_bound` 里的 `Rank Curve389a1 ℚ` 和
  §37.6 的 `MWRank` 仍是两套互不相通的数——这条不修，Kummer 证出来也接不上。

## §37.8 两套账合流：`Rank Curve389a1 ℚ` 定义成 `MWRank`，`MWRank = 2` 变定理

### 改了什么

`BSD/EulerSystem.lean`（`0BFD4DF1`）：原 `axiom Rank (E : Type) (K : Type) : ℕ` 拆成

```lean
axiom legacyRank (E : Type) (K : Type) : ℕ        -- 其余情形照旧挂账
noncomputable def Rank (E : Type) (K : Type) : ℕ :=
  if E = Curve389a1 ∧ K = Rat then MordellWeil.MWRank else legacyRank E K
theorem Rank_Curve389a1_rat : Rank Curve389a1 Rat = MordellWeil.MWRank   -- rfl 级（simp）
theorem Rank_of_ne (h : ¬(E = Curve389a1 ∧ K = Rat)) : Rank E K = legacyRank E K
```

配套：`axiom Curve389a1 : Type` 从 B-4 挪到 B-0（`Rank` 定义要引用它）；
`import BSD.MordellWeil`（无环：MordellWeil 只吃 Mathlib）。

新增 `BSD/RankLedgerBridge.lean`（`B30CCEB9`）：

```lean
theorem MWRank_eq_two : MWRank = 2            -- ← rank_389a1_Q + Rank_Curve389a1_rat
theorem card_twoM_eq_four : Nat.card (MW389 ⧸ twoM MW389) = 4
```

`lake build BSD` 全绿，**8860 jobs**。下游 `Sha11_389` / `DescentBound` / `RankTwo389` /
`GrHChain389` / `Main` 一字未改，全部通过（`if` 只影响 defeq，现有 `rw` 链仍然对齐）。

### 语义变化（这才是收益）

- 改前：`rank_389a1_Q : Rank Curve389a1 ℚ = 2` 里的 `Rank` 是公理函数，
  `Curve389a1` 可以是 `Unit`/`Empty`，等式没有内容。
- 改后：`Rank Curve389a1 ℚ` **就是** `(rank_ℚ (ℚ ⊗[ℤ] E389(ℚ))).toNat`，
  于是 `rank_389a1_Q` 等价于 `MWRank = 2`——**真曲线的 Mordell–Weil 秩等于 2，成为定理**，
  并顺带给出 `#(E(ℚ)/2E(ℚ)) = 4`。

### 依赖（不隐瞒）

`MWRank_eq_two` 的公理集：`propext, Classical.choice, Quot.sound,
Curve389a1, legacyRank, SelPOrder, ShaPOrder, ShaPOrder_pos, sha_p_descent_order,
PointsIndependentQ389, points_independent_q_389, rank_ge_two_of_points_Q, sel2_order_four_389`。

其中 `Curve389a1`、`legacyRank` 出现在集合里只是因为 `Rank` 的定义提到了它们（`if` 的两个分支），
**语义上不参与** `MWRank = 2` 的取值。真正的数学输入三条，且都已变成关于具体曲线的可证伪陈述：

| 公理 | 现在的含义 |
|---|---|
| `rank_ge_two_of_points_Q` | 两个显式 ℚ-点独立 ⟹ `2 ≤ MWRank` |
| `sel2_order_four_389` | `#Sel₂(389a1) = 4`（数据锚点） |
| `sha_p_descent_order` | 下降正合列的阶形式（§37.7 已说明） |

`card_twoM_eq_four` 另加 `mw_finite`（Mordell–Weil 有限生成）。

### 账务

- PC3 `AXIOMS.md`：**1170 文件 / 617 条**，manifest `cebf2e09e1a10ade`
  （上版 `9e32e83497f9ad4e`）。手写假设仍 351：删 `Rank`、加 `legacyRank`。
  **条数持平，但被删掉的是那条最空、最不可证伪的**（`Type → Type → ℕ` 任意函数）。
- 下一步只剩真活儿：`rank_ge_two_of_points_Q` 的机械化（两点在第一同调/高度配对下独立），
  以及 `sel2_order_four_389` 的 descent 计算。这两条做完，`MWRank = 2` 就是无假设定理。

---

## §37.9（2026-12-17）`rank_ge_two_of_points_Q` 机械化：下界不再挂账

### 做了什么

§37.8 末尾那张表的第一行（`rank_ge_two_of_points_Q`：两个显式 ℚ-点独立 ⟹ `2 ≤ MWRank`）
**已作废**：它不再是 axiom，而是定理。同时 `PointsIndependentQ389` 从"不透明 `Prop` 公理"
变成关于两个具体点的可证伪陈述。

新文件 `BSD/RankLower.lean`（SHA256 前 16 位 `CD9A897575A6D90B`）：

- `P389 : MW389 := Point.some (-1) 1 …`（P₁ = (−1 : 1)）、
  `Q389 := Point.some 0 (-1) …`（P₂ = (0 : −1)），
  `Equation` 用 `norm_num [E389]` 收，`nonsingular_iff'` 的 `Or.inr` 分支同法。
- `span2 (P Q : M) : (Fin 2 → ℤ) →ₗ[ℤ] M` 用**组合**写：
  `(toSpanSingleton ℤ M P).comp (proj 0) + (toSpanSingleton ℤ M Q).comp (proj 1)`。
- `Indep P Q : Prop := ∀ v : Fin 2 → ℤ, span2 P Q v = 0 → v = 0`——即 `ℤ² ∋ (a,b) ↦ a•P+b•Q` 单射。
- `two_le_rank_of_indep`：走 `Module.le_rank_iff_exists_linearMap (n := 2)`，
  用 `map_sub` + 假设得单射 ⟹ `(2 : Cardinal) ≤ rank ℤ M`。
- `torsionFreeRank_eq_finrank`（`InstFix` 段内）：`torsionFreeRank M = finrank ℤ M`。
- `two_le_MWRank_of_indep : Indep389 → 2 ≤ MWRank`：
  `Cardinal.toNat_le_toNat` + `Module.rank_lt_aleph0`（**用 `mw_finite`**）
  得 `2 ≤ finrank`，再 `rw [← MWRankBridge.torsionFreeRank_MW389, torsionFreeRank_eq_finrank]`。

`BSD/Sha11_389.lean`（`44FE3CE3CDB31A34`）三处改动：

| 改前 | 改后 |
|---|---|
| `axiom PointsIndependentQ389 : Prop` | `abbrev PointsIndependentQ389 := RankLower.Indep RankLower.P389 RankLower.Q389` |
| `axiom rank_ge_two_of_points_Q : …` | `theorem`：`RankLower.two_le_MWRank_of_indep h` + `simpa [EulerSystem.Rank]`（`Rank` 在 `(Curve389a1, ℚ)` 上按定义即 `MWRank`，§37.8） |
| `axiom points_independent_q_389 : PointsIndependentQ389` | **保留**，但内容已换成具体点的具体算式 |

`BSD/Main.lean` 加 `import BSD.RankLower`。

### 教训（技术，值得记）

`Indep` 若直接写成 `∀ a b : ℤ, a • P + b • Q = 0 → a = 0 ∧ b = 0`，会撞上
`Fintype.linearIndependent_iff` 给出的 `∑ i, g i • ![P,Q] i` 用的是
`DistribMulAction.toDistribSMul.toSMul` 而自己语句里 `•` 被解析成 `ZSMul.toSMul`——
**两个不等价的 `SMul ℤ M` 实例**，`simp`/`simpa` 全部报 "After simplification, type mismatch"。
推测 API（`int_smul_eq_zsmul`、`Int.cast_smul_eq_zsmul`）都能在打印类型一致时失效。
**解法**：不要两次写 `•`，把 `•` 只写一次藏进 `span2` 的定义体，让假设与结论都通过
`span2 P Q v` 说话；再靠 `Module.le_rank_iff_exists_linearMap`（域是 `Fin n → R`，不是 `Fin n → M`）
绕开宇宙问题。这样 smul 实例在展开后天然一致。

### 依赖（不隐瞒）

`rank_389a1_Q` 现在的公理集：
`propext, Classical.choice, Quot.sound, Curve389a1, legacyRank, mw_finite,
SelPOrder, ShaPOrder, ShaPOrder_pos, sha_p_descent_order,
points_independent_q_389, sel2_order_four_389`。

- **新增** `mw_finite`（Mordell–Weil 有限生成）——下界的 `toNat` 必须有它，这是标准定理级缺口，
  不是本条伪造的。
- **消失** `PointsIndependentQ389`、`rank_ge_two_of_points_Q` 两条。
- `Curve389a1`、`legacyRank` 仍只因 `Rank` 定义提到。

### 账务

- 本机 `lake build BSD` = **8861 jobs**（上版 8860）。
- PC3 `AXIOMS.md`：**1171 文件 / 615 条**，manifest `86b6d5f5c4372261`
  （上版 1170/617，`cebf2e09e1a10ade`）。手写假设 **351 → 349**。
- 现在 `MWRank = 2` 缺的只剩一条真数据锚点：`sel2_order_four_389`（`#Sel₂ = 4`，2-下降实算），
  以及 `sha_p_descent_order` 那条正合列（§37.7 已说明其为阶形式约定）。
  **下界侧已无 $\mathbb{Q}$-侧结构公理**。

---

## §37.10（2026-12-17）Sel₂(389a1) = 4：把那条最后的数据锚点做成可复算证书

`sel2_order_four_389` 仍是 axiom（`SelPOrder` 是不透明函数，见下），但它的**论证换了地基**：
旧理由作废，新论证不依赖 Ш[2]，并且多了一半进 kernel。

### 一、旧口径作废

`Sha11_389` 原注释写的"A*/A*² 枚举 + 类数 h = 1 + N 条件 ⟹ |H¹| = 4"是
**E[2] ≠ 0 的 2-同源下降**模型。389a1 的 E[2](ℚ) = 0（2-分点需 `4x³+4x²−8x+1 = 0`，
有理根候选 ±1, ±1/2, ±1/4 全不是根），该模型不成立。`SEL2-389.json` v0.2 的
`families` 表（8 个 twist 族、逐族 covers 计数）描述的是**扭曲线的** Selmer 集，
不是 389a1 本身的 `Sel₂`，一并作废。

### 二、新论证（rank-window，不需要 Ш[2]）

`ellrank(E,2) = [r1, r2, s, L]`，实测 `r1 = r2 = 2`：

- `r1 = 2`：找到两个独立有理点 (−2, 0)、(4, 8) ⟹ `rank ≥ 2`；
- `r2 = 2`：**2-下降给出的上界** ⟹ `dim Sel₂ ≤ 2`；
- 恒有 `rank ≤ dim Sel₂`（Kummer），故 `dim Sel₂ = 2` ⟹ `#Sel₂ = 2² = 4`。

Ш[2] 完全没进来——这正是它能当 rank ≤ 2 的上界用的原因。
旁证（不承重）：`ell2cover` 基大小 2 ⟹ `2² = 4`。该接口语义用两条已知曲线校准：
37a1（rank 1、Ш 平凡、#Sel₂ = 2）给 1 条基；5077a1（rank 3、#Sel₂ = 8）给 3 条基；
389a1 给 2 条基。三条曲线全是 Ш[2] = 1，故"基大小 = rank"与"基大小 = dim Sel₂"
在标定集上不可区分，故证书把这条降级为旁证。

### 三、不变量审计（v0.2 缺的一环）

PARI 返回的四次型必须真的是**这条曲线**的 2-cover。两条型
`C₁ = x⁴−4x³−2x²+8x+1`、`C₂ = x⁴−4x³+10x²+1` 的不变量
`I = 12ae−3bd+c²`、`J = 72ace+9bcd−27ad²−27b²e−2c³` 都等于 `(112, −1712)`，
其 Jacobian `y² = x³−3024x+46224` 的 `(c₄, c₆) = (1296·112, 23328·(−1712)) = (6⁴·112, 6⁶·(−856))`，
而 `(112, −856)` 正是 `E389` 的 `(c₄, c₆)`（`b₂ = 4, b₄ = −4, b₆ = 1`）。
**标度 6⁴/6⁶ ⟹ Jac(Cᵢ) ≅ 389a1 over ℚ。**

### 四、局部见证 + Hasse 收尾

两条型都有**整点** `(0, 1)`（`R(0) = 1`，`disc(R) = 2⁸·389`）：`p ∤ 2·389` 处光滑点是整点，
`p = 2` 走 `R(0) ≡ 1 mod 8`，`p = 389` 处 `R(0) = 1` 是平方单位，实点取 `x = −40`
（`R(−40) = 2812481`、`2832001 > 0`）。故处处局部可解。

### 五、进了 kernel 的那一半

新文件 `BSD/Sel2Audit389.lean`（`F94CD07FD5AE9538`）把纯整数算术全部机械化（`norm_num`）：

| 内容 | Lean 名字 |
|---|---|
| `c₄(E) = 112`、`c₆(E) = −856` | `c4_389`、`c6_389` |
| `I(C₁) = I(C₂) = 112`、`J(C₁) = J(C₂) = −1712` | `C1_I`、`C2_I`、`C1_J`、`C2_J` |
| `1296·I = 6⁴·112`、`23328·J = 6⁶·(−856)` | `C1_jac_c4`、`C1_jac_c6`、`C2_jac_c4`、`C2_jac_c6` |
| `R(0) = 1`、`R(0) mod 8 = 1` | `C1_R0`、`C1_R0_mod8`、`C2_*` |
| `R(−40) = 2812481 > 0`、`2832001 > 0` | `C1_R_neg40_pos`、`C2_R_neg40_pos` |
| 两条型不变量一致 | `same_invariants` |

### 六、没进 kernel 的部分（不隐瞒）

1. `SelPOrder : Type → ℕ → ℕ` 是公理函数，`#Sel₂ = 4` 只能从外部钉；
2. `dim Sel₂ ≤ 2`（2-下降）需要 Selmer 群 + 局部条件，Mathlib 无；
3. `rank ≤ dim Sel₂` 需要 Kummer 单射 + 正合列 + profinite Galois 上同调，Mathlib 无。

### 账务

- 本机 `lake build BSD` = **8862 jobs**；PC3 = 8862 jobs。
- PC3 `AXIOMS.md`：**1172 文件 / 615 条**，manifest `6ecf39fa902727af`
  （上版 1171/615，`86b6d5f5c4372261`）。**条数不变**——改的是这条 axiom 的可信度与文字，
  不是条数。
- 证书：`certs/SEL2-389.json` v0.3（`sha256_of_body = da3d5f6e60318704626e684b58224255be443d006c9927767ea1be69c2293689`，
  文件 sha256 `6e89d1b6…`，`certs/SHA256SUMS` 已更新），
  复算 `python certs/audit_sel2_389.py`（kill 任何一条 assert 即证书作废）。
- 结论：`MWRank = 2` 现在挂的是三条：`mw_finite`、`points_independent_q_389`、`sel2_order_four_389`
  ——都是"关于具体曲线的一条具体数字/结构"，没有一条是 `Type → Type → ℕ` 那种空壳。

---

## §37.11 `mw_finite` 的下降装配：一条 axiom 拆成三条可攻的假设

**文件**：`BSD/DescentAssembly.lean`（新，3069 jobs 独立可建；`BSD/Main.lean:20` 已 import）。

### 证了什么（kernel 内，无额外假设）

| 定理 | 内容 | `#print axioms` |
|---|---|---|
| `module_finite_of_descent` | `S` 有限代表系 + `H : M → ℕ` 的 Northcott + `B < H P` 时能取到 `H Q < H P` 的 `P = s + Q + Q` ⟹ `Module.Finite ℤ M` | `propext, Classical.choice, Quot.sound` |
| `exists_finset_surj_of_finite_quot` | `Finite (M ⧸ p)` ⟹ 存在有限 `S` 使 `Submodule.mkQ p` 在 `S` 上满射（`Quotient.out` + `Submodule.Quotient.mk_eq_zero`） | 同上 |
| `exists_representatives_MW389_of_finite` | `Finite (MW389 ⧸ twoM MW389)` ⟹ `∃ S, ∀ P, ∃ s∈S, ∃ Q, P = s + Q + Q` | 同上 |
| `mw_finite_of_height` / `mw_finite_of_height_auto` | 上两条合成 `Module.Finite ℤ MW389` | 同上 |

`module_finite_of_descent` 是纯代数：对 `H P` 强归纳，`S` 给底，下降步用归纳假设取
`P - s - Q - Q` 的生成元集，`Submodule.fg_span` 收尾。整条不碰数论。

### 踩到的坑（重要，账须这么记）

`RankLedgerBridge.card_twoM_eq_four` 的公理闭包**含 `mw_finite`**（实测）：

```
card_twoM_eq_four ⊢ propext, Classical.choice, Quot.sound, Curve389a1, legacyRank,
                     mw_finite, SelPOrder, ShaPOrder, ShaPOrder_pos, sha_p_descent_order,
                     points_independent_q_389, sel2_order_four_389
```

所以拿 `#(E/2E) = 4` 去喂 `mw_finite` 是**循环**。已删掉该口径，`DescentAssembly`
改为吃 `hquot : Finite (MW389 ⧸ twoM MW389)`——弱 Mordell–Weil，比 `mw_finite` **弱**，
来源应是 2-下降（`Sel₂` 有限 + Kummer 单射），不是我们自己那条下游推论。

### `mw_finite` 现在等于什么（口径）

```
mw_finite  ≡  hquot  (弱 MW：E/2E 有限)
            + hfin   (Northcott：∀ B, {P | H P ≤ B}.Finite)
            + hdesc  (高度沿 2-下降严格变小)
```

三条都是标准 Mordell–Weil 证明里的真命题，没有一条是空壳。`hdesc` 的 Lean 实体是
下一步：`P = s + Q + Q` ⟹ `Q = (P−s)/2`，用 Mathlib 的
`abs_logHeight_addSubMap_sub_two_mul_logHeight_le`（Stoll，`Height/EllipticCurve.lean`）
给出 `4 h(Q) ≤ h(P) + C`，于是 `h(Q) < h(P)` 对 `h(P) > C` 成立；`BSD/PointHeight.lean`
里已有 `logHeight_addSubMap_sym2x_le` 可接。`hfin` 卡在 Mathlib 的
`Projectivization` 上没有 `Northcott` 实例（上游 TODO），需要自己在仿射 `Point` 上搭 `ℕ`-值
高度（`logHeight` 取整/移位），这是本项目唯一必须自建的"数论级"零件。

### 账务

- 本机 `lake build BSD` = **8863 jobs**，全绿。
- `AXIOMS` 条数**不变**（1173 文件 / 615 条，manifest `d6ac74c14ed9eec6`，手写假设 349）：
  这条 axiom 还在，变的是它**能被什么替**——原来是一句"有限生成"，现在是三条可分别攻的命题。
- `mw_finite_of_height_auto` 的闭包只有三条标准公理，意味着**剩下的活全在 `hfin` / `hdesc` /
  弱 MW 上，装配部分不再有风险**。

---

## §37.12 `hdesc` 的 Lean 实体：装配做完，缺口定位到 bidegree (2,2)

**文件**：`BSD/HeightDescent.lean`（新，3070 jobs 独立可建；`Main.lean` 已 import）。
`lake build BSD` = **8864 jobs** 全绿。

### 证了什么（kernel 内，闭包只有 `propext, Classical.choice, Quot.sound`）

`HeightEst h` 打包三条实值性质：非负、`C ≥ 0`、双边准三角 `|h(P+Q) − hP − hQ| ≤ C`、
准倍增 `4h(Q) − C ≤ h(Q+Q)`、`h(−P) = h(P)`。在此之上：

| 定理 | 内容 |
|---|---|
| `tri_upper` | `h(P+Q) ≤ hP + hQ + C` |
| `four_mul_height_le` | `P = s+Q+Q`、`h s ≤ Cs` ⟹ `4h(Q) ≤ h(P) + Cs + 2C` |
| `hdesc_real` | `h(P) > Cs + 2C + 4` ⟹ `h(Q) < h(P) − 1` |
| `hdesc_nat` | 换成 `HN := Nat.floor ∘ h`：`Bn < HN P` ⟹ `HN Q < HN P`（取整余量 1 由上面的 3 付） |
| `hfin_nat` | 实值水平集有限 ⟹ `HN` 水平集有限 |
| `mw_finite_of_height_estimates` | 代表系 + `HeightEst` + 实值 Northcott ⟹ `Module.Finite ℤ MW389` |

算术要点：由 `P = s + Q + Q` 与准三角取 `(P, −s)` 得 `h(Q+Q) ≤ h(P) + h(s) + C`，
再叠准倍增 `4h(Q) ≤ h(Q+Q) + C` ⟹ 系数 1/4 < 1，下降成立。

### 缺口定位（本轮真正的结论）

`HeightEst` 的三条**都没有 Lean 实体**，而且不是"差一点"：

- `dup`（`4h(Q) ≤ h(Q+Q) + C`）等价于倍增公式的次数 4 估计；
- `tri`（`h(P+Q) ≤ hP + hQ + C`）**不可能**由现有 bidegree (1,1) 机器推出。
  理由：`Bidegree11.lean` 只给 `h([ab : a+b : 1]) ≤ C + h₁(a) + h₁(b)` 与其反向
  `h₁(a) ≤ C + h([ab : a+b : 1])`；套到 `addSubMap ∘ sym2x` 上，得到的是
  `h₁(x₊) ≤ C + h₁(x₊) + h₁(x₋) + C` 这种同义反复，**永远压不出**
  `h₁(x₊) ≤ h₁(x_P) + h₁(x_Q) + C`。真正的平行四边形律要用 bidegree (2,2)：
  `x(P±Q)` 是 `x_P, x_Q` 的 (2,2) 有理映射。（`PointHeight.lean` 的头部注释把它记作
  "Stoll 第 3 条"，实际只拿到了 `(1,1)` 组合与 `d²` 约掉。）

所以下一步的目标是明确的单条：**`x(±Q)` 的 (2,2) 双次高度界**，落地后 `tri` 与 `dup` 都能从它
（外加 `h(2Q) = 4h(Q) + O(1)` 的特殊化）得到，`mw_finite` 就只剩弱 MW + Northcott。

### 账务

- `AXIOMS` 条数**不变**（1173 文件 / 615 条，手写假设 349）：本轮没有新增或删除 axiom。
- 收益不在条数，在于 `hdesc` 从"一句话假设"变成"三条可攻关的实值不等式"，并且
  ℕ-取整、Northcott 换算、强归纳装配三段全部**已证**，剩余风险单点化。

---

## §37.13 第二座桥：`#Sel₂(389a1) ≥ 4` 进 kernel

**回答"这个做了吗"：没做。**此前 kernel 里关于 Sel₂ 只有两处：`§37.10` 的不变量/局部可解性
（`Sel2Audit389`），和 `Sha11_389.sel2_order_four_389` 这条**等于 4 的数值锚点**——
后者是"数据"，不是"结论"，而且闭包拖着 `mw_finite`、`legacyRank`、`points_independent_q_389`。

**文件**：`BSD/Sel2LowerBound.lean`（新，2031 jobs 独立可建；`Main.lean` 已 import）。
`lake build BSD` = **8865 jobs** 全绿。

```lean
theorem four_le_sel2_order_389 (h : Indep389) : 4 ≤ SelPOrder Curve389a1 2
```

证明三行：`4 = 2²` ≤ `2^rank`（`RankLower.two_le_MWRank_of_indep` + `Rank_Curve389a1_rat`）
≤ `#Sel₂`（`SelmerLayer.sel2_rank_bound`，本身已是定理，不再挂账）。

闭包（实测）：

```
propext, Classical.choice, Quot.sound,
Curve389a1, legacyRank, mw_finite,
SelPOrder, ShaPOrder, ShaPOrder_pos, sha_p_descent_order
```

**比走 `= 4` 锚点少两条**：`points_independent_q_389`（变成显式假设 `h`）与
`sel2_order_four_389`（整条不用）。剩下的是 `mw_finite`（`MWRank` 要 `toNat`，必须有有限性；
属标准 Mordell–Weil）、`sha_p_descent_order`（下降正合列的阶形式）、`ShaPOrder_pos`（单位类存在）。

口径必须说清：这不是"证出了 Kummer 单射"。`sha_p_descent_order` 仍把
`0 → E/2E → Sel₂ → Ш[2] → 0` 当作假设；本条只是把**数值侧的 ≥4 结论**换成了 kernel 定理，
并且不再经过任何="4"的数据锚点。

### 账务

- `AXIOMS` 条数不变（axiom 未增未删），新定理 1 条。
- "8908 行数值结论 ↔ 615 条欠账"目前有两座桥：§37.10（ell2cover 不变量/局部可解性）、
  §37.13（`#Sel₂ ≥ 4`）。下一座最值钱的是把 `sha_p_descent_order` 的**群层面**内容
  （Kummer 单射）写成真命题——那需要先把 `Sel₂` 从数值黑箱变成 `H¹` 的核，属于新地基级的活。

---

## §37.14 Kummer 单射写成群层面命题；`sha_p_descent_order` 的数值部分机械化

**文件**：`BSD/DescentGroup.lean`（新，3071 jobs 独立可建；`Main.lean` 已 import）。
`lake build BSD` = **8866 jobs** 全绿。

### 做了什么

把 `sha_p_descent_order`（`ShaPOrder E p = SelPOrder E p / p^rank`）拆成"群层面数据 + 计数"：

```lean
structure DescentData (Q : Type*) [AddCommGroup Q] where
  Sel : Type*;  selGroup : AddCommGroup Sel;  selFinite : Finite Sel
  Sha : Type*;  shaGroup : AddCommGroup Sha;  shaFinite : Finite Sha
  kummer : Q →+ Sel
  kummer_inj : Function.Injective kummer          -- ← Kummer 单射（命题形式）
  coker : (Sel ⧸ kummer.range) ≃+ Sha            -- ← 余核 ≅ Ш[2]
```

定理（全部 kernel 内）：

| 定理 | 陈述 | 闭包 |
|---|---|---|
| `card_range` | `#(im Kummer) = #Q`（单射给同构副本） | 三条标准公理 |
| `card_sel` | `#Sel = #Q · #Ш` | 三条标准公理（**纯代数，零欠账**） |
| `card_sha` | `#Ш = #Sel / #Q` | 同上 |
| `kummer_ne_zero` | `x ≠ 0 ⟹ kummer x ≠ 0` | 同上 |
| `sha_order_389` | `#Sel₂ = 2^{rank} · #Ш[2]` | `+ mw_finite` |
| `sha_order_389_div` | `#Ш[2] = #Sel₂ / 2^{rank}` | `+ mw_finite` |
| `pow_rank_le_card_sel` | `#Ш[2] > 0 ⟹ 2^{rank} ≤ #Sel₂`（重推 `sel2_rank_bound`） | `+ mw_finite` |

关键点：`sha_order_389_div` 的闭包里**没有** `SelPOrder`、`ShaPOrder`、`ShaPOrder_pos`、
`sha_p_descent_order`——那条数值 axiom 的 389a1 内容现在由"单射 + 余核同构 + 子群计数"
纯代数推出。`mw_finite` 只为 `#(E/2E) = 2^{rank}`（`card_quot_twoM_MW389` 要 `toNat`）。

### 剩下的唯一缺口（说清，不粉饰）

`DescentData Q389` 的**存在性**：即 `Kummer : E(ℚ)/2E(ℚ) ↪ Sel₂(E)` 与
`Sel₂/im ≅ Ш[2]`。这两条才是原 axiom 的真数学内容，现在它们是**一个可以写的命题**
（`∃ D : DescentData Q389`），而不是一句话把群结构吞掉的数值。

要把它从"命题"变成"定理"，必须：定义 `H¹(ℚ, E[2])`、把 `Sel₂` 定义为满足局部条件的
元素集（`H¹(ℚ_v, E[2])` 的像内的核），再证 Kummer 的局部-整体相容。Mathlib 无任何
Galois 上同调，这一步是本项目"新地基级"的活，不是接线。

### 账务

- axiom 未增未删（仍 615 条）；新增定理 7 条，其中 `card_sel` 零欠账。
- 可以立即做、但价值不大的后续：把 `SelmerLayer` 里 `sha_p_descent_order` 的
  389a1 调用点改用 `sha_order_389_div`，从而在 389a1 这条线上**不再引用**该 axiom
  （账本条数不变，但依赖图更窄）。

---

## §37.15 仿射 `Point` 的 Northcott 实例：`hfin` 从假设变成定理

**文件**：`BSD/HeightNorthcott.lean`（新，Mathlib-only，3624 jobs 独立可建）。
`lake build BSD` = **8867 jobs** 全绿。

### 证了什么（`#print axioms` 只有 `propext, Classical.choice, Quot.sound`）

对任意 `W : WeierstrassCurve ℚ`：

| 定理 | 内容 |
|---|---|
| `quadPoly_ne_zero` | `y² + (a₁x+a₃)y − (x³+a₂x²+a₄x+a₆)` 的 `coeff 2 = 1` ⟹ 非零 |
| `equation_iff_isRoot` | `W.Equation x y ↔ (quadPoly W x).IsRoot y` |
| `finite_y` | 固定 `x`，`{y | Equation x y}` 有限（`Polynomial.finite_setOfPred_isRoot`） |
| `finite_eqPt` / `finite_nsPt` | 方程点 / 非奇异点按 `x`-高度的水平集有限（`ℚ` 上 `Northcott logHeight₁` 实例 + 有限纤维） |
| `finite_points` | `{P : W.Point | logHeight₁ (x P) ≤ B}` 有限 |
| `northcott_hx` | **`Northcott (logHeight₁ ∘ x)`** —— Mathlib `Height/Northcott.lean` 头部两条 TODO 的仿射版 |

这就是"补 Mathlib 的洞"那一条：射影化的实例仍缺，但**我们实际需要的仿射版已经在了**。

### 接线（`BSD/HeightDescent.lean` 追加）

```lean
theorem hfin_MW389 (B : ℝ) : {P : MW389 | hx E389 P ≤ B}.Finite
theorem mw_finite_of_height_estimates_hx
    (S) (hS) (E : HeightEst (hx E389)) (Cs) (hCs) (hs) : Module.Finite ℤ MW389
```

`mw_finite_of_height_estimates_hx` 的闭包同样是三条标准公理——**`hfin` 不再是假设**。

### `mw_finite` 的账现在长这样

```
mw_finite  ⟸  弱 MW（hquot：E/2E 有限）
             + 准三角  |h(P+Q) − hP − hQ| ≤ C
             + 准倍增  4h(Q) − C ≤ h(Q+Q)
```

三条里 `hfin`（Northcott）已消灭，代表系的取整/换算全部机械化。剩下两条都是 `h = logHeight₁ ∘ x`
上的实值不等式，且都是"差一个常数"的形态——比原来那句"有限生成"精确得多，也可独立攻。

### 账务

- axiom 未增未删（仍 615 条）；新增定理 9 条，全部零欠账。
- 下一块：`tri` 与 `dup`。`dup`（`4h(Q) − C ≤ h(2Q)`）可用倍增公式的次数 4 估计；
  `tri` 需要 bidegree (2,2)（§37.12 已定位）。两条都是纯高度估计，不再牵涉群论。

## §37.16  dup 的 Lean 实体（`BSD/HeightDup.lean`）

产物：`BSD/HeightDup.lean`（新建，`lake build BSD.HeightDup` = 3630 jobs 独立可建；
`lake build BSD` = 8868 jobs 全绿；`Main.lean:25` 已接 import）。

### 37.16.1 定理链

| 定理 | 内容 | 公理 |
|---|---|---|
| `dbl_x_eq` | `x(2P) = (x⁴+4x²−2x+3)/(4x³+4x²−8x+1)`（`y ≠ negY`） | 3 条标准 |
| `bezout_a_int` / `bezout_b_int` | `Q00·Φ + Q01·Ψ = 389a⁷`、`Q10·Φ + Q11·Ψ = 389b⁷` | 3 条标准 |
| `bezout_a` / `bezout_b` | `q00·Φ + q01·Ψ = a⁷`、`q10·Φ + q11·Ψ = b⁷` | 3 条标准 |
| `dbl_height_ge_of_bound` | 常数参数化：`C + 4·logHeight₁ x ≤ logHeight₁(x(2P))` | 3 条标准 |
| `exists_dup_const` | `∃ C, ∀ Q : MW389, 4·hx Q − C ≤ hx (Q+Q)` | 3 条标准 |

`#print axioms` 全部为 `[propext, Classical.choice, Quot.sound]`，零新增 axiom。
常数是存在性的（`logHeight_eval_ge'` 经 `obtain`），不是显式的；显式常数要算
`mulHeightBound qfun`，未做。

### 37.16.2 数学口径

- `dup` 是**下界**：`4h(Q) − C ≤ h(2Q)`，只能靠"分子分母无公共零点"（resultant
  `Res_b(Φ,Ψ) = 151321a¹⁶ = 389²a¹⁶` 非零）拿到，`iSup` 之类取 sup 的路线不行。
- 三个情形：`O`（`hx = 0`，且 `O+O = O` 由 `rfl`）、2-挠点（`P+P = 0` ⟹ `2y+1 = 0`
  ⟹ `Ψ(x) = 0`，常数取 `Ctors := sSup(4hx '' Ψ的根集)`）、一般点（`dbl_height_ge_of_bound`）。
  整体常数 `max (max (−C) Ctors) 0`。
- **不需要**证明"无有理 2-挠点"：根集可以空，`sSup ∅` 取先验值，不影响不等式。

### 37.16.3 两个实现坑（下次别重踩）

1. **`ring` 在 `MvPolynomial` 上不合并 `C a * C b`，也不认 `C 1 * X 0 = X 0`。**
   带 `C` 系数的 Bézout 恒等式直接 `ring` 必失败（残留 `C a * C b` 原子）。
   解法：系数写成**自然数字面量**（`389 * X 0 ^ 3`，而不是 `C 389 * X 0 ^ 3`），
   恒等式变成整系数版 `= 389·a⁷`，`ring` 直接过；有理化另用一步
   `natCast389 : ((389 : F2)) = C (389 : ℚ) := (C_eq_coe_nat 389).symm` +
   `C (1/389) * (389 * p) = p`（`← mul_assoc`、`← C_mul`、`norm_num`）。
2. **`Classical.choose (logHeight_eval_ge' …)` 在 `isDefEq` 上打爆心跳**
   （`2000000` 都不够，那个 `∀ p {x} (_h)` 的类型检查太重）。解法：不要 `def Cbez`，
   改成常数参数化引理 `dbl_height_ge_of_bound (C) (hC : ∀ p {x}, …)`，在
   `exists_dup_const` 里 `obtain ⟨C, hC⟩ := logHeight_eval_ge' …` 局部用。

### 37.16.4 与 rank ≤ 2 的关系

`dup` 只是 `mw_finite` 三分量里的一个。要真推出 `Module.Finite ℤ MW389`，还差：

- `tri₂`：`h(P+Q) ≤ 2hP + 2hQ + C`（§37.12 诊断出的**因子 2 形式**；加法型 `tri`
  与 `dup` 联立在 `P = Q` 处自相矛盾，`HeightEst` 结构字段必须换掉）；
- 弱 MW：`Finite (MW389 ⧸ 2·MW389)`（`MWRankBridge.card_quot_twoM_MW389` 反依赖
  `mw_finite`，属循环，需要独立来源）。

## §37.17 `HeightEst` 换成因子 2 口径：`mw_finite` 只剩一条 `tri₂`

§37.12 的加法型 `tri`（`|h(P+Q) − hP − hQ| ≤ C`）与 `dup` 在 `P = Q` 处联立会推出
`h(Q) ≤ C` 全局有界，装配空洞。本节按 Silverman VIII.3.1 的下坡形式把它换掉。

### 37.17.1 结构改动（`BSD/HeightDescent.lean`）

| 旧 | 新 |
|---|---|
| `tri : ∀ P Q, |h(P+Q) − hP − hQ| ≤ C` | `tri₂ : ∀ P Q, h(P+Q) ≤ 2hP + 2hQ + C` |
| `tri_upper : h(P+Q) ≤ hP + hQ + C` | `tri₂_upper : h(P+Q) ≤ 2hP + 2hQ + C` |
| `four_mul_height_le : 4hQ ≤ hP + Cs + 2C` | `4hQ ≤ 2hP + 2Cs + 2C` |
| `hdesc_real` 阈值 `Cs + 2C + 4` | `Cs + C + 2` |
| `Bn Cs C = ⌈Cs + 2C + 4⌉` | `⌈Cs + C + 2⌉` |

推导：`P = s + Q + Q` ⟹ `P + (−s) = Q + Q` ⟹ `h(Q+Q) ≤ 2hP + 2h(s) + C`（用 `h(−s) = h(s)`）
⟹ `4hQ ≤ 2hP + 2Cs + 2C` ⟹ `hQ ≤ (hP + Cs + C)/2 < hP − 1`（当 `hP > Cs + C + 2`）。
比率 1/2 仍 < 1，余量 > 1，够付 `⌊·⌋` 的 1。`hdesc_nat` 的取整步不变。

### 37.17.2 新增两个字段实体（`BSD/HeightDescent.lean`）

- `hx_nonneg : 0 ≤ hx E389 P`（`Height.zero_le_logHeight₁`）
- `hx_neg : hx E389 (−P) = hx E389 P`（`x(−P) = x(P)`；零点的 `−0` 需先 `show hx (−(0:MW389))`，
  直接对 `Point.zero` 写 `rfl` 不成立，`match` 卡住）

与该文件的 `dup` 实体（`BSD/HeightDup.lean` 的 `exists_dup_const`）合起来，`HeightEst`
六个字段里已有三个是定理。

### 37.17.3 装配收口（`BSD/HeightDup.lean`）

`mw_finite_of_tri₂ (S) (hS) (C₁) (hC₁) (tri₂) (Cs) (hCs) (hs) : Module.Finite ℤ MW389`
—— 内部 `obtain ⟨C₂, hC₂⟩ := exists_dup_const`，取 `C := max C₁ (max C₂ 0)`，
把 `tri₂`（常数 `C₁`）与 `dup`（常数 `C₂`）并到同一个常数上，再走 `mw_finite_of_height_estimates_hx`。

`#print axioms`：`hx_nonneg` / `hx_neg` / `hdesc_nat` / `mw_finite_of_tri₂` 全部
`[propext, Classical.choice, Quot.sound]`。`lake build BSD` = 8868 jobs 全绿。

### 37.17.4 账单现状

`mw_finite` 现在的唯一剩余数学缺口就是一条命题：

    tri₂ : ∃ C, ∀ P Q : MW389, hx (P+Q) ≤ 2·hx P + 2·hx Q + C

它的内容就是 `x(P+Q)` 作为 `(x_P, y_P, x_Q, y_Q)` 的有理函数的 **bidegree (2,2) 估计**
（`addX x₁ x₂ ℓ`，`ℓ = (y₂−y₁)/(x₂−x₁)`），需要 `logHeight_eval_le'` 那一侧（分子分母
分别估上界）。这不是装配问题，是实打实的一块估计工作。

## §37.18 准平行四边形律的代数半落地：`BSD/ParaAlg.lean`

**结论先行**：`tri₂` 的证明路线变了。不是"双次数 (2,2) 直接估 `addX`"，而是
**（代数半）`addSubMap` 恒等式 + （高度半）准平行四边形律**。代数半本轮已落地并零 axiom；
高度半里出现了 `Mathlib` 现成引擎，缺的是"对称函数高度 ↔ 单根高度"这一步。

### 37.18.1 发现的 Mathlib 基建（本轮最重要的事）

`Mathlib/AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean`（作者 Michael Stoll, 2026）
定义了 `WeierstrassCurve.addSubMap`：把 `(s,t,u) = (x(P)x(Q), x(P)+x(Q), 1)` 送到
`(x(P+Q)x(P−Q) : x(P+Q)+x(P−Q) : 1)` 的三条二次形式，并附
`addSubMapCoeff` + `addSubMapCoeff_condition`（Bézout 型，带 `Δ⁻¹`）。
`Mathlib/NumberTheory/Height/EllipticCurve.lean` 已有定理

    abs_logHeight_addSubMap_sub_two_mul_logHeight_le :
      ∃ C, ∀ x : Fin 3 → K, |logHeight (addSubMap W eval x) − 2 * logHeight x| ≤ C

即**对称函数这一层的准平行四边形律已经是定理**；该文件 TODO 只剩
"Show that the map really does what it is claimed to do" 与"定义朴素高度"。
=> 我们这条 `tri₂` 不再是"从零形式化的高度机器"，而是**主线 Mathlib 上的一步**。

### 37.18.2 本轮落地的代数半（`BSD/ParaAlg.lean`，3631 jobs，已接 Main，全量 8869 jobs 绿）

对 389a1（`b₂=4, b₄=−4, b₆=1, b₈=−3`）显式验证：

    D·(x₃ + x₄) = B,   D·x₃·x₄ = A,   D = (x₁−x₂)²,
    A = x₁²x₂² + 4x₁x₂ − x₁ − x₂ + 3,
    B = 2x₁²x₂ + 2x₁x₂² + 4x₁x₂ − 4x₁ − 4x₂ + 1.

即 `addSubMap` 在 `(x₁x₂, x₁+x₂, 1)` 上的值，与真的 `(x₃x₄, x₃+x₄, 1)` 在 `D` 倍意义下重合。
定理名：`ParaAlg.curve_eq₁/₂`、`xOf_add_eq`、`xOf_sub_eq`、`addsub_sum`、`addsub_prod`。
`#print axioms` 全部 = `[propext, Classical.choice, Quot.sound]`。

**为什么 `y` 能消掉**（这是本轮的技术要点）：不是 `y² = x³+x²−2x−y`（留 `y`），而是配方
`(2y+1)² = Ψ(x)`；于是 `(y₂−y₁)² + (y₁+y₂+1)² = 2(y₁²+y₂²) + 2(y₁+y₂) + 1`，两条曲线方程相加
把 `y₁+y₂` 消掉，只剩 `2x₁³+2x₁²−4x₁+2x₂³+2x₂²−4x₂+1`。`−Q = (x₂, −y₂−1)`（`a₃=1` 别忘）。

**实现坑**：`nlinarith` 清不掉这个 6 次恒等式（失败）；`field_simp` 之后直接 `grind` 一次过；
`grind [e1, e2]` 反而报 "redundant parameter"（本仓库开了该 linter，是 error）。

### 37.18.3 记账口径变更（重要）

方向必须写清楚：和形式 `para : hx(P+Q) + hx(P−Q) ≤ 2hxP + 2hxQ + C` **蕴含**
`tri₂`（`hx(P−Q) ≥ 0`，丢掉那一项即得）。也就是说 `para` **更强**。
但可用的高度机器（`logHeight_eval_le'` / `_ge'` + `addSubMapCoeff`）只给得出对称函数
（`x₃x₄`、`x₃+x₄`）那一个高度，不给单根高度；`tri₂` 弱，却正因如此没有独立证明路线。
所以要做的是**把假设换成更强的 `para`**，并把它证出来——不是拿弱命题当挡箭牌。
而下降论证只用得到 `para`：`4hx Q ≤ hx(2Q) + C₁ = hx(P−s) + C₁ ≤ 2hxP + 2hx(s) + C₁ + C₂`
（`para` 取 `(P, −s)` 并丢掉 `hx(P+s) ≥ 0`），比率 1/2，结论不变。
=> 建议把 `HeightEst.tri₂` 换成 `para`（更强、可证），条数不变。**此变更尚未执行，等确认。**

### 37.18.4 剩余两个缺口（细分到位）

1. **对称高度**：`logHeight₁(x₁x₂, x₁+x₂) ≈ hx₁ + hx₂`。
   上界（`logHeight₁_mul_le` / `_add_le`）已有；下界要 `logHeight_eval_ge'` + Bézout，
   或者直接用 Stoll 的 `abs_logHeight_addSubMap_...` 往返一次。
2. **根界**（真正的新东西）：`hx₃ + hx₄ ≤ logHeight₁(x₃x₄, x₃+x₄) + C`。
   逐位证明已写出（乘性高度 = 各 places 的 `log⁺` 之和）：
   * 非阿基米德 place，若 `|x₃|,|x₄| > 1` 则 `log⁺|x₃| + log⁺|x₄| = log|σ|`，直接够；
     若一者 `≤ 1`，则另一者 `≤ max(|π|,1)`（用 `x₃+x₄ = π` 的强三角不等式）；
   * 阿基米德 place（只有一个）：`|x| ≤ 2max(|π|,√|σ|,1)`，只多一个 `log 2`。
   合计常数就是 `log 2`，不需要 `(#places)·log2`——关键是"`p`-adic place 上 `|x|>1` 必有 `|x|≥2`"
   这条把计数项吸收掉。
   实现成本：要直接对 `archAbsVal` / `nonarchAbsVal` / `mulHeight` 做逐位乘积论证，
   Mathlib 没有现成的"逐位 ⟹ 全局"引理，估计 100–200 行。

**下一步**：先 37.18.4 的第 1 条（半天内可完），再啃第 2 条；两条都落地后 `para` 成立，
`HeightEst` 只剩 `para` 一条假设，`mw_finite` 的另一半（弱 MW 有限）另行处理。


### 37.18.5 已执行：`HeightEst.tri₂` → `para`

（用户确认后执行，2026-12-18）

- `BSD/HeightDescent.lean`：`HeightEst` 字段 `tri₂` 删掉，换成
  `para : ∀ P Q, h(P+Q) + h(P−Q) ≤ 2hP + 2hQ + C`；新增派生引理
  `tri₂_upper`（丢 `h(P−Q) ≥ 0` 得单根形式），`four_mul_height_le` / `hdesc_real` /
  `hdesc_nat` / `mw_finite_of_height_estimates(_hx)` 全部不用改证明，只靠 `tri₂_upper` 接口。
  头注释改为"和形式 + 为什么只能是和形式"。
- `BSD/HeightDup.lean`：`mw_finite_of_tri₂` → `mw_finite_of_para`（假设换 `para`）。
- 全量 `lake build BSD` = 8869 jobs 绿；
  `_axcheck_para.lean` 打印 `tri₂_upper / four_mul_height_le / hdesc_real / hdesc_nat /
  mw_finite_of_para / addsub_sum / addsub_prod` 全部 = `[propext, Classical.choice, Quot.sound]`。
- 于是 `HeightEst` 六字段里四条是定理（`nonneg / neg / dup` + 派生的 `tri₂_upper` 接口），
  `mw_finite` 的剩余假设就一条：`para`。它的两个缺口见 37.18.4。

## §37.19 §37.18.4 第 1 条落地：对称函数高度的**系数 1** 上界（`BSD/Sym2Height.lean`）

### 37.19.1 定理

    sym2_logHeight_le (x₁ x₂ : ℚ) :
      logHeight ![x₁x₂, x₁+x₂, 1] ≤ logHeight₁ x₁ + logHeight₁ x₂ + Csym
    Csym := totalWeight ℚ * log (Nat.card (Fin 2 × Fin 2)) + logHeight A

3632 jobs 独立可建；已接 `Main.lean`（全量 8870 jobs 绿）；零 axiom。

**系数 1 是这条的全部意义**。用 `logHeight₁_mul_le` / `logHeight₁_add_le` 硬拼会得

    h(x₁x₂) ≤ hx₁+hx₂,  h(x₁+x₂) ≤ hx₁+hx₂+log2,  再加"向量高度 ≤ 各分量高度之和"

最后一步就把 1 变成 2，链条末端 `2·(2(hx₁+hx₂)) = 4hx`，下降比率顶到 1，作废。

### 37.19.2 怎么弄到 1：张量 + 常系数线性映射

1. 张量 `(x₁,1) ⊗ (x₂,1) = (x₁x₂, x₁, x₂, 1)`（下标 `Fin 2 × Fin 2`），
   `Height.logHeight_fun_mul_eq` 给的是**等式** `h(张量) = hx₁ + hx₂`。
2. `(x₁x₂, x₁+x₂, 1)` 是这个张量经常数矩阵 `A : Fin 3 × (Fin 2×Fin 2) → ℚ`
   （元素只有 0/1，第 1 行两个 1 落在 `(0,1)`、`(1,0)`）的线性像。
3. 用 `Height.logHeight_linearMap_apply_le`：

       h(A·y) ≤ totalWeight K · log (Nat.card ι) + h(A) + h(y)

   `ι = Fin 2×Fin 2` ⇒ `Nat.card = 4`（`by simp` 可算）；于是常数是 `totalWeight·log 4 + h(A)`，
   与被加数**无关**，系数保持 1。

**这才是"bidegree (2,2) ⇒ 系数 2"的正确读法**：双次数 2 付给的是 `h(A) + h(y)` 里的
`h(y)`（一次），不是 2·h(y)。此前把 `logHeight_eval_le'` 的 `N=2` 当成"系数 2"是误读——
那个 2 是因为把两个点的坐标塞进**同一个**向量、被同质化到同一权重上。分开成张量就没这个 2。

### 37.19.3 未做完、也没藏起来的部分

* `Csym` 里 `totalWeight ℚ` 没化简成 1（要 `InfinitePlace ℚ` 的基数，`Multiset.card` 不好推）；
  `logHeight A = 0` 也没证（`⨆ i, v (A i)` 在 Fintype 上归约不动）。两者都是**常数**，
  不影响 `∃ C` 口径；要写进论文的显式常数时再补。
* 所以 `Csym` 仍是"定义出来的数"，不是 `log 4`。这一点和 §37.16 的 `Cbez` 同性质。

### 37.19.4 剩余

`para` 链条现在只剩**一格**：

    hx(P+Q) + hx(P−Q)  ≤  h(x₃x₄, x₃+x₄) + C        ← 根界（§37.18.4 第 2 条，100–200 行）

后面两格已到位：`ParaAlg.addsub_sum/addsub_prod`（投影恒等式）+ §37.19 的系数 1 上界
+ Stoll 的 `abs_logHeight_addSubMap_sub_two_mul_logHeight_le`。

## §37.20 §37.18.4 第 2 条落地：根界（`BSD/HeightRootBound.lean`）

### 37.20.1 定理

    max_mul_max_le_sup_abv (v) (x y) :            -- 阿基米德位
      max (v x) 1 * max (v y) 1 ≤ 2 · ⨆ i : Fin 3, v ![xy, x+y, 1]
    max_mul_max_le_sup_abv_of_isNonarchimedean (hv) (x y) :   -- 非阿基米德位
      max (v x) 1 * max (v y) 1 ≤ ⨆ i : Fin 3, v ![xy, x+y, 1]        ← 系数 1
    mulHeight₁_mul_le_root (x y) :
      h₁ x · h₁ y ≤ 2 ^ totalWeight K · h ![xy, x+y, 1]
    logHeight₁_mul_le_root (x y) :
      h x + h y ≤ totalWeight K · log 2 + h ![xy, x+y, 1]
    logHeight₁_add_le_root (x y) :  h x + h y ≤ h ![xy, x+y, 1] + Croot

`Croot := totalWeight K * log 2`。8871 jobs 全绿（`Main.lean` 第 28 行 import），五条全零 axiom。

### 37.20.2 逐位账（这次是真逐位，不是草图）

全局式 = 逐位不等式 × 积单调性。两处细节与 §37.18.4 的草稿不同：

1. **非阿基米德位系数是 1，而且"`|x|>1 ⟹ |x|≥2`"根本没用上。**
   草稿里我写"p-adic 上 `|x|>1` 必有 `|x|≥2`，把计数项吸收"——那笔账不存在。
   真实论证只有三条：两个都 `>1` 时左端 `= v(xy)` 正好是右端的一项；一个 `>1` 一个 `≤1` 时
   用强三角 `v x = v((x+y) + (−y)) ≤ max(v(x+y), v y) ≤ max(v(x+y), 1)`；两个都 `≤1` 时
   左端 `= 1 ≤ M`。**整数性完全不需要**，所以这条对任意可容许绝对值族成立，不止 ℚ。
2. **阿基米德位那份 2 无法省。** `v x = v((x+y) − y) ≤ v(x+y) + v y ≤ M + 1 ≤ 2M`（用 `M ≥ 1`）。
   每个阿基米德位付一次 `log 2`，总常数 `totalWeight K · log 2`，对 ℚ 是 `log 2`（若 `totalWeight ℚ = 1`，未证，仍留符号）。

### 37.20.3 技术坑（都已踩过，别重踩）

* `AbsoluteValue.add_le` 要 `[Semiring R]`，`Field` 不是 Semiring ⇒ 必须走 `AbsoluteValue.sub_le_add`
  （`[Ring R]`）配 `x = (x+y) − y`。
* `rw [e]` 配 `e : y = (x+y) − x` 会把 `y` 在 `(x+y)−x` 里再重写一遍，goal 变
  `v (x+y−x) = v (x + (x+y−x) − x)`。必须把 `e` 写成 **`(x+y) − x = y`**，让 rw 只动右端。
* `(archAbsVal.map fun _ => 2).prod` 不能靠 `rw [Multiset.map_const]`（`fun _ => 2` 与
  `Function.const` 只 delta 等价），要显式 `show ... = Function.const _ 2 from rfl`。
* `Multiset.prod_map_le_prod_map₀ f g h0 h` 的 `h0` 是 **f** 的非负性不是 g；
  `finprod_le_finprod` 第二个参数同理。`mul_le_mul` 要的是右端非负，那笔得自己给
  （`Multiset.prod_map_nonneg`，注意它的元素已经是 ℝ，不是 `AbsoluteValue`）。

### 37.20.4 `para` 剩余账（three-of-four 已完成）

| 环节 | 状态 |
|---|---|
| 根界 `h x₃ + h x₄ ≤ h(x₃x₄, x₃+x₄, 1) + Croot` | **已证**（本节） |
| `ParaAlg.addsub_sum/prod`：`addSubMap ⦃x₁,x₂,1⦆ = (x₁−x₂)² · (x₃x₄, x₃+x₄, 1)` | 已证（§37.18.2） |
| 标度不变 ⇒ `h(addSubMap …) = h(x₃x₄, x₃+x₄, 1)` | `logHeight_smul_eq_logHeight` 现成 |
| Stoll `abs_logHeight_addSubMap_sub_two_mul_logHeight_le` ⇒ `≤ 2h(x₁,x₂,1) + C` | Mathlib 现成 |
| `h(x₁,x₂,1) ≤ h x₁ + h x₂` | `mulHeight_comp_le`（`![x₁,x₂,1]` 是张量 `![x₁x₂,x₁,x₂,1]` 经 `Fin 3 ↪ Fin 2×Fin 2` 的像） |
| 点侧记账：`x₁ ≠ x₂ ⟹ P+Q, P−Q 都是 `some`，且 `x(−Q) = x₂` | 未做（`add_of_X_ne` / `neg_some`） |

也就是 `para` 现在**只剩装配**：把上面五行串起来，付 `Csym` 与 `Croot` 两个常数之和。
没有新的数学缺口了。

---

## §37.21 `para` 全量：`x₁ = x₂` 的退化支 + `HeightEst` 实体（零 axiom）

### 37.21.1 问题

`§37.20` 的链条在 `x₁ ≠ x₂` 上闭合（`BSD/ParaProof.lean`，`para_of_x_ne`）。当 `x₁ = x₂` 时
`D = (x₁−x₂)² = 0`，`addSubMap` 恒等式两侧同时退化，必须另给一条估计：

    h_x(2P) ≤ 4 h_x(P) + C                        （dup 的**上界**方向）

`BSD/HeightDup.lean` 只有下界 `4h − C ≤ h(2Q)`（`exists_dup_const`）。

### 37.21.2 上界的来源：`N = 4` 的齐次多项式族

`dbl_x_eq` 给出 `x(2P) = Num/Den`，

    Num = x⁴ + 4x² − 2x + 3,     Den = 4x³ + 4x² − 8x + 1.

把这一对写成 `(x,1)` 的 **4 次齐次**多项式族的取值：

    dupNum = X₀⁴ + 4X₀²X₁² − 2X₀X₁³ + 3X₁⁴
    dupDen = 4X₀³X₁ + 4X₀²X₁² − 8X₀X₁³ + X₁⁴

两条都证 `IsHomogeneous 4`（`dupNum_homog`、`dupDen_homog`，走 `isHomogeneous_X_pow` +
`IsHomogeneous.mul / C_mul / add / sub`）。族 `dupP : Fin 2 → MvPolynomial (Fin 2) ℚ` 用
`if i = 0 then dupNum else dupDen` 而不是向量——**这是关键**：`![a,b] i` 在 `fin_cases` 之后
会留下 `⟨0,⋯⟩` 与 beta-redex，`Matrix.cons_val_zero/one/two` 只匹配字面 `0/1/2`，`rw` 直接失配。
`if` 版没有投影，`dupP_zero/dupP_one` 是 `simp` 级。

`logHeight_eval_le'`（`N = 4`）给 `∃ C₀, ∀ x, h(dupP ·.eval x) ≤ C₀ + 4 h(x)`，
配 `dupP_eval`（`eval ⦃x,1⦆ = ⦃Num,Den⦆`）与 `logHeight₁_div_eq_logHeight` 得

    h_x(2P) = h₁(Num/Den) = h(⦃Num,Den⦆) ≤ C₀ + 4·h(⦃x,1⦆) = C₀ + 4·h_x(P)。

`y = negY x y`（2-挠点）时 `2P = 0`（`add_self_of_Y_eq`），`h_x = 0`，常数取 `max C₀ 0` 即够。
结论 `dup_height_upper : ∃ C, 0 ≤ C ∧ ∀ P, h_x(2P) ≤ 4h_xP + C`。

**系数 4 不是选的**：下界 `4h − C ≤ h(2Q)` 已把同一个 4 钉死；用 4 以外的系数会使减半论证站不住。

### 37.21.3 退化支 `para_same_x`

`x₁ = x₂` 时由两条曲线方程 `y² + y = x³ + x² − 2x` 得 `y₂² + y₂ = y₁² + y₁`，即
`(y₂ − y₁)(y₂ + y₁ + 1) = 0`。于是

* `y₂ = y₁`：`Q = P`，`P+Q = 2P`、`P − Q = 0`；
* `y₂ = −y₁ − 1 = negY x₁ y₁`：`Q = −P`（`neg_some`），`P+Q = 0`、`P − Q = 2P`。

两支都归结到 `h_x(2P) ≤ 4h_xP + C`，故 LHS `≤ 4h_xP + C ≤ 2h_xP + 2h_xQ + C`（用 `h_xQ = h_xP`）。

### 37.21.4 全量与实体

    para_all : ∃ C ≥ 0, ∀ P Q, h_x(P+Q) + h_x(P−Q) ≤ 2h_xP + 2h_xQ + C      C = max Cpara Cdup
    heightEst : HeightEst (h_x)                                              C = Cp + |Cu|

`heightEst` 的六个字段全部是定理：`nonneg`（`hx_nonneg`）、`para`（`para_all`）、
`dup`（`exists_dup_const`）、`neg`（`hx_neg`）、`C_nonneg`。**`HeightEst.para` 从此不再是假设。**
（`Cp := choose para_all`、`Cu := choose exists_dup_const`，`C := Cp + |Cu|` 免去 `Cu ≥ 0` 的证明。）

### 37.21.5 收口：`mw_finite` 只剩弱 MW

    mw_finite_of_hquot : Finite (MW389 ⧸ 2·MW389) ⟹ Module.Finite ℤ MW389

链条：`exists_representatives_MW389_of_finite`（代表系，不用 `mw_finite`，无循环）
→ `heightEst` → `mw_finite_of_height_estimates_hx`（Northcott 已实体化）。
所以 `axiom mw_finite` 的**全部内容**现在只剩一条独立的算术输入：

    #E(ℚ)/2E(ℚ) 有限（此处 #=4）           ← 2-下降 / `sel2_order_four_389` 的证书化

这是可核的单点事实，不再是" Mordell–Weil 有限生成"这种整块黑箱。

### 37.21.6 账

* 新文件 `BSD/ParaFull.lean`（`import BSD.ParaProof` + `BSD.HeightDup`），已接 `Main.lean` 第 29–30 行。
* `lake build BSD` 8871 jobs 绿。
* `#print axioms` 九条（`dupP_homog`、`dupP_eval`、`dup_height_upper`、`hx_nonneg`、`hx_neg`、
  `para_same_x`、`para_all`、`heightEst`、`mw_finite_of_hquot`）全部
  `[propext, Classical.choice, Quot.sound]`，**零自定义公理**。
* 待办：镜像 PC3/PC4、`python lia.py --emit-axioms .` 重跑总账（615 条预期不变，新增模块全为真定理）、推送。

---

## §37.22 把"唯一残留"变成具名命题：`WeakMW`

### 37.22.1 动机

§37.21.5 之后，`axiom mw_finite : Module.Finite ℤ MW389` 的全部内容已归约到一条算术输入。
本节把这条输入**具名、隔离开、并给出它的等价覆盖形式**，总账从此不必再谈"整块公理"。

### 37.22.2 新文件 `BSD/WeakMW.lean`

| 名称 | 陈述 | axiom |
|---|---|---|
| `WeakMW` | `def WeakMW : Prop := Finite (MW389 ⧸ twoM MW389)` | — |
| `covering_of_weakMW` | `WeakMW → ∃ S, ∀ P, ∃ s ∈ S, ∃ Q, P = s + Q + Q` | 零 |
| `weakMW_of_covering` | 反向：有限覆盖 ⟹ `WeakMW` | 零 |
| `weakMW_iff_covering` | 两者等价 | 零 |
| `mw_finite_of_weakMW` | `WeakMW → Module.Finite ℤ MW389` | 零 |

`#print axioms` 实测四条全为 `[propext, Classical.choice, Quot.sound]`。

### 37.22.3 `weakMW_of_covering` 的构造

代表系 `S : Finset MW389`、`hS : ∀ P, ∃ s ∈ S, ∃ Q, P = s + Q + Q`。
取 `q : MW389 ⧸ twoM MW389`，用 `Quotient.out q` 作代表，`hS` 给出 `s` 与 `Q`，于是

  `Quotient.out q = s + Q + Q` ⟹ `s − out q = −(Q + Q) ∈ twoM MW389`,

由 `Submodule.Quotient.eq` 得 `mk s = mk (out q) = q`（`Quotient.out_eq`）。
故 `fun s : S => mk s` 是满射，源有限 ⟹ `Finite`。

### 37.22.4 记账口径

- **已证**：`WeakMW ⟹ Module.Finite ℤ MW389`（§37.21 的 Northcott + 高度递减 + §37.22 的等价形式），零自定义 axiom。
- **未证**：`WeakMW` 本身，即 `#E(ℚ)/2E(ℚ) = 4`。
- 必要性方向 `Module.Finite ℤ MW389 ⟹ WeakMW`（"fg ℤ-模除以 2 倍是有限群"）数学上为真，
  Lean 侧尚欠：需要 fg 模的结构定理或"`M ⧸ 2M` 作为 `ZMod 2`-模有限生成"的转移，教科书级但非接线。
- 因此 `axiom mw_finite` 的语义现在是：**充分且（在数学上）必要地等于弱 MW**；本仓库只形式化了充分性。

### 37.22.5 `WeakMW` 能不能证：2-下降的代价

`WeakMW` 是弱 Mordell–Weil，只有两条路：

1. **Selmer + Kummer**：`E/2E ↪ Sel₂`，需要 `H¹(ℚ, E[2])`。Mathlib 无 Galois 上同调，§37.14 已结案"不可减项"。
2. **四次型 2-下降（Cassels）**：`E/2E ↪ {不变量的二元四次型}/≅`，系数全在 `ℚ`，**不需要上同调**。
   代价分解：(a) 覆盖映射的构造约 1000+ 行；(b) 有限支撑引理（`p ∤ 2Δ` 处局部可解 ⟹ 参数是 `{2,389}`-支撑的单位类）
   约 800–1500 行，需二次剩余 + `F_p` 上四次型的 `#C(F_p) ≥ p+1−2√p`（Mathlib 无 Hasse 界）；
   (c) 单射性（Cassels）是深层定理，依赖文献，约 2000+ 行。

**结论**：`WeakMW` 与 H¹ 同属"新地基"，不是本轮能啃的量级。它现在的价值是：把 615 条总账里
那条最重的公理，压成一个陈述清楚、可独立攻关、且有等价可检查形式（有限覆盖）的命题。

### 37.22.6 证书侧

`certs/SEL2-389.json`（schema `bsd-sel2-2descent/0.3`）独立复核通过：`route A` 用
`ellrank(E,2) = [2,2,0,·]` 得 `rank ≤ dim Sel₂ ≤ 2`，`selmer_order = 4`，不需 Sha 输入；
`audit_sel2_389.py` 末行 `"status": "PASS"`。该证书与 `WeakMW` 目标值一致（4），
但它钉的是 `#Sel₂`，不是 `#E/2E`——两者之间正是 Kummer 单射，即 §37.14 的不可减项。

### 37.22.7 账

- `BSD/WeakMW.lean` 新建，`lake build BSD` 8874 jobs 绿，`Main.lean` 已加 `ParaProof`/`ParaFull`/`WeakMW` 三条 import
  （此前 `Main.lean` 并未 import `ParaProof`/`ParaFull`，属镜像历史欠账，本次一并补上）。
- 三方哈希见下节推送记录；`AXIOMS.md` 条数复核见 §37.21.6 之后的运行结果。


---

## §37.23 改接线：`axiom mw_finite` 退役，公理表改读 `weakMW_389`

### 37.23.1 先纠正一个数字

§37.21 记的"下游 6 个文件、20 处依赖"是**按字符串数出来的，把注释算进去了**。
逐行核对后，真正在代码里用 `mw_finite` 的只有两处：

| 文件 | 行 | 用法 |
|---|---|---|
| `MWRankBridge.lean` | 58 | `have := mw_finite`（`card_quot_twoM_MW389`） |
| `RankLower.lean` | 94 | `haveI := mw_finite`（`two_le_MWRank_of_indep` 一侧的 `toNat` 口径） |

`DescentAssembly`(7)、`HeightDescent`(5)、`RankLedgerBridge`(1)、`Sel2LowerBound`(2) 全是文档串。
所以这不是"半天活"，是**二十分钟活**——前提是解决 import 方向。

### 37.23.2 import 方向：公理下沉，定理上抬

难点不在改引用，而在依赖图：`WeakMW` 若定义在 `BSD/WeakMW.lean`（顶层），
`MWRankBridge` 就在它下面，不能反向 import。解法是把**公理**放到低层、把**定理**放到能被 import 的位置：

1. 新文件 `BSD/WeakMWAxiom.lean`（只 import `MordellWeil` + `TwoTorsionQuotient`）：
   ```
   namespace BSD.MordellWeil
   def WeakMW : Prop := Finite (MW389 ⧸ TwoTorsionQuotient.twoM MW389)
   axiom weakMW_389 : WeakMW
   end
   ```
2. `BSD/MordellWeil.lean:175` 的 `axiom mw_finite : Module.Finite ℤ MW389` **删除**，原处只留注释指向新位置。
3. `BSD/WeakMW.lean` 里的 `def WeakMW` 删除（改用第 1 步的低层定义），末尾新增
   ```
   namespace BSD.MordellWeil
   theorem mw_finite : Module.Finite ℤ MW389 :=
     BSD.ParaFull.mw_finite_of_weakMW weakMW_389
   end
   ```
4. `BSD/MWRankBridge.lean` 加一行 `import BSD.WeakMW`。文件里 `mw_finite` 这个名字一字不改就解析到新定理；
   `RankLower` 通过 `MWRankBridge` 传递拿到 `haveI`，零改动。

无环验证：`WeakMW → ParaFull → ParaProof/HeightDup → HeightDescent → DescentAssembly → {MordellWeil, TwoTorsionQuotient}`，
而 `MWRankBridge` 只被 `RankLower/Sha11_389/DescentGroup/…` 依赖，链上无文件 import 它，故 `MWRankBridge → WeakMW` 不成环。

### 37.23.3 结果（`#print axioms` 实测）

| 声明 | 公理闭包 |
|---|---|
| `BSD.MordellWeil.mw_finite` | `[propext, Classical.choice, Quot.sound, BSD.MordellWeil.weakMW_389]` |
| `BSD.MWRankBridge.card_quot_twoM_MW389` | 同上 |
| `BSD.MordellWeil.weakMW_389` | 自己（唯一 Mordell–Weil 类公理） |
| `BSD.RankLedgerBridge.card_twoM_eq_four` | `weakMW_389` + `Curve389a1`/`legacyRank`/`SelPOrder`/`ShaPOrder`/`ShaPOrder_pos`/`sha_p_descent_order`/`points_independent_q_389`/`sel2_order_four_389` |

**语义变化**：`Module.Finite ℤ MW389` 从"公理"变成"定理"，
公理表里那条最重的条目现在是一句关于商群的有限性陈述，且它的证明义务明确落在 2-下降上。

### 37.23.4 账

- `BSD/WeakMWAxiom.lean` 新建；`BSD/{MordellWeil,WeakMW,MWRankBridge,Main}.lean` 修改。
- `lake build BSD` 8875 jobs 绿；`Main.lean` 现 import `ParaProof/ParaFull/WeakMWAxiom/WeakMW`。
- 总账条数不变（一条 axiom 换成一条 axiom），但 615 里对应条目从
  `Module.Finite ℤ MW389`（黑箱）变为 `Finite (MW389 ⧸ 2·MW389)`（具名、可攻、有等价覆盖形式）。


---

## §37.24 `sel2_order_four_389` 收紧：等式 → 上界公理 + 定理下界

### 37.24.1 勘账：两张"特征表"其实是多余的

原计划给 `p = 2`、`p = 389` 各做一张局部特征表。核账后发现不必：PARI 返回的两条
2-cover 都有**整点** `(0,1)`

  `C₁ = x⁴ − 4x³ − 2x² + 8x + 1`，`C₂ = x⁴ − 4x³ + 10x² + 1`，两者 `R(0) = 1`。

一个整点就是**每个** `ℚ_p` 与 `ℝ` 上的点——不需要 Hensel，也不需要好约化扩张。
所以 `route_D_locality` 里那些 `% 8 = 1`、`R(−40) > 0` 的散点见证，被一条恒等式吞掉。
这一点已在 `BSD/Sel2Audit389.lean` 落地：

| 名称 | 内容 | axiom |
|---|---|---|
| `covers` | `[(1,-4,-2,8,1), (1,-4,10,0,1)]` | — |
| `covers_table` | `∀ q ∈ covers, I q = 112 ∧ J q = −1712 ∧ 1² = R q 0` | `[propext, Quot.sound]` |
| `C1_integral_point` / `C2_integral_point` | `1² = R(±…) 0` | 同上 |
| `C1_mod2` / `C2_mod2` | `R(0) % 2 = 1` | 同上 |
| `C1_mod389` / `C2_mod389` | `R(0) % 389 = 1`（`v₃₈₉ = 0`，平方单位） | 同上 |

注意一个限定：`I/J` 相符证明这**确实是** `E389` 的 2-cover；但"两条 cover ⟹ Sel₂ 恰有 3 个非平凡类"
这一步仍不在 kernel 里（`ell2cover` 只给基，不给完整类集）。

### 37.24.2 口径收紧（本节主要改动）

原来是一条把两个方向揉在一起的等式锚点。现在拆开：

| | 名称 | 陈述 | 性质 |
|---|---|---|---|
| 上界 | `sel2_order_le_four_389` | `SelPOrder Curve389a1 2 ≤ 4` | **公理**（`BSD/Sha11_389.lean:343`） |
| 下界 | `four_le_sel2_order_389` | `Indep389 → 4 ≤ SelPOrder …` | 定理（`BSD/Sel2LowerBound.lean:31`，早已存在） |
| 等式 | `sel2_order_four_389` | `= 4` | **定理**（`BSD/Sha11_389.lean:347`，`le_antisymm`） |

为什么这是真收紧而不是改名：

- 上界 `dim_{F₂} Sel₂ ≤ 2` 是 **2-下降真正输出的东西**（`ellrank(E,2)` 的 `r2 = 2`）。
- 下界 `4 ≤ #Sel₂` **不需要下降**：两独立点 + descent 阶关系 + `#Ш[2] ≥ 1` 就够。
- 旧等式把两者绑死；现在下界由机器证明，公理只承担上界。**强度严格下降**（等式 ⟹ 不等式，反之不成立）。

`#print axioms BSD.Sha11_389.sel2_order_four_389` 实测闭包：
`[propext, Classical.choice, Quot.sound, Curve389a1, legacyRank, weakMW_389, SelPOrder, ShaPOrder, ShaPOrder_pos, sha_p_descent_order, points_independent_q_389, sel2_order_le_four_389]`
——`sel2_order_four_389` 已不在其中，它现在是定理。

### 37.24.3 证书映射

新增 `certs/SEL2-389-LEAN.json`（schema `bsd-sel2-lean-map/0.1`），只做映射、不新增数值断言：
数值仍以 `certs/SEL2-389.json` v0.3（`sha256_of_body = da3d5f6e…3689`，`audit_sel2_389.py` PASS）为准。
文件里明确列出`仍不在 kernel` 的三件事：`SelPOrder` 不透明、有限支撑引理（需 `F_p` 上四次型的 Hasse 界）、
`dim Sel₂ ≤ 2` 未由局部条件实算。

### 37.24.4 账

- `BSD/Sel2Audit389.lean`、`BSD/Sha11_389.lean` 修改；`certs/SEL2-389-LEAN.json` 新建。
- `lake build BSD` 8875 jobs 绿；PC3 构建 + `lia.py` 复核见下。
- 条数不变（一条 axiom 换一条 axiom），但对应条目从 `SelPOrder … = 4`（等式锚点）
  变成 `SelPOrder … ≤ 4`（2-下降上界），等式已成定理。
- 付账的边界要说清：这**没有**把 `SelPOrder` 变成定义，也没有把 Sel₂ 的集合级构造搬进来；
  真降条数仍要 2-下降（§37.22.5）。

