# lean-input-audit（`lia`）

**在证明过剩的世界里，提供检验。**

[![self-test](https://github.com/liuxudong8/Windows-RH-Lean-PC4/actions/workflows/self-test.yml/badge.svg?branch=main)](https://github.com/liuxudong8/Windows-RH-Lean-PC4/actions/workflows/self-test.yml)

`lia` 对一个 Lean 4 项目只问一件事：**这条定理到底靠什么站着？** 它不判定定理真假——内核已经判了。它报告内核看不见的东西：axiom 洞、伪装成结构的退化定义、计算信任、以及根本解析不到的名字。

```bash
git clone https://github.com/liuxudong8/Windows-RH-Lean-PC4
cd Windows-RH-Lean-PC4
python lia.py --self-test        # 首次约 1 分钟（会下载一个 Lean 工具链）
```

如果打印出 `PASS: 5/5 checks`，说明这个工具在你机器上**看得见**。这个结论不依赖我们任何文件：自检会现造一个已知含空壳的 Lean 工程，审它，并要求空壳被点名。

```bash
python lia.py -t targets.txt -o audit-report
```

输出 `audit-report.md`（给人看）和 `audit-report.json`（给机器看）；若有目标解析失败，退出码非 0。

## 为什么需要

一条机器可检的"真推导"，作为*输入*仍可能一文不值：

- `def OmegaReg : Nat := 0` 配上 `axiom bound : 759291598 ≤ OmegaReg * Reg389`：内核通过，链条是空的，`#print axioms` 一片干净；
- 本该是证明的地方躺着一个 `axiom`；
- 名字在版本之间悄悄变了含义；
- `native_decide`：那是算出来的，不是证出来的。

这些都不体现在"能编译"和绿色 CI 徽章上。它们只在有人问"这个陈述是由什么构成的"的时候出现。

## 安装

需要 Python 3.10+、[elan](https://github.com/leanprover/elan)（`lake`、`lean` 在 PATH 上）。无需任何 Python 包，也不绑定 Mathlib 版本：探针只 `import Lean`，跟随你项目自己的工具链。

## 使用

1. 先构建，让 `.olean` 存在：

   ```bash
   lake build
   ```

2. 写 `targets.txt`：先 `import` 行，然后一行一个名字。

3. 在项目根目录运行：

   ```bash
   python lia.py -t targets.txt -o audit-report
   ```

### 别手打名字——让 Lean 报

从源码文本猜目标名会静默出错：命名空间、`where` 子句里的引理、结构体自动生成的 `mk.inj` / `eq_1` / `sizeOf_spec`、`native_decide` 派生物，正则一个都看不见。在一个 735 条定理的工程上，正则普查只看到 306 条（少 58%）。

`enumerate_targets.py` 改为问构建好的环境，按**声明所在模块**筛选，所以根命名空间里的名字也能找到：

```bash
lake build
python enumerate_targets.py -m MyLib.Main -o targets.txt     # 然后照常 audit
python enumerate_targets.py -m MyLib.Big --kind axiom --no-native -o axioms.txt
```

`--kind thm,axiom,def` 按类别过滤，`--no-native` 去掉编译器生成的名字，`--prefix` 追加名字过滤。在一个从没见过本工具的工程上，"枚举 + 审计"就足以重新发现空壳，无需人写任何名字——CI 在 `examples/omega_shell` 上每次推送都验这一条。

## 判定

| 判定 | 含义 |
|---|---|
| `trusted` | 陈述里没有退化定义，也没有 axiom 洞 |
| `open` | 陈述由真结构构成，但有 axiom 替证明站台 |
| `suspicious` | 陈述点名的某个定义是占位符（`:= 0`、`:= True` 等） |
| `fail` | 名字在当前环境解析不到 |

同时逐条列出 axiom 洞名字、`native_decide` 数量，以及用到的逻辑公理（`propext`、`Classical.choice`、`Quot.sound`——单独列出，因为它们做数学的正常成本，不是洞）。

### 第四类依赖：没人钉住的对象

类型不是命题的 axiom，声明的是一个**对象**：`axiom L : ℝ → ℝ`、`axiom ShaCorank (E : Type) (p : ℕ) : ℕ`。这种声明无害的前提是：另有 axiom 对它给出等式——`L 1 = 2 * ∑ f n` 这样的等式才是把它变成一个具体函数的东西。没有等式，这个符号取 `x ↦ 0` 也照样满足全部定理。

报告为它单开一列、单开一节，`fn` 表示函数/算子，`obj` 表示取值。两条路径都覆盖：

- 在证明的 axiom 闭包里出现的无约束对象；
- **陈述本身点名**的无约束对象。

第二条才是实战主力：当靶子本身就是一条 axiom 时，它的闭包里只有它自己，唯一证据就是陈述。

"钉住"的判定是**等式两侧的头常量**，不是"名字在某个等式里露过面"。`L 1 != 0`（elaborate 成 `(bne (L 1) 0) = true`）提到了 `L`，但对它的取值一无所定，报为无约束；`L = fun _ => 0` 或 `L 1 = 2 * s` 才叫钉住。

这个区分把"证明欠账"和"对象欠账"分开。同一个 `open`，一条曲线的 L 函数可能被截断级数等式钉住（陈述讲的是一个确定函数），另一条只是裸的 `ℝ → ℝ` 符号（陈述讲的什么也不是）——判定一样，要补的工作完全不同。

## 试一下

```bash
cd examples/omega_shell
lake build
python ../../lia.py -t targets.txt -o audit-report
```

`examples/omega_shell` 就是这个工具要抓的事故现场：`OmegaReg := 0`、一个 axiom、一条由假推出 `False` 的定理。报告会点名 `OmegaReg`，判定 `suspicious`。

两个健康对照：

- `examples/clean`——零依赖，`Nat` 算术，几秒构建。
- `examples/clean_mathlib`——真数学，取自 Mathlib（`Nat.Prime.two_le`、Euclid 的 `Nat.exists_infinite_primes`）。四个目标全判 `trusted`，而报告仍然把各自的成本分开算：`Nat.Prime.two_le` 只花 `propext`，Euclid 花 `Classical.choice`、`Quot.sound` 与 `propext`。首次构建会拉取固定提交的 Mathlib（约 5 分钟；在 Mathlib 包内跑一次 `lake exe cache get` 更快）。

## 诚实的边界

- **它审计输入，不审计真理。** `trusted` 只意味着"这条陈述不是用占位符搭起来的、没有断言"——不意味着定理有趣、意图正确、或忠实于口头声称。
- **退化定义的检出覆盖陈述，不覆盖整个证明体。** 埋在证明深处的退化定义不会被报；真正要紧的是陈述点名的那些。
- **钉住只做一跳，且是语法判定。** 某条等式在某一侧头部点名它，算钉住；再顺这条等式点名的定义跳一层。三层定义最后落到任意符号的情况，会在第一跳就被报成"已钉住"；更聪明的同一笔欠账（把对象藏进 `structure`、用 `noncomputable def` 伪装）看不见。
- **axiom 洞是"你项目内"的洞。** 一条 axiom 即使本身就是已发表的定理，也照样报为洞——这正是要点：那里是你的保证结束、别人的保证开始的地方。引用的定理究竟是不是真的，是人的工作。
- **定义按形状判，不按意图判。** 即使 0 是数学上正确的值，`:= 0` 也会被标出来。看标，然后自己判。
- **名字解析是环境局部的。** 报告只对本次运行的那个提交有效。

## 已验证与未验证

每次推送由 CI 验证：自检七项（点名空壳、剥离 axiom 洞、健康目标判 trusted、假名字判 fail、native_decide 计入计算信任而非洞、无约束对象被点名、有等式钉住的对象不被点名），加上两个零依赖示例与一次"不给名字"的枚举+审计，覆盖 Python 3.10 与 3.12。

人工验证过一次：探针在 Lean **v4.32.0 / v4.33.1 / v4.34.0-rc2** 上编译通过。更早或更晚的工具链未测——探针用到少量 `Lean` 内部 API（`collectAxioms`、`ConstantInfo`、`Expr.getUsedConstants`），发行版之间会漂。

**未在干净机器上验证**：`examples/clean_mathlib`。它提交的 `lake-manifest.json` 钉住了 Mathlib 的某个提交，但 Mathlib 是数 GB 的下载，首次构建要编约 640 个模块（或先 `lake exe cache get` 取缓存 olean）。把那个示例当成"做过一遍的样本"，不要当成保证顺滑的首次体验。

## 许可

MIT，见 `LICENSE`。

## 全库账：`--emit-axioms`

`-t targets.txt` 回答"这条定理依赖了什么"；另一个问题是"整个库里欠了多少"。后者不需要构建：

```powershell
python lia.py --emit-axioms .            # 写 AXIOMS.md + AXIOMS.history.jsonl
python lia.py --emit-axioms . --no-history
```

四档计数，逐条给出 `file:line` 与作者注释：手写假设（`axiom` / `constant` / 无 `:=` 的 `opaque`）、
编译期计算（`native_decide` 一族）、退化证明（`sorry` / `admit`）、退化定义（`:= 0 / True / trivial` 常量冒充结构，启发式）。

三条设计约束，都是为了这份账能被别人复算而不被我们自己讲圆：

- **源码级，不跑 `lake`。** 去注释、去字符串字面量之后逐行数；拿到源码的人不需要 Mathlib 的 oleans 也能得到同样的数字。代价是宏里藏的东西数不到——这份账要说清自己是哪一种测量。
- **快照与变体分开算。** `archive/`、`_old_scratch_*/`、`20261007_*/`、`2026-12-15/`，以及 `_before_*`、`_v10` 这类同名变体，逐文件列进附录 B 但不进头条。否则同一行 `sorry` 会在 12 个文件名下各数一次，头条数字量的就成了提交频率。
- **哈希钉源码。** 每个文件记 sha256，另给一个覆盖全部文件的清单 sha256；表里的每个位置都能核回某一版源码。`AXIOMS.history.jsonl` 每次追加一行，走势表由它生成，不靠手抄。

`--self-test` 内含七项源码级检查（注释里的 `sorry` 不许计入、`:= 42` 不许判成退化、无 `:=` 的 `opaque` 要算假设、子目录路径不许拍平……），跑一次就知道这套扫描还看不看得见。

`AXIOMS.example.md` 是一个真实仓库的产出样本（1,152 个 `.lean` 文件，欠账 616 条）。
