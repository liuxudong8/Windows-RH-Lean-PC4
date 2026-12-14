# lean-input-audit（`lia`）

**在证明过剩的世界里，提供检验。**

`lia` 对一个 Lean 4 项目只问一件事：**这条定理到底靠什么站着？** 它不判定定理真假——内核已经判了。它报告内核看不见的东西：axiom 洞、伪装成结构的退化定义、计算信任、以及根本解析不到的名字。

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

需要 Python 3.8+、[elan](https://github.com/leanprover/elan)（`lake`、`lean` 在 PATH 上）。无需任何 Python 包，也不绑定 Mathlib 版本：探针只 `import Lean`，跟随你项目自己的工具链。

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

## 判定

| 判定 | 含义 |
|---|---|
| `trusted` | 陈述里没有退化定义，也没有 axiom 洞 |
| `open` | 陈述由真结构构成，但有 axiom 替证明站台 |
| `suspicious` | 陈述点名的某个定义是占位符（`:= 0`、`:= True` 等） |
| `fail` | 名字在当前环境解析不到 |

同时逐条列出 axiom 洞名字、`native_decide` 数量，以及用到的逻辑公理（`propext`、`Classical.choice`、`Quot.sound`——单独列出，因为它们做数学的正常成本，不是洞）。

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
- **axiom 洞是"你项目内"的洞。** 一条 axiom 即使本身就是已发表的定理，也照样报为洞——这正是要点：那里是你的保证结束、别人的保证开始的地方。引用的定理究竟是不是真的，是人的工作。
- **定义按形状判，不按意图判。** 即使 0 是数学上正确的值，`:= 0` 也会被标出来。看标，然后自己判。
- **名字解析是环境局部的。** 报告只对本次运行的那个提交有效。

## 许可

MIT，见 `LICENSE`。
