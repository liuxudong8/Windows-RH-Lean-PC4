# lean-input-audit (`lia`)

**In a world with too many proofs, this checks the inputs.**

[![self-test](https://github.com/liuxudong8/Windows-RH-Lean-PC4/actions/workflows/self-test.yml/badge.svg?branch=main)](https://github.com/liuxudong8/Windows-RH-Lean-PC4/actions/workflows/self-test.yml)

`lia` answers one question about any Lean 4 project: *what does this theorem
actually rest on?* It does not decide whether the theorem is true — the kernel
already does that. It reports the things a kernel cannot see: axiom holes,
degenerate definitions posing as structure, computational trust, and names that
do not resolve at all.

```bash
git clone https://github.com/liuxudong8/Windows-RH-Lean-PC4
cd Windows-RH-Lean-PC4
python lia.py --self-test        # ~1 min first time (downloads a Lean toolchain)
```

If that prints `PASS: 5/5 checks`, the tool can see on your machine. Nothing of
ours is trusted for that verdict: the self-test writes a throwaway Lean project
containing a known shell, audits it, and requires the shell to be named.

```bash
python lia.py -t targets.txt -o audit-report
```

Output: `audit-report.md` (human) and `audit-report.json` (machine), plus a
non-zero exit code if any target fails to resolve.

## Why

A machine-checked proof can be worthless as *input* while still being true as a
*derivation*. The failure modes are not exotic:

- `def OmegaReg : Nat := 0` next to `axiom bound : 759291598 ≤ OmegaReg * Reg389`
  — the kernel is happy, the chain is empty, and `#print axioms` looks clean.
- an `axiom` standing where a proof was promised;
- a name that silently changed meaning between versions;
- `native_decide`, which is evaluation, not proof.

None of these show up in "it compiles" or in a green CI badge. They show up when
someone asks what the statement is *made of*.

## Install

Requirements: Python 3.10+, [elan](https://github.com/leanprover/elan) with `lake`
and `lean` on `PATH`. No Python packages, no Mathlib version pinning: the probe
imports only `Lean`, so it works with whatever toolchain your project already
uses.

```bash
git clone https://github.com/liuxudong8/Windows-RH-Lean-PC4
cd Windows-RH-Lean-PC4
cp lia.py probe.lean.tmpl /path/to/your/project/     # or keep it outside and use -t
```

## Use

1. Build your project first, so its `.olean` files exist:

   ```bash
   lake build
   ```

2. Write `targets.txt` — `import` lines first, then one name per line:

   ```
   import MyLib.Main

   my_main_theorem
   MyLib.some_lemma
   ```

3. Run it from your project root:

   ```bash
   python lia.py -t targets.txt -o audit-report
   ```

Options: `-t/--targets` (default `targets.txt`), `-o/--out` (default
`audit-report`), `--keep` (keep the generated `_lia_probe.lean`),
`--self-test` (no project needed — build a scratch shell and audit it).

### Don't type the names — enumerate them

Guessing target names from source text fails quietly: namespaces, `where`-clause
lemmas, structure-generated `mk.inj` / `eq_1` / `sizeOf_spec`, and `native_decide`
derivatives are all invisible to a regex. In a 735-theorem project, a regex census
saw 306 of them (58% short).

`enumerate_targets.py` asks the built environment instead and selects declarations
**by the module that declares them**, so root-namespace names are found too:

```bash
lake build
python enumerate_targets.py -m MyLib.Main -o targets.txt     # then audit as usual
python enumerate_targets.py -m MyLib.Big --kind axiom --no-native -o axioms.txt
```

`--kind thm,axiom,def` filters by category, `--no-native` drops compiler-generated
names, `--prefix` adds a name filter. On a project that has never seen this tool,
enumeration plus audit is enough to rediscover a shell with no names supplied by
hand — CI does exactly that on `examples/omega_shell`.

`LIA_TOOLCHAIN=leanprover/lean4:v4.33.1` forces the toolchain the self-test uses;
otherwise it copies whatever `lean --version` reports.

## What it reports

For each target:

| verdict | meaning |
|---|---|
| `trusted` | no axiom holes, no degenerate definition named in the statement |
| `open` | the statement is made of real structure, but axioms stand in for proofs |
| `suspicious` | a definition named in the statement is a placeholder (`:= 0`, `:= True`, …) |
| `fail` | the name does not resolve in this environment |

and, per target: the axiom holes **by name**, how many are `native_decide`
(computational trust), and which logic axioms are used (`propext`,
`Classical.choice`, `Quot.sound` — reported separately, since they are the
ordinary cost of doing mathematics, not a hole).

```
| target        | verdict    | holes | unpinned | logic | native | degenerate defs |
|---------------|------------|-------|----------|-------|--------|-----------------|
| main_result   | suspicious | 1     | 0        | 2     | 0      | 1               |
```

### A fourth kind of dependency: objects nothing pins down

An axiom whose type is not a proposition declares an *object*: `axiom L : ℝ → ℝ`,
`axiom ShaCorank (E : Type) (p : ℕ) : ℕ`. Such a declaration is harmless when
another axiom states an equation about it — `L 1 = 2 * ∑ f n` is what makes `L` a
particular function rather than an arbitrary one. Without such an equation the
symbol could be `x ↦ 0`, and every theorem about it holds just as well for `x ↦ 0`.

The report names these in their own column and their own section, with `fn` for a
function or operator and `obj` for a value. Two routes are covered: an unpinned
object in the proof's axiom closure, and an unpinned object **named by the statement
itself**. The second route is the one that matters in practice — a target that *is*
an axiom has nothing in its closure but itself, so the only evidence is its statement.

Pinning is decided by the head constant on each side of an equation, not by "the
name occurs somewhere in an equation". `L 1 != 0` (which elaborates to
`(bne (L 1) 0) = true`) mentions `L` and fixes none of its values; it is reported
as unpinned. An equation `L = fun _ => 0` or `L 1 = 2 * s` pins `L`.

This distinction is what separates a formalization that has a *proof* debt from one
that has an *object* debt. In a curve formalization, for instance, one L-function may
be pinned by a truncated-series identity (so its statements are about a specific
function) while a second one is a bare `ℝ → ℝ` symbol (so its statements are about
nothing in particular). Same verdict `open`, different work required to close it.

## Try the demos

```bash
cd examples/omega_shell
lake build
python ../../lia.py -t targets.txt -o audit-report
```

`examples/omega_shell` is the exact accident this tool exists to catch: a
degenerate `OmegaReg := 0`, an axiom, a theorem that derives `False`. The report
names `OmegaReg` and says `suspicious`.

Two healthy controls:

- `examples/clean` — zero dependencies, `Nat` arithmetic, builds in seconds.
- `examples/clean_mathlib` — real mathematics pulled from Mathlib (`Nat.Prime.two_le`,
  Euclid's `Nat.exists_infinite_primes`). All four targets come out `trusted`, and
  the report still separates the machinery each one costs: `Nat.Prime.two_le` spends
  `propext` alone, Euclid spends `Classical.choice`, `Quot.sound` and `propext`.
  First build pulls Mathlib at a pinned commit (~5 min; run `lake exe cache get`
  inside the Mathlib package for a faster start).

## Honest boundaries

- **It audits inputs, not truths.** `trusted` means *this statement is not built
  out of placeholders and nothing was asserted* — it does not mean the theorem is
  interesting, correct in intent, or faithful to the informal claim.
- **Shell detection covers the statement, not the whole proof body.** A
  degenerate definition buried deep inside a proof is not reported; the ones that
  matter are the ones the statement names.
- **Pinning is one hop, and syntactic.** An object counts as pinned when an
  equation names it at the head of a side, plus one hop through the definitions
  that equation names. A chain of three definitions ending in an arbitrary symbol
  is reported as pinned at the first hop; a cleverer encoding of the same debt
  (an object hidden in a `structure`, a `noncomputable def` that is really a
  `sorry`-free placeholder) is not seen.
- **Axiom holes are local to your project.** An axiom that *is* a published
  theorem is still reported as a hole — that is the point: it is where your
  assurance ends and someone else's begins. Deciding whether the cited theorem is
  real is a human job.
- **Definitions are judged by shape, not by intent.** `:= 0` is flagged even when
  0 is the mathematically right value. Read the flag, then judge.
- **Name resolution is environment-local.** A name that resolves here may mean
  something else elsewhere; the report is only valid for the commit you ran it on.

## Files

```
lia.py               the tool (Python 3, stdlib only)
probe.lean.tmpl      the Lean probe template (imports Lean only)
enumerate_targets.py discovery: ask the build which names exist (no regex)
targets.txt          what to audit (template)
examples/            omega_shell (catches a shell), clean (no deps), clean_mathlib (real Mathlib)
foundation/          extracted notes: Rank axiom replaced by Module.rank (see foundation/README.md)
.github/workflows/   self-test on ubuntu, python 3.10 / 3.12
```

## What is verified, and what is not

Verified by CI on every push: the self-test (shell named, hole detached, healthy target clean, bogus name rejected, native counted as native, unpinned object named, pinned object *not* named) plus both dependency-free examples and one discovery run that supplies no names at all,
on Python 3.10 and 3.12.

Verified by hand, once: the probe compiles against Lean **v4.32.0, v4.33.1 and
v4.34.0-rc2**. Earlier or later toolchains are untested — the probe uses a small
set of `Lean` internals (`collectAxioms`, `ConstantInfo`, `Expr.getUsedConstants`,
`Lean.Meta.isProp`) that can move between releases.

Not verified on a clean machine: `examples/clean_mathlib`. Its committed
`lake-manifest.json` pins Mathlib at a specific commit, but Mathlib is a
multi-gigabyte download and the first build compiles ~640 modules (or fetches
cached oleans with `lake exe cache get`). Treat that example as a worked sample,
not as a guaranteed-smooth first experience.

## Companion: coefficient certificates (`certs/`)

`lia.py` audits the **logical** layer: what a theorem's proof rests on. It cannot
tell you whether an 800-line hardcoded coefficient table is *correct* — that is a
data-layer hole, and `#print axioms` says nothing about it.

`certs/` closes that gap with two worked examples:

| certificate | curve | conductor | size | coefficients |
|---|---|---|---|---|
| `aE389_cert.json` | `y²+y = x³+x²−2x` | 389 (rank 2) | 139 primes → 800 terms | `9b69f923…` |
| `aE37_cert.json` | `y²+y = x³−x` | 37 (rank 1) | 25 primes → 100 terms | `e62da89c…` |

All composite coefficients follow from the prime-level `a_p` by Hecke recursion,
so the certificate only has to certify the primes.

```bash
cd certs
python gen_aE389_cert.py --verify     # 389a1: 0.1 s, stdlib only; exit 0 = reproduced
python gen_aE37_cert.py  --verify     # 37a1:  0.1 s
```

Each `a_p` is computed by two independent algorithms (Legendre-sum vs.
y-solution-count table; optionally a third via PARI `ellcard`), which must agree
item by item. The conductor prime p = N uses a cone-split criterion instead of
point counting, because the curve is singular there and the point-count formula
does not apply (`a_389 = +1` split, `a_37 = −1` non-split). The JSON carries a
SHA-256 over all coefficients, so the table can be checked without checking the
generator.

Run `--check-lean` inside a Lean project that has `BSD/aE389_table.lean` /
`BSD/aE_table.lean` and the script will also parse the Lean source and diff it
against the certificate (currently 800/800 and 100/100 identical).

## Companion: foundation notes (`foundation/`)

`foundation/` records a foundation change on the math side: the opaque
`axiom Rank (E : Type) (K : Type) : ℕ` was replaced by `Module.rank ℤ E(ℚ)`
on two concrete Weierstrass curves (37a1, 389a1), with explicit rational points
whose equations are checked by the kernel. All 12 declarations close over
`propext` / `Classical.choice` / `Quot.sound` only — no mathematical axioms,
no `native_decide`.

The ℤ-independence of the two 389a1 generators `(0,0)`, `(1,0)` is certified by a
Néron–Tate height matrix; its determinant, `0.1524601779431437516…`, reproduces the
regulator constant that was previously typed in by hand. Independence cannot be
certified by reduction mod p — a finite quotient never witnesses an infinite index.

Details, gaps and reproduction commands: `foundation/README.md`.

## License

MIT. See `LICENSE`.

## Whole-tree ledger: `--emit-axioms`

`-t targets.txt` answers "what does this theorem rest on"; the other question is
"how much does the tree owe". That one needs no build:

```powershell
python lia.py --emit-axioms .            # writes AXIOMS.md + AXIOMS.history.jsonl
```

Four buckets, each row pinned to `file:line` and carrying the author's own docstring:
declared axioms (`axiom` / `constant` / bodiless `opaque`), computational trust
(`native_decide` and friends), degenerate proofs (`sorry` / `admit`), and degenerate
definitions (a `:= 0 / True / trivial` constant posing as a structure; heuristic).

Three design constraints, all of them so the ledger can be recomputed by a stranger
instead of being narrated by us:

- **Source-level, no `lake`.** Comments and string literals are blanked, then lines are
  counted. Someone holding only the sources gets the same numbers — no Mathlib oleans,
  no toolchain guess. The price is that anything hidden behind a macro is invisible;
  the document says which measurement it is.
- **Snapshots and variants counted apart.** `archive/`, `_old_scratch_*/`,
  `20261007_*/`, `2026-12-15/`, and same-name variants such as `_before_*` / `_v10`
  are listed per file in Appendix B but kept out of the headline — otherwise one
  `sorry` is counted twelve times under twelve filenames, and the headline measures how
  often we committed rather than what is owed.
- **Hashes pin the sources.** Per-file sha256 plus one manifest hash over all of them;
  every row can be traced back to a specific revision. `AXIOMS.history.jsonl` appends a
  line per run, so the trend is generated, never typed.

`--self-test` includes seven source-only checks (a `sorry` inside a comment must not
count, `:= 42` must not be called degenerate, a bodiless `opaque` must count as an
assumption, subdirectory paths must not be flattened…).

`AXIOMS.example.md` is real output (1,152 `.lean` files, 616 owed entries).
