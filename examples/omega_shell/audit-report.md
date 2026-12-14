# lean-input-audit report

Generated 2026-12-14T18:26:26 · 2 target(s) · `lia.py` v0.2

> This report says what a theorem **rests on**. It does not say whether the
> theorem is true. `trusted` means only: no axiom holes, no degenerate
> definition named in the statement.

| target | verdict | holes | unpinned | logic | native | degenerate defs |
|---|---|---|---|---|---|---|
| `main_result` | **suspicious** | 1 | 0 | 2 | 0 | 1 |
| `omega_reg_min_bound` | **suspicious** | 1 | 0 | 0 | 0 | 1 |

## `main_result` — suspicious

- 1 degenerate definition(s) named in the statement(s)
- 1 axiom hole(s)

**Degenerate definitions** — a constant where a structure was expected.

- `OmegaReg` (def) contains `OfNat.ofNat.{0} Nat 0 (instOfNatNat 0)`

**Axiom holes** — each is a theorem not proved in this project.

- `omega_reg_min_bound`

**Logic axioms** (expected, not counted as holes): `Quot.sound`, `propext`

## `omega_reg_min_bound` — suspicious

- 1 degenerate definition(s) named in the statement(s)
- 1 axiom hole(s)

**Degenerate definitions** — a constant where a structure was expected.

- `OmegaReg` (def) contains `OfNat.ofNat.{0} Nat 0 (instOfNatNat 0)`

**Axiom holes** — each is a theorem not proved in this project.

- `omega_reg_min_bound`

