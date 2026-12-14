# lean-input-audit report

Generated 2026-12-14T18:26:45 · 4 target(s) · `lia.py` v0.2

> This report says what a theorem **rests on**. It does not say whether the
> theorem is true. `trusted` means only: no axiom holes, no degenerate
> definition named in the statement.

| target | verdict | holes | unpinned | logic | native | degenerate defs |
|---|---|---|---|---|---|---|
| `Nat.Prime.two_le` | **trusted** | 0 | 0 | 1 | 0 | 0 |
| `Nat.exists_infinite_primes` | **trusted** | 0 | 0 | 3 | 0 | 0 |
| `prime_two_le` | **trusted** | 0 | 0 | 1 | 0 | 0 |
| `primes_unbounded` | **trusted** | 0 | 0 | 3 | 0 | 0 |

## `prime_two_le` — trusted

- no axiom holes, no degenerate definitions in the statement

**Logic axioms** (expected, not counted as holes): `propext`

## `primes_unbounded` — trusted

- no axiom holes, no degenerate definitions in the statement

**Logic axioms** (expected, not counted as holes): `Classical.choice`, `Quot.sound`, `propext`

## `Nat.Prime.two_le` — trusted

- no axiom holes, no degenerate definitions in the statement

**Logic axioms** (expected, not counted as holes): `propext`

## `Nat.exists_infinite_primes` — trusted

- no axiom holes, no degenerate definitions in the statement

**Logic axioms** (expected, not counted as holes): `Classical.choice`, `Quot.sound`, `propext`

