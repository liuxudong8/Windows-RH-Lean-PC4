import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
A healthy control on *real* mathematics: the statements below come from Mathlib
and are fully proved there. Running `lia.py` on them should report `trusted` —
no axiom holes, no placeholder definitions — while still listing the logic
axioms (`propext`, `Classical.choice`, …) that ordinary mathematics costs.
-/

/-- A prime is at least 2 (Mathlib, `Nat.Prime.two_le`). -/
theorem prime_two_le {p : ℕ} (h : p.Prime) : 2 ≤ p := h.two_le

/-- Euclid: primes are unbounded (Mathlib, `Nat.exists_infinite_primes`). -/
theorem primes_unbounded (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := Nat.exists_infinite_primes n
