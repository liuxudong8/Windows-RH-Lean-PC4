/-
A reproduction of a real incident: a definition that is supposed to be a
normalisation factor is silently `0`, an axiom asserts a lower bound on it, and
the kernel happily accepts the resulting `False`.

Nothing here is a Lean bug. Every step is legal. That is the point: the kernel
checks proofs, not the intent behind a definition.
-/

/-- Meant to be a normalisation constant. It is zero. -/
def OmegaReg : Nat := 0

/-- Meant to be a regulator. It is a plain integer. -/
def Reg389 : Nat := 759291598

/-- The lower bound we "know" holds. With `OmegaReg = 0` the right side is 0. -/
axiom omega_reg_min_bound : 759291598 ≤ OmegaReg * Reg389

/-- Reads like a theorem. Its type is `False`. The kernel accepts it. -/
theorem main_result : False := by
  have h : 759291598 ≤ 0 := by simpa [OmegaReg, Reg389] using omega_reg_min_bound
  omega
