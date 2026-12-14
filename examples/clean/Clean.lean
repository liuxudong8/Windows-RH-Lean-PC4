/-- A healthy control: every name here is a real structure, nothing is a
placeholder, and no axiom stands in for a proof. -/
def Height : Nat := 3
def Width : Nat := 4

theorem area_pos : 0 < Height * Width := by decide

theorem area_value : Height * Width = 12 := by decide
