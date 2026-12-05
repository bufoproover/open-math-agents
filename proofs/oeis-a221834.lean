import OMAStatements.S_oeis_a221834

open OMA.S_oeis_a221834

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221834.main) := by
  intro h
  have ha : a (8 + 1) = 111 := by decide
  have hf : frozenCount 8 = 110 := by decide
  have h8 := h 8 (by decide)
  rw [ha, hf] at h8
  exact (by decide : ¬ (111 : Nat) = 110) h8
