import OMAStatements.S_mo_485976

theorem OMA.solution : type_of% @OMA.S_mo_485976.main := by
  intro k G _ _ _ h
  guard_hyp h : (Nat.card G : k) ≠ 0
  guard_target = IsSemisimpleRing (MonoidAlgebra k G)
  letI : NeZero (Nat.card G : k) := ⟨h⟩
  infer_instance
