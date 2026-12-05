import OMAStatements.S_mo_414360

lemma OMA.jacobsonAddOneUnit414360 {R : Type} [Ring R] {x : R}
    (hx : x ∈ Ideal.jacobson (⊥ : Ideal R)) : IsUnit (x + 1) := by
  obtain ⟨a, ha⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson x hx
  rw [Ideal.mem_bot, sub_eq_zero] at ha
  have hax : a - 1 = -(a * x) := by
    rw [mul_add, mul_one] at ha
    rw [← ha]
    abel
  have ha' : a - 1 ∈ Ideal.jacobson (⊥ : Ideal R) := by
    rw [hax]
    exact (Ideal.jacobson (⊥ : Ideal R)).neg_mem ((Ideal.jacobson (⊥ : Ideal R)).mul_mem_left a hx)
  obtain ⟨b, hb⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson a ha'
  rw [Ideal.mem_bot, sub_eq_zero] at hb
  have hba : b = x + 1 := by
    calc
      b = b * (a * (x + 1)) := by rw [ha, mul_one]
      _ = x + 1 := by rw [← mul_assoc, hb, one_mul]
  exact ⟨⟨x + 1, a, hba ▸ hb, ha⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_414360.main := by
  intro R _ _ hu
  have heq {x : R} (hx : IsUnit x) : x = 1 := by
    obtain ⟨u, rfl⟩ := hx
    exact congrArg Units.val (hu u)
  constructor
  · apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
    have hn : (-1 : R) = 1 := heq ⟨⟨-1, -1, by simp, by simp⟩, rfl⟩
    calc
      (2 : R) = -1 + 1 := by rw [hn, one_add_one_eq_two]
      _ = 0 := neg_add_cancel 1
  · apply le_antisymm _ bot_le
    intro x hx
    have hh := heq (OMA.jacobsonAddOneUnit414360 hx)
    rw [Ideal.mem_bot]
    exact add_right_cancel (hh.trans (zero_add (1 : R)).symm)
