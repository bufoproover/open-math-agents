import OMAStatements.S_oeis_a207384

open OMA.S_oeis_a207384 Finset

lemma oma_integer_step (n : ℕ) : integerTerm (n + 1) ≤ integerTerm n + 2 := by
  rw [integerTerm, integerTerm, ← Nat.primesLE_card_eq_primeCounting,
    ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ]
  split
  · have h := Finset.card_insert_le (s := n.primesLE) (a := n + 1)
    omega
  · omega

lemma oma_div_log_mono {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have h3 : 1 < Real.log 3 := by
    have h := Real.lt_log_one_add_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hl : 1 ≤ Real.log x :=
    h3.le.trans (Real.log_le_log (by norm_num) hx)
  apply (div_le_div_iff₀ (by linarith : 0 < Real.log x) (Real.log_pos (by linarith : 1 < y))).2
  calc
    x * Real.log y = x * (Real.log (y / x) + Real.log x) := by
      rw [Real.log_div hy0.ne' hx0.ne']
      ring
    _ ≤ x * (y / x - 1 + Real.log x) := by
      gcongr
      exact Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    _ = (y - x) + x * Real.log x := by
      field_simp
    _ ≤ (y - x) * Real.log x + x * Real.log x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hl)]
    _ = y * Real.log x := by ring

lemma oma_real_spacing {i j : ℕ} (hi : 1 ≤ i) (hij : i + 2 ≤ j) :
    realTerm i + 2 ≤ realTerm j := by
  have hc : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hij
  have ht : ((i : ℝ) + 1) / Real.log ((i : ℝ) + 1) ≤
      ((j : ℝ) + 1) / Real.log ((j : ℝ) + 1) := by
    rcases eq_or_lt_of_le hi with rfl | hi'
    · have hlog : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      have heq : (2 : ℝ) / Real.log 2 = 4 / Real.log 4 := by
        rw [hlog]
        have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
        field_simp <;> norm_num
      norm_num only [Nat.cast_one, one_add_one_eq_two]
      rw [heq]
      apply oma_div_log_mono (by norm_num)
      have hcir : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 3 ≤ j by omega)
      linarith only [hcir]
    · have hh : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi'
      exact oma_div_log_mono (by linarith) (by linarith)
  unfold realTerm
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a207384.main := by
  classical
  intro n hn
  let s := (Icc 1 (integerTerm (n + 1))).filter
    (fun k => (integerTerm n : ℝ) ≤ realTerm k ∧ realTerm k < integerTerm (n + 1))
  change 1 + s.card ∈ ({1, 2, 3} : Finset ℕ)
  have hs : s.card ≤ 2 := by
    by_cases h : s.Nonempty
    · let a := s.min' h
      have ha : a ∈ s := s.min'_mem h
      have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have ha2 := (Finset.mem_filter.mp ha).2.1
      have hbnd : (integerTerm (n + 1) : ℝ) ≤ (integerTerm n : ℝ) + 2 := by
        exact_mod_cast oma_integer_step n
      have hsub : s ⊆ Icc a (a + 1) := by
        intro b hb
        have hab : a ≤ b := s.min'_le b hb
        have hb2 := (Finset.mem_filter.mp hb).2.2
        refine Finset.mem_Icc.mpr ⟨hab, ?_⟩
        by_contra! hb'
        have hsp := oma_real_spacing ha1 (show a + 2 ≤ b by omega)
        linarith
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
