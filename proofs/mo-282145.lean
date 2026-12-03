import OMAStatements.S_mo_282145

open OMA.S_mo_282145 MeasureTheory Filter

lemma billiard_first (U : ℝ) : firstFlight 1 2 1 0 1 1 0 U = (0, (0, 1), (1, 0)) := by
  norm_num [firstFlight]

lemma billiard_end : flightEnd 1 2 0 1 1 0 = none := by
  norm_num [flightEnd]

lemma billiard_flights (U : ℕ → ℝ) (n : ℕ) :
    flights 1 2 1 (0, 1) (1, 0) U (n + 1) = none := by
  induction n with
  | zero => simp [flights, billiard_first, billiard_end]
  | succ n ih => rw [flights, ih]

lemma billiard_weight (n : ℕ) :
    flightWeight 1 2 1 (n + 1 : ℝ) (0, (0, 1), (1, 0)) = n + 1 := by
  classical
  have h : (0 : ℝ) < n + 1 := by positivity
  simp only [flightWeight, billiard_end, one_ne_zero, not_le.mpr h, or_self, if_false,
    sub_zero, div_one, mul_one, zero_add, min_eq_left h.le, max_eq_right h.le,
    abs_one]
  have hfloor : ⌊(n : ℝ) + 1⌋ = (n : ℤ) + 1 := by
    simpa only [Nat.cast_succ, Int.natCast_succ] using (Int.floor_natCast (R := ℝ) (n + 1))
  rw [hfloor, Int.ceil_zero]
  simp only [one_mul, mul_zero, add_zero, zero_lt_one, one_lt_two, and_true]
  let s := (Finset.Icc (0 : ℤ) ((n : ℤ) + 1)).sup (fun k : ℤ => ({(k : ℝ)} : Finset ℝ))
  change ((s.filter (fun r : ℝ => 0 < r)).card : ℝ) = _
  have hf : s.filter (fun r : ℝ => 0 < r) =
      (Finset.Icc (1 : ℤ) ((n : ℤ) + 1)).image (fun k : ℤ => (k : ℝ)) := by
    ext r
    simp only [s, Finset.mem_filter, Finset.mem_sup, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨k, ⟨_, hk⟩, rfl⟩, hp⟩
      have := Int.cast_pos.mp hp
      exact ⟨k, ⟨by omega, hk⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hn⟩, rfl⟩
      exact ⟨⟨k, ⟨by omega, hn⟩, rfl⟩, Int.cast_pos.mpr (by omega)⟩
  rw [hf, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
  have he : (n : ℤ) + 1 + 1 - 1 = ((n + 1 : ℕ) : ℤ) := by omega
  rw [he, Int.toNat_natCast, Nat.cast_succ]

lemma billiard_count (n : ℕ) (U : ℕ → ℝ) :
    weightedCount 1 2 1 (n + 1 : ℝ) (0, 1) (1, 0) U = n + 1 := by
  unfold weightedCount
  rw [tsum_eq_single 0]
  · simpa only [flights, billiard_first] using billiard_weight n
  · intro k hk
    cases k with
    | zero => exact (hk rfl).elim
    | succ j => simp [billiard_flights U j]

instance : IsProbabilityMeasure drawLaw := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    norm_num [Real.volume_Icc]⟩
  unfold drawLaw
  infer_instance

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282145.main) := by
  intro H
  have h := H 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    (0, 1) (1, 0) (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun x => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact ⟨n, fun m hm => hn.trans ((Nat.cast_le.mpr hm).trans (by linarith : (m : ℝ) ≤ m + 1))⟩
  have hh := h.comp ht
  have he (n : ℕ) :
      (∫ U, weightedCount 1 2 1 (n + 1 : ℝ) (0, 1) (1, 0) U ∂drawLaw) / (n + 1 : ℝ) = 1 := by
    simp only [billiard_count, integral_const, probReal_univ, one_smul]
    apply div_self
    positivity
  simp only [Function.comp_def, he] at hh
  have heq := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))) hh
  norm_num at heq
