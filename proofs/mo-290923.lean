import OMAStatements.S_mo_290923

open Set

namespace OMA.Cone290923

abbrev X := lp (fun _ : ℕ => ℝ) 1
abbrev R := {c : ℝ // 0 ≤ c}

noncomputable def unit (i : ℕ) : X := lp.single 1 i (1 : ℝ)

lemma unit_nonneg (i j : ℕ) : 0 ≤ unit i j := by
  by_cases hij : j = i
  · subst j
    simp [unit]
  · rw [unit, lp.single_apply_ne _ _ _ hij]

noncomputable def tail : X :=
  ⟨fun i : ℕ => (1 / 2 : ℝ) ^ i, by
    apply memℓp_gen
    simp_rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
    exact summable_geometric_two⟩

lemma tail_pos (i : ℕ) : 0 < tail i := by
  change 0 < (1 / 2 : ℝ) ^ i
  positivity

noncomputable def bump (i : ℕ) : X := unit i + tail

lemma bump_pos (i j : ℕ) : 0 < bump i j :=
  add_pos_of_nonneg_of_pos (unit_nonneg i j) (tail_pos j)

lemma unit_span {x : X} (hx : x ∈ Submodule.span R (range unit)) :
    ∃ N : ℕ, ∀ i : ℕ, N < i → x i = 0 := by
  refine Submodule.span_induction (p := fun x _ => ∃ N : ℕ, ∀ i : ℕ, N < i → x i = 0)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩
    exact ⟨j, fun i hi => lp.single_apply_ne _ _ _ (ne_of_gt hi)⟩
  · exact ⟨0, fun _ _ => rfl⟩
  · rintro x y _ _ ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun i hi => ?_⟩
    change x i + y i = 0
    rw [hN i ((le_max_left N M).trans_lt hi), hM i ((le_max_right N M).trans_lt hi), add_zero]
  · rintro c x _ ⟨N, hN⟩
    refine ⟨N, fun i hi => ?_⟩
    change (c : ℝ) * x i = 0
    rw [hN i hi, mul_zero]

lemma bump_span {x : X} (hx : x ∈ Submodule.span R (range bump)) :
    x = 0 ∨ ∀ i : ℕ, 0 < x i := by
  refine Submodule.span_induction (p := fun x _ => x = 0 ∨ ∀ i : ℕ, 0 < x i) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩
    exact Or.inr (bump_pos j)
  · exact Or.inl rfl
  · intro x y _ _ h₁ h₂
    rcases h₁ with rfl | h₁
    · simpa using h₂
    rcases h₂ with rfl | h₂
    · simpa using (Or.inr h₁ : x = 0 ∨ ∀ i : ℕ, 0 < x i)
    exact Or.inr fun i => add_pos (h₁ i) (h₂ i)
  · intro c x _ hx
    rcases hx with rfl | hx
    · simp
    by_cases hc : c = 0
    · simp [hc]
    exact Or.inr fun i => mul_pos (lt_of_le_of_ne c.prop (fun h => hc (Subtype.ext h.symm))) (hx i)

lemma cone_inter : (Submodule.span R (range unit) : Set X) ∩
    Submodule.span R (range bump) = {0} := by
  ext x
  constructor
  · rintro ⟨ha, hb⟩
    rcases bump_span hb with rfl | hp
    · simp
    obtain ⟨N, hN⟩ := unit_span ha
    exact ((hp (N + 1)).ne' (hN (N + 1) (Nat.lt_succ_self N))).elim
  · intro hx
    obtain rfl : x = 0 := hx
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

lemma functional_sum (f : X →L[ℝ] ℝ) (x : X) :
    HasSum (fun i : ℕ => x i * f (unit i)) (f x) := by
  have h := (lp.hasSum_single (by simp : (1 : ENNReal) ≠ ⊤) x).map f f.continuous
  change HasSum (fun i => f (lp.single 1 i (x i))) (f x) at h
  have he (i : ℕ) : lp.single 1 i (x i) = (x i) • unit i := by
    rw [unit, ← lp.single_smul]
    simp [smul_eq_mul]
  simpa only [he, map_smul, smul_eq_mul] using h

lemma separator_zero (f : X →L[ℝ] ℝ) (ha : ∀ i : ℕ, 0 ≤ f (unit i))
    (hb : ∀ i : ℕ, f (bump i) ≤ 0) : f = 0 := by
  have ht : 0 ≤ f tail := by
    rw [← (functional_sum f tail).tsum_eq]
    exact tsum_nonneg fun i => mul_nonneg (tail_pos i).le (ha i)
  have hz (i : ℕ) : f (unit i) = 0 := by
    have hi := hb i
    rw [bump, map_add] at hi
    linarith [ha i]
  apply ContinuousLinearMap.ext
  intro x
  change f x = 0
  rw [← (functional_sum f x).tsum_eq]
  simp only [hz, mul_zero, tsum_zero]

end OMA.Cone290923

open OMA.Cone290923 in
theorem OMA.solution : type_of% @OMA.S_mo_290923.main := by
  intro h
  obtain ⟨f, hne, ha, hb⟩ := h unit bump unit_nonneg (fun i j => (bump_pos i j).le) cone_inter
  exact hne (separator_zero f (fun i => ha _ (Submodule.subset_span (mem_range_self i)))
    (fun i => hb _ (Submodule.subset_span (mem_range_self i))))
