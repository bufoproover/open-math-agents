import OMAStatements.S_mo_453830

namespace OMA.S_mo_453830

open FirstOrder Set

def clip (x : ℝ) : ℝ := max 0 (min 1 x)

abbrev fixedArity : Fin 1 → ℕ := fun _ => 1

def fixedOps (i : Fin 1) (x : Fin (fixedArity i) → ℝ) : ℝ := clip (x 0)

abbrev FixedLang := tupleLanguage fixedArity

abbrev FixedTerm := FixedLang.Term (Empty ⊕ Fin 1)

def fixedVar : FixedTerm := .var (Sum.inr 0)

def applyDistinguished (t : FixedTerm) : FixedTerm :=
  .func (Sum.inr (PLift.up rfl) : FixedLang.Functions 1) (fun _ => t)

def applyClip (t : FixedTerm) : FixedTerm :=
  .func (Sum.inl ⟨0, rfl⟩ : FixedLang.Functions 1) (fun _ => t)

def fixedMatrix : FixedLang.BoundedFormula Empty 1 :=
  (applyClip (applyDistinguished fixedVar)).bdEqual fixedVar

def fixedSentence : FixedLang.Sentence := fixedMatrix.ex

lemma fixedSentence_isForallExists : IsForallExists fixedSentence := by
  refine ⟨0, fixedSentence, ?_, rfl⟩
  exact .ex (Language.BoundedFormula.IsAtomic.equal _ _).isQF.isExistential

lemma fixedSentence_realize (g : ℝ → ℝ) :
    tupleRealize fixedOps g fixedSentence ↔ ∃ x : ℝ, clip (g x) = x := by
  let _ : FixedLang.Structure ℝ := tupleStructure fixedOps g
  change fixedMatrix.ex.Realize (default : Empty → ℝ) (default : Fin 0 → ℝ) ↔ _
  rw [Language.BoundedFormula.realize_ex]
  rfl

lemma fixedSentence_continuous (g : ℝ → ℝ) (hg : Continuous g) :
    tupleRealize fixedOps g fixedSentence := by
  apply (fixedSentence_realize g).2
  have hc : Continuous (fun x => clip (g x)) :=
    continuous_const.max (continuous_const.min hg)
  have h0 : 0 ≤ clip (g 0) := le_max_left _ _
  have h1 : clip (g 1) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  obtain ⟨x, _, hx⟩ := exists_mem_Icc_isFixedPt hc.continuousOn zero_le_one h0 h1
  exact ⟨x, hx⟩

lemma exists_dense_fibers : ∃ g : ℝ → ℝ, ∀ a b : ℝ, a < b → ∀ y : ℝ,
    ∃ x ∈ Ioo a b, g x = y := by
  obtain ⟨e⟩ := Complex.nonempty_linearEquiv_real
  let d : ℝ := e Complex.I
  have hd : d ≠ 0 := by
    intro h
    exact Complex.I_ne_zero (e.injective (h.trans e.map_zero.symm))
  refine ⟨fun x => (e.symm x).re, ?_⟩
  intro a b hab y
  let z : ℝ := e (y : ℂ)
  have hq : ∃ q : ℚ, z + (q : ℝ) * d ∈ Ioo a b := by
    rcases lt_or_gt_of_ne hd with hn | hp
    · have hlt : (b - z) / d < (a - z) / d := by
        apply (div_lt_iff_of_neg hn).2
        rw [div_mul_cancel₀ _ hd]
        linarith
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
      refine ⟨q, ?_⟩
      change a < z + (q : ℝ) * d ∧ z + (q : ℝ) * d < b
      constructor <;> linarith [(div_lt_iff_of_neg hn).1 hq₁, (lt_div_iff_of_neg hn).1 hq₂]
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (div_lt_div_of_pos_right (sub_lt_sub_right hab z) hp)
      refine ⟨q, ?_⟩
      change a < z + (q : ℝ) * d ∧ z + (q : ℝ) * d < b
      constructor <;> linarith [(div_lt_iff₀ hp).1 hq₁, (lt_div_iff₀ hp).1 hq₂]
  obtain ⟨q, hq⟩ := hq
  refine ⟨e ((y : ℂ) + q • Complex.I), ?_, by simp⟩
  rw [map_add, map_smul, Rat.smul_def]
  exact hq

lemma counterexample : ∃ f : ℝ → ℝ, HasIntermediateValueProperty f ∧
    ∀ x : ℝ, clip (f x) ≠ x := by
  classical
  obtain ⟨g, hg⟩ := exists_dense_fibers
  let f : ℝ → ℝ := fun x => if clip (g x) = x then (if x = 0 then 1 else 0) else g x
  refine ⟨f, ?_, ?_⟩
  · intro a b hab y _
    obtain ⟨m, ham, hmb⟩ := exists_between hab
    by_cases hmy : m ≤ clip y
    · obtain ⟨x, hx, hxy⟩ := hg a m ham y
      have hne : clip (g x) ≠ x := by
        rw [hxy]
        exact ne_of_gt (hx.2.trans_le hmy)
      exact ⟨x, ⟨hx.1, hx.2.trans hmb⟩, by simpa only [f, if_neg hne] using hxy⟩
    · obtain ⟨x, hx, hxy⟩ := hg m b hmb y
      have hne : clip (g x) ≠ x := by
        rw [hxy]
        exact ne_of_lt ((lt_of_not_ge hmy).trans hx.1)
      exact ⟨x, ⟨ham.trans hx.1, hx.2⟩, by simpa only [f, if_neg hne] using hxy⟩
  · intro x
    by_cases h : clip (g x) = x
    · by_cases hx : x = 0
      · dsimp only [f]
        rw [if_pos h, if_pos hx, hx]
        norm_num [clip]
      · simp only [f, if_pos h, if_neg hx]
        simpa [clip] using Ne.symm hx
    · simpa only [f, if_neg h] using h

end OMA.S_mo_453830

open OMA.S_mo_453830

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453830.main) := by
  intro h
  obtain ⟨f, hf, hfixed⟩ := counterexample
  have hc := (h.2 f).2 hf
  have hr := hc 1 fixedArity fixedOps (fun _ =>
    continuous_const.max (continuous_const.min (continuous_apply 0)))
    fixedSentence fixedSentence_isForallExists fixedSentence_continuous
  obtain ⟨x, hx⟩ := (fixedSentence_realize f).1 hr
  exact hfixed x hx
