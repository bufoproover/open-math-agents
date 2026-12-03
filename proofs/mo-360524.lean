import OMAStatements.S_mo_360524

namespace OMA.S_mo_360524

lemma lower_bound_of_mem (C : RationalCut) {a : ℚ} (ha : a ∈ C.val.1) :
    (a : ℝ) ≤ cutValue C := by
  obtain ⟨b, hb⟩ := C.property.2.1
  have hbb : BddAbove ((fun q : ℚ => (q : ℝ)) '' C.val.1) := by
    refine ⟨(b : ℝ), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    change (q : ℝ) ≤ (b : ℝ)
    exact_mod_cast (C.property.2.2.1 q hq b hb).le
  exact le_csSup hbb ⟨a, ha, rfl⟩

lemma upper_bound_of_mem (C : RationalCut) {b : ℚ} (hb : b ∈ C.val.2) :
    cutValue C ≤ (b : ℝ) := by
  apply csSup_le (C.property.1.image _)
  rintro _ ⟨q, hq, rfl⟩
  change (q : ℝ) ≤ (b : ℝ)
  exact_mod_cast (C.property.2.2.1 q hq b hb).le

lemma lower_option_near (C : RationalCut) {t : ℝ} (h : t < cutValue C) :
    ∃ a ∈ C.val.1, t < (a : ℝ) ∧ (a : ℝ) < cutValue C := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn h
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn ha'
  have har : a ∉ C.val.2 := fun H => (not_le_of_gt ha') (upper_bound_of_mem C H)
  have hbr : b ∉ C.val.2 := fun H => (not_le_of_gt hb') (upper_bound_of_mem C H)
  by_cases hal : a ∈ C.val.1
  · exact ⟨a, hal, ha, ha'⟩
  by_cases hbl : b ∈ C.val.1
  · exact ⟨b, hbl, ha.trans hb, hb'⟩
  have hab := C.property.2.2.2 a b (by simp [hal, har]) (by simp [hbl, hbr])
  exact (hb.ne (congrArg (fun q : ℚ => (q : ℝ)) hab)).elim

lemma upper_option_near (C : RationalCut) {t : ℝ} (h : cutValue C < t) :
    ∃ b ∈ C.val.2, cutValue C < (b : ℝ) ∧ (b : ℝ) < t := by
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn h
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hb
  have hal : a ∉ C.val.1 := fun H => (not_le_of_gt ha) (lower_bound_of_mem C H)
  have hbl : b ∉ C.val.1 := fun H => (not_le_of_gt hb) (lower_bound_of_mem C H)
  by_cases har : a ∈ C.val.2
  · exact ⟨a, har, ha, ha'.trans hb'⟩
  by_cases hbr : b ∈ C.val.2
  · exact ⟨b, hbr, hb, hb'⟩
  have hab := C.property.2.2.2 a b (by simp [hal, har]) (by simp [hbl, hbr])
  exact (ha'.ne (congrArg (fun q : ℚ => (q : ℝ)) hab)).elim

lemma small_mul (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ z : ℝ, |z| < d → |k * z| < ε := by
  have hk : 0 < |k| + 1 := by linarith [abs_nonneg k]
  let d := ε / (|k| + 1)
  have hd : 0 < d := div_pos hε hk
  refine ⟨d, hd, fun z hz => ?_⟩
  calc
    |k * z| = |k| * |z| := abs_mul k z
    _ ≤ |k| * d := mul_le_mul_of_nonneg_left hz.le (abs_nonneg k)
    _ < d * (|k| + 1) := by linarith [mul_comm |k| d]
    _ = ε := div_mul_cancel₀ _ hk.ne'

lemma near_both (C : RationalCut) (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∃ a ∈ C.val.1, |k * ((a : ℝ) - cutValue C)| < ε) ∧
    (∃ b ∈ C.val.2, |k * ((b : ℝ) - cutValue C)| < ε) := by
  obtain ⟨d, hd, H⟩ := small_mul k hε
  obtain ⟨a, ha, ha₁, ha₂⟩ := lower_option_near C (show cutValue C - d < cutValue C by linarith)
  obtain ⟨b, hb, hb₁, hb₂⟩ := upper_option_near C (show cutValue C < cutValue C + d by linarith)
  refine ⟨⟨a, ha, H _ (abs_lt.mpr ⟨?_, ?_⟩)⟩, ⟨b, hb, H _ (abs_lt.mpr ⟨?_, ?_⟩)⟩⟩ <;> linarith

lemma mul_bracket (k : ℝ) {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (k * a) (k * b) ≤ k * x ∧ k * x ≤ max (k * a) (k * b) := by
  rcases le_total 0 k with hk | hk
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha hk),
      (mul_le_mul_of_nonneg_left hb hk).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hb hk),
      (mul_le_mul_of_nonpos_left ha hk).trans (le_max_left _ _)⟩

lemma scale_lower_iff (C : RationalCut) (q r : ℚ) :
    r ∈ (scaleSections q C.val).1 ↔ (r : ℝ) < (q : ℝ) * cutValue C := by
  change (∃ a ∈ C.val.1, ∃ b ∈ C.val.2, r < min (q * a) (q * b)) ↔ _
  constructor
  · rintro ⟨a, ha, b, hb, hr⟩
    have H : (r : ℝ) < min ((q : ℝ) * a) ((q : ℝ) * b) := by
      rcases lt_min_iff.mp hr with ⟨h₁, h₂⟩
      exact lt_min (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    exact H.trans_le (mul_bracket (q : ℝ) (lower_bound_of_mem C ha) (upper_bound_of_mem C hb)).1
  · intro h
    obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := near_both C (q : ℝ) (sub_pos.mpr h)
    refine ⟨a, ha, b, hb, lt_min ?_ ?_⟩
    · have H : (r : ℝ) < (q : ℝ) * a := by linarith [(abs_lt.mp ha').1]
      exact_mod_cast H
    · have H : (r : ℝ) < (q : ℝ) * b := by linarith [(abs_lt.mp hb').1]
      exact_mod_cast H

lemma scale_upper_iff (C : RationalCut) (q r : ℚ) :
    r ∈ (scaleSections q C.val).2 ↔ (q : ℝ) * cutValue C < (r : ℝ) := by
  change (∃ a ∈ C.val.1, ∃ b ∈ C.val.2, max (q * a) (q * b) < r) ↔ _
  constructor
  · rintro ⟨a, ha, b, hb, hr⟩
    have H : max ((q : ℝ) * a) ((q : ℝ) * b) < (r : ℝ) := by
      rcases max_lt_iff.mp hr with ⟨h₁, h₂⟩
      exact max_lt (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    exact (mul_bracket (q : ℝ) (lower_bound_of_mem C ha) (upper_bound_of_mem C hb)).2.trans_lt H
  · intro h
    obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := near_both C (q : ℝ) (sub_pos.mpr h)
    refine ⟨a, ha, b, hb, max_lt ?_ ?_⟩
    · have H : (q : ℝ) * a < (r : ℝ) := by linarith [(abs_lt.mp ha').2]
      exact_mod_cast H
    · have H : (q : ℝ) * b < (r : ℝ) := by linarith [(abs_lt.mp hb').2]
      exact_mod_cast H

lemma real_lower_iff (x : ℝ) (r : ℚ) : r ∈ (realSections x).1 ↔ (r : ℝ) < x := by
  simp [realSections, LinearOrderedField.cutMap]

lemma option_lower_iff (X Y : RationalCut) (a b r : ℚ) :
    r ∈ (productOption X.val Y.val a b).1 ↔
      (r : ℝ) < (a : ℝ) * cutValue Y + (b : ℝ) * cutValue X - (a : ℝ) * b := by
  change (∃ u ∈ (scaleSections a Y.val).1, ∃ v ∈ (scaleSections b X.val).1,
    r < u + v - a * b) ↔ _
  simp only [scale_lower_iff]
  let x := (a : ℝ) * cutValue Y
  let y := (b : ℝ) * cutValue X
  let c := (a : ℝ) * b
  change (∃ u : ℚ, (u : ℝ) < x ∧ ∃ v : ℚ, (v : ℝ) < y ∧ r < u + v - a * b) ↔
    (r : ℝ) < x + y - c
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    have H : (r : ℝ) < (u : ℝ) + (v : ℝ) - c := by
      change (r : ℝ) < (u : ℝ) + (v : ℝ) - (a : ℝ) * b
      exact_mod_cast huv
    linarith
  · intro h
    let d := (x + y - c - (r : ℝ)) / 2
    have hd : 0 < d := by dsimp [d]; linarith
    obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (show x - d < x by linarith)
    obtain ⟨v, hv, hv'⟩ := exists_rat_btwn (show y - d < y by linarith)
    refine ⟨u, hu', v, hv', ?_⟩
    have H : (r : ℝ) < (u : ℝ) + (v : ℝ) - (a : ℝ) * b := by
      change (r : ℝ) < (u : ℝ) + (v : ℝ) - c
      dsimp only [d] at hu hv
      linarith
    exact_mod_cast H

lemma option_upper_iff (X Y : RationalCut) (a b r : ℚ) :
    r ∈ (productOption X.val Y.val a b).2 ↔
      (a : ℝ) * cutValue Y + (b : ℝ) * cutValue X - (a : ℝ) * b < (r : ℝ) := by
  change (∃ u ∈ (scaleSections a Y.val).2, ∃ v ∈ (scaleSections b X.val).2,
    u + v - a * b < r) ↔ _
  simp only [scale_upper_iff]
  let x := (a : ℝ) * cutValue Y
  let y := (b : ℝ) * cutValue X
  let c := (a : ℝ) * b
  change (∃ u : ℚ, x < (u : ℝ) ∧ ∃ v : ℚ, y < (v : ℝ) ∧ u + v - a * b < r) ↔
    x + y - c < (r : ℝ)
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    have H : (u : ℝ) + (v : ℝ) - c < (r : ℝ) := by
      change (u : ℝ) + (v : ℝ) - (a : ℝ) * b < (r : ℝ)
      exact_mod_cast huv
    linarith
  · intro h
    let d := ((r : ℝ) - (x + y - c)) / 2
    have hd : 0 < d := by dsimp [d]; linarith
    obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (show x < x + d by linarith)
    obtain ⟨v, hv, hv'⟩ := exists_rat_btwn (show y < y + d by linarith)
    refine ⟨u, hu, v, hv, ?_⟩
    have H : (u : ℝ) + (v : ℝ) - (a : ℝ) * b < (r : ℝ) := by
      change (u : ℝ) + (v : ℝ) - c < (r : ℝ)
      dsimp only [d] at hu' hv'
      linarith
    exact_mod_cast H

lemma option_offset (x y a b : ℝ) :
    (a * y + b * x - a * b) - x * y = (x - a) * (b - y) := by
  ring

end OMA.S_mo_360524

open OMA.S_mo_360524

theorem OMA.solution : type_of% @OMA.S_mo_360524.main := by
  intro X Y
  apply Prod.ext
  · apply Set.ext
    intro r
    rw [real_lower_iff]
    change ((∃ a ∈ X.val.1, ∃ b ∈ Y.val.1, r ∈ (productOption X.val Y.val a b).1) ∨
      (∃ a ∈ X.val.2, ∃ b ∈ Y.val.2, r ∈ (productOption X.val Y.val a b).1)) ↔ _
    simp only [option_lower_iff]
    constructor
    · rintro (⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩)
      · have H := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (lower_bound_of_mem X ha))
          (sub_nonpos.mpr (lower_bound_of_mem Y hb))
        rw [← option_offset] at H
        linarith
      · have H := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (upper_bound_of_mem X ha))
          (sub_nonneg.mpr (upper_bound_of_mem Y hb))
        rw [← option_offset] at H
        linarith
    · intro h
      obtain ⟨a, ha⟩ := X.property.1
      obtain ⟨⟨b, hb, hb'⟩, _⟩ := near_both Y (cutValue X - (a : ℝ)) (sub_pos.mpr h)
      rw [← option_offset] at hb'
      exact Or.inl ⟨a, ha, b, hb, by linarith [(abs_lt.mp hb').1]⟩
  · apply Set.ext
    intro r
    change ((∃ a ∈ X.val.1, ∃ b ∈ Y.val.2, r ∈ (productOption X.val Y.val a b).2) ∨
      (∃ a ∈ X.val.2, ∃ b ∈ Y.val.1, r ∈ (productOption X.val Y.val a b).2)) ↔
      cutValue X * cutValue Y < (r : ℝ)
    simp only [option_upper_iff]
    constructor
    · rintro (⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩)
      · have H := mul_nonneg (sub_nonneg.mpr (lower_bound_of_mem X ha))
          (sub_nonneg.mpr (upper_bound_of_mem Y hb))
        rw [← option_offset] at H
        linarith
      · have H := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (upper_bound_of_mem X ha))
          (sub_nonpos.mpr (lower_bound_of_mem Y hb))
        rw [← option_offset] at H
        linarith
    · intro h
      obtain ⟨a, ha⟩ := X.property.1
      obtain ⟨_, ⟨b, hb, hb'⟩⟩ := near_both Y (cutValue X - (a : ℝ)) (sub_pos.mpr h)
      rw [← option_offset] at hb'
      exact Or.inl ⟨a, ha, b, hb, by linarith [(abs_lt.mp hb').2]⟩
