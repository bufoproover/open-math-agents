import OMAStatements.S_mo_375255

open Set

namespace OMA.ThomaePlane

open OMA.S_mo_375255 (partA partB)

abbrev I := unitInterval
abbrev Q : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))
abbrev S := Q ∩ Set.Ioo (0 : ℝ) 1
abbrev sq := Set.prod I I

noncomputable def t (x : ℝ) : ℝ := by
  classical
  exact if h : x ∈ Q then 1 / ((Classical.choose h).den : ℝ) else 0

noncomputable def u (x : ℝ) : ℝ := by
  classical
  exact if x ∈ S then t x else 0

lemma ratValue (q : ℚ) : t (q : ℝ) = 1 / (q.den : ℝ) := by
  classical
  unfold t
  split
  next h =>
    have e : Classical.choose h = q := Rat.cast_injective (Classical.choose_spec h)
    rw [e]
  next h => exact (h ⟨q, rfl⟩).elim

lemma tzero {x : ℝ} (hx : x ∉ Q) : t x = 0 := by
  classical
  exact dif_neg hx

lemma tpos {x : ℝ} (h : x ∈ Q) : 0 < t x := by
  obtain ⟨q, rfl⟩ := h
  rw [ratValue]
  have hp : 0 < q.den := q.pos
  positivity

lemma tnonneg (x : ℝ) : 0 ≤ t x := by
  by_cases h : x ∈ Q
  · exact (tpos h).le
  · rw [tzero h]

lemma a_on {z : ℝ × ℝ} (hx : z.1 ∈ Q) (hy : z.2 ∈ Q) : partA z = t z.2 := by
  classical
  unfold partA t
  rw [dif_pos (show (∃ a : ℚ, (a : ℝ) = z.1) ∧ (∃ b : ℚ, (b : ℝ) = z.2) from ⟨hx, hy⟩), dif_pos hy]

lemma a_off {z : ℝ × ℝ} (h : ¬ (z.1 ∈ Q ∧ z.2 ∈ Q)) : partA z = 0 := by
  classical
  exact dif_neg h

lemma b_on {z : ℝ × ℝ} (hx : z.1 ∈ S) (hy : z.2 ∈ S) : partB z = u z.1 + u z.2 := by
  classical
  have h : z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 ∧
      (∃ a : ℚ, (a : ℝ) = z.1) ∧ (∃ b : ℚ, (b : ℝ) = z.2) :=
    ⟨hx.2, hy.2, hx.1, hy.1⟩
  unfold partB u t
  rw [dif_pos h, if_pos hx, if_pos hy, dif_pos hx.1, dif_pos hy.1]

lemma b_off {z : ℝ × ℝ} (h : ¬ (z.1 ∈ S ∧ z.2 ∈ S)) : partB z = 0 := by
  classical
  exact dif_neg (fun H => h ⟨⟨H.2.2.1, H.1⟩, ⟨H.2.2.2, H.2.1⟩⟩)

lemma u_nonneg (x : ℝ) : 0 ≤ u x := by
  classical
  unfold u
  split
  · exact tnonneg x
  · rfl

lemma u_pos {x : ℝ} (h : x ∈ S) : 0 < u x := by
  classical
  unfold u
  rw [if_pos h]
  exact tpos h.1

lemma tSmall {x ε : ℝ} (hx : x ∉ Q) (he : 0 < ε) :
    ∃ δ > 0, ∀ y : ℝ, dist y x < δ → t y < ε := by
  have hi : Irrational x := hx
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨ρ, hρ, hh⟩ := Metric.eventually_nhds_iff.mp
    (hi.eventually_forall_le_dist_cast_rat_of_den_le N)
  have hδ : 0 < ρ / 2 := by positivity
  have hdist : dist (ρ / 2) 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    linarith
  refine ⟨ρ / 2, hδ, fun y hy => ?_⟩
  by_cases hq : y ∈ Q
  · obtain ⟨q, rfl⟩ := hq
    have hlt : N < q.den := lt_of_not_ge (fun hn =>
      (not_le_of_gt (by rwa [dist_comm] at hy)) ((hh hdist) q hn))
    have hD : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    rw [ratValue, div_lt_iff₀ hD]
    have hn' : (N : ℝ) < q.den := by exact_mod_cast hlt
    have hh' := (div_lt_iff₀ he).mp (hN.trans hn')
    rwa [mul_comm] at hh'
  · rwa [tzero hq]

lemma endpointBound {q : ℚ} (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    t (q : ℝ) ≤ (q : ℝ) ∧ t (q : ℝ) ≤ 1 - (q : ℝ) := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hi := hq.1
  have hj := hq.2
  rw [ratValue]
  simp only [Rat.cast_def] at hi hj ⊢
  have hi' : (0 : ℝ) < q.num := by simpa using (lt_div_iff₀ hd).mp hi
  have hj' : (q.num : ℝ) < q.den := by simpa using (div_lt_iff₀ hd).mp hj
  have hi'' : (0 : ℤ) < q.num := by exact_mod_cast hi'
  have hj'' : q.num < (q.den : ℤ) := by exact_mod_cast hj'
  have h₁ : (1 : ℤ) ≤ q.num := by omega
  have h₂ : (1 : ℤ) ≤ (q.den : ℤ) - q.num := by omega
  have h₁' : (1 : ℝ) ≤ q.num := by exact_mod_cast h₁
  have h₂' : (1 : ℝ) ≤ (q.den : ℝ) - q.num := by exact_mod_cast h₂
  constructor
  · exact div_le_div_of_nonneg_right h₁' hd.le
  · rw [div_le_iff₀ hd]
    calc
      (1 : ℝ) ≤ (q.den : ℝ) - q.num := h₂'
      _ = (1 - (q.num : ℝ) / q.den) * q.den := by field_simp

lemma uSmall {x ε : ℝ} (hx : x ∈ I) (h : x ∉ S) (he : 0 < ε) :
    ∃ δ > 0, ∀ y : ℝ, dist y x < δ → u y < ε := by
  classical
  by_cases hq : x ∈ Q
  · have hi : x ∉ Ioo (0 : ℝ) 1 := fun hi => h ⟨hq, hi⟩
    have hends : x = 0 ∨ x = 1 := by
      by_cases h0 : x = 0
      · exact Or.inl h0
      · by_cases h1 : x = 1
        · exact Or.inr h1
        · exact (hi ⟨lt_of_le_of_ne hx.1 (fun e => h0 e.symm), lt_of_le_of_ne hx.2 h1⟩).elim
    refine ⟨ε, he, fun y hy => ?_⟩
    unfold u
    split
    next hs =>
      obtain ⟨q, rfl⟩ := hs.1
      have hb := endpointBound hs.2
      rcases hends with h0 | h1
      · rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg hs.2.1.le] at hy
        exact hb.1.trans_lt hy
      · rw [h1, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2.2.le), neg_sub] at hy
        exact hb.2.trans_lt hy
    next _ => exact he
  · obtain ⟨δ, hd, hh⟩ := tSmall hq he
    refine ⟨δ, hd, fun y hy => ?_⟩
    unfold u
    split
    · exact hh y hy
    · exact he

lemma nearI {P : ℝ → Prop} (hd : ∀ a b : ℝ, a < b → ∃ r, a < r ∧ r < b ∧ P r)
    {x δ : ℝ} (hx : x ∈ I) (hδ : 0 < δ) :
    ∃ r, r ∈ Ioo (0 : ℝ) 1 ∧ dist r x < δ ∧ P r := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hab : max 0 (x - δ) < min 1 (x + δ) := by
    apply max_lt <;> apply lt_min <;> linarith
  obtain ⟨r, hra, hrb, hr⟩ := hd _ _ hab
  refine ⟨r, ⟨(le_max_left _ _).trans_lt hra, hrb.trans_le (min_le_left _ _)⟩, ?_, hr⟩
  rw [Real.dist_eq, abs_lt]
  have ha := (le_max_right 0 (x - δ)).trans_lt hra
  have hb := hrb.trans_le (min_le_right 1 (x + δ))
  constructor <;> linarith

lemma nearRat {x δ : ℝ} (hx : x ∈ I) (hδ : 0 < δ) :
    ∃ r, r ∈ S ∧ dist r x < δ := by
  have hd (a b : ℝ) (hab : a < b) : ∃ r, a < r ∧ r < b ∧ r ∈ Q := by
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hab
    exact ⟨q, hq, hq', q, rfl⟩
  obtain ⟨r, hr, hd, hq⟩ := nearI hd hx hδ
  exact ⟨r, ⟨hq, hr⟩, hd⟩

lemma nearIrr {x δ : ℝ} (hx : x ∈ I) (hδ : 0 < δ) :
    ∃ r, r ∈ I ∧ dist r x < δ ∧ r ∉ Q := by
  have hd (a b : ℝ) (hab : a < b) : ∃ r, a < r ∧ r < b ∧ r ∉ Q := by
    obtain ⟨r, hr, h₁, h₂⟩ := exists_irrational_btwn hab
    exact ⟨r, h₁, h₂, hr⟩
  obtain ⟨r, hi, hh, hq⟩ := nearI hd hx hδ
  exact ⟨r, ⟨hi.1.le, hi.2.le⟩, hh, hq⟩

lemma s_in_I : S ⊆ I := fun _ h => ⟨h.2.1.le, h.2.2.le⟩

lemma closeProd {w z : ℝ × ℝ} {δ : ℝ} :
    dist w z < δ ↔ dist w.1 z.1 < δ ∧ dist w.2 z.2 < δ := by
  rw [Prod.dist_eq, max_lt_iff]

lemma contA {z : ℝ × ℝ} (hy : z.2 ∉ Q) : ContinuousWithinAt partA sq z := by
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  obtain ⟨δ, hd, hh⟩ := tSmall hy he
  refine ⟨δ, hd, fun w _ hw => ?_⟩
  rw [a_off (fun h => hy h.2)]
  by_cases h : w.1 ∈ Q ∧ w.2 ∈ Q
  · rw [a_on h.1 h.2, Real.dist_eq, sub_zero, abs_of_nonneg (tnonneg _)]
    exact hh w.2 (closeProd.mp hw).2
  · rwa [a_off h, dist_self]

lemma contB {z : ℝ × ℝ} (hz : z ∈ sq) (hx : z.1 ∉ S) (hy : z.2 ∉ S) :
    ContinuousWithinAt partB sq z := by
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  have he' : 0 < ε / 2 := by positivity
  obtain ⟨δx, hδx, h₁⟩ := uSmall hz.1 hx he'
  obtain ⟨δy, hδy, h₂⟩ := uSmall hz.2 hy he'
  refine ⟨min δx δy, lt_min hδx hδy, fun w _ hw => ?_⟩
  rw [b_off (fun h => hx h.1)]
  by_cases h : w.1 ∈ S ∧ w.2 ∈ S
  · rw [b_on h.1 h.2, Real.dist_eq, sub_zero,
      abs_of_nonneg (add_nonneg (u_nonneg _) (u_nonneg _))]
    have H₁ := h₁ w.1 ((closeProd.mp hw).1.trans_le (min_le_left _ _))
    have H₂ := h₂ w.2 ((closeProd.mp hw).2.trans_le (min_le_right _ _))
    linarith
  · rwa [b_off h, dist_self]

lemma discontinuous {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {c : ℝ} (hc : 0 < c)
    (hzero : ∀ δ > 0, ∃ w ∈ sq, dist w z < δ ∧ f w = 0)
    (hlarge : ∀ δ > 0, ∃ w ∈ sq, dist w z < δ ∧ c ≤ f w) :
    ¬ ContinuousWithinAt f sq z := by
  intro H
  obtain ⟨δ, hd, hh⟩ := Metric.continuousWithinAt_iff.mp H (c / 2) (by positivity)
  obtain ⟨w, hwm, hwd, hw⟩ := hzero δ hd
  obtain ⟨v, hvm, hvd, hv⟩ := hlarge δ hd
  have hw' := hh hwm hwd
  have hv' := hh hvm hvd
  rw [hw, Real.dist_eq, abs_lt] at hw'
  rw [Real.dist_eq, abs_lt] at hv'
  linarith [hw'.1, hv'.2]

lemma notContA {z : ℝ × ℝ} (hz : z ∈ sq) (hy : z.2 ∈ Q) : ¬ ContinuousWithinAt partA sq z := by
  apply discontinuous (tpos hy)
  · intro δ hδ
    obtain ⟨r, hr, hd, hq⟩ := nearIrr hz.1 hδ
    refine ⟨(r, z.2), ⟨hr, hz.2⟩, closeProd.mpr ⟨hd, ?_⟩, a_off (fun h => hq h.1)⟩
    simpa only [dist_self] using hδ
  · intro δ hδ
    obtain ⟨r, hr, hd⟩ := nearRat hz.1 hδ
    refine ⟨(r, z.2), ⟨s_in_I hr, hz.2⟩, closeProd.mpr ⟨hd, ?_⟩, (a_on (z := (r, z.2)) hr.1 hy).ge⟩
    simpa only [dist_self] using hδ

lemma notContB {z : ℝ × ℝ} (hz : z ∈ sq) (h : z.1 ∈ S ∨ z.2 ∈ S) : ¬ ContinuousWithinAt partB sq z := by
  have hzero : ∀ δ > 0, ∃ w ∈ sq, dist w z < δ ∧ partB w = 0 := by
    intro δ hδ
    obtain ⟨r, hr, hd, hq⟩ := nearIrr hz.1 hδ
    refine ⟨(r, z.2), ⟨hr, hz.2⟩, closeProd.mpr ⟨hd, ?_⟩, b_off (fun h => hq h.1.1)⟩
    simpa only [dist_self] using hδ
  rcases h with hx | hy
  · refine discontinuous (u_pos hx) hzero ?_
    intro δ hδ
    obtain ⟨r, hr, hd⟩ := nearRat hz.2 hδ
    refine ⟨(z.1, r), ⟨hz.1, s_in_I hr⟩, closeProd.mpr ⟨?_, hd⟩, ?_⟩
    · simpa only [dist_self] using hδ
    · rw [b_on (z := (z.1, r)) hx hr]
      exact le_add_of_nonneg_right (u_nonneg r)
  · refine discontinuous (u_pos hy) hzero ?_
    intro δ hδ
    obtain ⟨r, hr, hd⟩ := nearRat hz.1 hδ
    refine ⟨(r, z.2), ⟨s_in_I hr, hz.2⟩, closeProd.mpr ⟨hd, ?_⟩, ?_⟩
    · simpa only [dist_self] using hδ
    · rw [b_on (z := (r, z.2)) hr hy]
      exact le_add_of_nonneg_left (u_nonneg r)

end OMA.ThomaePlane

open OMA.ThomaePlane

theorem OMA.solution : type_of% @OMA.S_mo_375255.main := by
  constructor
  · ext z
    change (z ∈ sq ∧ ¬ ContinuousWithinAt OMA.S_mo_375255.partA sq z) ↔
      z.1 ∈ I ∧ (z.2 ∈ Q ∧ z.2 ∈ I)
    constructor
    · intro ⟨hz, hc⟩
      exact ⟨hz.1, Classical.not_not.mp (fun h => hc (contA h)), hz.2⟩
    · intro ⟨hx, hq, hy⟩
      exact ⟨⟨hx, hy⟩, notContA ⟨hx, hy⟩ hq⟩
  · ext z
    change (z ∈ sq ∧ ¬ ContinuousWithinAt OMA.S_mo_375255.partB sq z) ↔
      (z.1 ∈ S ∧ z.2 ∈ I) ∨ (z.1 ∈ I ∧ z.2 ∈ S)
    constructor
    · intro ⟨hz, hc⟩
      by_cases hx : z.1 ∈ S
      · exact Or.inl ⟨hx, hz.2⟩
      · exact Or.inr ⟨hz.1, Classical.not_not.mp (fun hy => hc (contB hz hx hy))⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨⟨s_in_I hx, hy⟩, notContB ⟨s_in_I hx, hy⟩ (Or.inl hx)⟩
      · exact ⟨⟨hx, s_in_I hy⟩, notContB ⟨hx, s_in_I hy⟩ (Or.inr hy)⟩