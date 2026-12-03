import OMAStatements.S_mo_297474

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_297474

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma finiteIntervalMeasure (l r : ℝ) :
    IsFiniteMeasure (Measure.comap (Subtype.val : Ioo l r → ℝ) volume) := by
  constructor
  rw [comap_subtype_coe_apply measurableSet_Ioo, image_univ, Subtype.range_coe]
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

lemma expFinite {f : α → ℝ} (hf : AEMeasurable f μ) {b : ℝ} {p : ℝ≥0∞}
    (hp : p ≠ 0) (ht : p ≠ ⊤) :
    MemLp (fun x => Real.exp (b * f x)) p μ ↔
      (∫⁻ x, ENNReal.ofReal (Real.exp ((p.toReal * b) * f x)) ∂μ) < ⊤ := by
  have he : AEMeasurable (fun x => Real.exp (b * f x)) μ :=
    Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hf)
  have heq (x : α) : ‖Real.exp (b * f x)‖ₑ ^ p.toReal =
      ENNReal.ofReal (Real.exp ((p.toReal * b) * f x)) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg,
      ← Real.exp_mul]
    congr 2
    ring
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp ht]
  simp only [heq, he.aestronglyMeasurable, true_and]

lemma topBound {f : α → ℝ} (h : MemLp f ⊤ μ) :
    ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  have ht : eLpNormEssSup f μ ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top] using h.eLpNorm_ne_top
  refine ⟨(eLpNormEssSup f μ).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  simpa [← ofReal_norm] using ENNReal.toReal_mono ht hx

lemma expTop {f : α → ℝ} (hf : AEMeasurable f μ) (b : ℝ) :
    MemLp (fun x => Real.exp (b * f x)) ⊤ μ ↔
      ∃ C : ℝ, ∀ᵐ x ∂μ, b * f x ≤ C := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := topBound h
    refine ⟨Real.log (max 1 C), ?_⟩
    filter_upwards [hC] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hx
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact hx.trans (le_max_right _ _)
  · rintro ⟨C, hC⟩
    have he : AEMeasurable (fun x => Real.exp (b * f x)) μ :=
      Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hf)
    apply memLp_top_of_bound he.aestronglyMeasurable (Real.exp C)
    filter_upwards [hC] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hx

lemma expTopPos {f : α → ℝ} (hf : AEMeasurable f μ) {b : ℝ} (hb : 0 < b) :
    MemLp (fun x => Real.exp (b * f x)) ⊤ μ ↔ ∃ C : ℝ, ∀ᵐ x ∂μ, f x ≤ C := by
  rw [expTop hf]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / b, ?_⟩
    filter_upwards [hC] with x hx
    exact (le_div_iff₀ hb).2 (by simpa [mul_comm] using hx)
  · rintro ⟨C, hC⟩
    exact ⟨b * C, hC.mono fun x hx => mul_le_mul_of_nonneg_left hx hb.le⟩

lemma expTopNeg {f : α → ℝ} (hf : AEMeasurable f μ) {b : ℝ} (hb : b < 0) :
    MemLp (fun x => Real.exp (b * f x)) ⊤ μ ↔ ∃ C : ℝ, ∀ᵐ x ∂μ, C ≤ f x := by
  rw [expTop hf]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / b, ?_⟩
    filter_upwards [hC] with x hx
    exact (div_le_iff_of_neg' hb).2 hx
  · rintro ⟨C, hC⟩
    exact ⟨b * C, hC.mono fun x hx => mul_le_mul_of_nonpos_left hx hb.le⟩

lemma allBasesTop {f : α → ℝ} :
    (∀ m : ℝ, 0 < m → Sm μ ⊤ m f) ↔ MemLp f ⊤ μ := by
  constructor
  · intro hall
    have hf := (hall 1 zero_lt_one).1
    have hu := (hall (Real.exp 1) (Real.exp_pos _)).2
    have hl := (hall (Real.exp (-1)) (Real.exp_pos _)).2
    rw [Real.log_exp] at hu hl
    obtain ⟨C, hC⟩ := (expTop hf 1).mp hu
    obtain ⟨D, hD⟩ := (expTop hf (-1)).mp hl
    apply memLp_top_of_bound hf.aestronglyMeasurable (max C D)
    filter_upwards [hC, hD] with x hx hy
    rw [Real.norm_eq_abs, abs_le]
    rw [one_mul] at hx
    rw [neg_one_mul] at hy
    exact ⟨neg_le.mp (hy.trans (le_max_right _ _)), hx.trans (le_max_left _ _)⟩
  · intro h m hm
    have hf := h.1.aemeasurable
    refine ⟨hf, (expTop hf _).mpr ?_⟩
    obtain ⟨C, hC⟩ := topBound h
    refine ⟨|Real.log m| * C, ?_⟩
    filter_upwards [hC] with x hx
    rw [Real.norm_eq_abs] at hx
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))

lemma tailIdentity {g : α → ℝ} (hg : AEMeasurable g μ) (hn : ∀ x, 0 ≤ g x)
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (a * t)) * μ {x | t < g x}) =
    ENNReal.ofReal a⁻¹ * (∫⁻ x, ENNReal.ofReal (Real.exp (a * g x) - 1) ∂μ) := by
  have hc : Continuous (fun t : ℝ => Real.exp (a * t)) := by fun_prop
  have hl := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall hn : 0 ≤ᵐ[μ] g) hg
    (fun t _ => hc.intervalIntegrable 0 t)
    (Filter.Eventually.of_forall fun t => (Real.exp_pos (a * t)).le)
  have hi (y : ℝ) : (∫ t in (0 : ℝ)..y, Real.exp (a * t)) =
      a⁻¹ * (Real.exp (a * y) - 1) := by
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => a⁻¹ * Real.exp (a * s))
        (Real.exp (a * t)) t := by
      have hin : HasDerivAt (fun s : ℝ => a * s) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have hcoef : a⁻¹ * (Real.exp (a * t) * a) = Real.exp (a * t) := by
        field_simp
      simpa only [hcoef] using hin.exp.const_mul a⁻¹
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable 0 y)]
    simp [mul_sub]
  have hm : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (a * g x) - 1)) μ := by
    exact (ENNReal.measurable_ofReal.comp (hc.sub continuous_const).measurable).comp_aemeasurable hg
  rw [← lintegral_const_mul'' _ hm]
  calc
    _ = (∫⁻ t in Ioi (0 : ℝ), μ {x | t < g x} * ENNReal.ofReal (Real.exp (a * t))) := by
      apply lintegral_congr
      intro t
      exact mul_comm _ _
    _ = _ := by
      rw [← hl]
      apply lintegral_congr
      intro x
      rw [hi, ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]

variable [IsFiniteMeasure μ]

lemma finiteAddOne {u : α → ℝ≥0∞}
    (hf : (∫⁻ x, u x ∂μ) < ⊤) : (∫⁻ x, u x + 1 ∂μ) < ⊤ := by
  rw [lintegral_add_right u measurable_const, lintegral_const, one_mul]
  exact ENNReal.add_lt_top.mpr ⟨hf, measure_lt_top μ univ⟩

lemma signedTailFinite {f : α → ℝ} (hf : AEMeasurable f μ) {p : ℝ≥0∞}
    (hp : p ≠ 0) (ht : p ≠ ⊤) {m : ℝ} (hm : 0 < m) (hm1 : m ≠ 1) :
    MemLp (fun x => Real.exp (Real.log m * f x)) p μ ↔ signedTailIntegral μ p m f < ⊤ := by
  let b := Real.log m
  let a := p.toReal * |b|
  let g : α → ℝ := fun x => max 0 (Real.sign b * f x)
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp ht
  have hb : b ≠ 0 := by
    rcases lt_or_gt_of_ne hm1 with h | h
    · exact (Real.log_neg hm h).ne
    · exact (Real.log_pos h).ne'
  have ha : 0 < a := mul_pos hp' (abs_pos.mpr hb)
  have hs : |b| * Real.sign b = b := by
    rcases lt_or_gt_of_ne hb with h | h
    · simp [abs_of_neg h, Real.sign_of_neg h]
    · simp [abs_of_pos h, Real.sign_of_pos h]
  have hag (x : α) : a * g x = max 0 ((p.toReal * b) * f x) := by
    dsimp [g]
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero, ← mul_assoc]
    congr 2
    dsimp [a]
    rw [mul_assoc, hs]
  have hg : AEMeasurable g μ := aemeasurable_const.max (aemeasurable_const.mul hf)
  have htail := tailIdentity hg (fun x => le_max_left _ _) ha
  change _ ↔ (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (a * t)) * μ {x | t < g x}) < ⊤
  rw [htail, expFinite hf hp ht]
  have hc : ENNReal.ofReal a⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr ha)).ne'
  rw [ENNReal.mul_lt_top_iff]
  simp only [ENNReal.ofReal_lt_top, true_and, hc, false_or]
  constructor
  · intro h
    left
    refine (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal ?_)).trans_lt h
    rw [hag]
    by_cases h' : 0 ≤ (p.toReal * b) * f x
    · rw [max_eq_right h']; linarith
    · rw [max_eq_left (le_of_not_ge h'), Real.exp_zero, sub_self]
      exact (Real.exp_pos _).le
  · intro h
    have h' : (∫⁻ x, ENNReal.ofReal (Real.exp (a * g x) - 1) ∂μ) < ⊤ := by
      rcases h with h | h
      · exact h
      · simp [h]
    refine (lintegral_mono (fun x => ?_)).trans_lt (finiteAddOne h')
    have he : 1 ≤ Real.exp (a * g x) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg ha.le (le_max_left _ _))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr he) zero_le_one,
      sub_add_cancel]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    rw [hag]
    exact le_max_right _ _

lemma singleBase {f : α → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) {m : ℝ} (hm : 0 < m) :
    Sm μ p m f ↔ AEMeasurable f μ ∧
      (m = 1 ∨ (p ≠ ⊤ ∧ m ≠ 1 ∧ signedTailIntegral μ p m f < ⊤) ∨
        (p = ⊤ ∧ 1 < m ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, f x ≤ C)) ∨
        (p = ⊤ ∧ m < 1 ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, C ≤ f x))) := by
  by_cases h1 : m = 1
  · subst m
    simp [Sm, memLp_const]
  by_cases ht : p = ⊤
  · subst p
    rcases lt_or_gt_of_ne h1 with h | h
    · simp [Sm, h1, h, not_lt_of_ge h.le]
      exact fun hf => expTopNeg hf (Real.log_neg hm h)
    · simp [Sm, h1, h, not_lt_of_ge h.le]
      exact fun hf => expTopPos hf (Real.log_pos h)
  · simp [Sm, h1, ht]
    exact fun hf => signedTailFinite hf hp ht hm h1

lemma allBasesFinite {f : α → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) (ht : p ≠ ⊤) :
    (∀ m : ℝ, 0 < m → Sm μ p m f) ↔
      (AEMeasurable f μ ∧ ∀ c : ℝ, 0 < c →
        (∫⁻ x, ENNReal.ofReal (Real.exp (c * |f x|) - 1) ∂μ) < ⊤) := by
  constructor
  · intro hall
    have hf := (hall 1 zero_lt_one).1
    refine ⟨hf, fun c _ => ?_⟩
    have haux (b : ℝ) : (∫⁻ x, ENNReal.ofReal (Real.exp (b * f x)) ∂μ) < ⊤ := by
      have h := (hall (Real.exp (b / p.toReal)) (Real.exp_pos _)).2
      rw [Real.log_exp] at h
      have hz : p.toReal * (b / p.toReal) = b := by
        field_simp [ne_of_gt (ENNReal.toReal_pos hp ht)]
      simpa only [hz] using (expFinite hf hp ht).mp h
    have hme : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (c * f x))) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hf))
    have hsum : (∫⁻ x, ENNReal.ofReal (Real.exp (c * f x)) +
        ENNReal.ofReal (Real.exp (-c * f x)) ∂μ) < ⊤ := by
      rw [lintegral_add_left' hme]
      exact ENNReal.add_lt_top.mpr ⟨haux c, haux (-c)⟩
    refine (lintegral_mono (fun x => ?_)).trans_lt hsum
    have hle (v : ℝ) : ENNReal.ofReal (v - 1) ≤ ENNReal.ofReal v :=
      ENNReal.ofReal_le_ofReal (by linarith)
    by_cases hx : 0 ≤ f x
    · rw [abs_of_nonneg hx]
      exact (hle _).trans (le_add_of_nonneg_right zero_le)
    · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, ← neg_mul]
      exact (hle _).trans (le_add_of_nonneg_left zero_le)
  · rintro ⟨hf, h⟩ m hm
    refine ⟨hf, (expFinite hf hp ht).mpr ?_⟩
    let b := p.toReal * Real.log m
    let c := |b| + 1
    have hc : 0 < c := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    refine (lintegral_mono (fun x => ?_)).trans_lt (finiteAddOne (h c hc))
    have he : 1 ≤ Real.exp (c * |f x|) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg hc.le (abs_nonneg _))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr he) zero_le_one,
      sub_add_cancel]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    change b * f x ≤ c * |f x|
    calc
      b * f x ≤ |b * f x| := le_abs_self _
      _ = |b| * |f x| := abs_mul _ _
      _ ≤ c * |f x| := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)

end OMA.S_mo_297474

open OMA.S_mo_297474

theorem OMA.solution : type_of% @OMA.S_mo_297474.main := by
  intro l r hl p hp
  dsimp only
  intro f
  letI : IsFiniteMeasure (Measure.comap (Subtype.val : Ioo l r → ℝ) volume) :=
    finiteIntervalMeasure l r
  refine ⟨fun m hm => singleBase hp.ne' hm, fun ht => allBasesFinite hp.ne' ht, ?_⟩
  intro ht
  subst p
  exact allBasesTop
