import OMAStatements.S_mo_486041

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal

namespace OMA.S_mo_486041

instance : MeasurableSpace W := borel W
instance : BorelSpace W := ⟨rfl⟩

lemma pathCont (B : W) (a : ℝ) : Continuous (fun t : NNReal => coordinate t B + a) :=
  (B.continuous.comp continuous_subtype_val).add continuous_const

lemma coordCont (t : NNReal) : Continuous (coordinate t) :=
  continuous_id.eval_const (t : ℝ)

noncomputable def timeSeq (t : NNReal) : ℕ → Icc (0 : NNReal) t :=
  letI : Nonempty (Icc (0 : NNReal) t) := ⟨⟨0, le_rfl, bot_le⟩⟩
  denseSeq _

lemma timeSeq_dense (t : NNReal) : DenseRange (timeSeq t) := by
  letI : Nonempty (Icc (0 : NNReal) t) := ⟨⟨0, le_rfl, bot_le⟩⟩
  exact denseRange_denseSeq _

noncomputable def seqSup (f : ℕ → ℝ) : EReal := ⨆ n, (f n : EReal)

lemma seqSup_eq {X : Type*} [TopologicalSpace X] {d : ℕ → X} (hd : DenseRange d)
    {f : X → ℝ} (hf : Continuous f) {x : X} {c : ℝ}
    (hx : f x = c) (hc : ∀ y, f y ≤ c) : seqSup (f ∘ d) = (c : EReal) := by
  apply le_antisymm
  · exact iSup_le fun n => EReal.coe_le_coe_iff.mpr (hc (d n))
  · have hcl : IsClosed {y | (f y : EReal) ≤ seqSup (f ∘ d)} :=
      isClosed_le (continuous_coe_real_ereal.comp hf) continuous_const
    have hm := closure_minimal (show range d ⊆ {y | (f y : EReal) ≤ seqSup (f ∘ d)} by
      rintro _ ⟨n, rfl⟩
      exact le_iSup (fun k => (f (d k) : EReal)) n) hcl (hd x)
    simpa only [mem_ofPred_eq, hx] using hm

lemma meas_seqSup {X : Type*} [MeasurableSpace X] {f : ℕ → X → ℝ}
    (hf : ∀ n, Measurable (f n)) : Measurable (fun x => seqSup (fun n => f n x)) :=
  Measurable.iSup fun n => (hf n).coe_real_ereal

lemma exit_le_cap (T R a : ℝ) (B : W) : exitTime T R a B ≤ Real.toNNReal T :=
  hittingBtwn_le B

lemma exit_le_iff (T R a : ℝ) (B : W) {t : NNReal} (ht : t < Real.toNNReal T) :
    exitTime T R a B ≤ t ↔ ∃ s ≤ t, |coordinate s B + a| = R := by
  constructor
  · intro h
    classical
    let S := Icc (0 : NNReal) (Real.toNNReal T) ∩ {s | |coordinate s B + a| = R}
    have he : exitTime T R a B = if S.Nonempty then sInf S else Real.toNNReal T := by
      unfold exitTime
      rw [hittingBtwn_def]
      rfl
    split at he
    next hs =>
      have hc : IsCompact S := isCompact_Icc.inter_right
        (isClosed_eq (pathCont B a).abs continuous_const)
      have hm := hc.sInf_mem hs
      rw [← he] at hm
      exact ⟨_, h, hm.2⟩
    next hs => exact False.elim ((not_le_of_gt ht) (he ▸ h))
  · rintro ⟨s, hs, h⟩
    have h' : exitTime T R a B ≤ s :=
      hittingBtwn_le_of_mem bot_le (hs.trans ht.le) (show _ ∈ {y : ℝ | |y| = R} from h)
    exact h'.trans hs

lemma stopExit (T R a : ℝ) : IsStoppingTime coordinateFiltration
    (fun B => (exitTime T R a B : WithTop NNReal)) := by
  intro t
  simp only [WithTop.coe_le_coe]
  by_cases ht : t < Real.toNNReal T
  · let f (B : W) (s : Icc (0 : NNReal) t) : ℝ := -|(|coordinate s B + a|) - R|
    let d := timeSeq t
    have he : {B : W | exitTime T R a B ≤ t} =
        {B : W | seqSup (f B ∘ d) = 0} := by
      ext B
      change (exitTime T R a B ≤ t) ↔ _ = (0 : EReal)
      rw [exit_le_iff T R a B ht]
      have hf : Continuous (f B) := ((((pathCont B a).comp continuous_subtype_val).abs.sub continuous_const).abs).neg
      constructor
      · rintro ⟨s, hs, h⟩
        exact seqSup_eq (timeSeq_dense t) hf (x := ⟨s, bot_le, hs⟩)
          (by simp [f, h]) (fun y => neg_nonpos.mpr (abs_nonneg _))
      · intro H
        letI : CompactSpace (Icc (0 : NNReal) t) := isCompact_iff_compactSpace.mp isCompact_Icc
        letI : Nonempty (Icc (0 : NNReal) t) := ⟨d 0⟩
        obtain ⟨s, _, hs⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
        have h0 : seqSup (f B ∘ d) = (f B s : EReal) :=
          seqSup_eq (timeSeq_dense t) hf rfl (fun y => hs (mem_univ y))
        rw [H, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h0
        exact ⟨s, s.property.2, sub_eq_zero.mp (by simpa [f] using h0.symm)⟩
    rw [he]
    have hm (k : ℕ) : @Measurable W ℝ (coordinateFiltration t) _ (coordinate (d k)) := by
      apply Measurable.mono _ (coordinateFiltration.mono (d k).property.2) le_rfl
      exact (Filtration.stronglyAdapted_natural (u := coordinate)
        (fun s => (coordCont s).measurable.stronglyMeasurable) (d k)).measurable
    letI : MeasurableSpace W := coordinateFiltration t
    exact (measurableSet_singleton (0 : EReal)).preimage
      (meas_seqSup fun k => (((hm k).add_const a).abs.sub_const R).abs.neg)
  · have he : {B : W | exitTime T R a B ≤ t} = univ :=
      eq_univ_of_forall fun B => (exit_le_cap T R a B).trans (le_of_not_gt ht)
    rw [he]
    exact MeasurableSet.univ

lemma measurableExit (T R a : ℝ) : Measurable (exitPair T R a) := by
  have hr : Measurable (fun B => (exitTime T R a B : ℝ)) := by
    apply measurable_of_Iic
    intro t
    by_cases ht : 0 ≤ t
    · let s : NNReal := ⟨t, ht⟩
      apply (coordinateFiltration.le s)
      change @MeasurableSet W (coordinateFiltration s) {B | exitTime T R a B ≤ s}
      simpa only [WithTop.coe_le_coe] using (stopExit T R a).measurableSet_le s
    · have he : (fun B => (exitTime T R a B : ℝ)) ⁻¹' Iic t = ∅ := by
        ext B
        exact iff_false_intro fun h => ht ((exitTime T R a B).property.trans h)
      rw [he]
      exact MeasurableSet.empty
  have hc : Continuous (fun p : W × ℝ => p.1 p.2) := continuous_fst.eval continuous_snd
  exact hr.prodMk ((hc.measurable.comp (measurable_id.prodMk hr)).add_const a)

lemma ae_add_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} (h : IndepFun U V μ) (hu : AEMeasurable U μ) (hv : AEMeasurable V μ)
    [NullSingletonClass (Measure.map V μ)] (c : ℝ) : ∀ᵐ ω ∂μ, U ω + V ω ≠ c := by
  let S : Set (ℝ × ℝ) := {z | z.1 + z.2 = c}
  have hs : MeasurableSet S := (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
  apply ae_iff.mpr
  simp only [not_not]
  change μ ((fun ω => (U ω, V ω)) ⁻¹' S) = 0
  rw [← Measure.map_apply_of_aemeasurable (hu.prodMk hv) hs,
    (indepFun_iff_map_prod_eq_prod_map_map hu hv).mp h, Measure.prod_apply hs]
  have he (u : ℝ) : Prod.mk u ⁻¹' S = {c - u} := by
    ext v
    change u + v = c ↔ v = c - u
    rw [eq_sub_iff_add_eq, add_comm]
  simp [he]

lemma no_max_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : NNReal → Ω → ℝ} (hX : IsBrownianReal X μ) (hm : ∀ t, Measurable (X t))
    (s L : NNReal) (hs : s ≠ 0) (c : ℝ) :
    ∀ᵐ ω ∂μ, ¬ (∃ t ∈ Icc s (s + L), X t ω = c) ∨
      ∃ t ∈ Icc s (s + L), c < X t ω := by
  let d := timeSeq L
  let F (u : NNReal → ℝ) : ℝ := (seqSup (fun n => u (d n))).toReal
  let G (u : Iic s → ℝ) : ℝ := u ⟨s, mem_Iic.mpr le_rfl⟩
  have hF : Measurable F := (meas_seqSup fun n => measurable_pi_apply (d n : NNReal)).ereal_toReal
  have hG : Measurable G := measurable_pi_apply _
  let U (ω : Ω) := F (fun t => X (s + t) ω - X s ω)
  have hUV : IndepFun U (X s) μ := (hX.toIsPreBrownianReal.indepFun_shift s).comp hF hG
  have hU : Measurable U := hF.comp (measurable_pi_lambda _ fun t => (hm (s + t)).sub (hm s))
  haveI : NullSingletonClass (Measure.map (X s) μ) := by
    rw [(hX.toIsPreBrownianReal.hasLaw_eval s).map_eq]
    exact nullSingletonClass_gaussianReal hs
  filter_upwards [ae_add_ne hUV hU.aemeasurable (hm s).aemeasurable c, hX.cont] with ω hne hcont
  by_contra! h
  obtain ⟨⟨t, ht, he⟩, hall⟩ := h
  have ht' : t - s ≤ L := tsub_le_iff_right.mpr (by simpa [add_comm] using ht.2)
  have hrs : s + (t - s) = t := add_tsub_cancel_of_le ht.1
  let f (r : Icc (0 : NNReal) L) := X (s + r) ω - X s ω
  have hf : Continuous f := (hcont.comp (continuous_const.add continuous_subtype_val)).sub continuous_const
  have he' : seqSup (f ∘ d) = (↑(c - X s ω) : EReal) := by
    apply seqSup_eq (timeSeq_dense L) hf (x := ⟨t - s, bot_le, ht'⟩)
    · change X (s + (t - s)) ω - X s ω = _
      rw [hrs, he]
    · intro r
      exact sub_le_sub_right (hall _ ⟨le_self_add, add_le_add le_rfl r.property.2⟩) _
  apply hne
  change (seqSup (f ∘ d)).toReal + X s ω = c
  rw [he', EReal.toReal_coe, sub_add_cancel]

lemma no_max_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : NNReal → Ω → ℝ} (hX : IsBrownianReal X μ) (hm : ∀ t, Measurable (X t))
    (q : NNReal) (c : ℝ) (hc : 0 < c) :
    ∀ᵐ ω ∂μ, (∃ t ≤ q, X t ω = c) → ∃ t ≤ q, c < X t ω := by
  let r (n : ℕ) : NNReal := 1 / ((n : NNReal) + 1)
  have hr (n : ℕ) : r n ≠ 0 := by dsimp [r]; positivity
  have H : ∀ᵐ ω ∂μ, ∀ n, ¬ (∃ t ∈ Icc (r n) (r n + (q - r n)), X t ω = c) ∨
      ∃ t ∈ Icc (r n) (r n + (q - r n)), c < X t ω :=
    ae_all_iff.mpr fun n => no_max_pos hX hm (r n) (q - r n) (hr n) c
  filter_upwards [H, hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω H h0
  rintro ⟨t, ht, htc⟩
  have ht0 : 0 < t := lt_of_le_of_ne bot_le (by
    intro he
    rw [he, htc] at h0
    exact hc.ne' h0)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (t : ℝ) from ht0)
  have hn' : r n ≤ t := by dsimp [r]; exact_mod_cast hn.le
  have he : r n + (q - r n) = q := add_tsub_cancel_of_le (hn'.trans ht)
  have HH := H n
  rw [he] at HH
  obtain ⟨u, hu, huc⟩ := HH.resolve_left (not_not_intro ⟨t, ⟨hn', ht⟩, htc⟩)
  exact ⟨u, hu.2, huc⟩

lemma ae_cross (P : ProbabilityMeasure W) (hP : IsBrownianReal coordinate (P : Measure W))
    {R a : ℝ} (ha : a ∈ Ioo (-R) R) :
    ∀ᵐ B ∂(P : Measure W), ∀ q : ℚ,
      (∃ s ≤ Real.toNNReal (q : ℝ), |coordinate s B + a| = R) →
      ∃ s ≤ Real.toNNReal (q : ℝ), R < |coordinate s B + a| := by
  apply ae_all_iff.mpr
  intro q
  have hpos := no_max_zero hP (fun t => (coordCont t).measurable)
    (Real.toNNReal (q : ℝ)) (R - a) (sub_pos.mpr ha.2)
  have hneg := no_max_zero (X := fun t B => -coordinate t B) hP.neg
    (fun t => (coordCont t).measurable.neg) (Real.toNNReal (q : ℝ)) (R + a) (by linarith [ha.1])
  filter_upwards [hpos, hneg] with B hp hn
  rintro ⟨s, hs, he⟩
  by_cases h : 0 ≤ coordinate s B + a
  · rw [abs_of_nonneg h] at he
    obtain ⟨u, hu, huc⟩ := hp ⟨s, hs, by linarith⟩
    exact ⟨u, hu, (show R < coordinate u B + a by linarith).trans_le (le_abs_self _)⟩
  · rw [abs_of_neg (lt_of_not_ge h)] at he
    obtain ⟨u, hu, huc⟩ := hn ⟨s, hs, by linarith⟩
    exact ⟨u, hu, (show R < -(coordinate u B + a) by linarith).trans_le (neg_le_abs _)⟩

lemma hit_of_outside (B : W) (a R : ℝ) (h0 : |coordinate 0 B + a| < R) {s : NNReal}
    (hs : R ≤ |coordinate s B + a|) : ∃ u ≤ s, |coordinate u B + a| = R := by
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (show (0 : NNReal) ≤ s from bot_le)
    (pathCont B a).abs.continuousOn (show R ∈ Icc _ _ from ⟨h0.le, hs⟩)
  exact ⟨u, hu.2, he⟩

lemma rationalBetween {a b : NNReal} (hab : a < b) :
    ∃ q : ℚ, a < Real.toNNReal (q : ℝ) ∧ Real.toNNReal (q : ℝ) < b := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show (a : ℝ) < (b : ℝ) from hab)
  have hq0 : 0 ≤ (q : ℝ) := a.property.trans hq.le
  refine ⟨q, NNReal.coe_lt_coe.mp ?_, NNReal.coe_lt_coe.mp ?_⟩
  · rwa [Real.coe_toNNReal _ hq0]
  · rwa [Real.coe_toNNReal _ hq0]

lemma path_exit_continuous {T R a : ℝ} (B : W) (h0 : |coordinate 0 B + a| < R)
    (hcross : ∀ q : ℚ, (∃ s ≤ Real.toNNReal (q : ℝ), |coordinate s B + a| = R) →
      ∃ s ≤ Real.toNNReal (q : ℝ), R < |coordinate s B + a|) :
    ContinuousAt (fun y : ℝ => exitTime T R y B) a := by
  change Tendsto (fun y : ℝ => exitTime T R y B) (𝓝 a) (𝓝 (exitTime T R a B))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hbc := hb.trans_le (exit_le_cap T R a B)
    have hi (s : NNReal) (hs : s ≤ b) : |coordinate s B + a| < R := by
      by_contra! hout
      obtain ⟨u, hu, he⟩ := hit_of_outside B a R h0 hout
      exact (not_le_of_gt hb) ((exit_le_iff T R a B hbc).mpr ⟨u, hu.trans hs, he⟩)
    let f (s : NNReal) := |coordinate s B + a|
    obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (show (0 : NNReal) ≤ b from bot_le)) (pathCont B a).abs.continuousOn
    have hlt : f s < R := hi s hs.2
    have hnear : ∀ᶠ y : ℝ in 𝓝 a, |y - a| < R - f s :=
      ((continuous_id.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const)
        (by simpa using (sub_pos.mpr hlt))
    filter_upwards [hnear] with y hy
    apply lt_of_not_ge
    intro hyb
    obtain ⟨v, hv, hev⟩ := (exit_le_iff T R y B hbc).mp hyb
    have H : |coordinate v B + y| ≤ f s + |y - a| := by
      calc
        _ = |(coordinate v B + a) + (y - a)| := by congr 1; ring
        _ ≤ f v + |y - a| := abs_add_le _ _
        _ ≤ _ := add_le_add (hmax ⟨bot_le, hv⟩) le_rfl
    linarith
  · intro b hb
    by_cases hcap : Real.toNNReal T < b
    · exact Eventually.of_forall fun y => (exit_le_cap T R y B).trans_lt hcap
    have hlt : exitTime T R a B < min b (Real.toNNReal T) :=
      lt_min hb (hb.trans_le (le_of_not_gt hcap))
    obtain ⟨q, hq, hqm⟩ := rationalBetween hlt
    have hqc := hqm.trans_le (min_le_right _ _)
    obtain ⟨s, hs, hsout⟩ := hcross q ((exit_le_iff T R a B hqc).mp hq.le)
    have hh (v : NNReal) : Continuous (fun y : ℝ => |coordinate v B + y|) :=
      (continuous_const.add continuous_id).abs
    filter_upwards [((hh 0).continuousAt.eventually_lt continuousAt_const) h0,
      (continuousAt_const.eventually_lt (hh s).continuousAt) hsout] with y hy0 hyout
    obtain ⟨u, hu, he⟩ := hit_of_outside B y R hy0 hyout.le
    exact ((exit_le_iff T R y B hqc).mpr ⟨u, hu.trans hs, he⟩).trans_lt
      (hqm.trans_le (min_le_left _ _))

lemma continuousLaw (P : ProbabilityMeasure W)
    (hP : IsBrownianReal coordinate (P : Measure W)) (T R : ℝ) :
    ∃ law : Ioo (-R) R → ProbabilityMeasure (ℝ × ℝ),
      (∀ x : Ioo (-R) R, HasLaw (exitPair T R (x : ℝ)) (law x : Measure (ℝ × ℝ))
        (P : Measure W)) ∧ Continuous law := by
  let μ : Measure W := P
  let law (x : Ioo (-R) R) : ProbabilityMeasure (ℝ × ℝ) :=
    ⟨μ.map (exitPair T R x), Measure.isProbabilityMeasure_map (measurableExit T R x).aemeasurable⟩
  refine ⟨law, fun x => ⟨(measurableExit T R x).aemeasurable, rfl⟩, ?_⟩
  rw [continuous_iff_continuousAt]
  intro x
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hm (y : Ioo (-R) R) : (∫ z, f z ∂(law y : Measure (ℝ × ℝ))) =
      ∫ B, f (exitPair T R y B) ∂μ :=
    integral_map (measurableExit T R y).aemeasurable f.continuous.measurable.aestronglyMeasurable
  simp_rw [hm]
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun y =>
      (f.continuous.measurable.comp (measurableExit T R y)).aestronglyMeasurable
  · exact ⟨‖f‖, Eventually.of_forall fun y => ae_of_all _ fun B => f.norm_coe_le_norm _⟩
  · filter_upwards [ae_cross P hP x.property, hP.toIsPreBrownianReal.eval_zero_ae_eq_zero] with B hB h0
    have hstart : |coordinate 0 B + (x : ℝ)| < R := by rw [h0, zero_add]; exact abs_lt.mpr x.property
    have ht := path_exit_continuous (T := T) B hstart hB
    have hr := continuous_subtype_val.continuousAt.comp ht
    have hp := hr.prodMk (((B.continuous.continuousAt.comp hr).add continuousAt_id))
    exact (f.continuous.continuousAt.comp hp).comp continuous_subtype_val.continuousAt

lemma gaussian_lower (t : NNReal) (ht : 0 < t) (ht1 : (t : ℝ) ≤ 1) (d : ℝ)
    (hd : 0 ≤ d) :
    ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(d + 1)^2 / (2 * (t : ℝ)))) ≤
      gaussianReal 0 t (Icc d (d + 1)) := by
  let C := ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(d + 1)^2 / (2 * (t : ℝ))))
  have hs : volume (Icc d (d + 1)) = 1 := by rw [Real.volume_Icc]; simp
  calc
    C = ∫⁻ _ : ℝ in Icc d (d + 1), C := by simp [hs]
    _ ≤ gaussianReal 0 t (Icc d (d + 1)) := by
      rw [gaussianReal_apply _ ht.ne']
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      simp only [gaussianPDF_def, gaussianPDFReal_def, sub_zero]
      apply ENNReal.ofReal_le_ofReal
      have hpos : 0 < (t : ℝ) := ht
      apply mul_le_mul
      · apply inv_anti₀ (by positivity)
        apply Real.sqrt_le_sqrt
        nlinarith [Real.pi_pos]
      · apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hz0 : 0 ≤ z := hd.trans hz.1
        nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ d + 1 + z by positivity)]
      · positivity
      · positivity

lemma payoff_bound_aux (t : ℝ) (ht : 0 < t) (d : ℝ)
    (hsmall : t * (1 + (d + 1)^2) ≤ 1) :
    1 / t ≤ 1 / t^2 + -(d + 1)^2 / (2 * t) := by
  have ht2 : 0 < t^2 := by positivity
  have h : t + (d + 1)^2 * t / 2 ≤ 1 := by
    nlinarith [mul_nonneg ht.le (sq_nonneg (d + 1))]
  apply (le_of_mul_le_mul_right ?_ ht2)
  calc
    1 / t * t^2 = t := by field_simp
    _ ≤ 1 - (d + 1)^2 * t / 2 := by linarith
    _ = (1 / t^2 + -(d + 1)^2 / (2 * t)) * t^2 := by field_simp; ring

lemma infinitePayoff (P : ProbabilityMeasure W) (T R x : ℝ)
    (hP : IsBrownianReal (fun t B => coordinate t B - x) (P : Measure W))
    (hT : 0 < T) (hx : x ∈ Ioo (-R) R) :
    (∫⁻ B, ENNReal.ofReal (Real.exp (1 / (exitPair T R 0 B).1 ^ 2))
      ∂(P : Measure W)) = ⊤ := by
  let μ : Measure W := P
  let d := R - x
  let C : ℝ := (√(2 * Real.pi))⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  have hd : 0 ≤ d := sub_nonneg.mpr hx.2.le
  have hzero : ∀ᵐ B ∂μ, coordinate 0 B = x := by
    filter_upwards [hP.toIsPreBrownianReal.eval_zero_ae_eq_zero] with B hB
    exact sub_eq_zero.mp hB
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro K
  let L : ℝ := max (max (2 / T) (1 + (d + 1)^2)) (K / C + 1)
  have hL1 : 1 ≤ L := (by nlinarith [sq_nonneg (d + 1)] : 1 ≤ 1 + (d + 1)^2).trans
    ((le_max_right _ _).trans (le_max_left _ _))
  have hL : 0 < L := zero_lt_one.trans_le hL1
  let t : NNReal := ⟨1 / L, by positivity⟩
  have ht : 0 < t := show (0 : ℝ) < 1 / L by positivity
  have htc : t < Real.toNNReal T := by
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal _ hT.le]
    change 1 / L < T
    have ha : 2 / T ≤ L := (le_max_left _ _).trans (le_max_left _ _)
    have hb := (div_le_iff₀ hT).mp ha
    apply (div_lt_iff₀ hL).mpr
    nlinarith
  have ht1 : (t : ℝ) ≤ 1 := by change 1 / L ≤ 1; exact (div_le_iff₀ hL).mpr (by simpa using hL1)
  have hts : (t : ℝ) * (1 + (d + 1)^2) ≤ 1 := by
    change 1 / L * _ ≤ _
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hL).mpr (by simpa using
      (show 1 + (d + 1)^2 ≤ L from (le_max_right _ _).trans (le_max_left _ _)))
  let E := (fun B => coordinate t B - x) ⁻¹' Icc d (d + 1)
  have hE : μ E = gaussianReal 0 t (Icc d (d + 1)) := by
    rw [← Measure.map_apply ((coordCont t).measurable.sub_const x) measurableSet_Icc,
      (hP.toIsPreBrownianReal.hasLaw_eval t).map_eq]
  have hpay : ∀ᵐ B ∂(μ.restrict E), ENNReal.ofReal (Real.exp (1 / (t : ℝ)^2)) ≤
      ENNReal.ofReal (Real.exp (1 / (exitPair T R 0 B).1 ^ 2)) := by
    have hEm : MeasurableSet E := measurableSet_Icc.preimage ((coordCont t).measurable.sub_const x)
    filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem hEm] with B hB hBE
    have hb0 : |coordinate 0 B + 0| < R := by rw [hB, add_zero]; exact abs_lt.mpr hx
    have hBt : R ≤ |coordinate t B + 0| := by
      have hBR : R ≤ coordinate t B := by
        have he : d ≤ coordinate t B - x := hBE.1
        dsimp [d] at he
        linarith
      exact hBR.trans (by simpa using le_abs_self (coordinate t B))
    have htime := (exit_le_iff T R 0 B htc).mpr (hit_of_outside B 0 R hb0 hBt)
    have htime0 : 0 < exitTime T R 0 B := by
      apply lt_of_not_ge
      intro hn
      obtain ⟨s, hs, he⟩ := (exit_le_iff T R 0 B (ht.trans htc)).mp hn
      have : s = 0 := le_antisymm hs bot_le
      rw [this] at he
      linarith
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    change 1 / (t : ℝ)^2 ≤ 1 / (exitTime T R 0 B : ℝ)^2
    apply one_div_le_one_div_of_le (by exact sq_pos_of_pos (show (0 : ℝ) < _ from htime0))
    gcongr
  have hInt := calc
    ENNReal.ofReal (Real.exp (1 / (t : ℝ)^2)) * μ E =
        ∫⁻ _ in E, ENNReal.ofReal (Real.exp (1 / (t : ℝ)^2)) ∂μ := by simp
    _ ≤ ∫⁻ B in E, ENNReal.ofReal (Real.exp (1 / (exitPair T R 0 B).1 ^ 2)) ∂μ := lintegral_mono_ae hpay
    _ ≤ ∫⁻ B, ENNReal.ofReal (Real.exp (1 / (exitPair T R 0 B).1 ^ 2)) ∂μ :=
      lintegral_mono' Measure.restrict_le_self le_rfl
  rw [hE] at hInt
  refine le_trans ?_ hInt
  refine le_trans ?_ (mul_le_mul' le_rfl (gaussian_lower t ht ht1 d hd))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hKL : (K : ℝ) ≤ C * L := by
    have h' : (K : ℝ) / C + 1 ≤ L := le_max_right _ _
    have h'' := (div_le_iff₀ hC).mp ((le_add_of_nonneg_right zero_le_one).trans h')
    simpa [mul_comm] using h''
  have hbound := payoff_bound_aux (t : ℝ) ht d hts
  have he : 1 / (t : ℝ) = L := by change 1 / (1 / L) = L; simp
  rw [he] at hbound
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm, ← Real.exp_add]
  have hExp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  exact hKL.trans (mul_le_mul_of_nonneg_left (hExp.trans (Real.exp_le_exp.mpr hbound)) hC.le)

lemma boundaryPayoff (T R : ℝ) : ContinuousOn
    (fun z : ℝ × ℝ => Real.exp (1 / z.1 ^ 2)) (exitBoundary T R) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply Real.continuous_exp.continuousAt.comp
  apply continuousAt_const.div (continuous_fst.continuousAt.pow 2)
  apply pow_ne_zero
  intro h0
  apply hz.2
  have hi : z ∈ Icc (0 : ℝ) T ×ˢ Icc (-R) R :=
    closure_minimal (Set.prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
      (isClosed_Icc.prod isClosed_Icc) hz.1.1
  exact ⟨h0, hi.2⟩

lemma coupled : CoupledStoppedExpectationCriterion := by
  intro ι Ω Ω' _ _ _ _ x μ ν B a τ Z payoff g h ha ht hg hb
  have he (y : ι) : (∫ z, payoff (Z y z) ∂(ν y)) =
      ∫ ω, payoff (stoppedPair (a y) (τ y ω) (B ω)) ∂μ :=
    ((h y).comp payoff.continuous.measurable).integral_eq.symm
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence g
  · exact Filter.Eventually.of_forall fun y =>
      ((h y).comp payoff.continuous.measurable).aemeasurable_fst.aestronglyMeasurable
  · exact hb
  · exact hg
  · filter_upwards [ht] with ω hω
    apply payoff.continuous.continuousAt.comp
    exact (continuous_subtype_val.continuousAt.comp hω).prodMk
      (((B ω).continuous.continuousAt.comp
        (continuous_subtype_val.continuousAt.comp hω)).add ha)

end OMA.S_mo_486041

open OMA.S_mo_486041

theorem OMA.solution : type_of% @OMA.S_mo_486041.main := by
  refine ⟨?_, coupled⟩
  intro P hP T R hT hR
  exact ⟨stopExit T R 0, continuousLaw (P 0) (by simpa using hP 0) T R,
    boundaryPayoff T R, fun x => infinitePayoff (P x) T R x (hP x) hT x.property⟩