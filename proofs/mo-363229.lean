import OMAStatements.S_mo_363229

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace OMA.S_mo_363229

noncomputable abbrev tmeasure := Measure.comap (Subtype.val : PosTime → ℝ) (volume : Measure ℝ)
instance : tmeasure.IsOpenPosMeasure :=
  Measure.IsOpenPosMeasure.comap _ isOpen_Ioi.isOpenEmbedding_subtypeVal

lemma stationary_deriv {n : ℕ} (f : Space n → ℝ) (x : Space n) (t : PosTime) :
    deriv (timeSlice (fun _ y => f y) x) t.val = 0 := by
  apply HasDerivAt.deriv
  refine (hasDerivAt_const t.val (f x)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds t.property] with s hs
  simp [timeSlice, show 0 < s from hs]

lemma stationary_admissible {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) :
    IsC12 (fun _ x => f x) := by
  refine ⟨?_, fun _ => hf, hf.continuous.comp continuous_snd, ?_, ?_, ?_⟩
  · intro x
    apply (contDiffOn_const (c := f x)).congr
    intro t ht
    simp [timeSlice, show 0 < t from ht]
  · simpa only [stationary_deriv] using (continuous_const : Continuous (fun _ : PosTime × Space n => (0 : ℝ)))
  · exact (hf.continuous_fderiv (by norm_num)).comp continuous_snd
  · exact (hf.continuous_iteratedFDeriv (by norm_num)).comp continuous_snd

lemma zero_cost_eq {n : ℕ} {f : Space n → ℝ} {u : PosTime → Space n → ℝ}
    (hf : Continuous f) (hu : IsC12 u) (h : cost f u = 0) : u = fun _ x => f x := by
  let μ := tmeasure.prod (volume : Measure (Space n))
  let g : PosTime × Space n → ℝ≥0∞ := fun p => ENNReal.ofReal (‖f p.2 - u p.1 p.2‖ ^ 2)
  have hg : Continuous g := ENNReal.continuous_ofReal.comp (((hf.comp continuous_snd).sub hu.2.2.1).norm.pow 2)
  have hz : ∫⁻ p, g p ∂μ = 0 := by
    apply le_antisymm _ zero_le
    rw [← h]
    exact lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _)))
  have ha : g =ᵐ[μ] 0 := (lintegral_eq_zero_iff hg.measurable).mp hz
  have he := Measure.eq_of_ae_eq ha hg (continuous_const : Continuous (0 : PosTime × Space n → ℝ≥0∞))
  funext t x
  have hx : ENNReal.ofReal (‖f x - u t x‖ ^ 2) = 0 := congrFun he (t,x)
  have hs := ENNReal.ofReal_eq_zero.mp hx
  have hh : ‖f x - u t x‖ = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hh)).symm

lemma harmonic_cost_zero {n : ℕ} {f : Space n → ℝ} (hh : ∀ x, Laplacian.laplacian f x = 0) :
    cost f (fun _ x => f x) = 0 := by simp [cost, stationary_deriv, hh]

noncomputable def sd {n : ℕ} (v : Space n) (f : Space n → ℝ) (x : Space n) := fderiv ℝ f x v

lemma sd_c1 {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) (v : Space n) : ContDiff ℝ 1 (sd v f) := by
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact hc.clm_apply contDiff_const

lemma sd_sq {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) (v x : Space n) :
    (iteratedFDeriv ℝ 2 f x) ![v,v] = sd v (sd v f) x := by
  rw [iteratedFDeriv_succ_apply_left (n := 1)]
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Space n) ℝ ![v]
  have hh : (fun y => L (iteratedFDeriv ℝ 1 f y)) = sd v f := by
    funext y
    change (iteratedFDeriv ℝ 1 f y) ![v] = _
    rw [iteratedFDeriv_one_apply]
    rfl
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x := hf.differentiable_iteratedFDeriv (by norm_num) x
  rw [← hh]
  change _ = fderiv ℝ (L ∘ iteratedFDeriv ℝ 1 f) x v
  rw [(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

lemma sd2_lap {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) :
    Laplacian.laplacian f = fun x => ∑ i, sd ((stdOrthonormalBasis ℝ (Space n)) i)
      (sd ((stdOrthonormalBasis ℝ (Space n)) i) f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp_rw [sd_sq hf]

lemma lap_cont_family {n : ℕ} {T : Type} [TopologicalSpace T] {u : T → Space n → ℝ}
    (h : Continuous (fun p : T × Space n => iteratedFDeriv ℝ 2 (u p.1) p.2)) :
    Continuous (fun p : T × Space n => Laplacian.laplacian (u p.1) p.2) := by
  simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum _
  intro i hi
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space n) ℝ _).continuous.comp h

lemma lap_cont {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Laplacian.laplacian f) := by
  rw [sd2_lap hf]
  exact continuous_finsetSum _ fun i _ => ((sd_c1 hf _).continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma lap_support {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) :
    tsupport (Laplacian.laplacian f) ⊆ tsupport f := by
  rw [sd2_lap hf]
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  apply hx
  apply Finset.sum_eq_zero
  intro i hi
  let v := (stdOrthonormalBasis ℝ (Space n)) i
  have h₁ := tsupport_fderiv_apply_subset ℝ (f := f) v
  have h₂ := tsupport_fderiv_apply_subset ℝ (f := sd v f) v
  by_contra hz
  exact hn (h₁ (h₂ (subset_closure hz)))

lemma lap_ibp {n : ℕ} {f g : Space n → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) :
    (∫ x, Laplacian.laplacian f x * g x) = ∫ x, f x * Laplacian.laplacian g x := by
  rw [sd2_lap hf, sd2_lap hg]
  simp only [Finset.sum_mul, Finset.mul_sum]
  let V := stdOrthonormalBasis ℝ (Space n)
  have hci (v : Space n) : Continuous (sd v (sd v f)) :=
    ((sd_c1 hf v).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcj (v : Space n) : Continuous (sd v (sd v g)) :=
    ((sd_c1 hg v).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgj (v : Space n) : HasCompactSupport (sd v (sd v g)) :=
    (hgc.fderiv_apply ℝ v).fderiv_apply ℝ v
  rw [integral_finsetSum (f := fun i x => sd (V i) (sd (V i) f) x * g x) _ (fun i _ => ((hci (V i)).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left),
    integral_finsetSum (f := fun i x => f x * sd (V i) (sd (V i) g) x) _ (fun i _ => (hf.continuous.mul (hcj (V i))).integrable_of_hasCompactSupport (hgj (V i)).mul_left)]
  apply Finset.sum_congr rfl
  intro i hi
  let v := V i
  have hc₁ := sd_c1 hf v
  have hc₂ := sd_c1 hg v
  have hsg : HasCompactSupport (sd v g) := hgc.fderiv_apply ℝ v
  have a := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (((hci v).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    ((hc₁.continuous.mul hc₂.continuous).integrable_of_hasCompactSupport hsg.mul_left)
    ((hc₁.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    (fun x _ => hc₁.differentiable (by norm_num) x) (fun x _ => hg.differentiable (by norm_num) x)
  have b := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    ((hc₁.continuous.mul hc₂.continuous).integrable_of_hasCompactSupport hsg.mul_left)
    ((hf.continuous.mul (hcj v)).integrable_of_hasCompactSupport (hgj v).mul_left)
    ((hf.continuous.mul hc₂.continuous).integrable_of_hasCompactSupport hsg.mul_left)
    (fun x _ => hf.differentiable (by norm_num) x) (fun x _ => hc₂.differentiable (by norm_num) x)
  change (∫ x, sd v (sd v f) x * g x) = ∫ x, f x * sd v (sd v g) x
  change (∫ x, sd v f x * sd v g x) = -(∫ x, sd v (sd v f) x * g x) at a
  change (∫ x, f x * sd v (sd v g) x) = -(∫ x, sd v f x * sd v g x) at b
  linarith

noncomputable def tclamp (t : ℝ) : PosTime := ⟨max 1 t, by change (0 : ℝ) < max 1 t; exact zero_lt_one.trans_le (le_max_left _ _)⟩
lemma continuous_tclamp : Continuous tclamp := (continuous_const.max continuous_id).subtype_mk _
lemma tclamp_val {t : ℝ} (ht : 1 ≤ t) : (tclamp t).val = t := max_eq_right ht

lemma clamp_int {q : PosTime → ℝ} (hq : Integrable q tmeasure) : IntegrableOn (q ∘ tclamp) (Ioi 1) := by
  have he := MeasurableSet.map_coe_volume (α := ℝ) (s := Ioi (0 : ℝ)) measurableSet_Ioi
  change tmeasure.map Subtype.val = volume.restrict (Ioi (0 : ℝ)) at he
  have hb : Integrable (q ∘ tclamp) ((tmeasure.restrict (Subtype.val ⁻¹' Ioi 1)).map Subtype.val) := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).integrable_map_iff]
    apply hq.restrict.congr
    filter_upwards [ae_restrict_mem (measurable_subtype_coe measurableSet_Ioi)] with t ht
    have ht' : 1 < t.val := ht
    exact congrArg q (Subtype.ext (tclamp_val ht'.le)).symm
  rw [← (MeasurableEmbedding.subtype_coe measurableSet_Ioi).restrict_map, he, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (show Ioi (1 : ℝ) ⊆ Ioi 0 from fun t ht => show (0 : ℝ) < t from zero_lt_one.trans ht)] at hb
  exact hb

lemma qintegrable {n : ℕ} {q : PosTime × Space n → ℝ} (hq : Continuous q) (hn : ∀ p, 0 ≤ q p)
    (hf : (∫⁻ p, ENNReal.ofReal (q p) ∂(tmeasure.prod volume)) < ⊤) (K : Set (Space n)) :
    Integrable (fun t => ∫ x in K, q (t,x)) tmeasure := by
  have hi : Integrable q (tmeasure.prod volume) := by
    refine ⟨hq.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (hn _)] using hf
  have hi' : Integrable q (tmeasure.prod ((volume : Measure (Space n)).restrict K)) :=
    hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  exact hi'.integral_prod_left

lemma qcost {n : ℕ} {f : Space n → ℝ} {u : PosTime → Space n → ℝ} (hfin : cost f u < ⊤) :
    (∫⁻ p : PosTime × Space n, ENNReal.ofReal ((deriv (timeSlice u p.2) p.1.val - Laplacian.laplacian (u p.1) p.2)^2 + (u p.1 p.2 - f p.2)^2) ∂(tmeasure.prod volume)) < ⊤ := by
  unfold cost at hfin
  simpa only [Real.norm_eq_abs, sq_abs, ← neg_sub (u _ _) (f _), neg_sq] using hfin

lemma time_derivative_clamp {n : ℕ} {f : Space n → ℝ} {u : PosTime → Space n → ℝ}
    (hu : IsC12 u) {t : ℝ} (ht : 1 < t) (x : Space n) :
    HasDerivAt (fun s => u (tclamp s) x - f x) (deriv (timeSlice u x) t) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hd : DifferentiableAt ℝ (timeSlice u x) t :=
    ((hu.1 x).differentiableOn (by norm_num) t ht0).differentiableAt (isOpen_Ioi.mem_nhds ht0)
  apply (hd.hasDerivAt.sub_const (f x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  have hs' : 1 < s := hs
  simp [timeSlice, tclamp, max_eq_right hs'.le, zero_lt_one.trans hs']

lemma compact_int {n : ℕ} {K : Set (Space n)} (hK : IsCompact K) {g : Space n → ℝ}
    (hg : Continuous g) : IntegrableOn g K := hg.continuousOn.integrableOn_compact hK

lemma diff_under {n : ℕ} {P G : ℝ → Space n → ℝ} {K : Set (Space n)} (hK : IsCompact K)
    (hP : Continuous (Function.uncurry P)) (hG : Continuous (Function.uncurry G))
    (hd : ∀ t > 1, ∀ x, HasDerivAt (fun s => P s x) (G t x) t) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s => ∫ x in K, P s x) (∫ x in K, G t x) t := by
  let a := (1 + t) / 2
  let b := t + 1
  have ha : 1 < a := by dsimp [a]; linarith
  have hs : Icc a b ∈ 𝓝 t := Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  let μ := (volume : Measure (Space n)).restrict K
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top (μ := (volume : Measure (Space n)))⟩
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := a) (b := b)).prod hK).exists_bound_of_continuousOn hG.continuousOn
  have hcs (s : ℝ) : Continuous (P s) := hP.comp (continuous_const.prodMk continuous_id)
  have hcG : Continuous (G t) := hG.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := P) (F' := G)
    (bound := fun _ => C) hs (Eventually.of_forall fun s => (hcs s).aestronglyMeasurable)
    (compact_int hK (hcs t)) hcG.aestronglyMeasurable ?_ (integrable_const C) ?_).2
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure (Space n))) hK.measurableSet] with x hx
    intro s hs'
    exact hC (s,x) ⟨hs',hx⟩
  · exact Eventually.of_forall (fun x s hs' => hd s (ha.trans_le hs'.1) x)

lemma young_real (a b δ : ℝ) (hδ : 0 < δ) : |a * b| ≤ δ * b^2 + (4 * δ)⁻¹ * a^2 := by
  rw [abs_mul, ← div_eq_inv_mul]
  suffices h : |a| * |b| - δ * b^2 ≤ a^2 / (4*δ) by linarith only [h]
  apply (le_div_iff₀ (by positivity : 0 < 4 * δ)).mpr
  nlinarith only [sq_nonneg (|a| - 2 * δ * |b|), sq_abs a,
    congrArg (fun y : ℝ => 4 * δ ^ 2 * y) (sq_abs b)]

lemma pair_bound {n : ℕ} {K : Set (Space n)} (hK : IsCompact K)
    {r w g h : Space n → ℝ} (hr : Continuous r) (hw : Continuous w)
    (hg : Continuous g) (hh : Continuous h) {δ : ℝ} (hδ : 0 < δ) :
    |∫ x in K, (r x * g x + w x * h x)| ≤
      δ * (∫ x in K, (g x ^ 2 + h x ^ 2)) + (4 * δ)⁻¹ * (∫ x in K, (r x ^ 2 + w x ^ 2)) := by
  have ha : IntegrableOn (fun x => g x ^ 2 + h x ^ 2) K := compact_int hK ((hg.pow 2).add (hh.pow 2))
  have hb : IntegrableOn (fun x => r x ^ 2 + w x ^ 2) K := compact_int hK ((hr.pow 2).add (hw.pow 2))
  calc
    _ ≤ ∫ x in K, |r x * g x + w x * h x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in K, (δ * (g x ^ 2 + h x ^ 2) + (4 * δ)⁻¹ * (r x ^ 2 + w x ^ 2)) := by
      apply integral_mono (compact_int hK ((hr.mul hg).add (hw.mul hh)).abs) ((ha.const_mul δ).add (hb.const_mul _))
      intro x
      change |r x * g x + w x * h x| ≤ δ * (g x ^ 2 + h x ^ 2) + (4 * δ)⁻¹ * (r x ^ 2 + w x ^ 2)
      exact (abs_add_le _ _).trans (by linarith only [young_real (r x) (g x) δ hδ, young_real (w x) (h x) δ hδ])
    _ = _ := by rw [integral_add (ha.const_mul δ) (hb.const_mul _), integral_const_mul, integral_const_mul]

lemma ode_constant_zero {F e q : ℝ → ℝ} {c A B D : ℝ} (hq : IntegrableOn q (Ioi 1))
    (hqn : ∀ t, 0 ≤ q t) (he : Measurable e) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hder : ∀ t > 1, HasDerivAt F (c + e t) t)
    (hF : ∀ t > 1, |F t| ≤ A + B * q t)
    (herr : ∀ t > 1, |e t| ≤ |c| / 2 + D * q t) : c = 0 := by
  by_contra hc
  have hc' : 0 < |c| := abs_pos.mpr hc
  let T : ℝ := 2 + 2 * (A + B + |F 2| + D * (∫ t in Ioi (1 : ℝ), q t) + 1) / |c|
  have hQ : 0 ≤ ∫ t in Ioi (1 : ℝ), q t := integral_nonneg hqn
  have hT : 2 ≤ T := by dsimp [T]; apply le_add_of_nonneg_right; positivity
  have hex : ∃ b > T, q b ≤ 1 := by
    by_contra! hn
    have hqi := hq.mono_set (show Ioi T ⊆ Ioi 1 from fun t ht => show (1 : ℝ) < t by exact lt_of_le_of_lt (by linarith) ht)
    have hi : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioi T)) := by
      apply hqi.mono' aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with t ht
      simpa using (hn t ht).le
    have hh := (integrable_const_iff.mp hi).resolve_left one_ne_zero
    have hm := hh.measure_univ_lt_top
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioi] at hm
    exact (lt_irrefl _) hm
  obtain ⟨b,hb,hqb⟩ := hex
  have hb2 : 2 ≤ b := hT.trans hb.le
  have hsub : Ioc (2 : ℝ) b ⊆ Ioi 1 := fun t ht => show (1 : ℝ) < t by exact lt_trans (by norm_num) ht.1
  have hqi := hq.mono_set hsub
  have hbi : ∀ t ∈ Ioc (2 : ℝ) b, |e t| ≤ |c| / 2 + D * q t := fun t ht => herr t (hsub ht)
  have hmajor : IntegrableOn (fun t => |c| / 2 + D * q t) (Ioc 2 b) :=
    (intervalIntegrable_const (μ := volume) (a := 2) (b := b) (c := |c| / 2)).1.add (hqi.const_mul D)
  have hei : IntegrableOn e (Ioc 2 b) := by
    apply hmajor.mono' he.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact hbi t ht
  have heii : IntervalIntegrable e volume 2 b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb2).mpr hei
  have hqii : IntervalIntegrable q volume 2 b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb2).mpr hqi
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hder t (by rw [uIcc_of_le hb2] at ht; exact lt_of_lt_of_le (by norm_num) ht.1))
    (intervalIntegrable_const.add heii)
  rw [intervalIntegral.integral_add intervalIntegrable_const heii, intervalIntegral.integral_const, smul_eq_mul] at hftc
  have habs : |∫ t in (2 : ℝ)..b, e t| ≤ |c| / 2 * (b - 2) + D * (∫ t in Ioi (1 : ℝ), q t) := by
    calc
      _ ≤ ∫ t in (2 : ℝ)..b, |e t| := by
        rw [intervalIntegral.integral_of_le hb2, intervalIntegral.integral_of_le hb2]
        exact abs_integral_le_integral_abs
      _ ≤ ∫ t in (2 : ℝ)..b, (|c| / 2 + D * q t) := by
        rw [intervalIntegral.integral_of_le hb2, intervalIntegral.integral_of_le hb2]
        exact integral_mono_ae hei.abs hmajor (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht using hbi t ht)
      _ = (b - 2) * (|c| / 2) + D * (∫ t in (2 : ℝ)..b, q t) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hqii.const_mul D), intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, smul_eq_mul]
      _ ≤ _ := by
        have hh : (∫ t in (2 : ℝ)..b, q t) ≤ ∫ t in Ioi (1 : ℝ), q t := by
          rw [intervalIntegral.integral_of_le hb2]
          exact integral_mono_measure (Measure.restrict_mono hsub le_rfl) (Eventually.of_forall hqn) hq
        linarith [mul_le_mul_of_nonneg_left hh hD]
  have hb1 : 1 < b := by linarith
  have hfbound : |F b| ≤ A + B := by linarith [hF b hb1, mul_le_mul_of_nonneg_left hqb hB]
  have ht' : |(b - 2) * c| ≤ |F b| + |F 2| + |∫ t in (2 : ℝ)..b, e t| := by
    have eqn : (b - 2) * c = (F b - F 2) - (∫ t in (2 : ℝ)..b, e t) := by linarith
    rw [eqn]
    exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hb2)] at ht'
  have hlarge : (A + B + |F 2| + D * (∫ t in Ioi (1 : ℝ), q t) + 1) * 2 < (b - 2) * |c| := by
    have hh : 2 * (A + B + |F 2| + D * (∫ t in Ioi (1 : ℝ), q t) + 1) / |c| < b - 2 := by dsimp [T] at hb; linarith
    linarith [(div_lt_iff₀ hc').mp hh]
  linarith

lemma pairing_separates {n : ℕ} {l : Space n → ℝ} (hl : Continuous l)
    (he : ∀ g : Space n → ℝ, ContDiff ℝ 2 g → HasCompactSupport g → (∫ x, l x * g x) = 0) :
    ∀ x, l x = 0 := by
  intro x
  by_contra hx
  have hh : IsOpen {y : Space n | 0 < l x * l y} := isOpen_lt continuous_const (continuous_const.mul hl)
  have hxm : x ∈ {y : Space n | 0 < l x * l y} := mul_self_pos.mpr hx
  obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp (hh.mem_nhds hxm)
  let g : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
  have hs : HasCompactSupport (fun y => (l x * l y) * g y) := g.hasCompactSupport.mul_left
  have hn (y : Space n) : 0 ≤ (l x * l y) * g y := by
    by_cases hy : y ∈ Metric.ball x r
    · exact mul_nonneg (le_of_lt (hrs hy)) g.nonneg
    · have hz : g y = 0 := by
        by_contra hne
        apply hy
        change y ∈ Metric.ball x g.rOut
        rw [← g.support_eq]
        exact hne
      rw [hz, mul_zero]
  have hp : 0 < ∫ y, (l x * l y) * g y := by
    apply ((continuous_const.mul hl).mul g.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) hs hn
    change l x * l x * g x ≠ 0
    rw [g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le), mul_one]
    exact (mul_self_pos.mpr hx).ne'
  have hz := he g g.contDiff g.hasCompactSupport
  have heq : (∫ y, (l x * l y) * g y) = l x * ∫ y, l y * g y := by
    simp only [mul_assoc, integral_const_mul]
  rw [heq, hz, mul_zero] at hp
  exact (lt_irrefl _) hp

set_option maxHeartbeats 1000000 in
lemma cost_pairing_zero {n : ℕ} {f g : Space n → ℝ} {u : PosTime → Space n → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : IsC12 u) (hfin : cost f u < ⊤)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) : (∫ x, Laplacian.laplacian f x * g x) = 0 := by
  let K := tsupport g
  let L := Laplacian.laplacian g
  let w (t : PosTime) (x : Space n) := u t x - f x
  let v (t : PosTime) (x : Space n) := deriv (timeSlice u x) t.val
  let r (t : PosTime) (x : Space n) := v t x - Laplacian.laplacian (u t) x
  let W := w ∘ tclamp
  let V := v ∘ tclamp
  let R := r ∘ tclamp
  let q (t : ℝ) := ∫ x in K, (R t x ^ 2 + W t x ^ 2)
  let F (t : ℝ) := ∫ x in K, W t x * g x
  let e (t : ℝ) := ∫ x in K, (R t x * g x + W t x * L x)
  let c := ∫ x in K, Laplacian.laplacian f x * g x
  have hK : IsCompact K := hgc
  have hL : Continuous L := lap_cont hg
  have hw : Continuous (Function.uncurry w) := hu.2.2.1.sub (hf.continuous.comp continuous_snd)
  have hv : Continuous (Function.uncurry v) := hu.2.2.2.1
  have hr : Continuous (Function.uncurry r) := hv.sub (lap_cont_family hu.2.2.2.2.2)
  have hcl : Continuous (fun p : ℝ × Space n => (tclamp p.1,p.2)) :=
    (continuous_tclamp.comp continuous_fst).prodMk continuous_snd
  have hW : Continuous (Function.uncurry W) := hw.comp hcl
  have hV : Continuous (Function.uncurry V) := hv.comp hcl
  have hR : Continuous (Function.uncurry R) := hr.comp hcl
  have hws (t : ℝ) : Continuous (W t) := hW.comp (continuous_const.prodMk continuous_id)
  have hrs (t : ℝ) : Continuous (R t) := hR.comp (continuous_const.prodMk continuous_id)
  have hq : IntegrableOn q (Ioi 1) := by
    exact clamp_int (qintegrable (q := fun p => r p.1 p.2 ^ 2 + w p.1 p.2 ^ 2)
      ((hr.pow 2).add (hw.pow 2)) (fun p => add_nonneg (sq_nonneg _) (sq_nonneg _)) (qcost hfin) K)
  have he : Measurable e := by
    have hh : Continuous (fun p : ℝ × Space n => R p.1 p.2 * g p.2 + W p.1 p.2 * L p.2) :=
      (hR.mul (hg.continuous.comp continuous_snd)).add (hW.mul (hL.comp continuous_snd))
    exact (hh.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Space n)).restrict K)).measurable
  have hg0 (x : Space n) (hx : x ∉ K) : g x = 0 := by
    by_contra hh
    exact hx (subset_closure hh)
  have hL0 (x : Space n) (hx : x ∉ K) : L x = 0 := by
    by_contra hh
    exact hx (lap_support hg (subset_closure hh))
  have hder (t : ℝ) (ht : 1 < t) : HasDerivAt F (c + e t) t := by
    have hd : HasDerivAt F (∫ x in K, V t x * g x) t := by
      refine diff_under (P := fun s x => W s x * g x) (G := fun s x => V s x * g x)
        hK (hW.mul (hg.continuous.comp continuous_snd)) (hV.mul (hg.continuous.comp continuous_snd)) ?_ ht
      intro s hs x
      have hh := (time_derivative_clamp (f := f) hu hs x).mul_const (g x)
      simpa only [W, w, V, Function.comp_apply, v, tclamp_val hs.le] using hh
    have hWt : ContDiff ℝ 2 (W t) := (hu.2.1 (tclamp t)).sub hf
    have hparts : (∫ x in K, Laplacian.laplacian (W t) x * g x) = ∫ x in K, W t x * L x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hg0 x hx, mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hL0 x hx, mul_zero])]
      exact lap_ibp hWt hg hgc
    have ident (x : Space n) : V t x * g x =
        Laplacian.laplacian f x * g x + (R t x * g x + Laplacian.laplacian (W t) x * g x) := by
      have hsub := (hu.2.1 (tclamp t)).contDiffAt.laplacian_sub (x := x) hf.contDiffAt
      change Laplacian.laplacian (W t) x = Laplacian.laplacian (u (tclamp t)) x - Laplacian.laplacian f x at hsub
      rw [hsub]
      dsimp [R, V, r]
      ring
    have ia : IntegrableOn (fun x => Laplacian.laplacian f x * g x) K := compact_int hK ((lap_cont hf).mul hg.continuous)
    have ib : IntegrableOn (fun x => R t x * g x) K := compact_int hK ((hrs t).mul hg.continuous)
    have id : IntegrableOn (fun x => Laplacian.laplacian (W t) x * g x) K := compact_int hK ((lap_cont hWt).mul hg.continuous)
    have ie : IntegrableOn (fun x => W t x * L x) K := compact_int hK ((hws t).mul hL)
    have heq : (∫ x in K, V t x * g x) = c + e t := by
      simp_rw [ident]
      calc
        _ = c + (∫ x in K, (R t x * g x + Laplacian.laplacian (W t) x * g x)) := integral_add ia (ib.add id)
        _ = c + ((∫ x in K, R t x * g x) + ∫ x in K, Laplacian.laplacian (W t) x * g x) :=
          congrArg (fun y : ℝ => c + y) (integral_add ib id)
        _ = c + e t := by
          rw [hparts]
          exact congrArg (fun y : ℝ => c + y) (integral_add ib ie).symm
    rwa [heq] at hd
  have hcz : c = 0 := by
    by_contra hcn
    let m := ∫ x in K, (g x ^ 2 + L x ^ 2)
    let A := ∫ x in K, g x ^ 2
    let δ := |c| / (2 * (m + 1))
    have hm : 0 ≤ m := integral_nonneg (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have ha : 0 ≤ A := integral_nonneg (fun x => sq_nonneg _)
    have hd : 0 < δ := div_pos (abs_pos.mpr hcn) (by positivity)
    apply hcn
    apply ode_constant_zero hq (fun t => integral_nonneg (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))) he
      (A := A) (B := (4 : ℝ)⁻¹) (D := (4 * δ)⁻¹) ha (by positivity) (by positivity) hder
    · intro t ht
      have h := pair_bound hK (hrs t) (hws t) (continuous_const (y := (0 : ℝ))) hg.continuous (δ := 1) (by norm_num)
      simpa only [F, A, q, mul_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0), one_mul, mul_one] using h
    · intro t ht
      have hh := pair_bound hK (hrs t) (hws t) hg.continuous hL hd
      have hle : δ * m ≤ |c| / 2 := by
        dsimp only [δ]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (show 0 < 2 * (m + 1) by positivity)).mpr
        rw [show |c| / 2 * (2 * (m + 1)) = |c| * (m + 1) by ring]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg c)
      exact hh.trans (add_le_add_left hle _)
  rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => by rw [hg0 x hx, mul_zero])]

lemma harmonic_of_finite {n : ℕ} {f : Space n → ℝ} {u : PosTime → Space n → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : IsC12 u) (hfin : cost f u < ⊤) :
    ∀ x, Laplacian.laplacian f x = 0 :=
  pairing_separates (lap_cont hf) (fun _ hg hc => cost_pairing_zero hf hu hfin hg hc)

end OMA.S_mo_363229

open OMA.S_mo_363229 in
theorem OMA.solution : type_of% @OMA.S_mo_363229.main := by
  intro n f hf u
  constructor
  · rintro ⟨hu, hfin, hmin⟩
    have hh := harmonic_of_finite hf hu hfin
    have hle := hmin (show (fun (_ : PosTime) x => f x) ∈ {v | IsC12 v} from stationary_admissible hf)
    change cost f u ≤ cost f (fun _ x => f x) at hle
    rw [harmonic_cost_zero hh] at hle
    exact ⟨hh, zero_cost_eq hf.continuous hu (le_antisymm hle zero_le)⟩
  · rintro ⟨hh, rfl⟩
    have hz := harmonic_cost_zero hh
    refine ⟨stationary_admissible hf, hz ▸ ENNReal.zero_lt_top, ?_⟩
    intro v hv
    change cost f (fun _ x => f x) ≤ cost f v
    rw [hz]
    exact zero_le