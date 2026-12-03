import OMAStatements.S_mo_412026

open Set MeasureTheory Filter
open scoped Topology ENNReal Pointwise

namespace OMA.Fat

abbrev P := ℝ × ℝ
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev I := ↥unitInterval
abbrev Q : Set P := Icc (-1) 4 ×ˢ Icc 0 1
abbrev Bits := ℕ → Fin 2

lemma image_preimage_symm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : Set X) : e '' s = e.symm ⁻¹' s := by
  ext y
  exact ⟨fun ⟨x,hx,h⟩ => by simpa [← h] using hx, fun h => ⟨e.symm y,h,e.apply_symm_apply _⟩⟩

noncomputable def peL : P ≃L[ℝ] E :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans (ContinuousLinearEquiv.piFinTwo ℝ (fun _ : Fin 2 => ℝ))).symm
noncomputable abbrev pe := peL.toHomeomorph
lemma pePres : MeasurePreserving pe.symm (volume : Measure E) (volume : Measure P) :=
  (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

lemma Q_compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc
lemma Q_interior : (interior Q).Nonempty := by
  rw [interior_prod_eq, interior_Icc, interior_Icc]
  exact ⟨(0,1/2), by norm_num⟩
lemma Q_convex : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)

lemma Q_ball : Nonempty (↥Q ≃ₜ ↥(Metric.closedBall (0 : E) 1)) := by
  let S := pe '' Q
  have hc : IsCompact S := Q_compact.image pe.continuous
  have hconv : Convex ℝ S := Q_convex.linear_image peL.toLinearEquiv.toLinearMap
  have hi : (interior S).Nonempty := pe.image_interior Q ▸ Q_interior.image pe
  obtain ⟨h, -, hs, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hi hc.isBounded
  rw [hc.isClosed.closure_eq] at hs
  exact ⟨(pe.image Q).trans ((h.image S).trans (Homeomorph.setCongr hs))⟩

lemma frontQ {p : P} : p ∈ frontier Q ↔ p ∈ Q ∧
    (p.1 = -1 ∨ p.1 = 4 ∨ p.2 = 0 ∨ p.2 = 1) := by
  rw [frontier, Q_compact.isClosed.closure_eq, interior_prod_eq, interior_Icc, interior_Icc]
  simp only [Set.mem_sdiff, mem_prod, mem_Ioo, mem_Icc]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,h⟩
    refine ⟨⟨⟨a,b⟩,⟨c,d⟩⟩, ?_⟩
    rcases a.eq_or_lt with e|e; · exact Or.inl e.symm
    rcases b.eq_or_lt with f|f; · exact Or.inr (Or.inl f)
    rcases c.eq_or_lt with j|j; · exact Or.inr (Or.inr (Or.inl j.symm))
    rcases d.eq_or_lt with k|k; · exact Or.inr (Or.inr (Or.inr k))
    exact (h ⟨⟨e,f⟩,⟨j,k⟩⟩).elim
  · rintro ⟨h, hb⟩
    refine ⟨h, ?_⟩
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    rcases hb with h|h|h|h <;> linarith

lemma circle_not_contractible : ¬ ContractibleSpace Circle := by
  intro hc
  letI := hc
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  letI := e.contractibleSpace
  let g := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupEquiv
    (x := (0 : AddCircle (1 : ℝ))) ⟨0, by simp⟩
  let u : AddSubgroup.zmultiples (1 : ℝ) := ⟨1, AddSubgroup.mem_zmultiples _⟩
  have he : (1 : (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))ᵐᵒᵖ) = MulOpposite.op (Multiplicative.ofAdd u) := by
    simpa only [MulEquiv.apply_symm_apply] using congrArg g (Subsingleton.elim (g.symm 1) (g.symm (MulOpposite.op (Multiplicative.ofAdd u))))
  exact zero_ne_one (congrArg (fun x : (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))ᵐᵒᵖ => ((Multiplicative.toAdd x.unop : AddSubgroup.zmultiples (1 : ℝ)) : ℝ)) he)

lemma retract_contractible {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] (i : C(Y,X)) (r : C(X,Y)) (h : r.comp i = ContinuousMap.id Y) :
    ContractibleSpace Y := by
  apply (contractible_iff_id_nullhomotopic Y).mpr
  simpa [h] using ((id_nullhomotopic X).comp_right r).comp_left i

lemma not_contractible_puncture {S : Set ℂ} {p : ℂ} (hp : p ∈ interior S) :
    ¬ ContractibleSpace (↥(S \ {p})) := by
  intro hc
  letI := hc
  obtain ⟨ε, hε, hS⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let d := ε / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hz (z : Circle) : ‖d • (z : ℂ)‖ = d := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, Circle.norm_coe, mul_one]
  let i : C(Circle, ↥(S \ {p})) := ⟨fun z => ⟨p + d • (z : ℂ), by
    refine ⟨hS ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hz]; dsimp [d]; linarith
    · simp only [mem_singleton_iff]; intro H
      have hzero : d • (z : ℂ) = 0 := add_left_cancel (H.trans (add_zero _).symm)
      simpa [hzero] using (hz z).trans_ne hd.ne'⟩, by fun_prop⟩
  have hnorm (x : ↥(S \ {p})) : ‖x.val - p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr x.property.2)
  let r : C(↥(S \ {p}), Circle) := ⟨fun x => ⟨(‖x.val - p‖)⁻¹ • (x.val - p), by
    change (‖x.val - p‖)⁻¹ • (x.val - p) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (hnorm x)]⟩, by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.sub continuous_const).norm.inv₀ hnorm |>.smul (continuous_subtype_val.sub continuous_const)⟩
  apply circle_not_contractible (retract_contractible i r ?_)
  ext z
  change (‖p + d • (z : ℂ) - p‖)⁻¹ • (p + d • (z : ℂ) - p) = (z : ℂ)
  rw [add_sub_cancel_left, hz, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]

lemma puncture_boundary_contractible {S : Set P} (hS : Convex ℝ S) (hInt : (interior S).Nonempty)
    {p : P} (hp : p ∉ interior S) : ContractibleSpace (↥(S \ {p})) := by
  obtain ⟨x, hx⟩ := hInt
  have hx' : x ∈ S \ {p} := ⟨interior_subset hx, fun e => hp ((mem_singleton_iff.mp e) ▸ hx)⟩
  apply StarConvex.contractibleSpace (x := x) _ ⟨x, hx'⟩
  intro y hy a b ha hb hab
  refine ⟨hS hx'.1 hy.1 ha hb hab, ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · have : b = 1 := by linarith
    simpa [this] using hy.2
  · intro e
    apply hp
    rw [← mem_singleton_iff.mp e]
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    apply mem_interior_iff_mem_nhds.mpr
    apply Metric.mem_nhds_iff.mpr
    refine ⟨a*ε, by positivity, fun z hz => ?_⟩
    let w := x + a⁻¹ • (z - (a • x + b • y))
    have he : a • w + b • y = z := by
      change a • (x + a⁻¹ • (z - (a • x + b • y))) + b • y = z
      rw [smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      abel
    rw [← he]
    apply hS (hεS ?_) hy.1 ha.le hb hab
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    change ‖x + a⁻¹ • (z - (a • x + b • y)) - x‖ < ε
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul]
    exact (div_lt_iff₀ ha).mpr (by rwa [mul_comm])

lemma preserve_front (e : ↥Q ≃ₜ ↥Q) (x : ↥Q) (hx : x.val ∈ frontier Q) : (e x).val ∈ frontier Q := by
  let a := Complex.equivRealProdCLM.symm.toHomeomorph
  let S := a '' Q
  rw [frontier, Q_compact.isClosed.closure_eq] at hx ⊢
  refine ⟨(e x).property, fun h => ?_⟩
  have hya : a (e x).val ∈ interior S := by rw [← a.image_interior]; exact mem_image_of_mem _ h
  have hp : (↥(Q \ {(e x).val})) ≃ₜ ↥(S \ {a (e x).val}) := a.subtype (fun y => by
    simp [S, image_preimage_symm, a.injective.eq_iff])
  let hd (p : ↥Q) : (↥(Q \ {p.val})) ≃ₜ ↥({p}ᶜ : Set ↥Q) :=
    ⟨⟨fun q => ⟨⟨q.val,q.property.1⟩, fun h => q.property.2 (congrArg Subtype.val h)⟩,
      fun q => ⟨q.val.val, q.val.property, fun h => q.property (Subtype.ext h)⟩,
      by intro q; rfl, by intro q; rfl⟩, by fun_prop, by fun_prop⟩
  let e' : ↥({x}ᶜ : Set ↥Q) ≃ₜ ↥({e x}ᶜ : Set ↥Q) := e.subtype (fun z => by simp [e.injective.eq_iff])
  letI := puncture_boundary_contractible Q_convex Q_interior hx.2
  exact not_contractible_puncture hya (hp.symm.trans ((hd (e x)).trans (e'.symm.trans (hd x).symm))).contractibleSpace

noncomputable def digits9 (a b : Bits) : ℕ → Fin 9 :=
  fun i => ⟨(a i).val + 2 * (b i).val, by have := (a i).isLt; have := (b i).isLt; omega⟩

noncomputable def enc (a : Bits) : ℝ := Real.ofDigits (digits9 a 0)

lemma digit_bound (d : ℕ → Fin 9) (hd : ∀ i, (d i).val ≤ 3) : Real.ofDigits d ≤ 1/2 := by
  have he : Real.ofDigits (fun _ => Fin.last 8) = 1 := Real.ofDigits_const_last_eq_one 8
  have h := (Real.summable_ofDigitsTerm (digits := d)).tsum_le_tsum
    (g := fun i => (1/2 : ℝ) * Real.ofDigitsTerm (fun _ => Fin.last 8) i) (fun i => by
      simp only [Real.ofDigitsTerm, Fin.val_last, Nat.cast_ofNat]
      have hi : ((d i).val : ℝ) ≤ 3 := by exact_mod_cast hd i
      rw [← mul_assoc]
      gcongr <;> norm_num at * <;> linarith)
    ((Real.summable_ofDigitsTerm (digits := fun _ => Fin.last 8)).mul_left _)
  rw [tsum_mul_left] at h
  change Real.ofDigits d ≤ (1/2 : ℝ) * Real.ofDigits (fun _ => Fin.last 8) at h
  rw [he, mul_one] at h
  exact h

lemma digits9_unique (a b : ℕ → Fin 9) (ha : ∀ i, (a i).val ≤ 3)
    (hb : ∀ i, (b i).val ≤ 3) (h : Real.ofDigits a = Real.ofDigits b) : a = b := by
  have step (d : ℕ → Fin 9) : 9 * Real.ofDigits d = (d 0).val + Real.ofDigits (fun i => d (i + 1)) := by
    rw [Real.ofDigits_eq_sum_add_ofDigits d 1]
    simp [Real.ofDigitsTerm]
    ring
  have first (a b : ℕ → Fin 9) (ha : ∀ i, (a i).val ≤ 3)
      (hb : ∀ i, (b i).val ≤ 3) (h : Real.ofDigits a = Real.ofDigits b) : a 0 = b 0 := by
    apply Fin.ext
    have H := congrArg (9 * ·) h
    rw [step, step] at H
    have ha₁ := digit_bound (fun i => a (i+1)) (fun i => ha _)
    have hb₁ := digit_bound (fun i => b (i+1)) (fun i => hb _)
    have ha₀ := Real.ofDigits_nonneg (fun i => a (i+1))
    have hb₀ := Real.ofDigits_nonneg (fun i => b (i+1))
    by_contra hh
    obtain hh | hh := lt_or_gt_of_ne hh
    · have hl : ((a 0).val : ℝ) + 1 ≤ (b 0).val := by exact_mod_cast hh
      linarith
    · have hl : ((b 0).val : ℝ) + 1 ≤ (a 0).val := by exact_mod_cast hh
      linarith
  funext n
  induction n generalizing a b with
  | zero => exact first a b ha hb h
  | succ n ih =>
    apply ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i => ha _) (fun i => hb _)
    have H := congrArg (9 * ·) h
    rw [step, step, first a b ha hb h] at H
    linarith

lemma enc_sum (a b : Bits) : enc a + 2 * enc b = Real.ofDigits (digits9 a b) := by
  unfold enc Real.ofDigits
  rw [← tsum_mul_left, ← Summable.tsum_add Real.summable_ofDigitsTerm (Real.summable_ofDigitsTerm.mul_left _)]
  congr 1
  funext i
  simp [digits9, Real.ofDigitsTerm]
  ring

lemma enc_sum_inj {a b a' b' : Bits} (h : enc a + 2 * enc b = enc a' + 2 * enc b') : a = a' ∧ b = b' := by
  rw [enc_sum, enc_sum] at h
  have hd (a b : Bits) (i : ℕ) : (digits9 a b i).val ≤ 3 := by
    change (a i).val + 2 * (b i).val ≤ 3
    have := (a i).isLt; have := (b i).isLt; omega
  have H := digits9_unique _ _ (hd _ _) (hd _ _) h
  have Hi (i : ℕ) : (a i).val = (a' i).val ∧ (b i).val = (b' i).val := by
    have e := congrArg (fun d : ℕ → Fin 9 => (d i).val) H
    change (a i).val + 2 * (b i).val = (a' i).val + 2 * (b' i).val at e
    have := (a i).isLt; have := (b i).isLt; have := (a' i).isLt; have := (b' i).isLt
    omega
  exact ⟨funext fun i => Fin.ext (Hi i).1, funext fun i => Fin.ext (Hi i).2⟩

lemma enc_cts : Continuous enc := by
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := fun j : Fin 2 => digits9 (fun _ => j) 0 i)).comp (continuous_apply i)

lemma graphFun : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧
    ∀ a b : Bits, g (enc a + 2 * enc b) = 2 * enc b := by
  let f : Bits × Bits → ℝ := fun p => enc p.1 + 2 * enc p.2
  have hf : Continuous f := (enc_cts.comp continuous_fst).add (continuous_const.mul (enc_cts.comp continuous_snd))
  have hi : Function.Injective f := fun p q h => Prod.ext (enc_sum_inj h).1 (enc_sum_inj h).2
  let v : C(Bits × Bits, ℝ) := ⟨fun p => 2 * enc p.2, continuous_const.mul (enc_cts.comp continuous_snd)⟩
  obtain ⟨j,hj⟩ := v.exists_extension' (hf.isClosedEmbedding hi)
  refine ⟨fun x => max 0 (j x), continuous_const.max j.continuous, fun _ => le_max_left _ _, fun a b => ?_⟩
  have h : j (enc a + 2 * enc b) = 2 * enc b := congrFun hj (a,b)
  change max 0 (j (enc a + 2 * enc b)) = 2 * enc b
  rw [h]
  exact max_eq_right (mul_nonneg (by norm_num) (Real.ofDigits_nonneg (digits9 b 0)))

lemma existsThinMeasure (f : Bits → ℝ) (hf : Continuous f) (hi : Function.Injective f) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ (range f)ᶜ = 0 := by
  let D := fun x : ℝ => Real.digits x 2
  let η := (volume : Measure ℝ).restrict (Ico 0 1)
  have hD : Measurable D := by
    apply measurable_pi_lambda
    intro i
    unfold D Real.digits
    exact (measurable_of_countable (fun n : ℕ => Fin.ofNat 2 n)).comp ((measurable_id.mul_const _).nat_floor)
  have hη : IsProbabilityMeasure η := ⟨by simp [η, Real.volume_Ico]⟩
  let φ := f ∘ D
  have hφ := hf.measurable.comp hD
  refine ⟨η.map φ, ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ]; exact hη.measure_univ⟩,
    ⟨fun x => ?_⟩, ?_⟩
  · rw [Measure.map_apply hφ (measurableSet_singleton _), Measure.restrict_apply (hφ (measurableSet_singleton _))]
    apply Set.Subsingleton.measure_zero
    intro y hy z hz
    have he : φ y = φ z := (mem_singleton_iff.mp hy.1).trans (mem_singleton_iff.mp hz.1).symm
    simpa [φ, D, Real.ofDigits_digits (by decide : 1 < 2) hy.2,
      Real.ofDigits_digits (by decide : 1 < 2) hz.2] using congrArg Real.ofDigits (hi he)
  · rw [Measure.map_apply hφ (isCompact_range hf).isClosed.measurableSet.compl]
    convert measure_empty (μ := η) using 2
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
    exact not_not_intro ⟨D x, rfl⟩

lemma cdf_cont (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (fun x => μ.real (Iic x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ENNReal.continuousAt_toReal (measure_ne_top μ _) |>.tendsto.comp
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 x) measurableSet_Iic (fun _ => measurableSet_Iic)
  have hx : ∀ᵐ y ∂μ, y ≠ x := by rw [ae_iff]; simp
  filter_upwards [hx] with y hy
  rcases lt_or_gt_of_ne hy with h | h
  · filter_upwards [eventually_gt_nhds h] with z hz
    exact iff_of_true hz.le h.le
  · filter_upwards [eventually_lt_nhds h] with z hz
    exact iff_of_false hz.not_ge h.not_ge

noncomputable def thickIso (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] : ℝ ≃o ℝ := by
  let f := fun x => x + μ.real (Iic x)
  have hf : Continuous f := continuous_id.add (cdf_cont μ)
  have hm : StrictMono f := fun x y hxy => add_lt_add_of_lt_of_le hxy
    (measureReal_mono (Iic_subset_Iic.mpr hxy.le))
  have hs : Function.Surjective f := by
    intro y
    have h₁ : f (y - μ.real univ) ≤ y := by
      have h : μ.real (Iic (y - μ.real univ)) ≤ μ.real univ := measureReal_mono (subset_univ _)
      dsimp [f]; linarith
    have h₂ : y ≤ f y := by have := measureReal_nonneg (μ := μ) (s := Iic y); dsimp [f]; linarith
    exact intermediate_value_Icc (by linarith [measureReal_nonneg (μ := μ) (s := univ)]) hf.continuousOn ⟨h₁,h₂⟩ |>.elim (fun x hx => ⟨x,hx.2⟩)
  exact StrictMono.orderIsoOfSurjective f hm hs

noncomputable abbrev thick (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] := (thickIso μ).toHomeomorph

lemma thick_measure (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Measure.map (thick μ).symm volume = volume + μ := by
  haveI : IsLocallyFiniteMeasure (volume + μ) := ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, by
    rw [Measure.add_apply]; exact ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, measure_lt_top μ _⟩⟩⟩
  symm
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [Measure.map_apply (thick μ).symm.continuous.measurable measurableSet_Ioc]
  have he : (thick μ).symm ⁻¹' Ioc a b = Ioc (thick μ a) (thick μ b) := by
    change ((thickIso μ).symm : ℝ → ℝ) ⁻¹' Ioc a b = _
    rw [OrderIso.preimage_Ioc]
    rfl
  rw [he, Measure.add_apply, Real.volume_Ioc, Real.volume_Ioc]
  symm
  change ENNReal.ofReal (b + μ.real (Iic b) - (a + μ.real (Iic a))) = ENNReal.ofReal (b-a) + μ (Ioc a b)
  have h := measureReal_sdiff (μ := μ) (Iic_subset_Iic.mpr hab.le) measurableSet_Iic (measure_ne_top μ _)
  rw [Iic_sdiff_Iic] at h
  rw [show b + μ.real (Iic b) - (a + μ.real (Iic a)) = (b - a) + (μ.real (Iic b) - μ.real (Iic a)) by ring,
    ← h, ENNReal.ofReal_add (sub_nonneg.mpr hab.le) measureReal_nonneg, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]

lemma pullback (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    Measure.map (((thick μ).prodCongr (thick ν)).trans pe).symm volume = (volume + μ).prod (volume + ν) := by
  rw [← thick_measure μ, ← thick_measure ν, Measure.map_prod_map _ _ (thick μ).symm.continuous.measurable (thick ν).symm.continuous.measurable]
  change Measure.map (Prod.map (thick μ).symm (thick ν).symm ∘ pe.symm) volume = _
  rw [← Measure.map_map (by fun_prop : Measurable (Prod.map (thick μ).symm (thick ν).symm)) pePres.measurable, pePres.map_eq]
  rfl

lemma measureImage (e : P ≃ₜ E) (M : Measure P) (hm : Measure.map e.symm volume = M)
    {S : Set P} (hs : IsClosed S) : volume (e '' S) = M S := by
  rw [← hm, Measure.map_apply e.symm.continuous.measurable hs.measurableSet, image_preimage_symm]

lemma levelTranslate {f : ℝ → ℝ} (hf : Measurable f) (μ : Measure ℝ) [NullSingletonClass μ]
    (c : ℝ) : ∀ᵐ x ∂μ, (volume : Measure ℝ) {y | f (x+y) = x + c} = 0 := by
  let A := {a : ℝ | 0 < (volume : Measure ℝ) {y | f y = a}}
  have ha : A.Countable := Measure.countable_meas_level_set_pos hf
  have hb : ((fun x : ℝ => x + c) ⁻¹' A).Countable := ha.preimage (fun x y h => add_right_cancel h)
  have hb' : ∀ᵐ x ∂μ, x ∉ (fun x : ℝ => x + c) ⁻¹' A := by
    rw [ae_iff]
    convert hb.measure_zero μ using 2
    ext x
    simp
  filter_upwards [hb'] with x hx
  have hs : MeasurableSet {y | f y = x + c} := hf (measurableSet_singleton _)
  rw [show {y : ℝ | f (x+y) = x + c} = (fun y : ℝ => x + y) ⁻¹' {y | f y = x + c} from rfl,
    (measurePreserving_add_left volume x).measure_preimage hs.nullMeasurableSet]
  exact nonpos_iff_eq_zero.mp (not_lt.mp hx)

lemma graph_meas {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    MeasurableSet {p : P | p.2 = g (p.1 + p.2) + t} := by
  apply measurableSet_eq_fun measurable_snd
  fun_prop

lemma graph_mixedL {g : ℝ → ℝ} (hg : Continuous g) (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] (t : ℝ) :
    (μ.prod volume) {p : P | p.2 = g (p.1 + p.2) + t} = 0 := by
  rw [Measure.prod_apply (graph_meas hg t)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [levelTranslate (f := fun x => x - g x) (continuous_id.sub hg).measurable μ t] with x hx
  change volume ((Prod.mk x) ⁻¹' {p : P | p.2 = g (p.1 + p.2) + t}) = 0
  convert hx using 2
  ext y
  simp only [mem_preimage, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

lemma graph_mixedR {g : ℝ → ℝ} (hg : Continuous g) (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] (t : ℝ) :
    (volume.prod μ) {p : P | p.2 = g (p.1 + p.2) + t} = 0 := by
  rw [Measure.prod_apply_symm (graph_meas hg t)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [levelTranslate hg.measurable μ (-t)] with x hx
  change volume ((fun y : ℝ => (y,x)) ⁻¹' {p : P | p.2 = g (p.1 + p.2) + t}) = 0
  convert hx using 2
  ext y
  simp only [mem_preimage, mem_ofPred_eq, add_comm y x]
  constructor <;> intro h <;> linarith

lemma graph_zero {g : ℝ → ℝ} (hg : Continuous g) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (t : ℝ) (ht : (μ.prod ν) {p : P | p.2 = g (p.1 + p.2) + t} = 0) :
    ((volume + μ).prod (volume + ν)) {p : P | p.2 = g (p.1 + p.2) + t} = 0 := by
  rw [Measure.prod_add, Measure.add_prod, Measure.add_prod]
  simp [Measure.add_apply, ht, graph_mixedL hg μ t, graph_mixedL hg volume t, graph_mixedR hg ν t]

lemma nullSides (μ ν : Measure ℝ) [SFinite ν] [NullSingletonClass ν] (c : ℝ) :
    (μ.prod ν) {p : P | p.1 + p.2 = c} = 0 := by
  have hs : MeasurableSet {p : P | p.1 + p.2 = c} := isClosed_eq (continuous_fst.add continuous_snd) continuous_const |>.measurableSet
  rw [Measure.prod_apply hs]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact Eventually.of_forall fun x => by
    change ν ((Prod.mk x) ⁻¹' {p : P | p.1+p.2=c}) = 0
    rw [show (Prod.mk x) ⁻¹' {p : P | p.1+p.2=c} = {c-x} by ext y; simp [eq_sub_iff_add_eq, add_comm]]
    exact measure_singleton _

noncomputable def chart (g : ℝ → ℝ) (hgc : Continuous g) (hg : ∀ x, 0 ≤ g x) (t : I) : P ≃ₜ P := by
  let b := fun x => g x + (t : ℝ) + 1
  have hb (x : ℝ) : 0 < b x := by dsimp [b]; linarith [hg x, t.property.1]
  refine ⟨⟨fun p => (p.1 - (p.2 * b p.1 - 1), p.2 * b p.1 - 1),
    fun p => (p.1 + p.2, (p.2 + 1) / b (p.1 + p.2)), ?_, ?_⟩, ?_, ?_⟩
  · intro p
    have e : p.1 - (p.2 * b p.1 - 1) + (p.2 * b p.1 - 1) = p.1 := by ring
    simp only [e]
    congr 1
    field_simp [(hb p.1).ne']
    ring
  · intro p
    have e : (p.2 + 1) / b (p.1 + p.2) * b (p.1 + p.2) - 1 = p.2 := by field_simp [(hb _).ne']; ring
    simp [e]
  · dsimp [b]; fun_prop
  · have hc : Continuous b := by dsimp [b]; fun_prop
    exact (continuous_fst.add continuous_snd).prodMk
      ((continuous_snd.add continuous_const).div (hc.comp (continuous_fst.add continuous_snd)) (fun p => (hb _).ne'))

lemma joint_chart (g : ℝ → ℝ) (hgc : Continuous g) (hg : ∀ x, 0 ≤ g x) :
    Continuous (fun q : P × I => chart g hgc hg q.2 q.1) := by
  change Continuous (fun q : P × I => (q.1.1 - (q.1.2 * (g q.1.1 + (q.2 : ℝ) + 1) - 1), q.1.2 * (g q.1.1 + (q.2 : ℝ) + 1) - 1))
  fun_prop

lemma chart_mem {g : ℝ → ℝ} (hgc : Continuous g) (hg : ∀ x, 0 ≤ g x) (t : I) (p : P) :
    p ∈ chart g hgc hg t '' Q ↔ p.1 + p.2 ∈ Icc (-1) 4 ∧ -1 ≤ p.2 ∧ p.2 ≤ g (p.1 + p.2) + (t : ℝ) := by
  rw [image_preimage_symm]
  change (_ ∧ 0 ≤ (p.2 + 1) / (g (p.1 + p.2) + (t : ℝ) + 1) ∧ (p.2 + 1) / (g (p.1 + p.2) + (t : ℝ) + 1) ≤ 1) ↔ _
  have hb : 0 < g (p.1 + p.2) + (t : ℝ) + 1 := by linarith [hg (p.1 + p.2), t.property.1]
  rw [le_div_iff₀ hb, div_le_iff₀ hb, zero_mul, one_mul]
  constructor <;> rintro ⟨h,h₁,h₂⟩ <;> exact ⟨h, by linarith, by linarith⟩

lemma regionCont (M : Measure P) (g : ℝ → ℝ) (S : I → Set P)
    (hs : ∀ t p, p ∈ S t ↔ p.1+p.2 ∈ Icc (-1) 4 ∧ -1 ≤ p.2 ∧ p.2 ≤ g (p.1+p.2)+(t:ℝ))
    (hm : ∀ t, MeasurableSet (S t)) (hf : M (S 1) ≠ ⊤)
    (ha : ∀ t : I, t ≠ 0 → M {p : P | p.2 = g (p.1+p.2)+(t:ℝ)} = 0) :
    Continuous (fun t => M (S t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_measure_of_ae_tendsto_indicator (𝓝 t) (hm t) hm (hm 1) hf
    (Eventually.of_forall fun u p hp => by
      obtain ⟨h₁,h₂,h₃⟩ := (hs u p).mp hp
      exact (hs 1 p).mpr ⟨h₁,h₂, by linarith [u.property.2, show ((1:I):ℝ) = 1 from rfl]⟩)
  have hB : ∀ᵐ p ∂M, p.2 = g (p.1+p.2)+(t:ℝ) → t = 0 := by
    by_cases h : t = 0
    · exact Eventually.of_forall fun _ _ => h
    · rw [ae_iff]
      convert ha t h using 2
      ext x
      simp [h]
  filter_upwards [hB] with p hp
  have cont : Continuous (fun u : I => g (p.1+p.2)+(u:ℝ)) := continuous_const.add continuous_subtype_val
  simp only [hs]
  rcases lt_trichotomy p.2 (g (p.1+p.2)+(t:ℝ)) with h|h|h
  · have h' : ∀ᶠ u : I in 𝓝 t, p.2 < g (p.1+p.2)+(u:ℝ) := cont.continuousAt (isOpen_Ioi.mem_nhds h)
    filter_upwards [h'] with u hu
    rw [eq_true hu.le, eq_true h.le]
  · have ht := hp h
    subst t
    exact Eventually.of_forall fun u => by
      have he : p.2 ≤ g (p.1+p.2)+(u:ℝ) := by linarith [u.property.1, show ((0:I):ℝ) = 0 from rfl]
      rw [eq_true he, eq_true h.le]
  · have h' : ∀ᶠ u : I in 𝓝 t, g (p.1+p.2)+(u:ℝ) < p.2 := cont.continuousAt (isOpen_Iio.mem_nhds h)
    filter_upwards [h'] with u hu
    rw [eq_false hu.not_ge, eq_false h.not_ge]

lemma raw_family : ∃ F : I → P ≃ₜ E,
    Continuous (fun p : P × I => F p.2 p.1) ∧ Continuous (fun t => volume (F t '' Q)) ∧
    volume (F 0 '' frontier Q) ≠ 0 ∧ volume (F 1 '' frontier Q) = 0 := by
  obtain ⟨g,hgc,hg,henc⟩ := graphFun
  obtain ⟨μ,hμ,hμa,hμs⟩ := existsThinMeasure enc enc_cts
    (fun a b h => (enc_sum_inj (b := (0 : Bits)) (b' := (0 : Bits)) (congrArg (· + 2 * enc 0) h)).1)
  obtain ⟨ν,hν,hνa,hνs⟩ := existsThinMeasure (fun a => 2 * enc a) (continuous_const.mul enc_cts)
    (fun a b h => (enc_sum_inj (a := (0 : Bits)) (a' := (0 : Bits)) (congrArg (enc 0 + ·) h)).2)
  haveI : NullSingletonClass (volume + ν) := ⟨fun x => by simp [Measure.add_apply]⟩
  let H := ((thick μ).prodCongr (thick ν)).trans pe
  let M := (volume + μ).prod (volume + ν)
  let T := chart g hgc hg
  let F := fun t => (T t).trans H
  have hM (s : Set P) (hs : IsClosed s) : volume (H '' s) = M s := measureImage H M (pullback μ ν) hs
  have hK (t : I) : IsCompact (T t '' Q) := Q_compact.image (T t).continuous
  have hW (t : I) (s : Set P) (hs : IsClosed s) : volume (F t '' s) = M (T t '' s) := by
    rw [show F t '' s = H '' (T t '' s) by rw [image_image]; rfl]
    exact hM _ ((T t).isClosedMap _ hs)
  have hA (t : I) (ht : t ≠ 0) : M {p : P | p.2 = g (p.1+p.2)+(t:ℝ)} = 0 := by
    apply graph_zero hgc
    apply measure_mono_null _ (Measure.measure_prod_compl_eq_zero hμs hνs)
    rintro ⟨x,y⟩ hp ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    change 2 * enc b = g (enc a + 2 * enc b) + (t:ℝ) at hp
    rw [henc] at hp
    apply ht
    apply Subtype.ext
    change (t:ℝ) = 0
    linarith
  refine ⟨F,H.continuous.comp (joint_chart g hgc hg), ?_, ?_, ?_⟩
  · simp_rw [hW _ _ Q_compact.isClosed]
    exact regionCont M g (fun t => T t '' Q) (chart_mem hgc hg) (fun t => (hK t).isClosed.measurableSet)
      (by rw [← hW _ _ Q_compact.isClosed]; exact (Q_compact.image (F 1).continuous).measure_ne_top) hA
  · rw [hW _ _ isClosed_frontier]
    intro hz
    have hsub : range enc ×ˢ range (fun a => 2 * enc a) ⊆ T 0 '' frontier Q := by
      rintro ⟨x,y⟩ ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
      have h₁ : 0 ≤ enc a := Real.ofDigits_nonneg _
      have h₂ : enc a ≤ 1 := Real.ofDigits_le_one _
      have h₃ : 0 ≤ enc b := Real.ofDigits_nonneg _
      have h₄ : enc b ≤ 1 := Real.ofDigits_le_one _
      refine ⟨(enc a + 2 * enc b,1), frontQ.mpr ⟨⟨⟨by linarith,by linarith⟩,by norm_num⟩,Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩
      change ((enc a + 2 * enc b) - (1 * (g (enc a + 2 * enc b) + 0 + 1) - 1),
        1 * (g (enc a + 2 * enc b) + 0 + 1) - 1) = (enc a, 2 * enc b)
      rw [henc]
      congr 1 <;> ring
    have hl (ρ : Measure ℝ) : ρ ≤ volume + ρ := by
      intro s
      rw [Measure.add_apply]
      exact le_add_left le_rfl
    have hle : μ.prod ν ≤ M := Measure.prod_mono (hl μ) (hl ν)
    have hz' := measure_mono_null hsub hz
    have hab : (μ.prod ν) (range enc ×ˢ range (fun a => 2 * enc a)) = 1 := by
      have hs : MeasurableSet (range enc ×ˢ range (fun a => (2:ℝ) * enc a)) := ((isCompact_range enc_cts).prod
        (isCompact_range (continuous_const.mul enc_cts : Continuous (fun a => (2:ℝ) * enc a)))).isClosed.measurableSet
      have h := measure_add_measure_compl (μ := μ.prod ν) hs
      rw [Measure.measure_prod_compl_eq_zero hμs hνs, add_zero, measure_univ] at h
      exact h
    have h := hle (range enc ×ˢ range (fun a => 2 * enc a))
    rw [hab,hz'] at h
    exact (not_le_of_gt zero_lt_one) h
  · rw [hW _ _ isClosed_frontier]
    let U : Set P := {p | p.1+p.2 = -1} ∪ {p | p.1+p.2 = 4} ∪ {p | p.2 = -1} ∪ {p | p.2 = g (p.1+p.2) + ((1:I):ℝ)}
    have hbot : M {p : P | p.2 = -1} = 0 := by
      rw [show {p : P | p.2 = -1} = univ ×ˢ ({-1} : Set ℝ) by ext p; simp]
      dsimp [M]
      rw [Measure.prod_prod, measure_singleton, mul_zero]
    have hU : M U = 0 := measure_union_null (measure_union_null (measure_union_null
      (nullSides (volume+μ) (volume+ν) (-1)) (nullSides (volume+μ) (volume+ν) 4)) hbot) (hA 1 (by norm_num))
    apply measure_mono_null _ hU
    rintro p ⟨q,hq,rfl⟩
    have he : (T 1 q).1 + (T 1 q).2 = q.1 := by
      change q.1 - (q.2 * (g q.1 + 1 + 1)-1) + (q.2 * (g q.1 + 1 + 1)-1) = q.1
      ring
    change ((((T 1 q).1 + (T 1 q).2 = -1 ∨ (T 1 q).1 + (T 1 q).2 = 4) ∨ (T 1 q).2 = -1) ∨
      (T 1 q).2 = g ((T 1 q).1 + (T 1 q).2) + 1)
    rw [he]
    rcases (frontQ.mp hq).2 with h|h|h|h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · left; right
      change q.2 * (g q.1 + 1 + 1) - 1 = -1
      rw [h, zero_mul, zero_sub]
    · right
      change q.2 * (g q.1 + 1 + 1) - 1 = g q.1 + 1
      rw [h]
      ring

lemma normalize_family (F : I → P ≃ₜ E)
    (hc : Continuous (fun p : P × I => F p.2 p.1))
    (hv : Continuous (fun t => volume (F t '' Q))) :
    ∃ G : I → P ≃ₜ E, Continuous (fun p : P × I => G p.2 p.1) ∧
      G 0 = F 0 ∧ (∀ t, volume (G t '' Q) = volume (F 0 '' Q)) ∧
      (volume (G 1 '' frontier Q) = 0 ↔ volume (F 1 '' frontier Q) = 0) := by
  let v (t : I) := (volume (F t '' Q)).toReal
  have hfin (t : I) : volume (F t '' Q) ≠ ⊤ := (Q_compact.image (F t).continuous).measure_ne_top
  have hpos (t : I) : 0 < v t := by
    apply ENNReal.toReal_pos (ne_of_gt ?_) (hfin t)
    exact lt_of_lt_of_le (((F t).isOpenMap _ isOpen_interior).measure_pos volume (Q_interior.image (F t)))
      (measure_mono (image_mono interior_subset))
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t =>
    (ENNReal.continuousAt_toReal (hfin t)).tendsto.comp hv.continuousAt.tendsto
  let c := fun t => Real.sqrt (v 0 / v t)
  have cp (t : I) : 0 < c t := Real.sqrt_pos.mpr (div_pos (hpos _) (hpos _))
  have cc : Continuous c := (continuous_const.div cv fun t => (hpos t).ne').sqrt
  let G := fun t => (F t).trans (Homeomorph.smulOfNeZero (c t) (cp t).ne' : E ≃ₜ E)
  have hG : ∀ (t : I) (x : P), G t x = c t • F t x := fun _ _ => rfl
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · simp only [hG]; exact (cc.comp continuous_snd).smul hc
  · ext x
    rw [hG, show c 0 = 1 by simp [c, (hpos 0).ne'], one_smul]
  · intro t
    rw [show G t '' Q = c t • (F t '' Q) by simp [hG, image_image, ← image_smul]]
    rw [Measure.addHaar_smul_of_nonneg volume (cp t).le, finrank_euclideanSpace, Fintype.card_fin,
      Real.sq_sqrt (div_nonneg (hpos 0).le (hpos t).le), ← ENNReal.ofReal_toReal (hfin t),
      ← ENNReal.ofReal_mul (div_nonneg (hpos 0).le (hpos t).le)]
    change ENNReal.ofReal (v 0 / v t * v t) = _
    rw [div_mul_cancel₀ _ (hpos t).ne', ENNReal.ofReal_toReal (hfin 0)]
  · rw [show G 1 '' frontier Q = c 1 • (F 1 '' frontier Q) by simp [hG, image_image, ← image_smul]]
    rw [Measure.addHaar_smul_of_nonneg volume (cp 1).le, mul_eq_zero]
    simp [(cp 1).ne']

end OMA.Fat

open OMA.Fat

theorem OMA.solution : type_of% @OMA.S_mo_412026.main := by
  intro H
  obtain ⟨F,hc,hv,h₀,h₁⟩ := raw_family
  obtain ⟨G,hG,g0,hV,g1⟩ := normalize_family F hc hv
  have h0 : volume (G 0 '' frontier Q) ≠ 0 := g0.symm ▸ h₀
  have h1 := g1.mpr h₁
  let B : Set E := G 0 '' Q
  let Γ : ↥B × I → E := fun p => G p.2 ((G 0).symm p.1.val)
  have hΓ : Continuous Γ := hG.comp (((G 0).symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have rangeΓ (t : I) : range (fun x : ↥B => Γ (x,t)) = G t '' Q := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨z,hz,he⟩ := x.property
      exact ⟨z,hz,by simp [Γ, ← he]⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨G 0 z, ⟨z,hz,rfl⟩⟩, by simp [Γ]⟩
  letI : CompactSpace ↥B := isCompact_iff_compactSpace.mp (Q_compact.image (G 0).continuous)
  have hΓt (t : I) : IsHomeomorph (rangeFactorization (fun x : ↥B => Γ (x,t))) := by
    apply isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    have hc : Continuous (fun x : ↥B => Γ (x,t)) := hΓ.comp (continuous_id.prodMk continuous_const)
    have hh := hc.rangeFactorization
    refine ⟨hh, hh.isClosedMap, ⟨?_, rangeFactorization_surjective⟩⟩
    intro x y h
    exact Subtype.ext ((G 0).symm.injective ((G t).injective (congrArg Subtype.val h)))
  obtain ⟨Φ, -, -, hΦ⟩ := H 2 (by omega) B ⟨(G 0).image Q |>.symm.trans Q_ball.some⟩ Γ hΓ
    (by intro x; simp [Γ]) (fun t => ⟨hΓt t, by rw [rangeΓ, hV, ← g0]⟩)
  obtain ⟨hh,hr,hm⟩ := hΦ 1
  dsimp only at hh hr hm
  let e : ↥Q ≃ₜ ↥Q := ((G 0).image Q).trans
    ((IsHomeomorph.homeomorph _ hh).trans ((Homeomorph.setCongr (hr.trans (rangeΓ 1))).trans ((G 1).image Q).symm))
  let A : Set E := G 0 '' frontier Q
  have hAB : A ⊆ B := image_mono (by rw [frontier, Q_compact.isClosed.closure_eq]; exact sdiff_subset)
  have hA : IsClosed A := (G 0).isClosedMap _ isClosed_frontier
  have hmA := (hm A hAB hA.measurableSet.nullMeasurableSet).2
  apply h0
  rw [← hmA]
  apply measure_mono_null _ h1
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨z,hz,he⟩ := hx
  let zQ : ↥Q := ⟨z, (frontQ.mp hz).1⟩
  refine ⟨(e zQ).val, preserve_front e zQ hz, ?_⟩
  have hex : (G 0).image Q zQ = x := Subtype.ext he
  simp [e, IsHomeomorph.homeomorph_apply, hex]
  rfl
