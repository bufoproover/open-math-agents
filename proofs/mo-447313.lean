import OMAStatements.S_mo_447313

open MeasureTheory unitInterval Set Filter intervalIntegral
open scoped ContDiff Topology
namespace OMA.S_mo_447313

lemma square_prod : squareMeasure = (volume.restrict I).prod (volume.restrict I) :=
  (Measure.prod_restrict _ _).symm

lemma ae_slices {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂squareMeasure, P p) :
    ∀ᵐ x ∂(volume.restrict I), ∀ᵐ t ∂(volume.restrict I), P (t,x) := by
  rw [square_prod] at h
  have hs : ∀ᵐ p ∂((volume.restrict I).prod (volume.restrict I)), P p.swap :=
    (Measure.measurePreserving_swap (μ := volume.restrict I) (ν := volume.restrict I)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod hs

lemma ae_times {P : ℝ → Prop} (h : ∀ᵐ t ∂(volume.restrict I), P t) :
    ∀ᵐ p ∂squareMeasure, P p.1 := by
  rw [square_prod]
  exact Measure.quasiMeasurePreserving_fst.ae h

lemma mI : MeasurableSet I := isClosed_Icc.measurableSet

lemma dense_good {P : ℝ → Prop} (h : ∀ᵐ x ∂(volume.restrict I), P x) :
    I ⊆ closure {x ∈ I | P x} := by
  have hgood : ∀ᵐ x ∂(volume.restrict I), x ∈ {x ∈ I | P x} :=
    (ae_restrict_mem mI).and h
  have hh : Ioo (0 : ℝ) 1 ⊆ closure {x ∈ I | P x} := by
    intro x hx
    by_contra hn
    let U := (closure {x ∈ I | P x})ᶜ ∩ Ioo (0 : ℝ) 1
    have ho : IsOpen U := isClosed_closure.isOpen_compl.inter isOpen_Ioo
    have hm : x ∈ U := ⟨hn, hx⟩
    have hp : 0 < (volume : Measure ℝ) U := ho.measure_pos _ ⟨x, hm⟩
    have hUI : U ⊆ I := fun y hy => Ioo_subset_Icc_self hy.2
    have hnul : (volume.restrict I) U = 0 :=
      measure_mono_null (fun y hy hy' => hy.1 (subset_closure hy')) (ae_iff.mp hgood)
    rw [Measure.restrict_apply ho.measurableSet, inter_eq_left.mpr hUI] at hnul
    exact hp.ne' hnul
  have he : closure (Ioo (0 : ℝ) 1) = I := closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)
  have hh' := closure_minimal hh isClosed_closure
  rw [he] at hh'
  exact hh'

lemma subinterval_I {t : ℝ} (ht : t ∈ I) : uIcc 0 t ⊆ I := by
  rw [uIcc_of_le ht.1]
  exact Icc_subset_Icc le_rfl ht.2

lemma ac_primitive {u v : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u 0 1)
    (hd : ∀ᵐ t ∂(volume.restrict I), HasDerivWithinAt u (v t) I t) :
    ∀ t ∈ I, u t = u 0 + ∫ s in 0..t, v s := by
  intro t ht
  have hu' := hu.mono (by simpa [uIcc_of_le (zero_le_one' ℝ)] using subinterval_I ht)
  have hi := hu'.integral_deriv_eq_sub
  have hder := (ae_restrict_iff' mI).mp hd
  have hv : ∀ᵐ s : ℝ, s ∈ uIoc 0 t → deriv u s = v s := by
    filter_upwards [hder, (volume : Measure ℝ).ae_ne 1] with s hs' h1 hs''
    rw [uIoc_of_le ht.1] at hs''
    have hst : s < 1 := lt_of_le_of_ne (hs''.2.trans ht.2) h1
    have hsi : s ∈ I := ⟨hs''.1.le, hst.le⟩
    exact ((hs' hsi).hasDerivAt (mem_of_superset (Ioo_mem_nhds hs''.1 hst) Ioo_subset_Icc_self)).deriv
  rw [intervalIntegral.integral_congr_ae hv] at hi
  linarith

lemma udI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one

lemma space_ftc {u : ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u I) {x : ℝ} (hx : x ∈ I) :
    (∫ y in 0..x, iteratedDerivWithin 1 u I y) = u x - u 0 := by
  have hc := hu.continuousOn_iteratedDerivWithin (m := 1) (by simp) udI
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (hu.continuousOn.mono (subinterval_I hx)) _
    ((hc.mono (subinterval_I hx)).intervalIntegrable)
  intro y hy
  rw [min_eq_left hx.1, max_eq_right hx.1] at hy
  have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hx.2⟩
  have hnh : I ∈ 𝓝 y := mem_of_superset (isOpen_Ioo.mem_nhds hy') Ioo_subset_Icc_self
  rw [iteratedDerivWithin_one]
  exact (((hu.differentiableOn (by simp) y (Ioo_subset_Icc_self hy')).hasDerivWithinAt).hasDerivAt hnh).hasDerivWithinAt

noncomputable def clipI (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clip_mem (x : ℝ) : clipI x ∈ I :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clip_eq {x : ℝ} (hx : x ∈ I) : clipI x = x := by
  unfold clipI
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma clip_cont : Continuous clipI := continuous_const.max (continuous_const.min continuous_id)

lemma extend_cont {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g unitSquare) :
    Continuous (fun p : ℝ × ℝ => g (clipI p.1, clipI p.2)) := by
  exact hg.comp_continuous ((clip_cont.comp continuous_fst).prodMk (clip_cont.comp continuous_snd))
    (fun p => ⟨clip_mem p.1, clip_mem p.2⟩)

lemma primitive_cont {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ => ∫ y in 0..p.2, g (p.1,y)) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous (f := fun t y => g (t,y)) hg

lemma primitive_deriv {v : ℝ → ℝ} (hv : Continuous v) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in 0..u, v s) (v t) t :=
  intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
    (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt

lemma primitive_swap {g : ℝ × ℝ → ℝ} (hg : Continuous g) (t x : ℝ) :
    (∫ y in 0..x, ∫ s in 0..t, g (s,y)) = ∫ s in 0..t, ∫ y in 0..x, g (s,y) := by
  apply intervalIntegral_intervalIntegral_swap (F := fun y s => g (s,y))
  exact ((hg.comp continuous_swap).continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

lemma continuous_rep : continuousRepresentativeClaim := by
  intro f hf
  rcases hf with ⟨hf, ha, ⟨g, hg, hgd⟩, he⟩
  let G : ℝ × ℝ → ℝ := fun p => g (clipI p.1, clipI p.2)
  have hG : Continuous G := extend_cont hg
  let D := fun t => iteratedDerivWithin 1 (f t) I
  let H : ℝ × ℝ → ℝ := fun p => ∫ y in 0..p.2, G (p.1,y)
  have hH : Continuous H := primitive_cont hG
  have hm : ∀ᵐ p ∂squareMeasure, p ∈ unitSquare := ae_restrict_mem (mI.prod mI)
  have hGD : ∀ᵐ p ∂squareMeasure,
      HasDerivWithinAt (fun t => D t p.2) (G p) I p.1 := by
    filter_upwards [hm, hgd] with p hp hd
    simpa only [G, clip_eq hp.1, clip_eq hp.2] using hd
  have hPc : Continuous (fun p : ℝ × ℝ => ∫ s in 0..p.2, G (s,p.1)) :=
    primitive_cont (hG.comp continuous_swap)
  have hform : ∀ t ∈ I, ∀ x ∈ I, D t x = D 0 x + ∫ s in 0..t, G (s,x) := by
    intro t ht
    have hgood := ae_slices hGD
    apply EqOn.of_subset_closure (s := {x ∈ I | ∀ᵐ s ∂(volume.restrict I),
      HasDerivWithinAt (fun u => D u x) (G (s,x)) I s})
    · intro x hx
      exact ac_primitive (ha 1 Nat.one_pos x hx.1) hx.2 t ht
    · exact (hf t ht).continuousOn_iteratedDerivWithin (by simp) udI
    · exact ((hf 0 zero_mem).continuousOn_iteratedDerivWithin (by simp) udI).add
        (hPc.comp (continuous_id.prodMk continuous_const)).continuousOn
    · exact fun x hx => hx.1
    · exact dense_good hgood
  have hdiff : ∀ t ∈ I, ∀ x ∈ I,
      HasDerivWithinAt (fun u => f u x - f u 0) (H (t,x)) I t := by
    intro t ht x hx
    have hc : Continuous (fun s => H (s,x)) :=
      hH.comp (continuous_id.prodMk continuous_const)
    have hEq : ∀ u ∈ I,
        f u x - f u 0 = (f 0 x - f 0 0) + ∫ s in 0..u, H (s,x) := by
      intro u hu
      calc
        f u x - f u 0 = ∫ y in 0..x, D u y := (space_ftc (hf u hu) hx).symm
        _ = ∫ y in 0..x, D 0 y + ∫ s in 0..u, G (s,y) := by
          apply intervalIntegral.integral_congr
          intro y hy
          exact hform u hu y (subinterval_I hx hy)
        _ = (∫ y in 0..x, D 0 y) + ∫ y in 0..x, ∫ s in 0..u, G (s,y) := by
          apply intervalIntegral.integral_add
          exact (((hf 0 zero_mem).continuousOn_iteratedDerivWithin (m := 1) (by simp) udI).mono
            (subinterval_I hx)).intervalIntegrable
          exact (hPc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
        _ = (f 0 x - f 0 0) + ∫ s in 0..u, H (s,x) := by
          rw [primitive_swap hG u x]
          rw [show (∫ y in 0..x, D 0 y) = f 0 x - f 0 0 from space_ftc (hf 0 zero_mem) hx]
    exact ((primitive_deriv hc t).const_add (f 0 x - f 0 0)).hasDerivWithinAt.congr hEq (hEq t ht)
  let P : ℝ → Prop := fun x => ∀ᵐ t ∂(volume.restrict I), HasDerivWithinAt (fun u => f u x)
      (-iteratedDerivWithin 2 (f t) I x + 3 * f x t * D t x) I t
  have hes : ∀ᵐ x ∂(volume.restrict I), P x := ae_slices he
  have hex : {x ∈ I | P x}.Nonempty := by
    by_contra hn
    have h0 : (0 : ℝ) ∈ closure {x ∈ I | P x} := dense_good hes zero_mem
    rw [not_nonempty_iff_eq_empty.mp hn, closure_empty] at h0
    exact h0
  obtain ⟨x, hx, hxder⟩ := hex
  let b : ℝ → ℝ := fun t => -iteratedDerivWithin 2 (f t) I x + 3 * f x t * D t x - H (t,x)
  have hb : ContinuousOn b I := by
    have h1 : ContinuousOn (fun t => D t x) I := by
      simpa [D, uIcc_of_le (zero_le_one' ℝ)] using (ha 1 Nat.one_pos x hx).continuousOn
    have h2 : ContinuousOn (fun t => iteratedDerivWithin 2 (f t) I x) I := by
      simpa [uIcc_of_le (zero_le_one' ℝ)] using (ha 2 (by decide) x hx).continuousOn
    exact (h2.neg.add ((continuousOn_const.mul (hf x hx).continuousOn).mul h1)).sub
      (hH.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hbase : ∀ᵐ t ∂(volume.restrict I), HasDerivWithinAt (fun u => f u 0) (b t) I t := by
    change (∀ᵐ t ∂(volume.restrict I), HasDerivWithinAt (fun u => f u x)
      (-iteratedDerivWithin 2 (f t) I x + 3 * f x t * D t x) I t) at hxder
    filter_upwards [hxder, ae_restrict_mem mI] with t hd ht
    have hh := hd.sub (hdiff t ht x hx)
    exact hh.congr (fun u _ => by dsimp; ring) (by dsimp; ring)
  refine ⟨fun p => b p.1 + H p, (hb.comp continuous_fst.continuousOn (fun _ hp => hp.1)).add hH.continuousOn, ?_⟩
  filter_upwards [ae_times hbase, hm] with p hd hp
  exact (hd.add (hdiff p.1 hp.1 p.2 hp.2)).congr (fun u _ => by dsimp; ring) (by dsimp; ring)

lemma no_joint : ¬ jointSmoothnessClaim := by
  intro h
  let f : ℝ → ℝ → ℝ := fun t _ => if t = 0 then 1 else 0
  have hz (n : ℕ) (hn : 0 < n) (t x : ℝ) : iteratedDerivWithin n (f t) I x = 0 := by
    simp [f, iteratedDerivWithin_const, hn.ne']
  have hf : Hypotheses f := by
    refine ⟨fun t _ => contDiffOn_const, ?_, ?_, ?_⟩
    · intro n hn x hx
      simp only [hz n hn]
      exact contDiffOn_const.absolutelyContinuousOnInterval
    · refine ⟨fun _ => 0, continuousOn_const, ?_⟩
      exact ae_of_all _ (fun p => by
        simpa only [hz 1 Nat.one_pos] using (hasDerivWithinAt_const p.1 I (0 : ℝ)))
    · filter_upwards [ae_times ((volume.restrict I).ae_ne (0 : ℝ))] with p hp
      simp only [hz 1 Nat.one_pos, hz 2 (by decide), mul_zero, neg_zero, add_zero]
      apply (hasDerivAt_const p.1 (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hp)] with t ht
        exact if_neg ht
      · exact if_neg hp
  have hc : ContinuousOn (fun t : ℝ => f t 0) I :=
    (h f hf).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨zero_mem, ht⟩)
  have hn : EqOn (fun t => f t 0) (fun _ => 0) I := by
    refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1) ?_ hc continuousOn_const Ioo_subset_Icc_self ?_
    · intro t ht
      exact if_neg ht.1.ne'
    · rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have he := hn zero_mem
  norm_num [f] at he

end OMA.S_mo_447313

theorem OMA.solution : type_of% @OMA.S_mo_447313.main := by
  exact ⟨OMA.S_mo_447313.continuous_rep, OMA.S_mo_447313.no_joint⟩
