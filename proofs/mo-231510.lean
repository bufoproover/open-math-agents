import OMAStatements.S_mo_231510

open Set Filter MeasureTheory Function
open scoped Topology Interval
namespace OMA.S_mo_231510

abbrev V := Ambient 2
abbrev CL := V →L[ℝ] V

noncomputable def q (t : ℝ) : ℝ :=
  1 / 16 + if t = 0 then 0 else (4 + max 0 (-Real.log t))⁻¹

lemma q_den (t : ℝ) : 0 < 4 + max 0 (-Real.log t) := by positivity
lemma q_neg (t : ℝ) : q (-t) = q t := by simp [q, Real.log_neg_eq_log]

lemma q_bounds (t : ℝ) : 1 / 16 ≤ q t ∧ q t ≤ 1 / 2 := by
  unfold q
  split_ifs
  · constructor <;> norm_num
  · constructor
    · linarith [inv_pos.mpr (q_den t)]
    · have h : (4 + max 0 (-Real.log t))⁻¹ ≤ (4 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith [le_max_left 0 (-Real.log t)])
      linarith

lemma continuous_q : Continuous q := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have hlog : Tendsto (fun t : ℝ => 4 + max 0 (-Real.log t)) (𝓝[({0}ᶜ : Set ℝ)] 0) atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [(tendsto_atBot.mp Real.tendsto_log_nhdsNE_zero) (4-b)] with x hx
      linarith [le_max_right 0 (-Real.log x)]
    have ht := (tendsto_const_nhds (x := (1/16 : ℝ))).add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hlog)
    rw [Metric.continuousAt_iff]
    intro ε hε
    have H := (Metric.tendsto_nhds.mp ht) ε hε
    rw [eventually_nhdsWithin_iff] at H
    apply Metric.eventually_nhds_iff.mp
    filter_upwards [H] with u hu
    by_cases he : u = 0
    · subst u; simpa using hε
    · simpa [q, he, Function.comp_def] using hu (by simpa using he)
  · have hc : ContinuousAt (fun u : ℝ => 1 / 16 + (4 + max 0 (-Real.log u))⁻¹) t := by
      exact continuousAt_const.add ((continuousAt_const.add (continuousAt_const.max
        (Real.continuousAt_log ht).neg)).inv₀ (q_den t).ne')
    apply hc.congr
    filter_upwards [isOpen_ne.mem_nhds ht] with u hu
    simp [q, hu]

noncomputable def g (t : ℝ) : ℝ := ∫ u in 0..t, q u

lemma g_deriv (t : ℝ) : HasDerivAt g (q t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_q.intervalIntegrable _ _)
    continuous_q.stronglyMeasurable.stronglyMeasurableAtFilter continuous_q.continuousAt

lemma g_contDiff : ContDiff ℝ 1 g := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (g_deriv t).differentiableAt, by simpa only [funext fun t => (g_deriv t).deriv] using continuous_q⟩

noncomputable def p (x y : ℝ) := (g (x+y) - g (x-y)) / 2

lemma p_deriv (x y : ℝ) : HasDerivAt (p x) ((q (x+y) + q (x-y)) / 2) y := by
  have h1 := (g_deriv (x+y)).comp y ((hasDerivAt_const y x).add (hasDerivAt_id y))
  have h2 := (g_deriv (x-y)).comp y ((hasDerivAt_const y x).sub (hasDerivAt_id y))
  change HasDerivAt (fun u => (g (x+u) - g (x-u)) / 2) _ _
  simpa [Function.comp_def] using (h1.sub h2).div_const 2

lemma p_slope (x a b : ℝ) (h : a < b) :
    ∃ u ∈ Ioo a b, p x b - p x a = (q (x+u) + q (x-u)) / 2 * (b-a) := by
  have hc : Continuous (p x) := continuous_iff_continuousAt.mpr fun t => (p_deriv x t).continuousAt
  obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope (f := p x) h hc.continuousOn
    (fun t _ => (p_deriv x t).differentiableAt.differentiableWithinAt)
  exact ⟨u, hu, (div_eq_iff (sub_ne_zero.mpr h.ne')).mp (he.symm.trans (p_deriv x u).deriv)⟩

lemma p_diff (x a b : ℝ) (h : a < b) :
    (b-a)/16 ≤ p x b - p x a ∧ p x b - p x a ≤ (b-a)/2 := by
  obtain ⟨u, _, he⟩ := p_slope x a b h
  have hba := sub_nonneg.mpr h.le
  rw [he]
  constructor
  · rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [(q_bounds (x+u)).1, (q_bounds (x-u)).1]) hba
  · rw [div_eq_inv_mul (b-a) 2]
    exact mul_le_mul_of_nonneg_right (by linarith [(q_bounds (x+u)).2, (q_bounds (x-u)).2]) hba

@[simp] lemma p_zero (x : ℝ) : p x 0 = 0 := by simp [p]

lemma p_neg (x y : ℝ) : p x (-y) = -p x y := by
  simp only [p, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

lemma p_mono (x : ℝ) : StrictMono (p x) := by
  intro a b hab
  linarith [(p_diff x a b hab).1]

lemma p_abs (x y : ℝ) : |p x y| ≤ |y| / 2 := by
  have H (z : ℝ) (hz : 0 ≤ z) : |p x z| ≤ |z| / 2 := by
    rcases hz.eq_or_lt with rfl | hz
    · simp
    have h0 : 0 ≤ p x z := by simpa using (p_mono x).monotone hz.le
    rw [abs_of_nonneg h0, abs_of_pos hz]
    simpa using (p_diff x 0 z hz).2
  by_cases hy : 0 ≤ y
  · exact H _ hy
  · simpa only [p_neg, abs_neg] using H (-y) (by linarith)

lemma p_bij (x : ℝ) : Bijective (p x) := by
  refine ⟨(p_mono x).injective, ?_⟩
  intro y
  have hc : Continuous (p x) := continuous_iff_continuousAt.mpr fun t => (p_deriv x t).continuousAt
  let B := 16 * (|y| + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hp := (p_diff x 0 B hB).1
  have hn := (p_diff x (-B) 0 (neg_lt_zero.mpr hB)).1
  simp only [p_zero] at hp hn
  exact mem_range_of_exists_le_of_exists_ge hc ⟨-B, by dsimp [B] at hn; linarith [neg_abs_le y]⟩
    ⟨B, by dsimp [B] at hp; linarith [le_abs_self y]⟩

lemma q_extra {r t : ℝ} (hr : 0 < r) (ht : r ≤ |t|) :
    1/16 + (4 + max 0 (-Real.log r))⁻¹ ≤ q t := by
  have ht' : t ≠ 0 := by intro h; simp [h] at ht; linarith
  have hl := Real.log_le_log hr ht
  rw [Real.log_abs] at hl
  simp only [q, if_neg ht']
  apply add_le_add_right
  exact inv_anti₀ (q_den t) (add_le_add_right (max_le_max_left 0 (by linarith)) 4)

lemma p_gain (x r : ℝ) (hr : 0 < r) : r/16 + r/(4*(4 + max 0 (-Real.log (r/2)))) ≤ p x r := by
  have h1 := (p_diff x 0 (r/2) (by positivity)).1
  rw [p_zero] at h1
  obtain ⟨u, hu, he⟩ := p_slope x (r/2) r (by linarith)
  have hu' := hu.1
  have hge : 1/16 + (4 + max 0 (-Real.log (r/2)))⁻¹ / 2 ≤ (q (x+u) + q (x-u)) / 2 := by
    by_cases hx : 0 ≤ x
    · have h := q_extra (by positivity : 0 < r/2) ((show r/2 ≤ x+u by linarith).trans (le_abs_self _))
      linarith [(q_bounds (x-u)).1]
    · have h := q_extra (by positivity : 0 < r/2) ((show r/2 ≤ -(x-u) by linarith).trans (neg_le_abs _))
      linarith [(q_bounds (x+u)).1]
  have H := mul_le_mul_of_nonneg_right hge (show 0 ≤ r-r/2 by linarith)
  rw [← he] at H
  rw [div_eq_mul_inv r (4 * _), mul_inv]
  nlinarith

noncomputable def mat (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;c,d]
noncomputable def lin (a b c d : ℝ) : CL := (mat a b c d).mulVecLin.toContinuousLinearMap

@[simp] lemma lin_apply (a b c d : ℝ) (v : V) : lin a b c d v = ![a*v 0+b*v 1,c*v 0+d*v 1] := by
  ext i
  fin_cases i <;> simp [lin, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma lin_matrix (a b c d : ℝ) : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
    (lin a b c d).toLinearMap = mat a b c d := by
  ext i j
  simp [lin, Matrix.mulVec, dotProduct]
  fin_cases j <;> simp [Pi.single_apply]

@[simp] lemma lin_det (a b c d : ℝ) : LinearMap.det (lin a b c d).toLinearMap = a*d-b*c := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), lin_matrix]
  simp [mat, Matrix.det_fin_two]

lemma hyperbolic_lin (z : ℂ) (hz : ((lin (1/16) 0 0 16).toLinearMap.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) : ‖z‖ ≠ 1 := by
  have hm : mat (1/16) 0 0 16 = Matrix.diagonal ![(1/16:ℝ),16] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat, Matrix.diagonal]
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ (Fin 2)),lin_matrix, hm, Matrix.charpoly_diagonal,
    Fin.prod_univ_two] at hz
  simp only [Polynomial.IsRoot, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl <;> simp

noncomputable def lmap (w : V) : V := ![w 0, p (w 0) (w 1)]
noncomputable def rmap (w : V) : V := ![p (w 1) (w 0), w 1]
noncomputable def dl (v : V) : CL :=
  lin 1 0 ((q (v 0+v 1)-q (v 0-v 1))/2) ((q (v 0+v 1)+q (v 0-v 1))/2)
noncomputable def sw : CL := lin 0 1 1 0
noncomputable def dr (v : V) : CL := sw.comp ((dl (sw v)).comp sw)

lemma l_deriv (v : V) : HasFDerivAt lmap (dl v) v := by
  let l (i : Fin 2) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have l0 := (l 0).hasFDerivAt (x := v)
  have l1 := (l 1).hasFDerivAt (x := v)
  have f1 := (g_deriv (v 0+v 1)).comp_hasFDerivAt v (l0.add l1)
  have f2 := (g_deriv (v 0-v 1)).comp_hasFDerivAt v (l0.sub l1)
  have f := (f1.sub f2).const_smul (1/2 : ℝ)
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · have he : ContinuousLinearMap.proj 0 ∘SL dl v = l 0 := by
      ext w
      simp [l, dl]
    change HasFDerivAt (fun w : V => w 0) (ContinuousLinearMap.proj 0 ∘SL dl v) v
    rw [he]
    exact l0
  · convert f using 1
    · funext w
      simp [lmap, p, Function.comp_def, l]; ring
    · ext w
      simp [l, dl]; ring

lemma r_eq : rmap = fun w => sw (lmap (sw w)) := by
  funext w
  simp [sw, lmap, rmap]

lemma r_deriv (v : V) : HasFDerivAt rmap (dr v) v := by
  rw [r_eq]
  exact sw.hasFDerivAt.comp v ((l_deriv (sw v)).comp v sw.hasFDerivAt)

lemma l_det (v : V) : (dl v).toLinearMap.det = (q (v 0+v 1)+q (v 0-v 1))/2 := by simp [dl]

lemma det_eq (v : V) : (dl v).toLinearMap.det = (dr v).toLinearMap.det := by
  change (dl v).toLinearMap.det = (sw.toLinearMap.comp ((dl (sw v)).toLinearMap.comp sw.toLinearMap)).det
  simp only [LinearMap.det_comp, sw, lin_det, l_det, lin_apply,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show v 1 - v 0 = -(v 0-v 1) by ring, q_neg, add_comm (v 1) (v 0)]
  ring

lemma l_nz (v : V) : (dl v).toLinearMap.det ≠ 0 := by
  rw [l_det]
  linarith [(q_bounds (v 0+v 1)).1, (q_bounds (v 0-v 1)).1]

lemma l_smooth : ContDiff ℝ 1 lmap := by
  have H := g_contDiff
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun w : V => w 0)
    fun_prop
  · change ContDiff ℝ 1 (fun w : V => (g (w 0+w 1) - g (w 0-w 1))/2)
    fun_prop

lemma r_smooth : ContDiff ℝ 1 rmap := by
  rw [r_eq]
  exact sw.contDiff.comp (l_smooth.comp sw.contDiff)

lemma l_bij : Bijective lmap := by
  constructor
  · intro v w h
    have h0 : v 0 = w 0 := congrFun h 0
    have h1 : p (v 0) (v 1) = p (w 0) (w 1) := congrFun h 1
    rw [h0] at h1
    ext i
    fin_cases i
    · exact h0
    · exact (p_bij _).1 h1
  · intro w
    obtain ⟨y, hy⟩ := (p_bij (w 0)).2 (w 1)
    refine ⟨![w 0,y], ?_⟩
    ext i
    fin_cases i <;> simp [lmap, hy]

lemma sw_bij : Bijective sw := by
  apply Involutive.bijective
  intro v
  ext i
  fin_cases i <;> simp [sw]

lemma r_bij : Bijective rmap := by
  rw [r_eq]
  exact sw_bij.comp (l_bij.comp sw_bij)

lemma isOpenMap_of_diff (U : V → V) (hU : ContDiff ℝ 1 U)
    (h : ∀ v, LinearMap.det (fderiv ℝ U v).toLinearMap ≠ 0) : IsOpenMap U := by
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  let A := ((fderiv ℝ U x).toLinearMap.equivOfDetNeZero (h x)).toContinuousLinearEquiv
  have hd : HasFDerivAt U (A : CL) x := (hU.differentiable (by norm_num) x).hasFDerivAt
  let e := (hU.contDiffAt : ContDiffAt ℝ 1 U x).toOpenPartialHomeomorph U hd one_ne_zero
  have he : x ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have him : U '' (S ∩ e.source) ∈ 𝓝 (U x) := by
    change e '' (S ∩ e.source) ∈ 𝓝 (e x)
    exact (e.isOpen_image_of_subset_source (hS.inter e.open_source) inter_subset_right).mem_nhds
      ⟨x, ⟨hx, he⟩, rfl⟩
  exact mem_of_superset him (image_mono inter_subset_left)

noncomputable def makeHome (U : V → V) (hU : ContDiff ℝ 1 U) (hb : Bijective U)
    (D : V → CL) (hd : ∀ v, HasFDerivAt U (D v) v) (h : ∀ v, (D v).toLinearMap.det ≠ 0) : V ≃ₜ V := by
  let E := Equiv.ofBijective U hb
  refine { E with continuous_toFun := hU.continuous, continuous_invFun := ?_ }
  apply continuous_def.mpr
  intro S hS
  change IsOpen (E.symm ⁻¹' S)
  rw [← Equiv.image_eq_preimage_symm]
  exact isOpenMap_of_diff U hU (fun v => by rw [(hd v).fderiv]; exact h v) S hS

lemma symm_smooth (U : V ≃ₜ V) (hU : ContDiff ℝ 1 U) (D : V → CL)
    (hd : ∀ v, HasFDerivAt U (D v) v) (hn : ∀ v, (D v).toLinearMap.det ≠ 0) : ContDiff ℝ 1 U.symm :=
  U.contDiff_symm (f₀' := fun v => ((D v).toLinearMap.equivOfDetNeZero (hn v)).toContinuousLinearEquiv) hd hU

noncomputable def L : V ≃ₜ V := makeHome lmap l_smooth l_bij dl l_deriv l_nz
noncomputable def R : V ≃ₜ V := makeHome rmap r_smooth r_bij dr r_deriv (fun v => (det_eq v) ▸ l_nz v)
noncomputable def F : V ≃ₜ V := L.symm.trans R

lemma F_smooth : ContDiff ℝ 1 F := r_smooth.comp (symm_smooth L l_smooth dl l_deriv l_nz)
lemma Fi_smooth : ContDiff ℝ 1 F.symm := l_smooth.comp
  (symm_smooth R r_smooth dr r_deriv (fun v => (det_eq v) ▸ l_nz v))

lemma F_vol : MeasurePreserving F volume volume := by
  refine ⟨F.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply F.continuous.measurable hs]
  let t := R ⁻¹' s
  have ht : MeasurableSet t := R.continuous.measurable hs
  have h1 : L '' t = F ⁻¹' s := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      change R (L.symm (L w)) ∈ s
      rw [L.symm_apply_apply]
      exact hw
    · intro hv
      exact ⟨L.symm v, hv, L.apply_symm_apply _⟩
  have h2 : R '' t = s := R.surjective.image_preimage _
  rw [← h1, ← h2]
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image (f := (L : V → V)) volume ht (fun v _ => (l_deriv v).hasFDerivWithinAt) L.injective.injOn,
    ← lintegral_abs_det_fderiv_eq_addHaar_image (f := (R : V → V)) volume ht (fun v _ => (r_deriv v).hasFDerivWithinAt) R.injective.injOn]
  simp only [det_eq]

lemma L_zero : L 0 = 0 := by
  change lmap 0 = 0
  ext i
  fin_cases i <;> simp [lmap]
lemma R_zero : R 0 = 0 := by
  change rmap 0 = 0
  ext i
  fin_cases i <;> simp [rmap]
lemma F_zero : F 0 = 0 := by
  change R (L.symm 0) = 0
  calc
    _ = R (L.symm (L 0)) := congrArg (fun v => R (L.symm v)) L_zero.symm
    _ = 0 := by rw [L.symm_apply_apply, R_zero]

lemma F_deriv_zero : fderiv ℝ (F : V → V) 0 = lin (1/16) 0 0 16 := by
  have hD := ((F_smooth.differentiable (by norm_num) (L 0)).hasFDerivAt).comp 0 (l_deriv 0)
  have hc : (F : V → V) ∘ lmap = rmap := by
    funext v
    change R (L.symm (L v)) = R v
    rw [L.symm_apply_apply]
  change HasFDerivAt ((F : V → V) ∘ lmap) ((fderiv ℝ (F : V → V) (L 0)).comp (dl 0)) 0 at hD
  rw [hc, L_zero] at hD
  have he := hD.fderiv.symm.trans (r_deriv 0).fderiv
  apply ContinuousLinearMap.ext
  intro v
  have hw : dl 0 ![v 0,16*v 1] = v := by
    ext i
    fin_cases i <;> simp [dl, q]
  have H := congrArg (fun A : CL => A ![v 0,16*v 1]) he
  change fderiv ℝ (F : V → V) 0 (dl 0 ![v 0,16*v 1]) = dr 0 ![v 0,16*v 1] at H
  rw [hw] at H
  rw [H]
  ext i
  fin_cases i <;> simp [dr, sw, dl, q]

noncomputable def makePartial (U : V ≃ₜ V) (hf : ContDiff ℝ 1 U) (hi : ContDiff ℝ 1 U.symm) :
    PartialDiffeomorph (modelWithCornersSelf ℝ V) (modelWithCornersSelf ℝ V) V V 1 :=
  { U.toOpenPartialHomeomorph.toPartialEquiv with
    open_source := U.toOpenPartialHomeomorph.open_source
    open_target := U.toOpenPartialHomeomorph.open_target
    contMDiffOn_toFun := hf.contDiffOn.contMDiffOn
    contMDiffOn_invFun := hi.contDiffOn.contMDiffOn }

lemma preserves_global (e : V ≃ₜ V) (he : MeasurePreserving e volume volume) :
    PreservesVolume e.toOpenPartialHomeomorph := by
  have hs : e.toOpenPartialHomeomorph.source = univ := rfl
  have ht : e.toOpenPartialHomeomorph.target = univ := rfl
  have H : MeasurableEmbedding (Subtype.val : e.toOpenPartialHomeomorph.source → V) :=
    MeasurableEmbedding.subtype_coe e.toOpenPartialHomeomorph.open_source.measurableSet
  have hp : MeasurePreserving (Subtype.val : e.toOpenPartialHomeomorph.source → V)
      (Measure.comap Subtype.val volume) volume := by
    refine ⟨H.measurable, ?_⟩
    rw [H.map_comap, Subtype.range_coe, hs, Measure.restrict_univ]
  simpa only [PreservesVolume, Homeomorph.toOpenPartialHomeomorph_apply, ht, Measure.restrict_univ,
    Function.comp_def] using he.comp hp

lemma preserves_image (h : OpenPartialHomeomorph V V) (hv : PreservesVolume h)
    (S : Set V) (hs : IsCompact S) (hS : S ⊆ h.source) : volume (h '' S) = volume S := by
  have him : MeasurableSet (h '' S) := (hs.image_of_continuousOn (h.continuousOn.mono hS)).isClosed.measurableSet
  have hsub : h '' S ⊆ h.target := (image_mono hS).trans h.mapsTo.image_subset
  let f : h.source → V := fun x => h x
  have H : MeasurableEmbedding (Subtype.val : h.source → V) :=
    MeasurableEmbedding.subtype_coe h.open_source.measurableSet
  change MeasurePreserving f _ _ at hv
  have he : Subtype.val '' (f ⁻¹' (h '' S)) = S := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases hu with ⟨v, hv, he⟩
      have hvu : v = (u : V) := h.injOn (hS hv) u.property he
      simpa [← hvu] using hv
    · intro hx
      exact ⟨⟨x,hS hx⟩, ⟨x,hx,rfl⟩, rfl⟩
  simpa only [Measure.restrict_apply him, inter_eq_left.mpr hsub, H.comap_apply, he] using
    (hv.measure_preimage him.nullMeasurableSet).symm

noncomputable def box (r : ℝ) : Set V := Set.Icc ((-r) • (1 : V)) (r • (1 : V))

lemma box_eq (r : ℝ) (hr : 0 ≤ r) : box r = Metric.closedBall 0 r := by
  ext v
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
  simp [box, Set.mem_Icc, Pi.le_def, Real.norm_eq_abs, abs_le]
  tauto

lemma box_volume (r : ℝ) (hr : 0 ≤ r) : volume (box r) = ENNReal.ofReal ((2*r)^2) := by
  rw [box_eq r hr]
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) (Metric.closedBall 0 r) = _
  rw [Measure.pi_closedBall _ _ hr]
  simp only [Real.volume_closedBall, Pi.zero_apply, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (by positivity), pow_two]

lemma box_le (r : ℝ) {v : V} (hv : v ∈ box r) (i : Fin 2) : |v i| ≤ r :=
  abs_le.mpr ⟨by simpa using hv.1 i, by simpa using hv.2 i⟩

lemma box_intro (r : ℝ) {v : V} (h0 : |v 0| ≤ r) (h1 : |v 1| ≤ r) : v ∈ box r := by
  have H : ∀ i, -r ≤ v i ∧ v i ≤ r := by
    intro i
    fin_cases i
    · exact abs_le.mp h0
    · exact abs_le.mp h1
  exact ⟨fun i => by simpa using (H i).1, fun i => by simpa using (H i).2⟩

lemma box_mono {a b : ℝ} (hab : a ≤ b) : box a ⊆ box b := fun _ hv =>
  box_intro b ((box_le a hv 0).trans hab) ((box_le a hv 1).trans hab)

lemma step_pair (a b : ℝ) (hab : b ≤ a) (h : ∀ x, b ≤ p x a) :
    MapsTo F (box b) (box a) ∧ MapsTo F.symm (box b) (box a) := by
  have haux (x y : ℝ) (hy : |p x y| ≤ b) : |y| ≤ a := by
    apply abs_le.mpr
    have hu : p x y ≤ p x a := (le_abs_self _).trans (hy.trans (h x))
    have hd : p x (-a) ≤ p x y := by
      rw [p_neg]
      linarith [neg_abs_le (p x y), h x]
    exact ⟨(p_mono x).le_iff_le.mp hd, (p_mono x).le_iff_le.mp hu⟩
  constructor
  · intro v hv
    let w := L.symm v
    have he : lmap w = v := L.apply_symm_apply v
    have H0 := box_le b hv 0
    have H1 := box_le b hv 1
    rw [← he] at H0 H1
    change |w 0| ≤ b at H0
    change |p (w 0) (w 1)| ≤ b at H1
    change rmap w ∈ box a
    apply box_intro
    · change |p (w 1) (w 0)| ≤ a
      exact (p_abs (w 1) (w 0)).trans (by linarith [abs_nonneg (w 0)])
    · exact haux (w 0) (w 1) H1
  · intro v hv
    let w := R.symm v
    have he : rmap w = v := R.apply_symm_apply v
    have H0 := box_le b hv 0
    have H1 := box_le b hv 1
    rw [← he] at H0 H1
    change |p (w 1) (w 0)| ≤ b at H0
    change |w 1| ≤ b at H1
    change lmap w ∈ box a
    apply box_intro
    · exact haux (w 1) (w 0) H0
    · change |p (w 0) (w 1)| ≤ a
      exact (p_abs (w 0) (w 1)).trans (by linarith [abs_nonneg (w 1)])

noncomputable def rad (d K : ℝ) (j : ℕ) : ℝ := d * (K+j) / K / (16:ℝ)^j

lemma rad_step (d K : ℝ) (hK : 1 ≤ K) (j : ℕ) :
    rad d K (j+1) = rad d K j * (1 / 16 + (K+j)⁻¹ / 16) := by
  simp only [rad, Nat.cast_add, Nat.cast_one, pow_succ]
  have hk : 0 < K + (j:ℝ) := by positivity
  field_simp
  ring

lemma rad_mono (d K : ℝ) (hd : 0 < d) (hK : 1 ≤ K) : Antitone (rad d K) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [rad_step _ _ hK]
  have hk : 1 ≤ K+(j:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hi : (K+(j:ℝ))⁻¹ ≤ 1 := by simpa using inv_anti₀ (by norm_num : (0:ℝ)<1) hk
  have hr : 0 ≤ rad d K j := by unfold rad; positivity
  nlinarith

lemma log_sixteen : Real.log 16 ≤ 4 := by
  rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

lemma rad_log (d K : ℝ) (hd : 0 < d) (hK : 1 ≤ K)
    (hK' : 4 + max 0 (-Real.log (d/2)) ≤ 4*K) (j : ℕ) :
    4 + max 0 (-Real.log (rad d K j / 2)) ≤ 4*(K+j) := by
  have h0 : 0 < d / 2 / (16:ℝ)^j := by positivity
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have hk : 0 < K := by linarith
  have hr : d / 2 / (16:ℝ)^j ≤ rad d K j / 2 := by
    unfold rad
    field_simp
    nlinarith
  have hlog := Real.log_le_log h0 hr
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hlog
  have hmul := mul_le_mul_of_nonneg_left log_sixteen hj
  have hleft := le_max_left 0 (-Real.log (d/2))
  have hright := le_max_right 0 (-Real.log (d/2))
  apply le_trans (add_le_add_right (show max 0 (-Real.log (rad d K j / 2)) ≤ 4*(K+j)-4 from
    max_le (by linarith) (by linarith)) 4)
  linarith

lemma radius_family (d : ℝ) (hd : 0 < d) : ∃ r : ℕ → ℝ, r 0 = d ∧ Antitone r ∧ (∀ j, 0 < r j) ∧
    (∀ j, MapsTo F (box (r (j+1))) (box (r j))) ∧
    (∀ j, MapsTo F.symm (box (r (j+1))) (box (r j))) ∧
    ∃ j, 1 / (16:ℝ)^j < r j := by
  let K := 1 + max 0 (-Real.log (d/2))
  have hK : 1 ≤ K := by dsimp [K]; linarith [le_max_left 0 (-Real.log (d/2))]
  have hK' : 4 + max 0 (-Real.log (d/2)) ≤ 4*K := by dsimp [K]; linarith [le_max_left 0 (-Real.log (d/2))]
  have hk : 0 < K := by linarith
  let r := rad d K
  have hmono := rad_mono d K hd hK
  have hpos (j : ℕ) : 0 < r j := by unfold r rad; positivity
  have hstep (j : ℕ) : MapsTo F (box (r (j+1))) (box (r j)) ∧
      MapsTo F.symm (box (r (j+1))) (box (r j)) := by
    apply step_pair _ _ (hmono (Nat.le_succ j))
    intro x
    have Hd : 4 * (4 + max 0 (-Real.log (r j / 2))) ≤ 16 * (K+j) := by
      linarith [rad_log d K hd hK hK' j]
    have H := div_le_div_of_nonneg_left (hpos j).le
      (show 0 < 4 * (4 + max 0 (-Real.log (r j/2))) by positivity) Hd
    calc
      r (j+1) = r j/16 + r j/(16*(K+j)) := by
        change rad d K (j+1) = _
        rw [rad_step d K hK]
        change r j * _ = _
        have hj : 0 < K + (j:ℝ) := by positivity
        field_simp <;> ring
      _ ≤ _ := (add_le_add_right H (r j/16)).trans (p_gain x (r j) (hpos j))
  refine ⟨r, ?_, hmono, hpos, fun j => (hstep j).1, fun j => (hstep j).2, ?_⟩
  · simp [r, rad, hk.ne']
  · obtain ⟨j, hj⟩ := exists_nat_gt (K/d)
    refine ⟨j, ?_⟩
    change 1 / (16:ℝ)^j < (d * (K+j) / K) / (16:ℝ)^j
    apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (16:ℝ)^j)).2
    apply (lt_div_iff₀ hk).2
    have H := (div_lt_iff₀ hd).mp hj
    nlinarith

lemma small_coord {f : V → V} {r : ℕ → ℝ} (hr : Antitone r)
    (hf : ∀ j, MapsTo f (box (r (j+1))) (box (r j))) {u : V → ℝ}
    (hu : ∀ v ∈ box (r 0), |u v| ≤ 1)
    (hstep : ∀ v ∈ box (r 0), f v ∈ box (r 0) → u (f v) = 16 * u v)
    (j : ℕ) {v : V} (hv : v ∈ box (r j)) : |u v| ≤ 1 / (16:ℝ)^j := by
  induction j generalizing v with
  | zero => simpa using hu v hv
  | succ j ih =>
    have hv' := hf j hv
    have H := ih hv'
    rw [hstep v (box_mono (hr (Nat.zero_le _)) hv) (box_mono (hr (Nat.zero_le _)) hv'),
      abs_mul, abs_of_pos (by norm_num : (0:ℝ)<16)] at H
    rw [pow_succ, ← div_div]
    exact (le_div_iff₀ (by norm_num)).mpr (by linarith)

lemma no_conj (h : OpenPartialHomeomorph V V) (hz : 0 ∈ h.source)
    (hh : h 0 = 0) (hv : PreservesVolume h)
    (W : Set V) (hW : IsOpen W) (h0 : 0 ∈ W) (hsrc : W ⊆ h.source)
    (hc : ∀ v ∈ W, h (F v) 0 = h v 0 / 16 ∧ h (F v) 1 = 16 * h v 1) : False := by
  have hN : W ∩ h ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : V) := by
    refine inter_mem (hW.mem_nhds h0) ?_
    apply (h.continuousAt hz).tendsto
    rw [hh]
    exact Metric.ball_mem_nhds _ one_pos
  obtain ⟨d, hd, hdW⟩ := Metric.mem_nhds_iff.mp hN
  let e := d/2
  have he : 0 < e := by dsimp [e]; positivity
  have hbox : box e ⊆ W ∩ h ⁻¹' Metric.ball 0 1 := by
    rw [box_eq e he.le]
    exact (Metric.closedBall_subset_ball (by dsimp [e]; linarith)).trans hdW
  obtain ⟨r, hr0, hmono, hpos, hF, hI, j, hj⟩ := radius_family e he
  have hb : box (r 0) ⊆ W := by rw [hr0]; exact hbox.trans inter_subset_left
  have hbound (v : V) (hvv : v ∈ box (r 0)) (i : Fin 2) : |h v i| ≤ 1 := by
    have H : h v ∈ Metric.ball 0 1 := (hbox (hr0 ▸ hvv)).2
    exact box_le 1 (by rw [box_eq 1 zero_le_one]; exact Metric.ball_subset_closedBall H) i
  have him : h '' box (r j) ⊆ box (1/(16:ℝ)^j) := by
    rintro w ⟨v,hvj,rfl⟩
    apply box_intro
    · apply small_coord hmono hI (u := fun v => h v 0) (fun v hvv => hbound v hvv 0) _ j hvj
      intro v hvv hvi
      have H := (hc _ (hb hvi)).1
      rw [F.apply_symm_apply] at H
      linarith
    · exact small_coord hmono hF (u := fun v => h v 1) (fun v hvv => hbound v hvv 1)
        (fun v hvv _ => (hc _ (hb hvv)).2) j hvj
  have hm := measure_mono (μ := (volume : Measure V)) him
  rw [preserves_image h hv _ (by rw [box_eq _ (hpos j).le]; exact isCompact_closedBall _ _)
      ((box_mono (hmono (Nat.zero_le _))).trans (hb.trans hsrc)),
      box_volume _ (hpos j).le, box_volume _ (by positivity)] at hm
  have hs : (2 * (1 / (16:ℝ)^j))^2 < (2*r j)^2 :=
    pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hj (by norm_num)) (by positivity) (by norm_num)
  have hrj : 0 < (2*r j)^2 := sq_pos_of_pos (mul_pos (by norm_num) (hpos j))
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hrj).mpr hs)) hm

end OMA.S_mo_231510

open OMA.S_mo_231510 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231510.main) := by
  intro H
  let f := makePartial F F_smooth Fi_smooth
  have hsrc : (0:V) ∈ f.toOpenPartialHomeomorph.source := mem_univ _
  have hv : PreservesVolume f.toOpenPartialHomeomorph := preserves_global F F_vol
  have hhyp (z : ℂ) :
      ((fderiv ℝ (F : V → V) 0).toLinearMap.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ ≠ 1 := by
    rw [F_deriv_zero]
    exact hyperbolic_lin z
  obtain ⟨h, hz, hh, hp, W, hW, h0, he⟩ := H 2 0 f hsrc F_zero hv hhyp
  apply no_conj h hz hh hp W hW h0 (fun v hv => (he v hv).2.1)
  intro v hv
  have heq := (he v hv).2.2.2
  change h (F v) = fderiv ℝ (F : V → V) 0 (h v) at heq
  rw [F_deriv_zero, lin_apply] at heq
  exact ⟨by simpa [div_eq_mul_inv, mul_comm] using congrFun heq 0, by simpa using congrFun heq 1⟩
