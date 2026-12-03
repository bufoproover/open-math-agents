import OMAStatements.S_mo_40670

namespace OMA.Torus40670
open Set Filter Function S_mo_40670
open scoped Topology Manifold ContDiff
universe u
abbrev E := Fin 2 → ℂ
abbrev C := AddCircle (2 * Real.pi)
abbrev T := ULift.{u} (Fin 2 → C × C)
instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable def q : E →+ T where
  toFun z := ⟨fun i => ((z i).re, (z i).im)⟩
  map_zero' := by apply ULift.ext; ext i <;> simp
  map_add' x y := by apply ULift.ext; ext i <;> simp

lemma qs : Surjective (q : E → T) := by
  intro t
  choose a ha using fun i : Fin 2 => QuotientAddGroup.mk_surjective (t.down i).1
  choose b hb using fun i : Fin 2 => QuotientAddGroup.mk_surjective (t.down i).2
  refine ⟨fun i => ⟨a i, b i⟩, ULift.ext _ _ ?_⟩
  funext i
  exact Prod.ext (ha i) (hb i)

noncomputable def cover (x : E) : OpenPartialHomeomorph E T :=
  ((Homeomorph.piCongrRight fun _ : Fin 2 => Complex.equivRealProdCLM.toHomeomorph).toOpenPartialHomeomorph.trans
    (OpenPartialHomeomorph.pi fun i : Fin 2 =>
      (AddCircle.openPartialHomeomorphCoe (2 * Real.pi) ((x i).re - Real.pi)).prod
      (AddCircle.openPartialHomeomorphCoe (2 * Real.pi) ((x i).im - Real.pi)))).trans
    Homeomorph.ulift.symm.toOpenPartialHomeomorph

lemma cover_apply (x z : E) : (cover x : OpenPartialHomeomorph E T.{u}) z = q z := rfl

lemma cover_mem (x : E) : x ∈ (cover x : OpenPartialHomeomorph E T.{u}).source := by
  have hp := Real.pi_pos
  simp [cover, AddCircle.openPartialHomeomorphCoe_source, hp]
  constructor <;> (constructor; all_goals linarith)

noncomputable instance : ChartedSpace E T where
  atlas := range (fun x : E => (cover x).symm)
  chartAt t := (cover (qs t).choose).symm
  mem_chart_source t := by
    have h := (cover (qs t).choose).map_source (cover_mem (qs t).choose)
    rwa [cover_apply, (qs t).choose_spec] at h
  chart_mem_atlas t := mem_range_self _

lemma qcont : Continuous (q : E → T.{u}) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rw [show (q : E → T) = cover z from funext fun w => (cover_apply z w).symm]
  exact (cover z).continuousAt (cover_mem z)

lemma cover_agree (y z : E) (hz : q z ∈ (cover y : OpenPartialHomeomorph E T.{u}).target) :
    ((cover y).symm ∘ (q : E → T.{u})) =ᶠ[𝓝 z] fun w => w + ((cover.{u} y).symm (q z) - z) := by
  let v := (cover.{u} y).symm (q z)
  have hv : v ∈ (cover.{u} y).source := (cover y).map_target hz
  have eqv : q v = q z := by rw [← cover_apply y v]; exact (cover y).right_inv hz
  have h1 := qcont.continuousAt.eventually ((cover y).open_target.mem_nhds hz)
  have h2 : ∀ᶠ w in 𝓝 z, w + (v - z) ∈ (cover y : OpenPartialHomeomorph E T.{u}).source := by
    have hc : ContinuousAt (fun w : E => w + (v - z)) z := (continuous_id.add continuous_const).continuousAt
    apply hc.eventually
    have he : z + (v - z) = v := by abel
    change ∀ᶠ w in 𝓝 (z + (v - z)), w ∈ (cover y : OpenPartialHomeomorph E T.{u}).source
    rw [he]
    exact (cover y).open_source.mem_nhds hv
  filter_upwards [h1, h2] with w hw hw'
  apply (cover y).injOn ((cover y).map_target hw) hw'
  rw [(cover y).right_inv hw, cover_apply, map_add, map_sub, eqv, sub_self, add_zero]

lemma trans_smooth {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (n : WithTop ℕ∞) (x y : E) : ContDiffOn 𝕜 n (⇑((cover x : OpenPartialHomeomorph E T.{u}).trans (cover y).symm))
      ((cover x : OpenPartialHomeomorph E T.{u}).trans (cover y).symm).source := by
  intro z hz
  have hz' : q z ∈ (cover y : OpenPartialHomeomorph E T.{u}).target := hz.2
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq (cover_agree y z hz')).contDiffWithinAt

lemma mem_group {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] (n : WithTop ℕ∞) (x y : E) :
    (cover x : OpenPartialHomeomorph E T.{u}).trans (cover y).symm ∈ contDiffGroupoid n (𝓘(𝕜, E)) := by
  change _ ∧ _
  constructor
  · simpa [contDiffPregroupoid] using trans_smooth.{u} (𝕜 := 𝕜) n x y
  · simpa [contDiffPregroupoid] using trans_smooth.{u} (𝕜 := 𝕜) n y x

instance {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] (n : WithTop ℕ∞) : IsManifold (𝓘(𝕜, E)) n T where
  compatible := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact mem_group n x y

lemma mem_cover {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] (n : WithTop ℕ∞) (z : E) :
    (cover z : OpenPartialHomeomorph E T.{u}).symm ∈ IsManifold.maximalAtlas (𝓘(𝕜, E)) n T :=
  IsManifold.subset_maximalAtlas (mem_range_self z)

lemma q_chart (z : E) : (cover z : OpenPartialHomeomorph E T.{u}).symm (q z) = z :=
  (cover z).left_inv (cover_mem z)

lemma smooth_iff (f : T.{u} → ℝ) : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ f ↔ ContDiff ℝ ∞ (f ∘ q) := by
  have chart (z : E) : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ f (q z) ↔
      ContinuousAt f (q z) ∧ ContDiffAt ℝ ∞ (f ∘ q) z := by
    have hz : q z ∈ (cover z : OpenPartialHomeomorph E T.{u}).target := (cover z).map_source (cover_mem z)
    have he : (OpenPartialHomeomorph.refl ℝ) ∈ IsManifold.maximalAtlas (𝓘(ℝ, ℝ)) ∞ ℝ :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas ℝ (0 : ℝ))
    have hc : (⇑(cover z : OpenPartialHomeomorph E T.{u})) = (q : E → T.{u}) := funext (cover_apply z)
    simpa [OpenPartialHomeomorph.extend, q_chart z, contDiffWithinAt_univ, hc] using
      (contMDiffAt_iff_of_mem_maximalAtlas (mem_cover (𝕜 := ℝ) ∞ z) he hz (mem_univ (f (q z))))
  rw [contDiff_iff_contDiffAt]
  constructor
  · intro hf z
    exact ((chart z).mp (hf (q z))).2
  · intro hf t
    obtain ⟨z, rfl⟩ := qs t
    refine (chart z).mpr ⟨?_, hf z⟩
    have h := ((hf z).continuousAt.comp_of_eq ((cover z).symm.continuousAt
      ((cover z : OpenPartialHomeomorph E T.{u}).map_source (cover_mem z))) (q_chart z))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(cover z : OpenPartialHomeomorph E T.{u}).open_target.mem_nhds
      ((cover z : OpenPartialHomeomorph E T.{u}).map_source (cover_mem z))] with w hw
    exact congrArg f ((cover z).right_inv hw).symm

lemma ch_univ (f : E → ℝ) {s : Set E} {z : E} (hs : IsOpen s) (hz : z ∈ s) :
    complexHessian f s z = complexHessian f univ z := by
  funext i j
  simp only [complexHessian, iteratedFDerivWithin_of_isOpen 2 hs hz, iteratedFDerivWithin_univ]

noncomputable def a : E →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj 0)
noncomputable def b : E →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj 1)
noncomputable def c : E →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj 1)
noncomputable def F : E → ℝ := ((Real.cos ∘ ⇑(a+b)) - (Real.cos ∘ ⇑a)) + ((Real.sin ∘ ⇑(a+c)) - (Real.sin ∘ ⇑a))
lemma Fs (n : WithTop ℕ∞) : ContDiff ℝ n F := by
  unfold F
  exact ((Real.contDiff_cos.comp (a+b).contDiff).sub (Real.contDiff_cos.comp a.contDiff)).add
    ((Real.contDiff_sin.comp (a+c).contDiff).sub (Real.contDiff_sin.comp a.contDiff))
lemma sin_lift (x : ℝ) : Real.sin_periodic.lift (x : C) = Real.sin x := rfl
lemma cos_lift (x : ℝ) : Real.cos_periodic.lift (x : C) = Real.cos x := rfl
lemma cast_add (x y : ℝ) : (x : C) + (y : C) = ((x+y : ℝ) : C) := (AddCircle.coe_add (2 * Real.pi) x y).symm

noncomputable def sigma (t : T) : ℝ :=
  (Real.cos_periodic.lift ((t.down 0).1 + (t.down 1).1) - Real.cos_periodic.lift (t.down 0).1) +
  (Real.sin_periodic.lift ((t.down 0).1 + (t.down 1).2) - Real.sin_periodic.lift (t.down 0).1)
lemma sigma_q : sigma ∘ (q : E → T.{u}) = F := by
  funext z
  change (Real.cos_periodic.lift (((z 0).re : C) + ((z 1).re : C)) - Real.cos_periodic.lift ((z 0).re : C)) +
    (Real.sin_periodic.lift (((z 0).re : C) + ((z 1).im : C)) - Real.sin_periodic.lift ((z 0).re : C)) = F z
  rw [cast_add, cast_add, cos_lift, cos_lift, sin_lift, sin_lift]
  rfl

lemma sin_d2 (x v w : ℝ) : iteratedFDeriv ℝ 2 Real.sin x ![v,w] = - Real.sin x * v * w := by
  rw [iteratedFDeriv_two_apply]
  have hh : fderiv ℝ Real.sin = fun t => Real.cos t • ContinuousLinearMap.id ℝ ℝ := by
    funext t
    rw [(Real.hasDerivAt_sin t).hasFDerivAt.fderiv]
    ext
    simp [mul_comm]
  rw [hh, ((Real.hasDerivAt_cos x).hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma cos_d2 (x v w : ℝ) : iteratedFDeriv ℝ 2 Real.cos x ![v,w] = - Real.cos x * v * w := by
  rw [iteratedFDeriv_two_apply]
  have hh : fderiv ℝ Real.cos = fun t => - Real.sin t • ContinuousLinearMap.id ℝ ℝ := by
    funext t
    rw [(Real.hasDerivAt_cos t).hasFDerivAt.fderiv]
    ext
    simp [mul_comm]
  have hd : HasDerivAt (fun t => - Real.sin t) (-Real.cos x) x := (Real.hasDerivAt_sin x).neg
  rw [hh, (hd.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma d2_comp (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (l : E →L[ℝ] ℝ) (z v w : E) :
    iteratedFDeriv ℝ 2 (f ∘ ⇑l) z ![v,w] = iteratedFDeriv ℝ 2 f (l z) ![l v,l w] := by
  rw [l.iteratedFDeriv_comp_right hf z (le_refl _)]
  change iteratedFDeriv ℝ 2 f (l z) (fun i => l (![v,w] i)) = iteratedFDeriv ℝ 2 f (l z) ![l v,l w]
  refine congrArg (iteratedFDeriv ℝ 2 f (l z)) ?_
  funext i
  fin_cases i <;> rfl

lemma d2_add {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z v w : E) :
    iteratedFDeriv ℝ 2 (f + g) z ![v,w] = iteratedFDeriv ℝ 2 f z ![v,w] + iteratedFDeriv ℝ 2 g z ![v,w] := by
  have H := iteratedFDeriv_add hf hg
  change iteratedFDeriv ℝ 2 (f + g) = _ at H
  rw [H]
  rfl
lemma d2_sub {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z v w : E) :
    iteratedFDeriv ℝ 2 (f - g) z ![v,w] = iteratedFDeriv ℝ 2 f z ![v,w] - iteratedFDeriv ℝ 2 g z ![v,w] := by
  have H := iteratedFDeriv_sub hf hg
  change iteratedFDeriv ℝ 2 (f - g) = _ at H
  rw [H]
  rfl
lemma F_d2 (z v w : E) (hz : z 1 = 0) : iteratedFDeriv ℝ 2 F z ![v,w] =
    - Real.cos (a z) * ((a v + b v) * (a w + b w) - a v * a w) -
      Real.sin (a z) * ((a v + c v) * (a w + c w) - a v * a w) := by
  have hs (l : E →L[ℝ] ℝ) : ContDiff ℝ 2 (Real.sin ∘ ⇑l) := Real.contDiff_sin.comp l.contDiff
  have hc (l : E →L[ℝ] ℝ) : ContDiff ℝ 2 (Real.cos ∘ ⇑l) := Real.contDiff_cos.comp l.contDiff
  have Hc : ContDiff ℝ 2 ((Real.cos ∘ ⇑(a+b)) - (Real.cos ∘ ⇑a)) := (hc (a+b)).sub (hc a)
  have Hs : ContDiff ℝ 2 ((Real.sin ∘ ⇑(a+c)) - (Real.sin ∘ ⇑a)) := (hs (a+c)).sub (hs a)
  rw [F, d2_add Hc Hs, d2_sub (hc (a+b)) (hc a), d2_sub (hs (a+c)) (hs a)]
  simp only [d2_comp _ Real.contDiff_sin, d2_comp _ Real.contDiff_cos, sin_d2, cos_d2, add_apply]
  have hb : b z = 0 := by simp [b, hz]
  have hc' : c z = 0 := by simp [c, hz]
  rw [hb, hc']
  simp only [add_zero]
  ring

noncomputable def vx (i : Fin 2) : E := Pi.single i 1
noncomputable def vy (i : Fin 2) : E := Pi.single i Complex.I
lemma F_hess (z : E) (hz : z 1 = 0) :
    complexHessian F univ z 0 0 = 0 ∧
    complexHessian F univ z 0 1 = -(Real.cos (a z) : ℂ) - Complex.I * (Real.sin (a z) : ℂ) := by
  have hd (v w : E) := F_d2 z v w hz
  simp only [complexHessian, iteratedFDerivWithin_univ]
  change
    ((↑(iteratedFDeriv ℝ 2 F z ![vx 0,vx 0]) : ℂ) + ↑(iteratedFDeriv ℝ 2 F z ![vy 0,vy 0]) +
      Complex.I * (↑(iteratedFDeriv ℝ 2 F z ![vx 0,vy 0]) - ↑(iteratedFDeriv ℝ 2 F z ![vy 0,vx 0])) = 0) ∧ _
  simp [hd, a, b, c, vx, vy, sub_eq_add_neg]

lemma symm_d2 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (z v w : E) :
    iteratedFDeriv ℝ 2 f z ![v,w] = iteratedFDeriv ℝ 2 f z ![w,v] := by
  simpa [iteratedFDeriv_two_apply] using hf.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2) v w

lemma hess_symm {f : E → ℝ} (hf : ContDiff ℝ 2 f) (z : E) :
    (complexHessian f univ z 1 0).re = (complexHessian f univ z 0 1).re ∧
    (complexHessian f univ z 1 0).im = -(complexHessian f univ z 0 1).im := by
  simp only [complexHessian, iteratedFDerivWithin_univ, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im,
    sub_self, zero_mul, mul_zero, add_zero, Complex.add_im, Complex.mul_im,
    Complex.sub_re, one_mul, zero_add]
  rw [symm_d2 hf z (Pi.single 1 1) (Pi.single 0 1),
    symm_d2 hf z (Pi.single 1 Complex.I) (Pi.single 0 Complex.I),
    symm_d2 hf z (Pi.single 1 1) (Pi.single 0 Complex.I),
    symm_d2 hf z (Pi.single 1 Complex.I) (Pi.single 0 1)]
  exact ⟨rfl, by ring⟩

noncomputable def tr (f : E → ℝ) (z : E) : ℝ :=
  iteratedFDeriv ℝ 2 f z ![vx 0,vx 0] + iteratedFDeriv ℝ 2 f z ![vy 0,vy 0]
lemma hess_diag {f : E → ℝ} (hf : ContDiff ℝ 2 f) (z : E) :
    complexHessian f univ z 0 0 = (tr f z : ℂ) := by
  unfold tr
  simp [complexHessian, iteratedFDerivWithin_univ, vx, vy, symm_d2 hf z (Pi.single 0 1) (Pi.single 0 Complex.I)]

lemma D2_line (f : E → ℝ) (hf : ContDiff ℝ 2 f) (z v : E) :
    deriv (deriv (fun t : ℝ => f (z + t • v))) 0 = iteratedFDeriv ℝ 2 f z ![v,v] := by
  have path (t : ℝ) : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have eq1 : deriv (fun t : ℝ => f (z + t • v)) = fun t => fderiv ℝ f (z + t • v) v := by
    funext t
    exact (((hf.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t (path t)).deriv
  rw [eq1, iteratedFDeriv_two_apply]
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have eq2 := ((hdf.differentiable (by norm_num) (z + (0:ℝ) • v)).hasFDerivAt).comp_hasDerivAt 0 (path 0)
  have eq3 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 eq2
  simpa [Function.comp_def, ContinuousLinearMap.apply_apply] using eq3.deriv

lemma local_min_d2 {f : ℝ → ℝ} {t : ℝ} (hm : IsLocalMin f t) (hf : DifferentiableAt ℝ f t) :
    0 ≤ deriv (deriv f) t := by
  by_contra! hn
  have hM := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hf.continuousAt
  have h : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [hm, hM] with s hs hS using le_antisymm hS hs
  have he : deriv (deriv f) t = 0 := by simpa using (h.deriv.deriv).eq_of_nhds
  linarith

lemma local_max_d2 {f : ℝ → ℝ} {t : ℝ} (hm : IsLocalMax f t) (hf : DifferentiableAt ℝ f t) :
    deriv (deriv f) t ≤ 0 := by
  by_contra! hn
  have hM := isLocalMin_of_deriv_deriv_pos hn hm.deriv_eq_zero hf.continuousAt
  have h : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [hm, hM] with s hs hS using le_antisymm hs hS
  have he : deriv (deriv f) t = 0 := by simpa using (h.deriv.deriv).eq_of_nhds
  linarith

abbrev S : Set E := {z | z 1 = 0}
lemma compact_curve : IsCompact ((q : E → T.{u}) '' S) := by
  let j : C × C → T.{u} := fun t => ⟨![t,0]⟩
  have hj : Continuous j := by
    apply continuous_uliftUp.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have he : (q : E → T.{u}) '' S = range j := by
    ext t
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨((z 0).re,(z 0).im), ULift.ext _ _ ?_⟩
      funext i
      fin_cases i
      · rfl
      · change (0 : C × C) = (((z 1).re : C), ((z 1).im : C))
        rw [show z 1 = 0 from hz]
        rfl
    · rintro ⟨s,rfl⟩
      obtain ⟨z, hz⟩ := qs (j s)
      refine ⟨Pi.single 0 (z 0), by simp, ULift.ext _ _ ?_⟩
      funext i
      fin_cases i
      · simpa [q] using congrArg (fun t : T.{u} => t.down 0) hz
      · simp [q, j]
  rw [he]
  exact isCompact_range hj

lemma trace_zero (r : T.{u} → ℝ) (hr : ContDiff ℝ 2 (r ∘ q)) (hc : Continuous r) :
    ∃ z ∈ S, tr (r ∘ q) z = 0 := by
  have hn : ((q : E → T.{u}) '' S).Nonempty := ⟨q 0, ⟨0,rfl,rfl⟩⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hm⟩ := compact_curve.{u}.exists_isMinOn hn hc.continuousOn
  obtain ⟨_, ⟨w, hw, rfl⟩, hM⟩ := compact_curve.{u}.exists_isMaxOn hn hc.continuousOn
  let f : E → ℝ := r ∘ q
  have paths (s v : E) (hs : s ∈ S) (hv : v 1 = 0) (t : ℝ) : s + t • v ∈ S := by
    change s 1 + t • v 1 = 0
    rw [show s 1 = 0 from hs, hv, smul_zero, add_zero]
  have diff (s v : E) : DifferentiableAt ℝ (fun t : ℝ => f (s + t • v)) 0 := by
    apply (hr.differentiable (by norm_num) _).comp
    fun_prop
  have hmin (v : E) (hv : v 1 = 0) : 0 ≤ iteratedFDeriv ℝ 2 f z ![v,v] := by
    rw [← D2_line f hr z v]
    apply local_min_d2 _ (diff z v)
    apply Filter.Eventually.of_forall
    intro t
    simpa [f] using hm (mem_image_of_mem q (paths z v hz hv t))
  have hmax (v : E) (hv : v 1 = 0) : iteratedFDeriv ℝ 2 f w ![v,v] ≤ 0 := by
    rw [← D2_line f hr w v]
    apply local_max_d2 _ (diff w v)
    apply Filter.Eventually.of_forall
    intro t
    simpa [f] using hM (mem_image_of_mem q (paths w v hw hv t))
  have htz : 0 ≤ tr f z := add_nonneg (hmin _ (by simp [vx])) (hmin _ (by simp [vy]))
  have htw : tr f w ≤ 0 := add_nonpos (hmax _ (by simp [vx])) (hmax _ (by simp [vy]))
  have htr : Continuous (tr f) := by
    have hd : Continuous (iteratedFDeriv ℝ 2 f) := hr.continuous_iteratedFDeriv (le_refl (2 : WithTop ℕ∞))
    have ev (v : Fin 2 → E) : Continuous fun z => iteratedFDeriv ℝ 2 f z v :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ v).continuous.comp hd
    exact (ev _).add (ev _)
  have hs : Convex ℝ S := by
    intro x hx y hy a b _ _ _
    change a • x 1 + b • y 1 = 0
    rw [show x 1 = 0 from hx, show y 1 = 0 from hy, smul_zero, smul_zero, add_zero]
  obtain ⟨p, hp, hp'⟩ := hs.isPreconnected.intermediate_value hw hz htr.continuousOn ⟨htw, htz⟩
  exact ⟨p, hp, hp'⟩

lemma algebra (A B : Matrix (Fin 2) (Fin 2) ℂ) (ha : A 0 0 = 0) (hb : B 0 0 = 0)
    (ha' : (A 1 0).re = (A 0 1).re ∧ (A 1 0).im = -(A 0 1).im)
    (hb' : (B 1 0).re = (B 0 1).re ∧ (B 1 0).im = -(B 0 1).im)
    (hB : (B 0 1).re ^ 2 + (B 0 1).im ^ 2 = 1)
    (he : wedgeCoeff A A + wedgeCoeff A B + wedgeCoeff B B = 0) : False := by
  have hr := congrArg Complex.re he
  simp [wedgeCoeff, ha, hb, Complex.mul_re, ha'.1, ha'.2, hb'.1, hb'.2] at hr
  nlinarith [sq_nonneg (2 * (A 0 1).re + (B 0 1).re), sq_nonneg (2 * (A 0 1).im + (B 0 1).im)]

end OMA.Torus40670

open OMA.Torus40670 OMA.S_mo_40670
open scoped ContDiff Manifold

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40670.main) := by
  intro h
  let s : T → ℝ := sigma
  have hsF : s ∘ q = F := sigma_q
  obtain ⟨r, hr, he⟩ := h T s ((smooth_iff s).mpr (by rw [hsF]; exact Fs ∞))
  have hr' : ContDiff ℝ 2 (r ∘ q) := ((smooth_iff r).mp hr).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨z, hz, htr⟩ := trace_zero r hr' hr.continuous
  let e := (cover z).symm
  have H := he e (mem_cover (𝕜 := ℂ) ω z) z (cover_mem z)
  have hz' : z ∈ e.target := cover_mem z
  change wedgeCoeff (complexHessian (r ∘ q) e.target z) (complexHessian (r ∘ q) e.target z) +
    wedgeCoeff (complexHessian (r ∘ q) e.target z) (complexHessian (s ∘ q) e.target z) +
    wedgeCoeff (complexHessian (s ∘ q) e.target z) (complexHessian (s ∘ q) e.target z) = 0 at H
  rw [ch_univ (r ∘ q) e.open_target hz', ch_univ (s ∘ q) e.open_target hz', hsF] at H
  have hB := F_hess z hz
  refine algebra _ _ (by rw [hess_diag hr', htr, Complex.ofReal_zero]) hB.1
    (hess_symm hr' z) (hess_symm (Fs 2) z) ?_ H
  rw [hB.2]
  simpa only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, sub_self, sub_zero,
    zero_add, zero_sub, neg_zero, neg_sq] using Real.cos_sq_add_sin_sq (a z)
