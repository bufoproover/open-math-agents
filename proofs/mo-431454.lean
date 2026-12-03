import OMAStatements.S_mo_431454

open OMA.S_mo_431454 Polynomial Set Function Filter Topology Metric
open scoped Topology NNReal

namespace OMA.MonomialDiscriminant

lemma exp_log_lift {u : ℂ → ℂ} (hu : Differentiable ℂ u) (h0 : ∀ z, u z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, Complex.exp (g z) = u z := by
  let U : C(ℂ, ℂ) := ⟨u, hu.continuous⟩
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts U
    (a₀ := (0 : ℂ)) (Complex.exp_log (h0 0)) (fun z => by simpa [U] using h0 z)
  have he (z : ℂ) : Complex.exp (G z) = u z := congrFun hG z
  refine ⟨G, fun z => ?_, he⟩
  let L := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (Complex.exp (G z)) (Complex.exp_ne_zero _))
  have H : HasFDerivAt Complex.exp (L : ℂ →L[ℂ] ℂ) (G z) :=
    (Complex.hasDerivAt_exp (G z)).hasFDerivAt_equiv (Complex.exp_ne_zero _)
  exact (H.of_comp_of_leftInverse (f'symm := (L.symm : ℂ →L[ℂ] ℂ))
    G.continuous.continuousAt (hu z).hasFDerivAt (Filter.Eventually.of_forall he) L.symm_apply_apply).differentiableAt

lemma affine_of_real_growth {g : ℂ → ℂ} (hg : Differentiable ℂ g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z, (g z).re ≤ B * (1 + ‖z‖)) : ∃ a : ℂ, ∀ z, g z = a * z + g 0 := by
  have M (z : ℂ) : ‖deriv g z‖ ≤ Real.exp (2*B+1) := by
    let R : ℝ := 1 + ‖z‖ + |(g z).re|
    have hR : 0 < R := by dsimp [R]; positivity
    let F : ℂ → ℂ := fun w => Complex.exp ((g w - g z) / (R : ℂ))
    have hF : Differentiable ℂ F := by dsimp [F]; fun_prop
    have hFD : HasDerivAt F (deriv g z / (R : ℂ)) z := by
      have h := ((hg z).hasDerivAt.sub_const (g z)).div_const (R : ℂ)
      simpa [F, Function.comp_def] using (Complex.hasDerivAt_exp ((g z - g z) / (R : ℂ))).comp z h
    have H := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) hR hF.diffContOnCl
      (C := Real.exp (2*B+1)) (fun w hw => by
        have hw' := mem_sphere_iff_norm.mp hw
        have hw'' : ‖w‖ ≤ R + ‖z‖ := by
          simpa only [sub_add_cancel, hw'] using (norm_add_le (w-z) z)
        have h1 : 1 + ‖z‖ ≤ R := by dsimp [R]; linarith [abs_nonneg (g z).re]
        have h2 : -(g z).re ≤ R := by dsimp [R]; linarith [neg_le_abs (g z).re, norm_nonneg z]
        rw [show F w = Complex.exp ((g w - g z) / (R : ℂ)) from rfl, Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        rw [Complex.div_ofReal_re, Complex.sub_re]
        apply (div_le_iff₀ hR).2
        nlinarith [hb w, mul_nonneg hB (show 2*R - (1+‖w‖) ≥ 0 by linarith)])
    rwa [hFD.deriv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      div_le_div_iff_of_pos_right hR] at H
  have hd : Differentiable ℂ (deriv g) := fun z => (hg.analyticAt z).deriv.differentiableAt
  have hbd : Bornology.IsBounded (Set.range (deriv g)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨Real.exp (2*B+1), ?_⟩
    rintro _ ⟨z, rfl⟩
    exact M z
  obtain ⟨a, ha⟩ := hd.exists_const_forall_eq_of_bounded hbd
  refine ⟨a, fun z => ?_⟩
  have hh : ∀ z : ℂ, HasDerivAt (fun w => g w - a * w) 0 z := by
    intro w
    have H := (hg w).hasDerivAt.sub ((hasDerivAt_id w).const_mul a)
    change HasDerivAt (fun w => g w - a * w) (deriv g w - a * 1) w at H
    simpa [ha w] using H
  have H := is_const_of_deriv_eq_zero (fun w => (hh w).differentiableAt) (fun w => (hh w).deriv) z 0
  linear_combination H

noncomputable def spec (p : Polynomial (Polynomial ℂ)) (z : ℂ) : Polynomial ℂ :=
  p.map (Polynomial.evalRingHom (Complex.exp z))

lemma specialization (p : Polynomial (Polynomial ℂ)) (hp : p.natDegree ≠ 0)
    {kn k0 kd : ℕ} {cn c0 cd : ℂ} (hn : cn ≠ 0) (hd : cd ≠ 0)
    (hmn : p.leadingCoeff = monomial kn cn) (hm0 : p.coeff 0 = monomial k0 c0)
    (hmd : p.discr = monomial kd cd) (z : ℂ) :
    (spec p z).natDegree = p.natDegree ∧
    (spec p z).leadingCoeff = cn * Complex.exp z ^ kn ∧
    ((spec p z).coeff 0 = c0 * Complex.exp z ^ k0) ∧ (spec p z).Separable := by
  let ev := Polynomial.evalRingHom (Complex.exp z)
  have hnz : ev p.leadingCoeff ≠ 0 := by simp [ev, hmn, hn, Complex.exp_ne_zero]
  have hdeg : (spec p z).natDegree = p.natDegree := by
    apply le_antisymm natDegree_map_le
    exact le_natDegree_of_ne_zero (by simpa [spec, ev] using hnz)
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · rw [leadingCoeff, hdeg, spec, coeff_map, coeff_natDegree, hmn]; simp
  · simp [spec, hm0]
  · change IsCoprime _ _
    by_contra hc
    have H := Polynomial.resultant_deriv (f := p) (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hp))
    have HH := congrArg ev H
    have hz : ev p.discr ≠ 0 := by simp [ev, hmd, hd, Complex.exp_ne_zero]
    have hder : (spec p z).derivative.natDegree = p.natDegree - 1 := by
      rw [Polynomial.natDegree_derivative, hdeg]
    have hres : (spec p z).resultant (spec p z).derivative = 0 := by
      apply Polynomial.resultant_eq_zero_iff.mpr
      exact ⟨Or.inl (fun h => hp (by simpa [h] using hdeg.symm)), hc⟩
    rw [← resultant_map_map, ← derivative_map] at HH
    change (spec p z).resultant (spec p z).derivative p.natDegree (p.natDegree - 1) = _ at HH
    rw [← hder, ← hdeg, hres, map_mul, map_mul, map_pow, map_neg, map_one] at HH
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) hnz) hz) HH.symm

lemma triangular (H : ℂ × ℂ → ℂ) (z : ℂ × ℂ) (ha : AnalyticAt ℂ H z)
    (hb : fderiv ℂ H z (0,1) ≠ 0) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasStrictFDerivAt (fun w => (w.1, H w)) (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z := by
  let D := fderiv ℂ H z
  let T := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod D
  change D (0,1) ≠ 0 at hb
  have hT (w : ℂ × ℂ) : T w = (w.1, w.1 * D (1,0) + w.2 * D (0,1)) := by
    have hw : w = w.1 • ((1,0) : ℂ × ℂ) + w.2 • ((0,1) : ℂ × ℂ) := by ext <;> simp
    change (w.1, D w) = _
    congr 1
    calc
      D w = D (w.1 • ((1,0) : ℂ × ℂ) + w.2 • ((0,1) : ℂ × ℂ)) := congrArg D hw
      _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  have hbij : Bijective T := by
    constructor
    · intro u v huv
      rw [hT, hT] at huv
      obtain ⟨h1,h2⟩ := Prod.mk.inj huv
      rw [h1, add_right_inj, mul_left_inj' hb] at h2
      exact Prod.ext h1 h2
    · intro w
      refine ⟨(w.1, (w.2 - w.1 * D (1,0)) / D (0,1)), ?_⟩
      rw [hT]
      congr 1
      change w.1 * D (1,0) + ((w.2 - w.1 * D (1,0)) / D (0,1)) * D (0,1) = w.2
      rw [div_mul_cancel₀ _ hb, add_sub_cancel]
  let L := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨L, ?_⟩
  exact (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt.prodMk ha.hasStrictFDerivAt

lemma polynomial_analytic (p : Polynomial (Polynomial ℂ)) (z : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => (spec p w.1).eval w.2) z := by
  have he : (fun w : ℂ × ℂ => (spec p w.1).eval w.2) =
      fun w => ∑ i ∈ p.support, (p.coeff i).eval (Complex.exp w.1) * w.2 ^ i := by
    funext w
    rw [spec, eval_map, eval₂_eq_sum, Polynomial.sum]
    rfl
  rw [he]
  refine Finset.analyticAt_fun_sum _ (fun i _ => ?_)
  have h : AnalyticAt ℂ (fun w : ℂ × ℂ => Complex.exp w.1) z := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z).cexp
  exact (h.aeval_polynomial (p.coeff i)).mul (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z).pow i)

lemma polynomial_triangular (p : Polynomial (Polynomial ℂ))
    (hp : ∀ z, (spec p z).Separable) (z : ℂ × ℂ)
    (hz : (spec p z.1).IsRoot z.2) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasStrictFDerivAt (fun w => (w.1, (spec p w.1).eval w.2))
      (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z := by
  let H : ℂ × ℂ → ℂ := fun w => (spec p w.1).eval w.2
  have hA := polynomial_analytic p z
  apply triangular H z hA
  have hv : HasDerivAt (fun y : ℂ => (z.1,y)) (0,1) z.2 := by
    exact (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have he := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2 hv
  have hv' : HasDerivAt (fun y : ℂ => (spec p z.1).eval y) (fderiv ℂ H z (0,1)) z.2 := he
  rw [hv'.unique ((spec p z.1).hasDerivAt z.2)]
  intro hc
  obtain ⟨r, s, heq⟩ := hp z.1
  have hh := congrArg (Polynomial.evalRingHom z.2) heq
  simp [hz.eq_zero, hc] at hh

lemma graph_cover {H : ℂ × ℂ → ℂ}
    (hc : Continuous H)
    (hfin : ∀ x, {y | H (x, y) = 0}.Finite)
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ R : ℝ, ∀ x ∈ K, ∀ y, H (x,y) = 0 → ‖y‖ ≤ R)
    (hd : ∀ z, H z = 0 → ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      HasStrictFDerivAt (fun w => (w.1, H w)) (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z) :
    IsCoveringMap (fun z : {z // H z = 0} => z.val.1) := by
  classical
  let S : Set (ℂ × ℂ) := {z | H z = 0}
  let p : S → ℂ := fun z => z.val.1
  have hS : IsClosed S := isClosed_eq hc continuous_const
  have hproper : IsProperMap p := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_fst.comp continuous_subtype_val, ?_⟩
    intro K hK
    obtain ⟨R, hR⟩ := hb K hK
    have hset : (Subtype.val : S → ℂ × ℂ) '' (p ⁻¹' K) = S ∩ (K ×ˢ Metric.closedBall 0 R) := by
      ext q
      constructor
      · rintro ⟨⟨q, hq⟩, hk, rfl⟩
        exact ⟨hq, hk, by simpa [Metric.mem_closedBall, dist_zero_right] using hR q.1 hk q.2 hq⟩
      · rintro ⟨hq, hk, -⟩
        exact ⟨⟨q, hq⟩, hk, rfl⟩
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [hset, inter_comm]
    exact (hK.prod (isCompact_closedBall _ _)).inter_right hS
  change IsCoveringMap p
  intro x
  apply hproper.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
  · have hset : (p ⁻¹' {x}) ⊆ (fun y : {y // H (x,y) = 0} => (⟨(x,y), y.property⟩ : S)) '' univ := by
      rintro ⟨⟨z, y⟩, hy⟩ hz
      change z = x at hz
      subst z
      exact ⟨⟨y, hy⟩, trivial, rfl⟩
    letI : Finite {y // H (x,y) = 0} := (hfin x).to_subtype
    exact (Set.toFinite _ |>.image _).subset hset
  · intro a _
    obtain ⟨L, hL⟩ := hd a a.property
    let F : ℂ × ℂ → ℂ × ℂ := fun w => (w.1, H w)
    let e := hL.toOpenPartialHomeomorph F
    have ha : a.val ∈ e.source := hL.mem_toOpenPartialHomeomorph_source
    let j : ℂ → ℂ × ℂ := fun z => (z, 0)
    have hj : Continuous j := by dsimp [j]; fun_prop
    let ht : ∀ z, j z ∈ e.target → H (e.symm (j z)) = 0 := fun z hz =>
      congrArg Prod.snd (e.right_inv hz)
    let inv : ℂ → S := fun z => if hz : j z ∈ e.target then ⟨e.symm (j z), ht z hz⟩ else a
    have hEq (b : S) : j (p b) = e b.val := by
      change (b.val.1, 0) = (b.val.1, H b.val)
      rw [b.property]
    let φ : OpenPartialHomeomorph S ℂ := {
      toFun := p
      invFun := inv
      source := Subtype.val ⁻¹' e.source
      target := j ⁻¹' e.target
      map_source' := by
        intro b hb
        simpa only [mem_preimage, hEq b] using e.map_source hb
      map_target' := by
        intro z hz
        change j z ∈ e.target at hz
        simpa [inv, hz] using e.map_target hz
      left_inv' := by
        intro b hb
        have ht' : j (p b) ∈ e.target := hEq b ▸ e.map_source hb
        apply Subtype.ext
        change (inv (p b)).val = b.val
        dsimp only [inv]
        rw [dif_pos ht']
        exact (congrArg e.symm (hEq b)).trans (e.left_inv hb)
      right_inv' := by
        intro z hz
        change j z ∈ e.target at hz
        change p (inv z) = z
        dsimp only [inv]
        rw [dif_pos hz]
        exact congrArg Prod.fst (e.right_inv hz)
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage hj
      continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        apply IsEmbedding.subtypeVal.continuousOn_iff.mpr
        have hh : ContinuousOn (e.symm ∘ j) (j ⁻¹' e.target) :=
          e.symm.continuousOn.comp hj.continuousOn (fun _ h => h)
        refine hh.congr (fun z hz => ?_)
        change j z ∈ e.target at hz
        change (inv z).val = e.symm (j z)
        dsimp only [inv]
        rw [dif_pos hz] }
    exact ⟨φ, ha, rfl⟩

lemma graph_branches {H : ℂ × ℂ → ℂ}
    (hc : IsCoveringMap (fun z : {z // H z = 0} => z.val.1))
    (hd : ∀ z, H z = 0 → ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      HasStrictFDerivAt (fun w => (w.1, H w)) (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z)
    (x y : ℂ) (h : H (x,y) = 0) :
    ∃ u : C(ℂ, {z // H z = 0}), u x = ⟨(x,y),h⟩ ∧ (∀ z, (u z).val.1 = z) ∧
      Differentiable ℂ (fun z => (u z).val.2) := by
  obtain ⟨U, ⟨hU, he⟩, -⟩ := hc.existsUnique_continuousMap_lifts (ContinuousMap.id ℂ) x ⟨(x,y),h⟩ rfl
  have he' (z : ℂ) : (U z).val.1 = z := congrFun he z
  refine ⟨U, hU, he', fun z => ?_⟩
  let g : ℂ → ℂ × ℂ := fun z => (U z).val
  obtain ⟨L, hL⟩ := hd (g z) (U z).property
  have eq : ∀ z, ((g z).1, H (g z)) = (z, 0) := fun w => Prod.ext (he' w) (U w).property
  have hf : DifferentiableAt ℂ g z :=
    (hL.hasFDerivAt.of_comp_of_leftInverse (f'symm := (L.symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
      (continuous_subtype_val.comp U.continuous).continuousAt
      (show DifferentiableAt ℂ (fun z : ℂ => (z, (0 : ℂ))) z by fun_prop).hasFDerivAt
      (Filter.Eventually.of_forall eq) L.symm_apply_apply).differentiableAt
  exact hf.snd

lemma exp_deriv (a c z : ℂ) :
    HasDerivAt (fun w => c * Complex.exp (a * w)) (a * (c * Complex.exp (a * z))) z := by
  have h := ((Complex.hasDerivAt_exp (a*z)).comp z ((hasDerivAt_id z).const_mul a)).const_mul c
  have he : c * (Complex.exp (a*z) * (a*1)) = a * (c * Complex.exp (a*z)) := by ring
  rw [he] at h
  exact h

lemma same_slope {H : ℂ × ℂ → ℂ}
    (hc : IsCoveringMap (fun z : {z // H z = 0} => z.val.1))
    (hn : ∀ z, H z = 0 → z.2 ≠ 0)
    (U V : C(ℂ, {z // H z = 0})) (a b : ℂ)
    (hu : ∀ z, (U z).val.1 = z) (hv : ∀ z, (V z).val.1 = z)
    (he : ∀ z, (U z).val.2 = (U 0).val.2 * Complex.exp (a*z))
    (hf : ∀ z, (V z).val.2 = (V 0).val.2 * Complex.exp (b*z)) : a = b := by
  by_contra hab
  have hu0 := hn _ (U 0).property
  have hv0 := hn _ (V 0).property
  let t : ℂ := Complex.log ((V 0).val.2 / (U 0).val.2) / (a - b)
  have ht : (a - b) * t = Complex.log ((V 0).val.2 / (U 0).val.2) := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr hab]
  have ht' := congrArg Complex.exp ht
  rw [Complex.exp_log (div_ne_zero hv0 hu0), sub_mul, Complex.exp_sub] at ht'
  have hUV : U t = V t := by
    apply Subtype.ext
    apply Prod.ext ((hu t).trans (hv t).symm)
    rw [he t, hf t]
    simpa [mul_comm] using (div_eq_div_iff (Complex.exp_ne_zero _) hu0).mp ht'
  obtain ⟨W, -, huniq⟩ := hc.existsUnique_continuousMap_lifts (ContinuousMap.id ℂ) t (U t) (hu t)
  have hUV' : U = V := (huniq U ⟨rfl, funext hu⟩).trans (huniq V ⟨hUV.symm, funext hv⟩).symm
  have he' : (fun z => (U 0).val.2 * Complex.exp (a*z)) = fun z => (U 0).val.2 * Complex.exp (b*z) := by
    funext z
    rw [← he z, hUV', ← hf z]
  have hD := (exp_deriv a (U 0).val.2 0).unique (by rw [he']; exact exp_deriv b (U 0).val.2 0)
  apply hab
  exact mul_right_cancel₀ hu0 (by simpa using hD)

lemma common_slope {H : ℂ × ℂ → ℂ}
    (hc : IsCoveringMap (fun z : {z // H z = 0} => z.val.1))
    (hn : ∀ z, H z = 0 → z.2 ≠ 0)
    (hroot : ∃ y, H (0,y) = 0)
    (hb : ∀ x y, H (x,y) = 0 → ∃ (U : C(ℂ, {z // H z = 0})) (a : ℂ),
      (U x).val.2 = y ∧ (∀ z, (U z).val.1 = z) ∧
      (∀ z, (U z).val.2 = (U 0).val.2 * Complex.exp (a*z))) :
    ∃ a : ℂ, ∀ z y, H (z,y) = 0 ↔ ∃ r, H (0,r) = 0 ∧ y = Complex.exp (a*z) * r := by
  obtain ⟨y, hy⟩ := hroot
  obtain ⟨U, a, -, hu, hU⟩ := hb 0 y hy
  refine ⟨a, fun z y => ⟨?_, ?_⟩⟩
  · intro hy
    obtain ⟨V, b, he, hv, hV⟩ := hb z y hy
    have h := same_slope hc hn U V a b hu hv hU hV
    have h0 : H (0,(V 0).val.2) = 0 := by
      rw [show ((0 : ℂ),(V 0).val.2) = (V 0).val from Prod.ext (hv 0).symm rfl]
      exact (V 0).property
    refine ⟨(V 0).val.2, h0, ?_⟩
    rw [← he, hV, h, mul_comm]
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨V, b, he, hv, hV⟩ := hb 0 r hr
    have h := same_slope hc hn U V a b hu hv hU hV
    rw [h, ← he, mul_comm, ← hV z]
    rw [show (z,(V z).val.2) = (V z).val from Prod.ext (hv z).symm rfl]
    exact (V z).property

lemma root_growth (p : Polynomial (Polynomial ℂ)) (kn : ℕ) (cn : ℂ) (hn : cn ≠ 0)
    (hl : ∀ z, (spec p z).leadingCoeff = cn * Complex.exp z ^ kn) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z y, (spec p z).IsRoot y → ‖y‖ ≤ Real.exp (B * (1 + ‖z‖)) := by
  classical
  let K : ℕ := (Finset.range p.natDegree).sup (fun i => (p.coeff i).natDegree)
  let C : ℝ := ∑ i ∈ Finset.range p.natDegree, ∑ j ∈ (p.coeff i).support, ‖(p.coeff i).coeff j‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hn' (z : ℂ) : spec p z ≠ 0 := by
    intro h
    simpa [h, hn, Complex.exp_ne_zero] using hl z
  have hdeg (z : ℂ) : (spec p z).natDegree ≤ p.natDegree := natDegree_map_le
  have hk (z : ℂ) (i : ℕ) (hi : i < p.natDegree) :
      ‖(spec p z).coeff i‖ ≤ C * Real.exp ((K : ℝ) * ‖z‖) := by
    simp only [spec, coeff_map, coe_evalRingHom, eval_eq_sum, Polynomial.sum]
    refine (norm_sum_le _ _).trans ?_
    have XX : ∀ j ∈ (p.coeff i).support, ‖(p.coeff i).coeff j * Complex.exp z ^ j‖ ≤
        ‖(p.coeff i).coeff j‖ * Real.exp ((K : ℝ) * ‖z‖) := by
      intro j hj
      rw [norm_mul, norm_pow, Complex.norm_exp, ← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have hjK := (le_natDegree_of_mem_supp j hj).trans (Finset.le_sup (f := fun i => (p.coeff i).natDegree) (Finset.mem_range.mpr hi))
      exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hjK) (norm_nonneg z))
    calc
      _ ≤ ∑ j ∈ (p.coeff i).support, ‖(p.coeff i).coeff j‖ * Real.exp ((K : ℝ) * ‖z‖) := Finset.sum_le_sum XX
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact Finset.single_le_sum (f := fun i => ∑ j ∈ (p.coeff i).support, ‖(p.coeff i).coeff j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hi)
  let A : ℝ := C / ‖cn‖ + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith [div_nonneg hC (norm_nonneg cn)]
  let B : ℝ := Real.log A + (K : ℝ) + kn
  have hB : 0 ≤ B := by
    dsimp [B]
    linarith [Real.log_nonneg hA, (Nat.cast_nonneg K : (0 : ℝ) ≤ K), (Nat.cast_nonneg kn : (0 : ℝ) ≤ kn)]
  refine ⟨B, hB, fun z y hy => ?_⟩
  let D : ℝ := C * Real.exp ((K : ℝ) * ‖z‖)
  let Dn : ℝ≥0 := ⟨D, mul_nonneg hC (Real.exp_pos _).le⟩
  have hsup : ((Finset.range (spec p z).natDegree).sup fun i => ‖(spec p z).coeff i‖₊) ≤ Dn :=
    Finset.sup_le fun i hi => hk z i ((Finset.mem_range.mp hi).trans_le (hdeg z))
  have hroot := (hy.norm_lt_cauchyBound (hn' z)).le
  rw [cauchyBound] at hroot
  have hroot' := hroot.trans (add_le_add (div_le_div_of_nonneg_right hsup (show 0 ≤ ‖(spec p z).leadingCoeff‖₊ from bot_le)) (le_refl (1 : ℝ≥0)))
  have HH : ‖y‖ ≤ D / ‖(spec p z).leadingCoeff‖ + 1 := by exact_mod_cast hroot'
  rw [hl, norm_mul, norm_pow, Complex.norm_exp, ← Real.exp_nat_mul] at HH
  have H0 : 0 < ‖cn‖ := norm_pos_iff.mpr hn
  have hE : Real.exp ((kn : ℝ) * (-z.re)) ≤ Real.exp ((kn : ℝ) * ‖z‖) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (Complex.abs_re_le_norm z)) (by positivity)
  have he : 1 ≤ Real.exp (((K : ℝ)+kn)*‖z‖) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  calc
    ‖y‖ ≤ D / (‖cn‖ * Real.exp ((kn : ℝ) * z.re)) + 1 := HH
    _ = (C / ‖cn‖) * (Real.exp ((K : ℝ) * ‖z‖) * Real.exp ((kn : ℝ) * (-z.re))) + 1 := by
      rw [mul_neg, Real.exp_neg]
      dsimp [D]
      field_simp
    _ ≤ A * Real.exp (((K : ℝ)+kn)*‖z‖) := by
      dsimp [A]
      rw [add_mul, one_mul]
      apply add_le_add _ he
      rw [add_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le) (div_nonneg hC H0.le)
    _ ≤ Real.exp (B * (1 + ‖z‖)) := by
      rw [← Real.exp_log (show 0 < A by linarith), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [B]
      nlinarith [Real.log_nonneg hA, (Nat.cast_nonneg K : (0 : ℝ) ≤ K), (Nat.cast_nonneg kn : (0 : ℝ) ≤ kn), mul_nonneg (Real.log_nonneg hA) (norm_nonneg z)]

lemma scale_coeff (P Q : Polynomial ℂ) (s t : ℂ) (hs : s ≠ 0)
    (hp : P.Separable) (hq : Q.Separable) (hl : Q.leadingCoeff = t * P.leadingCoeff)
    (hr : ∀ y, Q.IsRoot y ↔ ∃ r, P.IsRoot r ∧ y = s * r) (i : ℕ) :
    Q.coeff i = t * (P.coeff i * s ^ (P.natDegree - i)) := by
  classical
  have hP : P ≠ 0 := hp.ne_zero
  have hQ : Q ≠ 0 := hq.ne_zero
  have roots : Q.roots = (P.scaleRoots s).roots := by
    rw [roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hs)]
    apply (Multiset.Nodup.ext (Polynomial.nodup_roots hq) ((Polynomial.nodup_roots hp).map (mul_right_injective₀ hs))).mpr
    intro y
    rw [mem_roots hQ, Multiset.mem_map, hr y]
    simp [mem_roots hP, eq_comm, and_comm]
  have hp' : (P.scaleRoots s).Splits := IsAlgClosed.splits _
  have hq' : Q.Splits := IsAlgClosed.splits _
  have hQeq : Q = Polynomial.C t * (P.scaleRoots s) := by
    calc
      Q = Polynomial.C Q.leadingCoeff * (Q.roots.map (fun x => X - Polynomial.C x)).prod := hq'.eq_prod_roots
      _ = Polynomial.C t * (Polynomial.C (P.scaleRoots s).leadingCoeff * ((P.scaleRoots s).roots.map (fun x => X - Polynomial.C x)).prod) := by
        rw [roots, hl, leadingCoeff_scaleRoots, map_mul, mul_assoc]
      _ = _ := by rw [← hp'.eq_prod_roots]
  rw [hQeq, coeff_C_mul, coeff_scaleRoots]

lemma exp_coeff (P : Polynomial ℂ) (a : ℂ)
    (h : ∀ z, P.eval (Complex.exp z) = P.eval 1 * Complex.exp (a*z)) (j : ℕ) (hj : P.coeff j ≠ 0) :
    (j : ℂ) = a := by
  have he (z : ℂ) : (X * P.derivative).eval (Complex.exp z) = (Polynomial.C a * P).eval (Complex.exp z) := by
    have h1 := (P.hasDerivAt (Complex.exp z)).comp z (Complex.hasDerivAt_exp z)
    have h2 : HasDerivAt (fun w => P.eval (Complex.exp w)) (a * (P.eval 1 * Complex.exp (a*z))) z := by
      rw [funext h]; exact exp_deriv a (P.eval 1) z
    simpa [mul_comm, h z] using h1.unique h2
  have hP : X * P.derivative = Polynomial.C a * P := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
    intro x hx
    have hx' : x ≠ 0 := fun heq => hx.2 (by simp [heq])
    simpa [Complex.exp_log hx'] using he (Complex.log x)
  have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff j) hP
  cases j with
  | zero =>
    simp only [coeff_X_mul_zero, coeff_C_mul, Nat.cast_zero] at hc ⊢
    exact mul_right_cancel₀ hj (by simpa using hc)
  | succ j =>
    simp only [coeff_X_mul, coeff_derivative, coeff_C_mul] at hc
    exact mul_right_cancel₀ hj (by simpa [mul_comm] using hc)

lemma cast_finish (n i j kn k0 : ℕ) (hi : i ≤ n) (a : ℂ)
    (h0 : (k0 : ℂ) = kn + n * a) (h : (j : ℂ) = kn + (↑(n-i) : ℂ) * a) :
    (n : ℤ) * (j : ℤ) + ((k0 : ℤ) - kn) * (i : ℤ) = (n : ℤ) * k0 := by
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [Nat.cast_sub hi] at h
  linear_combination (n : ℂ) * h + ((i : ℂ) - n) * h0

lemma coeff_as (f : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    ((asPolynomialInY f).coeff (m 1)).coeff (m 0) = f.coeff m := by
  classical
  let P : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom ((Polynomial.C : Polynomial ℂ →+* Polynomial (Polynomial ℂ)).comp Polynomial.C)
    (fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)
  change ((P f).coeff (m 1)).coeff (m 0) = f.coeff m
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial d c =>
    have hh : P (MvPolynomial.monomial d c) = Polynomial.monomial (d 1) (Polynomial.monomial (d 0) c) := by
      unfold P
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp [← map_pow, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hh]
    by_cases h : d = m
    · subst d; simp
    · have hn : ¬ (d 1 = m 1 ∧ d 0 = m 0) := by
        rintro ⟨h1, h0⟩
        apply h
        ext i
        fin_cases i <;> [exact h0; exact h1]
      by_cases h1 : d 1 = m 1
      · have h0 : d 0 ≠ m 0 := fun h0 => hn ⟨h1,h0⟩
        simp [Polynomial.coeff_monomial, MvPolynomial.coeff_monomial, h, h1, h0]
      · simp [Polynomial.coeff_monomial, MvPolynomial.coeff_monomial, h, h1]

lemma weight_finish (f : MvPolynomial (Fin 2) ℂ) (A B D : ℤ) (hn : A ≠ 0)
    (h : ∀ i j, ((asPolynomialInY f).coeff i).coeff j ≠ 0 → A * (j : ℤ) + B * (i : ℤ) = D) :
    ∃ (w : Fin 2 → ℤ) (d : ℤ), w ≠ 0 ∧ MvPolynomial.IsWeightedHomogeneous w f d := by
  refine ⟨![A, B], D, fun he => hn ?_, ?_⟩
  · simpa using congrFun he 0
  · intro m hm
    have hc : ((asPolynomialInY f).coeff (m 1)).coeff (m 0) ≠ 0 := by rwa [coeff_as]
    have H := h (m 1) (m 0) hc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun i (c : ℕ) => c • (![A, B] : Fin 2 → ℤ) i) (fun _ => zero_nsmul _), Fin.sum_univ_two]
    simpa [nsmul_eq_mul, mul_comm] using H

end OMA.MonomialDiscriminant

open OMA.MonomialDiscriminant

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_431454.main := by
  intro f
  dsimp only
  intro _ _ hm0 hmn hd
  let p := asPolynomialInY f
  change IsNonzeroMonomial (p.coeff 0) at hm0
  change IsNonzeroMonomial p.leadingCoeff at hmn
  change IsNonzeroMonomial (discY p) at hd
  obtain ⟨k0,c0,hc0,hm0⟩ := hm0
  by_cases hdeg : p.natDegree = 0
  · apply weight_finish f 1 0 k0 one_ne_zero
    intro i j hj
    change (p.coeff i).coeff j ≠ 0 at hj
    have hi : i = 0 := by
      by_contra hn
      have H := coeff_eq_zero_of_natDegree_lt (p := p) (show p.natDegree < i by omega)
      simp [H] at hj
    subst i
    have hj' : k0 = j := by
      by_contra h
      simp [hm0, coeff_monomial, h] at hj
    subst j
    simp
  rw [discY, if_neg hdeg] at hd
  obtain ⟨kn,cn,hcn,hmn⟩ := hmn
  obtain ⟨kd,cd,hcd,hmd⟩ := hd
  have hs := specialization p hdeg hcn hcd hmn hm0 hmd
  have hsep (z : ℂ) : (spec p z).Separable := (hs z).2.2.2
  let H : ℂ × ℂ → ℂ := fun w => (spec p w.1).eval w.2
  have hn (z : ℂ × ℂ) (hz : H z = 0) : z.2 ≠ 0 := by
    intro he
    change (spec p z.1).eval z.2 = 0 at hz
    rw [he, ← Polynomial.coeff_zero_eq_eval_zero, (hs z.1).2.2.1] at hz
    exact mul_ne_zero hc0 (pow_ne_zero _ (Complex.exp_ne_zero _)) hz
  obtain ⟨B,hB,hgrowth⟩ := root_growth p kn cn hcn (fun z => (hs z).2.1)
  have hdiff (z : ℂ × ℂ) (hz : H z = 0) := polynomial_triangular p hsep z hz
  have hcov : IsCoveringMap (fun z : {z // H z = 0} => z.val.1) := by
    refine graph_cover (continuous_iff_continuousAt.mpr (fun z => (polynomial_analytic p z).continuousAt))
      (fun z => Polynomial.finite_setOfPred_isRoot (hsep z).ne_zero) ?_ hdiff
    intro K hK
    obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
    refine ⟨Real.exp (B * (1 + R)), fun z hz y hy => (hgrowth z y hy).trans (Real.exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_left (by linarith [hR z hz]) hB
  have hr : ∃ y, H (0,y) = 0 := by
    change ∃ y, (spec p 0).IsRoot y
    apply Complex.exists_root
    rw [← natDegree_pos_iff_degree_pos, (hs 0).1]
    exact Nat.pos_of_ne_zero hdeg
  obtain ⟨a, ha⟩ := common_slope hcov hn hr (fun x y hxy => by
    obtain ⟨U,hU,he,hu⟩ := graph_branches hcov hdiff x y hxy
    let u : ℂ → ℂ := fun z => (U z).val.2
    obtain ⟨g,hg,hge⟩ := exp_log_lift (u := u) hu (fun z => hn _ (U z).property)
    have hgrowth' (z : ℂ) : (g z).re ≤ B * (1 + ‖z‖) := by
      have hUr : H (z,u z) = 0 := by
        rw [show (z,u z) = (U z).val from Prod.ext (he z).symm rfl]
        exact (U z).property
      have hh := hgrowth z (u z) hUr
      rw [← hge z, Complex.norm_exp] at hh
      exact Real.exp_le_exp.mp hh
    obtain ⟨a,ha⟩ := affine_of_real_growth hg hB hgrowth'
    refine ⟨U,a,congrArg (fun z : {z // H z = 0} => z.val.2) hU,he,fun z => ?_⟩
    change u z = u 0 * _
    rw [← hge z, ha z, Complex.exp_add, hge 0, mul_comm])
  have hform (i : ℕ) (z : ℂ) : (p.coeff i).eval (Complex.exp z) =
      (p.coeff i).eval 1 * Complex.exp (((kn : ℂ) + (↑(p.natDegree-i) : ℂ) * a) * z) := by
    have hl : (spec p z).leadingCoeff = Complex.exp z ^ kn * (spec p 0).leadingCoeff := by
      rw [(hs z).2.1, (hs 0).2.1]
      simp [mul_comm]
    have hh := scale_coeff (spec p 0) (spec p z) _ _ (Complex.exp_ne_zero (a*z)) (hsep 0) (hsep z) hl (ha z) i
    rw [(hs 0).1] at hh
    have hpz (z : ℂ) : (spec p z).coeff i = (p.coeff i).eval (Complex.exp z) :=
      coeff_map (Polynomial.evalRingHom (Complex.exp z)) i
    rw [hpz z, hpz 0, Complex.exp_zero] at hh
    rw [hh, add_mul, Complex.exp_add, Complex.exp_nat_mul z kn,
      mul_assoc (↑(p.natDegree-i) : ℂ) a z, Complex.exp_nat_mul (a*z) (p.natDegree-i)]
    ring
  have hc0' : (p.coeff 0).coeff k0 ≠ 0 := by simpa [hm0] using hc0
  have hk0 := exp_coeff (p.coeff 0) _ (hform 0) k0 hc0'
  rw [Nat.sub_zero] at hk0
  apply weight_finish f p.natDegree ((k0 : ℤ) - kn) ((p.natDegree : ℤ) * k0) (by exact_mod_cast hdeg)
  intro i j hj
  change (p.coeff i).coeff j ≠ 0 at hj
  have hi : i ≤ p.natDegree := by
    by_contra! h
    simp [coeff_eq_zero_of_natDegree_lt h] at hj
  exact cast_finish p.natDegree i j kn k0 hi a hk0 (exp_coeff (p.coeff i) _ (hform i) j hj)
