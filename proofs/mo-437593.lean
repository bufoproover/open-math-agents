import OMAStatements.S_mo_437593

open OMA.S_mo_437593 Algebra.TensorProduct Filter Polynomial
open scoped Topology TensorProduct BigOperators

set_option maxHeartbeats 1000000 in
lemma germFlatObstruction {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (e : S →+* ℂ) (a b : R) (h : S)
    (hh : f a * h = f b) (hs : ∀ s t : R, a * s = b * t → e (f t) = 0) : ¬f.Flat := by
  classical
  intro hf
  letI := f.toAlgebra
  letI : Module.Flat R S := hf
  have hm (r : R) (s : S) : r • s = f r * s := Algebra.smul_def r s
  let v : Fin 2 → R := ![a, -b]
  let w : Fin 2 → S := ![h, 1]
  have hr : ∑ i : Fin 2, v i • w i = 0 := by
    simp [v, w, Fin.sum_univ_two, hm, hh]
  obtain ⟨k, c, y, hy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := v) (x := w) hr
  have hz (j : Fin k) : e (f (c 1 j)) = 0 := by
    apply hs (c 0 j)
    specialize hc j
    simpa [v, Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using hc
  have h1 := congrArg e (hy 1)
  simp [w, hm, hz] at h1

lemma germFlatIntoField {R K : Type} [CommRing R] [IsDomain R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) : f.Flat := by
  let g : FractionRing R →+* K := IsFractionRing.lift hf
  have he : g.comp (algebraMap R (FractionRing R)) = f := by
    ext x
    exact IsFractionRing.lift_algebraMap hf x
  rw [← he]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
    (RingHom.Flat.of_isField (Field.toIsField _) g)

set_option maxHeartbeats 1000000 in
lemma germRegularTensor {B K : Type} [CommRing B] [IsDomain B] [Field K] [Algebra B K]
    (u : K) (hu : Function.Injective (Polynomial.aeval u : Polynomial B →ₐ[B] K))
    (t : K ⊗[B] K) (ht : ((u ⊗ₜ[B] 1) - (1 ⊗ₜ[B] u)) * t = 0) : t = 0 := by
  let g : Polynomial B →ₐ[B] K := Polynomial.aeval u
  let f : K ⊗[B] Polynomial B →ₐ[K] K ⊗[B] K := Algebra.TensorProduct.lTensor K g
  let x : K ⊗[B] Polynomial B := (u ⊗ₜ[B] 1) - (1 ⊗ₜ[B] Polynomial.X)
  have hf : f.toRingHom.Flat := RingHom.Flat.lTensor K (germFlatIntoField g.toRingHom hu)
  letI := f.toRingHom.toAlgebra
  letI : Module.Flat (K ⊗[B] Polynomial B) (K ⊗[B] K) := hf
  let q := (polyEquivTensor B K).symm
  letI : IsDomain (K ⊗[B] Polynomial B) := Function.Injective.isDomain q q.injective
  have hx : x ≠ 0 := by
    intro h
    have H := congrArg (fun z => (q z).coeff 1) h
    simp [q, x, polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.coeff_smul, Polynomial.coeff_one] at H
  have hx' : x ∈ nonZeroDivisors (K ⊗[B] Polynomial B) := mem_nonZeroDivisors_iff_ne_zero.mpr hx
  have hir := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := K ⊗[B] K) hx'
  apply hir (a₁ := t) (a₂ := 0)
  change f x * t = f x * 0
  simpa [f, x, g] using ht

set_option maxHeartbeats 1800000 in
lemma hgPreserveDiag {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]
    (j : A →ₐ[ℂ] K) (x u : A)
    (hh : Function.Injective (Polynomial.eval₂RingHom
      (Polynomial.aeval (j x) : Polynomial ℂ →ₐ[ℂ] K).toRingHom (j u)))
    (s t : A ⊗[ℂ] A)
    (h : (x ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] x) * s = (u ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] u) * t) :
    j (lmul' ℂ t) = 0 := by
  let B := Polynomial ℂ
  letI : Algebra B K := (Polynomial.aeval (j x)).toRingHom.toAlgebra
  letI : IsScalarTower ℂ B K := IsScalarTower.of_algebraMap_eq' (Polynomial.aeval (j x)).comp_algebraMap.symm
  let l : K →ₐ[ℂ] K ⊗[B] K := (includeLeft (R := B) (S := B) (A := K) (B := K)).restrictScalars ℂ
  let r : K →ₐ[ℂ] K ⊗[B] K := (includeRight (R := B) (A := K) (B := K)).restrictScalars ℂ
  have hcomm (a b : A) : Commute ((l.comp j) a) ((r.comp j) b) := mul_comm _ _
  let q : A ⊗[ℂ] A →ₐ[ℂ] K ⊗[B] K := Algebra.TensorProduct.lift (l.comp j) (r.comp j) hcomm
  have hq (a b : A) : q (a ⊗ₜ[ℂ] b) = j a ⊗ₜ[B] j b := by
    calc
      q (a ⊗ₜ[ℂ] b) = (l.comp j) a * (r.comp j) b :=
        Algebra.TensorProduct.lift_tmul (l.comp j) (r.comp j) hcomm a b
      _ = _ := by
        change (j a ⊗ₜ[B] (1 : K)) * ((1 : K) ⊗ₜ[B] j b) = _
        simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hx : j x ⊗ₜ[B] (1 : K) = (1 : K) ⊗ₜ[B] j x := by
    have E : algebraMap B K Polynomial.X = j x := Polynomial.aeval_X _
    rw [← E]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul _
  have H := congrArg q h
  simp only [map_mul, map_sub, hq, map_one, hx, sub_self, zero_mul] at H
  have ht := germRegularTensor (B := B) (j u) hh (q t) H.symm
  have hd (z : A ⊗[ℂ] A) : lmul' B (q z) = j (lmul' ℂ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [hq]
      change j a * j b = j (a * b)
      exact (map_mul j a b).symm
    | add a b ha hb => simp [map_add, ha, hb]
  rw [← hd, ht, map_zero]

lemma germAnalyticPoly (z : ℂ) (p : Polynomial (Polynomial ℂ)) :
    AnalyticAt ℂ (fun u : ℂ => p.eval₂ (evalRingHom u) (Complex.exp u)) z := by
  have hp (q : Polynomial ℂ) : AnalyticAt ℂ (fun u => q.eval u) z := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
    | monomial n c => simpa only [eval_monomial, id_eq] using
        (analyticAt_const (v := c)).fun_mul ((analyticAt_id (𝕜 := ℂ) (z := z)).fun_pow n)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
  | monomial n p =>
    simp only [eval₂_monomial]
    exact (hp p).fun_mul (analyticAt_cexp.fun_pow n)

lemma germPolyExp (p : Polynomial (Polynomial ℂ))
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), p.eval₂ (evalRingHom z) (Complex.exp z) = 0) : p = 0 := by
  have he (z : ℂ) : p.eval₂ (evalRingHom z) (Complex.exp z) = 0 := by
    have ha : AnalyticOnNhd ℂ (fun z : ℂ => p.eval₂ (evalRingHom z) (Complex.exp z)) Set.univ :=
      fun z _ => germAnalyticPoly z p
    exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
      (Set.mem_univ 0) hp (Set.mem_univ z)
  have hcomm (z w : ℂ) : (p.eval (C w)).eval z = p.eval₂ (evalRingHom z) w := by
    change evalRingHom z (p.eval (C w)) = _
    rw [← eval₂_at_apply]
    simp
  have hw (w : ℂ) (hw : w ≠ 0) : p.eval (C w) = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq _ 0
    let d : ℂ := 2 * Real.pi * Complex.I
    have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    let g : ℕ → ℂ := fun n => Complex.log w + (n : ℂ) * d
    have hg : Function.Injective g := fun i j hij => by
      have he := mul_right_cancel₀ hd (add_left_cancel hij)
      exact_mod_cast he
    apply (Set.infinite_range_of_injective hg).mono
    rintro _ ⟨n, rfl⟩
    have hgw : Complex.exp (g n) = w := by
      simp [g, d, Complex.exp_add, Complex.exp_log hw]
    simpa [hcomm, ← hgw] using he (g n)
  have hz (z : ℂ) : p.map (evalRingHom z) = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq _ 0
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
    intro w hw'
    have H := congrArg (Polynomial.eval z) (hw w hw'.2)
    simpa [hcomm, Polynomial.eval_map] using H
  apply Polynomial.ext
  intro n
  rw [coeff_zero]
  apply Polynomial.eq_of_infinite_eval_eq _ 0
  apply Set.infinite_univ.mono
  intro z _
  have H := congrArg (fun q : Polynomial ℂ => q.coeff n) (hz z)
  simpa [coeff_map] using H

noncomputable def mkHG {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (hf : AnalyticAt ℂ f 0) : HolomorphicGerm E :=
  ⟨(f : GermZero E), f, hf, rfl⟩

noncomputable def evHG {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    HolomorphicGerm E →ₐ[ℂ] ℂ := by
  let ev : GermZero E → ℂ := fun a => Filter.Germ.liftOn a (fun f => f 0)
    (fun _ _ h => h.eq_of_nhds)
  exact
    { toFun := fun a => ev a.val
      map_zero' := rfl
      map_one' := rfl
      map_add' := by
        rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩
        rfl
      map_mul' := by
        rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩
        rfl
      commutes' := fun c => rfl }

instance instDomainHG : IsDomain (HolomorphicGerm ℂ) := by
  letI : Nontrivial (HolomorphicGerm ℂ) := (evHG (E := ℂ)).toRingHom.domain_nontrivial
  have h : NoZeroDivisors (HolomorphicGerm ℂ) := ⟨by
    rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩ hab
    have hh : (f * g) =ᶠ[𝓝 (0 : ℂ)] 0 :=
      Filter.Germ.coe_eq.mp (congrArg Subtype.val hab)
    have ho := analyticOrderAt_eq_top.mpr hh
    rw [analyticOrderAt_mul hf hg, ENat.add_eq_top] at ho
    rcases ho with ho | ho
    · left
      apply Subtype.ext
      exact Filter.Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp ho)
    · right
      apply Subtype.ext
      exact Filter.Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp ho)⟩
  letI := h
  exact NoZeroDivisors.to_isDomain _

abbrev HG1 := HolomorphicGerm (Fin 1 → ℂ)
abbrev HG2 := HolomorphicGerm ((Fin 1 → ℂ) × (Fin 1 → ℂ))
noncomputable def hgCoord : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
noncomputable def hgLine : ℂ →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
noncomputable def hgX : HolomorphicGerm ℂ := mkHG id analyticAt_id
noncomputable def hgExp : HolomorphicGerm ℂ := mkHG Complex.exp analyticAt_cexp
noncomputable def hgX1 : HG1 := pullback hgCoord hgX
noncomputable def hgExp1 : HG1 := pullback hgCoord hgExp
noncomputable def hgSnd : ((Fin 1 → ℂ) × (Fin 1 → ℂ)) →L[ℂ] ℂ :=
  hgCoord.comp (ContinuousLinearMap.snd ℂ _ _)
noncomputable def hgFst : ((Fin 1 → ℂ) × (Fin 1 → ℂ)) →L[ℂ] ℂ :=
  hgCoord.comp (ContinuousLinearMap.fst ℂ _ _)

lemma hgPoly (p : Polynomial ℂ) :
    ((Polynomial.aeval hgX p : HolomorphicGerm ℂ)).val = ((fun z => p.eval z) : GermZero ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change (aeval hgX p).val + (aeval hgX q).val = _
    rw [hp, hq]
    apply Filter.Germ.coe_eq.mpr
    exact Eventually.of_forall (fun z => (eval_add (x := z) (p := p) (q := q)).symm)
  | monomial n c =>
    rw [aeval_monomial]
    apply Filter.Germ.coe_eq.mpr
    exact Eventually.of_forall (fun z => (eval_monomial (n := n) (a := c) (x := z)).symm)

lemma hgPolyPoly (p : Polynomial (Polynomial ℂ)) :
    (p.eval₂ (Polynomial.aeval hgX).toRingHom hgExp).val =
     ((fun z => p.eval₂ (evalRingHom z) (Complex.exp z)) : GermZero ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add]
    change (p.eval₂ _ hgExp).val + (q.eval₂ _ hgExp).val = _
    rw [hp, hq]
    apply Filter.Germ.coe_eq.mpr
    exact Eventually.of_forall (fun z => (eval₂_add (f := evalRingHom z) (x := Complex.exp z)).symm)
  | monomial n c =>
    rw [eval₂_monomial]
    change (aeval hgX c).val * hgExp.val ^ n = _
    rw [hgPoly]
    simp only [eval₂_monomial]
    rfl

lemma hgSlope : AnalyticAt ℂ (dslope Complex.exp 0) 0 := by
  apply DifferentiableOn.analyticAt (s := Set.univ) _ Filter.univ_mem
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr Complex.differentiable_exp.differentiableOn

noncomputable def hgDiv : HG2 :=
  pullback hgSnd hgExp * pullback (hgFst - hgSnd) (mkHG (dslope Complex.exp 0) hgSlope)

noncomputable def hgDiff (x : HG1) : GermTensor 1 1 := x ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] x

lemma hgComparison (a b : HG1) : comparison 1 1 (a ⊗ₜ[ℂ] b) =
    pullback (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) (Fin 1 → ℂ)) a *
    pullback (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) (Fin 1 → ℂ)) b := by
  exact Algebra.TensorProduct.lift_tmul _ _ _ a b

lemma hgDiv_rel : comparison 1 1 (hgDiff hgX1) * hgDiv = comparison 1 1 (hgDiff hgExp1) := by
  rw [hgDiff, hgDiff, map_sub, map_sub]
  simp only [hgComparison, map_one, mul_one, one_mul]
  apply Subtype.ext
  change ((fun z : (Fin 1 → ℂ) × (Fin 1 → ℂ) => (hgFst z - hgSnd z) * (Complex.exp (hgSnd z) * dslope Complex.exp 0 (hgFst z - hgSnd z))) : GermZero ((Fin 1 → ℂ) × (Fin 1 → ℂ)))
    = ((fun z => Complex.exp (hgFst z) - Complex.exp (hgSnd z)) : GermZero ((Fin 1 → ℂ) × (Fin 1 → ℂ)))
  apply Filter.Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro z
  dsimp only
  have H := sub_smul_dslope Complex.exp 0 (hgFst z - hgSnd z)
  rw [sub_zero, smul_eq_mul, Complex.exp_zero] at H
  rw [mul_left_comm, H, mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]

lemma hgLineComp (a : HolomorphicGerm ℂ) : pullback hgLine (pullback hgCoord a) = a := by
  obtain ⟨a, f, hf, rfl⟩ := a
  rfl

lemma hgEvalDiag (t : GermTensor 1 1) :
    evHG (comparison 1 1 t) = evHG (pullback hgLine (lmul' ℂ t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul a b =>
    obtain ⟨a, f, hf, rfl⟩ := a
    obtain ⟨b, g, hg, rfl⟩ := b
    rfl

abbrev HGK := FractionRing (HolomorphicGerm ℂ)

noncomputable def hgJ : HG1 →ₐ[ℂ] HGK :=
  (IsScalarTower.toAlgHom ℂ (HolomorphicGerm ℂ) HGK).comp (pullback hgLine)

set_option maxHeartbeats 2000000 in
lemma hgInjective : Function.Injective (Polynomial.eval₂RingHom
    (Polynomial.aeval (hgJ hgX1) : Polynomial ℂ →ₐ[ℂ] HGK).toRingHom (hgJ hgExp1)) := by
  let j : HolomorphicGerm ℂ →ₐ[ℂ] HGK := IsScalarTower.toAlgHom ℂ (HolomorphicGerm ℂ) HGK
  have hx : hgJ hgX1 = j hgX := congrArg j (hgLineComp hgX)
  have hu : hgJ hgExp1 = j hgExp := congrArg j (hgLineComp hgExp)
  rw [hx, hu]
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have H : (p.eval₂ (Polynomial.aeval hgX).toRingHom hgExp) = 0 := by
    apply IsFractionRing.injective (HolomorphicGerm ℂ) HGK
    change j.toRingHom (p.eval₂ (Polynomial.aeval hgX).toRingHom hgExp) = _
    rw [Polynomial.hom_eval₂]
    have hej : j.toRingHom.comp (Polynomial.aeval hgX).toRingHom =
        (Polynomial.aeval (j hgX) : Polynomial ℂ →ₐ[ℂ] HGK).toRingHom := by
      apply RingHom.ext
      intro q
      exact (Polynomial.aeval_algHom_apply j hgX q).symm
    rw [hej, map_zero]
    exact hp
  apply germPolyExp p
  have hval := congrArg Subtype.val H
  rw [hgPolyPoly] at hval
  exact Filter.Germ.coe_eq.mp hval

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437593.main) := by
  intro h
  apply germFlatObstruction (comparison 1 1).toRingHom evHG.toRingHom
    (hgDiff hgX1) (hgDiff hgExp1) hgDiv hgDiv_rel _ (h 1 1)
  intro s t hst
  have hh := hgPreserveDiag hgJ hgX1 hgExp1 hgInjective s t hst
  have H : pullback hgLine (lmul' ℂ t) = 0 := by
    apply IsFractionRing.injective (HolomorphicGerm ℂ) HGK
    rw [map_zero]
    exact hh
  change evHG (comparison 1 1 t) = 0
  rw [hgEvalDiag, H, map_zero]