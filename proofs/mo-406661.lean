import OMAStatements.S_mo_406661

open Filter OMA.S_mo_406661
open scoped BigOperators ComplexOrder ComplexInnerProductSpace Topology

namespace OMA.RayAux

section Kernel
variable {X : Type*}

noncomputable def form (K : X → X → ℂ) (c d : X →₀ ℂ) : ℂ :=
  c.sum fun x a => d.sum fun y b => star a * K x y * b

lemma form_pos (K : X → X → ℂ) (h : ∀ (n : ℕ) (s : Fin n → X),
    (Matrix.of (fun i j => K (s i) (s j))).PosSemidef) (c : X →₀ ℂ) : 0 ≤ form K c c := by
  classical
  let e := c.support.equivFin
  let s : Fin c.support.card → X := fun i => (e.symm i).1
  have trans (F : X → ℂ) : (∑ x ∈ c.support, F x) = ∑ i, F (s i) := by
    rw [← Finset.sum_attach]
    exact Fintype.sum_equiv e (fun i => F i.1) _ (fun i => by simp [s])
  have hp := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (h _ s)).2 (fun i => c (s i))
  unfold form Finsupp.sum
  simp_rw [trans]
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hp

noncomputable abbrev core (K : X → X → ℂ) (h : ∀ (n : ℕ) (s : Fin n → X),
    (Matrix.of (fun i j => K (s i) (s j))).PosSemidef) : PreInnerProductSpace.Core ℂ (X →₀ ℂ) where
  inner := form K
  conj_inner_symm c d := by
    classical
    have hh (x y : X) : star (K y x) = K x y := by
      let s : Fin 2 → X := fun i => if i = 0 then x else y
      simpa [s] using (h 2 s).isHermitian.apply 0 1
    simp only [form, Finsupp.sum, map_sum, map_mul, starRingEnd_apply, star_star, hh]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  re_inner_nonneg c := (Complex.nonneg_iff.mp (form_pos K h c)).1
  add_left c d b := by
    classical
    unfold form
    exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul, Finsupp.sum, Finset.sum_add_distrib])
  smul_left c d a := by
    classical
    unfold form
    rw [Finsupp.sum_smul_index']
    · simp [Finsupp.sum, Finset.mul_sum, mul_assoc]
    · simp

lemma form_single (K : X → X → ℂ) (x y : X) :
    form K (Finsupp.single x 1) (Finsupp.single y 1) = K x y := by
  classical
  simp [form, Finsupp.sum_single_index]
end Kernel

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma gram_comb {X : Type*} (u : X → E) (c : X →₀ ℂ) :
    gramSq (fun x y => ⟪u x,u y⟫) c =
      ⟪Finsupp.linearCombination ℂ u c, Finsupp.linearCombination ℂ u c⟫ := by
  classical
  simp only [gramSq, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma gram_pos {ι : Type*} [Fintype ι] (u : ι → E) :
    (Matrix.of (fun i j => ⟪u i,u j⟫)).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun a => ?_⟩
  · ext i j
    exact inner_conj_symm _ _
  · let w : E := ∑ i, a i • u i
    have hh : (0 : ℂ) ≤ ⟪w,w⟫ := by
      refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
      · change 0 ≤ RCLike.re ⟪w,w⟫
        rw [← norm_sq_eq_re_inner]
        positivity
      · exact (inner_self_im (𝕜 := ℂ) w).symm
    convert hh using 1
    dsimp [w]
    rw [sum_inner]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
      inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

noncomputable def proj (u : E) : E →L[ℂ] E := (innerSL ℂ u).smulRight u

@[simp] lemma proj_apply (u w : E) : proj u w = ⟪u,w⟫ • u := rfl

lemma self_unit {u : E} (hu : ‖u‖ = 1) : ⟪u,u⟫ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hu]; norm_num

lemma orth_res {u : E} (hu : ‖u‖ = 1) (w : E) : ⟪u,w - proj u w⟫ = 0 := by
  rw [inner_sub_right, proj_apply, inner_smul_right, self_unit hu, mul_one, sub_self]

lemma sq_split {a b : E} (h : ⟪a,b⟫ = 0) : ‖a+b‖^2 = ‖a‖^2 + ‖b‖^2 := by
  have h' : ⟪b,a⟫ = 0 := inner_eq_zero_symm.mp h
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left, inner_add_right, h, h', add_zero, zero_add, map_add]

lemma res_sq {u : E} (hu : ‖u‖ = 1) (w : E) : ‖w - proj u w‖^2 = ‖w‖^2 - ‖⟪u,w⟫‖^2 := by
  have h : ⟪proj u w,w - proj u w⟫ = 0 := by
    rw [proj_apply u w, inner_smul_left, ← proj_apply, orth_res hu, mul_zero]
  have hh := sq_split h
  rw [add_sub_cancel, proj_apply, norm_smul, hu, mul_one] at hh
  simp only [proj_apply]
  linarith

lemma proj_on_unit {v : E} (hv : ‖v‖ = 1) : proj v v = v := by
  rw [proj_apply, self_unit hv, one_smul]

lemma norm_proj_sub {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖proj u - proj v‖ = Real.sqrt (1 - ‖⟪u,v⟫‖^2) := by
  let D := ‖v - proj u v‖
  have hD : D = Real.sqrt (1 - ‖⟪u,v⟫‖^2) := by
    change ‖v - proj u v‖ = _
    rw [← Real.sqrt_sq (norm_nonneg (v - proj u v)), res_sq hu, hv, one_pow]
  have hswap : ‖u - proj v u‖ = D := by
    rw [← Real.sqrt_sq (norm_nonneg (u - proj v u)), res_sq hv, hu, one_pow, norm_inner_symm v u, ← hD]
  rw [← hD]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ D from norm_nonneg _)
    intro w
    let a := w - proj v w
    let b := proj v w
    have hab : a + b = w := sub_add_cancel _ _
    have ho : ⟪v,a⟫ = 0 := orth_res hv w
    have h₁ : ‖proj u a‖ ≤ D * ‖a‖ := by
      have hzero : ⟪proj v u,a⟫ = 0 := by simp [ho]
      have he : ⟪u - proj v u,a⟫ = ⟪u,a⟫ := by rw [inner_sub_left, hzero, sub_zero]
      rw [proj_apply, norm_smul, hu, mul_one, ← he, ← hswap]
      exact norm_inner_le_norm _ _
    have h₂ : ‖proj u b - b‖ = D * ‖b‖ := by
      have he : proj u b - b = ⟪v,w⟫ • (proj u v - v) := by
        change proj u (⟪v,w⟫ • v) - ⟪v,w⟫ • v = _
        rw [map_smul, smul_sub]
      rw [he, norm_smul, norm_sub_rev, show ‖v - proj u v‖ = D from rfl]
      simp [b, norm_smul, hv, mul_comm]
    have h₃ : ⟪proj u a,proj u b - b⟫ = 0 := by
      have hz : ⟪u,proj u b - b⟫ = 0 := by rw [← neg_sub, inner_neg_right, orth_res hu, neg_zero]
      rw [proj_apply u a, inner_smul_left, hz, mul_zero]
    have h₄ : ⟪b,a⟫ = 0 := by simp [b, ho]
    have h₅ : (proj u - proj v) w = proj u a + (proj u b - b) := by
      change proj u w - b = _
      rw [← add_sub_assoc, ← map_add, hab]
    have h₆ := sq_split h₃
    have h₇ := sq_split h₄
    rw [add_comm b a, hab] at h₇
    rw [h₅]
    apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (show 0 ≤ D from norm_nonneg _) (norm_nonneg _))
    simp only [← pow_two]
    rw [h₆, h₂, mul_pow, mul_pow, h₇, mul_add]
    have hh := mul_self_le_mul_self (norm_nonneg _) h₁
    rw [← pow_two, ← pow_two, mul_pow] at hh
    linarith
  · have hp := (proj u - proj v).le_opNorm v
    change ‖v - proj u v‖ ≤ _
    simpa only [sub_apply, proj_on_unit hv, hv, mul_one, norm_sub_rev] using hp

noncomputable def unit (u : E) : E := (↑‖u‖ : ℂ)⁻¹ • u

lemma norm_unit {u : E} (h : u ≠ 0) : ‖unit u‖ = 1 := by
  rw [unit, norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma nonzero_unit {u : E} (h : ‖u‖ = 1) : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)

lemma mk_unit (u : E) (h : u ≠ 0) :
    Projectivization.mk ℂ (unit u) (nonzero_unit (norm_unit h)) = Projectivization.mk ℂ u h :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨_, rfl⟩

lemma unit_inner (u v : E) : ‖⟪unit u,unit v⟫‖ = ‖⟪u,v⟫‖ / (‖u‖ * ‖v‖) := by
  simp only [unit, inner_smul_left, inner_smul_right, norm_mul, norm_star, starRingEnd_apply,
    norm_inv, Complex.norm_of_nonneg (norm_nonneg _), div_eq_mul_inv, mul_inv_rev]
  ring

lemma continuousAt_unit {v : E} (hv : v ≠ 0) : ContinuousAt unit v := by
  apply ContinuousAt.smul _ continuousAt_id
  apply ContinuousAt.inv₀ (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
  change (↑‖v‖ : ℂ) ≠ 0
  exact_mod_cast norm_ne_zero_iff.mpr hv

lemma continuous_proj : Continuous (proj (E := E)) := by
  change Continuous (fun u : E => ContinuousLinearMap.smulRightL ℂ E E (innerSL ℂ u) u)
  exact ((ContinuousLinearMap.smulRightL ℂ E E).continuous.comp (innerSL ℂ (E := E)).continuous).clm_apply continuous_id

lemma proj_smul_unit (v : E) {a : ℂ} (ha : ‖a‖ = 1) : proj (a • v) = proj v := by
  ext w
  have hh : a * star a = 1 := by
    rw [show a * star a = a * (starRingEnd ℂ) a from rfl, RCLike.mul_conj, ha]
    norm_num
  simp only [proj_apply, inner_smul_left, smul_smul, starRingEnd_apply]
  rw [mul_comm (star a) _, mul_assoc, mul_comm (star a) a, hh, mul_one]

lemma proj_eq_of_mk_eq {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : Projectivization.mk ℂ u (nonzero_unit hu) = Projectivization.mk ℂ v (nonzero_unit hv)) : proj u = proj v := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
  rw [← ha]
  apply proj_smul_unit
  simpa [← ha, norm_smul, hv] using hu

lemma mk_eq_of_proj_eq {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : proj u = proj v) : Projectivization.mk ℂ u (nonzero_unit hu) = Projectivization.mk ℂ v (nonzero_unit hv) := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨⟪v,u⟫, ?_⟩
  rw [← proj_apply, ← h, proj_on_unit hu]

lemma inner_norm_mk {u v p q : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h₁ : Projectivization.mk ℂ u (nonzero_unit hu) = Projectivization.mk ℂ p (nonzero_unit hp))
    (h₂ : Projectivization.mk ℂ v (nonzero_unit hv) = Projectivization.mk ℂ q (nonzero_unit hq)) :
    ‖⟪u,v⟫‖ = ‖⟪p,q⟫‖ := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h₁
  obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h₂
  have hna : ‖a‖ = 1 := by simpa [← ha, norm_smul, hp] using hu
  have hnb : ‖b‖ = 1 := by simpa [← hb, norm_smul, hq] using hv
  simp [← ha, ← hb, hna, hnb]

lemma norm_proj_unit {u : E} (hu : ‖u‖ = 1) : ‖proj u‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    simpa [norm_smul, hu] using (norm_inner_le_norm (𝕜 := ℂ) u w)
  · simpa only [proj_on_unit hu, hu, mul_one] using (proj u).le_opNorm u

lemma proj_of_scalar {v w : E} (hv : ‖v‖ = 1) (hw : w ≠ 0) (h : ∃ a : ℂ, a • v = w) :
    proj (unit w) = proj v := by
  apply proj_eq_of_mk_eq (norm_unit hw) hv
  rw [mk_unit w hw]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 h

lemma closed_proj : IsClosed (Set.range (fun u : {v : E // ‖v‖ = 1} => proj u.1)) := by
  rw [← closure_subset_iff_isClosed]
  intro P hP
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp hP
  choose u hu using hp
  have hnorm : ‖P‖ = 1 := by
    apply tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hlim)
    convert tendsto_const_nhds using 1
    ext n
    change ‖p n‖ = 1
    rw [← hu n, norm_proj_unit (u n).2]
  have hn : P ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  obtain ⟨w, hw⟩ : ∃ w : E, P w ≠ 0 := by
    by_contra! hh
    exact hn (ContinuousLinearMap.ext fun x => hh x)
  have hl : Tendsto (fun n => p n w) atTop (𝓝 (P w)) :=
    (ContinuousLinearMap.apply ℂ E w).continuous.continuousAt.tendsto.comp hlim
  have hproj : Tendsto (fun n => proj (unit (p n w))) atTop (𝓝 (proj (unit (P w)))) :=
    continuous_proj.continuousAt.tendsto.comp ((continuousAt_unit hw).tendsto.comp hl)
  have he : (fun n => proj (unit (p n w))) =ᶠ[atTop] p := by
    filter_upwards [hl.eventually_ne hw] with n hn
    rw [← hu n] at hn ⊢
    exact proj_of_scalar (u n).2 hn ⟨_, (proj_apply _ _).symm⟩
  exact ⟨⟨unit (P w), norm_unit hw⟩, tendsto_nhds_unique (hproj.congr' he) hlim⟩
end Geometry
end OMA.RayAux

open OMA.RayAux
open UniformSpace (Completion)

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_406661.main := by
  classical
  intro X f
  constructor
  · rintro ⟨H, g, i, hc, e, he⟩
    letI : NormedAddCommGroup H := g
    letI : InnerProductSpace ℂ H := i
    letI : CompleteSpace H := hc
    let u : X → H := fun x => unit (e x).rep
    have hu (x : X) : ‖u x‖ = 1 := norm_unit (e x).rep_nonzero
    have hmk (x : X) : Projectivization.mk ℂ (u x) (nonzero_unit (hu x)) = e x :=
      (mk_unit _ (e x).rep_nonzero).trans (Projectivization.mk_rep _)
    have hnorm (x y : X) : ‖⟪u x,u y⟫‖ = (f (x,y)).val :=
      (unit_inner _ _).trans (he x y).symm
    let p : X → H →L[ℂ] H := fun x => proj (u x)
    have hp : Function.Injective p := by
      intro x y h
      exact e.injective ((hmk x).symm.trans ((mk_eq_of_proj_eq (hu x) (hu y) h).trans (hmk y)))
    let m : MetricSpace X := MetricSpace.induced p hp inferInstance
    letI : MetricSpace X := m
    have hiso : Isometry p := isometry_iff_dist_eq.2 fun _ _ => rfl
    have hrange : Set.range p = Set.range (fun v : {v : H // ‖v‖ = 1} => proj v.1) := by
      ext P
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨⟨u x, hu x⟩, rfl⟩
      · rintro ⟨v, rfl⟩
        obtain ⟨x, hx⟩ := e.surjective (Projectivization.mk ℂ v.1 (nonzero_unit v.2))
        exact ⟨x, proj_eq_of_mk_eq (hu x) v.2 ((hmk x).trans hx)⟩
    refine ⟨⟨m, ?_, ?_⟩, fun x y => ⟪u x,u y⟫, ?_, ?_, hnorm, ?_⟩
    · rw [completeSpace_iff_isComplete_univ, ← isComplete_image_iff hiso.isUniformInducing,
        Set.image_univ, hrange]
      exact closed_proj.isComplete
    · intro x y
      rw [← hiso.dist_eq x y, dist_eq_norm]
      change ‖proj (u x) - proj (u y)‖ = _
      rw [norm_proj_sub (hu x) (hu y), hnorm]
    · intro n s
      exact gram_pos (u ∘ s)
    · exact fun x => self_unit (hu x)
    · intro c h
      let w := Finsupp.linearCombination ℂ u c
      have hw : w ≠ 0 := by
        intro hz
        apply h
        rw [gram_comb, show Finsupp.linearCombination ℂ u c = w from rfl, hz, inner_zero_left]
      obtain ⟨z, hz⟩ := e.surjective (Projectivization.mk ℂ w hw)
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 (hz.symm.trans (hmk z).symm)
      have ha' : a ≠ 0 := by
        intro h0
        apply hw
        simpa [h0] using ha.symm
      refine ⟨z, a, ha', ?_⟩
      rw [gram_comb, map_sub, Finsupp.linearCombination_single, ha, sub_self, inner_zero_left]
  · rintro ⟨⟨m, hc, hd⟩, K, hps, hdiag, habs, hsaturate⟩
    letI : MetricSpace X := m
    letI : CompleteSpace X := hc
    let F := X →₀ ℂ
    letI : PreInnerProductSpace.Core ℂ F := core K hps
    letI : SeminormedAddCommGroup F := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
    letI : InnerProductSpace ℂ F := InnerProductSpace.ofCore (core K hps)
    let H := Completion F
    let u : X → H := fun x => (Finsupp.single x 1 : F)
    have hK (x y : X) : ⟪u x,u y⟫ = K x y := by
      rw [show u x = ((Finsupp.single x 1 : F) : H) from rfl,
          show u y = ((Finsupp.single y 1 : F) : H) from rfl,
          Completion.inner_coe]
      exact form_single K x y
    have hgram (c : F) : gramSq K c = ⟪(c : H),(c : H)⟫ := (Completion.inner_coe c c).symm
    have hu (x : X) : ‖u x‖ = 1 := by
      have h := congrArg Complex.re ((hK x x).trans (hdiag x))
      change RCLike.re ⟪u x,u x⟫ = 1 at h
      rw [← norm_sq_eq_re_inner] at h
      nlinarith [norm_nonneg (u x)]
    let p : X → H →L[ℂ] H := fun x => proj (u x)
    have hiso : Isometry p := isometry_iff_dist_eq.2 fun x y => by
      rw [dist_eq_norm]
      change ‖proj (u x) - proj (u y)‖ = dist x y
      rw [norm_proj_sub (hu x) (hu y), hK, habs, hd]
    have hclosed : IsClosed (Set.range p) := by
      apply IsComplete.isClosed
      rw [← Set.image_univ, isComplete_image_iff hiso.isUniformInducing]
      exact isComplete_univ
    have hcover (c : F) (hn : (c : H) ≠ 0) : ∃ (x : X) (a : ℂ), a • u x = (c : H) := by
      obtain ⟨z, a, _, ha⟩ := hsaturate c (by rw [hgram]; exact inner_self_ne_zero.mpr hn)
      rw [hgram, inner_self_eq_zero, Completion.coe_sub, sub_eq_zero] at ha
      have heq : (Finsupp.single z a : F) = a • Finsupp.single z 1 := by simp
      rw [heq, Completion.coe_smul] at ha
      exact ⟨z, a, ha.symm⟩
    let e₀ : X → Projectivization ℂ H := fun x => Projectivization.mk ℂ (u x) (nonzero_unit (hu x))
    have hinj : Function.Injective e₀ := by
      intro x y h
      exact hiso.injective (proj_eq_of_mk_eq (hu x) (hu y) h)
    have hsurj : Function.Surjective e₀ := by
      apply Projectivization.ind
      intro v hv
      have hdense : DenseRange (fun c : F => (c : H)) := Completion.denseRange_coe
      obtain ⟨s, hs, hl⟩ := mem_closure_iff_seq_limit.mp (hdense v)
      choose c hc using hs
      have hlim : Tendsto (fun n => proj (unit (s n))) atTop (𝓝 (proj (unit v))) :=
        continuous_proj.continuousAt.tendsto.comp ((continuousAt_unit hv).tendsto.comp hl)
      have hm : proj (unit v) ∈ Set.range p := by
        apply hclosed.mem_of_tendsto hlim
        filter_upwards [hl.eventually_ne hv] with n hn
        rw [← hc n] at hn ⊢
        obtain ⟨z, a, ha⟩ := hcover (c n) hn
        exact ⟨z, (proj_of_scalar (hu z) hn ⟨a, ha⟩).symm⟩
      obtain ⟨z, hz⟩ := hm
      exact ⟨z, (mk_eq_of_proj_eq (hu z) (norm_unit hv) hz).trans (mk_unit v hv)⟩
    let e : X ≃ Projectivization ℂ H := Equiv.ofBijective e₀ ⟨hinj, hsurj⟩
    refine ⟨H, inferInstance, inferInstance, inferInstance, e, ?_⟩
    intro x y
    have hm (z : X) : Projectivization.mk ℂ (unit (e z).rep)
        (nonzero_unit (norm_unit (e z).rep_nonzero)) = e₀ z :=
      (mk_unit _ (e z).rep_nonzero).trans (Projectivization.mk_rep _)
    calc
      (f (x,y)).val = ‖⟪u x,u y⟫‖ := by rw [hK, habs]
      _ = ‖⟪unit (e x).rep,unit (e y).rep⟫‖ :=
        inner_norm_mk (hu x) (hu y) (norm_unit (e x).rep_nonzero) (norm_unit (e y).rep_nonzero)
          (hm x).symm (hm y).symm
      _ = _ := unit_inner _ _
