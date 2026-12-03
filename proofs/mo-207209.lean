import OMAStatements.S_mo_207209

open Manifold Set Filter ContinuousLinearMap MeasureTheory TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace OMA.S_mo_207209

lemma nat_smooth (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma clmInj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A : X →L[ℝ] X) : A.IsInvertible ↔ Function.Injective A := by
  constructor
  · rintro ⟨L, rfl⟩
    exact L.injective
  · intro h
    let h' : Function.Injective A.toLinearMap := h
    let B := (LinearEquiv.ofBijective A.toLinearMap ⟨h', LinearMap.injective_iff_surjective.mp h'⟩).toContinuousLinearEquiv
    exact ⟨B, by ext y; rfl⟩

lemma isOpen_invertible {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    IsOpen {A : X →L[ℝ] X | A.IsInvertible} := by
  have heq : {A : X →L[ℝ] X | A.IsInvertible} = {A | IsUnit A} := by
    ext A
    change A.IsInvertible ↔ IsUnit A
    constructor
    · intro h
      exact ⟨⟨A, A.inverse, h.self_comp_inverse, h.inverse_comp_self⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      let f : X →L[ℝ] X := ↑u
      let g : X →L[ℝ] X := ↑u⁻¹
      exact ⟨ContinuousLinearEquiv.equivOfInverse f g
        (fun x => by change (g * f) x = x; simp [f, g])
        (fun x => by change (f * g) x = x; simp [f, g]), rfl⟩
  rw [heq]
  exact Units.isOpen

lemma goodOpen {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U K : Set X} (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K)
    (F : X → X) (A : X → P →L[ℝ] X)
    (hF : ContDiffOn ℝ 1 F U) (hA : ContDiffOn ℝ 1 A U) :
    IsOpen {p : P | ∀ x ∈ K, F x + A x p = 0 →
      Function.Injective (fderiv ℝ (fun y => F y + A y p) x)} := by
  classical
  simp only [← clmInj]
  have := isCompact_iff_compactSpace.mp hK
  let g (v : P × K) := F v.2 + A v.2 v.1
  let dg (v : P × K) : X →L[ℝ] X := fderiv ℝ F v.2 + ((ContinuousLinearMap.apply ℝ X v.1).comp (fderiv ℝ A v.2))
  have hfc : Continuous (fun x : K => F x) := hF.continuousOn.mono hKU |>.domRestrict
  have hac : Continuous (fun x : K => A x) := hA.continuousOn.mono hKU |>.domRestrict
  have hg : Continuous g := (hfc.comp continuous_snd).add ((hac.comp continuous_snd).clm_apply continuous_fst)
  have hdfc : Continuous (fun x : K => fderiv ℝ F x) := by
    apply ContinuousOn.domRestrict
    apply ContinuousOn.mono _ hKU
    apply (hF.continuousOn_fderivWithin (hU.uniqueDiffOn) (by simp)).congr
    intro x hx
    exact (fderivWithin_of_isOpen hU hx).symm
  have hdac : Continuous (fun x : K => fderiv ℝ A x) := by
    apply ContinuousOn.domRestrict
    apply ContinuousOn.mono _ hKU
    apply (hA.continuousOn_fderivWithin (hU.uniqueDiffOn) (by simp)).congr
    intro x hx
    exact (fderivWithin_of_isOpen hU hx).symm
  have hdg : Continuous dg := (hdfc.comp continuous_snd).add
    (((ContinuousLinearMap.apply ℝ X).continuous.comp continuous_fst).clm_comp (hdac.comp continuous_snd))
  have heq (v : P × K) : fderiv ℝ (fun y => F y + A y v.1) v.2 = dg v := by
    exact (((hF _ (hKU v.2.property)).contDiffAt (hU.mem_nhds (hKU v.2.property))).differentiableAt (by simp)).hasFDerivAt.add
      ((ContinuousLinearMap.apply ℝ X v.1).hasFDerivAt.comp _ (((hA _ (hKU v.2.property)).contDiffAt (hU.mem_nhds (hKU v.2.property))).differentiableAt (by simp)).hasFDerivAt) |>.fderiv
  let bad := {v : P × K | g v = 0 ∧ ¬ (dg v).IsInvertible}
  have hbad : IsClosed bad := (isClosed_eq hg continuous_const).inter
    ((isOpen_invertible.preimage hdg).isClosed_compl)
  have hproj := isClosedMap_fst_of_compactSpace bad hbad
  have heqSet : {p : P | ∀ x ∈ K, F x + A x p = 0 → (fderiv ℝ (fun y => F y + A y p) x).IsInvertible} = (Prod.fst '' bad)ᶜ := by
    ext p
    constructor
    · intro hp hbadp
      obtain ⟨⟨a, x⟩, hx, rfl⟩ := hbadp
      exact hx.2 (heq (a,x) ▸ hp x x.property hx.1)
    · intro hp x hx hz
      by_contra! hi
      refine hp ⟨(p, ⟨x,hx⟩), ⟨hz, ?_⟩, rfl⟩
      exact heq (p, ⟨x,hx⟩) ▸ hi
  rw [heqSet]
  exact hproj.isOpen_compl

lemma local_good {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [(volume : Measure X).IsAddHaarMeasure]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U K : Set X} (hU : IsOpen U) (hKU : K ⊆ U)
    (F : X → X) (A : X → P →L[ℝ] X) (R : X →L[ℝ] P)
    (hF : ContDiffOn ℝ 1 F U) (hA : ContDiffOn ℝ 1 A U)
    (hR : ∀ x ∈ U, ((A x).comp R).IsInvertible) :
    Dense {p : P | ∀ x ∈ K, F x + A x p = 0 →
      Function.Injective (fderiv ℝ (fun y => F y + A y p) x)} := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  obtain ⟨a, ha⟩ := hVne
  let B : X → X →L[ℝ] X := fun x => (A x).comp R
  let S : X → X := fun x => -((B x).inverse (F x + A x a))
  have hB (x : X) (hx : x ∈ U) : ContDiffAt ℝ 1 B x :=
    ((compL ℝ X P X).flip R).contDiff.contDiffAt.comp x ((hA x hx).contDiffAt (hU.mem_nhds hx))
  have hFa (p : P) (x : X) (hx : x ∈ U) : ContDiffAt ℝ 1 (fun y => F y + A y p) x :=
    ((hF x hx).contDiffAt (hU.mem_nhds hx)).add
      ((ContinuousLinearMap.apply ℝ X p).contDiff.contDiffAt.comp x ((hA x hx).contDiffAt (hU.mem_nhds hx)))
  have hInv (x : X) (hx : x ∈ U) : ContDiffAt ℝ 1 (fun y => (B y).inverse) x := by
    have hb : (B x).IsInvertible := hR x hx
    exact (hb.contDiffAt_map_inverse (n := 1)).comp x (hB x hx)
  have hS (x : X) (hx : x ∈ U) : DifferentiableAt ℝ S x :=
    (((hInv x hx).clm_apply (hFa a x hx)).neg).differentiableAt (by simp)
  let Z := {x ∈ K | ¬ Function.Injective (fderiv ℝ S x)}
  have hn : (volume : Measure X) (S '' Z) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ S)
    · exact fun x hx => (hS x (hKU hx.1)).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (fun h => hx.2 (LinearMap.ker_eq_bot.mp h))
  let W := (fun b : X => a + R b) ⁻¹' V
  have hW : IsOpen W := hV.preimage (continuous_const.add R.continuous)
  have hw : (0 : X) ∈ W := by simpa [W] using ha
  obtain ⟨b, hbW, hbS⟩ : (W \ S '' Z).Nonempty := by
    by_contra! h
    have hpos : 0 < (volume : Measure X) W := Measure.measure_pos_of_nonempty_interior _ (by simpa [hW.interior_eq] using (show W.Nonempty from ⟨0, hw⟩))
    exact (not_le_of_gt hpos) (hn ▸ measure_mono (Set.sdiff_eq_empty.mp h))
  refine ⟨a + R b, hbW, ?_⟩
  intro x hx hzero
  have hxU := hKU hx
  let G : X → X := fun y => F y + A y (a + R b)
  have hGx : G x = 0 := hzero
  have heq : S =ᶠ[𝓝 x] (fun y => b - (B y).inverse (G y)) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    have hby : (B y).IsInvertible := hR y hy
    have hinv : (B y).inverse (B y b) = b := hby.inverse_apply_self b
    change -((B y).inverse (F y + A y a)) = b - (B y).inverse (F y + A y (a + R b))
    rw [map_add (A y), ← add_assoc, show A y (R b) = B y b from rfl]
    simp only [map_add, hinv]
    abel
  have hSx : S x = b := by simpa [hGx] using heq.eq_of_nhds
  have hxinj : Function.Injective (fderiv ℝ S x) := by
    by_contra hh
    exact hbS ⟨x, ⟨hx, hh⟩, hSx⟩
  have hd := ((hInv x hxU).differentiableAt (by simp)).hasFDerivAt.clm_apply
      ((hFa (a + R b) x hxU).differentiableAt (by simp)).hasFDerivAt
  have he := ((hasFDerivAt_const b x).sub hd).congr_of_eventuallyEq heq
  rw [he.fderiv] at hxinj
  intro u v huv
  apply hxinj
  have hzer : F x + A x (a + R b) = 0 := hzero
  simp only [sub_apply, zero_apply, comp_apply, hzer, map_zero, add_zero, huv]

lemma flip_smooth {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] : ContDiff ℝ 1 (fun z : X →L[ℝ] Y => (compL ℝ X Y ℝ).flip z) := by
  let D := ContinuousLinearMap.flipₗᵢ' (Y →L[ℝ] ℝ) (X →L[ℝ] Y) (X →L[ℝ] ℝ) (RingHom.id ℝ) (RingHom.id ℝ) (compL ℝ X Y ℝ)
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] Y) (F := (Y →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (n := 1) D

section Charts
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E d) M]
  [IsManifold (modelWithCornersSelf ℝ (E d)) ∞ M]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
lemma inchart {g : M → Y} (hg : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, Y) ∞ g)
    (p : M) : ContDiffOn ℝ ∞ (g ∘ (chartAt (E d) p).symm) (chartAt (E d) p).target := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact hg.contMDiffOn.comp (contMDiffOn_chart_symm (I := 𝓘(ℝ, E d)) (n := ∞) (x := p)) (t := univ) (fun _ _ => trivial)
lemma chartmd (p : M) : (chartAt (E d) p).MDifferentiable 𝓘(ℝ, E d) 𝓘(ℝ, E d) := by
  exact ⟨(contMDiffOn_chart (I := 𝓘(ℝ, E d)) (n := ∞) (x := p)).mdifferentiableOn (by simp),
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E d)) (n := ∞) (x := p)).mdifferentiableOn (by simp)⟩
lemma derivative_coord {g : M → Y} (hg : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, Y) ∞ g)
    (p x : M) (hx : x ∈ (chartAt (E d) p).source) :
    ∃ T : E d ≃L[ℝ] E d, fderiv ℝ (g ∘ (chartAt (E d) p).symm) (chartAt (E d) p x) =
      (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, Y) g x).comp T.toContinuousLinearMap := by
  let e := chartAt (E d) p
  have hd := chartmd p (d := d)
  have hx' : e x ∈ e.target := e.mapsTo hx
  have hde := hd.mdifferentiableAt_symm hx'
  let L : E d →L[ℝ] E d := mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, E d) e.symm (e x)
  have ht : Function.Bijective L := hd.symm.mfderiv_bijective hx'
  let T := (LinearEquiv.ofBijective L.toLinearMap ht).toContinuousLinearEquiv
  refine ⟨T, ?_⟩
  change fderiv ℝ (g ∘ e.symm) (e x) = _
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hg.mdifferentiable (by simp) _) hde, e.left_inv hx]
  ext y
  rfl

lemma chart_invariance {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ g)
    (p x : M) (hx : x ∈ (chartAt (E d) p).source) (hcrit : mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) g x = 0)
    (hi : Function.Injective (fderiv ℝ (fderiv ℝ (g ∘ (chartAt (E d) p).symm)) (chartAt (E d) p x))) :
      Function.Injective (fderiv ℝ (fderiv ℝ (g ∘ (chartAt (E d) x).symm)) (chartAt (E d) x x)) := by
  let e := chartAt (E d) p
  let e' := chartAt (E d) x
  let a := e' x
  let F := g ∘ e.symm
  let G := g ∘ e'.symm
  let T := e ∘ e'.symm
  have hx' : x ∈ e'.source := mem_chart_source _ _
  have ha : a ∈ e'.target := e'.mapsTo hx'
  have hleft : e'.symm a = x := e'.left_inv hx'
  have hTa : T a = e x := congrArg e hleft
  have ha' : e'.symm a ∈ e.source := by rwa [hleft]
  have he' : ∀ᶠ y in 𝓝 a, y ∈ e'.target ∧ e'.symm y ∈ e.source := by
    have haN : ∀ᶠ y in 𝓝 a, y ∈ e'.target := e'.open_target.mem_nhds ha
    exact haN.and ((e'.continuousOn_symm.continuousAt (e'.open_target.mem_nhds ha)).eventually_mem (e.open_source.mem_nhds ha'))
  have hT (y : E d) (hy : y ∈ e'.target) (hy' : e'.symm y ∈ e.source) : ContDiffAt ℝ ∞ T y := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact ((contMDiffOn_chart (I := 𝓘(ℝ, E d)) (n := ∞) (x := p) _ hy').contMDiffAt (e.open_source.mem_nhds hy')).comp y
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E d)) (n := ∞) (x := x) _ hy).contMDiffAt (e'.open_target.mem_nhds hy))
  have hTinj : Function.Injective (fderiv ℝ T a) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ ((chartmd p).mdifferentiableAt ha') ((chartmd x).mdifferentiableAt_symm ha)]
    exact ((chartmd p).mfderiv_injective ha').comp ((chartmd x).symm.mfderiv_injective ha)
  have hL : fderiv ℝ G =ᶠ[𝓝 a] (fun y => (fderiv ℝ F (T y)).comp (fderiv ℝ T y)) := by
    have hgerm : G =ᶠ[𝓝 a] F ∘ T := by
      filter_upwards [he'] with y hy
      change g (e'.symm y) = g (e.symm (e (e'.symm y)))
      rw [e.left_inv hy.2]
    filter_upwards [he', hgerm.eventuallyEq_nhds] with y hy hyEq
    rw [hyEq.fderiv_eq]
    have hmem : T y ∈ e.target := e.mapsTo hy.2
    exact fderiv_comp y (((inchart hg p _ hmem).contDiffAt (e.open_target.mem_nhds hmem)).differentiableAt (by simp))
        ((hT y hy.1 hy.2).differentiableAt (by simp))
  have hF0 : fderiv ℝ F (T a) = 0 := by
    obtain ⟨Q, hQ⟩ := derivative_coord hg p x hx
    rw [hTa, hQ, hcrit]
    ext y
    rfl
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) (T a) := by
    have hm : T a ∈ e.target := hTa ▸ e.mapsTo hx
    apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
    exact ((inchart hg p _ hm).contDiffAt (e.open_target.mem_nhds hm)).fderiv_right (by simp)
  have hT' := hT a ha ha'
  have hT'' : DifferentiableAt ℝ (fderiv ℝ T) a := by
    apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
    exact hT'.fderiv_right (by simp)
  have hDT := (hT'.differentiableAt (by simp)).hasFDerivAt
  have hDF := hF'.hasFDerivAt.comp a hDT
  have hD := (hDF.clm_comp hT''.hasFDerivAt).congr_of_eventuallyEq hL
  change Function.Injective (fderiv ℝ (fderiv ℝ G) a)
  rw [hD.fderiv]
  intro u v huv
  apply hTinj
  apply hi
  rw [← hTa]
  apply ContinuousLinearMap.ext
  intro w
  have hs : Function.Surjective (fderiv ℝ T a) := LinearMap.injective_iff_surjective.mp
    (show Function.Injective (fderiv ℝ T a).toLinearMap from hTinj)
  obtain ⟨z, rfl⟩ := hs w
  have heq := congrArg (fun m : E d →L[ℝ] ℝ => m z) huv
  simpa [hF0] using heq

set_option maxHeartbeats 1000000 in
lemma global_good [SecondCountableTopology M] [FiniteDimensional ℝ Y]
    (f : M → ℝ) (B : M → Y) (S : Set M)
    (hf : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ f)
    (hB : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, Y) ∞ B)
    (hImm : ∀ x ∈ S, Function.Injective (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, Y) B x))
    (hReg : ∀ a : Y →L[ℝ] ℝ, ∀ x ∉ S, mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) (fun y => f y + a (B y)) x ≠ 0) :
    ∃ a : Y →L[ℝ] ℝ, ‖a‖ < 1 ∧ IsMorse (d := d) (fun y => f y + a (B y)) := by
  classical
  let P := Y →L[ℝ] ℝ
  let Q := E d →L[ℝ] ℝ
  let ρ : Q ≃L[ℝ] E d := (InnerProductSpace.toDual ℝ (E d)).symm.toContinuousLinearEquiv
  let W (p : M) := (chartAt (E d) p).target
  let F (p : M) (y : E d) := ρ (fderiv ℝ (f ∘ (chartAt (E d) p).symm) y)
  let DB (p : M) := fderiv ℝ (B ∘ (chartAt (E d) p).symm)
  let A (p : M) (y : E d) : P →L[ℝ] E d := ρ.toContinuousLinearMap.comp ((compL ℝ (E d) Y ℝ).flip (DB p y))
  have hF (p : M) : ContDiffOn ℝ 1 (F p) (W p) := by
    intro y hy
    have hol := (chartAt (E d) p).open_target.mem_nhds hy
    exact (ρ.toContinuousLinearMap.contDiff.contDiffAt.comp y
      ((((inchart hf p _ hy).contDiffAt hol).fderiv_right (m := ∞) (by simp)).of_le (nat_smooth 1))).contDiffWithinAt
  have hA (p : M) : ContDiffOn ℝ 1 (A p) (W p) := by
    intro y hy
    have hol := (chartAt (E d) p).open_target.mem_nhds hy
    have hdb : ContDiffAt ℝ 1 (DB p) y :=
      (((inchart hB p _ hy).contDiffAt hol).fderiv_right (m := ∞) (by simp)).of_le (nat_smooth 1)
    have hfl : ContDiffAt ℝ 1 (fun z => (compL ℝ (E d) Y ℝ).flip (DB p z)) y :=
      (flip_smooth (X := E d) (Y := Y)).contDiffAt.comp y hdb
    let L : (P →L[ℝ] Q) →L[ℝ] (P →L[ℝ] E d) := (compL ℝ P Q (E d)) ρ.toContinuousLinearMap
    have hL : ContDiff ℝ 1 (L : (P →L[ℝ] Q) → (P →L[ℝ] E d)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := P →L[ℝ] Q) (F := P →L[ℝ] E d) (n := 1) L
    exact (hL.contDiffAt.comp y hfl).contDiffWithinAt
  have hex (p : S) : ∃ R : E d →L[ℝ] P, ((A p (chartAt (E d) (p : M) p)).comp R).IsInvertible := by
    obtain ⟨T, hT⟩ := derivative_coord hB (p : M) p (mem_chart_source _ _)
    let y := chartAt (E d) (p : M) p
    have hDin : Function.Injective (DB p y) := by
      change Function.Injective (fderiv ℝ (B ∘ (chartAt (E d) (p : M)).symm) y)
      rw [hT]
      exact (hImm p p.property).comp T.injective
    obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (f := DB p y) hDin
    have hs : Function.Surjective (A p y) := by
      intro x
      refine ⟨(ρ.symm x).comp L, ?_⟩
      change ρ (((ρ.symm x).comp L).comp (DB p y)) = x
      apply ρ.symm.injective
      rw [ρ.symm_apply_apply]
      ext z
      change ρ.symm x (L (DB p y z)) = ρ.symm x z
      rw [hL z]
    obtain ⟨R, hR⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional (f := A p y) hs
    refine ⟨R, ContinuousLinearEquiv.refl ℝ (E d), ContinuousLinearMap.ext fun z => ?_⟩
    exact (hR z).symm
  choose R hR using hex
  let U (p : S) := W p ∩ (fun y => (A p y).comp (R p)) ⁻¹' {A : E d →L[ℝ] E d | A.IsInvertible}
  have hU (p : S) : IsOpen (U p) :=
    ((hA p).continuousOn.clm_comp continuousOn_const).isOpen_inter_preimage (chartAt (E d) (p : M)).open_target isOpen_invertible
  have hKU (p : S) : ∃ K : Set M, p.1 ∈ interior K ∧ IsCompact K ∧ K ⊆ (chartAt (E d) p.1).source ∩ (chartAt (E d) p.1) ⁻¹' U p := by
    let e := chartAt (E d) p.1
    have hW' : IsOpen (e.source ∩ e ⁻¹' U p) := e.continuousOn.isOpen_inter_preimage e.open_source (hU p)
    have hWmem : p.1 ∈ e.source ∩ e ⁻¹' U p := ⟨mem_chart_source _ _, mem_chart_target _ _, hR p⟩
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E d) M
    obtain ⟨K, hnx, hsub, hk⟩ := LocallyCompactSpace.local_compact_nhds p.1 _ (hW'.mem_nhds hWmem)
    exact ⟨K, mem_interior_iff_mem_nhds.mpr hnx, hk, hsub⟩
  choose K hKin hK hKsub using hKU
  let C (p : S) := chartAt (E d) p.1 '' K p
  have hC (p : S) : IsCompact (C p) := (hK p).image_of_continuousOn ((chartAt (E d) p.1).continuousOn.mono (fun x hx => (hKsub p hx).1))
  have hCU (p : S) : C p ⊆ U p := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hKsub p hx).2
  let Good (p : S) : Set P := {a | ∀ x ∈ C p, F p x + A p x a = 0 →
        Function.Injective (fderiv ℝ (fun y => F p y + A p y a) x)}
  have hGood (p : S) : IsOpen (Good p) ∧ Dense (Good p) :=
    ⟨goodOpen (hU p) (hCU p) (hC p) _ _ ((hF p).mono inter_subset_left) ((hA p).mono inter_subset_left),
      local_good (hU p) (hCU p) _ _ (R p) ((hF p).mono inter_subset_left) ((hA p).mono inter_subset_left) (fun x hx => hx.2)⟩
  obtain ⟨I, hI, hcover⟩ := isOpen_iUnion_countable (fun p : S => interior (K p)) (fun _ => isOpen_interior)
  have : Countable I := hI.to_subtype
  have hDense := dense_iInter_of_isOpen (f := fun p : I => Good p.1) (fun p => (hGood p.1).1) (fun p => (hGood p.1).2)
  obtain ⟨a, ha, haGood⟩ := (dense_iff_inter_open.mp hDense) (Metric.ball 0 1) Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩
  let g := fun y => f y + a (B y)
  have hg : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ g := hf.add (a.contDiff.contMDiff.comp hB)
  refine ⟨a, by simpa [Metric.mem_ball, dist_zero_right] using ha, hg, ?_⟩
  intro x hx
  have hxS : x ∈ S := by by_contra h; exact hReg a x h hx
  have hcoverX : x ∈ ⋃ p ∈ I, interior (K p) := by
    rw [hcover]
    exact mem_iUnion.mpr ⟨⟨x,hxS⟩, hKin _⟩
  obtain ⟨p, hp⟩ := mem_iUnion.mp hcoverX
  obtain ⟨hpI, hpx⟩ := mem_iUnion.mp hp
  have hxK := interior_subset hpx
  have hxSrc := (hKsub p hxK).1
  let y := chartAt (E d) p.1 x
  have hcy : y ∈ C p := ⟨x, hxK, rfl⟩
  have hy := (hCU p hcy).1
  let g' := g ∘ (chartAt (E d) p.1).symm
  have hGrad : fderiv ℝ g' =ᶠ[𝓝 y] (fun z => ρ.symm (F p z + A p z a)) := by
    filter_upwards [(chartAt (E d) p.1).open_target.mem_nhds hy] with z hz
    have hzn := (chartAt (E d) p.1).open_target.mem_nhds hz
    have hdf := (((inchart hf p.1 _ hz).contDiffAt hzn).differentiableAt (by simp)).hasFDerivAt
    have hdB := (((inchart hB p.1 _ hz).contDiffAt hzn).differentiableAt (by simp)).hasFDerivAt
    have heq : fderiv ℝ g' z = fderiv ℝ (f ∘ (chartAt (E d) p.1).symm) z + a.comp (DB p z) :=
      (hdf.add (a.hasFDerivAt.comp z hdB)).fderiv
    rw [heq]
    apply ρ.injective
    rw [ρ.apply_symm_apply, map_add]
    rfl
  have hzero : F p y + A p y a = 0 := by
    obtain ⟨T, hT⟩ := derivative_coord hg p.1 x hxSrc
    have hz : fderiv ℝ g' y = 0 := by
      change fderiv ℝ (g ∘ (chartAt (E d) p.1).symm) (chartAt (E d) p.1 x) = 0
      rw [hT, hx]
      ext v
      rfl
    have hv := hGrad.eq_of_nhds
    rw [hz] at hv
    exact ρ.symm.injective (hv.symm.trans ρ.symm.map_zero.symm)
  have hginj := (mem_iInter.mp haGood ⟨p,hpI⟩) y hcy hzero
  apply chart_invariance hg p.1 x hxSrc hx
  change Function.Injective (fderiv ℝ (fderiv ℝ g') y)
  rw [hGrad.fderiv_eq]
  have hdiff : DifferentiableAt ℝ (fun z => F p z + A p z a) y := by
    have hn := (chartAt (E d) p.1).open_target.mem_nhds hy
    have hda : DifferentiableAt ℝ (fun z => A p z a) y := by
      change DifferentiableAt ℝ ((ContinuousLinearMap.apply ℝ (E d) a) ∘ A p) y
      exact (ContinuousLinearMap.apply ℝ (E d) a).differentiableAt.comp y (((hA p _ hy).contDiffAt hn).differentiableAt (by simp))
    exact (((hF p _ hy).contDiffAt hn).differentiableAt (by simp)).add hda
  change Function.Injective (fderiv ℝ (ρ.symm.toContinuousLinearMap ∘ (fun z => F p z + A p z a)) y)
  rw [fderiv_comp y ρ.symm.toContinuousLinearMap.differentiableAt hdiff, ContinuousLinearMap.fderiv]
  exact ρ.symm.injective.comp hginj

variable [T2Space M] [SigmaCompactSpace M]
set_option maxHeartbeats 1000000 in
lemma small_multiplier {J : Type*} (r : ℕ) (p : J → M) (K : J → Set M) (ε : J → ℝ)
    (hl : LocallyFinite K) (hk : ∀ i, IsCompact (K i))
    (hp : ∀ i, K i ⊆ (chartAt (E d) (p i)).source) (hε : ∀ i, 0 < ε i)
    (b : M → Y) (hb : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, Y) ∞ b)
    (η : M → ℝ) (hη : Continuous η) (hη' : ∀ x, 0 < η x) :
    ∃ s : M → ℝ, ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ s ∧ (∀ x, 0 < s x ∧ s x < η x) ∧
    (∀ i x, x ∈ K i → ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j (fun y => s ((chartAt (E d) (p i)).symm y) • b ((chartAt (E d) (p i)).symm y))
        (chartAt (E d) (p i) x)‖ < ε i) := by
  classical
  obtain ⟨ι, B, -⟩ := SmoothBumpCovering.exists_isSubordinate (I := 𝓘(ℝ, E d))
    (s := (univ : Set M)) (U := fun _ => univ) isClosed_univ (fun _ _ => univ_mem)
  let D := B.toSmoothPartitionOfUnity
  let C (l : ι) := tsupport (B l : M → ℝ)
  have hc : ∀ l, IsCompact (C l) := fun l => (B l).hasCompactSupport
  have hlC : LocallyFinite C := B.locallyFinite.closure
  have hDC (l : ι) : Function.support (D l) ⊆ C l := (B.support_toSmoothPartitionOfUnity_subset l).trans subset_closure
  let S (i : J) := (hlC.finite_nonempty_inter_compact (hk i)).toFinset
  let T (l : ι) := (hl.finite_nonempty_inter_compact (hc l)).toFinset
  have hST (l : ι) (i : J) (h : l ∈ S i) : i ∈ T l := by
    simpa [S, T, inter_comm] using h
  let L (l : ι) (i : J) := fun y => D l ((chartAt (E d) (p i)).symm y) • b ((chartAt (E d) (p i)).symm y)
  let q (l : ι) (i : J) (j : ℕ) (x : M) := ‖iteratedFDeriv ℝ j (L l i) (chartAt (E d) (p i) x)‖
  have hcoord (l : ι) (i : J) : ContDiffOn ℝ ∞ (L l i) (chartAt (E d) (p i)).target :=
    inchart ((D l).contMDiff.smul hb) (p i)
  have hq (l : ι) (i : J) (j : ℕ) : ContinuousOn (q l i j) (K i) := by
    let e := chartAt (E d) (p i)
    have hder : ContinuousOn (iteratedFDeriv ℝ j (L l i)) e.target := by
      apply ((hcoord l i).continuousOn_iteratedFDerivWithin (nat_smooth j) e.open_target.uniqueDiffOn) |>.congr
      intro y hy
      exact (iteratedFDerivWithin_of_isOpen j e.open_target hy).symm
    exact (hder.norm.comp e.continuousOn (fun x hx => e.mapsTo hx)).mono (hp i)
  have hbound (l : ι) (i : J) (j : ℕ) : ∃ u : ℝ, ∀ x ∈ K i, q l i j x ≤ u := by
    obtain ⟨u, hu⟩ := (hk i).exists_bound_of_continuousOn (hq l i j)
    exact ⟨u, fun x hx => (le_abs_self _).trans (hu x hx)⟩
  choose N hN using hbound
  let V (l : ι) (i : J) (j : ℕ) : ℝ := ε i / ((↑(S i).card + 1) * (max (N l i j) 0 + 1))
  have hV l i j : 0 < V l i j := by
    dsimp [V]
    have := hε i
    positivity
  have hηlow (l : ι) : ∃ h : ℝ, 0 < h ∧ ∀ x ∈ C l, h < η x := by
    by_cases he : (C l).Nonempty
    · obtain ⟨x, hx, hm⟩ := (hc l).exists_isMinOn he hη.continuousOn
      exact ⟨η x / 2, half_pos (hη' x), fun y hy => (half_lt_self (hη' x)).trans_le (hm hy)⟩
    · exact ⟨1, one_pos, fun x hx => (he ⟨x, hx⟩).elim⟩
  choose z hz using hηlow
  let I (l : ι) := insert none (((T l) ×ˢ Finset.range (r+1)).image some)
  let v (l : ι) (u : Option (J × ℕ)) := u.elim (z l) (fun u => V l u.1 u.2)
  have hI (l : ι) : (I l).Nonempty := ⟨none, by simp [I]⟩
  let α (l : ι) : ℝ := (I l).inf' (hI l) (v l)
  have hαpos l : 0 < α l := by
    obtain ⟨u, -, h⟩ := Finset.exists_mem_eq_inf' (hI l) (v l)
    change 0 < (I l).inf' (hI l) (v l)
    rw [h]
    cases u with
    | none => exact (hz l).1
    | some u => exact hV l u.1 u.2
  have hαz l : α l ≤ z l := Finset.inf'_le (v l) (by simp [I] : none ∈ I l)
  have hαV l i j (hi : i ∈ T l) (hj : j ≤ r) : α l ≤ V l i j :=
    Finset.inf'_le (v l) (show some (i,j) ∈ I l from Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j), by simp [hi, hj], rfl⟩))
  let m (l : ι) (x : M) := α l * D l x
  let s (x : M) := ∑ᶠ l, m l x
  have hm (l : ι) : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ (m l) := contMDiff_const.mul (D l).contMDiff
  have hms (l : ι) : Function.support (m l) ⊆ C l := by
    intro x hx
    apply hDC l
    contrapose! hx
    simp [Function.notMem_support.mp hx, m, Function.support]
  have hsm : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ s := by
    intro x
    obtain ⟨u, hu⟩ := finsum_eventually_eq_sum (hlC.subset hms) x
    exact ((ContMDiff.sum fun l (_ : l ∈ u) => hm l).contMDiffAt).congr_of_eventuallyEq hu
  have hsb (x : M) : 0 < s x ∧ s x < η x := by
    let u := (hlC.point_finite x).toFinset
    have hmzero : Function.support (fun k => m k x) ⊆ (u : Set ι) := fun l hl => by simpa [u] using hms l hl
    have hDzero : Function.support (fun k => D k x) ⊆ (u : Set ι) := fun l hl => by simpa [u] using hDC l hl
    have hsumD : ∑ k ∈ u, D k x = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ hDzero]
      exact D.sum_eq_one (mem_univ x)
    have hex : ∃ k ∈ u, 0 < D k x := by
      by_contra! h
      have hn : ∑ k ∈ u, D k x ≤ 0 := Finset.sum_nonpos h
      linarith
    obtain ⟨k, hku, hkd⟩ := hex
    change 0 < ∑ᶠ l, m l x ∧ (∑ᶠ l, m l x) < η x
    rw [finsum_eq_sum_of_support_subset _ hmzero]
    constructor
    · exact Finset.sum_pos' (fun l hl => mul_nonneg (hαpos l).le (D.nonneg l x)) ⟨k, hku, mul_pos (hαpos _) hkd⟩
    · calc
        ∑ l ∈ u, m l x < ∑ l ∈ u, η x * D l x := by
          have hlt l (hl : l ∈ u) : α l < η x := (hαz l).trans_lt ((hz l).2 x (by simpa [u] using hl))
          exact Finset.sum_lt_sum (fun l hl => mul_le_mul_of_nonneg_right (hlt l hl).le (D.nonneg l x))
            ⟨k, hku, mul_lt_mul_of_pos_right (hlt k hku) hkd⟩
        _ = η x := by rw [← Finset.mul_sum, hsumD, mul_one]
  refine ⟨s, hsm, hsb, ?_⟩
  intro i x hx j hj
  let e := chartAt (E d) (p i)
  have hxe : e x ∈ e.target := e.mapsTo (hp i hx)
  let H := ⋃ l : {l // l ∉ S i}, C l
  have hH : IsClosed H := (hlC.comp_injective Subtype.val_injective).isClosed_iUnion (fun l => (hc l).isClosed)
  have hxH : x ∈ Hᶜ := by
    intro hh
    obtain ⟨l, hl⟩ := mem_iUnion.mp hh
    exact l.property (by simpa [S] using (show (C l ∩ K i).Nonempty from ⟨x, hl, hx⟩))
  have hev : (fun y => s (e.symm y) • b (e.symm y)) =ᶠ[𝓝 (e x)]
      (fun y => ∑ l ∈ S i, α l • L l i y) := by
    have hecont := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hxe)
    have hE : ∀ᶠ y in 𝓝 (e x), e.symm y ∈ Hᶜ := hecont.eventually_mem (hH.isOpen_compl.mem_nhds (by rwa [e.left_inv (hp i hx)]))
    filter_upwards [hE] with y hy
    have hfz : Function.support (fun l => m l (e.symm y)) ⊆ (S i : Set ι) := by
      intro l hh
      by_contra hl
      exact hy (mem_iUnion.mpr ⟨⟨l, hl⟩, hms l hh⟩)
    change (∑ᶠ l, m l (e.symm y)) • b (e.symm y) = _
    rw [finsum_eq_sum_of_support_subset _ hfz, Finset.sum_smul]
    exact Finset.sum_congr rfl (fun l _ => by simp [m, L, e, mul_smul])
  change ‖iteratedFDeriv ℝ j (fun y => s (e.symm y) • b (e.symm y)) (e x)‖ < ε i
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  have hcd (l : ι) : ContDiffAt ℝ (j : WithTop ℕ∞) (L l i) (e x) := ((hcoord l i) _ hxe).contDiffAt (e.open_target.mem_nhds hxe) |>.of_le (nat_smooth j)
  rw [iteratedFDeriv_fun_sum_apply (fun l (_ : l ∈ S i) => (hcd l).const_smul (α l))]
  calc
    _ ≤ ∑ l ∈ S i, ‖iteratedFDeriv ℝ j (fun y => α l • L l i y) (e x)‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ S i, ε i / (↑(S i).card + 1) := by
      apply Finset.sum_le_sum
      intro l hl
      rw [iteratedFDeriv_const_smul_apply' (hcd l), norm_smul, Real.norm_eq_abs, abs_of_pos (hαpos l)]
      have hn := hN l i j x hx
      have hav := hαV l i j (hST l i hl) hj
      change α l * q l i j x ≤ _
      have hC : 0 < max (N l i j) 0 + 1 := by positivity
      calc
        α l * q l i j x ≤ V l i j * (max (N l i j) 0 + 1) :=
          mul_le_mul hav (by linarith [le_max_left (N l i j) (0 : ℝ)]) (norm_nonneg _) (hV l i j).le
        _ = _ := by dsimp [V]; field_simp
    _ < ε i := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hh : 0 < (↑(S i).card : ℝ) + 1 := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hh]
      nlinarith [hε i]
end Charts

lemma prod_sq_bound {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (∏ j, v j) ^ 2 ≤ |v i| * ∏ j, (1 + (v j)^2) := by
  classical
  let T := Finset.univ.erase i
  let a := ∏ j ∈ T, (v j)^2
  let b := ∏ j ∈ T, (1 + (v j)^2)
  have h1 : |v i| ≤ 1 + (v i)^2 := by nlinarith [sq_nonneg (|v i| - 1), sq_abs (v i)]
  have h2 : (v i)^2 ≤ |v i| * (1 + (v i)^2) := calc
    _ = |v i| * |v i| := by rw [← sq_abs (v i), pow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hle : a ≤ b := Finset.prod_le_prod (fun j _ => sq_nonneg _) (fun j _ => by linarith)
  have ha : 0 ≤ a := Finset.prod_nonneg (fun j _ => sq_nonneg _)
  have hb : 0 ≤ |v i| * (1 + (v i)^2) := by positivity
  have heq1 : a * (v i)^2 = ∏ j, (v j)^2 := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have heq2 : b * (1 + (v i)^2) = ∏ j, (1 + (v j)^2) := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  rw [← Finset.prod_pow, ← heq1, ← heq2]
  calc
    _ = (v i)^2 * a := mul_comm _ _
    _ ≤ (|v i| * (1 + (v i)^2)) * b := mul_le_mul h2 hle ha hb
    _ = _ := by ring

section Construction
variable {d n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E d) M]
  [IsManifold (modelWithCornersSelf ℝ (E d)) ∞ M]
lemma embed_inj_deriv (emb : M → E n)
    (he : IsSmoothEmbedding 𝓘(ℝ, E d) 𝓘(ℝ, E n) ∞ emb) (x : M) :
    Function.Injective (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, E n) emb x) := by
  obtain ⟨F, _, _, hh⟩ := he.isImmersion
  have h : IsImmersionAtOfComplement F 𝓘(ℝ, E d) 𝓘(ℝ, E n) ∞ emb x := hh x
  let rhs : E d →L[ℝ] E n := h.equiv.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ (E d)).prod 0)
  let φ := h.domChart
  let ψ := h.codChart
  have heq : (ψ ∘ emb) =ᶠ[𝓝 x] (rhs ∘ φ) := by
    filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with y hy
    have hm : y ∈ (φ.extend 𝓘(ℝ, E d)).source := by simpa [φ] using hy
    have hh := h.writtenInCharts ((φ.extend 𝓘(ℝ, E d)).map_source' hm)
    change ψ (emb (φ.symm (φ y))) = rhs (φ y) at hh
    rw [φ.left_inv hy] at hh
    exact hh
  have hφd : φ.MDifferentiable 𝓘(ℝ, E d) 𝓘(ℝ, E d) := by
    exact ⟨(contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn (by simp)⟩
  have hψ : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ψ (emb x) :=
    (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas h.mem_codChart_source).mdifferentiableAt (by simp)
  have hφ := hφd.mdifferentiableAt h.mem_domChart_source
  have hφi := hφd.mfderiv_injective h.mem_domChart_source
  have hri : Function.Injective rhs := by
    intro u v huv
    have hprod : (u, (0 : F)) = (v, (0 : F)) := h.equiv.injective huv
    exact congrArg Prod.fst hprod
  have hemb := he.isImmersion.contMDiff.mdifferentiable (by simp) x
  have h₁ := mfderiv_comp x hψ hemb
  have h₂ := mfderiv_comp x (rhs.mdifferentiableAt (x := φ x)) hφ
  have heq' := heq.mfderiv_eq (I := 𝓘(ℝ, E d)) (I' := 𝓘(ℝ, E n))
  have h_rhs : mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, E n) rhs (φ x) = rhs := by
    rw [mfderiv_eq_fderiv, rhs.fderiv]
  rw [h₁, h₂, h_rhs] at heq'
  intro u v huv
  have huv' := congrArg (fun q : E n => mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) ψ (emb x) q) huv
  change ((mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) ψ (emb x)).comp (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, E n) emb x)) u =
    ((mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) ψ (emb x)).comp (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, E n) emb x)) v at huv'
  rw [heq'] at huv'
  exact hφi (hri huv')

lemma scaled_immersive (emb : M → E n)
    (he : IsSmoothEmbedding 𝓘(ℝ, E d) 𝓘(ℝ, E n) ∞ emb)
    (h : M → ℝ) (hh : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ h)
    (x : M) (hx' : h x ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, ℝ × E n) (fun y => h y • ((1 : ℝ), emb y)) x) := by
  let B (y : M) := h y • ((1 : ℝ), emb y)
  have hB : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ × E n) ∞ B := hh.smul (contMDiff_const.prodMk_space he.isImmersion.contMDiff)
  let Φ (v : ℝ × E n) := v.1⁻¹ • v.2
  have hp : (B x).1 ≠ 0 := by simpa [B] using hx'
  have hΦ : DifferentiableAt ℝ Φ (B x) := (differentiableAt_fst.inv hp).smul differentiableAt_snd
  have hhEv : ∀ᶠ y in 𝓝 x, h y ≠ 0 := hh.continuous.continuousAt.eventually_ne hx'
  have heq : emb =ᶠ[𝓝 x] Φ ∘ B := by
    filter_upwards [hhEv] with y hy
    simp [Φ, B, smul_smul, inv_mul_cancel₀ hy]
  have hDer := (hΦ.mdifferentiableAt.hasMFDerivAt.comp x ((hB.mdifferentiable (by simp)) x).hasMFDerivAt).congr_of_eventuallyEq heq
  have hem := embed_inj_deriv emb he x
  rw [hDer.mfderiv] at hem
  change Function.Injective (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, ℝ × E n) B x)
  intro u v huv
  exact hem (congrArg (fun q : ℝ × E n => mfderiv 𝓘(ℝ, ℝ × E n) 𝓘(ℝ, E n) Φ (B x) q) huv)
end Construction

lemma square_deriv {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E d) M]
    {P L : M → ℝ} (hP : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ P)
    (hL : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ L) (x : M) (hPx : P x = 0) :
    HasMFDerivAt 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) (fun y => P y ^ 2 * L y) x 0 := by
  let DP : E d →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) P x
  let DL : E d →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) L x
  have hpd : HasMFDerivAt 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) P x DP := (hP.mdifferentiable (by simp) x).hasMFDerivAt
  have hld : HasMFDerivAt 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) L x DL := (hL.mdifferentiable (by simp) x).hasMFDerivAt
  have h : HasMFDerivAt 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) (P * P * L) x ((P x * P x) • DL + L x • (P x • DP + P x • DP)) := (hpd.mul hpd).mul hld
  have hz : (P x * P x) • DL + L x • (P x • DP + P x • DP) = 0 := by simp [hPx]
  rw [hz] at h
  have heq : (P * P * L) = (fun y => P y ^ 2 * L y) := by funext y; exact congrArg (· * L y) (pow_two _).symm
  rwa [heq] at h
end OMA.S_mo_207209

open OMA.S_mo_207209
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  classical
  intro d M _ _ n _ emb he f hf c hc hreg J r p K ε hl hk hp hε
  have : SecondCountableTopology M := he.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E d) M
  have : T2Space M := he.isEmbedding.t2Space
  have : SigmaCompactSpace M := inferInstance
  let Y := ℝ × E n
  let w (x : M) : Y := (1, emb x)
  have hw : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, Y) ∞ w :=
    contMDiff_const.prodMk_space he.isImmersion.contMDiff
  let P (x : M) := ∏ i, (f x - c i)
  let Q (x : M) := ∏ i, (1 + (f x - c i)^2)
  have hP : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ P :=
    ContMDiff.prod fun i (_ : i ∈ Finset.univ) => hf.sub (contMDiff_const (c := c i))
  have hQ : Continuous Q := continuous_finsetProd _ (fun i _ => continuous_const.add ((hf.continuous.sub (continuous_const (y := c i))).pow 2))
  have hQpos (x : M) : 0 < Q x := Finset.prod_pos (fun i _ => by positivity)
  let η (x : M) := (1 + Q x * ‖w x‖)⁻¹
  have hη (x : M) : 0 < 1 + Q x * ‖w x‖ := by have := hQpos x; positivity
  have hηc : Continuous η := (continuous_const.add (hQ.mul hw.continuous.norm)).inv₀ (fun x => (hη x).ne')
  obtain ⟨s, hs, hsb, hsder⟩ := small_multiplier r p K ε hl hk hp hε (fun x => P x ^ 2 • w x) ((hP.pow 2).smul hw)
    η hηc (fun x => inv_pos.mpr (hη x))
  let h (x : M) := s x * P x ^ 2
  have hh : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ h := hs.mul (hP.pow 2)
  let B (x : M) := h x • w x
  have hB : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, Y) ∞ B := hh.smul hw
  let S := {x : M | P x ≠ 0}
  have hI (x : M) (hx : x ∈ S) : Function.Injective (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, Y) B x) :=
    scaled_immersive emb he h hh x (mul_ne_zero (hsb x).1.ne' (pow_ne_zero _ hx))
  have hR (a : Y →L[ℝ] ℝ) (x : M) (hx : x ∉ S) :
      mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) (fun y => f y + a (B y)) x ≠ 0 := by
    have hPx : P x = 0 := by simpa [S] using hx
    obtain ⟨i, hi, hz⟩ := Finset.prod_eq_zero_iff.mp hPx
    have hSurj := hreg i x (sub_eq_zero.mp hz)
    have ha : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) ∞ (fun y => a (s y • w y)) := a.contDiff.contMDiff.comp (hs.smul hw)
    have heqB : (fun y => a (B y)) = (fun y => P y ^ 2 * a (s y • w y)) := by
      funext y
      change a ((s y * P y ^ 2) • w y) = _
      rw [mul_comm, mul_smul, a.map_smul]
      rfl
    have hd : HasMFDerivAt 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) (fun y => a (B y)) x 0 := by
      rw [heqB]
      exact square_deriv hP ha x hPx
    have hdf := (hf.mdifferentiable (by simp) x).hasMFDerivAt
    have heq := (hdf.add hd).mfderiv
    change mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) (f + (fun y => a (B y))) x ≠ 0
    rw [heq]
    intro hz
    obtain ⟨v, hv⟩ := hSurj 1
    let D : E d →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, ℝ) f x
    change D + 0 = 0 at hz
    have h0 : D = 0 := by simpa only [add_zero] using hz
    have h1 : D v = 1 := hv
    rw [h0] at h1
    exact one_ne_zero h1.symm
  obtain ⟨a, ha, hag⟩ := global_good f B S hf hB hI hR
  let g := fun y => f y + a (B y)
  refine ⟨g, hag, ?_, ?_⟩
  · intro i
    ext x
    have hprod : P x ^ 2 ≤ |f x - c i| * Q x := prod_sq_bound (fun j => f x - c j) i
    change (f x = c i) ↔ (g x = c i)
    constructor
    · intro hx
      have hz : P x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hx)
      simp [g, B, h, hz, hx]
    · intro hgx
      by_contra! hx
      have ht : 0 < |f x - c i| := abs_pos.mpr (sub_ne_zero.mpr hx)
      have hsmall : s x * (Q x * ‖w x‖) < 1 := by
        have hs' := (hsb x).2
        rw [show η x = 1 / (1 + Q x * ‖w x‖) by simp [η]] at hs'
        have hh' := (lt_div_iff₀ (hη x)).mp hs'
        nlinarith [(hsb x).1]
      have hbnd : ‖a (B x)‖ < |f x - c i| := calc
        _ ≤ ‖a‖ * ‖B x‖ := a.le_opNorm _
        _ ≤ ‖B x‖ := by simpa using mul_le_mul_of_nonneg_right ha.le (norm_nonneg (B x))
        _ = s x * P x ^ 2 * ‖w x‖ := by
          change ‖(s x * P x ^ 2) • w x‖ = _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hsb x).1.le (sq_nonneg _))]
        _ ≤ |f x - c i| * (s x * (Q x * ‖w x‖)) := by
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (hsb x).1.le) (norm_nonneg (w x))
          calc
            _ ≤ s x * (|f x - c i| * Q x) * ‖w x‖ := hm
            _ = _ := by ring
        _ < |f x - c i| := by simpa using mul_lt_mul_of_pos_left hsmall ht
      have heq : a (B x) = -(f x - c i) := by dsimp [g] at hgx; linarith
      rw [heq, norm_neg, Real.norm_eq_abs] at hbnd
      exact (lt_irrefl _) hbnd
  · intro i x hx j hj
    let e := chartAt (E d) (p i)
    have hxt : e x ∈ e.target := e.mapsTo (hp i hx)
    have hsx : ContDiffAt ℝ ∞ (B ∘ e.symm) (e x) := (inchart hB (p i) _ hxt).contDiffAt (e.open_target.mem_nhds hxt)
    have heq : (fun y => g (e.symm y) - f (e.symm y)) = a ∘ (B ∘ e.symm) := by funext y; simp [g]
    change ‖iteratedFDeriv ℝ j (fun y => g (e.symm y) - f (e.symm y)) (e x)‖ < ε i
    rw [heq]
    have hb' : ‖iteratedFDeriv ℝ j (B ∘ e.symm) (e x)‖ < ε i := by
      simpa [B, h, mul_smul, e, Function.comp_def] using hsder i x hx j hj
    calc
      _ ≤ ‖a‖ * ‖iteratedFDeriv ℝ j (B ∘ e.symm) (e x)‖ := a.norm_iteratedFDeriv_comp_left hsx (nat_smooth j)
      _ ≤ ‖iteratedFDeriv ℝ j (B ∘ e.symm) (e x)‖ := by
        simpa using mul_le_mul_of_nonneg_right ha.le (norm_nonneg (iteratedFDeriv ℝ j (B ∘ e.symm) (e x)))
      _ < ε i := hb'
