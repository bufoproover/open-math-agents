import OMAStatements.S_mo_215549

open Manifold Set Function NormedSpace
open scoped Manifold Topology
namespace OMA.Example
abbrev N : WithTop ℕ∞ := ↑(⊤ : ℕ∞)
noncomputable abbrev Mod (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := modelWithCornersSelf ℝ E

section
variable {E F M P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace P] [ChartedSpace E M]

noncomputable abbrev rechart (h : M ≃ₜ P) (e : E ≃L[ℝ] F) : ChartedSpace F P where
  atlas := (fun p : OpenPartialHomeomorph M E => (h.symm.toOpenPartialHomeomorph.trans p).trans e.toHomeomorph.toOpenPartialHomeomorph) '' atlas E M
  chartAt x := (h.symm.toOpenPartialHomeomorph.trans (chartAt E (h.symm x))).trans e.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simp [mem_chart_source]
  chart_mem_atlas x := ⟨_, chart_mem_atlas E _, rfl⟩

theorem reMan (h : M ≃ₜ P) (e : E ≃L[ℝ] F) [IsManifold (Mod E) N M] :
    letI := rechart h e
    IsManifold (Mod F) N P := by
  letI := rechart h e
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have hc : a.symm.trans b ∈ contDiffGroupoid N (Mod E) := HasGroupoid.compatible ha hb
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
  have hd : ContDiffOn ℝ N (a.symm.trans b) (a.symm.trans b).source := by
    have hh := hc.1
    change ContDiffOn ℝ N (a.symm.trans b) ((a.symm.trans b).source ∩ range (@id E)) at hh
    simpa using hh
  have hm : ContDiffOn ℝ N (fun x : F => e (b (a.symm (e.symm x)))) (e.symm ⁻¹' (a.symm.trans b).source) :=
    e.contDiff.comp_contDiffOn (hd.comp e.symm.contDiff.contDiffOn fun x hx => hx)
  let a' := (h.symm.toOpenPartialHomeomorph.trans a).trans e.toHomeomorph.toOpenPartialHomeomorph
  let b' := (h.symm.toOpenPartialHomeomorph.trans b).trans e.toHomeomorph.toOpenPartialHomeomorph
  change ContDiffOn ℝ N (a'.symm.trans b') ((a'.symm.trans b').source ∩ range (@id F))
  simp only [range_id, inter_univ]
  convert hm using 1
  · ext x
    change e (b (h.symm (h (a.symm (e.symm x))))) = _
    rw [h.symm_apply_apply]
  · ext x
    simp [a', b']

noncomputable def reDiff (h : M ≃ₜ P) (e : E ≃L[ℝ] F) :
    letI := rechart h e
    Diffeomorph (Mod E) (Mod F) M P N := by
  letI := rechart h e
  refine ⟨h.toEquiv, ?_, ?_⟩
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨h.continuous.continuousAt, ?_⟩
    let c := chartAt E x
    have hc : c x ∈ c.target := c.map_source (mem_chart_source E x)
    have he : (fun y : E => (extChartAt (Mod F) (h x) ∘ h ∘ (extChartAt (Mod E) x).symm) y) =ᶠ[nhds (c x)] e := by
      filter_upwards [c.open_target.mem_nhds hc] with y hy
      change e ((chartAt E (h.symm (h x))) (h.symm (h (c.symm y)))) = e y
      rw [h.symm_apply_apply, h.symm_apply_apply, c.right_inv hy]
    exact (e.contDiff.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨h.symm.continuous.continuousAt, ?_⟩
    let c := chartAt E (h.symm x)
    have hc : c (h.symm x) ∈ c.target := c.map_source (mem_chart_source E (h.symm x))
    have ho : IsOpen (e.symm ⁻¹' c.target) := c.open_target.preimage e.symm.continuous
    have he : (fun y : F => (extChartAt (Mod E) (h.symm x) ∘ h.symm ∘ (extChartAt (Mod F) x).symm) y) =ᶠ[nhds (e (c (h.symm x)))] e.symm := by
      filter_upwards [ho.mem_nhds (show e (c (h.symm x)) ∈ e.symm ⁻¹' c.target by simpa)] with y hy
      change c (h.symm (h (c.symm (e.symm y)))) = e.symm y
      rw [h.symm_apply_apply, c.right_inv hy]
    exact (e.symm.contDiff.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt
end

section
variable {E F M M' P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace P]
  [ChartedSpace E M] [ChartedSpace E M'] [ChartedSpace F P]
  [IsManifold (Mod E) N M] [IsManifold (Mod E) N M'] [IsManifold (Mod F) N P]

noncomputable def prodCh (f : Diffeomorph (Mod F) ((Mod E).prod (Mod E)) P (M × M') N)
    (l : (E × E) ≃L[ℝ] F) (x : M) (y : M') (v : F) : OpenPartialHomeomorph P F :=
  (f.toHomeomorph.toOpenPartialHomeomorph.trans ((chartAt E x).prod (chartAt E y))).trans
    ((l.toHomeomorph.trans (Homeomorph.subRight v)).toOpenPartialHomeomorph)

set_option maxHeartbeats 1000000 in
theorem prodChMem (f : Diffeomorph (Mod F) ((Mod E).prod (Mod E)) P (M × M') N)
    (l : (E × E) ≃L[ℝ] F) (x : M) (y : M') (v : F) : prodCh f l x y v ∈ IsManifold.maximalAtlas (Mod F) N P := by
  let c := (chartAt E x).prod (chartAt E y)
  have hc : c ∈ IsManifold.maximalAtlas ((Mod E).prod (Mod E)) N (M × M') := IsManifold.chart_mem_maximalAtlas (x,y)
  have ha : ContMDiff (Mod (E × E)) (Mod F) N (fun z => l z - v) := contMDiff_iff_contDiff.mpr (l.contDiff.sub contDiff_const)
  have haj : ContMDiff (Mod F) (Mod (E × E)) N (fun z => l.symm (z + v)) :=
    contMDiff_iff_contDiff.mpr (l.symm.contDiff.comp (contDiff_id.add contDiff_const))
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · have h := OpenPartialHomeomorph.contMDiffOn_extend (I := (Mod E).prod (Mod E)) hc
    have h' : ContMDiffOn (Mod F) (Mod (E × E)) N (fun z => c (f z)) (f ⁻¹' c.source) := h.comp f.contMDiff.contMDiffOn (fun x hx => hx)
    simpa [prodCh, c, Function.comp_def] using ha.comp_contMDiffOn h'
  · have h := contMDiffOn_extend_symm (I := (Mod E).prod (Mod E)) hc
    have h' : ContMDiffOn (Mod F) ((Mod E).prod (Mod E)) N (fun z => c.symm (l.symm (z+v))) ((fun z => l.symm (z+v)) ⁻¹' c.target) :=
      h.comp haj.contMDiffOn (fun x hx => ⟨_, hx, rfl⟩)
    have hh : ContMDiffOn (Mod F) (Mod F) N (fun z => f.symm (c.symm (l.symm (z+v)))) ((fun z => l.symm (z+v)) ⁻¹' c.target) := f.symm.contMDiff.comp_contMDiffOn h'
    simpa [prodCh, c, Function.comp_def] using hh

set_option maxHeartbeats 1000000 in
theorem immersionSection (f : Diffeomorph (Mod F) ((Mod E).prod (Mod E)) P (M × M') N)
    (l : (E × E) ≃L[ℝ] F) (p : M') (g : M → P) (hg : ∀ x, f (g x) = (x,p)) :
    IsImmersion (Mod E) (Mod F) N g := by
  refine IsImmersionOfComplement.isImmersion (F := E) ?_
  intro x
  have he : g = fun x => f.symm (x,p) := by funext y; rw [← hg, f.symm_apply_apply]
  have hc : Continuous g := he ▸ f.symm.continuous.comp (continuous_id.prodMk continuous_const)
  let v := l (0, (chartAt E p) p)
  let c := prodCh f l x p v
  apply IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt l (chartAt E x) c
    (mem_chart_source _ _) (by simp [c, prodCh, hg, mem_chart_source])
    (IsManifold.chart_mem_maximalAtlas x) (prodChMem f l x p v)
  intro z hz
  have hz' : z ∈ (chartAt E x).target := by simpa using hz
  change l ((chartAt E x).prod (chartAt E p) (f (g ((chartAt E x).symm z)))) - v = l (z,0)
  rw [hg]
  change l ((chartAt E x) ((chartAt E x).symm z), (chartAt E p) p) - v = l (z,0)
  rw [(chartAt E x).right_inv hz']
  rw [show l (z, (chartAt E p) p) = l (z,0) + v by rw [← l.map_add]; congr 1; simp, add_sub_cancel_right]

set_option maxHeartbeats 1000000 in
theorem subProjection (f : Diffeomorph (Mod F) ((Mod E).prod (Mod E)) P (M × M') N)
    (l : (E × E) ≃L[ℝ] F) : IsSubmersion (Mod F) (Mod E) N (Prod.fst ∘ f) := by
  refine IsSubmersionOfComplement.isSubmersion (F := E) ?_
  intro x
  let a := (f x).1
  let b := (f x).2
  let c := prodCh f l a b 0
  apply IsSubmersionAtOfComplement.mk_of_continuousAt (f.continuous.fst.continuousAt)
    l.symm c (chartAt E a) (by simp [c, prodCh, a, b, mem_chart_source]) (mem_chart_source E a)
    (prodChMem f l a b 0) (IsManifold.chart_mem_maximalAtlas a)
  intro z hz
  have hz' : (l.symm z).1 ∈ (chartAt E a).target := by
    have hz'' : z ∈ c.target := by simpa using hz
    simp [c, prodCh] at hz''
    exact hz''.1
  change (chartAt E a) (f (f.symm (((chartAt E a).prod (chartAt E b)).symm (l.symm (z + 0))))).1 = (l.symm z).1
  rw [f.apply_symm_apply, add_zero]
  exact (chartAt E a).right_inv hz'
end

section
variable {E F H K M P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace P]
  [TopologicalSpace H] [TopologicalSpace K] [ChartedSpace H M] [ChartedSpace K P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [Group M] [Group P] [LieGroup I N M] [IsManifold J N P]

theorem transferLie (f : Diffeomorph I J M P N)
    (hm : ∀ a b, f (a*b) = f a * f b) (hi : ∀ a, f a⁻¹ = (f a)⁻¹) : LieGroup J N P where
  contMDiff_mul := by
    have h1 : ContMDiff (J.prod J) I N (fun x : P × P => f.symm x.1) := f.symm.contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (J.prod J) I N (fun x : P × P => f.symm x.2) := f.symm.contMDiff.comp contMDiff_snd
    exact (f.contMDiff.comp (h1.mul h2)).congr (fun x => by simp [hm])
  contMDiff_inv := (f.contMDiff.comp f.symm.contMDiff.inv).congr (fun x => by simp [hi])
end

abbrev A := Quaternion ℝ
abbrev Sphere := ↥(Metric.sphere (0 : A) 1)
def U := Sphere
instance : TopologicalSpace U := inferInstanceAs (TopologicalSpace Sphere)
instance : T2Space U := inferInstanceAs (T2Space Sphere)
instance : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology Sphere)
instance : CompactSpace U := inferInstanceAs (CompactSpace Sphere)
instance : Fact (Module.finrank ℝ A = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev V := EuclideanSpace ℝ (Fin 6)
noncomputable instance : ChartedSpace E U := inferInstanceAs (ChartedSpace E Sphere)
noncomputable abbrev I := 𝓡 3
noncomputable abbrev J := 𝓡 6
noncomputable abbrev B := I.prod I
noncomputable abbrev R := Mod ℝ
noncomputable abbrev QA := Mod A
instance : IsManifold I N U := inferInstanceAs (IsManifold I N Sphere)
instance : Coe U A := ⟨fun x => (show Sphere from x).val⟩
theorem prop (a : U) : (a : A) ∈ Metric.sphere (0 : A) 1 := (show Sphere from a).property
noncomputable def mk (a : A) (h : a ∈ Metric.sphere 0 1) : U := (⟨a,h⟩ : Sphere)
theorem extU {a b : U} (h : (a : A) = (b : A)) : a = b := Subtype.ext h

def unitSub : Subgroup Aˣ where
  carrier := {x | ‖(x : A)‖ = 1}
  one_mem' := norm_one
  mul_mem' := by
    intro a b ha hb
    change ‖(a : A) * (b : A)‖ = 1
    rw [norm_mul, ha, hb, mul_one]
  inv_mem' := by
    intro a ha
    change ‖(a : A)‖ = 1 at ha
    change ‖(↑a⁻¹ : A)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, ha, inv_one]

theorem unitNorm (x : U) : ‖(x : A)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using prop x

noncomputable def uEquiv : U ≃ ↥unitSub where
  toFun x := ⟨Units.mk0 (x : A) (by intro hx; have := unitNorm x; simp [hx] at this), unitNorm x⟩
  invFun x := mk (x.1 : A) (by have hx : ‖(x.1 : A)‖ = 1 := x.property; simpa [Metric.mem_sphere, dist_zero_right] using hx)
  left_inv x := extU rfl
  right_inv x := Subtype.ext (Units.ext (by rfl))

noncomputable instance : Group U := uEquiv.group
@[simp] theorem coeMul (x y : U) : ((x * y : U) : A) = (x : A) * (y : A) := rfl
@[simp] theorem coeOne : ((1 : U) : A) = 1 := rfl
@[simp] theorem coeInv (x : U) : ((x⁻¹ : U) : A) = (x : A)⁻¹ := Units.val_inv_eq_inv_val (uEquiv x).1

theorem smoothVal : ContMDiff I QA N (fun x : U => (x : A)) := contMDiff_coe_sphere

noncomputable def starC : A →L[ℝ] A where
  toLinearMap := { toFun := star, map_add' := star_add, map_smul' := by intro r a; simp }
  cont := continuous_star

noncomputable instance : LieGroup I N U where
  contMDiff_mul := by
    have h : ContMDiff (I.prod I) QA N (fun p : U × U => (p.1 : A)) := smoothVal.comp contMDiff_fst
    have j : ContMDiff (I.prod I) QA N (fun p : U × U => (p.2 : A)) := smoothVal.comp contMDiff_snd
    have hm : ContMDiff (QA.prod QA) QA N (fun p : A × A => p.1 * p.2) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contMDiff_iff_contDiff.mpr (contDiff_fst.mul contDiff_snd)
    exact (hm.comp (h.prodMk j)).codRestrict_sphere (n := 3) (fun p : U × U => prop (p.1 * p.2))
  contMDiff_inv := by
    have h : ContMDiff I QA N (fun x : U => star (x : A)) := (contMDiff_iff_contDiff.mpr starC.contDiff).comp smoothVal
    have eq (x : U) : star (x : A) = ((x⁻¹ : U) : A) := by
      rw [coeInv, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, unitNorm, mul_one, inv_one, one_smul]
    have h' : ContMDiff I I N (fun x : U => mk (star (x : A)) (eq x ▸ prop x⁻¹)) := h.codRestrict_sphere _
    exact h'.congr (fun x => extU (eq x).symm)

instance : IsTopologicalGroup U := topologicalGroup_of_lieGroup I N

noncomputable def inclD : E →L[ℝ] A := mfderiv I QA (fun x : U => (x : A)) (1 : U)
theorem inclInj : Function.Injective inclD := mfderiv_coe_sphere_injective (n := 3) (show Sphere from (1 : U))
theorem inclRange (a : A) : a ∈ LinearMap.range inclD.toLinearMap ↔ a.re = 0 := by
  have h : LinearMap.range inclD.toLinearMap = (ℝ ∙ ((1 : U) : A))ᗮ := range_mfderiv_coe_sphere (n := 3) (show Sphere from (1 : U))
  rw [h, Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [Quaternion.inner_def]
theorem inclRe (v : E) : (inclD v).re = 0 := (inclRange _).mp ⟨v, rfl⟩

noncomputable def curve (a : A) (ha : a.re = 0) (t : ℝ) : U := mk (exp (t • a)) (by simp [ha])

theorem curveSmooth (a : A) (ha : a.re = 0) : ContMDiff R I N (curve a ha) := by
  have he : ContDiff ℝ N (exp : A → A) := AnalyticOnNhd.contDiff (fun x _ => exp_analytic x)
  have h : ContDiff ℝ N (fun t : ℝ => exp (t • a)) := he.comp (contDiff_id.smul contDiff_const)
  exact (contMDiff_iff_contDiff.mpr h).codRestrict_sphere (fun t => prop (curve a ha t))

theorem expSum (a : A) (s t : ℝ) : exp ((s+t) • a) = exp (s • a) * exp (t • a) := by
  rw [add_smul]
  have ht (v : A) : v ∈ Metric.eball (0 : A) (expSeries ℝ A).radius := by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _
  exact exp_add_of_commute_of_mem_ball ((Commute.refl a).smul_left s |>.smul_right t) (ht _) (ht _)

noncomputable def curveHom (a : A) (ha : a.re = 0) : Multiplicative ℝ →* U where
  toFun t := curve a ha t.toAdd
  map_one' := by apply extU; change exp ((0 : ℝ) • a) = 1; simp
  map_mul' s t := extU (expSum a s.toAdd t.toAdd)
theorem curveVel (a : A) (ha : a.re = 0) : inclD (mfderiv R I (curve a ha) 0 1) = a := by
  have hc : curve a ha 0 = 1 := (curveHom a ha).map_one
  have h := mfderiv_comp (I := R) (I' := I) (I'' := QA) (x := 0)
      (smoothVal.mdifferentiableAt (by simp [N])) ((curveSmooth a ha).mdifferentiableAt (by simp [N]))
  rw [hc] at h
  have hd := congrArg (fun f : ℝ →L[ℝ] A => f 1) h
  change (mfderiv R QA (fun t : ℝ => exp (t • a)) 0) 1 = inclD (mfderiv R I (curve a ha) 0 1) at hd
  rw [mfderiv_eq_fderiv] at hd
  exact hd.symm.trans ((hasDerivAt_exp_smul_const a (0 : ℝ)).deriv.trans (by simp))

noncomputable def uexp (v : E) : U := curve (inclD v) (inclRe v) 1
noncomputable def uhom (v : E) : Multiplicative ℝ →* U := curveHom (inclD v) (inclRe v)

theorem uvel (v : E) : ((mfderiv R I (fun t : ℝ => uhom v (Multiplicative.ofAdd t)) 0) 1 : E) = v := inclInj (curveVel (inclD v) (inclRe v))
theorem usmooth (v : E) : ContMDiff R I N (fun t : ℝ => uhom v (Multiplicative.ofAdd t)) := curveSmooth (inclD v) (inclRe v)
theorem uexp_two (v : E) : uexp ((2 : ℝ) • v) = uexp v * uexp v := by
  apply extU
  change exp ((1 : ℝ) • inclD ((2 : ℝ) • v)) = exp ((1 : ℝ) • inclD v) * exp ((1 : ℝ) • inclD v)
  simpa [one_add_one_eq_two] using expSum (inclD v) 1 1

def qi : A := ⟨0,1,0,0⟩
def qj : A := ⟨0,0,1,0⟩
theorem qNorm (a : A) (ha : Quaternion.normSq a = 1) : ‖a‖ = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at ha
  nlinarith [norm_nonneg a]
theorem qiNorm : ‖qi‖ = 1 := qNorm _ (by rw [Quaternion.normSq_def']; norm_num [qi])
theorem qjNorm : ‖qj‖ = 1 := qNorm _ (by rw [Quaternion.normSq_def']; norm_num [qj])
theorem piRe : (Real.pi • qi).re = 0 := by rw [Quaternion.re_smul]; change Real.pi * 0 = 0; simp

theorem normIm (a : A) (ha : ‖a‖ = 1) : ‖a.im‖ ^ 2 = 1 - a.re ^ 2 := by
  have h := Quaternion.normSq_eq_norm_mul_self a
  have hi := Quaternion.normSq_eq_norm_mul_self a.im
  rw [ha, mul_one, Quaternion.normSq_def'] at h
  rw [Quaternion.normSq_def'] at hi
  simp [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im] at hi
  rw [pow_two, ← hi]
  linarith

theorem expAtPi : exp (Real.pi • qi) = (-1 : A) := by
  rw [Quaternion.exp_of_re_eq_zero _ piRe, norm_smul, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, qiNorm, mul_one, Real.cos_pi, Real.sin_pi]
  simp

theorem expSurj (a : A) (ha : ‖a‖ = 1) : ∃ b : A, b.re = 0 ∧ exp b = a := by
  by_cases h : a.im = 0
  · have hre : (↑a.re : A) = a := by simpa [h] using Quaternion.re_add_im a
    have hs := normIm a ha
    simp [h] at hs
    rcases (show a.re = 1 ∨ a.re = -1 by
      have h' : (a.re - 1) * (a.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp h' with h' | h' <;> [left; right] <;> linarith) with hp | hm
    · exact ⟨0, rfl, by rw [exp_zero, ← hre, hp]; simp⟩
    · exact ⟨Real.pi • qi, piRe, by rw [expAtPi, ← hre, hm]; simp⟩
  · let r := Real.arccos a.re
    let b := (r / ‖a.im‖) • a.im
    have hs := normIm a ha
    have hn := norm_pos_iff.mpr h
    have hl : -1 < a.re := by nlinarith
    have hu : a.re < 1 := by nlinarith
    have hc : Real.cos r = a.re := Real.cos_arccos hl.le hu.le
    have hp : 0 ≤ r := Real.arccos_nonneg _
    have hd : Real.sin r = ‖a.im‖ := by rw [Real.sin_arccos, ← hs, Real.sqrt_sq hn.le]
    have hr : ‖b‖ = r := by
      rw [show b = (r / ‖a.im‖) • a.im from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hp hn.le), div_mul_cancel₀ _ hn.ne']
    refine ⟨b, by simp [b], ?_⟩
    rw [Quaternion.exp_of_re_eq_zero _ (by simp [b]), hr, hc, hd]
    have hn' : r ≠ 0 := by intro haz; rw [haz, Real.sin_zero] at hd; linarith
    dsimp only [b]
    rw [smul_smul, show ‖a.im‖ / r * (r / ‖a.im‖) = 1 by field_simp, one_smul, Quaternion.re_add_im]

theorem uexpSurj : Surjective uexp := by
  intro a
  obtain ⟨b, hb, he⟩ := expSurj a (unitNorm a)
  obtain ⟨v, hv⟩ := (inclRange b).mpr hb
  refine ⟨v, extU ?_⟩
  change exp ((1 : ℝ) • inclD v) = (a : A)
  rw [one_smul, show inclD v = b from hv, he]

theorem uNoncomm : ∃ a b : U, a*b ≠ b*a := by
  refine ⟨mk qi (by simpa using qiNorm), mk qj (by simpa using qjNorm), ?_⟩
  intro h
  have he := congrArg (fun z : U => (z : A).imK) h
  change (qi*qj).imK = (qj*qi).imK at he
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at he
  norm_num [qi,qj] at he

abbrev G := U × U
noncomputable def flatten : (E × E) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [E,V,Module.finrank_prod])
noncomputable instance : ChartedSpace (E × E) G := prodChartedSpace E U E U
instance : IsManifold (modelWithCornersSelf ℝ (E × E)) N G := by
  rw [modelWithCornersSelf_prod]
  exact (inferInstance : IsManifold B N G)
noncomputable instance : ChartedSpace V G := rechart (Homeomorph.refl G) flatten
instance : IsManifold J N G := reMan (Homeomorph.refl G) flatten

noncomputable def d : Diffeomorph B J G G N where
  toEquiv := Equiv.refl G
  contMDiff_toFun := by
    change ContMDiff ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ E)) (modelWithCornersSelf ℝ V) N (id : G → G)
    rw [← modelWithCornersSelf_prod]
    exact (reDiff (Homeomorph.refl G) flatten).contMDiff
  contMDiff_invFun := by
    change ContMDiff (modelWithCornersSelf ℝ V) ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ E)) N (id : G → G)
    rw [← modelWithCornersSelf_prod]
    exact (reDiff (Homeomorph.refl G) flatten).symm.contMDiff

instance : LieGroup J N G := transferLie d (fun _ _ => rfl) (fun _ => rfl)

def H : Subgroup G where
  carrier := {g | g.1 = g.2}
  one_mem' := rfl
  mul_mem' := by intro a b ha hb; change a.1 * b.1 = a.2 * b.2; rw [show a.1 = a.2 from ha, show b.1 = b.2 from hb]
  inv_mem' := by intro a ha; exact congrArg Inv.inv (show a.1 = a.2 from ha)

theorem closedH : IsClosed (H : Set G) := isClosed_eq continuous_fst continuous_snd

def hHome : U ≃ₜ ↥H where
  toFun x := ⟨(x,x), rfl⟩
  invFun h := h.1.2
  left_inv _ := rfl
  right_inv h := Subtype.ext (Prod.ext h.property.symm rfl)
  continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

noncomputable abbrev reflE : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
noncomputable instance : ChartedSpace E ↥H := rechart hHome reflE
instance : IsManifold I N ↥H := reMan hHome reflE
noncomputable def hd : Diffeomorph I I U ↥H N := reDiff hHome reflE
instance : LieGroup I N ↥H := transferLie hd (fun _ _ => rfl) (fun _ => rfl)

theorem smoothFst : ContMDiff B I N (Prod.fst : G → U) := contMDiff_fst
theorem smoothSnd : ContMDiff B I N (Prod.snd : G → U) := contMDiff_snd
theorem smoothPow (p : ℕ) : ContMDiff I I N (fun u : U => u^p) := contMDiff_pow p

set_option maxHeartbeats 1000000 in
noncomputable def unroll (p : ℕ) : Diffeomorph B B G G N where
  toFun g := (g.1 * (g.2 ^ p)⁻¹,g.2)
  invFun g := (g.1 * (g.2 ^ p),g.2)
  left_inv g := Prod.ext (by simp [mul_assoc]) rfl
  right_inv g := Prod.ext (by simp [mul_assoc]) rfl
  contMDiff_toFun := (smoothFst.mul ((smoothPow p).comp smoothSnd).inv).prodMk smoothSnd
  contMDiff_invFun := (smoothFst.mul ((smoothPow p).comp smoothSnd)).prodMk smoothSnd

noncomputable abbrev swapD : Diffeomorph B B G G N := Diffeomorph.prodComm I I U U N
noncomputable abbrev idD : Diffeomorph I I U U N := Diffeomorph.refl I U N

theorem embedH : IsSmoothEmbedding I J N (fun h : ↥H => (h : G)) := by
  refine ⟨immersionSection (((d.symm.trans (unroll 1)).trans swapD).trans (hd.prodCongr idD)) flatten 1 _ ?_, Topology.IsEmbedding.subtypeVal⟩
  intro h
  change (hHome h.1.2, h.1.1 * (h.1.2 ^ 1)⁻¹) = (h,1)
  exact Prod.ext (hHome.apply_symm_apply h) (by rw [pow_one, show h.1.1 = h.1.2 from h.property, mul_inv_cancel])

noncomputable def qHome : U ≃ₜ G ⧸ H where
  toFun x := ((x,1) : G)
  invFun := Quotient.lift (fun g : G => g.1 * g.2⁻¹) (by
    intro a b hab
    have h : a.1⁻¹ * b.1 = a.2⁻¹ * b.2 := QuotientGroup.leftRel_apply.mp hab
    calc
      a.1 * a.2⁻¹ = b.1 * (a.1⁻¹ * b.1)⁻¹ * a.2⁻¹ := by group
      _ = b.1 * b.2⁻¹ := by rw [h]; group)
  left_inv x := by change x * (1 : U)⁻¹ = x; simp
  right_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | _ g =>
      change (((g.1 * g.2⁻¹, 1) : G) : G ⧸ H) = (g : G ⧸ H)
      apply QuotientGroup.eq.mpr
      change (g.1 * g.2⁻¹)⁻¹ * g.1 = (1 : U)⁻¹ * g.2
      group
  continuous_toFun := QuotientGroup.continuous_mk.comp (continuous_id.prodMk continuous_const)
  continuous_invFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr (continuous_fst.mul continuous_snd.inv)

noncomputable instance : ChartedSpace E (G ⧸ H) := rechart qHome reflE
instance : IsManifold I N (G ⧸ H) := reMan qHome reflE
noncomputable def qd : Diffeomorph I I U (G ⧸ H) N := reDiff qHome reflE

theorem quotientSub : IsSubmersion J I N (fun g : G => (g : G ⧸ H)) := by
  have h := subProjection ((d.symm.trans (unroll 1)).trans (qd.prodCongr idD)) flatten
  convert h using 1
  funext g
  change (g : G ⧸ H) = qHome (g.1 * (g.2 ^ 1)⁻¹)
  rw [pow_one]
  exact (qHome.apply_symm_apply (g : G ⧸ H)).symm

noncomputable def dL : (E × E) ≃L[ℝ] V := d.mfderivToContinuousLinearEquiv (by simp [N]) (1 : G)

section
variable {W L K : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace L]
  [TopologicalSpace K] [ChartedSpace K L] {C : ModelWithCorners ℝ W K}

theorem dTarget {f : L → G} {x : L} (h0 : f x = 1) (hf : MDifferentiableAt C B f x) (v : W) :
    (mfderiv C J f x : W →L[ℝ] V) v = dL ((mfderiv C B f x : W →L[ℝ] (E × E)) v) := by
  have hm := mfderiv_comp (I := C) (I' := B) (I'' := J) (x := x) (d.contMDiff.mdifferentiableAt (by simp [N])) hf
  have hm' := congrArg (fun f : W →L[ℝ] V => f v) hm
  change (mfderiv C J f x : W →L[ℝ] V) v =
    (mfderiv B J d (f x) : (E × E) →L[ℝ] V) ((mfderiv C B f x : W →L[ℝ] (E × E)) v) at hm'
  rw [h0] at hm'
  exact hm'
end

noncomputable def graphL : E →ₗ[ℝ] E × E where
  toFun x := ((2 : ℝ) • x,x)
  map_add' x y := Prod.ext (smul_add (2 : ℝ) x y) rfl
  map_smul' r x := Prod.ext (smul_comm (2 : ℝ) r x) rfl

noncomputable def diagL : E →ₗ[ℝ] E × E := (LinearMap.id (R := ℝ) (M := E)).prod LinearMap.id

theorem compLD : IsCompl (LinearMap.range graphL) (LinearMap.range diagL) := by
  constructor
  · rw [disjoint_iff_inf_le]
    rintro z ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    change graphL x = z at hx
    change diagL y = z at hy
    have hl := hx.trans hy.symm
    have hf : (2 : ℝ) • x = y := congrArg Prod.fst hl
    have hs : x = y := congrArg Prod.snd hl
    have hzero : x = 0 := by rw [← hs, two_smul] at hf; exact add_left_cancel (hf.trans (add_zero _).symm)
    rw [← hx, hzero, map_zero]
    exact Submodule.zero_mem _
  · rw [codisjoint_iff_le_sup]
    intro z hz
    rw [Submodule.mem_sup]
    refine ⟨graphL (z.1-z.2), ⟨_, rfl⟩, diagL (z.2-(z.1-z.2)), ⟨_, rfl⟩, ?_⟩
    apply Prod.ext
    · change (2 : ℝ) • (z.1-z.2) + (z.2-(z.1-z.2)) = z.1
      rw [two_smul]; abel
    · change z.1-z.2 + (z.2-(z.1-z.2)) = z.2
      abel

noncomputable def m : Submodule ℝ V := (LinearMap.range graphL).map dL.toLinearEquiv.toLinearMap

set_option maxHeartbeats 1000000 in
theorem mCompl : IsCompl m (mfderiv I J (fun h : ↥H => (h : G)) 1).toLinearMap.range := by
  let f : ↥H → G := Subtype.val
  let Df : E →L[ℝ] V := mfderiv I J f 1
  let Ddiag : E →L[ℝ] V := mfderiv I J (fun x : U => (x,x)) 1
  have hd1 : hd (1 : U) = (1 : ↥H) := rfl
  have hf := embedH.contMDiff.mdifferentiableAt (by simp [N]) (x := (1 : ↥H))
  have hh := mfderiv_comp (I := I) (I' := I) (I'' := J) (x := (1 : U)) (f := hd) (g := f)
    (by rw [hd1]; exact hf) (hd.contMDiff.mdifferentiableAt (by simp [N]))
  let D : E ≃L[ℝ] E := hd.mfderivToContinuousLinearEquiv (by simp [N]) (1 : U)
  have hh' : Ddiag = Df.comp D.toContinuousLinearMap := by
    change Ddiag = (mfderiv I J f (hd 1) : E →L[ℝ] V).comp D.toContinuousLinearMap at hh
    rw [hd1] at hh
    exact hh
  have hdiag := mdifferentiableAt_id (I := I) (x := (1 : U))
  have hval (x : E) : Ddiag x = dL (diagL x) := by
    have hhD := dTarget (C := I) (f := fun x : U => (x,x)) (x := (1 : U)) rfl (hdiag.prodMk hdiag) x
    have h := congrArg (fun a : E →L[ℝ] (E × E) => a x) (hdiag.mfderiv_prod hdiag)
    have hid : (mfderiv I I (id : U → U) 1 : E →L[ℝ] E) x = x := congrArg (fun a : E →L[ℝ] E => a x) (mfderiv_id (I := I) (x := (1 : U)))
    exact hhD.trans (congrArg dL (h.trans (Prod.ext hid hid)))
  have hv (x : E) : Df (D x) = dL (diagL x) :=
    (congrArg (fun a : E →L[ℝ] V => a x) hh').symm.trans (hval x)
  have he : Df.toLinearMap.range = (LinearMap.range diagL).map dL.toLinearEquiv.toLinearMap := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨diagL (D.symm x), ⟨_,rfl⟩, ?_⟩
      exact (hv (D.symm x)).symm.trans (congrArg Df (D.apply_symm_apply x))
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨D x, hv x⟩
  change IsCompl m Df.toLinearMap.range
  rw [he]
  exact (Submodule.orderIsoMapComap dL.toLinearEquiv).isCompl_iff.mp compLD

theorem dAdj (a : U) (v : E × E) :
    (mfderiv B B (fun g : G => (a,a) * g * (a,a)⁻¹) (1 : G) : (E × E) →L[ℝ] (E × E)) v =
      ((mfderiv I I (fun x : U => a*x*a⁻¹) 1) v.1, (mfderiv I I (fun x : U => a*x*a⁻¹) 1) v.2) := by
  have hs : ContMDiff I I N (fun x : U => a*x*a⁻¹) := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have h := mfderiv_prodMap (p := (1 : G)) (hs.mdifferentiableAt (by simp [N])) (hs.mdifferentiableAt (by simp [N]))
  exact congrArg (fun f : (E × E) →L[ℝ] (E × E) => f v) h

set_option maxHeartbeats 1000000 in
theorem adjInvariant (a : U) (v : V) (hv : v ∈ m) :
    (mfderiv J J (fun g : G => (a,a) * g * (a,a)⁻¹) (1 : G) : V →L[ℝ] V) v ∈ m := by
  rcases hv with ⟨_, ⟨w,rfl⟩, rfl⟩
  let f (g : G) := (a,a) * g * (a,a)⁻¹
  have h0 : f 1 = 1 := by change (a,a) * (1 : G) * (a,a)⁻¹ = 1; group
  have hsu : ContMDiff B B N f := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hs : ContMDiff J J N f := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hm := mfderiv_comp (I := B) (I' := J) (I'' := J) (x := (1 : G))
    (hs.mdifferentiableAt (by simp [N])) (d.contMDiff.mdifferentiableAt (by simp [N]))
  have hm' := congrArg (fun f : (E × E) →L[ℝ] V => f (graphL w)) hm
  change (mfderiv B J f 1 : (E × E) →L[ℝ] V) (graphL w) =
    (mfderiv J J f 1 : V →L[ℝ] V) (dL (graphL w)) at hm'
  change (mfderiv J J f 1 : V →L[ℝ] V) (dL (graphL w)) ∈ m
  rw [← hm', dTarget (C := B) h0 (hsu.mdifferentiableAt (by simp [N]))]
  have ht : (mfderiv B B f 1 : (E × E) →L[ℝ] (E × E)) (graphL w) = graphL ((mfderiv I I (fun x : U => a*x*a⁻¹) 1 : E →L[ℝ] E) w) := by
    refine (dAdj a (graphL w)).trans ?_
    change ((mfderiv I I (fun x : U => a*x*a⁻¹) 1 : E →L[ℝ] E) (2 • w), _) = (_, _)
    exact Prod.ext (map_smul _ (2 : ℝ) w) rfl
  rw [ht]
  exact ⟨_, ⟨_,rfl⟩, rfl⟩

noncomputable def expo (v : V) : G := (uexp (dL.symm v).1, uexp (dL.symm v).2)

theorem expoLie : S_mo_215549.IsLieExponential expo := by
  intro X
  let v := dL.symm X
  refine ⟨(uhom v.1).prod (uhom v.2), ?_, ?_, rfl⟩
  · exact d.contMDiff.comp ((usmooth v.1).prodMk (usmooth v.2))
  · let c (t : ℝ) : G := (uhom v.1 (Multiplicative.ofAdd t), uhom v.2 (Multiplicative.ofAdd t))
    change ((mfderiv R J c 0 : ℝ →L[ℝ] V) 1 : V) = X
    have h0 : c 0 = (1 : G) := Prod.ext (uhom v.1).map_one (uhom v.2).map_one
    have hh := dTarget (C := R) h0 (((usmooth v.1).prodMk (usmooth v.2)).mdifferentiableAt (by simp [N])) (1 : ℝ)
    have hprod := ((usmooth v.1).mdifferentiableAt (by simp [N]) (x := 0)).mfderiv_prod ((usmooth v.2).mdifferentiableAt (by simp [N]))
    have hprod' : ((mfderiv R B c 0 : ℝ →L[ℝ] (E × E)) 1) = v :=
      (congrArg (fun f : ℝ →L[ℝ] (E × E) => f 1) hprod).trans (Prod.ext (uvel _) (uvel _))
    exact hh.trans ((congrArg dL hprod').trans (dL.apply_symm_apply X))

noncomputable abbrev S : Set G := range (fun X : ↥m => expo X)

theorem Smem (g : G) : g ∈ S ↔ g.1 = g.2 ^ 2 := by
  constructor
  · rintro ⟨⟨v, _, ⟨w,rfl⟩, rfl⟩, rfl⟩
    change (expo (dL (graphL w))).1 = (expo (dL (graphL w))).2 ^ 2
    simp [expo, graphL, uexp_two, pow_two]
  · intro h
    obtain ⟨v, hv⟩ := uexpSurj g.2
    refine ⟨⟨dL (graphL v), ⟨_, ⟨_,rfl⟩, rfl⟩⟩, ?_⟩
    apply Prod.ext
    · simp [expo, graphL, uexp_two, hv, h, pow_two]
    · simp [expo, graphL, hv]

theorem notSub : ¬ ∃ K : Subgroup G, (K : Set G) = S := by
  rintro ⟨K, hK⟩
  obtain ⟨a,b,hab⟩ := uNoncomm
  have ha : (a^2,a) ∈ K := by change (a^2,a) ∈ (K : Set G); rw [hK]; exact (Smem _).mpr rfl
  have hb : (b^2,b) ∈ K := by change (b^2,b) ∈ (K : Set G); rw [hK]; exact (Smem _).mpr rfl
  have hh : (a^2,a) * (b^2,b) ∈ S := hK ▸ K.mul_mem ha hb
  have he : a^2 * b^2 = (a*b)^2 := (Smem _).mp hh
  apply hab
  have hz := congrArg (fun x : U => a⁻¹*x*b⁻¹) he
  simpa [pow_two, ← mul_assoc] using hz

noncomputable def sHome : U ≃ₜ ↥S where
  toFun a := ⟨(a^2,a), (Smem _).mpr rfl⟩
  invFun s := s.1.2
  left_inv _ := rfl
  right_inv s := Subtype.ext (Prod.ext ((Smem _).mp s.property).symm rfl)
  continuous_toFun := ((continuous_id.pow 2).prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

noncomputable instance sCharts : ChartedSpace E ↥S := rechart sHome reflE
instance sMan : IsManifold I N ↥S := reMan sHome reflE
noncomputable def sd : Diffeomorph I I U ↥S N := reDiff sHome reflE

theorem embedS : IsSmoothEmbedding I J N (fun s : ↥S => (s : G)) := by
  refine ⟨immersionSection (((d.symm.trans (unroll 2)).trans swapD).trans (sd.prodCongr idD)) flatten 1 _ ?_, Topology.IsEmbedding.subtypeVal⟩
  intro s
  change (sHome s.1.2, s.1.1 * (s.1.2 ^ 2)⁻¹) = (s,1)
  exact Prod.ext (sHome.apply_symm_apply s) (by rw [(Smem _).mp s.property, mul_inv_cancel])

set_option maxHeartbeats 1000000 in
noncomputable def roll : Diffeomorph B B G G N where
  toFun p := (p.1^2 * p.2, p.1 * p.2)
  invFun p := (p.1 * p.2⁻¹, (p.1 * p.2⁻¹)⁻¹ * p.2)
  left_inv p := by
    have h : p.1 ^ 2 * p.2 * (p.1 * p.2)⁻¹ = p.1 := by simp only [pow_two]; group
    apply Prod.ext
    · exact h
    · change (p.1 ^ 2 * p.2 * (p.1 * p.2)⁻¹)⁻¹ * (p.1 * p.2) = p.2
      rw [h]; group
  right_inv p := by
    let a := p.1 * p.2⁻¹
    apply Prod.ext
    · change a^2 * (a⁻¹ * p.2) = p.1
      calc
        a^2 * (a⁻¹ * p.2) = a * p.2 := by simp only [pow_two]; group
        _ = p.1 := by dsimp [a]; group
    · change a * (a⁻¹ * p.2) = p.2
      group
  contMDiff_toFun := (((smoothPow 2).comp smoothFst).mul smoothSnd).prodMk (smoothFst.mul smoothSnd)
  contMDiff_invFun := by
    change ContMDiff B B N (fun p : G => (p.1 * p.2⁻¹, (p.1 * p.2⁻¹)⁻¹ * p.2))
    have h : ContMDiff B I N (fun p : G => p.1 * p.2⁻¹) := smoothFst.mul smoothSnd.inv
    exact h.prodMk (h.inv.mul smoothSnd)
end OMA.Example

open OMA.Example in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_215549.main := by
  refine ⟨G, inferInstance, inferInstance, 6, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  refine ⟨H, 3, inferInstance, closedH, inferInstance, embedH, inferInstance, ⟨3, inferInstance, inferInstance, quotientSub⟩, ?_⟩
  refine ⟨m, expo, mCompl, ?_, expoLie, notSub, 3, sCharts, sMan, embedS, ?_⟩
  · intro h X hX
    rcases h with ⟨⟨a,b⟩,hab⟩
    change a = b at hab
    subst a
    exact adjInvariant b X hX
  · refine ⟨((sd.symm.prodCongr hd.symm).trans roll).trans d, ?_⟩
    intro p
    change ((p.1.1.2)^2 * p.2.1.2, p.1.1.2 * p.2.1.2) = (p.1.1.1 * p.2.1.1, p.1.1.2 * p.2.1.2)
    rw [(Smem _).mp p.1.property, show p.2.1.1 = p.2.1.2 from p.2.property]
