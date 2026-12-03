import OMAStatements.S_mo_255593

open OMA.S_mo_255593 Topology
open scoped Manifold ContDiff

namespace OMA

lemma chart_mul {M E G H : Type} [TopologicalSpace M] [TopologicalSpace E]
    [TopologicalSpace H] [Group G] [Group H] [MulAction Gᵐᵒᵖ E]
    {ρ : H →* G} {π : E → M} {A : Set E} {U : Set M}
    {e : (↥U × H) ≃ₜ {p : E // p ∈ A ∧ π p ∈ U}}
    (he : ∀ (y : ↥U) (h : H), π (e (y,h)).val = y.val ∧
      (e (y,h)).val = MulOpposite.op (ρ h) • (e (y,1)).val)
    (y : ↥U) (a b : H) : (e (y,a*b)).val = MulOpposite.op (ρ b) • (e (y,a)).val := by
  rw [(he y (a*b)).2, (he y a).2, map_mul, MulOpposite.op_mul, mul_smul]

lemma chart_fiber {M E G : Type} [TopologicalSpace M] [TopologicalSpace E]
    [TopologicalSpace G] [Group G] [MulAction Gᵐᵒᵖ E]
    {π : E → M} {U : Set M}
    {e : (↥U × G) ≃ₜ {p : E // p ∈ (Set.univ : Set E) ∧ π p ∈ U}}
    (he : ∀ (y : ↥U) (h : G), π (e (y,h)).val = y.val ∧
      (e (y,h)).val = MulOpposite.op h • (e (y,1)).val)
    (p p' : {p : E // p ∈ (Set.univ : Set E) ∧ π p ∈ U})
    (hπ : π p.val = π p'.val) (k : G) :
    MulOpposite.op k • p.val = p'.val ↔ (e.symm p).2 * k = (e.symm p').2 := by
  have hb (w : {p : E // p ∈ (Set.univ : Set E) ∧ π p ∈ U}) : π w.val = (e.symm w).1.val := by
    simpa using (he (e.symm w).1 (e.symm w).2).1
  have hy : (e.symm p).1 = (e.symm p').1 := Subtype.ext ((hb p).symm.trans (hπ.trans (hb p')))
  have hm := chart_mul (ρ := MonoidHom.id G) he (e.symm p).1 (e.symm p).2 k
  change (e ((e.symm p).1, (e.symm p).2 * k)).val = MulOpposite.op k •
    (e ((e.symm p).1, (e.symm p).2)).val at hm
  have ha : (e ((e.symm p).1, (e.symm p).2)).val = p.val := by simp
  have ha' : (e ((e.symm p').1, (e.symm p').2)).val = p'.val := by simp
  rw [ha, hy] at hm
  rw [← hm, ← ha']
  constructor
  · intro hh
    exact congrArg Prod.snd (e.injective (Subtype.ext hh))
  · intro hh
    rw [hh]

lemma range_fiber {M P Q G H : Type} [TopologicalSpace M] [TopologicalSpace P]
    [TopologicalSpace Q] [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [MulAction Gᵐᵒᵖ P] [MulAction Hᵐᵒᵖ Q]
    {π : P → M} {ρ : H →* G} {q : Q → M} {f : Q → P}
    (hr : IsReductionAlong π ρ q f) {p p' : P}
    (hp : p ∈ Set.range f) (hp' : p' ∈ Set.range f) (hπ : π p = π p') :
    ∃ k ∈ ρ.range, MulOpposite.op k • p = p' := by
  obtain ⟨z,rfl⟩ := hp
  obtain ⟨z',rfl⟩ := hp'
  have hq : q z = q z' := by simpa only [hr.2.2.2.1] using hπ
  obtain ⟨U, _, hz, e, he⟩ := hr.1.2.2.2 (q z)
  let w : {p : Q // p ∈ (Set.univ : Set Q) ∧ q p ∈ U} := ⟨z, Set.mem_univ _, hz⟩
  let w' : {p : Q // p ∈ (Set.univ : Set Q) ∧ q p ∈ U} :=
    ⟨z', Set.mem_univ _, hq ▸ hz⟩
  let h := (e.symm w).2⁻¹ * (e.symm w').2
  have hh := (chart_fiber he w w' hq h).2 (by simp [h])
  exact ⟨ρ h, ⟨h,rfl⟩, (hr.2.2.2.2 z h).symm.trans (congrArg f hh)⟩

lemma range_stable {M P Q G H : Type} [TopologicalSpace M] [TopologicalSpace P]
    [TopologicalSpace Q] [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [MulAction Gᵐᵒᵖ P] [MulAction Hᵐᵒᵖ Q]
    {π : P → M} {ρ : H →* G} {q : Q → M} {f : Q → P}
    (hr : IsReductionAlong π ρ q f) {p : P} {k : G}
    (hp : p ∈ Set.range f) (hk : k ∈ ρ.range) : MulOpposite.op k • p ∈ Set.range f := by
  obtain ⟨z,rfl⟩ := hp
  obtain ⟨h,rfl⟩ := hk
  exact ⟨MulOpposite.op h • z, hr.2.2.2.2 z h⟩

lemma principal_over {M P G : Type} [TopologicalSpace M] [TopologicalSpace P]
    [Group G] [TopologicalSpace G] [MulAction Gᵐᵒᵖ P] {π : P → M}
    (hp : IsPrincipal (G := G) π) (g : G) (p : P) : π (MulOpposite.op g • p) = π p := by
  obtain ⟨U, _, hU, e, he⟩ := hp.2.2.2 (π p)
  let w : {p : P // p ∈ (Set.univ : Set P) ∧ π p ∈ U} := ⟨p, Set.mem_univ _, hU⟩
  let y := (e.symm w).1
  let a := (e.symm w).2
  have hw : (e (y,a)).val = p := by
    change (e (e.symm w)).val = w.val
    rw [e.apply_symm_apply]
  have hm := chart_mul (ρ := MonoidHom.id G) he y a g
  change (e (y,a*g)).val = MulOpposite.op g • (e (y,a)).val at hm
  rw [← hw, ← hm, (he y (a*g)).1, (he y a).1]

lemma section_charts {M P G : Type} [TopologicalSpace M] [TopologicalSpace P]
    [Group G] [TopologicalSpace G] [MulAction Gᵐᵒᵖ P] {π : P → M}
    (hp : IsPrincipal (G := G) π) (K : Subgroup G) (A : Set P)
    (hs : ∀ {p : P}, p ∈ A → ∀ k : K, MulOpposite.op (k : G) • p ∈ A)
    (ht : ∀ {p p' : P}, p ∈ A → p' ∈ A → π p = π p' →
      ∃ k : K, MulOpposite.op (k : G) • p = p')
    (hsec : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ s : ↥U → P, Continuous s ∧
      ∀ y : ↥U, π (s y) = y.val ∧ s y ∈ A) : HasPrincipalCharts K.subtype π A := by
  haveI := hp.1
  haveI := hp.2.2.1
  intro x
  obtain ⟨V,hV,hxV,e,he⟩ := hp.2.2.2 x
  obtain ⟨W,hW,hxW,s,cs,es⟩ := hsec x
  let U := V ∩ W
  let t : ↥U → P := fun y => s ⟨y.val,y.property.2⟩
  have ct : Continuous t := cs.comp (continuous_subtype_val.subtype_mk _)
  have et (y : ↥U) : π (t y) = y.val ∧ t y ∈ A := es ⟨y.val,y.property.2⟩
  let B := {p : P // p ∈ (Set.univ : Set P) ∧ π p ∈ V}
  let D := {p : P // p ∈ A ∧ π p ∈ U}
  let lift : D → B := fun p => ⟨p.val, Set.mem_univ _, p.property.2.1⟩
  let base : D → ↥U := fun p => ⟨π p.val,p.property.2⟩
  let st : ↥U → B := fun y => ⟨t y,Set.mem_univ _, (et y).1 ▸ y.property.1⟩
  let c : B → G := fun p => (e.symm p).2
  have cc : Continuous c := continuous_snd.comp e.symm.continuous
  have cb : Continuous base := (hp.2.1.comp continuous_subtype_val).subtype_mk _
  have dmem (p : D) : (c (st (base p)))⁻¹ * c (lift p) ∈ K := by
    obtain ⟨k,hk⟩ := ht (et (base p)).2 p.property.1 (et (base p)).1
    have eq := (chart_fiber he (st (base p)) (lift p) (et (base p)).1 k.val).1 hk
    change c (st (base p)) * k.val = c (lift p) at eq
    rw [← eq, inv_mul_cancel_left]
    exact k.property
  let inv : D → ↥U × K := fun p => (base p, ⟨_, dmem p⟩)
  let fn : ↥U × K → D := fun w => ⟨MulOpposite.op w.2.val • t w.1,
    hs (et w.1).2 w.2, by rw [principal_over hp, (et w.1).1]; exact w.1.property⟩
  have hb (w : ↥U × K) : base (fn w) = w.1 :=
    Subtype.ext ((principal_over hp _ _).trans (et w.1).1)
  refine ⟨U,hV.inter hW,⟨hxV,hxW⟩, ⟨⟨fn,inv,?_,?_⟩,?_,?_⟩, ?_⟩
  · intro w
    have ee := (chart_fiber he (st (base (fn w))) (lift (fn w)) (et (base (fn w))).1 w.2.val).1
    have ee' := ee (by change MulOpposite.op w.2.val • t (base (fn w)) = (fn w).val; rw [hb])
    change c (st (base (fn w))) * w.2.val = c (lift (fn w)) at ee'
    apply Prod.ext (hb w)
    apply Subtype.ext
    change (c (st (base (fn w))))⁻¹ * c (lift (fn w)) = w.2.val
    rw [← ee', inv_mul_cancel_left]
  · intro p
    apply Subtype.ext
    exact (chart_fiber he (st (base p)) (lift p) (et (base p)).1 _).2 (by
      change c (st (base p)) * ((c (st (base p)))⁻¹ * c (lift p)) = c (lift p)
      simp)
  · exact ((MulOpposite.continuous_op.comp (continuous_subtype_val.comp continuous_snd)).smul
      (ct.comp continuous_fst)).subtype_mk _
  · have cst : Continuous st := ct.subtype_mk _
    have clift : Continuous lift := continuous_subtype_val.subtype_mk _
    have cdiv : Continuous (fun p => (c (st (base p)))⁻¹ * c (lift p)) :=
      (cc.comp (cst.comp cb)).inv.mul (cc.comp clift)
    exact cb.prodMk (cdiv.subtype_mk dmem)
  · intro y k
    change π (MulOpposite.op k.val • t y) = y.val ∧
      MulOpposite.op k.val • t y = MulOpposite.op k.val • (MulOpposite.op (1 : G) • t y)
    exact ⟨(principal_over hp _ _).trans (et y).1, by simp⟩

lemma singleton_section {M P G : Type} [TopologicalSpace M] [TopologicalSpace P]
    [Group G] [TopologicalSpace G] [MulAction Gᵐᵒᵖ P] {π : P → M} {A : Set P} {K : Subgroup G}
    [Subsingleton K] (h : HasPrincipalCharts K.subtype π A) :
    ∃ s : M → P, Continuous s ∧ ∀ x, π (s x) = x := by
  classical
  have only (x : M) : ∃! p, π p = x ∧ p ∈ A := by
    obtain ⟨U,_,hx,e,he⟩ := h x
    let y : ↥U := ⟨x,hx⟩
    refine ⟨(e (y,1)).val, ⟨(he y 1).1,(e (y,1)).property.1⟩, ?_⟩
    rintro p ⟨hp,hA⟩
    let w : {p : P // p ∈ A ∧ π p ∈ U} := ⟨p,hA,hp.symm ▸ hx⟩
    have hb : π p = (e.symm w).1.val := by
      simpa using (he (e.symm w).1 (e.symm w).2).1
    have hp' : e.symm w = (y, 1) :=
      Prod.ext (Subtype.ext (hb.symm.trans hp)) (Subsingleton.elim _ _)
    rw [← hp', e.apply_symm_apply]
  let s (x : M) := (only x).choose
  have hs (x : M) : π (s x) = x ∧ s x ∈ A := (only x).choose_spec.1
  refine ⟨s, continuous_iff_continuousAt.mpr ?_, fun x => (hs x).1⟩
  intro x
  obtain ⟨U,hU,hx,e,he⟩ := h x
  apply ContinuousOn.continuousAt _ (hU.mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun y : ↥U => s y.val)
  have eq : (fun y : ↥U => (e (y,1)).val) = fun y => s y.val := by
    funext y
    exact (only y.val).unique ⟨(he y 1).1,(e (y,1)).property.1⟩ (hs y.val)
  rw [← eq]
  exact continuous_subtype_val.comp (e.continuous.comp (continuous_id.prodMk continuous_const))

namespace BundleExample

abbrev H := Multiplicative ↥(AddSubgroup.zmultiples (1 : ℝ))
abbrev D := DihedralGroup 0
instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩
instance : Countable D := by
  let f : D → Bool × ℤ := fun x => match x with
    | .r i => (false, (show ℤ from i))
    | .sr i => (true, (show ℤ from i))
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b
    · exact congrArg DihedralGroup.r (congrArg Prod.snd h)
    · cases (show false = true from congrArg Prod.fst h)
    · cases (show true = false from congrArg Prod.fst h)
    · exact congrArg DihedralGroup.sr (congrArg Prod.snd h)
  exact hf.countable

abbrev G := H × D
abbrev P := ℝ × D
abbrev J := H × PUnit.{1}
abbrev Q := ℝ × PUnit.{1}
instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G := ChartedSpace.ofDiscreteTopology
instance : LieGroup (𝓡 0) ∞ G where
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology
  compatible := (IsManifold.of_discreteTopology (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) (M := G) ∞).compatible

abbrev act (L : Type) [Group L] (α : H →* L) : MulAction (H × L)ᵐᵒᵖ (ℝ × L) where
  smul g p := (p.1 + g.unop.1.toAdd.val, (α g.unop.1)⁻¹ * p.2 * g.unop.2)
  one_smul p := by change (p.1 + 0,(α 1)⁻¹ * p.2 * 1) = p; simp
  mul_smul a b p := by
    change (p.1 + (b.unop.1.toAdd.val + a.unop.1.toAdd.val),
      (α (b.unop.1 * a.unop.1))⁻¹ * p.2 * (b.unop.2 * a.unop.2)) =
      (p.1 + b.unop.1.toAdd.val + a.unop.1.toAdd.val,
      (α a.unop.1)⁻¹ * ((α b.unop.1)⁻¹ * p.2 * b.unop.2) * a.unop.2)
    simp only [add_assoc, map_mul, mul_inv_rev, mul_assoc]

abbrev AC := AddCircle (1 : ℝ)

lemma diff_mem {a b : ℝ} (h : (a : AC) = b) : b - a ∈ AddSubgroup.zmultiples (1 : ℝ) :=
  QuotientAddGroup.eq_iff_sub_mem.mp h.symm

lemma eq_of_diff {a b : ℝ} (h : b - a ∈ AddSubgroup.zmultiples (1 : ℝ)) : (a : AC) = b :=
  (QuotientAddGroup.eq_iff_sub_mem.mpr h).symm

lemma period (x : ℝ) (h : H) : ((x + h.toAdd.val : ℝ) : AC) = x := by
  apply (eq_of_diff (a := x) (b := x + h.toAdd.val) _).symm
  simpa using h.toAdd.property

lemma local_sections (φ : AC ≃ₜ Circle) (x : Circle) :
    ∃ U : Set Circle, IsOpen U ∧ x ∈ U ∧ ∃ t : ↥U → ℝ,
      Continuous t ∧ ∀ y, φ (t y : AC) = y.val := by
  let p : ℝ → Circle := fun z => φ (z : AC)
  have cover : IsLocalHomeomorph p := φ.isLocalHomeomorph.comp (AddCircle.isLocalHomeomorph_coe _)
  have onto : Function.Surjective p := φ.surjective.comp QuotientAddGroup.mk_surjective
  obtain ⟨a, ha⟩ := onto x
  obtain ⟨e, he, eq⟩ := cover a
  refine ⟨e.target, e.open_target, ?_, fun y => e.symm y.val, ?_, ?_⟩
  · rw [← ha, eq]; exact e.map_source he
  · exact e.continuousOn_symm.comp_continuous continuous_subtype_val (fun y => y.property)
  · intro y
    change p (e.symm y.val) = y.val
    rw [eq]; exact e.right_inv y.property

lemma product_principal (L : Type) [Group L] [TopologicalSpace L] [DiscreteTopology L]
    (α : H →* L) (φ : AC ≃ₜ Circle) :
    @IsPrincipal Circle (ℝ × L) (H × L) _ _ _ _ (act L α) (fun p => φ (p.1 : AC)) := by
  letI := act L α
  have instL : IsTopologicalGroup L := inferInstance
  let π : ℝ × L → Circle := fun p => φ (p.1 : AC)
  change IsPrincipal (G := H × L) π
  refine ⟨inferInstance, φ.continuous.comp ((AddCircle.isLocalHomeomorph_coe (1 : ℝ)).continuous.comp continuous_fst), ⟨?_⟩, ?_⟩
  · have c (f : (H × L)ᵐᵒᵖ → ℝ) : Continuous (fun v : (H × L)ᵐᵒᵖ × (ℝ × L) => f v.1) :=
      (continuous_of_discreteTopology : Continuous f).comp continuous_fst
    have d (f : (H × L)ᵐᵒᵖ → L) : Continuous (fun v : (H × L)ᵐᵒᵖ × (ℝ × L) => f v.1) :=
      (continuous_of_discreteTopology : Continuous f).comp continuous_fst
    exact ((continuous_fst.comp continuous_snd).add (c fun g => g.unop.1.toAdd.val)).prodMk
      (((d fun g => (α g.unop.1)⁻¹).mul (continuous_snd.comp continuous_snd)).mul (d fun g => g.unop.2))
  · intro x
    obtain ⟨U, hU, hx, t, ct, et⟩ := local_sections φ x
    let B := {p : ℝ × L // p ∈ (Set.univ : Set (ℝ × L)) ∧ π p ∈ U}
    let base : B → ↥U := fun p => ⟨π p.val,p.property.2⟩
    have cbase : Continuous base := (φ.continuous.comp ((AddCircle.isLocalHomeomorph_coe (1 : ℝ)).continuous.comp
      (continuous_fst.comp continuous_subtype_val))).subtype_mk _
    have hm (p : B) : p.val.1 - t (base p) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      diff_mem (φ.injective (et (base p)))
    let delta : B → H := fun p => Multiplicative.ofAdd ⟨_,hm p⟩
    let inv : B → ↥U × (H × L) := fun p => (base p, (delta p, α (delta p) * p.val.2))
    let fn : ↥U × (H × L) → B := fun w =>
      ⟨(t w.1 + w.2.1.toAdd.val,(α w.2.1)⁻¹ * w.2.2), Set.mem_univ _, by
        change φ ((t w.1 + w.2.1.toAdd.val : ℝ) : AC) ∈ U
        rw [period, et]; exact w.1.property⟩
    have hb (w : ↥U × (H × L)) : base (fn w) = w.1 := by
      apply Subtype.ext
      change φ ((t w.1 + w.2.1.toAdd.val : ℝ) : AC) = _
      rw [period, et]
    refine ⟨U,hU,hx,⟨⟨fn,inv,?_,?_⟩,?_,?_⟩,?_⟩
    · intro w
      have hd : delta (fn w) = w.2.1 := by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change t w.1 + w.2.1.toAdd.val - t (base (fn w)) = w.2.1.toAdd.val
        rw [hb]; ring
      apply Prod.ext (hb w)
      change (delta (fn w), α (delta (fn w)) * ((α w.2.1)⁻¹ * w.2.2)) = w.2
      rw [hd, mul_inv_cancel_left]
    · intro p
      apply Subtype.ext
      apply Prod.ext
      · change t (base p) + (p.val.1 - t (base p)) = p.val.1
        ring
      · change (α (delta p))⁻¹ * (α (delta p) * p.val.2) = p.val.2
        rw [inv_mul_cancel_left]
    · have ci : Continuous (fun h : H × L => h.1.toAdd.val) := continuous_of_discreteTopology
      have cj : Continuous (fun h : H × L => (α h.1)⁻¹ * h.2) := continuous_of_discreteTopology
      exact (((ct.comp continuous_fst).add (ci.comp continuous_snd)).prodMk
        (cj.comp continuous_snd)).subtype_mk _
    · have ci : Continuous delta :=
        (continuous_fst.comp continuous_subtype_val |>.sub (ct.comp cbase)).subtype_mk _
      have ca : Continuous (fun h : H => α h) := continuous_of_discreteTopology
      exact cbase.prodMk (ci.prodMk ((ca.comp ci).mul (continuous_snd.comp continuous_subtype_val)))
    · intro y k
      refine ⟨congrArg Subtype.val (hb (y,k)), ?_⟩
      change (t y + k.1.toAdd.val,(α k.1)⁻¹ * k.2) =
        (t y + 0 + k.1.toAdd.val, (α k.1)⁻¹ * ((α 1)⁻¹ * 1) * k.2)
      simp

lemma floor_cast (h : H) : (Int.floor h.toAdd.val : ℝ) = h.toAdd.val := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h.toAdd.property
  rw [← hn]
  simp

lemma floor_mul (a b : H) : Int.floor (a*b).toAdd.val = Int.floor a.toAdd.val + Int.floor b.toAdd.val := by
  apply (Int.cast_injective (α := ℝ))
  rw [Int.cast_add, floor_cast, floor_cast, floor_cast]
  rfl

instance : Countable H := by
  have hi : Function.Injective (fun h : H => Int.floor h.toAdd.val) := by
    intro a b hab
    change Int.floor a.toAdd.val = Int.floor b.toAdd.val at hab
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    rw [← floor_cast a, ← floor_cast b, hab]
  exact hi.countable

abbrev c : D := DihedralGroup.sr 0

lemma flip (i : ZMod 0) : c⁻¹ * DihedralGroup.r i * c = DihedralGroup.r (-i) := by
  change (DihedralGroup.sr (0 : ZMod 0))⁻¹ * DihedralGroup.r i * DihedralGroup.sr 0 = _
  rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, zero_add, zero_sub]

def graph (α : H →* D) (d : D) : J →* G where
  toFun h := (h.1, d⁻¹ * α h.1 * d)
  map_one' := by change (1, d⁻¹ * α 1 * d) = (1, 1); simp
  map_mul' a b := by
    change (a.1 * b.1, d⁻¹ * α (a.1*b.1) * d) =
      (a.1*b.1, (d⁻¹ * α a.1 * d) * (d⁻¹ * α b.1 * d))
    rw [map_mul]
    group

lemma graph_distinct_inter (α : H →* D)
    (ha : ∀ h, α h = DihedralGroup.r (show ZMod 0 from Int.floor h.toAdd.val)) :
    ∀ g ∈ (graph α 1).range ⊓ (graph α c).range, g = 1 := by
  intro g hg
  obtain ⟨⟨a, ea⟩, ⟨b, eb⟩⟩ := show g ∈ (graph α 1).range ∧ g ∈ (graph α c).range from hg
  have hab : a.1 = b.1 := congrArg (fun p : G => p.1) (ea.trans eb.symm)
  have h := congrArg (fun p : G => p.2) (ea.trans eb.symm)
  change (1:D)⁻¹ * α a.1 * 1 = c⁻¹ * α b.1 * c at h
  rw [← hab, inv_one, one_mul, mul_one] at h
  have he : Int.floor a.1.toAdd.val = -Int.floor a.1.toAdd.val := by
    let i : ZMod 0 := Int.floor a.1.toAdd.val
    have hh : DihedralGroup.r i = DihedralGroup.r (-i) :=
      (ha a.1).symm.trans (h.trans ((congrArg (fun k : D => c⁻¹ * k * c) (ha a.1)).trans (flip i)))
    exact DihedralGroup.r.inj hh
  have hz : Int.floor a.1.toAdd.val = 0 := by omega
  have az : a.1 = 1 := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change a.1.toAdd.val = 0
    rw [← floor_cast a.1, hz, Int.cast_zero]
  rw [← ea]
  change (a.1, (1:D)⁻¹ * α a.1 * 1) = (1,1)
  simp [az]

lemma distinct (α : H →* D)
    (hi : ∀ g ∈ (graph α 1).range ⊓ (graph α c).range, g = 1) :
    ¬ ∃ e : J ≃* J, ∀ h : J, graph α c (e h) = graph α 1 h := by
  rintro ⟨e,he⟩
  let u : H := Multiplicative.ofAdd ⟨1, by simp⟩
  let a : J := (u,1)
  have eq := hi (graph α 1 a) ⟨⟨a,rfl⟩,⟨e a,he a⟩⟩
  have hh : (1 : ℝ) = 0 := congrArg (fun x : G => x.1.toAdd.val) eq
  exact one_ne_zero hh

lemma no_section (φ : AC ≃ₜ Circle) (s : Circle → ℝ) (cs : Continuous s)
    (hs : ∀ x, φ (s x : AC) = x) : False := by
  let f : ℝ → ℝ := fun x => s (φ (x : AC)) - x
  have cf : Continuous f := (cs.comp (φ.continuous.comp (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).continuous)).sub continuous_id
  have hf (x : ℝ) : f x ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    diff_mem ((φ.injective (hs (φ (x : AC)))).symm)
  let d : ℝ → ↥(AddSubgroup.zmultiples (1 : ℝ)) := fun x => ⟨f x, hf x⟩
  have cd : Continuous d := cf.subtype_mk _
  have same : d 0 = d 1 := by
    have hr := isPreconnected_univ.image d cd.continuousOn
    exact hr.subsingleton ⟨0, Set.mem_univ _, rfl⟩ ⟨1, Set.mem_univ _, rfl⟩
  have eq : ((0 : ℝ) : AC) = (1 : ℝ) := eq_of_diff (by simp)
  have he := congrArg Subtype.val same
  change s (φ ((0 : ℝ) : AC)) - 0 = s (φ ((1 : ℝ) : AC)) - 1 at he
  rw [eq] at he
  linarith

lemma counterexample : ¬ ForReductionPairs (fun π K₁ K₂ _ _ =>
    ∃ A, HasPrincipalCharts (K₁ ⊓ K₂).subtype π A) := by
  intro h
  let α : H →* D := {
    toFun := fun h => DihedralGroup.r (show ZMod 0 from Int.floor h.toAdd.val)
    map_one' := by
      have hz : (show ZMod 0 from Int.floor (0 : ℝ)) = (0 : ZMod 0) := Int.floor_zero
      exact (congrArg DihedralGroup.r hz).trans DihedralGroup.r_zero
    map_mul' := fun a b => by
      rw [DihedralGroup.r_mul_r]
      exact congrArg (DihedralGroup.r (n := 0)) (floor_mul a b) }
  let φ := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  let π : P → Circle := fun p => φ (p.1 : AC)
  let q : Q → Circle := fun p => φ (p.1 : AC)
  let f (d : D) : Q → P := fun p => (p.1,d)
  let β : H →* PUnit.{1} := 1
  letI := act D α
  letI := act PUnit.{1} β
  have hr (d : D) : IsReductionAlong π (graph α d) q (f d) := by
    refine ⟨product_principal PUnit.{1} β φ, continuous_of_discreteTopology,
      continuous_fst.prodMk continuous_const, fun _ => rfl, ?_⟩
    intro z a
    change (z.1 + a.1.toAdd.val,d) =
      (z.1 + a.1.toAdd.val, (α a.1)⁻¹ * d * (d⁻¹ * α a.1 * d))
    group
  have hi := graph_distinct_inter α (fun _ => rfl)
  obtain ⟨A,hA⟩ := h 1 0 Circle G P J J Q Q π (graph α 1) (graph α c) q q (f 1) (f c)
    (product_principal D α φ) (hr 1) (hr c) (by
      rintro ⟨e,_,_,_,he,_,_⟩
      exact distinct α hi ⟨e,he⟩)
  haveI : Subsingleton ↥((graph α 1).range ⊓ (graph α c).range) :=
    ⟨fun a b => Subtype.ext ((hi a.val a.property).trans (hi b.val b.property).symm)⟩
  obtain ⟨s,cs,hs⟩ := singleton_section hA
  exact no_section φ (fun x => (s x).1) (continuous_fst.comp cs) hs

end BundleExample
end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_255593.main := by
  constructor
  · intro m g M G P H₁ H₂ Q₁ Q₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π ρ₁ ρ₂ q₁ q₂ f₁ f₂ hp h₁ h₂ hd
    constructor
    · apply section_charts hp
      · exact fun h k => ⟨range_stable h₁ h.1 k.property.1,range_stable h₂ h.2 k.property.2⟩
      · intro p p' h h' hπ
        obtain ⟨a,ha,ea⟩ := range_fiber h₁ h.1 h'.1 hπ
        obtain ⟨b,hb,eb⟩ := range_fiber h₂ h.2 h'.2 hπ
        obtain ⟨V,_,hx,e,he⟩ := hp.2.2.2 (π p)
        let w : {z : P // z ∈ (Set.univ : Set P) ∧ π z ∈ V} := ⟨p, Set.mem_univ _, hx⟩
        let w' : {z : P // z ∈ (Set.univ : Set P) ∧ π z ∈ V} := ⟨p', Set.mem_univ _, hπ ▸ hx⟩
        have ee := (chart_fiber he w w' hπ a).1 ea
        have ee' := (chart_fiber he w w' hπ b).1 eb
        have eq : a = b := mul_left_cancel (ee.trans ee'.symm)
        subst b
        exact ⟨⟨a,ha,hb⟩,ea⟩
    · intro hh x
      obtain ⟨U,hU,hx,e,he⟩ := hh x
      exact ⟨U,hU,hx, fun y => (e (y,1)).val,
        continuous_subtype_val.comp (e.continuous.comp (continuous_id.prodMk continuous_const)),
        fun y => ⟨(he y 1).1,(e (y,1)).property.1⟩⟩
  · exact BundleExample.counterexample