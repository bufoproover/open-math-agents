import OMAStatements.S_mo_443476

namespace Counter443
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite HomologicalComplex
universe u v w

lemma transport {A B C D : Type*} (e : A ≃ B) (d : C ≃ D) (f : A → C) (g : B → D)
    (h : ∀ x, d (f x) = g (e x)) : Function.Bijective f ↔ Function.Bijective g := by
  have he : g = d ∘ f ∘ e.symm := by funext x; simp [Function.comp_def, h]
  constructor
  · intro hf
    rw [he]
    exact d.bijective.comp (hf.comp e.symm.bijective)
  · intro hg
    have hf : f = d.symm ∘ g ∘ e := by funext x; simp [Function.comp_def, ← h]
    rw [hf]
    exact d.symm.bijective.comp (hg.comp e.bijective)

section
variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
noncomputable abbrev ss (j : ℤ) := HomologicalComplex.single C (ComplexShape.up ℤ) j
noncomputable abbrev ds (j : ℤ) : C ⥤ DerivedCategory C := ss j ⋙ DerivedCategory.Q

lemma shiftAndTriangle (S : ShortComplex C) (hS : S.ShortExact) (X : DerivedCategory C) :
    (∀ t : ℤ, Subsingleton ((ds 0).obj S.X₃ ⟶ X⟦t⟧)) ↔
    ∀ t : ℤ, Function.Bijective (fun f : (ds 0).obj S.X₂ ⟶ X⟦t⟧ => (ds 0).map S.f ≫ f) := by
  let T := hS.singleTriangle
  let F := preadditiveYoneda.obj X
  let T' := (triangleOpEquivalence _).functor.obj (Opposite.op T)
  have ht : T' ∈ distTriang _ := op_distinguished T hS.singleTriangle_distinguished
  have h1 := F.mem_homologicalKernel_trW_iff T'.rotate.mor₁
  rw [F.homologicalKernel.trW_iff_of_distinguished T'.rotate (rot_of_distTriang T' ht)] at h1
  let Z := Opposite.op ((ds 0).obj S.X₃)
  change F.homologicalKernel (Z⟦(1 : ℤ)⟧) ↔ _ at h1
  rw [F.homologicalKernel.prop_shift_iff_of_isStableUnderShift Z (1 : ℤ), F.mem_homologicalKernel_iff] at h1
  refine (forall_congr' fun t => ?_).trans (h1.trans (forall_congr' fun t => ?_))
  · let G := (F.shift t).obj Z
    change Subsingleton G ↔ IsZero G
    exact ⟨fun h => (IsZero.iff_id_eq_zero G).mpr (AddCommGrpCat.ext fun _ => h.elim _ _),
      fun hz => ⟨fun x y => (ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero G).mp hz) x).trans
        (ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero G).mp hz) y).symm⟩⟩
  · let a := (F.shift t).map T'.rotate.mor₁
    change IsIso a ↔ Function.Bijective (a : _ → _)
    constructor
    · intro ha
      exact ((CategoryTheory.forget AddCommGrpCat).mapIso (asIso a)).toEquiv.bijective
    · intro ha
      let e := AddEquiv.ofBijective a.hom ha
      exact ⟨⟨AddCommGrpCat.ofHom e.symm.toAddMonoidHom,
        AddCommGrpCat.ext (fun x => e.symm_apply_apply x), AddCommGrpCat.ext (fun x => e.apply_symm_apply x)⟩⟩

noncomputable def shi (P : C) (t : ℤ) : ((ds t).obj P)⟦t⟧ ≅ (ds 0).obj P :=
  ((DerivedCategory.singleFunctors C).shiftIso t 0 t (add_zero t)).app P
noncomputable def she (P : C) (Z : DerivedCategory C) (t : ℤ) :
    ((ds t).obj P ⟶ Z) ≃ ((ds 0).obj P ⟶ Z⟦t⟧) :=
  (Equiv.ofBijective (shiftFunctor (DerivedCategory C) t).map
    ⟨(shiftFunctor (DerivedCategory C) t).map_injective,
      (shiftFunctor (DerivedCategory C) t).map_surjective⟩).trans
    (Iso.homCongr (shi P t) (Iso.refl _))
lemma she_natural {P Q : C} (f : P ⟶ Q) (Z : DerivedCategory C) (t : ℤ) (g : (ds t).obj Q ⟶ Z) :
    she P Z t ((ds t).map f ≫ g) = (ds 0).map f ≫ she Q Z t g := by
  have hn := ((DerivedCategory.singleFunctors C).shiftIso t 0 t (add_zero t)).inv.naturality f
  change (ds 0).map f ≫ (shi Q t).inv = (shi P t).inv ≫ (shiftFunctor (DerivedCategory C) t).map ((ds t).map f) at hn
  change (shi P t).inv ≫ (shiftFunctor (DerivedCategory C) t).map ((ds t).map f ≫ g) ≫ 𝟙 _ =
    (ds 0).map f ≫ (shi Q t).inv ≫ (shiftFunctor (DerivedCategory C) t).map g ≫ 𝟙 _
  rw [Functor.map_comp]
  simp only [Category.comp_id]
  rw [← Category.assoc (shi P t).inv, ← hn, Category.assoc]

lemma sproj (P : C) [Projective P] (j : ℤ) : CochainComplex.IsKProjective ((ss j).obj P) := by
  let h : ∀ n, Projective (((ss j).obj P).X n) := fun n => by
    by_cases hn : n = j
    · subst n
      simpa using (inferInstance : Projective P)
    · exact Projective.of_iso (isZero_single_obj_X _ _ _ _ hn).isoZero.symm inferInstance
  let hl : CochainComplex.IsStrictlyLE ((ss j).obj P) j := by
    constructor
    intro i hi
    apply isZero_single_obj_X
    intro h
    subst i
    apply hi 0
    change j - (0 : ℤ) = j
    simp
  exact CochainComplex.isKProjective_of_projective _ j
lemma sqsurj (P : C) [Projective P] (j : ℤ) (K : CochainComplex C ℤ) :
    Function.Surjective (DerivedCategory.Q.map : ((ss j).obj P ⟶ K) → _) := by
  let hp := sproj P j
  intro g
  let e := DerivedCategory.quotientCompQhIso C
  obtain ⟨f, hf⟩ := (CochainComplex.IsKProjective.Qh_map_bijective ((ss j).obj P)
    ((HomotopyCategory.quotient C _).obj K)).2 (e.hom.app _ ≫ g ≫ e.inv.app _)
  obtain ⟨l, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective f
  refine ⟨l, ?_⟩
  rw [← cancel_epi (e.hom.app ((ss j).obj P))]
  change _ ≫ DerivedCategory.Q.map l = _
  rw [← DerivedCategory.quotientCompQhIso_hom_naturality, hf]
  change (_ ≫ g ≫ (e.app K).inv) ≫ (e.app K).hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

noncomputable def di (j : ℤ) (K : CochainComplex C ℤ) :
    (DerivedCategory.homologyFunctor C j).obj (DerivedCategory.Q.obj K) ≅ K.homology j :=
  (DerivedCategory.homologyFunctorFactors C j).app K
lemma di_natural (j : ℤ) {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (DerivedCategory.homologyFunctor C j).map (DerivedCategory.Q.map f) ≫ (di j L).hom =
    (di j K).hom ≫ homologyMap f j := (DerivedCategory.homologyFunctorFactors C j).hom.naturality f
noncomputable def hmap {P : C} {j : ℤ} {K : CochainComplex C ℤ}
    (f : (ds j).obj P ⟶ DerivedCategory.Q.obj K) : P ⟶ K.homology j :=
  (singleObjHomologySelfIso _ j P).inv ≫ (di j ((ss j).obj P)).inv ≫
    (DerivedCategory.homologyFunctor C j).map f ≫ (di j K).hom
lemma hmap_chain {P : C} (j : ℤ) (K : CochainComplex C ℤ) (g : (ss j).obj P ⟶ K) :
    hmap (j := j) (DerivedCategory.Q.map g) =
    (singleObjCyclesSelfIso _ j P).inv ≫ cyclesMap g j ≫ K.homologyπ j := by
  unfold hmap
  rw [di_natural]
  simp only [Iso.inv_hom_id_assoc]
  simp [← homologyπ_naturality]
lemma hmap_add {P : C} {j : ℤ} {K : CochainComplex C ℤ}
    (f g : (ds j).obj P ⟶ DerivedCategory.Q.obj K) : hmap (f - g) = hmap f - hmap g := by
  let F := DerivedCategory.homologyFunctor C j
  have hf : F.map (f-g) = F.map f - F.map g := F.map_sub
  unfold hmap
  change _ ≫ _ ≫ F.map (f - g) ≫ _ = _
  rw [hf]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub]
  rfl
lemma hmap_naturality {P P' : C} {j : ℤ} {K : CochainComplex C ℤ} [Projective P']
    (f : P ⟶ P') (g : (ds j).obj P' ⟶ DerivedCategory.Q.obj K) :
    hmap ((ds j).map f ≫ g) = f ≫ hmap g := by
  obtain ⟨l, rfl⟩ := sqsurj P' j K g
  change hmap (j := j) (DerivedCategory.Q.map ((ss j).map f) ≫ DerivedCategory.Q.map l) = _
  rw [← Functor.map_comp, hmap_chain, hmap_chain, cyclesMap_comp]
  simp
lemma hmap_bij (P : C) [Projective P] (j : ℤ) (K : CochainComplex C ℤ) :
    Function.Bijective (hmap (P := P) (j := j) (K := K)) := by
  have hz : ∀ (f : (ds j).obj P ⟶ DerivedCategory.Q.obj K), hmap f = 0 → f = 0 := by
    intro f hf
    obtain ⟨g, rfl⟩ := sqsurj P j K f
    rw [hmap_chain] at hf
    let i := (ComplexShape.up ℤ).prev j
    let z := (singleObjCyclesSelfIso _ j P).inv ≫ cyclesMap g j
    obtain ⟨B, b, hb, v, hv⟩ := (K.comp_homologyπ_eq_zero_iff_up_to_refinements i j rfl z).mp
      (by simpa only [z, Category.assoc] using hf)
    let w := Projective.factorThru (𝟙 P) b ≫ v
    have hw : z = w ≫ K.toCycles i j := by
      simpa [w, ← Category.assoc] using congrArg (fun t => Projective.factorThru (𝟙 P) b ≫ t) hv
    let S := (ss j).obj P
    let H : ∀ m n, S.X m ⟶ K.X n := fun m n => if hm : m = j then
      if hn : i = n then (singleObjXIsoOfEq _ j P m hm).hom ≫ w ≫ eqToHom (congrArg K.X hn) else 0 else 0
    have hH : Homotopy g 0 := by
      refine { hom := H, zero := ?_, comm := ?_ }
      · intro m n hmn
        dsimp [H]
        split_ifs with hm hn
        · subst m n
          exfalso
          exact hmn (by change i + 1 = j; simp [i])
        all_goals rfl
      · intro m
        by_cases hm : m = j
        · subst m
          have ww := congrArg (fun t => (singleObjXSelf (ComplexShape.up ℤ) j P).hom ≫ t ≫ K.iCycles j) hw
          have ww' : g.f j = (singleObjXSelf _ j P).hom ≫ w ≫ K.d i j := by
            simpa only [z, Category.assoc, cyclesMap_i, toCycles_i,
              singleObjCyclesSelfIso_inv_iCycles_assoc, Iso.hom_inv_id_assoc,
              Iso.inv_hom_id_assoc] using ww
          simpa [H, S, dNext, prevD, toPrev, dTo, i, singleObjXSelf] using ww'
        · apply (isZero_single_obj_X _ _ _ _ hm).eq_of_src
    have he := HomotopyCategory.eq_of_homotopy g 0 hH
    rw [← cancel_epi ((DerivedCategory.quotientCompQhIso C).hom.app ((ss j).obj P)),
        ← DerivedCategory.quotientCompQhIso_hom_naturality, he]
    simp only [Functor.map_zero, zero_comp, comp_zero]
  constructor
  · intro f g hfg
    exact sub_eq_zero.mp (hz (f - g) (by rw [hmap_add, hfg, sub_self]))
  · intro f
    let v := Projective.factorThru f (K.homologyπ j)
    let g := mkHomFromSingle (v ≫ K.iCycles j) (fun n hn => by simp)
    refine ⟨DerivedCategory.Q.map g, ?_⟩
    rw [hmap_chain]
    have hv : (singleObjCyclesSelfIso _ j P).inv ≫ cyclesMap g j = v := by
      rw [← cancel_mono (K.iCycles j), Category.assoc, cyclesMap_i, mkHomFromSingle_f,
        singleObjCyclesSelfIso_inv_iCycles_assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hv]
    exact Projective.factorThru_comp _ _

lemma hom_criterion (S : ShortComplex C) (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂]
    (K : CochainComplex C ℤ) :
    (∀ t : ℤ, Subsingleton ((ds 0).obj S.X₃ ⟶ (DerivedCategory.Q.obj K)⟦t⟧)) ↔
    ∀ t : ℤ, Function.Bijective (fun f : S.X₂ ⟶ K.homology t => S.f ≫ f) := by
  refine (shiftAndTriangle S hS _).trans (forall_congr' fun t => ?_)
  let F := fun f : (ds t).obj S.X₂ ⟶ DerivedCategory.Q.obj K => (ds t).map S.f ≫ f
  exact (transport (she S.X₂ _ t) (she S.X₁ _ t) F _ (she_natural S.f _ t)).symm.trans
    (transport (Equiv.ofBijective hmap (hmap_bij S.X₂ t K))
      (Equiv.ofBijective hmap (hmap_bij S.X₁ t K)) F _ (hmap_naturality S.f))
end

section
variable {R0 : Type} [Ring R0]
abbrev R := ULift.{v} R0
noncomputable def fixed (d : R0) : Submodule R0 R0 where
  carrier := {x | x * d = x}
  zero_mem' := zero_mul d
  add_mem' {a b} ha hb := by change (a+b)*d = a+b; rw [add_mul, ha, hb]
  smul_mem' c x hx := by change (c*x)*d = c*x; rw [mul_assoc, hx]
noncomputable instance (d : R0) : Module (R.{v} (R0 := R0)) (ULift.{w} (fixed d)) :=
  Module.compHom _ ULift.ringEquiv.toRingHom
noncomputable abbrev P (d : R0) : ModuleCat.{w} (R.{v} (R0 := R0)) := ModuleCat.of _ (ULift.{w} (fixed d))
noncomputable def pt (d : R0) (hd : d*d = d) : ULift.{w} (fixed d) := ULift.up (⟨d, hd⟩ : fixed d)
lemma pt_gen (d : R0) (hd : d*d=d) (p : P.{v,w} d) : (ULift.up p.down.val : R.{v}) • pt d hd = p := by
  apply ULift.ext
  apply Subtype.ext
  exact p.down.property
abbrev fixM (d : R0) (M : ModuleCat.{w} (R.{v} (R0 := R0))) := {x : M // (ULift.up d : R.{v}) • x = x}
noncomputable def feval (d : R0) (hd : d*d=d) (M : ModuleCat.{w} (R.{v} (R0 := R0))) :
    (P d ⟶ M) ≃ fixM d M where
  toFun g := ⟨g (pt d hd), by
    change (ULift.up d : R.{v}) • g.hom (pt d hd) = g.hom (pt d hd)
    rw [← g.hom.map_smul]
    exact congrArg g.hom (pt_gen.{v,w} d hd (pt d hd))⟩
  invFun x := ModuleCat.ofHom
    { toFun := fun p : P.{v,w} d => (ULift.up p.down.val : R.{v}) • x.val
      map_add' := fun p q => add_smul (ULift.up p.down.val : R.{v}) (ULift.up q.down.val) x.val
      map_smul' := fun r p => mul_smul r (ULift.up p.down.val : R.{v}) x.val }
  left_inv g := by
    ext p
    change (ULift.up p.down.val : R.{v}) • g.hom (pt d hd) = g.hom p
    rw [← g.hom.map_smul]
    exact congrArg g.hom (pt_gen.{v,w} d hd p)
  right_inv x := Subtype.ext x.property
lemma p_proj (d : R0) (hd : d*d=d) : Projective (P.{v,w} d) := by
  constructor
  intro M L φ g hg
  let x := feval d hd L φ
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective g).mp hg x.val
  let z : fixM d M := ⟨(ULift.up d : R.{v}) • y, by
    rw [← mul_smul]
    exact congrArg (fun a : R0 => (ULift.up a : R.{v}) • y) hd⟩
  refine ⟨(feval d hd M).symm z, (feval d hd L).injective ?_⟩
  apply Subtype.ext
  change g.hom (((feval d hd M).symm z) (pt d hd)) = x.val
  have hh : ((feval d hd M).symm z) (pt d hd) = z.val := congrArg Subtype.val ((feval d hd M).apply_symm_apply z)
  rw [hh]
  change g.hom ((ULift.up d : R.{v}) • y) = x.val
  rw [g.hom.map_smul]
  exact (congrArg ((ULift.up d : R.{v}) • ·) hy).trans x.property

noncomputable def rmul {d e : R0} (c : R0) (hc : c * e = c) : P.{v,w} d ⟶ P.{v,w} e := ModuleCat.ofHom
  { toFun := fun x => ULift.up ⟨x.down.val * c, by change (x.down.val*c)*e = _; rw [mul_assoc, hc]⟩
    map_add' := fun x y => ULift.ext _ _ (Subtype.ext (add_mul x.down.val y.down.val c))
    map_smul' := fun r x => ULift.ext _ _ (Subtype.ext (mul_assoc r.down x.down.val c)) }
noncomputable abbrev MP (U V : ModuleCat.{w} (R.{v} (R0 := R0))) : ModuleCat.{w} (R.{v} (R0 := R0)) :=
  ModuleCat.of _ (U × V)
noncomputable def epair (U V M : ModuleCat.{w} (R.{v} (R0 := R0))) :
    (MP U V ⟶ M) ≃ ((U ⟶ M) × (V ⟶ M)) where
  toFun g := (ModuleCat.ofHom (g.hom.comp (LinearMap.inl _ _ _)),
    ModuleCat.ofHom (g.hom.comp (LinearMap.inr _ _ _)))
  invFun p := ModuleCat.ofHom (p.1.hom.coprod p.2.hom)
  left_inv g := by
    apply ConcreteCategory.hom_ext
    intro p
    change g.hom (p.1, 0) + g.hom (0, p.2) = g.hom p
    rw [← g.hom.map_add]
    simp
  right_inv p := by
    apply Prod.ext
    · ext x
      change p.1.hom x + p.2.hom 0 = _
      simp
    · ext x
      change p.1.hom 0 + p.2.hom x = _
      simp
lemma mp_projective (U V : ModuleCat.{w} (R.{v} (R0 := R0))) [Projective U] [Projective V] :
    Projective (MP U V) := by
  constructor
  intro M L f g hg
  let p := epair U V L f
  let x := Projective.factorThru p.1 g
  let y := Projective.factorThru p.2 g
  refine ⟨(epair U V M).symm (x,y), ?_⟩
  apply (epair U V L).injective
  have he : ∀ d : MP U V ⟶ M, epair U V L (d ≫ g) =
      ((epair U V M d).1 ≫ g, (epair U V M d).2 ≫ g) := fun _ => rfl
  rw [he, Equiv.apply_symm_apply]
  exact Prod.ext (Projective.factorThru_comp _ _) (Projective.factorThru_comp _ _)

variable {e f a b c : R0}
noncomputable def mat (ha : a*e=a) (hb : b*e=b) (hc : c*e=c) :
    MP (P.{v,w} f) (MP (P.{v,w} f) (P.{v,w} f)) ⟶ MP (P.{v,w} e) (P.{v,w} e) :=
  ModuleCat.ofHom (((rmul (d := f) a ha).hom.comp (LinearMap.fst _ _ _)).prod
    (((rmul (d := f) b hb).hom.coprod (rmul (d := f) c hc).hom).comp (LinearMap.snd _ _ _)))
noncomputable def act (M : ModuleCat.{w} (R.{v} (R0 := R0))) (d : R0)
    (hd : f*d=d) : fixM e M → fixM f M := fun x =>
  ⟨(ULift.up d : R.{v}) • x.val, by
    rw [← mul_smul]
    exact congrArg (fun z : R0 => (ULift.up z : R.{v}) • x.val) hd⟩
noncomputable def joint (M : ModuleCat.{w} (R.{v} (R0 := R0))) (hb : f*b=b) (hc : f*c=c) :
    fixM e M → (fixM f M × fixM f M) := fun x => (act M b hb x, act M c hc x)
noncomputable def ep2 (he : e*e=e) (M : ModuleCat.{w} (R.{v} (R0 := R0))) :
    (MP (P e) (P e) ⟶ M) ≃ (fixM e M × fixM e M) :=
  (epair _ _ _).trans (Equiv.prodCongr (feval e he M) (feval e he M))
noncomputable def ep3 (hf : f*f=f) (M : ModuleCat.{w} (R.{v} (R0 := R0))) :
    (MP (P f) (MP (P f) (P f)) ⟶ M) ≃ (fixM f M × (fixM f M × fixM f M)) :=
  (epair _ _ _).trans (Equiv.prodCongr (feval f hf M) (ep2 hf M))
lemma rmul_pt (he : e*e=e) (hf : f*f=f) (ha : a*e=a) (ha' : f*a=a) :
    (rmul.{v,w} a ha) (pt f hf) = (ULift.up a : R.{v}) • pt e he := by
  apply ULift.ext
  apply Subtype.ext
  change f*a = a*e
  rw [ha, ha']
lemma act_match (he : e*e=e) (hf : f*f=f)
    (ha : a*e=a) (hb : b*e=b) (hc : c*e=c)
    (ha' : f*a=a) (hb' : f*b=b) (hc' : f*c=c)
    (M : ModuleCat.{w} (R.{v} (R0 := R0))) (g : MP (P e) (P e) ⟶ M) :
    ep3 hf M (mat ha hb hc ≫ g) =
      Prod.map (act (e := e) M a ha') (joint (e := e) M hb' hc') (ep2 he M g) := by
  have h0 (d : R0) (hd : d*e=d) (hd' : f*d=d) := rmul_pt.{v,w} he hf hd hd'
  apply Prod.ext
  · apply Subtype.ext
    change g.hom (rmul.{v,w} a ha (pt f hf), rmul.{v,w} b hb 0 + rmul.{v,w} c hc 0) =
      (ULift.up a : R.{v}) • g.hom (pt e he, 0)
    simp only [map_zero, zero_add]
    rw [← g.hom.map_smul]
    apply congrArg g.hom
    exact Prod.ext (h0 a ha ha') (smul_zero _).symm
  · apply Prod.ext
    · apply Subtype.ext
      change g.hom (rmul.{v,w} a ha 0, rmul.{v,w} b hb (pt f hf) + rmul.{v,w} c hc 0) =
        (ULift.up b : R.{v}) • g.hom (0, pt e he)
      simp only [map_zero, add_zero]
      rw [← g.hom.map_smul]
      apply congrArg g.hom
      exact Prod.ext (smul_zero _).symm (h0 b hb hb')
    · apply Subtype.ext
      change g.hom (rmul.{v,w} a ha 0, rmul.{v,w} b hb 0 + rmul.{v,w} c hc (pt f hf)) =
        (ULift.up c : R.{v}) • g.hom (0, pt e he)
      simp only [map_zero, zero_add]
      rw [← g.hom.map_smul]
      apply congrArg g.hom
      exact Prod.ext (smul_zero _).symm (h0 c hc hc')

lemma dimension (he : e*e=e) (hf : f*f=f) (hef : e+f=1)
    (M : ModuleCat.{w} (R.{v} (R0 := R0))) [Finite M] (a : fixM e M → fixM f M)
    (b : fixM e M → fixM f M × fixM f M) (h : Function.Bijective (Prod.map a b)) : IsZero M := by
  classical
  let x0 : fixM e M := ⟨0, smul_zero _⟩
  let y0 : fixM f M := ⟨0, smul_zero _⟩
  have h1 : Function.Bijective a := ⟨fun x y hxy => congrArg Prod.fst (h.1 (show
    Prod.map a b (x,x0) = Prod.map a b (y,x0) from Prod.ext hxy rfl)), fun y => by
      obtain ⟨x, hx⟩ := h.2 (y,(y0,y0))
      exact ⟨x.1, congrArg Prod.fst hx⟩⟩
  have h2 : Function.Bijective b := ⟨fun x y hxy => congrArg Prod.snd (h.1 (show
    Prod.map a b (x0,x) = Prod.map a b (x0,y) from Prod.ext rfl hxy)), fun y => by
      obtain ⟨x, hx⟩ := h.2 (y0,y)
      exact ⟨x.2, congrArg Prod.snd hx⟩⟩
  letI := Fintype.ofFinite (fixM e M)
  letI := Fintype.ofFinite (fixM f M)
  have h3 := Fintype.card_congr (Equiv.ofBijective a h1)
  have h4 := Fintype.card_congr (Equiv.ofBijective b h2)
  rw [Fintype.card_prod, h3] at h4
  have hn : Fintype.card (fixM f M) ≤ 1 := by
    by_contra! hn
    have hm := Nat.mul_le_mul_right (Fintype.card (fixM f M)) (show 2 ≤ Fintype.card (fixM f M) by omega)
    omega
  have hs := (Fintype.card_le_one_iff_subsingleton).mp hn
  have ht := (Fintype.card_le_one_iff_subsingleton).mp (h3.trans_le hn)
  apply (IsZero.iff_id_eq_zero M).mpr
  apply ConcreteCategory.hom_ext
  intro x
  have hx (d : R0) (hd : d*d=d) : (ULift.up d : R.{v}) • ((ULift.up d : R.{v}) • x) = (ULift.up d : R.{v}) • x := by
    rw [← mul_smul]
    exact congrArg (fun t : R0 => (ULift.up t : R.{v}) • x) hd
  have hxe : (ULift.up e : R.{v}) • x = 0 := congrArg Subtype.val (ht.elim (⟨_, hx e he⟩ : fixM e M) x0)
  have hxf : (ULift.up f : R.{v}) • x = 0 := congrArg Subtype.val (hs.elim (⟨_, hx f hf⟩ : fixM f M) y0)
  change x = 0
  have hsum : (ULift.up e : R.{v}) + (ULift.up f : R.{v}) = 1 := congrArg ULift.up hef
  calc
    x = ((ULift.up e : R.{v}) + (ULift.up f : R.{v})) • x := by rw [hsum, one_smul]
    _ = 0 := by rw [add_smul, hxe, hxf, zero_add]
end

section
variable {A : Type v} [Ring A] [Finite A]
lemma finis (S : ShortComplex (ModuleCat.{w} A)) (hs : S.ShortExact) (M : ModuleCat.{w} A)
    (hM : ¬ IsZero M) [Finite S.X₂] [Projective S.X₁] [Projective S.X₂]
    (ha : ∀ M' : ModuleCat.{w} A, Finite M' →
      Function.Bijective (fun g : S.X₂ ⟶ M' => S.f ≫ g) → IsZero M')
    (hb : Function.Bijective (fun g : S.X₂ ⟶ M => S.f ≫ g)) :
    ∃ (N : ModuleCat.{w} A), Module.Finite A ↥N ∧
      (∀ X : CochainComplex (ModuleCat.{w} A) ℤ, (∀ i : ℤ, Module.Finite A ↥(X.X i)) →
        OMA.S_mo_443476.homVanishes N X → ∀ i : ℤ, IsZero (X.homology i)) ∧
      ∃ Y : CochainComplex (ModuleCat.{w} A) ℤ, OMA.S_mo_443476.homVanishes N Y ∧ ¬ IsZero (Y.homology 0) := by
  let hc (X : CochainComplex (ModuleCat.{w} A) ℤ) :
      OMA.S_mo_443476.homVanishes S.X₃ X ↔ ∀ i : ℤ,
        Function.Bijective (fun g : S.X₂ ⟶ X.homology i => S.f ≫ g) := by
    letI := HasDerivedCategory.standard (ModuleCat.{w} A)
    exact hom_criterion S hs X
  have hg := hs.epi_g
  have hfin : Module.Finite A S.X₃ := by
    have hfin : Finite S.X₃ := Finite.of_surjective _ ((ModuleCat.epi_iff_surjective S.g).mp hg)
    exact Module.Finite.of_finite
  refine ⟨S.X₃, hfin, ?_, ?_⟩
  · intro X hx hvan i
    have hf : Module.Finite A (X.X i) := hx i
    have hl : Finite (X.X i : ModuleCat.{w} A) := Module.finite_of_finite A
    have hl' : Finite (X.cycles i : ModuleCat.{w} A) := Finite.of_injective _ ((ModuleCat.mono_iff_injective (X.iCycles i)).mp inferInstance)
    have hl'' : Finite (X.homology i : ModuleCat.{w} A) := Finite.of_surjective _ ((ModuleCat.epi_iff_surjective (X.homologyπ i)).mp inferInstance)
    exact ha _ hl'' ((hc X).mp hvan i)
  · let Y := (HomologicalComplex.single (ModuleCat.{w} A) (ComplexShape.up ℤ) 0).obj M
    let iso := singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M
    refine ⟨Y, (hc Y).mpr ?_, fun hz => hM (hz.of_iso iso.symm)⟩
    intro i
    by_cases hi : i = 0
    · subst i
      constructor
      · intro g g' hg
        apply (cancel_mono iso.hom).mp
        apply hb.1
        simpa only [← Category.assoc] using congrArg (fun t => t ≫ iso.hom) hg
      · intro g
        obtain ⟨q, hq⟩ := hb.2 (g ≫ iso.hom)
        change S.f ≫ q = g ≫ iso.hom at hq
        refine ⟨q ≫ iso.inv, ?_⟩
        change S.f ≫ (q ≫ iso.inv) = g
        rw [← Category.assoc, hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · have hz : IsZero (Y.homology i) := isZero_single_obj_homology _ _ _ _ hi
      exact ⟨fun _ _ _ => hz.eq_of_tgt _ _, fun g => ⟨0, hz.eq_of_tgt _ _⟩⟩
end

abbrev B := ZMod 2
abbrev U := ℕ → B
abbrev V := U × U
abbrev E := Module.End B V
noncomputable def splitL : U →ₗ[B] U × U where
  toFun x := (fun n => x (2*n), fun n => x (2*n+1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma split_bij : Function.Bijective splitL := by
  let inv : U × U → U := fun p n => if n % 2 = 0 then p.1 (n/2) else p.2 (n/2)
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨inv, ?_, ?_⟩
  · intro x
    funext n
    change (if n % 2 = 0 then x (2*(n/2)) else x (2*(n/2)+1)) = x n
    split <;> congr 1 <;> omega
  · intro p
    apply Prod.ext <;> funext n
    · change inv p (2*n) = p.1 n
      have h' : (2*n)/2 = n := by omega
      simp [inv, h']
    · change inv p (2*n+1) = p.2 n
      have h' : (2*n+1)/2 = n := by omega
      simp [inv, h']
noncomputable def e0 : E := (LinearMap.inl B U U).comp (LinearMap.fst B U U)
noncomputable def f0 : E := (LinearMap.inr B U U).comp (LinearMap.snd B U U)
noncomputable def arrow (g : U →ₗ[B] U) : E :=
  (LinearMap.inr B U U).comp (g.comp (LinearMap.fst B U U))
noncomputable def gen (i : Fin 5) : E :=
  ![e0, f0, arrow LinearMap.id, arrow ((LinearMap.fst B U U).comp splitL), arrow ((LinearMap.snd B U U).comp splitL)] i
lemma gen_one : gen 0 + gen 1 = 1 := by
  apply LinearMap.ext
  intro x
  change (x.1, 0) + (0, x.2) = x
  simp
set_option maxHeartbeats 1000000 in
noncomputable def alg : Subalgebra B E := by
  let S := Submodule.span B (Set.range gen)
  have hg (i : Fin 5) : gen i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have h1 : (1 : E) ∈ S := gen_one ▸ S.add_mem (hg 0) (hg 1)
  have hmul : ∀ i j, gen i * gen j ∈ S := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (convert S.zero_mem using 1; rfl)
      | (convert hg 0 using 1; rfl)
      | (convert hg 1 using 1; rfl)
      | (convert hg 2 using 1; rfl)
      | (convert hg 3 using 1; rfl)
      | (convert hg 4 using 1; rfl)
  have hm : ∀ {a b : E}, a ∈ S → b ∈ S → a * b ∈ S := by
    intro a b ha hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | mem b hb => obtain ⟨j, rfl⟩ := hb; exact hmul i j
      | zero => simp
      | add b c _ _ hb hc => simpa [mul_add] using S.add_mem hb hc
      | smul r b _ hb => simpa [mul_smul_comm] using S.smul_mem r hb
    | zero => simp
    | add a c _ _ ha hc => simpa [add_mul] using S.add_mem ha hc
    | smul r a _ ha => simpa [smul_mul_assoc] using S.smul_mem r ha
  have ha (r : B) : algebraMap B E r ∈ S := by
    simpa [Algebra.smul_def] using S.smul_mem r h1
  exact { carrier := (S : Set E), add_mem' := S.add_mem, zero_mem' := S.zero_mem,
           one_mem' := h1, algebraMap_mem' := ha, mul_mem' := hm }

abbrev A0 := ↥alg
abbrev A := R.{v} (R0 := A0)
abbrev K := ULift.{u} B
noncomputable instance : FiniteDimensional B A0 := by
  change Module.Finite B (Submodule.span B (Set.range gen))
  exact Module.Finite.span_of_finite _ (Set.finite_range gen)
instance : Finite A0 := Module.finite_of_finite B
set_option maxHeartbeats 2000000 in
noncomputable instance : Algebra K.{u} A.{v} where
  algebraMap :=
    { toFun := fun x => ULift.up (algebraMap B A0 x.down)
      map_one' := congrArg ULift.up (map_one (algebraMap B A0))
      map_zero' := congrArg ULift.up (map_zero (algebraMap B A0))
      map_add' := fun x y => congrArg ULift.up (map_add (algebraMap B A0) x.down y.down)
      map_mul' := fun x y => congrArg ULift.up (map_mul (algebraMap B A0) x.down y.down) }
  commutes' r x := ULift.ext _ _ (Algebra.commutes r.down x.down)
  smul r x := ⟨r.down • x.down⟩
  smul_def' r x := ULift.ext _ _ (Algebra.smul_def r.down x.down)
noncomputable instance : FiniteDimensional K.{u} A.{v} := Module.Finite.of_finite
noncomputable def elt (i : Fin 5) : A0 := ⟨gen i, Submodule.subset_span ⟨i, rfl⟩⟩
noncomputable abbrev ee := elt 0
noncomputable abbrev ff := elt 1
noncomputable abbrev aa := elt 2
noncomputable abbrev bb := elt 3
noncomputable abbrev cc := elt 4
lemma ee2 : ee*ee=ee := Subtype.ext rfl
lemma ff2 : ff*ff=ff := Subtype.ext rfl
lemma ef1 : ee+ff=1 := Subtype.ext gen_one
lemma ae : aa*ee=aa := Subtype.ext rfl
lemma be : bb*ee=bb := Subtype.ext rfl
lemma ce : cc*ee=cc := Subtype.ext rfl
lemma fa : ff*aa=aa := Subtype.ext rfl
lemma fb : ff*bb=bb := Subtype.ext rfl
lemma fc : ff*cc=cc := Subtype.ext rfl

lemma ring_inj (p q r : A0) (hp : p*ff=p) (hq : q*ff=q) (hr : r*ff=r)
    (h₁ : p*aa=0) (h₂ : q*bb+r*cc=0) : p=0 ∧ q=0 ∧ r=0 := by
  have hh (s : A0) (hs : s*ff=s) (hz : ∀ y : U, (s : E) (0,y) = 0) : s = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    have hym := congrArg (fun k : A0 => (k : E) y) hs
    exact hym.symm.trans (hz y.2)
  have h1 (x : U) : (p : E) (0,x) = 0 := congrArg (fun k : A0 => (k : E) (x,0)) h₁
  have h2 (x : U) : (q : E) (0,(splitL x).1) + (r : E) (0,(splitL x).2) = 0 :=
    congrArg (fun k : A0 => (k : E) (x,0)) h₂
  refine ⟨hh p hp h1, hh q hq ?_, hh r hr ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := split_bij.2 (y,0)
    have hz : (r : E) (0,0) = 0 := (r : E).map_zero
    simpa only [hx, hz, add_zero] using h2 x
  · intro y
    obtain ⟨x, hx⟩ := split_bij.2 (0,y)
    have hz : (q : E) (0,0) = 0 := (q : E).map_zero
    simpa only [hx, hz, zero_add] using h2 x

noncomputable def D : MP (P.{v,w} ff) (MP (P.{v,w} ff) (P.{v,w} ff)) ⟶ MP (P.{v,w} ee) (P.{v,w} ee) :=
  mat.{v,w} (f := ff) ae be ce
set_option maxHeartbeats 2000000 in
lemma d_mono : Mono D.{v,w} := by
  apply (ModuleCat.mono_iff_injective _).mpr
  have hk (p : MP (P.{v,w} ff) (MP (P.{v,w} ff) (P.{v,w} ff))) (hp : D.{v,w}.hom p = 0) : p = 0 := by
    have h1 : p.1.down.val * aa = 0 := congrArg (fun q : MP (P.{v,w} ee) (P.{v,w} ee) => q.1.down.val) hp
    have h2 : p.2.1.down.val * bb + p.2.2.down.val * cc = 0 :=
      congrArg (fun q : MP (P.{v,w} ee) (P.{v,w} ee) => q.2.down.val) hp
    obtain ⟨h1, h2, h3⟩ := ring_inj _ _ _ p.1.down.property p.2.1.down.property p.2.2.down.property h1 h2
    exact Prod.ext (ULift.ext _ _ (Subtype.ext h1))
      (Prod.ext (ULift.ext _ _ (Subtype.ext h2)) (ULift.ext _ _ (Subtype.ext h3)))
  intro p q hpq
  apply sub_eq_zero.mp
  apply hk
  rw [map_sub]
  exact sub_eq_zero.mpr hpq

noncomputable instance : Module A0 V := Module.compHom V alg.val.toRingHom
noncomputable instance : Module A.{v} (ULift.{w} V) := Module.compHom _ ULift.ringEquiv.toRingHom
noncomputable abbrev Mbig : ModuleCat.{w} A.{v} := ModuleCat.of A.{v} (ULift.{w} V)
noncomputable def fixE : fixM ee Mbig.{v,w} ≃ U where
  toFun x := x.val.down.1
  invFun u := ⟨ULift.up (u,0), rfl⟩
  left_inv x := Subtype.ext x.property
  right_inv _ := rfl
noncomputable def fixF : fixM ff Mbig.{v,w} ≃ U where
  toFun x := x.val.down.2
  invFun u := ⟨ULift.up (0,u), rfl⟩
  left_inv x := Subtype.ext x.property
  right_inv _ := rfl
lemma big_blocks : Function.Bijective (Prod.map (act (e := ee) Mbig.{v,w} aa fa)
    (joint (e := ee) Mbig.{v,w} fb fc)) := by
  have h1 : Function.Bijective (act (e := ee) Mbig.{v,w} aa fa) :=
    (transport fixE.{v,w} fixF.{v,w} _ id (fun _ => rfl)).mpr Function.bijective_id
  have h2 : Function.Bijective (joint (e := ee) Mbig.{v,w} fb fc) :=
    (transport fixE.{v,w} (Equiv.prodCongr fixF.{v,w} fixF.{v,w}) _ splitL (fun _ => rfl)).mpr split_bij
  exact h1.prodMap h2
lemma big_nonzero : ¬ IsZero Mbig.{v,w} := by
  intro hz
  have he := (IsZero.iff_id_eq_zero Mbig.{v,w}).mp hz
  have hb := ConcreteCategory.congr_hom he (ULift.up ((fun _ : ℕ => (1 : B)), 0))
  have hf : (1 : B) = 0 := congrArg (fun z : ULift.{w} V => z.down.1 0) hb
  exact one_ne_zero hf

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 100000 in
lemma conclude (h : ∀ (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A] [FiniteDimensional k A]
      (N : ModuleCat.{w} A), Module.Finite A ↥N →
      (∀ X : CochainComplex (ModuleCat.{w} A) ℤ, (∀ i : ℤ, Module.Finite A ↥(X.X i)) →
        OMA.S_mo_443476.homVanishes N X → ∀ i : ℤ, IsZero (X.homology i)) →
      ∀ Y : CochainComplex (ModuleCat.{w} A) ℤ, OMA.S_mo_443476.homVanishes N Y →
        ∀ i : ℤ, IsZero (Y.homology i)) : False := by
  let S := ShortComplex.cokernelSequence D.{v,w}
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact D.{v,w}) d_mono inferInstance
  have hp : Projective (P.{v,w} ee) := p_proj ee ee2
  have hq : Projective (P.{v,w} ff) := p_proj ff ff2
  have hr : Projective (MP (P.{v,w} ff) (P.{v,w} ff)) := mp_projective _ _
  have hproj₁ : Projective S.X₁ := mp_projective (P.{v,w} ff) _
  have hproj₂ : Projective S.X₂ := mp_projective (P.{v,w} ee) _
  have hfin : Finite S.X₂ := inferInstanceAs (Finite (ULift.{w} (fixed ee) × ULift.{w} (fixed ee)))
  have hpre (M : ModuleCat.{w} A.{v}) := transport (ep2 ee2 M) (ep3 ff2 M)
    (fun g => D.{v,w} ≫ g) _ (act_match ee2 ff2 ae be ce fa fb fc M)
  obtain ⟨N, hn, hx, Y, hy, hz⟩ := finis S hs Mbig.{v,w} big_nonzero
    (fun M hM hm => dimension ee2 ff2 ef1 M _ _ ((hpre M).mp hm))
    ((hpre Mbig.{v,w}).mpr big_blocks)
  exact hz (h K.{u} A.{v} N hn hx Y hy 0)
end Counter443

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443476.main) := by
  intro h
  exact Counter443.conclude h
