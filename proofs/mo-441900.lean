import OMAStatements.S_mo_441900

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace OMA.S_mo_441900
universe u
abbrev Site := Discrete (ULift.{u} Bool)
abbrev Space := Site.{u} ⥤ Type u

theorem topSpace : IsGrothendieckTopos Space.{u} := by
  refine ⟨Site, inferInstance, ⊥, ⟨?_⟩⟩
  exact (Discrete.opposite (ULift Bool)).congrLeft.symm.trans (sheafBotEquivalence (Type u)).symm

def occupied (X : Space.{u}) : Prop := ∃ j : Site.{u}, Nonempty (X.obj j)

theorem occupied_map {X Y : Space.{u}} (f : X ⟶ Y) : occupied X → occupied Y := by
  rintro ⟨j, ⟨x⟩⟩
  exact ⟨j, ⟨f.app j x⟩⟩

def we : MorphismProperty Space.{u} := fun X Y _ => occupied X ↔ occupied Y

def fib : MorphismProperty Space.{u} := fun X _ f => ¬ occupied X ∨ IsIso f

instance coStr : CategoryWithCofibrations Space.{u} := ⟨⊤⟩
instance weStr : CategoryWithWeakEquivalences Space.{u} := ⟨we⟩
instance fiStr : CategoryWithFibrations Space.{u} := ⟨fib⟩

theorem iso_of_fib_we {X Y : Space.{u}} {f : X ⟶ Y} (hf : fib f) (hw : we f) : IsIso f := by
  rcases hf with h | h
  · have hY : ¬ occupied Y := fun hy => h (hw.mpr hy)
    let z : Y ⟶ X := Discrete.natTrans (fun j => ↾fun y => (hY ⟨j, ⟨y⟩⟩).elim)
    refine ⟨⟨z, ?_, ?_⟩⟩
    · ext j x
      exact (h ⟨j, ⟨x⟩⟩).elim
    · ext j y
      exact (hY ⟨j, ⟨y⟩⟩).elim
  · exact h

instance spaceModel : ModelCategory Space.{u} where
  categoryWithCofibrations := coStr
  categoryWithFibrations := fiStr
  categoryWithWeakEquivalences := weStr
  cm2 := by
    change we.HasTwoOutOfThreeProperty
    exact { comp_mem := fun f g hf hg => hf.trans hg
            of_precomp := fun f g hf hg => hf.symm.trans hg
            of_postcomp := fun f g hf hg => hg.trans hf.symm }
  cm3a := by
    refine ⟨fun {A B X Y f g} r h => ?_⟩
    exact (Iff.intro (occupied_map r.i.left) (occupied_map r.r.left)).trans
      (h.trans (Iff.intro (occupied_map r.r.right) (occupied_map r.i.right)))
  cm3b := by
    refine ⟨fun {A B X Y f g} r h => ?_⟩
    rcases h with h | h
    · exact Or.inl (fun ha => h (occupied_map r.i.left ha))
    · exact Or.inr (MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _) r h)
  cm3c := by
    change (⊤ : MorphismProperty Space.{u}).IsStableUnderRetracts
    exact ⟨by intros; trivial⟩
  cm4a := by
    intro A B X Y i p _ _ _
    have hi : we i := (weakEquivalence_iff i).mp inferInstance
    have hp : fib p := (fibration_iff p).mp inferInstance
    rcases hp with hp | hp
    · constructor
      intro a b sq
      have hb : ¬ occupied B := fun h => hp (occupied_map a (hi.mpr h))
      let d : B ⟶ X := Discrete.natTrans (fun j => ↾fun x => (hb ⟨j, ⟨x⟩⟩).elim)
      refine ⟨⟨d, ?_, ?_⟩⟩
      · ext j x
        exact (hb (occupied_map i ⟨j, ⟨x⟩⟩)).elim
      · ext j x
        exact (hb ⟨j, ⟨x⟩⟩).elim
    · have := hp
      infer_instance
  cm4b i p := by
    intro _ _ _
    have := iso_of_fib_we ((fibration_iff p).mp inferInstance) ((weakEquivalence_iff p).mp inferInstance)
    infer_instance
  cm5a := by
    constructor
    intro X Y f
    by_cases h : occupied X
    · exact ⟨⟨Y, f, 𝟙 Y, by simp, ⟨trivial, ⟨occupied_map f, fun _ => h⟩⟩, Or.inr inferInstance⟩⟩
    · exact ⟨⟨X, 𝟙 X, f, by simp, ⟨trivial, Iff.rfl⟩, Or.inl h⟩⟩
  cm5b := by
    constructor
    intro X Y f
    exact ⟨⟨Y, f, 𝟙 Y, by simp, trivial, ⟨Or.inr inferInstance, Iff.rfl⟩⟩⟩

abbrev Theory := ULift.{u} (OrderDual (Set Bool))

def un (X : Theory.{u}) : Set Bool := X.down

def box (s : Set Bool) : Theory.{u} := ⟨s⟩

theorem subOf {X Y : Theory.{u}} (f : X ⟶ Y) : un Y ⊆ un X := @leOfHom Theory _ X Y f

def arrOf {X Y : Theory.{u}} (h : un Y ⊆ un X) : X ⟶ Y := @homOfLE Theory _ X Y h

def allCone {ι : Type} (F : Discrete ι ⥤ Theory.{u}) : Cone F where
  pt := box (⋃ j : Discrete ι, un (F.obj j))
  π := { app := fun j => arrOf (Set.subset_iUnion (fun k => un (F.obj k)) j) }

def allLimit {ι : Type} (F : Discrete ι ⥤ Theory.{u}) : IsLimit (allCone F) where
  lift s := arrOf (Set.iUnion_subset (fun j => subOf (s.π.app j)))
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

instance theoryFp : HasFiniteProducts Theory.{u} where
  out _ := ⟨fun F => ⟨⟨allCone F, allLimit F⟩⟩⟩

theorem genTheory : GeneratesByFiniteProducts (id : Theory.{u} → Theory.{u}) := by
  intro X
  let fan := Fan.mk (f := fun _ : Fin 1 => X) X (fun _ => 𝟙 X)
  let h : IsLimit fan := Fan.IsLimit.mk _ (fun s => s.proj 0)
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
  exact ⟨1, fun _ => X, ⟨h.conePointUniqueUpToIso (limit.isLimit _)⟩⟩

abbrev RType (R : Bool → Site.{u} → Prop) (X : Theory.{u}) (j : Site.{u}) : Type u :=
  {_p : PUnit.{u+1} // ∀ b ∈ un X, R b j}

abbrev relObj (R : Bool → Site.{u} → Prop) (X : Theory.{u}) : Space.{u} :=
  Discrete.functor (fun j : ULift Bool => RType R X ⟨j⟩)

abbrev relFunctor (R : Bool → Site.{u} → Prop) : Theory.{u} ⥤ Space.{u} where
  obj := relObj R
  map f := Discrete.natTrans (fun j => ↾fun x => ⟨PUnit.unit, fun b hb => x.property b (subOf f hb)⟩)
  map_id X := by ext j x; exact Subsingleton.elim (α := RType R X j) _ _
  map_comp _ _ := by ext; rfl

theorem relPres (R : Bool → Site.{u} → Prop) : PreservesFiniteProducts (relFunctor R) where
  preserves n := ⟨fun {F} => ⟨fun {c} hc => ⟨by
    apply evaluationJointlyReflectsLimits
    intro j
    let hsub := subOf (hc.lift (allCone F))
    refine { lift := fun s => ↾fun x => ⟨PUnit.unit, fun b hb => ?_⟩
             fac := fun s k => by ext x; exact Subsingleton.elim (α := RType R (F.obj k) j) _ _
             uniq := fun _ _ _ => by ext x; exact Subsingleton.elim (α := RType R c.pt j) _ _ }
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hsub hb)
    exact (show RType R (F.obj k) j from s.π.app k x).property b hk⟩⟩⟩

abbrev Alg := (AlgebraObjects Theory.{u} Space.{u}).FullSubcategory
noncomputable abbrev restr := underlying Space.{u} (id : Theory.{u} → Theory.{u})
abbrev FibPt (A : Alg.{u}) (t : Theory.{u}) (j : Site.{u}) := (A.obj.obj t).obj j

def relAlg (R : Bool → Site.{u} → Prop) : Alg.{u} := ⟨relFunctor R, relPres R⟩

noncomputable def pointLimit (A : Alg.{u}) (j : Site.{u}) {ι : Type} [Finite ι]
    {F : Discrete ι ⥤ Theory.{u}} {c : Cone F} (hc : IsLimit c) :
    IsLimit ((((evaluation Site.{u} (Type u)).obj j).mapCone (A.obj.mapCone c))) := by
  letI : PreservesFiniteProducts A.obj := A.property
  exact isLimitOfPreserves _ (isLimitOfPreserves _ hc)

theorem pointExists (A : Alg.{u}) (j : Site.{u}) {ι : Type} [Finite ι]
    {F : Discrete ι ⥤ Theory.{u}} {c : Cone F} (hc : IsLimit c)
    (x : (k : Discrete ι) → FibPt A (F.obj k) j) :
    ∃ z : FibPt A c.pt j, ∀ k, (A.obj.map (c.π.app k)).app j z = x k := by
  let h := pointLimit A j hc
  let e := Types.isLimitEquivSections h
  let G := (F ⋙ A.obj) ⋙ (evaluation Site.{u} (Type u)).obj j
  let s : G.sections := ⟨x, by
    intro k l f
    obtain rfl : k = l := Discrete.ext (Discrete.eq_of_hom f)
    rw [Discrete.functor_map_id]
    rfl⟩
  exact ⟨e.symm s, fun k => Types.isLimitEquivSections_symm_apply h s k⟩

theorem thinPoint (A : Alg.{u}) (t : Theory.{u}) (j : Site.{u}) : Subsingleton (FibPt A t j) := by
  constructor
  intro x y
  let c := Fan.mk (f := fun _ : Bool => t) t (fun _ => 𝟙 t)
  let hc := Fan.IsLimit.mk c (fun s => s.proj false)
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
  obtain ⟨z, hz⟩ := pointExists A j hc (fun k => cond k.as y x)
  have h1 := hz ⟨false⟩
  have h2 := hz ⟨true⟩
  change (A.obj.map (𝟙 t)).app j z = x at h1
  change (A.obj.map (𝟙 t)).app j z = y at h2
  exact h1.symm.trans h2

def single (b : Bool) : Theory.{u} := box {b}

def projTo {t : Theory.{u}} {b : Bool} (h : b ∈ un t) : t ⟶ single b :=
  arrOf (Set.singleton_subset_iff.mpr h)

theorem point_iff (A : Alg.{u}) (t : Theory.{u}) (j : Site.{u}) :
    Nonempty (FibPt A t j) ↔ ∀ b ∈ un t, Nonempty (FibPt A (single b) j) := by
  classical
  constructor
  · rintro ⟨x⟩ b hb
    exact ⟨(A.obj.map (projTo hb)).app j x⟩
  · intro hx
    let c := Fan.mk (f := fun b : un t => single b.val) t (fun b => projTo b.property)
    let hc := Fan.IsLimit.mk c (fun s => arrOf (fun b hb => subOf (s.proj ⟨b, hb⟩) (Set.mem_singleton b)))
      (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    obtain ⟨z, _⟩ := pointExists A j hc (fun k => (hx k.as.val k.as.property).some)
    exact ⟨z⟩

def genRel (X : Discrete Theory.{u} ⥤ Space.{u}) (b : Bool) (j : Site.{u}) : Prop :=
  ∃ t : Theory.{u}, b ∈ un t ∧ Nonempty ((X.obj ⟨t⟩).obj j)

abbrev freeObj (X : Discrete Theory.{u} ⥤ Space.{u}) : Alg.{u} := relAlg (genRel X)
noncomputable def unitMap (X : Discrete Theory.{u} ⥤ Space.{u}) : X ⟶ restr.obj (freeObj X) :=
  Discrete.natTrans (fun t => Discrete.natTrans (fun _j => ↾fun x => ⟨PUnit.unit, fun _b hb => ⟨t.as, hb, ⟨x⟩⟩⟩))

theorem extendPoint {X : Discrete Theory.{u} ⥤ Space.{u}} {A : Alg.{u}} (h : X ⟶ restr.obj A)
    (t : Theory.{u}) (j : Site.{u}) (x : RType (genRel X) t j) : Nonempty (FibPt A t j) := by
  apply (point_iff A t j).mpr
  intro b hb
  obtain ⟨r, hr, ⟨y⟩⟩ := x.property b hb
  exact ⟨(A.obj.map (projTo hr)).app j ((h.app ⟨r⟩).app j y)⟩

noncomputable def extendMap {X : Discrete Theory.{u} ⥤ Space.{u}} {A : Alg.{u}} (h : X ⟶ restr.obj A) :
    freeObj X ⟶ A :=
  ⟨{ app := fun t => Discrete.natTrans (fun j => ↾fun x => (extendPoint h t j x).some)
     naturality := fun _ t _ => by ext j x; exact (thinPoint A t j).elim _ _ }⟩

noncomputable def freeEquiv (X : Discrete Theory.{u} ⥤ Space.{u}) (A : Alg.{u}) :
    (freeObj X ⟶ A) ≃ (X ⟶ restr.obj A) where
  toFun f := unitMap X ≫ restr.map f
  invFun := extendMap
  left_inv f := by
    apply (AlgebraObjects Theory Space).ι.map_injective
    ext t j x
    exact (thinPoint A t j).elim _ _
  right_inv f := by
    ext t j x
    exact (thinPoint A t.as j).elim _ _

theorem hasAdj : restr.{u}.IsRightAdjoint := by
  apply (Adjunction.adjunctionOfEquivLeft (G := restr) freeEquiv ?_).isRightAdjoint
  intro X A B g f
  ext t j x
  exact (thinPoint B t.as j).elim _ _

def rSep (b : Bool) (j : Site.{u}) : Prop := b = j.as.down

def rAll (_ : Bool) (_ : Site.{u}) : Prop := True

def allPt (t : Theory.{u}) (j : Site.{u}) : FibPt (relAlg rAll) t j :=
  ⟨PUnit.unit, fun _ _ => trivial⟩

def badArrow : relAlg rSep ⟶ relAlg rAll :=
  ⟨{ app := fun t => Discrete.natTrans (fun j => ↾fun _ => allPt t j)
     naturality := fun _ t _ => by ext j x; exact (thinPoint (relAlg rAll) t j).elim _ _ }⟩

theorem sepOcc (b : Bool) : occupied ((relAlg rSep.{u}).obj.obj (single b)) := by
  refine ⟨⟨⟨b⟩⟩, ⟨⟨PUnit.unit, fun k hk => ?_⟩⟩⟩
  exact Set.mem_singleton_iff.mp hk

theorem sepNotOcc : ¬ occupied ((relAlg rSep.{u}).obj.obj (box Set.univ)) := by
  rintro ⟨j, ⟨x⟩⟩
  have p := (show RType rSep (box Set.univ) j from x).property
  have h : false = true := (p false (Set.mem_univ _)).trans (p true (Set.mem_univ _)).symm
  cases h

theorem obstruct : ¬ HasRightTransfer restr.{u} := by
  rintro ⟨_, _, model, h⟩
  letI : ModelCategory Alg.{u} := model
  let d := MorphismProperty.factorizationData (trivialCofibrations Alg.{u}) (fibrations Alg.{u}) badArrow
  have wi : WeakEquivalence d.i := ((mem_trivialCofibrations_iff d.i).mp d.hi).2
  have fp : Fibration d.p := (fibration_iff d.p).mpr d.hp
  have mid (t : Theory.{u}) : occupied ((relAlg rSep).obj.obj t) ↔ occupied (d.Z.obj.obj t) := by
    exact (weakEquivalence_iff _).mp ((h d.i).2.mp wi t)
  let j : Site.{u} := ⟨⟨false⟩⟩
  apply sepNotOcc
  refine (mid (box Set.univ)).mpr ⟨j, (point_iff d.Z (box Set.univ) j).mpr ?_⟩
  intro b _
  let p := (restr.map d.p).app (Discrete.mk (single b))
  have hp : fib p := (fibration_iff p).mp ((h d.p).1.mp fp (single b))
  have : IsIso p := hp.resolve_left (not_not_intro ((mid (single b)).mp (sepOcc b)))
  exact ⟨(inv p).app j (allPt (single b) j)⟩

end OMA.S_mo_441900

theorem OMA.solution : type_of% @OMA.S_mo_441900.main := by
  open OMA.S_mo_441900 in
  exact ⟨Space, inferInstance, topSpace, spaceModel, Theory, Theory, inferInstance, inferInstance, id,
    genTheory, hasAdj, obstruct⟩
