import OMAStatements.S_mo_444795

open CategoryTheory CategoryTheory.Limits Opposite
universe u v w t
namespace OMA.S_mo_444795

abbrev TestSets.{a,b} := AsSmall.{max (a+1) b} (Type a)
abbrev carrier (X : TestSets.{u,v}) : Type u := (show ULift.{max (u+1) v} (Type u) from X).down
abbrev setObj (X : Type u) : TestSets.{u,v} := (show ULift.{max (u+1) v} (Type u) from ⟨X⟩)
def setHom {X Y : TestSets.{u,v}} (f : carrier X → carrier Y) : X ⟶ Y :=
  show ULift.{max (u+1) v} (carrier X ⟶ carrier Y) from ⟨TypeCat.ofHom f⟩
def setFun {X Y : TestSets.{u,v}} (f : X ⟶ Y) : carrier X → carrier Y :=
  fun x => (show ULift.{max (u+1) v} (carrier X ⟶ carrier Y) from f).down x
instance : LocallySmall.{u} (TestSets.{u,v}) where
  hom_small X Y := by
    change Small.{u} (ULift.{max (u+1) v} (carrier X ⟶ carrier Y))
    exact small_map Equiv.ulift
@[simp] lemma setFun_hom {X Y : TestSets.{u,v}} (f : carrier X → carrier Y) (x : carrier X) :
    setFun (setHom f : X ⟶ Y) x = f x := rfl
@[simp] lemma setFun_comp {X Y Z : TestSets.{u,v}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : carrier X) :
    setFun (f ≫ g) x = setFun g (setFun f x) := rfl
lemma setHom_ext {X Y : TestSets.{u,v}} {f g : X ⟶ Y}
    (h : ∀ x, setFun f x = setFun g x) : f = g := by
  apply ULift.ext
  exact ConcreteCategory.hom_ext _ _ h
abbrev setOne : TestSets.{u,v} := setObj PUnit
abbrev setPoint {X : TestSets.{u,v}} (x : carrier X) : (setOne : TestSets.{u,v}) ⟶ X :=
  setHom (fun _ => x)

-- Evaluation at the singleton is left adjoint to the small-set Yoneda embedding.
lemma setsTotal : (shrinkYoneda : TestSets.{u,v} ⥤ (TestSets.{u,v}ᵒᵖ ⥤ Type u)).IsRightAdjoint := by
  let F : (TestSets.{u,v}ᵒᵖ ⥤ Type u) → TestSets.{u,v} := fun P => setObj (P.obj (op setOne))
  let e (P : TestSets.{u,v}ᵒᵖ ⥤ Type u) (Y : TestSets.{u,v}) :
      (F P ⟶ Y) ≃ (P ⟶ shrinkYoneda.obj Y) :=
    { toFun := fun h =>
        { app := fun X => TypeCat.ofHom fun p => shrinkYonedaObjObjEquiv.symm
            (setHom fun x => setFun h (P.map (setPoint x).op p))
          naturality := by
            intro X Z g
            ext p
            apply shrinkYonedaObjObjEquiv.injective
            change shrinkYonedaObjObjEquiv (shrinkYonedaObjObjEquiv.symm (setHom _)) =
              shrinkYonedaObjObjEquiv ((shrinkYoneda.obj Y).map g (shrinkYonedaObjObjEquiv.symm (setHom _)))
            simp only [Equiv.apply_symm_apply, shrinkYonedaObjObjEquiv_obj_map]
            apply setHom_ext
            intro x
            simp only [setFun_hom, setFun_comp]
            change setFun h (P.map (setPoint x).op (P.map g p)) = _
            rw [← P.map_comp_apply]
            rfl }
      invFun := fun α => setHom fun p => setFun (shrinkYonedaObjObjEquiv (α.app (op setOne) p)) PUnit.unit
      left_inv := by
        intro h
        apply setHom_ext
        intro p
        simp only [setFun_hom, TypeCat.ofHom_apply, Equiv.apply_symm_apply]
        have hi : setPoint (X := (setOne : TestSets.{u,v})) PUnit.unit = 𝟙 _ := by
          apply setHom_ext
          intro x
          cases x
          rfl
        rw [hi]
        simp
      right_inv := by
        intro α
        ext X p
        apply shrinkYonedaObjObjEquiv.injective
        change shrinkYonedaObjObjEquiv (shrinkYonedaObjObjEquiv.symm (setHom _)) =
          shrinkYonedaObjObjEquiv (α.app X p)
        rw [Equiv.apply_symm_apply]
        apply setHom_ext
        intro x
        simp only [setFun_hom]
        rw [α.naturality_apply (setPoint x).op p, shrinkYonedaObjObjEquiv_obj_map]
        rfl }
  refine ⟨⟨_, ⟨Adjunction.adjunctionOfEquivLeft e ?_⟩⟩⟩
  intro P Y Z g h
  ext X p
  apply shrinkYonedaObjObjEquiv.injective
  change shrinkYonedaObjObjEquiv (TypeCat.ofHom _ p) =
    shrinkYonedaObjObjEquiv ((shrinkYoneda.map g).app X (TypeCat.ofHom _ p))
  simp only [TypeCat.ofHom_apply, shrinkYonedaObjObjEquiv_map_app, Equiv.apply_symm_apply]
  apply setHom_ext
  intro x
  simp only [setFun_hom, setFun_comp]

-- The inclusion order on the small subsets of a large type has no top element.
structure Part.{a,b} where
  members : Set (ULift.{b} (Type a))
  isSmall : Small.{a} members

instance : Category.{max (u+1) v} (Part.{u,v}) where
  Hom X Y := ULift.{max (u+1) v} (PLift (X.members ⊆ Y.members))
  id _ := ⟨⟨fun _ h => h⟩⟩
  comp f g := ⟨⟨fun _ h => g.down.down (f.down.down h)⟩⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

instance : LocallySmall.{u} (Part.{u,v}) where
  hom_small _ _ := small_subsingleton _

lemma partsNotTotal : ¬ (shrinkYoneda : Part.{u,v} ⥤ (Part.{u,v}ᵒᵖ ⥤ Type u)).IsRightAdjoint := by
  intro h
  let P : Part.{u,v}ᵒᵖ ⥤ Type u := (Functor.const _).obj PUnit
  let R : Part.{u,v} ⥤ (Part.{u,v}ᵒᵖ ⥤ Type u) := shrinkYoneda
  let adj := Adjunction.ofIsRightAdjoint R
  let X := R.leftAdjoint.obj P
  have hx (a : ULift.{v} (Type u)) : a ∈ X.members := by
    let Y : Part.{u,v} := ⟨{a}, small_subsingleton _⟩
    have f : Y ⟶ X := shrinkYonedaObjObjEquiv ((adj.unit.app P).app (op Y) PUnit.unit)
    exact f.down.down (Set.mem_singleton a)
  let _ := X.isSmall
  have hs : Small.{u} (Type u) := small_of_injective
    (f := fun a : Type u => (⟨ULift.up a, hx _⟩ : X.members))
    (fun _ _ h => congrArg (fun x : X.members => x.val.down) h)
  exact not_small_type hs

noncomputable def partCarrier (X : Part.{u,v}) : Type u :=
  letI := X.isSmall
  Shrink X.members

noncomputable def partEquiv (X : Part.{u,v}) : X.members ≃ partCarrier X :=
  letI := X.isSmall
  equivShrink X.members

noncomputable def partSets : Part.{u,v} ⥤ TestSets.{u,v} where
  obj X := setObj (partCarrier X)
  map {X Y} f := setHom fun x => partEquiv Y ⟨((partEquiv X).symm x).val, f.down.down ((partEquiv X).symm x).property⟩
  map_id X := by
    apply setHom_ext
    intro x
    change partEquiv X ((partEquiv X).symm x) = x
    exact (partEquiv X).apply_symm_apply x
  map_comp {X Y Z} f g := by
    apply setHom_ext
    intro x
    simp only [setFun_hom, setFun_comp, Equiv.symm_apply_apply]

lemma partSets_map_val {X Y : Part.{u,v}} (f : X ⟶ Y) (x : partCarrier X) :
    ((partEquiv Y).symm (setFun (partSets.map f) x)).val = ((partEquiv X).symm x).val := by
  change ((partEquiv Y).symm (partEquiv Y ⟨_, _⟩)).val = _
  rw [Equiv.symm_apply_apply]

-- Singleton indicator maps distinguish elements of the union in the set colimit.
lemma partsColimit {J : Type w} [Category.{t} J] (G : J ⥤ Part.{u,v})
    [HasColimit (G ⋙ partSets)] : HasColimit G := by
  classical
  let S : Set (ULift.{v} (Type u)) := {a | ∃ j, a ∈ (G.obj j).members}
  let c := colimit.cocone (G ⋙ partSets)
  let hc := colimit.isColimit (G ⋙ partSets)
  let test (a : ULift.{v} (Type u)) : Cocone (G ⋙ partSets) :=
    { pt := setObj (ULift.{u} Bool)
      ι :=
        { app := fun j => setHom fun x => ULift.up (decide (((partEquiv (G.obj j)).symm x).val = a))
          naturality := by
            intro i j f
            apply setHom_ext
            intro x
            change setFun (partSets.map (G.map f) ≫ setHom _) x = setFun (𝟙 _ ≫ setHom _) x
            simp only [Category.id_comp, setFun_comp, setFun_hom]
            exact congrArg (fun b => ULift.up (decide (b = a))) (partSets_map_val (G.map f) x) } }
  let incl (j : J) (x : (G.obj j).members) : carrier c.pt :=
    setFun (c.ι.app j) (partEquiv (G.obj j) x)
  have htest (a : ULift.{v} (Type u)) (j : J) (x : (G.obj j).members) :
      (setFun (hc.desc (test a)) (incl j x)).down = decide (x.val = a) := by
    have hf := congrArg (fun f : (G ⋙ partSets).obj j ⟶ (test a).pt =>
      (setFun f (partEquiv (G.obj j) x)).down) (hc.fac (test a) j)
    change (setFun (hc.desc (test a)) (incl j x)).down =
      decide (((partEquiv (G.obj j)).symm (partEquiv (G.obj j) x)).val = a) at hf
    simpa only [Equiv.symm_apply_apply] using hf
  let j (x : S) : J := Classical.choose x.property
  let elt (x : S) : (G.obj (j x)).members := ⟨x.val, Classical.choose_spec x.property⟩
  have hinj : Function.Injective (fun x : S => incl (j x) (elt x)) := by
    intro x y h
    apply Subtype.ext
    have he := congrArg (fun z => (setFun (hc.desc (test x.val)) z).down) h
    change (setFun (hc.desc (test x.val)) (incl (j x) (elt x))).down =
      (setFun (hc.desc (test x.val)) (incl (j y) (elt y))).down at he
    rw [htest, htest] at he
    exact (of_decide_eq_true (he.symm.trans (decide_eq_true rfl))).symm
  let c' : Cocone G :=
    { pt := ⟨S, small_of_injective hinj⟩
      ι := { app := fun j => ⟨⟨fun _ h => ⟨j, h⟩⟩⟩
             naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  exact ⟨⟨c',
    { desc := fun s => ⟨⟨fun _ ⟨j, h⟩ => (s.ι.app j).down.down h⟩⟩
      fac := fun _ _ => Subsingleton.elim _ _
      uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩

lemma noWeights : ¬ TotalityCharacterizedByWeights.{u,v} := by
  rintro ⟨Φ, hΦ⟩
  have hsets := (hΦ (TestSets.{u,v})).mpr setsTotal
  apply partsNotTotal.{u,v}
  apply (hΦ (Part.{u,v})).mp
  intro K inst W hW D
  have : HasColimit (((CategoryOfElements.π W).leftOp ⋙ D) ⋙ partSets) :=
    hsets K W hW (D ⋙ partSets)
  exact partsColimit _

end OMA.S_mo_444795

theorem OMA.solution : type_of% @OMA.S_mo_444795.main := by
  exact OMA.S_mo_444795.noWeights