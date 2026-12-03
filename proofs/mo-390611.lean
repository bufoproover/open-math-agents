import OMAStatements.S_mo_390611

open CategoryTheory

namespace OMA.GlobalSections

universe u

variable {F G : CommRingCat.{u} ⥤ Type u}

lemma nat_eval (η : F ⟶ G) {R T : CommRingCat.{u}} (g : R ⟶ T) (x : F.obj R) :
    G.map g (η.app R x) = η.app T (F.map g x) :=
  congrArg (fun k : F.obj R ⟶ G.obj T => k x) (η.naturality g).symm

def ringOf (F : CommRingCat.{u} ⥤ Type u) : Subring (∀ R : CommRingCat.{u}, F.obj R → R) where
  carrier := { s | ∀ {R T : CommRingCat.{u}} (g : R ⟶ T) (x : F.obj R),
    g (s R x) = s T (F.map g x) }
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb R T g x
    change g (a R x + b R x) = a T (F.map g x) + b T (F.map g x)
    rw [map_add, ha g x, hb g x]
  mul_mem' := by
    intro a b ha hb R T g x
    change g (a R x * b R x) = a T (F.map g x) * b T (F.map g x)
    rw [map_mul, ha g x, hb g x]
  neg_mem' := by
    intro a ha R T g x
    change g (-a R x) = -a T (F.map g x)
    rw [map_neg, ha g x]

def sectionsEquiv (F : CommRingCat.{u} ⥤ Type u) : (F ⟶ forget CommRingCat.{u}) ≃ ringOf F where
  toFun η := ⟨fun R x => η.app R x, fun g x => nat_eval η g x⟩
  invFun s := {
    app := fun R => TypeCat.ofHom (s.val R)
    naturality := by
      intro R T g
      ext x
      exact (s.property g x).symm }
  left_inv η := by ext R x; rfl
  right_inv s := rfl

abbrev points (S : CommRingCat.{u}) : CommRingCat.{u} ⥤ Type u :=
  coyoneda.obj (Opposite.op S)

def evalSection (R : CommRingCat.{u}) (x : F.obj R) : ringOf F →+* R where
  toFun s := s.val R x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev pointHom {S : CommRingCat.{u}} (α : F ⟶ points S) (R : CommRingCat.{u})
    (x : F.obj R) : S ⟶ R := α.app R x

def sectionHom {S : CommRingCat.{u}} (α : F ⟶ points S) : S →+* ringOf F where
  toFun s := ⟨fun R x => pointHom α R x s, fun {R T} g x => by
    exact congrArg (fun k : S ⟶ T => k s) (nat_eval α g x)⟩
  map_zero' := Subtype.ext (by funext R x; exact map_zero (pointHom α R x).hom)
  map_one' := Subtype.ext (by funext R x; exact map_one (pointHom α R x).hom)
  map_add' a b := Subtype.ext (by funext R x; exact map_add (pointHom α R x).hom a b)
  map_mul' a b := Subtype.ext (by funext R x; exact map_mul (pointHom α R x).hom a b)

def toPoints {A : CommRingCat.{u}} (e : A ≃+* ringOf F) : F ⟶ points A where
  app R := TypeCat.ofHom fun x => CommRingCat.ofHom ((evalSection R x).comp e.toRingHom)
  naturality := by
    intro R T g
    ext x
    change _ = (_ : A ⟶ T)
    ext a
    exact ((e a).property g x).symm

theorem universal_of_equiv {A : CommRingCat.{u}} (e : A ≃+* ringOf F)
    (S : CommRingCat.{u}) (α : F ⟶ points S) :
    ∃! f : S ⟶ A, toPoints e ≫ coyoneda.map f.op = α := by
  let f : S ⟶ A := CommRingCat.ofHom (e.symm.toRingHom.comp (sectionHom α))
  refine ⟨f, ?_, ?_⟩
  · ext R x
    change _ = pointHom α R x
    ext s
    change (e (e.symm (sectionHom α s))).val R x = pointHom α R x s
    rw [e.apply_symm_apply] <;> rfl
  · intro g hg
    ext s
    apply e.injective
    apply Subtype.ext
    funext R x
    have hx := congrArg (fun β : F ⟶ points S => pointHom β R x s) hg
    change (e (g s)).val R x = pointHom α R x s at hx
    change (e (g s)).val R x = (e (e.symm (sectionHom α s))).val R x
    rw [e.apply_symm_apply]
    exact hx

theorem universal_of_small (h : Small.{u} (F ⟶ forget CommRingCat.{u})) :
    ∃ (A : CommRingCat.{u}) (η : F ⟶ points A),
      ∀ (S : CommRingCat.{u}) (α : F ⟶ points S),
        ∃! f : S ⟶ A, η ≫ coyoneda.map f.op = α := by
  obtain ⟨B, ⟨i⟩⟩ := h.equiv_small
  let e : B ≃ ringOf F := i.symm.trans (sectionsEquiv F)
  let _ : CommRing B := e.commRing
  let A : CommRingCat.{u} := CommRingCat.of B
  let E : A ≃+* ringOf F := e.ringEquiv
  exact ⟨A, toPoints E, universal_of_equiv E⟩

theorem small_of_universal {A : CommRingCat.{u}} (η : F ⟶ points A)
    (h : ∀ (S : CommRingCat.{u}) (α : F ⟶ points S),
      ∃! f : S ⟶ A, η ≫ coyoneda.map f.op = α) : Small.{u} (F ⟶ forget CommRingCat.{u}) := by
  let P := CommRingCat.free.obj (PUnit.{u+1} : Type u)
  let i : points P ≅ forget CommRingCat.{u} :=
    (CommRingCat.adj.corepresentableBy (PUnit.{u+1} : Type u)).toIso ≪≫
      (forget CommRingCat.{u}).isoWhiskerLeft Coyoneda.punitIso ≪≫
      Functor.rightUnitor _
  let k : (P ⟶ A) → (F ⟶ points P) := fun f => η ≫ coyoneda.map f.op
  have hk : Function.Bijective k := (Function.bijective_iff_existsUnique k).2 (h P)
  exact Small.mk' ((Equiv.ofBijective k hk).trans (i.homToEquiv (Z := F))).symm

end OMA.GlobalSections

theorem OMA.solution : type_of% @OMA.S_mo_390611.main := by
  intro F
  constructor
  · exact OMA.GlobalSections.universal_of_small
  · rintro ⟨A, η, h⟩
    exact OMA.GlobalSections.small_of_universal η h
