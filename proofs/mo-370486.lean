import OMAStatements.S_mo_370486

open CategoryTheory CategoryTheory.Functor

universe u v u' v'

lemma OMA.const_naturality {C : Type u} {D : Type u'}
    [Category.{v} C] [Category.{v'} D] {G : C ⥤ D} {X : D}
    (β : (Functor.const C).obj X ⟶ G) {b c : C} (f : b ⟶ c) :
    β.app b ≫ G.map f = β.app c := by
  have h := β.naturality f
  change 𝟙 X ≫ β.app c = β.app b ≫ G.map f at h
  simpa only [Category.id_comp] using h.symm

theorem OMA.solution : type_of% @OMA.S_mo_370486.main := by
  intro I C D _ _ _ J _ F G η hiso X
  have restrict_injective {H : C ⥤ D} {α β : (Functor.const C).obj X ⟶ H}
      (h : ∀ i, α.app (J.obj i) = β.app (J.obj i)) : α = β := by
    apply NatTrans.ext
    funext c
    let f := Functor.Initial.homToLift J c
    rw [← OMA.const_naturality α f, ← OMA.const_naturality β f, h]
  constructor
  · intro α β h
    apply restrict_injective
    intro i
    have := hiso i
    apply (cancel_mono (η.app (J.obj i))).mp
    exact congrArg (fun τ : (Functor.const C).obj X ⟶ G => τ.app (J.obj i)) h
  · intro β
    have : ∀ i : I, IsIso ((whiskerLeft J η).app i) := hiso
    have : IsIso (whiskerLeft J η) := NatIso.isIso_of_isIso_app _
    let γ : (Functor.const I).obj X ⟶ J ⋙ F :=
      whiskerLeft J β ≫ CategoryTheory.inv (whiskerLeft J η)
    let t : Limits.Cone (J ⋙ F) := ⟨X, γ⟩
    let s := (Functor.Initial.extendCone (F := J) (G := F)).obj t
    refine ⟨s.π, restrict_injective ?_⟩
    intro i
    have h := Functor.Initial.extendCone_obj_π_app' t (𝟙 (J.obj i))
    let a : X ⟶ F.obj (J.obj i) := γ.app i
    change (s.π.app (J.obj i) : X ⟶ F.obj (J.obj i)) = a ≫ F.map (𝟙 (J.obj i)) at h
    have h' : (s.π.app (J.obj i) : X ⟶ F.obj (J.obj i)) = a :=
      h.trans (by rw [F.map_id, Category.comp_id])
    have e : γ ≫ whiskerLeft J η = whiskerLeft J β := by
      dsimp only [γ]
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have e' : a ≫ η.app (J.obj i) = β.app (J.obj i) :=
      congrArg (fun τ : (Functor.const I).obj X ⟶ J ⋙ G => τ.app i) e
    exact (congrArg (fun f : X ⟶ F.obj (J.obj i) => f ≫ η.app (J.obj i)) h').trans e'
