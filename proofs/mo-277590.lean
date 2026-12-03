import OMAStatements.S_mo_277590

open CategoryTheory Opposite
open scoped Simplicial

universe v u

namespace OMA.MO277590

variable {I : Type u} [Category.{v} I]

abbrev F (I : Type u) [Category.{v} I] : I ⥤ SSet.{max u v} :=
  CostructuredArrow.functor (𝟭 I) ⋙ nerveFunctor

abbrev E (I : Type u) [Category.{v} I] :=
  StructuredArrow (SSet.stdSimplex.{max u v}.obj (SimplexCategory.mk 1)) (F I)

def probe (A : E I) : Arrow I :=
  let σ : ComposableArrows (CostructuredArrow (𝟭 I) A.right) 1 := SSet.yonedaEquiv A.hom
  Arrow.mk σ.hom.left

lemma probe_eq {A B : E I} (f : A ⟶ B) : probe A = probe B := by
  unfold probe
  rw [← StructuredArrow.w f, SSet.yonedaEquiv_comp]
  rfl

def liftArrow {i j : I} (f : i ⟶ j) : E I :=
  let a : CostructuredArrow (𝟭 I) j := CostructuredArrow.mk f
  let b : CostructuredArrow (𝟭 I) j := CostructuredArrow.mk (𝟙 j)
  let g : a ⟶ b := CostructuredArrow.homMk f (by change f ≫ 𝟙 j = f; simp)
  StructuredArrow.mk (Y := j) (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g))

lemma probe_liftArrow {i j : I} (f : i ⟶ j) : probe (liftArrow f) = Arrow.mk f := by
  dsimp only [probe, liftArrow, StructuredArrow.mk_hom_eq_self, Equiv.apply_symm_apply]
  rfl

lemma forward (h : RepresentablyFlat (F I)) :
    Nonempty I ∧ Subsingleton I ∧ (∀ i j : I, Subsingleton (i ⟶ j)) := by
  let : IsCofiltered (E I) := h.cofiltered _
  have uniq (A B : E I) : probe A = probe B := by
    obtain ⟨_, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs A B
    exact (probe_eq f).symm.trans (probe_eq g)
  have ar {i j k l : I} (f : i ⟶ j) (g : k ⟶ l) : Arrow.mk f = Arrow.mk g := by
    simpa only [probe_liftArrow] using uniq (liftArrow f) (liftArrow g)
  obtain ⟨A⟩ := IsCofiltered.nonempty (C := E I)
  refine ⟨⟨A.right⟩, ⟨fun i j => ?_⟩, fun i j => ⟨fun f g => ?_⟩⟩
  · exact congrArg (fun a : Arrow I => a.left) (ar (𝟙 i) (𝟙 j))
  · exact Arrow.mk_injective i j (ar f g)

lemma hom_unique [Subsingleton I] (thin : ∀ i j : I, Subsingleton (i ⟶ j))
    (X : SSet.{max u v}) (i : I) : Subsingleton (X ⟶ (F I).obj i) := by
  have sliceObj (a b : CostructuredArrow (𝟭 I) i) : a = b := by
    apply CostructuredArrow.obj_ext a b (Subsingleton.elim _ _)
    exact (thin _ _).elim _ _
  have sliceHom {a b : CostructuredArrow (𝟭 I) i} (f g : a ⟶ b) : f = g := by
    apply CostructuredArrow.ext
    exact (thin _ _).elim _ _
  refine ⟨fun f g => SSet.hom_ext (fun n => ?_)⟩
  apply ConcreteCategory.hom_ext
  intro x
  change (f.app n x : ComposableArrows (CostructuredArrow (𝟭 I) i) n.unop.len) = g.app n x
  exact ComposableArrows.ext (fun _ => sliceObj _ _) (fun _ _ => sliceHom _ _)

lemma backward (h : Nonempty I ∧ Subsingleton I ∧ (∀ i j : I, Subsingleton (i ⟶ j))) :
    RepresentablyFlat (F I) := by
  obtain ⟨⟨i⟩, hi, thin⟩ := h
  let : Subsingleton I := hi
  constructor
  intro X
  let A : StructuredArrow X (F I) := StructuredArrow.mk (Y := i)
    (SSet.const (ComposableArrows.mk₀ (CostructuredArrow.mk (𝟙 i))))
  have connects (B C : StructuredArrow X (F I)) : Nonempty (B ⟶ C) :=
    ⟨StructuredArrow.homMk (eqToHom (Subsingleton.elim B.right C.right))
      ((hom_unique thin X C.right).elim _ _)⟩
  refine { nonempty := ⟨A⟩, cone_objs := ?_, cone_maps := ?_ }
  · intro B C
    obtain ⟨f⟩ := connects A B
    obtain ⟨g⟩ := connects A C
    exact ⟨A, f, g, trivial⟩
  · intro B C f g
    refine ⟨B, 𝟙 B, StructuredArrow.ext _ _ ((thin _ _).elim _ _)⟩

end OMA.MO277590

theorem OMA.solution : type_of% @OMA.S_mo_277590.main := by
  intro I inst
  exact ⟨OMA.MO277590.forward, OMA.MO277590.backward⟩
