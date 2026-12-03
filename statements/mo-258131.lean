import Mathlib

/-!
# Are endofunctors of triangulated categories triangulated?

Source: https://mathoverflow.net/questions/258131
Credit: @bufoproover

Let T be a triangulated category, and let A = End(T) be the category of
triangulated endofunctors of T. Is A triangulated? The author suspects not
because mapping cones are not functorial, but suggests that the answer might
be yes if T has an enhancement in the sense of Bondal–Kapranov.

Here an object of End(T) is an additive endofunctor with chosen coherent
isomorphisms commuting with the shifts indexed by all integers, preserving
distinguished triangles via those isomorphisms. Morphisms are natural
transformations compatible with the chosen shift isomorphisms, with the
usual identities and composition. A triangulation means any preadditive
structure, zero object, additive integer shift, and class of distinguished
triangles satisfying the triangulated category axioms on that fixed
underlying category; no pointwise triangulation is prescribed. The theorem
states the negative answer to the general question: there is a triangulated
category T for which no such triangulation exists. No enhancement is assumed,
and the category is not replaced by a category of enhanced functors.
-/

namespace OMA.S_mo_258131

open CategoryTheory CategoryTheory.Limits

abbrev ExactEndofunctor (T : Type*) [Category T] [Preadditive T]
    [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] :=
  Σ F : T ⥤ T, { s : F.CommShift ℤ //
    letI := s
    ∃ a : F.Additive,
      letI := a
      F.IsTriangulated }

def exactEndofunctorCategory (T : Type*) [Category T] [Preadditive T]
    [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] : Category (ExactEndofunctor T) where
  Hom F G :=
    letI := F.2.1
    letI := G.2.1
    { α : F.1 ⟶ G.1 // NatTrans.CommShift α ℤ }
  id F := by
    letI := F.2.1
    refine ⟨𝟙 F.1, ?_⟩
    first
    | infer_instance
    | constructor <;> intros <;> simp
  comp {F G H} f g := by
    letI := F.2.1
    letI := G.2.1
    letI := H.2.1
    letI : NatTrans.CommShift f.1 ℤ := f.2
    letI : NatTrans.CommShift g.1 ℤ := g.2
    refine ⟨f.1 ≫ g.1, ?_⟩
    first
    | infer_instance
    | exact?
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

def AdmitsTriangulation (C : Type*) [Category C] : Prop :=
  ∃ p : Preadditive C,
    letI := p
    ∃ z : HasZeroObject C,
      letI := z
      ∃ s : HasShift C ℤ,
        letI := s
        ∃ a : (∀ n : ℤ, (shiftFunctor C n).Additive),
          letI := a
          ∃ t : Pretriangulated C,
            letI := t
            IsTriangulated C

theorem main :
    ¬ (∀ (T : Type*) [Category T] [Preadditive T] [HasZeroObject T]
      [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
      [Pretriangulated T] [IsTriangulated T],
      @AdmitsTriangulation (ExactEndofunctor T) (exactEndofunctorCategory T)) := by
  sorry

end OMA.S_mo_258131
