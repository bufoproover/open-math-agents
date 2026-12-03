import Mathlib

/-!
# About quotient of categories and free categories

Source: https://mathoverflow.net/questions/281351
Credit: @bufoproover

The motivating example is the coequalizer of two functors between small
categories: take the coequalizer of their underlying graph maps, form the free
category on that graph, and impose the relations that make the images of the
original identities and composites agree with the identities and composites in
the quotient.

For the general question, let F : D ⥤ C be left adjoint to G : C ⥤ D, with
unit η and counit ε, and suppose G is faithful. Fix B in C and I in D. The
epimorphism q is taken to have type G(B) ⟶ I in D, so that the factorization
of G(h) through q is well typed. For each X in C, a morphism h : B ⟶ X is
q-admissible if there is a unique k : I ⟶ G(X) with q ≫ k = G(h).
Equivalently, by adjunction, there is a unique h' : F(I) ⟶ X with
q ≫ η_I ≫ G(h') = G(h). Conversely, for such an h', the corresponding h
is unique by faithfulness of G. Here f ≫ g means first f, then g.

When is the functor sending X to the set of q-admissible morphisms B ⟶ X
representable? The functor is covariant, acting by postcomposition, so
representability means a natural isomorphism with C(Q, −) for some Q in C.
The criterion is that the pushout of ε_B : F(G(B)) ⟶ B along
F(q) : F(G(B)) ⟶ F(I) exists in C.
-/

namespace OMA.S_mo_281351

open CategoryTheory CategoryTheory.Limits

def admissibleMaps.{v, w, u, z} {C : Type u} {D : Type z}
    [Category.{v} C] [Category.{w} D] (G : C ⥤ D)
    {B : C} {I : D} (q : G.obj B ⟶ I) [Epi q] : C ⥤ Type v where
  obj X := { h : B ⟶ X // ∃! k : I ⟶ G.obj X, q ≫ k = G.map h }
  map f := TypeCat.ofHom fun h => ⟨h.val ≫ f, by
    obtain ⟨k, hk, _⟩ := h.property
    have hcomp : q ≫ (k ≫ G.map f) = G.map (h.val ≫ f) := by
      rw [← Category.assoc, hk, G.map_comp]
    refine ⟨k ≫ G.map f, hcomp, ?_⟩
    intro l hl
    exact (cancel_epi q).mp (hl.trans hcomp.symm)⟩
  map_id X := by
    ext h <;> simp
  map_comp f g := by
    ext h <;> simp [Category.assoc]

variable {C : Type*} {D : Type*} [Category C] [Category D]

theorem main :
    ∀ (F : D ⥤ C) (G : C ⥤ D) (adj : F ⊣ G) [G.Faithful]
      (B : C) (I : D) (q : G.obj B ⟶ I) [Epi q],
      (admissibleMaps G q).IsCorepresentable ↔
        HasPushout (adj.counit.app B) (F.map q) := by
  sorry

end OMA.S_mo_281351
