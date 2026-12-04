import Mathlib

/-!
# Is the simplicial objects functor a comonad?

Source: https://mathoverflow.net/questions/306648
Credit: @bufoproover

Let Δ be the ordinary simplex category, with objects [n] = {0, …, n}
for all natural numbers n, and order-preserving maps as morphisms. There
is no empty ordinal in Δ. Let Cat be the category of small categories
and functors, with a fixed arbitrary universe for their objects and
morphisms. The endofunctor T sends C to the functor category [Δᵒᵖ, C]
and acts on functors by postcomposition.

Can one choose a natural counit η : T ⟶ Id and a natural
comultiplication μ : T ⟶ T ⋙ T satisfying both counit laws and
coassociativity as equalities? The aim is to obtain the canonical
resolution whose levels are iterated categories of simplicial objects.
The proposed diagonal and adjunction are a suggested construction, not
additional comonad axioms: a right adjoint to μ at C would have type
T(T(C)) ⟶ T(C), whereas η at C has type T(C) ⟶ C.

The statement gives the negative answer for this fixed endofunctor.
-/

namespace OMA.S_mo_306648

open CategoryTheory

def simplicialObjects.{u} : Cat.{u, u} ⥤ Cat.{u, u} where
  obj C := Cat.of (SimplicialObject C)
  map {C D} F :=
    ((CategoryTheory.Functor.whiskeringRight (SimplexCategoryᵒᵖ) C D).obj
      F.toFunctor).toCatHom
  map_id C := by rfl
  map_comp F G := by rfl

theorem main : ¬ ∃ G : CategoryTheory.Comonad Cat, G.toFunctor = simplicialObjects := by
  sorry

end OMA.S_mo_306648
