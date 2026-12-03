import Mathlib

/-!
# Under which conditions is the functor $i\mapsto N(I/i)$ flat?

Source: https://mathoverflow.net/questions/277590
Credit: @bufoproover

For a category `I`, consider the functor sending each object `i` to the
ordinary nerve `N(I/i)` of the slice category over `i`. On morphisms,
the slice functor acts by postcomposition. Under which conditions is the
comma category of arrows from `X` to this functor cofiltered for every
simplicial set `X`?

An object of the comma category is a pair `(i, α)` with
`α : X ⟶ N(I/i)`. A morphism from `(i, α)` to `(j, β)` is a morphism
`f : i ⟶ j` such that composing `α` with the nerve map induced by `f`
gives `β`. Cofilteredness includes nonemptiness. If the objects and
morphisms of `I` lie in `Type u` and `Type v`, respectively, then `X`
ranges over all simplicial sets with simplices in `Type (max u v)`.

The characterization is that this holds exactly when `I` is nonempty,
its object type is a subsingleton, and each of its hom-types is a
subsingleton. Equivalently, `I` is isomorphic to the terminal category.
-/

namespace OMA.S_mo_277590

open CategoryTheory

theorem main : ∀ (I : Type _) [Category I],
    CategoryTheory.RepresentablyFlat (CostructuredArrow.functor (𝟭 I) ⋙ nerveFunctor) ↔
      Nonempty I ∧ Subsingleton I ∧ (∀ i j : I, Subsingleton (i ⟶ j)) := by
  sorry

end OMA.S_mo_277590
