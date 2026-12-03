import Mathlib

/-!
# Krull dimension of schemes locally of finite type over PID

Source: https://mathoverflow.net/questions/331271
Credit: @bufoproover

Let R be a commutative ring with identity that is a principal ideal domain but
not a discrete valuation ring. Let X be an integral scheme with a structure
morphism X ⟶ Spec R that is locally of finite type. Can the Krull dimension of
the ring of global sections 𝒪_X(X) exceed the Krull dimension of X? Without the
hypotheses on X, the proposed inequality can fail.

A PID is an integral domain in which every ideal is principal. A DVR is a local
PID that is not a field, so fields are allowed as R. Integral means nonempty,
irreducible, and reduced. Local finite type is a condition on the given
morphism; no quasi-compactness or separatedness is assumed.

The dimension of the global sections ring is measured by chains of prime
ideals, and the dimension of X by chains of irreducible closed subsets of its
underlying space. Chain length counts strict inclusions, so a singleton chain
has length zero. The statement gives the negative answer: the dimension of the
global sections ring is at most the dimension of X for every such morphism.
-/

namespace OMA.S_mo_331271

open AlgebraicGeometry CategoryTheory

theorem main :
    ∀ (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R],
      ¬ IsDiscreteValuationRing R →
      ∀ (X : Scheme) [AlgebraicGeometry.IsIntegral X]
        (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f],
        ringKrullDim ↥(X.presheaf.obj (Opposite.op (⊤ : X.Opens))) ≤
          topologicalKrullDim ↥X := by
  sorry

end OMA.S_mo_331271
