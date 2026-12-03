import Mathlib

/-!
# An injection from curve to projective plane is subscheme inclusion

Source: https://mathoverflow.net/questions/326343
Credit: @bufoproover

Let `X` be a connected scheme with a morphism `π : X ⟶ Spec ℂ` of finite
type and relative dimension one. Finite type means locally of finite type
and quasi-compact. The base is the spectrum of a field, so relative
dimension one means that the Krull dimension of the unique fiber, namely
`X`, is one.

Let `f : X ⟶ ℙ²_ℂ` be a morphism over `Spec ℂ` that is injective on the
underlying topological spaces, not just on closed points. The projective
plane is the Proj of the polynomial ring over `ℂ` in three variables
indexed by `Fin 3`, with the total-degree grading and the structure
morphism induced by the inclusion of constants into degree zero.

Chevalley's theorem gives a finite disjoint union of locally closed
subsets describing `f(X)`. Is `f(X)` itself locally closed? The affirmative
statement says that the set-theoretic image is the intersection of an open
subset and a closed subset in the Zariski topology of `ℙ²_ℂ`. It does not
assert that `f` is an immersion.
-/

namespace OMA.S_mo_326343

open CategoryTheory AlgebraicGeometry

noncomputable def complexProjectivePlane : Over (Spec (CommRingCat.of ℂ)) := by
  let G := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ
  letI : GradedAlgebra G := MvPolynomial.gradedAlgebra
  letI : CommRing ↥(G 0) := SetLike.GradeZero.instCommRing G
  letI : Algebra ℂ ↥(G 0) := SetLike.GradeZero.instAlgebra G
  exact Over.mk
    (Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ↥(G 0))))

theorem main : ∀ (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of ℂ)),
    ConnectedSpace ↥X →
    LocallyOfFiniteType π →
    QuasiCompact π →
    topologicalKrullDim ↥X = 1 →
    ∀ (f : X ⟶ complexProjectivePlane.left),
      f ≫ complexProjectivePlane.hom = π →
      Function.Injective (fun x : X => f.base x) →
      IsLocallyClosed (Set.range (fun x : X => f.base x)) := by
  sorry

end OMA.S_mo_326343
