import Mathlib

/-!
# Can any projective variety be covered by a single affine variety?

Source: https://mathoverflow.net/questions/269461
Credit: @bufoproover

Let k be an algebraically closed field. A variety over k is an integral scheme
whose structure morphism to Spec k is separated and of finite type. Such a
variety X is projective if it admits a closed immersion over k into projective
n-space over k for some natural number n, including zero. Projective n-space
is the Proj of the polynomial ring over k on n + 1 variables indexed from
0 to n, graded by total degree.

Does every projective variety X over k admit a surjective morphism Y → X
from a single affine k-scheme Y? The assertion is affirmative. Surjectivity
is on all scheme points, and the morphism must commute with the structure maps
to Spec k. No irreducibility, finite-type, or dimension condition is imposed on Y.
-/

namespace OMA.S_mo_269461

open AlgebraicGeometry CategoryTheory

noncomputable def projectiveSpaceOver (k : Type*) [Field k] (n : ℕ) :
    Over (Spec (CommRingCat.of k)) := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := by
    apply MvPolynomial.gradedAlgebra
  exact Over.mk
    (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
      Spec.map (CommRingCat.ofHom
        ((GradedRing.projZeroRingHom'
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).comp MvPolynomial.C)))

theorem main :
    ∀ (k : Type*) [Field k] [IsAlgClosed k]
      (X : Scheme) (pX : X ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.IsIntegral X →
      IsSeparated pX →
      LocallyOfFiniteType pX →
      QuasiCompact pX →
      (∃ (n : ℕ) (i : X ⟶ (projectiveSpaceOver k n).left),
        IsClosedImmersion i ∧ i ≫ (projectiveSpaceOver k n).hom = pX) →
      ∃ (Y : Scheme) (pY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsAffine Y ∧ AlgebraicGeometry.Surjective f ∧ f ≫ pX = pY := by
  sorry

end OMA.S_mo_269461
