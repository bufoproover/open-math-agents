import Mathlib

/-!
# A Hartogs-type criterion for flatness

Source: https://mathoverflow.net/questions/236664
Credit: @bufoproover

Let U be a smooth, affine, connected variety over ℂ, and let V be an open
subvariety of U whose complement has codimension at least two. Let Y be a
smooth, quasi-affine, connected variety over ℂ with trivial Weil divisor
class group, and let f : V → Y be smooth and surjective. Is the induced
morphism U → Spec 𝒪(Y) flat? The source notes that the answer is positive
if dim Y < 2, and asks whether flatness follows if Y is assumed affine or
if 𝒪(Y) is assumed to be a unique factorization domain. The expected
negative answers are stated as three counterexample existence claims,
retaining the original hypotheses in both variants.

Varieties are taken as schemes over Spec ℂ, and f commutes with the
structure maps. Surjectivity is on scheme points. Quasi-affineness is
expressed by quasi-compactness and the requirement that the canonical map
Y → Spec 𝒪(Y) be an open immersion. A point has codimension equal to the
Krull dimension of its local ring; every point outside V must have
codimension at least two, so the empty complement is allowed. Triviality
of the Weil divisor class group means that every integer cycle supported
at codimension-one points is the divisor of a nonzero rational function.

Here 𝒪(Y) is the ring of global sections. The induced morphism is the
unique extension to U of the composite V → Y → Spec 𝒪(Y). A
counterexample must exhibit this extension and show that it is not flat.
-/

namespace OMA.S_mo_236664

open AlgebraicGeometry CategoryTheory

noncomputable def HasTrivialWeilClassGroup (Y : Scheme)
    [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y] : Prop :=
  ∀ D : AlgebraicCycle Y ℤ,
    (∀ y : ↥Y, ringKrullDim ↥(Y.presheaf.stalk y) ≠ 1 → D y = 0) →
      ∃ r : ↥(Y.functionField), r ≠ 0 ∧
        ∀ y : ↥Y, Scheme.ord (X := Y) r y = D y

noncomputable def HasNonflatExtension (targetCondition : Scheme.{0} → Prop) : Prop :=
  ∃ (U Y : Scheme.{0})
    (u : U ⟶ Spec (CommRingCat.of ℂ))
    (y : Y ⟶ Spec (CommRingCat.of ℂ))
    (V : U.Opens) (f : V.toScheme ⟶ Y)
    (g : U ⟶ Spec (Y.presheaf.obj (Opposite.op ⊤))),
    IsAffine U ∧ ConnectedSpace ↥U ∧ Smooth u ∧
    (CompactSpace ↥Y ∧ IsOpenImmersion Y.toSpecΓ) ∧
    ConnectedSpace ↥Y ∧ Smooth y ∧
    (∃ (hI : AlgebraicGeometry.IsIntegral Y) (hN : IsLocallyNoetherian Y),
      @HasTrivialWeilClassGroup Y hI hN) ∧
    targetCondition Y ∧
    (∀ x : ↥U, x ∉ V → 2 ≤ ringKrullDim ↥(U.presheaf.stalk x)) ∧
    (f ≫ y = V.ι ≫ u) ∧ Smooth f ∧ Surjective f ∧
    (V.ι ≫ g = f ≫ Y.toSpecΓ) ∧ ¬ Flat g

theorem main :
    HasNonflatExtension (fun _ => True) ∧
    HasNonflatExtension IsAffine ∧
    HasNonflatExtension (fun Y =>
      IsDomain ↥(Y.presheaf.obj (Opposite.op ⊤)) ∧
      UniqueFactorizationMonoid ↥(Y.presheaf.obj (Opposite.op ⊤))) := by
  sorry

end OMA.S_mo_236664
