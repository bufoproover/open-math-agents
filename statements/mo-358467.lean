import Mathlib

/-!
# Existence of a maximal rank CR Lie subalgebra

Source: https://mathoverflow.net/questions/358467
Credit: @bufoproover

Let `n` be a nonnegative integer and let `G` be a real Lie algebra of real
dimension `2n + 1`. Let `h` be a complex Lie subalgebra of the complexification
of `G`, of complex dimension `n + 1`, whose vector-space sum with its conjugate
is the whole complexification. When does `h` contain a complex Lie subalgebra
of complex dimension `n` whose intersection with its own conjugate is `{0}`?
The source also allows restricting to Lie algebras of compact Lie groups;
the criterion here treats the unrestricted question.

The complexification is written with the complex scalar factor first.
Conjugation acts by complex conjugation on that factor and by the identity
on `G`. Sums and intersections are expressed using the underlying real
subspaces, which does not change their sets of elements.

The criterion is that there exists a complex-linear functional on `h` that
is nonzero on some element of the intersection of `h` with its conjugate
and whose kernel is closed under the Lie bracket.
-/

namespace OMA.S_mo_358467

noncomputable def conjugateSubspace {G : Type*} [AddCommGroup G] [Module ℝ G]
    (H : Submodule ℂ (TensorProduct ℝ ℂ G)) : Submodule ℝ (TensorProduct ℝ ℂ G) :=
  (H.restrictScalars ℝ).map
    (TensorProduct.map Complex.conjAe.toLinearMap (LinearMap.id : G →ₗ[ℝ] G))

theorem main :
    ∀ (n : ℕ) (G : Type*) [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G],
      Module.finrank ℝ G = 2 * n + 1 →
      ∀ h : LieSubalgebra ℂ (TensorProduct ℝ ℂ G),
        Module.finrank ℂ h = n + 1 →
        h.toSubmodule.restrictScalars ℝ ⊔ conjugateSubspace h.toSubmodule = ⊤ →
        ((∃ k : LieSubalgebra ℂ (TensorProduct ℝ ℂ G),
          k ≤ h ∧ Module.finrank ℂ k = n ∧
            k.toSubmodule.restrictScalars ℝ ⊓ conjugateSubspace k.toSubmodule = ⊥) ↔
          ∃ f : h →ₗ[ℂ] ℂ,
            (∃ z : h, (z : TensorProduct ℝ ℂ G) ∈ conjugateSubspace h.toSubmodule ∧
              f z ≠ 0) ∧
            (∀ x y : h, f x = 0 → f y = 0 → f ⁅x, y⁆ = 0)) := by
  sorry

end OMA.S_mo_358467
