import Mathlib

/-!
# Weak to weak$^*$ continuity of the duality mapping

Source: https://mathoverflow.net/questions/291365
Credit: @bufoproover

Let X be a uniformly convex and uniformly smooth Banach space. For a real
exponent p > 1, let Jₚ be the duality map given by the subgradient of
F(x) = ‖x‖ᵖ / p. Which such spaces X have a weak-to-weak-star continuous
duality map Jₚ?

We use real scalars. At each x, Jₚ(x) is the unique continuous linear
functional f satisfying F(x) + f(y − x) ≤ F(y) for every y in X. Uniform
smoothness means that for every ε > 0 there is δ > 0 such that
‖x + y‖ + ‖x − y‖ ≤ 2 + ε‖y‖ whenever ‖x‖ = 1 and ‖y‖ ≤ δ.
Continuity is topological continuity on the whole space, not merely
sequential continuity or continuity on bounded sets.

The characterization is stated as a norm criterion: for each fixed p > 1,
Jₚ is weak-to-weak-star continuous if and only if for every h in X the
real-valued function x ↦ ‖x + h‖ᵖ − ‖x‖ᵖ is continuous for the weak topology
on X.

As background, the source cites Xu and Roach for norm-to-weak continuity in
the smooth and convex power-type-p setting, and Deutsch for the failure of
weak-to-weak-star continuity of J₂ on Lᵣ[0,1] when 1 < r < ∞ and r ≠ 2.
-/

namespace OMA.S_mo_291365

def IsUniformlySmooth (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : X, ‖x‖ = 1 → ‖y‖ ≤ δ →
      ‖x + y‖ + ‖x - y‖ ≤ 2 + ε * ‖y‖

theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [CompleteSpace X] [UniformConvexSpace X],
    IsUniformlySmooth X →
    ∀ (p : ℝ), 1 < p →
    ∀ (J : WeakSpace ℝ X → WeakDual ℝ X),
      (∀ (x : X) (f : WeakDual ℝ X),
        f = J (toWeakSpace ℝ X x) ↔
          ∀ y : X, Real.rpow ‖x‖ p / p + f (y - x) ≤ Real.rpow ‖y‖ p / p) →
      (Continuous J ↔
        ∀ h : X, Continuous (fun x : WeakSpace ℝ X =>
          let z := (toWeakSpace ℝ X).symm x
          Real.rpow ‖z + h‖ p - Real.rpow ‖z‖ p)) := by
  sorry

end OMA.S_mo_291365
