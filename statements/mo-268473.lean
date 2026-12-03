import Mathlib

/-!
# A gradient trajectory connecting boundary components in an annulus

Source: https://mathoverflow.net/questions/268473
Credit: @bufoproover

Let C be the closed annulus in the Euclidean plane given by
1 ≤ x² + y² ≤ 2. Let f be a smooth real-valued function on C, understood as
the restriction of a function smooth on an open neighborhood of C. Use the
Euclidean gradient. Assume every zero of the gradient in C lies in its
interior and is an isolated local minimum: it is a local minimum relative
to C and is isolated in the set of gradient zeros in C.

Then there is a gradient trajectory of f joining the two boundary circles.
This means a curve on a compact real interval [a, b] with a < b that stays
in C and has velocity equal to the gradient of f at every time, with
derivatives taken within the interval at its endpoints. Its endpoints lie
on x² + y² = 1 and x² + y² = 2, in either order.
-/

namespace OMA.S_mo_268473

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def annulus : Set Plane :=
  {p | ‖p‖ ^ (2 : ℕ) ∈ Set.Icc (1 : ℝ) 2}

def criticalSet (f : Plane → ℝ) : Set Plane :=
  {p | p ∈ annulus ∧ gradient f p = 0}

theorem main :
    ∀ (U : Set Plane) (f : Plane → ℝ),
      IsOpen U →
      annulus ⊆ U →
      ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f U →
      criticalSet f ⊆ interior annulus →
      (∀ p ∈ criticalSet f, IsLocalMinOn f annulus p) →
      DiscreteTopology ↥(criticalSet f) →
      ∃ (a b : ℝ) (γ : ℝ → Plane),
        a < b ∧
        Set.MapsTo γ (Set.Icc a b) annulus ∧
        IsIntegralCurveOn γ (fun _ => gradient f) (Set.Icc a b) ∧
        ((‖γ a‖ ^ (2 : ℕ) = 1 ∧ ‖γ b‖ ^ (2 : ℕ) = 2) ∨
         (‖γ a‖ ^ (2 : ℕ) = 2 ∧ ‖γ b‖ ^ (2 : ℕ) = 1)) := by
  sorry

end OMA.S_mo_268473
