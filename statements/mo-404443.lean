import Mathlib

/-!
# Is an entire function ℂⁿ → ℂ a composition of polynomials, univariate entire functions and integrals?

Source: https://mathoverflow.net/questions/404443
Credit: @bufoproover

Let S be a set of entire functions ℂⁿ → ℂ. Enlarge S by taking polynomial
combinations of its elements, composing its elements on the outside with
entire functions ℂ → ℂ, and applying integration from zero. Starting with
S = {π₁, …, πₙ}, can every entire function ℂⁿ → ℂ be reached in finitely
many steps?

The dimension n is a positive integer, and `Fin n` indexes the coordinate
projections from zero instead of one. Entire means complex differentiable
everywhere. Polynomial combinations use complex coefficients and any finite
number of inputs, including zero inputs for constants. For the integration
operation, choose any coordinate i, hold all other coordinates fixed, and
integrate in that coordinate along the straight segment from 0 to its current
value. A function is reached if it equals a function at some finite stage:
stage zero consists of the projections, and each subsequent stage retains
the previous stage and adds the results of applying one allowed operation
to inputs from that stage. No limits of stages are allowed.

The negative answer suggested in the source discussion is stated as the
negation of reachability for every entire function in every positive dimension.
-/

namespace OMA.S_mo_404443

open MeasureTheory

noncomputable def coordinateIntegral {n : ℕ} (i : Fin n)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  z i * (∫ t in (0 : ℝ)..1, f (Function.update z i ((t : ℂ) * z i)))

noncomputable def stage (n : ℕ) : ℕ → Set ((Fin n → ℂ) → ℂ)
  | 0 => {f | ∃ i : Fin n, f = (fun z => z i)}
  | r + 1 =>
      let S := stage n r
      {f | f ∈ S ∨
        (∃ (m : ℕ) (p : MvPolynomial (Fin m) ℂ)
            (g : Fin m → (Fin n → ℂ) → ℂ),
          (∀ j, g j ∈ S) ∧ f = (fun z => MvPolynomial.eval (fun j => g j z) p)) ∨
        (∃ (g : (Fin n → ℂ) → ℂ) (h : ℂ → ℂ),
          g ∈ S ∧ Differentiable ℂ h ∧ f = h ∘ g) ∨
        (∃ (i : Fin n) (g : (Fin n → ℂ) → ℂ),
          g ∈ S ∧ f = coordinateIntegral i g)}

theorem main :
    ¬ (∀ n : ℕ, 0 < n → ∀ f : (Fin n → ℂ) → ℂ,
      Differentiable ℂ f → ∃ r : ℕ, f ∈ stage n r) := by
  sorry

end OMA.S_mo_404443
