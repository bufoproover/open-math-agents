import Mathlib

/-!
# Sum of variables uniformly distributed on a circle: a cyclic property

Source: https://mathoverflow.net/questions/392723
Credit: @bufoproover

Start at the origin and take `n ≥ 1` steps of positive lengths
`a₁, …, aₙ` in independent directions uniform on the unit circle. For a
positive threshold `b`, let `W(b; a₁, …, aₙ)` be the probability that the
Euclidean norm of the endpoint is strictly less than `b`. The uniform law
is the spherical measure induced by Euclidean volume, normalized to have
mass one, and independence is represented by a finite product measure.

For positive `a₀, …, aₙ`, the source asks for a direct proof that the cyclic
sum of the `W(aᵢ; aᵢ₊₁, …, aᵢ₊ₙ)` is one. The index `i` runs from `0`
through `n`, and the step indices are taken modulo `n + 1`. The intended
Weyl identity holds for `n ≥ 2` and also for one step with unequal lengths.
When `n = 1` and `a₀ = a₁`, both strict probabilities are zero. The statement
retains this case by specifying exactly when the sum is one.

The source also asks whether these probabilities can be realized by
disjoint and exhaustive events. Here the events are measurable subsets of
the common sample space of `n + 1` independent planar directions, their
union is the whole space, and the probability of event `i` is the `i`th
cyclic term. They are not required to be the events obtained by omitting
direction `i`.

For the higher-dimensional follow-up, write `W_d` for the same strict
probability with directions uniform on the unit sphere in Euclidean
dimension `d`. The weighted extension stated here, for `d > 2` and the same
nonexceptional lengths, is that the cyclic sum with weights `aᵢ^(2-d)`
equals the expectation of `‖∑ᵢ aᵢ Uᵢ‖^(2-d)` for all `n + 1` steps.
The power is an integer power, taken to be zero at a zero endpoint for
this negative exponent, and the expectation is finite.
-/

namespace OMA.S_mo_392723

open MeasureTheory
open scoped BigOperators

abbrev RSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Direction (d : ℕ) := ↥(Metric.sphere (0 : RSpace d) 1)

noncomputable def sphereLaw (d : ℕ) : Measure (Direction d) :=
  let μ := (volume : Measure (RSpace d)).toSphere
  (μ Set.univ)⁻¹ • μ

noncomputable def walkLaw (d n : ℕ) : Measure (Fin n → Direction d) :=
  Measure.pi (fun _ : Fin n => sphereLaw d)

noncomputable def endpoint (d : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (u : Fin n → Direction d) : RSpace d :=
  ∑ j : Fin n, a j • (u j : RSpace d)

noncomputable def W (d : ℕ) {n : ℕ} (b : ℝ) (a : Fin n → ℝ) : ℝ :=
  (walkLaw d n).real {u | ‖endpoint d a u‖ < b}

noncomputable def cyclicW (d : ℕ) {n : ℕ} (a : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : ℝ :=
  W d (a i) (fun j : Fin n => a (i + j.succ))

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (a : Fin (n + 1) → ℝ), (∀ i, 0 < a i) →
      let nonexceptional : Prop := 1 < n ∨ ∃ i j : Fin (n + 1), a i ≠ a j
      let w := cyclicW 2 a
      ((∑ i, w i) = 1 ↔ nonexceptional) ∧
        ((∃ E : Fin (n + 1) → Set (Fin (n + 1) → Direction 2),
            (∀ i, MeasurableSet (E i)) ∧
            Pairwise (fun i j => Disjoint (E i) (E j)) ∧
            (⋃ i, E i) = Set.univ ∧
            (∀ i, (walkLaw 2 (n + 1)).real (E i) = w i)) ↔ nonexceptional) ∧
        (nonexceptional → ∀ (d : ℕ), 2 < d →
          let p : ℤ := 2 - (d : ℤ)
          let f : (Fin (n + 1) → Direction d) → ℝ :=
            fun u => ‖endpoint d a u‖ ^ p
          Integrable f (walkLaw d (n + 1)) ∧
            (∑ i, (a i) ^ p * cyclicW d a i) =
              (∫ u, f u ∂(walkLaw d (n + 1)))) := by
  sorry

end OMA.S_mo_392723
