import Mathlib

/-!
# Does a constant-volume continuous deformation imply the existence of a volume-preserving continuous deformation?

Source: https://mathoverflow.net/questions/412026
Credit: @bufoproover

Let n be a positive integer, and let μ be n-dimensional Lebesgue measure on
Euclidean space ℝⁿ, with coordinates indexed by `Fin n`. Let B be a subset of
ℝⁿ homeomorphic, with its subspace topology, to the closed ball of radius one
centered at the origin.

Suppose Γ : B × [0,1] → ℝⁿ is jointly continuous, with Γ(x,0) = x for every
x in B. For each t in the closed real unit interval, including both endpoints,
suppose Γ(·,t) is a homeomorphism onto its image with the subspace topology
and μ(Γ(B,t)) = μ(B).

Must there be a jointly continuous Φ : B × [0,1] → ℝⁿ with Φ(x,0) = x for
every x in B, such that for every t in [0,1], the map Φ(·,t) is a
homeomorphism onto its image, Φ(B,t) = Γ(B,t), and for every Lebesgue-measurable
subset A of B, including B itself, the image Φ(A,t) is Lebesgue measurable
and μ(Φ(A,t)) = μ(A)? Measurability here is with respect to completed
Lebesgue measure, not just the Borel σ-algebra.

The source is chiefly interested in dimensions 2 and 3 without restricting
the general question to those dimensions. The theorem states the negative
answer to the general implication.
-/

namespace OMA.S_mo_412026

open MeasureTheory Set

theorem main :
    ¬ (∀ (n : ℕ), 0 < n →
      ∀ (B : Set (EuclideanSpace ℝ (Fin n))),
        Nonempty (↥B ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) →
        ∀ (Γ : ↥B × ↥unitInterval → EuclideanSpace ℝ (Fin n)),
          Continuous Γ →
          (∀ x : ↥B, Γ (x, 0) = x.val) →
          (∀ t : ↥unitInterval,
            let Γt := fun x : ↥B => Γ (x, t)
            IsHomeomorph (Set.rangeFactorization Γt) ∧ volume (Set.range Γt) = volume B) →
          ∃ Φ : ↥B × ↥unitInterval → EuclideanSpace ℝ (Fin n),
            Continuous Φ ∧
            (∀ x : ↥B, Φ (x, 0) = x.val) ∧
            ∀ t : ↥unitInterval,
              let Φt := fun x : ↥B => Φ (x, t)
              IsHomeomorph (Set.rangeFactorization Φt) ∧
              Set.range Φt = Set.range (fun x : ↥B => Γ (x, t)) ∧
              ∀ A : Set (EuclideanSpace ℝ (Fin n)), A ⊆ B →
                NullMeasurableSet A volume →
                let imageA := Φt '' ((fun x : ↥B => x.val) ⁻¹' A)
                NullMeasurableSet imageA volume ∧ volume imageA = volume A) := by
  sorry

end OMA.S_mo_412026
