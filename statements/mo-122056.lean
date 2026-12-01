import Mathlib

/-!
# On average length of sums of unit vectors in R^n

Source: https://mathoverflow.net/questions/122056
Credit: @bufoproover

For a given number of summands m, let A be an arbitrary set of k distinct
vectors of Euclidean norm one in R^n, with k = exp(c n) for a fixed real
c > 0. As in the comments, assume that the vectors in A sum to zero.
Choose an ordered m-tuple from A uniformly, allowing repetitions, and
let X be the Euclidean norm of its sum. Thus tuples are equally likely,
even when different tuples give the same sum.

The asymptotic convention is to consider every family indexed by natural
numbers in which m and n tend to infinity and m/k tends to zero, so that
k is much larger than m. The cardinality equality is taken literally.
Coordinates and tuple positions are indexed from zero by Fin n and
Fin m, respectively.

Is the variance of X little-o of sqrt(m)? If so, can the upper bound
be improved to order m^(1/4), interpreted as big-O?
-/

namespace OMA.S_mo_122056

open Filter
open scoped BigOperators Topology

noncomputable def sumLengthVariance {n : ℕ} (m : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  letI : MeasurableSpace (Fin m → ↥A) := ⊤
  ProbabilityTheory.variance
    (fun ω : Fin m → ↥A => ‖∑ i : Fin m, (ω i).val‖)
    (ProbabilityTheory.uniformOn Set.univ)

def Claim : Prop :=
    let holds := fun (rate : (ℕ → ℝ) → (ℕ → ℕ) → Prop) =>
      ∀ (c : ℝ), 0 < c →
      ∀ (m n : ℕ → ℕ) (A : (j : ℕ) → Finset (EuclideanSpace ℝ (Fin (n j)))),
        Tendsto m atTop atTop →
        Tendsto n atTop atTop →
        (∀ j, ((A j).card : ℝ) = Real.exp (c * (n j : ℝ))) →
        Tendsto (fun j => (m j : ℝ) / ((A j).card : ℝ)) atTop (𝓝 (0 : ℝ)) →
        (∀ j v, v ∈ A j → ‖v‖ = 1) →
        (∀ j, (∑ v ∈ A j, v) = 0) →
        rate (fun j => sumLengthVariance (m j) (A j)) m
    let littleO := holds (fun V m =>
      Asymptotics.IsLittleO atTop V (fun j => Real.sqrt (m j : ℝ)))
    littleO ∧ (littleO → holds (fun V m =>
      Asymptotics.IsBigO atTop V (fun j => Real.rpow (m j : ℝ) (1 / 4))))


theorem main : Claim := by
  sorry

end OMA.S_mo_122056
