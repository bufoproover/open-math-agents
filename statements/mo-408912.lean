import Mathlib

/-!
# What is the smallest σ-algebra of reals that is closed under addition of sets?

Source: https://mathoverflow.net/questions/408912
Credit: @bufoproover

Identify the least σ-algebra on ℝ that contains every open subset of ℝ and
contains the pointwise sum A + B = {a + b | a ∈ A, b ∈ B} whenever it contains
both A and B. The question here is about all of ℝ with its usual topology and
addition, not about arbitrary perfect Polish groups.

The conjecture suggested in the source discussion is that this least σ-algebra
consists exactly of the σ-projective subsets of ℝ. The σ-projective sets give
an upper bound, so the remaining assertion is that every σ-algebra satisfying
the two conditions contains every σ-projective subset of ℝ.

For the σ-projective pointclass, take the least family of σ-algebras on the
finite powers of ℝ, each containing the open sets in the product topology,
and closed under images by the projections that drop the last coordinate.
The powers range over all n ≥ 0, with coordinates indexed from 0 to n − 1.
The σ-projective subsets of ℝ are read off at n = 1, identifying each real
with its one-coordinate tuple.
-/

namespace OMA.S_mo_408912

open scoped Pointwise

def sigmaProjective : MeasurableSpace ℝ :=
  MeasurableSpace.comap (fun x : ℝ => fun _ : Fin 1 => x)
    ((sInf {m : (n : ℕ) → MeasurableSpace (Fin n → ℝ) |
      (∀ n, borel (Fin n → ℝ) ≤ m n) ∧
      (∀ (n : ℕ) (S : Set (Fin (n + 1) → ℝ)),
        @MeasurableSet _ (m (n + 1)) S →
          @MeasurableSet _ (m n)
            (Set.image (fun x : Fin (n + 1) → ℝ => Fin.init x) S))}) 1)

theorem main :
    ∀ M : MeasurableSpace ℝ,
      (∀ U : Set ℝ, IsOpen U → @MeasurableSet ℝ M U) →
      (∀ A B : Set ℝ,
        @MeasurableSet ℝ M A → @MeasurableSet ℝ M B →
          @MeasurableSet ℝ M (A + B)) →
      sigmaProjective ≤ M := by
  sorry

end OMA.S_mo_408912
