import Mathlib

/-!
# Algorithm for finding the fewest cartesian products to partition a set of points

Source: https://mathoverflow.net/questions/227120
Credit: @bufoproover

Given two arbitrary finite axes and a set of points on their Cartesian product,
can an algorithm partition the point set into the fewest Cartesian products of
subsets of the two axes? The axes need not be ordered, and the subsets need not
be intervals. Each point in the input must belong to exactly one part, and no
point outside the input may belong to any part. Each part is nonempty. For a
Boolean function on the two axes, the input point set consists of exactly the
pairs on which the function is true.

Axes of sizes m and n are labelled by the natural numbers less than m and n,
respectively, starting at zero. Either axis may be empty. The input lists the
points, and the output lists pairs of factor subsets. A list encoding a set
ignores order and repetitions, but the output must list each product part only
once. The empty point set has the empty partition. The objective counts product
parts, not the sizes of their factors.

The source asks whether a good enough solution can be found if an exact minimum
cannot be found. No running-time bound or approximation threshold is specified;
the affirmative statement below asks for a total computable algorithm that
finds an exact minimum, so the fallback is not needed.
-/

namespace OMA.S_mo_227120

def IsProductPartition (m n : ℕ) {s : Finset (ℕ × ℕ)}
    (P : Finpartition s) : Prop :=
  ∀ t ∈ P.parts, ∃ a b : Finset ℕ,
    a ⊆ Finset.range m ∧ b ⊆ Finset.range n ∧ t = a.product b

theorem main :
    ∃ solve : (ℕ × ℕ × List (ℕ × ℕ)) → List (List ℕ × List ℕ),
      Computable solve ∧
        ∀ (m n : ℕ) (points : List (ℕ × ℕ)),
          points.toFinset ⊆ (Finset.range m).product (Finset.range n) →
          let factors := solve (m, n, points)
          let blocks := factors.map (fun r => r.1.toFinset.product r.2.toFinset)
          (∀ r ∈ factors,
            r.1.toFinset ⊆ Finset.range m ∧ r.2.toFinset ⊆ Finset.range n) ∧
          blocks.Nodup ∧
          ∃ P : Finpartition points.toFinset,
            P.parts = blocks.toFinset ∧
            ∀ Q : Finpartition points.toFinset,
              IsProductPartition m n Q → P.parts.card ≤ Q.parts.card := by
  sorry

end OMA.S_mo_227120
