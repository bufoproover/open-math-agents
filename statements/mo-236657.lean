import Mathlib

/-!
# Regularity for a bipartite graph

Source: https://mathoverflow.net/questions/236657
Credit: @bufoproover

Let `G` be a simple bipartite graph with `2^n` vertices on each side. Suppose
every vertex has degree at most `2^t` and the total number of edges is strictly
greater than `2^(n + t - O(log n))`.

Is it true that for each `d > 0` there is a constant `h = h(d)` such that
every such graph has a subgraph `G₁` satisfying both conditions?

1. Every vertex whose degree in `G` is at least `2^(t - d log n)` belongs to `G₁`.
2. For every `s < t`, at most `2^(n - s + h log n)` vertices of `G₁` have
   degree at most `2^(t - s)` in `G₁`.

Here `n` is a positive integer, `log` is the base-two logarithm, and `t`, `d`,
`h`, and `s` are real. There is no lower bound on `s`. Each side is indexed
from `0` through `2^n - 1` in a separate copy of `Fin (2^n)`. The edge
hypothesis uses `C log n` for the `O(log n)` term, with an arbitrary fixed
nonnegative constant `C`; the same `h` works independently of `C`, `n`, `t`,
and `G`. Each edge is counted once. The subgraph need not be induced or
spanning, and the second condition counts retained vertices on both sides,
including any retained isolated vertices.
-/

namespace OMA.S_mo_236657

def Claim : Prop :=
    ∀ (d : ℝ), 0 < d →
      ∃ h : ℝ, ∀ (C : ℝ), 0 ≤ C → ∀ (n : ℕ), 0 < n →
        ∀ (t : ℝ) (G : SimpleGraph (Sum (Fin (2 ^ n)) (Fin (2 ^ n)))),
          G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) →
          (∀ v, ((G.neighborSet v).ncard : ℝ) ≤ Real.rpow 2 t) →
          Real.rpow 2 ((n : ℝ) + t - C * Real.logb 2 (n : ℝ)) <
            (G.edgeSet.ncard : ℝ) →
          ∃ G₁ : G.Subgraph,
            (∀ v, Real.rpow 2 (t - d * Real.logb 2 (n : ℝ)) ≤
              ((G.neighborSet v).ncard : ℝ) → v ∈ G₁.verts) ∧
            (∀ s : ℝ, s < t →
              (Set.ncard {v | v ∈ G₁.verts ∧
                ((G₁.neighborSet v).ncard : ℝ) ≤ Real.rpow 2 (t - s)} : ℝ) ≤
                Real.rpow 2 ((n : ℝ) - s + h * Real.logb 2 (n : ℝ)))


theorem main : Claim := by
  sorry

end OMA.S_mo_236657
