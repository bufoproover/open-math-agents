import Mathlib

/-!
# Does high min degree and high odd girth imply near bipartiteness?

Source: https://mathoverflow.net/questions/160801
Credit: @bufoproover

Motivated by the bipartiteness theorem of Andrásfai, Erdős, and Sós at the
minimum-degree threshold 2n/k, the source asks whether the conclusion degrades
gracefully: if the minimum degree is at least n/(100k), can one delete a small
number of vertices or edges to make the graph bipartite? The follow-up asks
whether O(n/k) vertex deletions suffice.

Here G is a finite simple undirected graph on n vertices, and k is a positive
integer. Odd girth at least k means that every odd cycle has length at least k;
a graph with no odd cycles satisfies this condition for every k. The degree
threshold is interpreted without rounding: every vertex has degree d with
n ≤ 100 * k * d.

The vertex-deletion bound asks for one natural-number constant C independent of
n, k, and G. A solution is a set S of vertices with k * |S| ≤ C * n such that
the graph induced by the vertices outside S is bipartite.
-/

namespace OMA.S_mo_160801

def Claim : Prop :=
    ∃ C : ℕ,
      ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (k : ℕ), 0 < k →
        (∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → k ≤ p.length) →
        (∀ v : V, Fintype.card V ≤ 100 * k * G.degree v) →
        ∃ S : Finset V,
          k * S.card ≤ C * Fintype.card V ∧
            (G.induce ((S : Set V)ᶜ)).IsBipartite


theorem main : Claim := by
  sorry

end OMA.S_mo_160801
