import Mathlib

/-!
# Connected set of vertices having large boundary in a subset?

Source: https://mathoverflow.net/questions/370527
Credit: @bufoproover

Let Γ = (V, E) be a connected finite simple undirected graph in which every
vertex has degree at least 2. Let Γ' = (V, E') be a graph on the same vertex
set with E ⊆ E', where every vertex has degree at least 4 in Γ'. Edge
inclusion allows equality, and degree counts distinct neighbors.

Is there an absolute real constant ε > 0 such that for every such pair there
is a subset V' of V whose induced subgraph in Γ' is connected and whose
external vertex boundary in Γ has size at least ε times |V|? The boundary
counts each vertex outside V' once if it is adjacent in Γ to at least one
vertex of V'. Connectivity requires V' to be nonempty, and the positive
boundary bound forces it to be proper. If the answer is negative, the source
asks for counterexamples.
-/

namespace OMA.S_mo_370527

def externalBoundary {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | v ∉ S ∧ ∃ w ∈ S, G.Adj v w}

theorem main :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (V : Type*) [Finite V] (G G' : SimpleGraph V),
        G.Connected →
        G ≤ G' →
        (∀ v : V, 2 ≤ (G.neighborSet v).ncard) →
        (∀ v : V, 4 ≤ (G'.neighborSet v).ncard) →
        ∃ S : Set V, (G'.induce S).Connected ∧
          ε * (Nat.card V : ℝ) ≤ ((externalBoundary G S).ncard : ℝ) := by
  sorry

end OMA.S_mo_370527
