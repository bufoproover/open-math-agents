import Mathlib

/-!
# Trees and spans of edge labels

Source: https://mathoverflow.net/questions/381990
Credit: @bufoproover

Let T be a finite rooted tree with m leaves. A leaf is a non-root vertex
with no children, so the one-vertex tree has no leaves. Label each edge by
xᵢ or −xᵢ, with i ranging over an arbitrary type of letters. For each leaf,
form the vector obtained by summing the signed labels on its unique path
from the root. Let V be the rational span of these vectors, with the
letters as a basis. If the letters on all edges are distinct, then dim V = m.

Suppose each letter occurs on at most k edges, where k is a positive
integer and both signs count toward the same letter. Is dim V ≥ m/k − r,
where division and subtraction are over the rationals and r is the largest
size of an edge-disjoint family of paths satisfying the following conditions?

(a) No internal vertex of one path is an ancestor of any vertex of another.
(b) Each path contains two distinct edges bearing the same letter,
    regardless of their signs.

The paths are simple and undirected with arbitrary endpoints. They may
share endpoints. An internal vertex is a vertex other than either endpoint,
and an ancestor of a vertex is a different vertex on its path from the root.
A family of size n is indexed by Fin n, and the empty family is allowed.
The theorem states the affirmative answer to the proposed bound.
-/

namespace OMA.S_mo_381990

open scoped BigOperators

variable {α ι : Type*}

def IsAncestor (G : SimpleGraph α) (root u v : α) : Prop :=
  u ≠ v ∧ ∃ p : G.Path root v, u ∈ p.1.support

def IsRootedLeaf (G : SimpleGraph α) (root v : α) : Prop :=
  v ≠ root ∧ ¬ ∃ w : α, G.Adj v w ∧ IsAncestor G root v w

noncomputable def pathSum [Fintype α] {G : SimpleGraph α}
    (label : G.edgeSet → ι × Bool) {u v : α} (p : G.Path u v) : ι →₀ ℚ := by
  classical
  letI : Fintype (↥G.edgeSet) := Fintype.ofFinite _
  exact ∑ e : G.edgeSet,
    if e.val ∈ p.1.edgeSet then
      Finsupp.single (label e).1 (if (label e).2 then (1 : ℚ) else -1)
    else 0

noncomputable def leafSpan [Fintype α] (G : SimpleGraph α) (root : α)
    (label : G.edgeSet → ι × Bool) : Submodule ℚ (ι →₀ ℚ) :=
  Submodule.span ℚ
    {z | ∃ v : α, IsRootedLeaf G root v ∧
      ∃ p : G.Path root v, z = pathSum label p}

noncomputable def maxPathFamilySize (G : SimpleGraph α) (root : α)
    (label : G.edgeSet → ι × Bool) : ℕ :=
  sSup {n : ℕ |
    ∃ (a b : Fin n → α) (p : ∀ i : Fin n, G.Path (a i) (b i)),
      (∀ i j : Fin n, i ≠ j →
        Disjoint (p i).1.edgeSet (p j).1.edgeSet ∧
        (∀ u v : α, u ∈ (p i).1.support → u ≠ a i → u ≠ b i →
          v ∈ (p j).1.support → ¬ IsAncestor G root u v)) ∧
      (∀ i : Fin n, ∃ e f : G.edgeSet, e ≠ f ∧
        e.val ∈ (p i).1.edgeSet ∧ f.val ∈ (p i).1.edgeSet ∧
        (label e).1 = (label f).1)}

variable [Fintype α]

theorem main : ∀ (G : SimpleGraph α) (_hTree : G.IsTree) (root : α)
    (label : G.edgeSet → ι × Bool) (k : ℕ) (_hk : 0 < k)
    (_hOccurrences : ∀ i : ι, Set.ncard {e : G.edgeSet | (label e).1 = i} ≤ k),
    let m := Set.ncard {v : α | IsRootedLeaf G root v}
    let r := maxPathFamilySize G root label
    (m : ℚ) / (k : ℚ) - (r : ℚ) ≤ (Module.finrank ℚ (leafSpan G root label) : ℚ) := by
  sorry

end OMA.S_mo_381990
