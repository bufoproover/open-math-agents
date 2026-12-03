import Mathlib

/-!
# Is existence of this graph consistent with ZFC?

Source: https://mathoverflow.net/questions/426574
Credit: @bufoproover

Is it consistent with ZFC that there exists a graph with the following
properties? The affirmative answer is stated by asking for a witness in
Mathlib's ZFC set universe, `ZFSet`.

The vertices are ordered triples `(n, x, i)`, where `n` is a natural number
starting at zero, `x` is a set called the value, and `i` is a set called the
separation factor. The vertex set is coded by nested ordered pairs, using
von Neumann naturals for the decorations. Each edge is an ordered pair
directed from a child to its parent. There are no directed cycles, each
vertex has at most one parent, and the graph is connected when directions
are ignored.

The decoration `n` of a vertex is the maximum length of a directed path
ending at that vertex. Length counts edges, equivalently the vertices
strictly below the endpoint. The length-zero path consists of the endpoint
alone. For each natural number `k < n` there must be a path of length `k`
ending at the vertex, with these paths chosen to be pairwise vertex-disjoint
away from the endpoint. Every natural number occurs as a decoration.

The value of a parent is the power set of the value of its child. The
separation factor of a vertex is exactly the set of decorations of its
strict ancestors, namely the vertices reached by one or more parent edges.
-/

namespace OMA.S_mo_426574

abbrev Node := ℕ × ZFSet.{0} × ZFSet.{0}

noncomputable def natCode (n : ℕ) : ZFSet.{0} :=
  Ordinal.toZFSet (n : Ordinal.{0})

noncomputable def nodeCode (a : Node) : ZFSet.{0} :=
  ZFSet.pair (natCode a.1) (ZFSet.pair a.2.1 a.2.2)

abbrev Nodes (V : ZFSet.{0}) := {a : Node // nodeCode a ∈ V}

def parentGraph (V E : ZFSet.{0}) : Digraph (Nodes V) where
  Adj a b := ZFSet.pair (nodeCode a.val) (nodeCode b.val) ∈ E

def PathBelow {α : Type*} (G : Digraph α) (a : α) (p : List α) : Prop :=
  (a :: p).Nodup ∧ List.IsChain (fun parent child => G.Adj child parent) (a :: p)

theorem main :
    ∃ V E : ZFSet.{0},
      let G := parentGraph V E
      (∀ z ∈ V, ∃ a : Node, nodeCode a = z) ∧
      E ⊆ ZFSet.prod V V ∧
      (∀ a : Nodes V, ¬ Relation.TransGen G.Adj a a) ∧
      (∀ a b c : Nodes V, G.Adj a b → G.Adj a c → b = c) ∧
      (∀ a b : Nodes V, Relation.ReflTransGen (Relation.SymmGen G.Adj) a b) ∧
      (∀ a : Nodes V,
        (∃ p : List (Nodes V), PathBelow G a p ∧ p.length = a.val.1) ∧
        (∀ p : List (Nodes V), PathBelow G a p → p.length ≤ a.val.1)) ∧
      (∀ a : Nodes V,
        ∃ p : Fin a.val.1 → List (Nodes V),
          (∀ k, PathBelow G a (p k) ∧ (p k).length = k.val) ∧
          Pairwise (fun j k => List.Disjoint (p j) (p k))) ∧
      (∀ n : ℕ, ∃ a : Nodes V, a.val.1 = n) ∧
      (∀ a b : Nodes V, G.Adj a b → b.val.2.1 = ZFSet.powerset a.val.2.1) ∧
      (∀ (a : Nodes V) (z : ZFSet.{0}), z ∈ a.val.2.2 ↔
        ∃ b : Nodes V, Relation.TransGen G.Adj a b ∧ z = natCode b.val.1) := by
  sorry

end OMA.S_mo_426574
