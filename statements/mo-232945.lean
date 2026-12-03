import Mathlib

/-!
# Number of Hamiltonian paths in the Hoffman-Singleton graph/Moore graphs?

Source: https://mathoverflow.net/questions/232945
Credit: @bufoproover

Does anyone happen to know how many Hamiltonian paths are in the Hoffman-Singleton
graph, or have any idea on how I could count such paths?

Use five pentagons P_h and five pentagrams Q_k, with all cycle labels and
vertex labels in ℤ/5ℤ. Within P_h, the vertex labels of adjacent vertices
differ by ±1; within Q_k, they differ by ±2. Join vertex j of P_h to
vertex j + h*k of Q_k. There are no other edges.

An oriented Hamiltonian path is a bijective ordering of the 50 vertices,
indexed from 0 to 49, with an edge from position i to position i + 1 for
every i from 0 to 48. The endpoints are unrestricted, and no closing edge
is required. Count each ordering and its reversal as one path, with no
other identifications.

The theorem gives a way to compute the count by inclusion-exclusion.
For each subset S of the vertices, zero the rows and columns of the
adjacency matrix outside S, take its 49th power, and sum the entries
whose row and column both lie in S. Weight this sum by (-1)^(50 - |S|),
add over all subsets, including the empty and full subsets, and divide
the result by two.
-/

namespace OMA.S_mo_232945

open scoped BigOperators

abbrev Vertex := Bool × ZMod 5 × ZMod 5

def forwardEdge (u v : Vertex) : Prop :=
  (u.1 = false ∧ v.1 = false ∧ u.2.1 = v.2.1 ∧ v.2.2 = u.2.2 + 1) ∨
  (u.1 = true ∧ v.1 = true ∧ u.2.1 = v.2.1 ∧ v.2.2 = u.2.2 + 2) ∨
  (u.1 = false ∧ v.1 = true ∧ v.2.2 = u.2.2 + u.2.1 * v.2.1)

def hoffmanSingleton : SimpleGraph Vertex :=
  SimpleGraph.fromRel forwardEdge

def decidableAdj : DecidableRel hoffmanSingleton.Adj := by
  letI : DecidableRel forwardEdge := fun u v => by
    unfold forwardEdge
    infer_instance
  intro u v
  change Decidable ((SimpleGraph.fromRel forwardEdge).Adj u v)
  exact decidable_of_iff _ (SimpleGraph.fromRel_adj ..).symm

def maskedAdjMatrix (s : Finset Vertex) : Matrix Vertex Vertex ℤ := by
  letI : DecidableRel hoffmanSingleton.Adj := decidableAdj
  exact Matrix.of fun u v =>
    if u ∈ s ∧ v ∈ s then SimpleGraph.adjMatrix ℤ hoffmanSingleton u v else 0

def OrientedHamiltonianPath : Type :=
  {e : Fin 50 ≃ Vertex //
    ∀ i : Fin 49, hoffmanSingleton.Adj (e i.castSucc) (e i.succ)}

theorem main :
    (↑(Nat.card OrientedHamiltonianPath / 2) : ℤ) =
      (∑ s ∈ (Finset.univ : Finset Vertex).powerset,
        (-1 : ℤ) ^ (50 - s.card) *
          (∑ u ∈ s, ∑ v ∈ s, (maskedAdjMatrix s ^ 49) u v)) / 2 := by
  sorry

end OMA.S_mo_232945
