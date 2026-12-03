import Mathlib

/-!
# An inequality on graph with blocks

Source: https://mathoverflow.net/questions/265658
Credit: @bufoproover

Let G be a finite, nonempty, connected simple graph. A cut vertex is a vertex
whose deletion leaves two remaining vertices with no path between them.
In particular, deleting the only vertex does not produce a cut vertex.
A block is a maximal connected induced subgraph with no cut vertex of its
own. This includes a bridge with its endpoints and, for a one-vertex graph,
the singleton block.

Let G have n vertices and exactly k blocks B₁, …, Bₖ, with nᵢ vertices
in Bᵢ. The blocks are listed once each, with no omissions, and `Fin k`
indexes the source indices 1 through k. The vertex counts satisfy
n = 1 + ∑ᵢ (nᵢ − 1). Let tᵢ count the vertices of Bᵢ that are cut vertices
of G, not of Bᵢ.

What relation holds between n, the nᵢ, and the tᵢ? For which combinations
of the nᵢ and tᵢ arising from such a graph does the strict inequality
∑ᵢ 2^(tᵢ) (nᵢ − tᵢ)^(2.81) < n^(2.81) hold? All sums run over the
entire block list. The differences in the inequality are nonnegative
vertex counts, and the real exponent is exactly 281/100.

Either question may be answered. The first alternative gives a relation
by characterizing realizable data. The second gives an integer certificate
for the strict inequality on realizable data: the fractions aᵢ/q bound
the summands after division by n^(281/100), and their sum is less than one.
-/

namespace OMA.S_mo_265658

open scoped BigOperators

def IsCutVertex {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ¬ (SimpleGraph.induce {w : V | w ≠ v} G).Preconnected

def IsBlock {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  Maximal (fun T : Set V =>
    let H := SimpleGraph.induce T G
    H.Connected ∧ ∀ v : T, ¬ IsCutVertex H v) S

def Realizable (n k : ℕ) (sizes cuts : Fin k → ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (B : Fin k ↪ Set (Fin n)),
    G.Connected ∧
    (∀ S : Set (Fin n), IsBlock G S ↔ ∃ i : Fin k, B i = S) ∧
    (∀ i : Fin k,
      (B i).ncard = sizes i ∧
      Set.ncard {v : Fin n | v ∈ B i ∧ IsCutVertex G v} = cuts i)

theorem main :
    (∀ (n k : ℕ) (sizes cuts : Fin k → ℕ),
      Realizable n k sizes cuts ↔
        n = 1 + (∑ i : Fin k, (sizes i - 1)) ∧
          ((k = 1 ∧ (∀ i : Fin k, 1 ≤ sizes i ∧ cuts i = 0)) ∨
            (2 ≤ k ∧
              (∀ i : Fin k, 2 ≤ sizes i ∧ 1 ≤ cuts i ∧ cuts i ≤ sizes i) ∧
              k ≤ (∑ i : Fin k, cuts i) ∧
              (∑ i : Fin k, cuts i) ≤ 2 * k - 2))) ∨
    (∀ (n k : ℕ) (sizes cuts : Fin k → ℕ),
      Realizable n k sizes cuts →
        ((∑ i : Fin k, (2 : ℝ) ^ cuts i *
            Real.rpow ((sizes i - cuts i : ℕ) : ℝ) (281 / 100)) <
            Real.rpow (n : ℝ) (281 / 100) ↔
          ∃ (q : ℕ) (a : Fin k → ℕ),
            0 < q ∧ (∑ i : Fin k, a i) < q ∧
              ∀ i : Fin k,
                q ^ 100 * (2 : ℕ) ^ (100 * cuts i) * (sizes i - cuts i) ^ 281 ≤
                  (a i) ^ 100 * n ^ 281)) := by
  sorry

end OMA.S_mo_265658
