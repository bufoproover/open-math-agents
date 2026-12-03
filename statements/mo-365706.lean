import Mathlib

/-!
# Perfect matching in hypergraphs: tripartite, regular and unbalanced

Source: https://mathoverflow.net/questions/365706
Credit: @bufoproover

The post asks whether there is a function `f` such that every tripartite
hypergraph with part sizes `n`, `n`, and `f n` and constant degree within each
part has a matching of size `n`. We state the specific sub-question in the
affirmative: does `f n = 2 * n - 1` suffice?

Here `n` is a positive natural number, and a part of size `k` is indexed by
`Fin k`, from `0` through `k - 1`. The three coordinate positions represent
disjoint parts, even when their labels coincide. Each edge contains one vertex
from each part. The edge set is nonempty and has no repeated edges. A vertex
degree counts the edges containing that vertex; the common degree may depend
on the part. The edges through a fixed vertex of the third part need not
project to a matching in the first two parts.

A solution is a subset of exactly `n` edges with no shared vertices. It covers
every vertex of the first two parts and need not cover the whole third part.
-/

namespace OMA.S_mo_365706

def ConstantDegree {α β : Type*} [DecidableEq β]
    (E : Finset α) (part : α → β) : Prop :=
  ∀ u v : β,
    (E.filter (fun e => part e = u)).card =
      (E.filter (fun e => part e = v)).card

def IsMatching {X Y Z : Type*} (M : Finset (X × Y × Z)) : Prop :=
  Set.InjOn (fun e => e.1) (M : Set (X × Y × Z)) ∧
  Set.InjOn (fun e => e.2.1) (M : Set (X × Y × Z)) ∧
  Set.InjOn (fun e => e.2.2) (M : Set (X × Y × Z))

theorem main :
    ∀ n : ℕ, 0 < n →
      ∀ E : Finset (Fin n × Fin n × Fin (2 * n - 1)),
        E.Nonempty →
        ConstantDegree E (fun e => e.1) →
        ConstantDegree E (fun e => e.2.1) →
        ConstantDegree E (fun e => e.2.2) →
        ∃ M : Finset (Fin n × Fin n × Fin (2 * n - 1)),
          M ⊆ E ∧ M.card = n ∧ IsMatching M := by
  sorry

end OMA.S_mo_365706
