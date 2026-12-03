import Mathlib

/-!
# Separating a countable closed set from a point

Source: https://mathoverflow.net/questions/348728
Credit: @bufoproover

Let `X` be a separable metrizable space, represented by a metric inducing its
topology. A C-set is an intersection of an arbitrary family of clopen subsets
of `X`; the intersection of the empty family is `X`.

Suppose every singleton in `X` is a C-set, `A` is a closed countable subset of
`X` (possibly finite), `x` is a point of `X` outside `A`, and `A ∪ {x}` is a
C-set. Must there be a clopen subset of `X` containing all of `A` and not
containing `x`?

The statement formalizes the negative answer given in the literature notes:
the hypotheses can all hold without any such clopen subset.
-/

namespace OMA.S_mo_348728

def IsCSet {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ F : Set (Set X), (∀ U ∈ F, IsClopen U) ∧ S = Set.sInter F

theorem main :
    ¬ (∀ (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X],
      (∀ y : X, IsCSet ({y} : Set X)) →
      ∀ (A : Set X) (x : X),
        IsClosed A → A.Countable → x ∉ A → IsCSet (A ∪ {x}) →
        ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ x ∉ U) := by
  sorry

end OMA.S_mo_348728
