import Mathlib

/-!
# Is there a Hausdorff space with a σ-locally finite basis but no σ-discrete basis?

Source: https://mathoverflow.net/questions/467765
Credit: @bufoproover

Does there exist a Hausdorff space with a σ-locally finite basis but no
σ-discrete basis?

A family is a set of subsets, so its members are counted without repetition.
It is locally finite if every point of the space has an open neighborhood
meeting only finitely many members, and discrete if every point has an open
neighborhood meeting at most one member. In both definitions, all points of
the space are tested, not just those in the union of the family.

A family has the corresponding σ-property if it can be partitioned into
nonempty, pairwise disjoint subfamilies with that property. The set of parts
must inject into the natural numbers, so finite partitions are allowed.

A basis is a family of open sets such that every open set is a union of
members of the family. The affirmative answer requires one σ-locally finite
basis and rules out every σ-discrete basis for the same topology.
-/

namespace OMA.S_mo_467765

def IsDiscreteFamily {X : Type*} [TopologicalSpace X] (A : Set (Set X)) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    Set.Subsingleton {V : Set X | V ∈ A ∧ (V ∩ U).Nonempty}

def HasCountablePartition {α : Type*} (s : Set α) (P : Set α → Prop) : Prop :=
  ∃ D : Partition s, Set.Countable D.parts ∧ ∀ A ∈ D.parts, P A

def Claim : Prop :=
    ∃ (X : Type*) (t : TopologicalSpace X),
      letI : TopologicalSpace X := t
      T2Space X ∧
        (∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
          HasCountablePartition B (fun A => LocallyFinite (fun U : ↥A => U.val))) ∧
        ¬ (∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
          HasCountablePartition B IsDiscreteFamily)


theorem main : Claim := by
  sorry

end OMA.S_mo_467765
