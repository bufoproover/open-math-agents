import Mathlib

/-!
# Looking for a weakly Lindelöf Tychonoff Moore non-ccc space

Source: https://mathoverflow.net/questions/269471
Credit: @bufoproover

Is there a weakly Lindelöf Tychonoff Moore space that fails the countable
chain condition? The question asks for a Tychonoff example, not merely a
regular one.

A family of open sets is a set of open subsets of the space, and it is a
cover if its union is the whole space. Weak Lindelöfness means that every
open cover has a countable subfamily, possibly finite, whose union is
dense in the whole space.

Tychonoff means completely regular and Hausdorff, expressed by `T35Space`.
For a Tychonoff space to be Moore, it must admit a sequence of open covers
indexed by the natural numbers starting at zero. For each point, its stars
in those covers must form a neighborhood basis. The star of a point in a
cover is the union of all members of that cover containing the point.

Failure of the countable chain condition means that there is an
uncountable family of pairwise disjoint nonempty open sets. A solution is
one space satisfying all of these conditions.
-/

namespace OMA.S_mo_269471

open Set TopologicalSpace

def WeaklyLindelof (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Opens X), IsOpenCover (fun s : U => s.val) →
    ∃ V : Set (Opens X), V ⊆ U ∧ V.Countable ∧
      Dense (⋃ s : V, (s.val : Set X))

def HasDevelopment (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ U : ℕ → Set (Opens X),
    (∀ n, IsOpenCover (fun s : U n => s.val)) ∧
      ∀ x : X, (nhds x).HasBasis (fun _ : ℕ => True)
        (fun n => ⋃ (s : Opens X) (_ : s ∈ U n) (_ : x ∈ s), (s : Set X))

def FailsCCC (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ U : Set (Opens X),
    (∀ s ∈ U, (s : Set X).Nonempty) ∧
      U.PairwiseDisjoint (fun s : Opens X => (s : Set X)) ∧ ¬ U.Countable

theorem main :
    ∃ (X : Type) (t : TopologicalSpace X),
      @WeaklyLindelof X t ∧ @T35Space X t ∧ @HasDevelopment X t ∧ @FailsCCC X t := by
  sorry

end OMA.S_mo_269471
