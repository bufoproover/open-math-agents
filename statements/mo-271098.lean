import Mathlib

/-!
# Is there a star Lindelöf topological group which is not star countable?

Source: https://mathoverflow.net/questions/271098
Credit: @bufoproover

Does there exist a topological group that is star Lindelöf but not star countable?
The expected answer is yes.

An open cover `𝒰` of a space `X` is a set of open subsets whose union is all of
`X`, with no restriction on the size of the cover. Each cover is indexed by its
own members. The star `St(K, 𝒰)` of a subset `K` is the union of the members of
`𝒰` that meet `K`.

The space `X` is star countable if every open cover `𝒰` admits a countable
subspace `K` with `X = St(K, 𝒰)`. Countable includes finite. The space `X` is
star Lindelöf if every open cover `𝒰` admits a subspace `K` with
`X = St(K, 𝒰)` that is Lindelöf in its subspace topology, meaning that every
open cover of `K` has a countable subcover.

A witness is a group with a topology in which multiplication and inversion
are continuous, with no separate separation axiom imposed. Its underlying
space must be star Lindelöf and admit an open cover for which no countable
subspace has star equal to the whole space.
-/

namespace OMA.S_mo_271098

open TopologicalSpace

def coverStar {X : Type*} [TopologicalSpace X] (K : Set X)
    (𝒰 : Set (Opens X)) : Set X :=
  {x | ∃ U ∈ 𝒰, x ∈ U ∧ ((U : Set X) ∩ K).Nonempty}

def StarCountable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Opens X), IsOpenCover (fun U : 𝒰 => U.val) →
    ∃ K : Set X, K.Countable ∧ Set.univ = coverStar K 𝒰

def StarLindelof (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Opens X), IsOpenCover (fun U : 𝒰 => U.val) →
    ∃ K : Set X, IsLindelof K ∧ Set.univ = coverStar K 𝒰

theorem main :
    ∃ (G : Type*) (g : Group G) (t : TopologicalSpace G),
      letI : Group G := g
      letI : TopologicalSpace G := t
      IsTopologicalGroup G ∧ StarLindelof G ∧ ¬ StarCountable G := by
  sorry

end OMA.S_mo_271098
