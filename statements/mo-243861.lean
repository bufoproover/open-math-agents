import Mathlib

/-!
# Is each Lindelof closed $\bar G_\delta$-set of a Tychonoff space functionally closed?

Source: https://mathoverflow.net/questions/243861
Credit: @bufoproover

A subset `F` of a topological space `X` is functionally closed if there is a
continuous map `f` from `X` into the real closed unit interval `[0,1]` such
that `F` is exactly the preimage of `{0}`.

A subset `F` is a $\bar G_\delta$-set if there is a sequence of open subsets
`U n` of `X`, indexed by all natural numbers starting at zero, such that
`F` is both the intersection of the `U n` and the intersection of their
closures in `X`. In particular, such a set is closed.

Every functionally closed set is a closed $G_\delta$-set and a
$\bar G_\delta$-set. For a $\sigma$-compact subset of a Tychonoff space,
being functionally closed is equivalent to being a $\bar G_\delta$-set.

Is every Lindelöf $\bar G_\delta$-subset of a Tychonoff space functionally
closed? Is every cosmic $\bar G_\delta$-subset of a Tychonoff space
functionally closed?

Tychonoff means completely regular and T₁. Lindelöfness and cosmicity refer
to `F` with its subspace topology. A space is cosmic if it has a countable
network: a countable family of subsets, not necessarily open, such that
every point of every open set lies in a member of the family contained in
that open set. Countable includes finite, and every cosmic space is Lindelöf.
-/

namespace OMA.S_mo_243861

open Set

def IsBarGDelta {X : Type*} [TopologicalSpace X] (F : Set X) : Prop :=
  ∃ U : ℕ → Set X,
    (∀ n, IsOpen (U n)) ∧
    F = (⋂ n, U n) ∧
    F = (⋂ n, closure (U n))

def HasCountableNetwork (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ N : Set (Set Y), N.Countable ∧
    ∀ V : Set Y, IsOpen V → ∀ y ∈ V, ∃ A ∈ N, y ∈ A ∧ A ⊆ V

def IsFunctionallyClosed {X : Type*} [TopologicalSpace X] (F : Set X) : Prop :=
  ∃ f : ContinuousMap X (↥unitInterval), F = Set.preimage f.toFun {0}

theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [CompletelyRegularSpace X] [T1Space X]
      (F : Set X), IsBarGDelta F →
        (LindelofSpace (↥F) → IsFunctionallyClosed F) ∧
        (HasCountableNetwork (↥F) → IsFunctionallyClosed F) := by
  sorry

end OMA.S_mo_243861
