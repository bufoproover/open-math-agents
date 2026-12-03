import Mathlib

/-!
# A possible characterization of stratifiable spaces?

Source: https://mathoverflow.net/questions/320200
Credit: @bufoproover

A regular topological space `X` is semi-stratifiable if there is a single
assignment of a neighborhood `U_n(x)` to each point `x` and each `n ∈ ω`
such that every closed subset `F` of `X` is the intersection over `n` of
`U_n[F]`, where `U_n[F]` is the union of `U_n(x)` over all `x ∈ F`.
The space is stratifiable if the same assignment also makes every closed
`F` equal to the intersection over `n` of the closures of `U_n[F]` in `X`.

Here regular means regular T₁, and `ω` is indexed by `ℕ` starting at zero.
The neighborhoods are taken open: shrinking each neighborhood to an open
neighborhood of its point preserves the required equalities. No nesting
or neighborhood basis condition is imposed.

A space is an r′-space if its set of non-isolated points is a retract:
there is a continuous map to that set with its subspace topology that
fixes every point of the set. If there are no non-isolated points, no
retraction is required. A space is hereditarily r′ if every subspace is
an r′-space, with non-isolated points computed in the subspace itself.

Is every semi-stratifiable hereditarily r′-space stratifiable? Does this
hold if the space is additionally hereditarily paracompact, meaning that
every subspace is paracompact? Both questions are stated affirmatively.
-/

namespace OMA.S_mo_320200

def SemiStratifiable (X : Type*) [TopologicalSpace X] : Prop :=
  T3Space X ∧
    ∃ U : ℕ → X → Set X,
      (∀ n x, IsOpen (U n x) ∧ x ∈ U n x) ∧
      ∀ F : Set X, IsClosed F → F = (⋂ n : ℕ, ⋃ x ∈ F, U n x)

def Stratifiable (X : Type*) [TopologicalSpace X] : Prop :=
  T3Space X ∧
    ∃ U : ℕ → X → Set X,
      (∀ n x, IsOpen (U n x) ∧ x ∈ U n x) ∧
      ∀ F : Set X, IsClosed F →
        F = (⋂ n : ℕ, ⋃ x ∈ F, U n x) ∧
        F = (⋂ n : ℕ, closure (⋃ x ∈ F, U n x))

def RPrimeSpace (X : Type*) [TopologicalSpace X] : Prop :=
  let D := derivedSet (Set.univ : Set X)
  D.Nonempty →
    ∃ r : X → ↥D, Continuous r ∧ Function.LeftInverse r (Subtype.val : ↥D → X)

def HereditarilyRPrimeSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, RPrimeSpace ↥S

theorem main :
    ∀ (X : Type*) [TopologicalSpace X],
      (SemiStratifiable X → HereditarilyRPrimeSpace X → Stratifiable X) ∧
      (SemiStratifiable X → HereditarilyRPrimeSpace X →
        (∀ S : Set X, ParacompactSpace ↥S) → Stratifiable X) := by
  sorry

end OMA.S_mo_320200
