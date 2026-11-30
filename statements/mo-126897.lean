import Mathlib

/-!
# A question about connected subsets of metric spaces

Source: https://mathoverflow.net/questions/126897
Credit: @bufoproover

For a metric space M, let T(M) be the collection of its open subsets and C(M)
the collection of its connected subsets. The source seeks to characterize the
largest collection S of metric spaces for which C(M) uniquely determines T(M).
It asks specifically whether S contains every complete, connected, locally
connected metric space. The theorem states the affirmative answer to this
inclusion question.

Uniqueness is tested against every metrizable topology on the same underlying
set, without requiring the comparison topology to be completely metrizable
or locally connected. The two topologies must agree on whether each subset
is connected, and the conclusion is equality of their open-set topologies,
not of their metrics. The original topology is completely metrizable, meaning
that it is induced by a complete metric. Connected sets and connected spaces
are taken to be nonempty; counting the empty subset as connected in both
topologies would not change the agreement test.
-/

namespace OMA.S_mo_126897

open TopologicalSpace

def DeterminedByConnectedSets {M : Type*} (t : TopologicalSpace M) : Prop :=
  ∀ t' : TopologicalSpace M,
    @MetrizableSpace M t' →
    (∀ A : Set M, @IsConnected M t A ↔ @IsConnected M t' A) →
    t = t'

def Claim : Prop :=
    ∀ (M : Type*) (t : TopologicalSpace M),
      @IsCompletelyMetrizableSpace M t →
      @ConnectedSpace M t →
      @LocallyConnectedSpace M t →
      DeterminedByConnectedSets t


theorem main : Claim := by
  sorry

end OMA.S_mo_126897
