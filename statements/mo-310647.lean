import Mathlib

/-!
# The completeness of spaces of continuous functions with the compact-open topology

Source: https://mathoverflow.net/questions/310647
Credit: @bufoproover

For a Tychonoff space X, meaning a completely regular Hausdorff space, let Cₖ(X)
be the space of all continuous real-valued functions on X with the compact-open
topology. The question is whether Cₖ(X) is Polish whenever it is Polishable.

Here Polish means separable and completely metrizable. Polishable means that
the same set of functions, with pointwise addition and negation, admits a Polish
topology making those operations continuous and making the identity map into
Cₖ(X) continuous. The topology may equal the compact-open topology and need not
be locally convex. The statement below asserts the affirmative answer.

The source remarks that Cₖ(X) is Polish exactly when X is a submetrizable
hemicompact k-space, and that Polishability of Cₖ(X) already implies that X is
submetrizable and hemicompact.
-/

namespace OMA.S_mo_310647

def IsPolishable (G : Type*) [t₀ : TopologicalSpace G] [AddGroup G] : Prop :=
  ∃ t : AddGroupTopology G,
    @PolishSpace G t.toTopologicalSpace ∧
    @Continuous G G t.toTopologicalSpace t₀ id

theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [CompletelyRegularSpace X] [T2Space X],
      IsPolishable (ContinuousMap X ℝ) → PolishSpace (ContinuousMap X ℝ) := by
  sorry

end OMA.S_mo_310647
