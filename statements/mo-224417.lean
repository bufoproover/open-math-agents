import Mathlib

/-!
# Fully residually free groups and completion

Source: https://mathoverflow.net/questions/224417
Credit: @bufoproover

Let $G$ be a fully residually free group with a finitely generated profinite
completion. Is $G$ necessarily finitely generated?

Fully residually free means that for every finite subset of $G$ not containing
the identity, there is a single homomorphism to a free group that sends no
element of that subset to the identity. The free basis may depend on the
subset, has no rank bound, and is taken in the same universe as $G$.

The profinite completion is the inverse limit of the discrete quotients by
all finite-index normal subgroups of $G$. Finite generation of the completion
means that a finite subset generates a dense subgroup. Finite generation of
$G$ means that a finite subset generates $G$ as an abstract group. The
statement asserts the affirmative answer.
-/

namespace OMA.S_mo_224417

def FullyResiduallyFree.{u} (G : Type u) [Group G] : Prop :=
  ∀ s : Set G, s.Finite → (1 : G) ∉ s →
    ∃ (X : Type u) (f : G →* FreeGroup X), ∀ g ∈ s, f g ≠ 1

def TopologicallyFinitelyGenerated (P : ProfiniteGrp) : Prop :=
  ∃ s : Finset P, (Subgroup.closure (s : Set P)).topologicalClosure = ⊤

theorem main :
    ∀ (G : Type*) [Group G],
      FullyResiduallyFree G →
      TopologicallyFinitelyGenerated (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) →
      Group.FG G := by
  sorry

end OMA.S_mo_224417
