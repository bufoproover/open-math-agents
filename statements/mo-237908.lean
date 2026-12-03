import Mathlib

/-!
# Generating-bijective groups

Source: https://mathoverflow.net/questions/237908
Credit: @bufoproover

Two finitely generated groups G and H are generating-bijective if there are
homomorphisms φ : G → H and ψ : H → G such that for every ordered generating
set g of G and h of H, there are ordered generating sets h' of H and g' of G
with φ(g') = h and ψ(h') = g, entry by entry.

A generating set is a subset whose generated subgroup is the whole group.
It need not be finite or minimal. The ordered sets have no repeated entries.
A lift is represented by a generating subset on which the homomorphism is
bijective onto the specified subset, so the lift has the same cardinality
and inherits any ordering of the specified subset.

The question asks whether there are finitely generated groups G and H with
surjective homomorphisms in both directions that are not generating-bijective.
Thus no pair of homomorphisms may satisfy the lifting condition in both
directions, not merely the pair witnessing the surjections.
-/

namespace OMA.S_mo_237908

def GeneratingBijective (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (φ : G →* H) (ψ : H →* G),
    ∀ (g : Set G) (h : Set H),
      Subgroup.closure g = ⊤ → Subgroup.closure h = ⊤ →
        ∃ (h' : Set H) (g' : Set G),
          Subgroup.closure h' = ⊤ ∧ Subgroup.closure g' = ⊤ ∧
            Set.BijOn (φ : G → H) g' h ∧ Set.BijOn (ψ : H → G) h' g

theorem main :
    ∃ (G H : Type) (iG : Group G) (iH : Group H),
      letI : Group G := iG
      letI : Group H := iH
      Group.FG G ∧ Group.FG H ∧
        ∃ (φ : G →* H) (ψ : H →* G),
          Function.Surjective φ ∧ Function.Surjective ψ ∧
            ¬ GeneratingBijective G H := by
  sorry

end OMA.S_mo_237908
