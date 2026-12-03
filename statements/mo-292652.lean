import Mathlib

/-!
# On minimality of semitopological and quasitopological groups

Source: https://mathoverflow.net/questions/292652
Credit: @bufoproover

A semitopological group is a group with a Hausdorff topology in which every
left translation and every right translation is continuous. A quasitopological
group is a semitopological group in which inversion is also continuous.

A semitopological group is semi-minimal if every continuous bijective
homomorphism to a semitopological group has a continuous inverse.
Quasi-minimality is defined in the same way, with both groups required to be
quasitopological. Pulling the target topology back along the bijection makes
these conditions equivalent to requiring every coarser topology on the same
group in the corresponding class to equal the original topology. In Mathlib,
`t ≤ s` means that `s` is coarser than `t`, allowing equality.

The post asks whether every semi-minimal semitopological group is compact and
whether every quasi-minimal quasitopological group is compact. Both questions
are stated affirmatively. The post also conjectures that no countably infinite
Boolean semitopological group is semi-minimal. Here countable is understood to
exclude finite groups, and Boolean means that every element squares to the
identity.
-/

namespace OMA.S_mo_292652

def IsSemiMinimal {G : Type*} [Group G] (t : TopologicalSpace G) : Prop :=
  @T2Space G t ∧ @SeparatelyContinuousMul G t inferInstance ∧
    (∀ s : TopologicalSpace G, t ≤ s → @T2Space G s →
      @SeparatelyContinuousMul G s inferInstance → s = t)

def IsQuasiMinimal {G : Type*} [Group G] (t : TopologicalSpace G) : Prop :=
  @T2Space G t ∧ @SeparatelyContinuousMul G t inferInstance ∧
    @ContinuousInv G t inferInstance ∧
    (∀ s : TopologicalSpace G, t ≤ s → @T2Space G s →
      @SeparatelyContinuousMul G s inferInstance →
      @ContinuousInv G s inferInstance → s = t)

theorem main :
    (∀ (G : Type*) [Group G] (t : TopologicalSpace G),
      IsSemiMinimal t → @CompactSpace G t) ∧
    (∀ (G : Type*) [Group G] (t : TopologicalSpace G),
      IsQuasiMinimal t → @CompactSpace G t) ∧
    (∀ (G : Type*) [Group G] (t : TopologicalSpace G),
      Countable G → Infinite G → (∀ g : G, g * g = 1) → ¬ IsSemiMinimal t) := by
  sorry

end OMA.S_mo_292652
