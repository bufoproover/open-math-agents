import Mathlib

/-!
# Recovering a group from its number of symmetric embeddings?

Source: https://mathoverflow.net/questions/109856
Credit: @bufoproover

For a finite group G and a natural number n, let f_G(n) be the largest
number of distinct subgroups of S_n that are isomorphic to G and whose
pairwise intersections consist only of the identity. Natural numbers
include zero, and S_n is the group of permutations of Fin n. The empty
collection is allowed, and the trivial subgroup counts as one copy of
the trivial group.

Q1. Does the function f_G determine G up to group isomorphism?

Q2. For each finite group G, is there a single natural number n, depending
only on G, such that f_G(n) differs from f_H(n) for every finite group H
not isomorphic to G?

The statement asserts affirmative answers to both questions.
-/

namespace OMA.S_mo_109856

noncomputable def packingNumber (G : Type*) [Group G] (n : ℕ) : ℕ := by
  classical
  exact
    (Finset.univ.filter fun s : Finset (Subgroup (Equiv.Perm (Fin n))) =>
      (∀ K ∈ s, Nonempty (G ≃* ↥K)) ∧
        (s : Set (Subgroup (Equiv.Perm (Fin n)))).Pairwise
          (fun K L => K ⊓ L = ⊥)).sup Finset.card

def Claim : Prop :=
    (∀ (G : Type*) [Group G] [Finite G] (H : Type*) [Group H] [Finite H],
      packingNumber G = packingNumber H → Nonempty (G ≃* H)) ∧
    (∀ (G : Type*) [Group G] [Finite G], ∃ n : ℕ,
      ∀ (H : Type*) [Group H] [Finite H],
        ¬ Nonempty (G ≃* H) → packingNumber G n ≠ packingNumber H n)


theorem main : Claim := by
  sorry

end OMA.S_mo_109856
