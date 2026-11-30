import Mathlib

/-!
# Automorphisms with an orbit transversal to a subgroup

Source: https://mathoverflow.net/questions/160497
Credit: @bufoproover

Let G be a finite group, H a subgroup of index 2, and φ an automorphism of G.
For a natural number d, say that φ is d-transversal to H if there is an
element h in H whose orbit under φ contains at least d distinct elements
and intersects H in exactly {h}. The orbit is the set of φʲ(h) for all
natural numbers j, including j = 0, for which φ⁰(h) = h.

For each natural number a, what is the greatest d for which some group G
of order a has an index-2 subgroup H and a d-transversal automorphism to H?
For positive even a, the answer is the least odd integer at least the
2-adic valuation of a. This value must be attained, and no larger d may
be attained by any such choice of G, H, and φ. For odd a or a = 0 there
is no such choice, even for d = 0.
-/

namespace OMA.S_mo_160497

def DTransversal {G : Type*} [Group G] (d : ℕ) (H : Subgroup G)
    (φ : G ≃* G) : Prop :=
  ∃ h : G, h ∈ H ∧
    (let orbit : Set G := Set.range (fun j : ℕ => Nat.iterate (φ : G → G) j h)
     d ≤ orbit.ncard ∧ orbit ∩ (H : Set G) = {h})

def Attainable (a d : ℕ) : Prop :=
  ∃ (G : Type) (_ : Finite G) (grp : Group G),
    letI : Group G := grp
    Nat.card G = a ∧
      ∃ (H : Subgroup G) (φ : G ≃* G), H.index = 2 ∧ DTransversal d H φ

def Claim : Prop :=
    ∀ a : ℕ,
      ((0 < a ∧ Even a) →
        IsGreatest {d : ℕ | Attainable a d} (2 * (a.factorization 2 / 2) + 1)) ∧
      ((a = 0 ∨ Odd a) → ∀ d : ℕ, ¬ Attainable a d)


theorem main : Claim := by
  sorry

end OMA.S_mo_160497
