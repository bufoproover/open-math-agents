import Mathlib

/-!
# Intersection of PGL₂(q₀)'s in PGL₂(q₀³)

Source: https://mathoverflow.net/questions/392979
Credit: @bufoproover

Let k ⊂ K be finite fields of orders q₀ and q = q₀^a, where a is odd and
at least 3. Let G = PGL₂(K) and let H be the subfield subgroup PGL₂(k),
obtained by applying the field inclusion to matrix entries and passing to
projective classes. The matrices are indexed by `Fin 2`.

If H₁ is a conjugate of H distinct from H, the proposed types for H ∩ H₁
are the trivial group, C_(q₀ − 1), C_(q₀ + 1), and [q₀]. Here C_n is the
cyclic group of order n, modeled by the additive group of `ZMod n`, and
[q₀] is the additive group of k.

For L ≤ H, let x(L) consist of all G-conjugates H₃ of H such that H₃ ∩ H = L,
counting each subgroup once, not each conjugating element. In the cubic
case q = q₀³ with q₀ > 3, the question is why |x(L)| = [H : L] for each of
the three nontrivial types. The common values for C_(q₀ − 1), C_(q₀ + 1),
and [q₀] are q₀² + q₀, q₀² − q₀, and q₀² − 1, respectively. In the
normalizer formulation, the question is why
|N_G(L)| / |N_H(L)| − 1 = [H : L], where the left side counts x(L) and
N_H(L) is represented inside G by H ∩ N_G(L). The index counts left
cosets; no normality of L in H is assumed.

The post by Nick Gill notes that for q₀ > 3 each listed type forms one
conjugacy class in H. It reports the separate cubic count
q₀⁶ − q₀³ − q₀² + q₀ + 1 for the trivial subgroup and notes that x(H)
consists only of H. The index pattern is specific to the cubic case.
An action on x(L) by a group isomorphic to H is suggested as a possible
explanation, not required as part of the statement.
-/

namespace OMA.S_mo_392979

open scoped Pointwise

noncomputable def subfieldPGL {k K : Type*} [Field k] [Field K] (i : k →+* K) :
    Subgroup (Matrix.ProjGenLinGroup (Fin 2) K) :=
  ((QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K))).comp
    (Matrix.GeneralLinearGroup.map i)).range

def intersectionFiber {G : Type*} [Group G] (H L : Subgroup G) : Type _ :=
  {H₃ : Subgroup G // (∃ g : G, MulAut.conj g • H = H₃) ∧ H₃ ⊓ H = L}

theorem main : ∀ (k K : Type*) [Field k] [Finite k] [Field K] [Finite K]
    (i : k →+* K) (a : ℕ),
    Odd a → 3 ≤ a → Nat.card K = (Nat.card k) ^ a →
    let q₀ := Nat.card k
    let G := Matrix.ProjGenLinGroup (Fin 2) K
    let H : Subgroup G := subfieldPGL i
    let splitType := fun L : Subgroup G =>
      Nonempty (L ≃* Multiplicative (ZMod (q₀ - 1)))
    let nonsplitType := fun L : Subgroup G =>
      Nonempty (L ≃* Multiplicative (ZMod (q₀ + 1)))
    let additiveType := fun L : Subgroup G =>
      Nonempty (L ≃* Multiplicative k)
    (∀ g : G, MulAut.conj g • H ≠ H →
      let L := H ⊓ (MulAut.conj g • H)
      L = ⊥ ∨ splitType L ∨ nonsplitType L ∨ additiveType L) ∧
    (Nat.card K = q₀ ^ 3 → 3 < q₀ → ∀ L : Subgroup G, L ≤ H →
      let n := Nat.card (intersectionFiber H L)
      let N := Subgroup.normalizer (L : Set G)
      let m := Nat.card ↥N / Nat.card ↥(H ⊓ N) - 1
      (splitType L ∨ nonsplitType L ∨ additiveType L →
        n = m ∧ m = L.relIndex H) ∧
      (splitType L → n = q₀ ^ 2 + q₀) ∧
      (nonsplitType L → n = q₀ ^ 2 - q₀) ∧
      (additiveType L → n = q₀ ^ 2 - 1)) := by
  sorry

end OMA.S_mo_392979
