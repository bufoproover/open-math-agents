import Mathlib

/-!
# Commutative noetherian domains with large fixed rings

Source: https://mathoverflow.net/questions/226221
Credit: @bufoproover

Let `R` be a commutative domain and `θ` a ring automorphism of `R`.
The fixed ring `R^θ` consists of the elements `r` with `θ r = r`.
An ideal `I` is invariant if its image under `θ` equals `I`. The fixed ring
is large if every nonzero invariant ideal contains a nonzero element of `R^θ`.

The source asks for a partial or full characterization of the commutative
Noetherian domains with large fixed rings for all their infinite-order
automorphisms. The periodic-prime criterion gives such a characterization:
a commutative Noetherian domain has this property if and only if, for every
infinite-order automorphism `θ`, every nonzero prime ideal whose image under
`θ ^ n` equals itself for some positive natural number `n` contains a nonzero
element fixed by `θ` itself. Infinite order means that no positive power is
the identity. Both conditions hold vacuously if there are no infinite-order
automorphisms.

The source separately notes that a finite-order automorphism has a large
fixed ring when its order, viewed in `R` via the natural number cast, is
nonzero, as a consequence of the Bergman–Isaac theorem.
-/

namespace OMA.S_mo_226221

theorem main :
    ∀ (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R],
      (∀ θ : RingAut R, ¬ IsOfFinOrder θ →
        ∀ I : Ideal R, I ≠ ⊥ → I.map (RingEquiv.toRingHom θ) = I →
          ∃ r : R, r ∈ I ∧ r ≠ 0 ∧ θ r = r) ↔
      (∀ θ : RingAut R, ¬ IsOfFinOrder θ →
        ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ →
          (∃ n : ℕ, 0 < n ∧ P.map (RingEquiv.toRingHom (θ ^ n)) = P) →
          ∃ r : R, r ∈ P ∧ r ≠ 0 ∧ θ r = r) := by
  sorry

end OMA.S_mo_226221
