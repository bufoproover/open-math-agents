import Mathlib

/-!
# An ideal that there exists a unique ideal maximal with respect to not containing it

Source: https://mathoverflow.net/questions/294690
Credit: @bufoproover

Let `I` be a nonzero ideal of a commutative ring `R` with identity. Is there an
equivalent condition for there to be a unique ideal maximal with respect to not
containing `I`? Here maximality is with respect to inclusion among ideals not
containing `I`, not among all proper ideals. The source gives as an example the
claim that the maximal ideal `m` of a local ring has this property if and only
if `m` is principal.

The equivalent condition used here is that the set `S` of all ideals `J` for
which the image of `I` in `R/J` is a minimal nonzero ideal is nonempty, and the
sum of all ideals in `S` does not contain `I`. The sum is the supremum in the
ideal lattice, with no finiteness restriction on `S` or on the generators of `I`.
-/

namespace OMA.S_mo_294690

theorem main :
    ∀ {R : Type*} [CommRing R] (I : Ideal R), I ≠ ⊥ →
      let S : Set (Ideal R) := {J : Ideal R | IsAtom (I.map (Ideal.Quotient.mk J))}
      (∃! J : Ideal R, Maximal (fun K : Ideal R => ¬ (I ≤ K)) J) ↔
        S.Nonempty ∧ ¬ (I ≤ sSup S) := by
  sorry

end OMA.S_mo_294690
