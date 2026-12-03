import Mathlib

/-!
# A relation between ideals and annihilators

Source: https://mathoverflow.net/questions/259764
Credit: @bufoproover

Let R be a commutative reduced ring with identity. Consider the property that
whenever I and J are ideals of R and I + J is contained in no minimal prime
ideal, there exist ideals I' and J' with I' * J' equal to the zero ideal
such that neither I + I' nor J + J' is contained in any minimal prime ideal.

The source asks for a characterization of rings with this property or,
alternatively, whether a reduced ring failing the property exists. The
statement below gives the affirmative answer to the counterexample question.
The source notes that Noetherian rings in the stated class have the property.

All four ideals range over all ideals, without properness or finite generation
restrictions. Minimal primes are taken over the zero ideal, containment permits
equality, and ideal sum is written as lattice supremum. No separate
nontriviality assumption is imposed on R.
-/

namespace OMA.S_mo_259764

def HasIdealSeparation (R : Type*) [CommRing R] : Prop :=
  ∀ I J : Ideal R,
    (∀ P ∈ minimalPrimes R, ¬ (I ⊔ J ≤ P)) →
      ∃ I' J' : Ideal R,
        I' * J' = ⊥ ∧
          (∀ P ∈ minimalPrimes R, ¬ (I ⊔ I' ≤ P)) ∧
          (∀ P ∈ minimalPrimes R, ¬ (J ⊔ J' ≤ P))

theorem main :
    ∃ R : CommRingCat, IsReduced (↥R) ∧ ¬ HasIdealSeparation (↥R) := by
  sorry

end OMA.S_mo_259764
