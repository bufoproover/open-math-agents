import Mathlib

/-!
# Elliptic curves with potential good reduction over a prescribed extension

Source: https://mathoverflow.net/questions/223510
Credit: @bufoproover

Let K/ℚ be a quadratic number field, let p ≥ 3 be a rational prime, and
let 𝔭 be a prime of the ring of integers of K above (p) in ℤ. Write K_𝔭
for the completion at 𝔭 and R for its ring of integers. Let E/ℚ be an
elliptic curve, regarded over K by base change. Assume that j(E) belongs
to R, equivalently that its additive valuation at 𝔭 is nonnegative.
Assume that E has no ℚ-rational point of prime order but has a K-rational
point of exact order 3, 5, or 7. This order need not be p.

The integrality of j(E) gives potential good reduction: some finite
extension K'/K gives good reduction at every prime over 𝔭. Can K'/K
always be chosen normal with gcd(p, [K' : K]) = 1? The answer stated
below is negative even under the additional class-number-one assumption
that the source permits.

Primes of number fields are represented by nonzero prime ideals in
their rings of integers, and lying above means contraction. The
rational point group is represented by nonsingular affine points
together with the point at infinity. Good reduction at a prime means
that over the completion an admissible Weierstrass change of variables
gives a model over the ring of integers with unit discriminant. The
model may depend on the prime, but the same global extension K'/K must
work at every prime over 𝔭.
-/

namespace OMA.S_mo_223510

open IsDedekindDomain NumberField

def GoodReductionAt {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (E : WeierstrassCurve F) : Prop :=
  ∃ (W : WeierstrassCurve (v.adicCompletionIntegers F))
    (C : WeierstrassCurve.VariableChange (v.adicCompletion F)),
    W.IsElliptic ∧
      C • E.baseChange (v.adicCompletion F) =
        W.map (v.adicCompletionIntegers F).toSubring.subtype

theorem main :
    ¬ (∀ (K : Type) [Field K] [NumberField K],
      letI : DecidableEq K := Classical.decEq K
      Module.finrank ℚ K = 2 →
      NumberField.classNumber K = 1 →
      ∀ (p : ℕ), p.Prime → 3 ≤ p →
      ∀ (v : HeightOneSpectrum (RingOfIntegers K)),
        v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) →
      ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
        (algebraMap K (v.adicCompletion K) (algebraMap ℚ K E.j) ∈
          v.adicCompletionIntegers K) →
        (∀ P : E.toAffine.Point, ¬ (addOrderOf P).Prime) →
        (∃ P : (E.baseChange K).toAffine.Point,
          addOrderOf P = 3 ∨ addOrderOf P = 5 ∨ addOrderOf P = 7) →
        ∃ (L : Type) (hL : Field L),
          letI := hL
          ∃ hKL : Algebra K L,
            letI := hKL
            ∃ hfin : FiniteDimensional K L,
              letI := hfin
              letI : NumberField L := NumberField.of_module_finite K L
              Normal K L ∧ Nat.Coprime p (Module.finrank K L) ∧
                ∀ w : HeightOneSpectrum (RingOfIntegers L),
                  w.asIdeal.LiesOver v.asIdeal → GoodReductionAt w (E.baseChange L)) := by
  sorry

end OMA.S_mo_223510
