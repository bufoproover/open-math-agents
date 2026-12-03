import Mathlib

/-!
# Arithmetic zeta function and local zeta functions

Source: https://mathoverflow.net/questions/224035
Credit: @bufoproover

Let X be a scheme of finite type over Spec ℤ, as the questioner clarifies on
the source page; a nonsingular projective variety was given as an example.
For a finite field 𝔽_q, write X(𝔽_{q^m}) for the set of morphisms from
Spec 𝔽_{q^m} to X over Spec ℤ. The local zeta function at 𝔽_q is
exp(∑_{m ≥ 1} (#X(𝔽_{q^m}) / m) q^(-sm)). The arithmetic zeta
function ζ_X(s) is the product of the local factors at 𝔽_p over all primes p.
For a fixed positive integer r, is there also an identity involving arithmetic
zeta functions for the product of the local factors at 𝔽_{p^r} over all primes p?

The affirmative identity here uses the Euler-product logarithm of ζ_X, not
the principal complex logarithm. Its Dirichlet coefficient at n = p^m, for p
prime and m ≥ 1, is #X(𝔽_{p^m}) / m; all other coefficients are zero.
For every complex s where this logarithmic Dirichlet series converges
absolutely, the requested product converges to the exponential of r times
that series with only the coefficients at perfect r-th powers retained.
The product is taken as the limit over finite sets of primes. No analytic
continuation is used.
-/

namespace OMA.S_mo_224035

open AlgebraicGeometry CategoryTheory

noncomputable def pointCount.{u} (X : Scheme.{u}) (p : Nat.Primes) (k : ℕ) : ℕ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩
  Nat.card (Spec (CommRingCat.of (ULift.{u} (GaloisField (p : ℕ) k))) ⟶ X)

noncomputable def localZeta (X : Scheme) (p : Nat.Primes) (a : ℕ+) (s : ℂ) : ℂ :=
  let q : ℕ := (p : ℕ) ^ a.val
  Complex.exp (tsum fun m : ℕ+ =>
    (pointCount X p (a.val * m.val) : ℂ) / (m.val : ℂ) *
      Complex.cpow (q : ℂ) (-(s * (m.val : ℂ))))

noncomputable def arithmeticZetaLogCoeffs (X : Scheme) (n : ℕ) : ℂ :=
  tsum fun i : Nat.Primes × ℕ+ =>
    if (i.1 : ℕ) ^ i.2.val = n then
      (pointCount X i.1 i.2.val : ℂ) / (i.2.val : ℂ)
    else 0

noncomputable def perfectPowerPart (r : ℕ+) (f : ℕ → ℂ) (n : ℕ) : ℂ := by
  classical
  exact if ∃ k : ℕ+, k.val ^ r.val = n then f n else 0

theorem main :
    ∀ (X : Scheme),
      LocallyOfFiniteType (specULiftZIsTerminal.from X) →
      QuasiCompact (specULiftZIsTerminal.from X) →
      ∀ (r : ℕ+) (s : ℂ),
        Summable (fun n : ℕ => ‖LSeries.term (arithmeticZetaLogCoeffs X) s n‖) →
        HasProd (fun p : Nat.Primes => localZeta X p r s)
          (Complex.exp ((r.val : ℂ) *
            LSeries (perfectPowerPart r (arithmeticZetaLogCoeffs X)) s)) := by
  sorry

end OMA.S_mo_224035
