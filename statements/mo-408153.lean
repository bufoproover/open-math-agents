import Mathlib

/-!
# Characterizing polynomials which behave like a logarithm modulo 1

Source: https://mathoverflow.net/questions/408153
Credit: @bufoproover

Let Ξ be any multiplicatively closed set of integers. The original integer
case takes Ξ to be the set of integers coprime to a fixed prime p. The
edited question allows arbitrary Ξ, including the norm images in the
earlier version for orders in global fields. Multiplicative closure means
closure under products; membership of 1 is not required.

Let Ψ consist of the functions Ξ → ℚ/ℤ induced by rational polynomials P
such that P(ab) = P(a) + P(b) modulo 1 for every a, b in Ξ. Two
polynomials represent the same element of Ψ exactly when their values
differ by an integer at every point of Ξ.

For each positive integer N, let Δ_N be the nonnegative gcd of the
integers a^N - 1 for a in Ξ. Let Ψ₀ be the additive subgroup generated
by the classes of (X^N - 1)/Δ_N^2. If Δ_N is zero, the numerator
vanishes throughout Ξ and that index supplies no generator.

Is Ψ = Ψ₀ for every such Ξ? The affirmative statement means that every
logarithmic polynomial function modulo 1 is a finite integer linear
combination of the indicated generator functions, with equality on Ξ.
-/

namespace OMA.S_mo_408153

noncomputable def polynomialClass (S : Subsemigroup ℤ) (P : Polynomial ℚ) :
    S → AddCircle (1 : ℚ) :=
  fun a => QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
    (P.eval ((a : ℤ) : ℚ))

noncomputable def delta (S : Subsemigroup ℤ) (N : ℕ) : ℕ :=
  (Submodule.IsPrincipal.generator
    (Ideal.span (Set.range (fun a : S => (a : ℤ) ^ N - 1)))).natAbs

noncomputable def generatorPolynomial (S : Subsemigroup ℤ) (N : ℕ) : Polynomial ℚ :=
  Polynomial.C (((delta S N : ℚ) ^ 2)⁻¹) * (Polynomial.X ^ N - 1)

def psi (S : Subsemigroup ℤ) : Set (S → AddCircle (1 : ℚ)) :=
  {f | (∃ P : Polynomial ℚ, f = polynomialClass S P) ∧
    ∀ a b : S, f (a * b) = f a + f b}

noncomputable def psiZero (S : Subsemigroup ℤ) : AddSubgroup (S → AddCircle (1 : ℚ)) :=
  AddSubgroup.closure
    {f | ∃ N : ℕ, 0 < N ∧ delta S N ≠ 0 ∧
      f = polynomialClass S (generatorPolynomial S N)}

theorem main : ∀ S : Subsemigroup ℤ,
    psi S = (psiZero S : Set (S → AddCircle (1 : ℚ))) := by
  sorry

end OMA.S_mo_408153
