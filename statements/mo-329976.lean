import Mathlib

/-!
# Galois elements determined by action on $n$-th roots of rationals?

Source: https://mathoverflow.net/questions/329976
Credit: @bufoproover

Can an element of the absolute Galois group of ℚ, other than the identity
and complex conjugation, be determined up to conjugacy by its action on
the n-th roots of every rational number r, for every positive natural
number n? The source expects the answer to be no. If the answer is yes,
it asks for an alternative characterization of the subgroup it proposes
such elements form.

We use the ℚ-algebra automorphisms of `AlgebraicClosure ℚ`. Complex
conjugation is taken with respect to a fixed ℚ-algebra embedding of this
closure into ℂ. For each r, including zero, and each n ≥ 1, we consider
every root of x^n = r in the closure, without choosing a branch. An
automorphism is determined up to conjugacy if every automorphism that
agrees with it pointwise on all these roots is conjugate to it in the
full absolute Galois group.
-/

namespace OMA.S_mo_329976

noncomputable def complexEmbedding : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := by
  letI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) :=
    AlgebraicClosure.isAlgebraic ℚ
  exact IsAlgClosed.lift

def IsComplexConjugation
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : Prop :=
  ∀ x : AlgebraicClosure ℚ, complexEmbedding (σ x) = star (complexEmbedding x)

def AgreeOnRadicals
    (σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : Prop :=
  ∀ (r : ℚ) (n : ℕ), 0 < n →
    ∀ x : AlgebraicClosure ℚ, x ^ n = algebraMap ℚ (AlgebraicClosure ℚ) r →
      σ x = τ x

theorem main :
    ¬ ∃ σ : Field.absoluteGaloisGroup ℚ,
      σ ≠ 1 ∧ ¬ IsComplexConjugation σ ∧
        (∀ τ : Field.absoluteGaloisGroup ℚ, AgreeOnRadicals σ τ → IsConj σ τ) := by
  sorry

end OMA.S_mo_329976
