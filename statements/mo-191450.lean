import Mathlib

/-!
# Dimension of certain polynomial spaces

Source: https://mathoverflow.net/questions/191450
Credit: @bufoproover

Let `n` and `d` be natural numbers, and let `(ωᵢ, ηᵢ)` be `n` pairs of complex
numbers with pairwise distinct `ωᵢ`. The indices `1, …, n` are represented by
`Fin n`. Let `Z d η ω` be the complex vector space of polynomials `p` of degree
at most `d` satisfying `p'(ωᵢ) = ηᵢ * p(ωᵢ)` at every node. Derivatives are
formal polynomial derivatives, and the zero polynomial has degree `⊥`.

The dimension is already known to be `d + 1 - n` for `d ≥ 2*n - 1`. The question
is what restriction on `η` in terms of `ω` makes the same formula hold when
`n ≤ d < 2*n - 1`.

The necessary and sufficient condition is that the only polynomial `q` of
degree at most `k = 2*n - d - 2` satisfying `q'(ωᵢ) = λᵢ * q(ωᵢ)` at every
node is the zero polynomial. Here `Ω` is the product of `X - ωᵢ` over all nodes
and `λᵢ = Ω''(ωᵢ) / Ω'(ωᵢ) - ηᵢ`. Distinctness makes each denominator nonzero,
and the stated range makes both `k` and `d + 1 - n` nonnegative.
-/

namespace OMA.S_mo_191450

open scoped BigOperators

noncomputable def Z {n : ℕ} (d : ℕ) (η ω : Fin n → ℂ) :
    Submodule ℂ (Polynomial ℂ) :=
  Polynomial.degreeLE ℂ (↑d : WithBot ℕ) ⊓
    (⨅ i : Fin n,
      LinearMap.ker
        ((Polynomial.leval (ω i)).comp Polynomial.derivative -
          η i • Polynomial.leval (ω i)))

noncomputable def nodePolynomial {n : ℕ} (ω : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (ω i))

noncomputable def dualParameters {n : ℕ} (η ω : Fin n → ℂ) : Fin n → ℂ :=
  let Ω := nodePolynomial ω
  fun i =>
    (Polynomial.derivative (Polynomial.derivative Ω)).eval (ω i) /
      (Polynomial.derivative Ω).eval (ω i) - η i

def Claim : Prop :=
    ∀ (n d : ℕ) (η ω : Fin n → ℂ),
      Function.Injective ω → n ≤ d → d < 2 * n - 1 →
        (Module.finrank ℂ ↥(Z d η ω) = d + 1 - n ↔
          Module.finrank ℂ ↥(Z (2 * n - d - 2) (dualParameters η ω) ω) = 0)


theorem main : Claim := by
  sorry

end OMA.S_mo_191450
