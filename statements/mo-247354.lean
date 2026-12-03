import Mathlib

/-!
# Degrees of generators of ideal of finite number points in the plane

Source: https://mathoverflow.net/questions/247354
Credit: @bufoproover

Let `X` be a set of `s` distinct points in the complex projective plane, and
let `I_X` be its homogeneous vanishing ideal in `ℂ[x₀,x₁,x₂]`. Let `d₁` and
`d₂` be the least and greatest degrees in a minimal homogeneous generating
set of `I_X`. The source notes that `d₂ ≤ s`, with equality possible only
when `X` lies on a line (`d₁ = 1`), and that Bézout gives `d₂ ≥ s/d₁`.
What is the best upper bound on `d₂` depending only on `s` and `d₁`?

Here `s` is positive, as implicit in the source. Coordinates are indexed
from zero, and a projective point is a nonzero triple modulo nonzero
complex scaling. The ideal is formed by vanishing on all nonzero
representatives of the points. A natural number is a minimal generator
degree if the corresponding graded component of
`I_X / (x₀,x₁,x₂)I_X` is nonzero.

The sharp answer is `s - Nat.choose d₁ 2`: for each pair `(s, d₁)` realized
by such a point set, this bounds `d₂` for every point set with that pair,
and some point set with the same pair attains the bound.
-/

namespace OMA.S_mo_247354

abbrev PlanePoint := Projectivization ℂ (Fin 3 → ℂ)

abbrev PlanePolynomial := MvPolynomial (Fin 3) ℂ

noncomputable def pointIdeal (X : Finset PlanePoint) : Ideal PlanePolynomial :=
  MvPolynomial.vanishingIdeal ℂ
    {v : Fin 3 → ℂ | ∃ hv : v ≠ 0, Projectivization.mk ℂ v hv ∈ X}

def generatorDegrees (X : Finset PlanePoint) : Set ℕ :=
  {d | ∃ f : PlanePolynomial,
    f ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ d ∧
    f ∈ pointIdeal X ∧
    f ∉ MvPolynomial.idealOfVars (Fin 3) ℂ * pointIdeal X}

def attainableMaxDegrees (s d₁ : ℕ) : Set ℕ :=
  {d₂ | ∃ X : Finset PlanePoint,
    X.card = s ∧ IsLeast (generatorDegrees X) d₁ ∧
      IsGreatest (generatorDegrees X) d₂}

theorem main :
    ∀ s d₁ : ℕ, 0 < s →
      (∃ X : Finset PlanePoint, X.card = s ∧ IsLeast (generatorDegrees X) d₁) →
      IsGreatest (attainableMaxDegrees s d₁) (s - Nat.choose d₁ 2) := by
  sorry

end OMA.S_mo_247354
