import Mathlib

/-!
# Modular forms of weight 24 and level one

Source: https://mathoverflow.net/questions/491434
Credit: @bufoproover

Consider the full-rank ℤ-lattice in M₂₄(Γ₀(1)) consisting of modular forms
f = ∑_{n ≥ 0} aₙ qⁿ whose coefficients aₙ are integers for every n ≥ 1.
Here Γ₀(1) is SL₂(ℤ), and the expansion is at infinity with
q = exp(2πiτ). There is no integrality requirement on a₀.

Find a ℤ-basis of this lattice in terms of Ramanujan’s Q and R, the
normalized Eisenstein series E₄ and E₆, respectively. With
Δ = (Q³ − R²)/1728, the explicit basis asserted here, in index order
0, 1, 2, is Δ², R⁴/2016, and (309Δ² + ΔR² + R⁴/2016)/65. Being a basis
means that these forms belong to the lattice and every form in the
lattice is a unique integer linear combination of them.
-/

namespace OMA.S_mo_491434

abbrev Weight24 :=
  ModularForm
    (Matrix.SpecialLinearGroup.mapGL ℝ :
      Matrix.SpecialLinearGroup (Fin 2) ℤ →*
        Matrix.GeneralLinearGroup (Fin 2) ℝ).range 24

theorem main :
    ∃ L : Submodule ℤ Weight24,
      (∀ f : Weight24, f ∈ L ↔
        ∀ n : ℕ, 1 ≤ n → ∃ a : ℤ,
          PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (⇑f)) = (a : ℂ)) ∧
      ∃ b : Module.Basis (Fin 3) ℤ ↥L,
        ∀ τ : UpperHalfPlane,
          let r := ModularForm.E₆ τ
          let d := ((ModularForm.E₄ τ) ^ 3 - r ^ 2) / 1728
          ((b 0 : Weight24) τ = d ^ 2) ∧
          ((b 1 : Weight24) τ = r ^ 4 / 2016) ∧
          ((b 2 : Weight24) τ = (309 * d ^ 2 + d * r ^ 2 + r ^ 4 / 2016) / 65) := by
  sorry

end OMA.S_mo_491434
