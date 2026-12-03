import Mathlib

/-!
# example in $L^p_{s}-$Sobolev spaces

Source: https://mathoverflow.net/questions/323337
Credit: @bufoproover

Let `d` be a positive integer. Use the Euclidean norm and Lebesgue measure on
`ℝ^d`, and take complex-valued functions and tempered distributions. For real
`s`, define `L^p_s(ℝ^d)` to consist of the tempered distributions `f` for which
`𝓕⁻¹ [⟨·⟩^s 𝓕 f]` is represented by an `L^p(ℝ^d)` function, where
`⟨ξ⟩ = (1 + ‖ξ‖^2)^(1/2)`. Use the Fourier transform with kernel
`exp(-2πi x · ξ)` and its inverse. Write `H^s(ℝ^d) = L^2_s(ℝ^d)`.

(I) Can we find a real `s₁ > 0`, a finite exponent `2 < p < ∞`, and
`f ∈ L^p_{s₁}(ℝ^d)` such that `f ∉ H^s(ℝ^d)` for every real `0 < s < 1/2`?

(II) Can we find a real `s₁ > 0`, a finite exponent `2 < p < ∞`, and
`f ∈ L^p_{s₁}(ℝ^d) ∩ L^2(ℝ^d)` such that `f ∉ H^s(ℝ^d)` for every real
`0 < s < 1/2`? Membership in `L^2` means that `f` is the tempered distribution
induced by an `L^2` function. This is expressed as order-zero Sobolev
membership, since the order-zero Bessel multiplier is the identity.

Both answers are conjectured to be yes. Within each part the same witnesses
must work throughout the indicated range of `s`.
-/

namespace OMA.S_mo_323337

open MeasureTheory

theorem main :
    ∀ d : ℕ, 0 < d →
      (∃ (s₁ : ℝ) (p : ENNReal) (hp : 2 < p)
          (f : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ),
        0 < s₁ ∧ p < ⊤ ∧
        (letI : Fact (1 ≤ p) := ⟨le_trans (Fact.out : (1 : ENNReal) ≤ 2) hp.le⟩
         f.MemSobolev s₁ p) ∧
        (∀ s : ℝ, 0 < s → s < 1 / 2 → ¬ f.MemSobolev s 2)) ∧
      (∃ (s₁ : ℝ) (p : ENNReal) (hp : 2 < p)
          (f : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ),
        0 < s₁ ∧ p < ⊤ ∧
        (letI : Fact (1 ≤ p) := ⟨le_trans (Fact.out : (1 : ENNReal) ≤ 2) hp.le⟩
         f.MemSobolev s₁ p) ∧
        f.MemSobolev 0 2 ∧
        (∀ s : ℝ, 0 < s → s < 1 / 2 → ¬ f.MemSobolev s 2)) := by
  sorry

end OMA.S_mo_323337
