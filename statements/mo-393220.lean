import Mathlib

/-!
# Is there an analogue of transportation-cost inequality under a weighted Log-Sobolev Inequality?

Source: https://mathoverflow.net/questions/393220
Credit: @bufoproover

The ordinary log-Sobolev inequality with coefficient `1 / (2β)` implies
the transportation-cost inequality `(β / 2) W₂(ρ, π)² ≤ Hπ(ρ)`, where
`W₂²` is the infimum of the expected squared Euclidean distance over
couplings and `Hπ(ρ) = ∫ ρ(x) log(ρ(x) / π(x)) dx` is relative entropy.

Suppose instead that, for some symmetric positive-definite matrix field `G`
and some `β > 0`, every probability density `ρ` satisfies
`Hπ(ρ) ≤ (1 / (2β)) ∫ ρ(x) ‖∇ log(ρ(x) / π(x))‖²_{G(x)} dx`.
Must every `ρ` then satisfy `(β / 2) W₂,G(ρ, π)² ≤ Hπ(ρ)` with the same
`β`? Here `W₂,G²` is the infimum, over probability couplings with first
marginal `ρ` and second marginal `π`, of the expected cost
`(x - y)ᵀ G(x)⁻¹ (x - y)`. The inverse is evaluated at the first endpoint,
not along a path. The source notes the constant-matrix case and asks for
the general implication, stated affirmatively below.

The dimension ranges over positive integers, with coordinates indexed by
`Fin n`. Densities are represented by probability measures absolutely
continuous with respect to Lebesgue measure, and the entries of `G` are
Borel measurable. There is no moment restriction. Entropy, Fisher
information, and transport cost may be infinite. Entropy is infinite
when `ρ` is not absolutely continuous with respect to `π`.

For the log-Sobolev premise, use the squared-root form of the displayed
Fisher integral: for `ρ = u² π` with `u` nonnegative and `C¹`, the test
energy is `4 ∫ (∇u)ᵀ G ∇u dπ`, by the chain rule where `u > 0`.
For general densities absolutely continuous with respect to `π`, take
the relaxation of this test energy in `L²(π)` on square roots: in each
positive-radius ball about `√(dρ/dπ)`, take the infimum over nonnegative
`C¹` functions `u` with `∫ u² dπ = 1`, then take the supremum over radii.
The infimum of an empty family is infinite, and the Fisher information
is also infinite if `ρ` is not absolutely continuous with respect to
`π`. This convention does not require the limiting square root to be
locally Lebesgue integrable. The premise with this relaxation is
equivalent to the inequality on all normalized `C¹` square-root tests:
the relaxation is bounded by their test energies, and relative entropy
is lower semicontinuous under the resulting convergence of the densities
in `L¹(π)`.
-/

namespace OMA.S_mo_393220

open MeasureTheory
open scoped ENNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def weightedSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : E n) : ℝ :=
  dotProduct (WithLp.ofLp v) (A.mulVec (WithLp.ofLp v))

noncomputable def weightedFisher {n : ℕ}
    (G : E n → Matrix (Fin n) (Fin n) ℝ) (ρ π : Measure (E n)) : ℝ≥0∞ :=
  ⨆ (ε : {r : ℝ≥0∞ // 0 < r}),
    ⨅ (u : {u : E n → ℝ //
      ρ ≪ π ∧ ContDiff ℝ 1 u ∧ (∀ x, 0 ≤ u x) ∧
        (∫⁻ x, ENNReal.ofReal ((u x) ^ 2) ∂π) = 1 ∧
        eLpNorm (fun x => u x - Real.sqrt ((ρ.rnDeriv π x).toReal)) 2 π < ε.1}),
      4 * (∫⁻ x, ENNReal.ofReal (weightedSq (G x) (gradient u.1 x)) ∂π)

noncomputable def endpointTransportCost {n : ℕ}
    (G : E n → Matrix (Fin n) (Fin n) ℝ) (ρ π : Measure (E n)) : ℝ≥0∞ :=
  ⨅ (γ : {γ : Measure (E n × E n) //
    IsProbabilityMeasure γ ∧ Measure.map Prod.fst γ = ρ ∧ Measure.map Prod.snd γ = π}),
    ∫⁻ z, ENNReal.ofReal (weightedSq ((G z.1)⁻¹) (z.1 - z.2)) ∂(γ.1)

theorem main :
    ∀ n : ℕ, 0 < n →
      ∀ (π : Measure (E n)), IsProbabilityMeasure π → π ≪ volume →
      ∀ (β : ℝ), 0 < β →
      ∀ (G : E n → Matrix (Fin n) (Fin n) ℝ),
        (∀ i j : Fin n, Measurable (fun x => G x i j)) →
        (∀ x, (G x).PosDef) →
        (∀ ρ : Measure (E n), IsProbabilityMeasure ρ → ρ ≪ volume →
          InformationTheory.klDiv ρ π ≤
            ENNReal.ofReal (1 / (2 * β)) * weightedFisher G ρ π) →
        ∀ ρ : Measure (E n), IsProbabilityMeasure ρ → ρ ≪ volume →
          ENNReal.ofReal (β / 2) * endpointTransportCost G ρ π ≤
            InformationTheory.klDiv ρ π := by
  sorry

end OMA.S_mo_393220
