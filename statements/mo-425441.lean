import Mathlib

/-!
# Bounding integral expression with BV norm of integrand

Source: https://mathoverflow.net/questions/425441
Credit: @bufoproover

Let n be a positive integer, let ε > 0, and let f be a compactly supported
real-valued L∞ function on ℝⁿ. For g ∈ BV(ℝⁿ; ℝⁿ), let I be the integral
over ε ≤ ‖x - y‖ ≤ 1/2 of
  f(x) f(y) ⟪g(x) - g(y), x - y⟫ / ‖x - y‖^(n + 2).

The source asks whether I is bounded by a constant times TV(g), allowing
dependence on ε. The cutoff-dependent estimate here asks for a constant C > 0
depending only on n such that, for all such ε, f, and g,
  I ≤ C ‖f‖∞² TV(g) max(0, log(1 / (2 ε))).
Both cutoffs are inclusive, and the logarithmic factor is zero for ε ≥ 1/2.

Coordinates are indexed by `Fin n`, starting at zero. The integral is a
Bochner integral for product Lebesgue measure. Compact support is imposed on
a representative of f, and ‖f‖∞ is its essential supremum norm.
Membership in BV means that g is integrable and TV(g) is finite. The total
variation is the supremum of the integrals of g paired with the row-wise
divergence of smooth compactly supported matrix fields whose Frobenius norm
is at most one at every point.
-/

namespace OMA.S_mo_425441

open MeasureTheory
open scoped BigOperators ContDiff

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def totalVariation {n : ℕ} (g : Rn n → Rn n) : ENNReal :=
  sSup {t : ENNReal |
    ∃ Φ : Rn n → EuclideanSpace ℝ (Fin n × Fin n),
      ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ (∀ x, ‖Φ x‖ ≤ 1) ∧
        t = ENNReal.ofReal
          (∫ x, ∑ a : Fin n, g x a *
            (∑ i : Fin n, (fderiv ℝ Φ x (EuclideanSpace.single i (1 : ℝ))) (a, i)))}

noncomputable def truncatedIntegral {n : ℕ} (ε : ℝ)
    (f : Rn n → ℝ) (g : Rn n → Rn n) : ℝ :=
  ∫ p in {p : Rn n × Rn n | ε ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ (1 / 2 : ℝ)},
    f p.1 * f p.2 *
      (inner ℝ (g p.1 - g p.2) (p.1 - p.2) / ‖p.1 - p.2‖ ^ (n + 2))
    ∂((volume : Measure (Rn n)).prod (volume : Measure (Rn n)))

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ C : ℝ, 0 < C ∧
        ∀ (ε : ℝ) (f : Rn n → ℝ) (g : Rn n → Rn n),
          0 < ε →
          MemLp f ⊤ volume →
          HasCompactSupport f →
          Integrable g volume →
          totalVariation g < ⊤ →
          truncatedIntegral ε f g ≤
            C * (eLpNorm f ⊤ volume).toReal ^ 2 * (totalVariation g).toReal *
              max 0 (Real.log (1 / (2 * ε))) := by
  sorry

end OMA.S_mo_425441
