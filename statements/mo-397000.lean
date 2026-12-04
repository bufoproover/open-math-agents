import Mathlib

/-!
# Relationship between Hausdorff dimension and covering number

Source: https://mathoverflow.net/questions/397000
Credit: @bufoproover

Fix a real exponent r > 0. For a compact metric space X and a real radius ε > 0,
let Nε(X) be the infimum of the positive integers n for which n open balls of
radius ε, with centers in X, cover X. When such a cover exists, the infimum is
the least such n. Centers may repeat, and Fin n indexes them from 0 to n − 1.
An open ball consists of the points at distance strictly less than ε from its
center.

Which compact metric spaces satisfy
Nε(X) ≤ C inf_{x ∈ X} H^r(Bε(x))
for every ε > 0, with a finite positive real constant C that can be chosen
independently of X and ε? The classification is that every positive-radius open
ball centered in X must have infinite r-dimensional Hausdorff measure. The
constant may depend on the fixed exponent r.

Hausdorff measure uses the Borel measurable structure and Mathlib's
diameter-based normalization. The inequality is in the extended nonnegative
reals, so infinite measure is allowed. If X is empty, both infima are over empty
families and are taken to be infinity.
-/

namespace OMA.S_mo_397000

open MeasureTheory
open scoped ENNReal

noncomputable def openCoveringNumber (X : Type*) [MetricSpace X] (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 0 < n ∧
    ∃ centers : Fin n → X, ∀ y : X, ∃ i : Fin n, y ∈ Metric.ball (centers i) ε),
    (n : ℝ≥0∞)

theorem main :
    ∀ r : ℝ, 0 < r →
      ∃ C : ℝ, 0 < C ∧
        ∀ (X : Type*) [MetricSpace X] [CompactSpace X],
          letI : MeasurableSpace X := borel X
          letI : BorelSpace X := ⟨rfl⟩
          let bound : ℝ → Prop := fun c =>
            ∀ ε : ℝ, 0 < ε →
              openCoveringNumber X ε ≤
                ENNReal.ofReal c * (⨅ x : X, Measure.hausdorffMeasure r (Metric.ball x ε))
          let infiniteBalls : Prop :=
            ∀ (x : X) (ε : ℝ), 0 < ε → Measure.hausdorffMeasure r (Metric.ball x ε) = ⊤
          ((∃ c : ℝ, 0 < c ∧ bound c) → infiniteBalls) ∧
            (infiniteBalls → bound C) := by
  sorry

end OMA.S_mo_397000
