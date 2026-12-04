import Mathlib

/-!
# Hausdorff dimension and sigma finiteness

Source: https://mathoverflow.net/questions/271482
Credit: @bufoproover

If a function f : ℝ → ℝ is Hölder continuous for every exponent 0 < α < 1,
then its graph has Hausdorff dimension 1. Is there such a function whose
graph is not σ-finite with respect to one-dimensional Hausdorff measure?

For each α, one finite Hölder constant may depend on α but must work for
all pairs of real inputs. The graph consists of all points (x, f x) in the
Euclidean plane. Non-σ-finiteness means that the restriction of
one-dimensional Hausdorff measure to this graph is not σ-finite.
-/

namespace OMA.S_mo_271482

open MeasureTheory

theorem main :
    ∃ f : ℝ → ℝ,
      let G : Set (EuclideanSpace ℝ (Fin 2)) :=
        Set.range (fun x : ℝ => WithLp.toLp 2 ![x, f x])
      (∀ α : NNReal, 0 < α → α < 1 → ∃ C : NNReal, HolderWith C α f) ∧
        dimH G = 1 ∧
        ¬ SigmaFinite ((Measure.hausdorffMeasure 1).restrict G) := by
  sorry

end OMA.S_mo_271482
