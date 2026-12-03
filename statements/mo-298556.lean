import Mathlib

/-!
# Is this a martingale sequence?

Source: https://mathoverflow.net/questions/298556
Credit: @bufoproover

Let X₁, …, X_N be a finite sequence of real-valued random variables on a
probability space, with N ≥ 1. Suppose that |Xᵢ| ≤ R for every 1 ≤ i ≤ N
for a common real bound R, and that
|E[Xₖ | X₁, …, Xₖ₋₁]| ≤ |Xₖ₋₁| for every 2 ≤ k ≤ N.
Both inequalities are interpreted almost surely.

Can one construct a martingale, submartingale, or supermartingale from these
observations? With Fₖ = σ(X₁, …, Xₖ), the construction stated here is
Mₖ = X₁ + ∑_{j=2}^k (Xⱼ − E[Xⱼ | Fⱼ₋₁]).
The sum at k = 1 is empty. The assertion is that M is a martingale for
this natural filtration, so it is both a submartingale and a supermartingale.

In Lean, N = m + 1 and index i in `Fin (m + 1)` represents observation
i.val + 1. For i in `Fin m`, `i.castSucc` and `i.succ` represent consecutive
observations in that order. Measurability of real-valued observations is
expressed using the equivalent `StronglyMeasurable` predicate.
-/

namespace OMA.S_mo_298556

open MeasureTheory

theorem main : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) (R : ℝ)
    (X : Fin (m + 1) → Ω → ℝ)
    (hX : ∀ i, StronglyMeasurable (X i)),
    (∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ R) →
    let F : Filtration (Fin (m + 1)) mΩ :=
      Filtration.natural X (by
        first
        | exact hX
        | exact fun i => (hX i).measurable)
    (∀ i : Fin m, ∀ᵐ ω ∂μ,
      |(μ[X i.succ | F i.castSucc]) ω| ≤ |X i.castSucc ω|) →
    Martingale
      (fun (n : Fin (m + 1)) (ω : Ω) =>
        X 0 ω +
          Finset.sum (Finset.univ.filter (fun i : Fin m => i.succ ≤ n))
            (fun i => X i.succ ω - (μ[X i.succ | F i.castSucc]) ω))
      F μ := by
  sorry

end OMA.S_mo_298556
