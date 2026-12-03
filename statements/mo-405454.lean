import Mathlib

/-!
# Is the lattice of bounded Henstock Kurzweil integrable functions countably complete?

Source: https://mathoverflow.net/questions/405454
Credit: @bufoproover

The source asks whether the lattice of Henstock–Kurzweil integrable functions
below an integrable upper bound f is countably complete. It proposes indexing a
countable set and taking the pointwise maximum of the functions with indices up
to and including i. These finite maxima should converge to the pointwise
supremum, which should be integrable by monotone or dominated convergence and
independent of the indexing. The source also asks for a reference.

The functions are real-valued on an arbitrary nondegenerate closed bounded real
interval, represented as the closed box indexed by Fin 1. A function on this
interval is integrable if it has an extension to the ambient line that is
box-integrable for the Henstock parameters with respect to Lebesgue volume.
The order is pointwise, not almost everywhere. The countable set is nonempty
and may be finite. An enumeration, if used, starts at 0 and may repeat members
so that its range is the given set.

The statement uses countable completeness in the Dedekind sense: a common
integrable upper bound gives an integrable least upper bound, and a common
integrable lower bound gives an integrable greatest lower bound. Both extrema
are taken among all real-valued functions on the interval.
-/

namespace OMA.S_mo_405454

def HKIntegrable (I : BoxIntegral.Box (Fin 1)) (g : ↥I.Icc → ℝ) : Prop :=
  ∃ G : (Fin 1 → ℝ) → ℝ,
    (∀ x : ↥I.Icc, G x.val = g x) ∧
      BoxIntegral.Integrable (F := ℝ) I BoxIntegral.IntegrationParams.Henstock G
        (MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul

theorem main : ∀ (I : BoxIntegral.Box (Fin 1)) (S : Set (↥I.Icc → ℝ)),
    S.Countable → S.Nonempty → (∀ g ∈ S, HKIntegrable I g) →
    ((∃ f ∈ upperBounds S, HKIntegrable I f) →
      ∃ g, HKIntegrable I g ∧ IsLUB S g) ∧
    ((∃ f ∈ lowerBounds S, HKIntegrable I f) →
      ∃ g, HKIntegrable I g ∧ IsGLB S g) := by
  sorry

end OMA.S_mo_405454
