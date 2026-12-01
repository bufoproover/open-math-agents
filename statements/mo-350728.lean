import Mathlib

/-!
# Are locally integrable functions almost completely determined by their approximate modulus of continuity?

Source: https://mathoverflow.net/questions/350728
Credit: @bufoproover

Consider pointwise functions f : ℝ → ℝ that are locally integrable for Lebesgue
measure. Functions that agree almost everywhere are not identified.

For x ∈ ℝ and a real tolerance e > 0, the approximate left modulus L_f(x, e)
is the supremum in [0, ∞] of the finite real d ≥ 0 such that, for every real
radius 0 < r ≤ d, the Lebesgue integral of |f(t) - f(x)| over [x - r, x],
divided by r, is at most e. The approximate right modulus R_f(x, e) uses
[x, x + r] instead. The condition at radius zero is omitted because the
average is undefined there, so d = 0 is always admissible. The interval
integrals are unchanged by including or excluding endpoints.

Equality almost everywhere of either modulus means that for Lebesgue-almost
every x the corresponding values agree for every e > 0, with the exceptional
set independent of e. In particular, f = g almost everywhere implies
almost-everywhere equality of the corresponding left and right moduli.

If two such functions f and g have equal left moduli almost everywhere and
equal right moduli almost everywhere, must there be an almost-everywhere
constant function c : ℝ → ℝ such that f = g + c almost everywhere or
f = -g + c almost everywhere? The sign is a single choice, not a choice
depending on x. The theorem states the negative answer.
-/

namespace OMA.S_mo_350728

open MeasureTheory intervalIntegral

noncomputable def leftModulus (f : ℝ → ℝ) (x : ℝ) (e : Set.Ioi (0 : ℝ)) :
    ENNReal :=
  sSup (ENNReal.ofReal '' {d : ℝ | 0 ≤ d ∧
    ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in (x - r)..x, |f t - f x| ∂volume) / r ≤ e.1})

noncomputable def rightModulus (f : ℝ → ℝ) (x : ℝ) (e : Set.Ioi (0 : ℝ)) :
    ENNReal :=
  sSup (ENNReal.ofReal '' {d : ℝ | 0 ≤ d ∧
    ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in x..(x + r), |f t - f x| ∂volume) / r ≤ e.1})

def Claim : Prop :=
    ¬ (∀ f g : ℝ → ℝ,
      LocallyIntegrable f volume →
      LocallyIntegrable g volume →
      (∀ᵐ x ∂volume, ∀ e : Set.Ioi (0 : ℝ), leftModulus f x e = leftModulus g x e) →
      (∀ᵐ x ∂volume, ∀ e : Set.Ioi (0 : ℝ), rightModulus f x e = rightModulus g x e) →
      ∃ c : ℝ → ℝ,
        (∃ a : ℝ, ∀ᵐ x ∂volume, c x = a) ∧
          ((∀ᵐ x ∂volume, f x = g x + c x) ∨
           (∀ᵐ x ∂volume, f x = -g x + c x)))


theorem main : Claim := by
  sorry

end OMA.S_mo_350728
