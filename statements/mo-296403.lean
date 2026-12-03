import Mathlib

/-!
# Approximating 1_I, I ⊆ [0,1], by trigonometric polynomials

Source: https://mathoverflow.net/questions/296403
Credit: @bufoproover

Let I be a subinterval of [0,1]. How well can its indicator be approximated
in L¹ on ℝ/ℤ by a trigonometric polynomial of degree at most R, and can the
order of the error be improved by choosing any 2R + 1 distinct frequencies
instead of using the consecutive frequencies from −R to R? Ask the same
questions for the sawtooth x ↦ {x}. The source suggests that the two settings
may be equivalent and asks whether approximations related to the
Beurling–Selberg majorant are approximately optimal.

Here R is a nonnegative integer, all frequencies r are integers, and the
coefficients of e(rx) = exp(2πirx) are complex and may be zero. Thus choosing
2R + 1 distinct indices allows at most 2R + 1 nonzero coefficients. The L¹
error is the Lebesgue integral over [0,1] of the complex modulus of the
difference, corresponding to normalized Haar measure on ℝ/ℤ. The interval
may include or exclude either endpoint, which does not affect the error.
The sawtooth is the fractional part x − floor(x), in [0,1).

The best error is the infimum over the indicated class, without any
attainment requirement. For each fixed interval of length strictly between
zero and one, and for the sawtooth, the best errors in the two classes are
separately of order 1/R as R tends to infinity. The comparison uses
1/(R + 1), and the comparison constants for an interval may depend on that
interval but not on R. For intervals of length zero or one, both best
errors are zero for every R.
-/

namespace OMA.S_mo_296403

open MeasureTheory
open scoped BigOperators

noncomputable def approximationError (f : ℝ → ℂ) (S : Finset ℤ)
    (c : ℤ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ‖f x - (∑ r ∈ S, c r * (Real.fourierChar ((r : ℝ) * x) : ℂ))‖

noncomputable def degreeError (f : ℝ → ℂ) (R : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ c : ℤ → ℂ,
    d = approximationError f (Finset.Icc (-(R : ℤ)) (R : ℤ)) c}

noncomputable def sparseError (f : ℝ → ℂ) (R : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ (S : Finset ℤ) (c : ℤ → ℂ),
    S.card = 2 * R + 1 ∧ d = approximationError f S c}

theorem main :
    let rate : ℕ → ℝ := fun R => 1 / ((R : ℝ) + 1)
    (∀ I : Set ℝ, I.OrdConnected → I ⊆ Set.Icc 0 1 →
      let f := I.indicator (fun _ : ℝ => (1 : ℂ))
      let len := (volume : Measure ℝ).real I
      (0 < len ∧ len < 1 →
        Asymptotics.IsTheta Filter.atTop (degreeError f) rate ∧
        Asymptotics.IsTheta Filter.atTop (sparseError f) rate) ∧
      (len = 0 ∨ len = 1 →
        ∀ R : ℕ, degreeError f R = 0 ∧ sparseError f R = 0)) ∧
    (let f : ℝ → ℂ := fun x => Complex.ofReal (Int.fract x)
     Asymptotics.IsTheta Filter.atTop (degreeError f) rate ∧
     Asymptotics.IsTheta Filter.atTop (sparseError f) rate) := by
  sorry

end OMA.S_mo_296403
