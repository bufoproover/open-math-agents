import Mathlib

/-!
# Positive probability that two autoregressive sample paths have the same sign

Source: https://mathoverflow.net/questions/297380
Credit: @bufoproover

Let `X` and `Y` be real-valued autoregressive processes of order one, with
the same coefficient `0 < β < 1`, deterministic positive starting values
`x₀` and `y₀`, and the same innovation at each step. If the innovations
are stationary and ergodic, what additional assumptions guarantee a
strictly positive probability that `X` and `Y` are positive at exactly
the same times along their two paths?

Time starts at zero for `X` and `Y`. The Lean variable `ε n` denotes the
innovation at time `n + 1`, used in both recurrences from time `n` to time
`n + 1`. Stationarity and ergodicity refer to the left shift under the law
of the entire innovation sequence. Agreement includes time zero and means
equivalence of strict positivity, so zero is counted with the
nonpositive values.

The question asks for sufficient assumptions, not a characterization.
The sufficient condition stated here is that, at every step, the
conditional law of the innovation given the preceding innovations has
full support and assigns mass at most `M * (b - a)` to each interval
`(a, b]` with `a < b`, for a single finite nonnegative constant `M`.
These properties hold for almost every past, with the interval bound
holding simultaneously for all endpoints. The past is empty at the
first step.
-/

namespace OMA.S_mo_297380

open MeasureTheory ProbabilityTheory

def innovationPast {Ω : Type*} (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Fin n → ℝ :=
  fun i => ε i.val ω

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ε X Y : ℕ → Ω → ℝ) (β x₀ y₀ : ℝ)
      (hβpos : 0 < β) (hβlt : β < 1) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
      (hε : ∀ n, Measurable (ε n))
      (hX : ∀ n, Measurable (X n))
      (hY : ∀ n, Measurable (Y n))
      (hstationaryErgodic :
        Ergodic (fun (z : ℕ → ℝ) n => z (n + 1))
          (Measure.map (fun ω n => ε n ω) P))
      (hX₀ : ∀ ω, X 0 ω = x₀)
      (hY₀ : ∀ ω, Y 0 ω = y₀)
      (hXstep : ∀ n ω, X (n + 1) ω = β * X n ω + ε n ω)
      (hYstep : ∀ n ω, Y (n + 1) ω = β * Y n ω + ε n ω)
      (hconditional : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
        ∀ᵐ ω ∂P,
          let ν : Measure ℝ :=
            condDistrib (ε n) (innovationPast ε n) P (innovationPast ε n ω)
          ν.IsOpenPosMeasure ∧
            ∀ a b : ℝ, a < b → ν (Set.Ioc a b) ≤ ENNReal.ofReal (M * (b - a))),
      0 < P {ω | ∀ t : ℕ, (0 < X t ω ↔ 0 < Y t ω)} := by
  sorry

end OMA.S_mo_297380
