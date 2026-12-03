import Mathlib

/-!
# Jump size of process in proof of martingale CLT bounded

Source: https://mathoverflow.net/questions/320580
Credit: @bufoproover

Let M be a real-valued càdlàg local martingale on a filtered probability
space, indexed by nonnegative real times. For ε > 0, let aᵋ[M](t) be the sum
of |ΔM(s)| over times 0 < s ≤ t for which |ΔM(s)| > ε, and let A be its
predictable compensator. A jump at a positive time is the value minus the
left limit, and there is no jump at time zero. The compensator starts at
zero, has nondecreasing càdlàg paths almost surely, and makes aᵋ[M] - A a
local martingale.

Set M̄ᵋ = aᵋ[M] - A and M̲ᵋ = M - M̄ᵋ. The claimed bound is that almost
surely, simultaneously at all times, the absolute size of each jump of M̲ᵋ
is at most 2ε. The statement retains the absolute values in the sum as
written in the source, even though the resulting bound is false.
-/

namespace OMA.S_mo_320580

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

def IsCadlagPath (f : ℝ≥0 → ℝ) : Prop :=
  (∀ t : ℝ≥0, ContinuousWithinAt f (Set.Ici t) t) ∧
    (∀ t : ℝ≥0, 0 < t → ∃ l : ℝ, Tendsto f (nhdsWithin t (Set.Iio t)) (nhds l))

def IsLocalMartingale {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted F X ∧ Locally (fun Y => Martingale Y F μ) F X μ

noncomputable def jump {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω - Function.leftLim (fun s => X s ω) t

noncomputable def largeJumpSum {Ω : Type*} (ε : ℝ) (M : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact ∑' s : ℝ≥0, if 0 < s ∧ s ≤ t ∧ ε < |jump M s ω| then |jump M s ω| else 0

def IsCompensator {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (μ : Measure Ω) (a A : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable F A ∧
    (∀ᵐ ω ∂μ, A 0 ω = 0 ∧ Monotone (fun t => A t ω) ∧
      IsCadlagPath (fun t => A t ω)) ∧
    IsLocalMartingale F μ (a - A)

theorem main :
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ) (ε : ℝ),
      0 < ε →
      IsLocalMartingale F μ M →
      (∀ᵐ ω ∂μ, IsCadlagPath (fun t => M t ω)) →
      ∀ A : ℝ≥0 → Ω → ℝ,
        let a := largeJumpSum ε M
        IsCompensator F μ a A →
        ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, |jump (M - (a - A)) t ω| ≤ 2 * ε := by
  sorry

end OMA.S_mo_320580
