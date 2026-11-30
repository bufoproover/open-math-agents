import Mathlib

/-!
# A Divergent Random Walk on Stairs

Source: https://arxiv.org/abs/1808.10121
Credit: @bufoproover

The conjecture asks for a single deterministic, nondecreasing sequence of
finite real parameters, all at least 8 and tending to infinity, such that
the stair walk starting at (1, 1) diverges to infinity with probability one.

The stair consists of (j, j) and (j + 1, j) for j = 1, 2, … .
These points have indices 2 * (j - 1) and 2 * (j - 1) + 1, respectively.
Time starts at 0, and `a t` is the parameter for the update from time t
to time t + 1.

With parameter b, the walk chooses the first coordinate at a diagonal
state and the second coordinate at an off-diagonal state with probability
1/2 + 4/b. It chooses the other coordinate with probability 1/2 - 4/b.
The chosen coordinate is resampled from the target distribution conditional
on the unchanged coordinate. The target assigns weight 1/j² to each point
with second coordinate j. In particular, resampling the second coordinate
at (1, 1) leaves the state unchanged.

The path law is specified by its initial state and the probabilities of
finite histories: extending a history by one state multiplies its
probability by the corresponding one-step transition probability.
Divergence means that almost every path eventually stays at or above
each given stair index.
-/

namespace OMA.S_arxiv_1808_10121

open Filter MeasureTheory ProbabilityTheory

noncomputable def resampleSecond (j l : ℕ) : ℝ :=
  (j : ℝ) ^ 2 / ((j : ℝ) ^ 2 + (l : ℝ) ^ 2)

noncomputable def upFraction (k : ℕ) : ℝ :=
  if k % 2 = 0 then 1 / 2 else resampleSecond (k / 2 + 1) (k / 2 + 2)

noncomputable def downFraction (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k % 2 = 0 then resampleSecond (k / 2 + 1) (k / 2) else 1 / 2

noncomputable def stairRow (b : ℝ) (k : ℕ) : Measure ℕ :=
  let pUp := (1 / 2 + 4 / b) * upFraction k
  let pDown := (1 / 2 - 4 / b) * downFraction k
  ENNReal.ofReal pUp • Measure.dirac (k + 1) +
    ENNReal.ofReal pDown • Measure.dirac (k - 1) +
    ENNReal.ofReal (1 - (pUp + pDown)) • Measure.dirac k

noncomputable def stairKernel (b : ℝ) : Kernel ℕ ℕ where
  toFun := stairRow b
  measurable' := measurable_of_countable (stairRow b)

def historyCylinder (x : ℕ → ℕ) (n : ℕ) : Set (ℕ → ℕ) :=
  {path | ∀ t ≤ n, path t = x t}

def IsStairPathLaw (a : ℕ → ℝ) (μ : Measure (ℕ → ℕ)) : Prop :=
  IsProbabilityMeasure μ ∧
    μ {path | path 0 = 0} = 1 ∧
    ∀ (n : ℕ) (x : ℕ → ℕ),
      μ (historyCylinder x (n + 1)) =
        μ (historyCylinder x n) * (stairKernel (a n) (x n)) {x (n + 1)}

def Claim : Prop :=
    ∃ (a : ℕ → ℝ) (μ : Measure (ℕ → ℕ)),
      (∀ t, 8 ≤ a t) ∧ Monotone a ∧ Tendsto a atTop atTop ∧
        IsStairPathLaw a μ ∧ (∀ᵐ path ∂μ, Tendsto path atTop atTop)

theorem main : Claim := by
  sorry

end OMA.S_arxiv_1808_10121
