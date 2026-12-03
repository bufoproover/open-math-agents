import Mathlib

/-!
# In the limit, do the intersection points of a string figure define a probability measure on the unit disk?

Source: https://mathoverflow.net/questions/460463
Credit: @bufoproover

Let D be the closed unit disk in ℂ. For each integer n ≥ 1, the string figure
S(n) is the union of the n(n+1)/2 closed segments joining pairs of nth roots
of unity. The pairs are unordered, and equal endpoints give a singleton segment.

Let I(n) be the finite set of points common to two distinct segments of this
figure. Distinctness is as sets, so reversing the endpoints does not produce
a second segment. Shared endpoints count, and each intersection point is
counted only once. Put T(n) = |I(n)|.

For U open in the subspace topology of D, let M_n(U) = |I(n) ∩ U| / T(n).
These ratios come from the uniform atomic probability measure on I(n), viewed
as a Borel probability measure on D. The ratios are indexed by n ≥ 2 because
I(1) is empty. Limits are real limits as n tends to infinity through those
indices.

Does M(U) = lim M_n(U) exist for every such U? If so, does M define a
countably additive probability measure on the Borel sets of D, and if it does,
can that measure be given by integrating a density with respect to planar
Lebesgue measure on D? The statement formalizes the negative answer to the
first question, so the conditional follow-ups do not apply.
-/

namespace OMA.S_mo_460463

open Filter

abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

abbrev FigureIndex := {n : ℕ // 1 ≤ n}

abbrev RatioIndex := {n : ℕ // 2 ≤ n}

def stringSegments (n : FigureIndex) : Set (Set ℂ) :=
  {s | ∃ a b : ↥(rootsOfUnity n.val ℂ),
    s = segment ℝ (a.val : ℂ) (b.val : ℂ)}

def intersectionPoints (n : FigureIndex) : Set Disk :=
  {z | ∃ s ∈ stringSegments n, ∃ t ∈ stringSegments n,
    s ≠ t ∧ z.val ∈ s ∧ z.val ∈ t}

noncomputable def ratio (n : RatioIndex) (U : Set Disk) : ℝ :=
  let I := intersectionPoints ⟨n.val, Nat.le_trans (by decide : (1 : ℕ) ≤ 2) n.property⟩
  ((I ∩ U).ncard : ℝ) / (I.ncard : ℝ)

theorem main :
    ¬ (∀ U : Set Disk, IsOpen U → ∃ L : ℝ,
      Tendsto (fun n : RatioIndex => ratio n U) atTop (nhds L)) := by
  sorry

end OMA.S_mo_460463
