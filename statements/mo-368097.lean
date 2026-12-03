import Mathlib

/-!
# Probability of intersecting a rectangle with random straight lines

Source: https://mathoverflow.net/questions/368097
Credit: @bufoproover

An axis-aligned rectangle R of side lengths r₁ and r₂ lies inside an
axis-aligned square S of side lengths s₁ = s₂, with r₁ ≤ s₁ and r₂ ≤ s₂.
At each step, choose one of the two Cartesian axes with probability 1/2,
then choose uniformly a line perpendicular to that axis that cuts the
current region S. If the line cuts R, stop. Otherwise, discard the part of
S that does not contain R and repeat with the retained part in place of S.

Given the vertex coordinates of R relative to S, what is the probability
pᵢ that the stopping line is perpendicular to the sides of R of length rᵢ,
for i in {1, 2}? As noted in the source, p₁ = 1 − p₂.

A rectangle is represented by its lower and upper endpoints on each
axis, with positive side lengths. Containment allows shared boundaries.
Indices 0 and 1 in `Fin 2` stand for the source indices 1 and 2; the labels
distinguish the two directions even if r₁ = r₂. A line cuts R when its
coordinate on the chosen axis is strictly between the corresponding
endpoints of R. Including or excluding boundary contacts does not change
the probabilities.

Each step uses a fresh uniform draw on [0, 1]. Its half-interval selects
the axis, and rescaling within that half gives the uniform cut position
on the chosen axis of the current region. The eventual first-hit
probability sums the probabilities of exactly n misses followed by a hit
on the specified axis, for n starting at zero.

The answer is given by a convergent series in the endpoint coordinates.
Its term for n is obtained by applying the miss operator n times to the
one-step hit weight rᵢ divided by twice the current width on axis i, and
evaluating at the initial square. The miss operator integrates over the
two ranges of missed cuts on each axis, evaluating its argument at the
retained rectangle and dividing by twice the width on that axis.
-/

namespace OMA.S_mo_368097

open MeasureTheory intervalIntegral
open scoped BigOperators

abbrev Box := (Fin 2 → ℝ) × (Fin 2 → ℝ)

noncomputable def width (B : Box) (i : Fin 2) : ℝ :=
  B.2 i - B.1 i

def withLower (B : Box) (i : Fin 2) (x : ℝ) : Box :=
  (Function.update B.1 i x, B.2)

def withUpper (B : Box) (i : Fin 2) (x : ℝ) : Box :=
  (B.1, Function.update B.2 i x)

noncomputable def drawAxis (u : ℝ) : Fin 2 :=
  if u < (1 / 2 : ℝ) then 0 else 1

noncomputable def cutCoordinate (B : Box) (a : Fin 2) (u : ℝ) : ℝ :=
  B.1 a + width B a * (if a = 0 then 2 * u else 2 * u - 1)

def firstHitAfter (R : Box) (i : Fin 2) :
    (n : ℕ) → Box → (Fin (n + 1) → ℝ) → Prop
  | 0, B, u =>
      let a := drawAxis (u 0)
      a = i ∧ cutCoordinate B a (u 0) ∈ Set.Ioo (R.1 a) (R.2 a)
  | n + 1, B, u =>
      let a := drawAxis (u 0)
      let x := cutCoordinate B a (u 0)
      let v : Fin (n + 1) → ℝ := fun j => u j.succ
      (x ≤ R.1 a ∧ firstHitAfter R i n (withLower B a x) v) ∨
      (R.2 a ≤ x ∧ firstHitAfter R i n (withUpper B a x) v)

noncomputable def finiteHitProbability (R S : Box) (i : Fin 2) (n : ℕ) : ℝ :=
  ((Measure.pi (fun _ : Fin (n + 1) =>
      (volume : Measure ℝ).restrict (Set.Icc 0 1)))
    {u : Fin (n + 1) → ℝ | firstHitAfter R i n S u}).toReal

noncomputable def cutProbability (R S : Box) (i : Fin 2) : ℝ :=
  ∑' n : ℕ, finiteHitProbability R S i n

noncomputable def hitWeight (R : Box) (i : Fin 2) (B : Box) : ℝ :=
  width R i / (2 * width B i)

noncomputable def missOperator (R : Box) (f : Box → ℝ) (B : Box) : ℝ :=
  ∑ a : Fin 2,
    ((∫ x in (B.1 a)..(R.1 a), f (withLower B a x)) +
      (∫ x in (R.2 a)..(B.2 a), f (withUpper B a x))) / (2 * width B a)

theorem main :
    ∀ (R S : Box),
      (∀ i : Fin 2, S.1 i ≤ R.1 i ∧ R.1 i < R.2 i ∧ R.2 i ≤ S.2 i) →
      width S 0 = width S 1 →
      (∀ i : Fin 2,
        HasSum (fun n : ℕ => Nat.iterate (missOperator R) n (hitWeight R i) S)
          (cutProbability R S i)) ∧
      cutProbability R S 0 = 1 - cutProbability R S 1 := by
  sorry

end OMA.S_mo_368097
