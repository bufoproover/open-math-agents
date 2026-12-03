import Mathlib

/-!
# Expected Largest Area with Random Lines

Source: https://mathoverflow.net/questions/283979
Credit: @bufoproover

Divide the unit square by `n` random lines. For each line, choose one of the four
sides uniformly and choose a uniform point on that side. Choose a uniform point
from the other three sides by selecting one of them uniformly and independently
sampling its side coordinate. Join the two points by a line. Repeat independently
for `n` trials. What is the expected area of the largest piece?

The square is the closed square `[0,1] × [0,1]`. The sides numbered `0,1,2,3`
are the bottom, right, top, and left sides, respectively. Horizontal sides are
parametrized by the horizontal coordinate and vertical sides by the vertical
coordinate, each in `[0,1]`. The trials are indexed by `Fin n` for `n : ℕ`;
zero trials leave the whole square. In each trial the ordered pair of distinct
sides is uniform over the twelve possibilities, and the two coordinates have
independent uniform laws on `[0,1]`.

A piece is a connected component of the square with the sampled lines removed,
and area is planar Lebesgue measure. On the probability-zero event that two
endpoints of a trial coincide, their affine span is the singleton endpoint.
The answer is expressed as an exact finite average over the `12^n` side
sequences of integrals over the endpoint coordinates. The integrand takes the
largest area among the intersections of the square with one closed half-plane
per line, over all `2^n` sign choices. Empty intersections have area zero,
and a coincident endpoint pair imposes no half-plane constraint.
-/

namespace OMA.S_mo_283979

open MeasureTheory
open scoped BigOperators

abbrev Plane := ℝ × ℝ

abbrev SidePair := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

noncomputable def square : Set Plane :=
  Set.Icc ((0, 0) : Plane) (1, 1)

noncomputable def sidePoint (s : Fin 4) (t : ℝ) : Plane :=
  if s = 0 then (t, 0)
  else if s = 1 then (1, t)
  else if s = 2 then (t, 1)
  else (0, t)

noncomputable def endpoints (s : SidePair) (u : Plane) : Plane × Plane :=
  (sidePoint s.val.1 u.1, sidePoint s.val.2 u.2)

noncomputable def remaining {n : ℕ}
    (s : Fin n → SidePair) (u : Fin n → Plane) : Set Plane :=
  square \ (⋃ i : Fin n,
    let p := endpoints (s i) (u i)
    (affineSpan ℝ ({p.1, p.2} : Set Plane) : Set Plane))

noncomputable def largestArea {n : ℕ}
    (s : Fin n → SidePair) (u : Fin n → Plane) : ℝ :=
  (⨆ z : ↥(remaining s u),
    (volume : Measure Plane) (Subtype.val '' connectedComponent z)).toReal

noncomputable def endpointLaw (n : ℕ) : Measure (Fin n → Plane) :=
  Measure.pi (fun _ : Fin n => (volume : Measure Plane).restrict square)

noncomputable def expectedLargestArea (n : ℕ) : ℝ :=
  letI : MeasurableSpace (Fin n → SidePair) := ⊤
  letI : Nonempty (Fin n → SidePair) := ⟨fun _ => ⟨(0, 1), by decide⟩⟩
  let μ : Measure (Fin n → SidePair) := (PMF.uniformOfFintype (Fin n → SidePair)).toMeasure
  ∫ w, largestArea w.1 w.2 ∂(μ.prod (endpointLaw n))

noncomputable def signedCell {n : ℕ}
    (s : Fin n → SidePair) (u : Fin n → Plane) (signs : Fin n → Bool) : Set Plane :=
  {z | z ∈ square ∧ ∀ i : Fin n,
    let p := endpoints (s i) (u i)
    let a := p.1
    let b := p.2
    let d := (b.1 - a.1) * (z.2 - a.2) - (b.2 - a.2) * (z.1 - a.1)
    if signs i = true then 0 ≤ d else d ≤ 0}

theorem main : ∀ n : ℕ,
    expectedLargestArea n =
      (∑ s : Fin n → SidePair,
        ∫ u, ((Finset.univ : Finset (Fin n → Bool)).sup
          (fun signs => (volume : Measure Plane) (signedCell s u signs))).toReal
          ∂(endpointLaw n)) / (12 : ℝ) ^ n := by
  sorry

end OMA.S_mo_283979
