import Mathlib

/-!
# A Stochastic Dynamical Billiard

Source: https://mathoverflow.net/questions/282145
Credit: @bufoproover

Fix positive reals a, b, and v. A particle moves at speed v in the closed
rectangle [0,a] × [0,b]. In the interior it moves with constant velocity.
At a vertical side away from a vertex, its horizontal velocity reverses and
its vertical velocity is unchanged. At a horizontal side away from a vertex,
the outgoing velocity points into the rectangle and its convex angle with
(1,0) is uniform on [0,π]. At a vertex, the outgoing velocity points into
the rectangle and its convex angle with (1,0) at a left vertex, or with
(-1,0) at a right vertex, is uniform on [0,π/2].

The diffuse reflections use fresh independent draws. The initial position
can be anywhere in the closed rectangle and the initial velocity can be any
vector of magnitude v. At time zero the supplied velocity is used unless it
points out of the rectangle, in which case the applicable reflection rule
is applied immediately, with the vertex rule taking precedence. Tangential
motion along a side continues to the next vertex without counting the
continuous contact as repeated collisions.

For real T > 0 let N(T) count the vertical-side collisions in (0,T], omitting
vertices as permitted by the source. For j = 1 through N(T), let θ_j be the
convex angle of the velocity with (1,0) at collision j. The weight |cos θ_j|
is unchanged by the elastic reflection, so either the incoming or outgoing
velocity gives the same weight. The proposed conclusion is that for every
initial state, the expectation of the sum of these weights, divided by T,
tends to v/(2a) as T tends to infinity.

In the recursion, flight zero starts at time zero and uses draw zero only
if an immediate diffuse reflection is required. The reflection ending flight
n uses draw n + 1. Within a flight, the horizontal coordinate is unfolded
so that vertical-side collisions occur at integer multiples of a.
-/

namespace OMA.S_mo_282145

open MeasureTheory

abbrev Flight := ℝ × (ℝ × ℝ) × (ℝ × ℝ)

noncomputable def drawLaw : Measure (ℕ → ℝ) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure μ := ⟨by
    change (volume : Measure ℝ).restrict (Set.Icc 0 1) Set.univ = 1
    rw [Measure.restrict_apply (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ))]
    norm_num [Real.volume_Icc]⟩
  exact Measure.infinitePi (fun _ : ℕ => μ)

noncomputable def foldX (a z : ℝ) : ℝ :=
  let r := Int.fract (z / (2 * a))
  (2 * a) * min r (1 - r)

noncomputable def redraw (a v x y U : ℝ) : ℝ × ℝ := by
  classical
  exact
    let θ := (if x = 0 ∨ x = a then Real.pi / 2 else Real.pi) * U
    let u := v * Real.cos θ
    let w := v * Real.sin θ
    (if x = a then -u else u, if y = 0 then w else -w)

noncomputable def firstFlight (a b v x y u w U : ℝ) : Flight := by
  classical
  exact
    let outX := (x = 0 ∧ u < 0) ∨ (x = a ∧ 0 < u)
    let outY := (y = 0 ∧ w < 0) ∨ (y = b ∧ 0 < w)
    let vel :=
      if (y = 0 ∨ y = b) ∧ (outX ∨ outY) then redraw a v x y U
      else (if outX then -u else u, w)
    (0, (x, y), vel)

noncomputable def flightEnd (a b x y u w : ℝ) : Option (ℝ × ℝ) := by
  classical
  exact
    if 0 < w then some ((b - y) / w, b)
    else if w < 0 then some (-y / w, 0)
    else if y = 0 ∨ y = b then
      if 0 < u then some ((a - x) / u, y)
      else if u < 0 then some (-x / u, y)
      else none
    else none

noncomputable def flights (a b v : ℝ) (p vel : ℝ × ℝ) (U : ℕ → ℝ) :
    ℕ → Option Flight
  | 0 => some (firstFlight a b v p.1 p.2 vel.1 vel.2 (U 0))
  | n + 1 =>
      match flights a b v p vel U n with
      | none => none
      | some (t, (x, y), (u, w)) =>
          match flightEnd a b x y u w with
          | none => none
          | some (d, yNext) =>
              let xNext := foldX a (x + d * u)
              some (t + d, (xNext, yNext), redraw a v xNext yNext (U (n + 1)))

noncomputable def flightWeight (a b v T : ℝ) (f : Flight) : ℝ := by
  classical
  exact
    let (t, (x, y), (u, w)) := f
    if u = 0 ∨ T ≤ t then 0
    else
      let elapsed :=
        match flightEnd a b x y u w with
        | none => T - t
        | some (d, _) => min (T - t) d
      let q₀ := x / a
      let q₁ := (x + elapsed * u) / a
      let candidates := Finset.Icc (Int.ceil (min q₀ q₁)) (Int.floor (max q₀ q₁))
      let hits := candidates.filter fun k =>
        let s := (a * (k : ℝ) - x) / u
        0 < s ∧ 0 < y + s * w ∧ y + s * w < b
      (hits.card : ℝ) * (abs u / v)

noncomputable def weightedCount (a b v T : ℝ) (p vel : ℝ × ℝ) (U : ℕ → ℝ) : ℝ :=
  tsum fun n : ℕ =>
    match flights a b v p vel U n with
    | none => 0
    | some f => flightWeight a b v T f

theorem main :
    ∀ (a b v : ℝ), 0 < a → 0 < b → 0 < v →
    ∀ (p vel : ℝ × ℝ),
      p.1 ∈ Set.Icc 0 a → p.2 ∈ Set.Icc 0 b →
      vel.1 ^ 2 + vel.2 ^ 2 = v ^ 2 →
      Filter.Tendsto
        (fun T : ℝ => (∫ U, weightedCount a b v T p vel U ∂drawLaw) / T)
        Filter.atTop (nhds (v / (2 * a))) := by
  sorry

end OMA.S_mo_282145
