import Mathlib

/-!
# Random spherical caps cover a spherical cap

Source: https://mathoverflow.net/questions/267347
Credit: @bufoproover

Let `S^{n-1}` be the unit sphere in `n`-dimensional real Euclidean space.
For a unit vector `x` and an angle `θ` in radians, let `C(x, θ)` be the
closed spherical cap of unit vectors `z` with `zᵀx ≥ cos θ`.

Let `x` and `y` be unit vectors whose unoriented angle `α` lies in
`(π/2, 3π/4)`. Draw `m` unit vectors `aᵢ` independently and uniformly
from `C(x, π/2)`. What is the probability that some `β ∈ (0, π/4)`
satisfies `C(y, β) ⊆ ⋃ᵢ C(aᵢ, π/2)`?

The dimension `n` and sample count `m` are natural numbers. The indices
`1` through `m` are represented by `Fin m`, with `i` corresponding to
`i.val + 1` and with the empty union when `m = 0`. The joint law is the
finite product of spherical surface measure restricted to `C(x, π/2)`
and normalized to have total mass one.

For a prescribed `β`, `coveringEvent m y β` requires every point of
`C(y, β)` to belong to at least one sampled hemisphere. The question
here instead quantifies over `β` inside the event, so the radius may
depend on the sampled vectors. The exact probability for that event is
`1 - (α/π)^m`.
-/

namespace OMA.S_mo_267347

open MeasureTheory

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev UnitSphere (n : ℕ) := ↥(Metric.sphere (0 : Ambient n) 1)

def cap {n : ℕ} (x : UnitSphere n) (θ : ℝ) : Set (UnitSphere n) :=
  {z | Real.cos θ ≤ inner ℝ (z : Ambient n) (x : Ambient n)}

noncomputable def hemisphereLaw {n : ℕ} (x : UnitSphere n) :
    Measure (UnitSphere n) :=
  ProbabilityTheory.cond (volume : Measure (Ambient n)).toSphere
    (cap x (Real.pi / 2))

def coveringEvent {n : ℕ} (m : ℕ) (y : UnitSphere n) (β : ℝ) :
    Set (Fin m → UnitSphere n) :=
  {a | cap y β ⊆ ⋃ i : Fin m, cap (a i) (Real.pi / 2)}

theorem main :
    ∀ (n m : ℕ) (x y : UnitSphere n) (α : ℝ),
      InnerProductGeometry.angle (x : Ambient n) (y : Ambient n) = α →
      α ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4) →
      (Measure.pi (fun _ : Fin m => hemisphereLaw x))
          {a : Fin m → UnitSphere n |
            ∃ β ∈ Set.Ioo 0 (Real.pi / 4), a ∈ coveringEvent m y β} =
        ENNReal.ofReal (1 - (α / Real.pi) ^ m) := by
  sorry

end OMA.S_mo_267347
