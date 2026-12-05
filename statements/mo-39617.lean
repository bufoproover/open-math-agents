import Mathlib

/-!
# Geodesic confluence as witness to a local extrinsic bound

Source: https://mathoverflow.net/questions/39617
Credit: @bufoproover

Let S be a smooth closed surface embedded in Euclidean three-space, where
closed means compact and without boundary. An empty tangent ball at x ∈ S
is an open Euclidean ball disjoint from S whose boundary sphere is tangent
to S at x. On each side, maximality is by inclusion. The local reach ρ(x)
is the smaller of the two maximal radii. We take the supremum of the radii
for which the two opposite tangent balls are both empty; if one side admits
arbitrarily large balls, only the other side limits this supremum.

Suppose two geodesic segments α and γ for the induced metric leave p ∈ S
in distinct directions and meet again at q ∈ S. They are parametrized on
[0, 1] with positive constant speed and normal ambient acceleration, using
derivatives within the interval. The tangent plane is represented by the
real tangent cone, and the initial directions are the normalized initial
velocities. Neither segment is required to minimize length. The common
terminal point q need not be the first reunion or be different from p.

Show that some z on either segment, including its endpoints, satisfies
ρ(z) ≤ (ℓ(α) + ℓ(γ)) / (2π), where ℓ is Euclidean arc length over [0, 1]
(the total variation of the parametrized curve).
-/

namespace OMA.S_mo_39617

open scoped ContDiff

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

def IsClosedSurface (S : Set E3) : Prop :=
  IsCompact S ∧
    ∃ atlas : ChartedSpace E2 ↥S,
      letI := atlas
      ∃ h : IsManifold (modelWithCornersSelf ℝ E2) ∞ ↥S,
        letI := h
        Manifold.IsSmoothEmbedding
          (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E3) ∞
          (Subtype.val : ↥S → E3)

def IsNormalAt (S : Set E3) (x n : E3) : Prop :=
  ∀ v ∈ tangentConeAt ℝ S x, inner ℝ n v = 0

noncomputable def localReach (S : Set E3) (x : E3) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∃ n : E3,
    ‖n‖ = 1 ∧ IsNormalAt S x n ∧
      Disjoint (Metric.ball (x + r • n) r) S ∧
      Disjoint (Metric.ball (x - r • n) r) S}

def IsGeodesicSegment (S : Set E3) (c : ℝ → E3) : Prop :=
  Set.MapsTo c unitInterval S ∧
    ContDiffOn ℝ ∞ c unitInterval ∧
    0 < ‖derivWithin c unitInterval 0‖ ∧
    ∀ t ∈ unitInterval,
      ‖derivWithin c unitInterval t‖ = ‖derivWithin c unitInterval 0‖ ∧
        IsNormalAt S (c t) (derivWithin (derivWithin c unitInterval) unitInterval t)

noncomputable def initialDirection (c : ℝ → E3) : E3 :=
  let v := derivWithin c unitInterval 0
  ‖v‖⁻¹ • v

theorem main :
    ∀ (S : Set E3), IsClosedSurface S →
    ∀ (p q : ↥S) (α γ : ℝ → E3),
      IsGeodesicSegment S α → IsGeodesicSegment S γ →
      α 0 = p.val → γ 0 = p.val →
      α 1 = q.val → γ 1 = q.val →
      initialDirection α ≠ initialDirection γ →
      ∃ z ∈ (α '' unitInterval) ∪ (γ '' unitInterval),
        localReach S z ≤
          ((eVariationOn α unitInterval).toReal + (eVariationOn γ unitInterval).toReal) /
            (2 * Real.pi) := by
  sorry

end OMA.S_mo_39617
