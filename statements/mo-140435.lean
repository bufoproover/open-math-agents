import Mathlib

/-!
# Finding an invisible circle by drawing another line

Source: https://mathoverflow.net/questions/140435
Credit: @bufoproover

An invisible circle in the real Euclidean plane has radius at most 1. The
two given lines l₁ and l₂ cut chords of lengths d₁ and d₂, respectively,
with 2 > d₁ ≥ d₂ > 0. Find the coordinates of the center by drawing one
more line. If that line cuts the circle in two points, it reports the chord
length. If it is tangent, it reports the coordinates of the point of contact
instead of a length of zero. Only if it misses the circle may one draw one
further line, under the same reply rules.

The given lines are distinct and may be parallel or intersecting. Lines
are numbered in drawing order, and each new line is distinct from the
earlier ones. A line is represented by a unit normal and a signed offset;
distinctness is tested on the sets of points, not on the representations.
A secant reply encodes the length by the positive square of its half-length,
and a tangent reply gives the orthogonal projection of the center onto
the line. The first probe and the probe to use in case of a miss must be
chosen from the given data alone. The probes succeed if any two circles
consistent with the given data that produce the same transcript have the
same center, even though the radius need not be recovered.
-/

namespace OMA.S_mo_140435

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev ProbeLine := {l : Plane × ℝ // ‖l.1‖ = 1}

def linePoints (l : ProbeLine) : Set Plane :=
  {p | inner ℝ l.val.1 p = l.val.2}

noncomputable def signedDistance (l : ProbeLine) (p : Plane) : ℝ :=
  inner ℝ l.val.1 p - l.val.2

noncomputable def halfChordSq (l : ProbeLine) (s : EuclideanGeometry.Sphere Plane) : ℝ :=
  s.radius ^ 2 - (signedDistance l s.center) ^ 2

def Compatible (l₁ l₂ : ProbeLine) (d₁ d₂ : ℝ)
    (s : EuclideanGeometry.Sphere Plane) : Prop :=
  0 < s.radius ∧ s.radius ≤ 1 ∧
    halfChordSq l₁ s = (d₁ / 2) ^ 2 ∧
    halfChordSq l₂ s = (d₂ / 2) ^ 2

abbrev Reply := Option (Plane ⊕ ℝ)

noncomputable def reply (l : ProbeLine) (s : EuclideanGeometry.Sphere Plane) : Reply := by
  classical
  exact
    if 0 < halfChordSq l s then
      some (Sum.inr (halfChordSq l s))
    else if halfChordSq l s = 0 then
      some (Sum.inl (s.center - (signedDistance l s.center) • l.val.1))
    else
      none

noncomputable def transcript (l₃ l₄ : ProbeLine) (s : EuclideanGeometry.Sphere Plane) :
    Reply × Option Reply :=
  match reply l₃ s with
  | none => (none, some (reply l₄ s))
  | some a => (some a, none)

def Claim : Prop :=
    ∀ (l₁ l₂ : ProbeLine) (d₁ d₂ : ℝ),
      linePoints l₁ ≠ linePoints l₂ →
      d₁ < 2 → d₂ ≤ d₁ → 0 < d₂ →
      (∃ s : EuclideanGeometry.Sphere Plane, Compatible l₁ l₂ d₁ d₂ s) →
      ∃ l₃ l₄ : ProbeLine,
        linePoints l₃ ≠ linePoints l₁ ∧
        linePoints l₃ ≠ linePoints l₂ ∧
        linePoints l₄ ≠ linePoints l₁ ∧
        linePoints l₄ ≠ linePoints l₂ ∧
        linePoints l₄ ≠ linePoints l₃ ∧
        ∀ s t : EuclideanGeometry.Sphere Plane,
          Compatible l₁ l₂ d₁ d₂ s →
          Compatible l₁ l₂ d₁ d₂ t →
          transcript l₃ l₄ s = transcript l₃ l₄ t →
          s.center = t.center


theorem main : Claim := by
  sorry

end OMA.S_mo_140435
