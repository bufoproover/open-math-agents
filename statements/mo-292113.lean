import Mathlib

/-!
# Volume of intersection of a ball and cube with arbitrary position in $n$ dimension

Source: https://mathoverflow.net/questions/292113
Credit: @bufoproover

Let A(n, r, x) be the intersection of the ball of radius r centered at x
with the unit cube [0,1]^n. The volume is known when the ball and cube
are concentric, so that every coordinate of x is 1/2. Is there a
generalization of the concentric formula to an arbitrary center x?

Here n is a positive integer, coordinates are indexed by Fin n, and r is a
nonnegative real number. The ball and cube include their boundaries. The
intersection is assumed nonempty, but the center need not belong to the cube.
Volume means the real-valued Lebesgue measure of the intersection.

The affirmative answer is stated as an exact Fourier–Fresnel series, using
the ball–box approach of Aono and Nguyen. For r > 0, translating by −x and
dividing by r gives box endpoints αᵢ = −xᵢ/r and βᵢ = (1 − xᵢ)/r and a unit
ball. The Fourier period L is the maximum squared norm on this box, and the
squared-radius cutoff is s = min(1, L). Each complex Fresnel factor has real
and imaginary parts given by the interval integrals of cos(ω t²) and sin(ω t²),
respectively, from αᵢ to βᵢ. The zero-frequency contribution is written
separately; the remaining terms pair the positive and negative frequencies
and are indexed by k : ℕ with positive frequency number k + 1. HasSum
asserts convergence to the volume minus the zero-frequency contribution.
For r = 0 the volume is zero.
-/

namespace OMA.S_mo_292113

open MeasureTheory
open scoped BigOperators

def ballCubeIntersection {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall x r ∩
    {z | ∀ i : Fin n, 0 ≤ z i ∧ z i ≤ 1}

noncomputable def fresnelFactor (ω a b : ℝ) : ℂ :=
  ⟨(∫ t in a..b, Real.cos (ω * t ^ 2)),
    (∫ t in a..b, Real.sin (ω * t ^ 2))⟩

theorem main :
    ∀ (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r)
      (x : EuclideanSpace ℝ (Fin n)) (hinter : (ballCubeIntersection r x).Nonempty),
      let V := Measure.real volume (ballCubeIntersection r x)
      (r = 0 → V = 0) ∧
        (0 < r →
          let α : Fin n → ℝ := fun i => -(x i) / r
          let β : Fin n → ℝ := fun i => (1 - x i) / r
          let L : ℝ := ∑ i : Fin n, max (α i ^ 2) (β i ^ 2)
          let s : ℝ := min 1 L
          HasSum
            (fun k : ℕ =>
              let m : ℝ := (k : ℝ) + 1
              let ω : ℝ := 2 * Real.pi * m / L
              let phase : ℂ := Complex.ofReal (-(ω * s)) * Complex.I
              r ^ n *
                ((1 - Complex.exp phase) *
                  (∏ i : Fin n, fresnelFactor ω (α i) (β i))).im /
                (Real.pi * m))
            (V - r ^ n * (s / L) * (∏ i : Fin n, (β i - α i)))) := by
  sorry

end OMA.S_mo_292113
