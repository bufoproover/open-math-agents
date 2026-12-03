import Mathlib

/-!
# Trapped Billiard trajectories on non-convex billiard tables

Source: https://mathoverflow.net/questions/203620
Credit: @bufoproover

Does there exist a domain Ω in the Euclidean plane with smooth, non-convex
boundary in the sense that Ω is not convex, and a billiard trajectory on Ω
whose collision times accumulate in finite time? A domain is a nonempty
connected open set; no boundedness is required. Smooth means C∞: at every
boundary point, in orthonormal coordinates centered there with the vertical
axis pointing inward, the domain is locally above a smooth graph with value
and derivative zero at the origin.

A trajectory is a continuous curve on a real time interval I with values in
the closure of Ω. Its boundary-hitting times form a discrete set. At every
noncollision time t the curve is affine in time on some symmetric closed
interval of positive radius around t contained in I. At every collision time
both one-sided velocity derivatives exist, with time available on both sides.
The outgoing velocity is the incoming velocity minus twice its inner product
with the inward unit normal times that normal. Using the outward normal
gives the same rule.

The affirmative statement asks for collision times indexed by the natural
numbers starting at zero, strictly increasing in the chosen time direction
and converging to a finite real time T. Their collision positions must
converge to a point of the boundary. The curve need not be defined at T.
-/

namespace OMA.S_mo_203620

open Filter Set
open scoped ContDiff Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def SmoothInwardNormal (Ω : Set Plane) (x ν : Plane) : Prop :=
  ‖ν‖ = 1 ∧
    ∃ (e : Plane) (r : ℝ) (f : ℝ → ℝ),
      ‖e‖ = 1 ∧ inner ℝ e ν = 0 ∧ 0 < r ∧
      ContDiffOn ℝ ∞ f (Ioo (-r) r) ∧ f 0 = 0 ∧ HasDerivAt f 0 0 ∧
      ∀ y ∈ Metric.ball x r,
        y ∈ Ω ↔ f (inner ℝ (y - x) e) < inner ℝ (y - x) ν

def BilliardTrajectory (Ω : Set Plane) (I : Set ℝ) (c : ℝ → Plane) : Prop :=
  OrdConnected I ∧ ContinuousOn c I ∧ MapsTo c I (closure Ω) ∧
    IsDiscrete {t : ℝ | t ∈ I ∧ c t ∈ frontier Ω} ∧
    (∀ t ∈ I, c t ∉ frontier Ω →
      ∃ (ε : ℝ) (v : Plane), 0 < ε ∧ Icc (t - ε) (t + ε) ⊆ I ∧
        ∀ s ∈ Icc (t - ε) (t + ε), c s = c t + (s - t) • v) ∧
    (∀ t ∈ I, c t ∈ frontier Ω →
      t ∈ interior I ∧
        ∃ ν vIn vOut : Plane,
          SmoothInwardNormal Ω (c t) ν ∧
          HasDerivWithinAt c vIn (I ∩ Iic t) t ∧
          HasDerivWithinAt c vOut (I ∩ Ici t) t ∧
          vOut = vIn - (2 * inner ℝ vIn ν) • ν)

theorem main :
    ∃ Ω : Set Plane,
      IsOpen Ω ∧ IsConnected Ω ∧ ¬ Convex ℝ Ω ∧
      (∀ x ∈ frontier Ω, ∃ ν : Plane, SmoothInwardNormal Ω x ν) ∧
      ∃ (I : Set ℝ) (c : ℝ → Plane) (τ : ℕ → ℝ) (T : ℝ) (x : Plane),
        BilliardTrajectory Ω I c ∧ StrictMono τ ∧
        (∀ n, τ n ∈ I ∧ c (τ n) ∈ frontier Ω) ∧
        Tendsto τ atTop (𝓝 T) ∧
        x ∈ frontier Ω ∧ Tendsto (fun n => c (τ n)) atTop (𝓝 x) := by
  sorry

end OMA.S_mo_203620
