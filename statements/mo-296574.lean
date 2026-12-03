import Mathlib

/-!
# Inclusion of Hardy spaces

Source: https://mathoverflow.net/questions/296574
Credit: @bufoproover

Motivated by the implication from L^p convergence to local L^1 convergence
and by the relation between L^p on the real line and Hardy spaces on the
upper half-plane, the source asks whether local H^p convergence implies
local H^q convergence for q ≤ p, and how the endpoints 1 and ∞ fit in.
The affirmative statement includes all exponents 1 ≤ q ≤ p ≤ ∞.

Following the author’s clarification, locality is tested on compact interior
rectangles [a,b] × [c,d], with real endpoints a ≤ b and 0 < c ≤ d. The
seminorm on such a rectangle is the supremum over y ∈ [c,d] of the L^p
seminorm of x ↦ f(x + iy) for Lebesgue measure restricted to [a,b].
At p = 1 this is the integral of the absolute value on the slice, and at
p = ∞ it is the essential supremum on the slice.

The family and its proposed limit are holomorphic on the open upper
half-plane. They are represented by functions on ℂ whose values outside
the upper half-plane are immaterial. The family is indexed by an arbitrary
type and convergence is along a filter. Local convergence means that on
every such rectangle the seminorm of the difference from the limit tends
to zero. The conclusion is convergence to the same limit, with no global
Hardy norm condition.
-/

namespace OMA.S_mo_296574

open Filter MeasureTheory

abbrev upperHalfPlane : Set ℂ := Set.range UpperHalfPlane.coe

noncomputable def localHardySeminorm
    (p : ENNReal) (a b c d : ℝ) (f : ℂ → ℂ) : ENNReal :=
  ⨆ y : Set.Icc c d,
    eLpNorm (fun x : ℝ => f (Complex.mk x (y : ℝ))) p
      ((volume : Measure ℝ).restrict (Set.Icc a b))

def LocalHardyConverges {ι : Type*}
    (p : ENNReal) (l : Filter ι) (f : ι → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ a b c d : ℝ, a ≤ b → 0 < c → c ≤ d →
    Tendsto (fun i => localHardySeminorm p a b c d (fun z => f i z - g z))
      l (nhds 0)

theorem main : ∀ {ι : Type*} (p q : ENNReal) (l : Filter ι)
    (f : ι → ℂ → ℂ) (g : ℂ → ℂ),
    1 ≤ q → q ≤ p →
    (∀ i, DifferentiableOn ℂ (f i) upperHalfPlane) →
    DifferentiableOn ℂ g upperHalfPlane →
    LocalHardyConverges p l f g → LocalHardyConverges q l f g := by
  sorry

end OMA.S_mo_296574
