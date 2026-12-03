import Mathlib

/-!
# Tchebychev coordinates on hyperbolic space

Source: https://mathoverflow.net/questions/288040
Credit: @bufoproover

For each natural number $n \ge 3$, is there an open subset $U$ of hyperbolic
$n$-space with infinite hyperbolic volume that admits global Tchebychev
coordinates?

Use the upper half-space model in Euclidean $n$-space. Coordinates are indexed
from $0$ to $n-1$, and the coordinate at index $0$ is the height $z$. The
half-space is $z>0$, with metric $z^{-2}$ times the Euclidean metric and volume
density $z^{-n}$ with respect to Lebesgue measure.

A global coordinate system is a single smooth diffeomorphism from an open
subset of Euclidean $n$-space onto all of $U$, viewed as a parametrization.
It is Tchebychev if each standard coordinate vector is sent by the derivative
at every point of the parameter domain to a vector of hyperbolic length one.
No orthogonality is required.
-/

namespace OMA.S_mo_288040

open MeasureTheory
open scoped ContDiff

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

def height {n : ℕ} (hn : 3 ≤ n) (x : Euc n) : ℝ :=
  x.ofLp ⟨0, by omega⟩

def upperHalfSpace {n : ℕ} (hn : 3 ≤ n) : Set (Euc n) :=
  {x | 0 < height hn x}

noncomputable def hyperbolicVolume {n : ℕ} (hn : 3 ≤ n) : Measure (Euc n) :=
  ((volume : Measure (Euc n)).restrict (upperHalfSpace hn)).withDensity
    (fun x => ENNReal.ofReal ((height hn x ^ n)⁻¹))

theorem main :
    ∀ (n : ℕ) (hn : 3 ≤ n),
      ∃ U : Set (Euc n),
        IsOpen U ∧ U ⊆ upperHalfSpace hn ∧ hyperbolicVolume hn U = ⊤ ∧
        ∃ e : OpenPartialHomeomorph (Euc n) (Euc n),
          e.target = U ∧
          ContDiffOn ℝ ∞ (e : Euc n → Euc n) e.source ∧
          ContDiffOn ℝ ∞ (e.symm : Euc n → Euc n) e.target ∧
          (∀ u ∈ e.source, ∀ i : Fin n,
            ‖(fderivWithin ℝ (e : Euc n → Euc n) e.source u)
                (EuclideanSpace.single i 1)‖ ^ 2 / (height hn (e u)) ^ 2 = 1) := by
  sorry

end OMA.S_mo_288040
