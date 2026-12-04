import Mathlib

/-!
# Hardy-Littlewood in Sobolev Spaces

Source: https://mathoverflow.net/questions/323465
Credit: @bufoproover

In dimension three, for `0 < ν < 3`, let `Tν f(v)` be the integral of
`‖v - w‖^(-ν) f(w)` over `w ∈ ℝ³`. The source starts from the
Hardy–Littlewood–Sobolev bound from `Lᵖ` to `Lᑫ` for `1 < p < q < ∞` with
`1/q = 1/p - (3 - ν)/3`. It asks whether at `q = ∞` the `Lᵖ` norm can be
replaced by an `H^s` norm, how `s` depends on `ν`, and in particular
whether one can take `s < 1/2` when `ν < 2`. The motivation is that
formally setting `q = ∞` and `ν = 2` gives `p = 3`, corresponding to
one half of a derivative by Sobolev embedding. The source also mentions
an embedding into `L^{p,1}` as a possible route to the bound.

Here `ℝ³` has coordinates indexed by `Fin 3`, the Euclidean norm, and
Lebesgue measure. For `0 < ν < 3`, `Real.rpow` gives the kernel value zero
at the origin, which does not affect the integral. For complex-valued
Schwartz functions and real `s`, the inhomogeneous `H^s` norm is the
square root of the integral of `(1 + ‖ξ‖²)^s ‖𝓕 f(ξ)‖²`, using Mathlib's
Fourier transform with phase `-2π i ⟨v, ξ⟩`. The `L∞` norm is the essential
supremum of the magnitude.

A bound means that one positive finite constant, allowed to depend on
`ν` and `s` but not on `f`, works for every such Schwartz function.
The bound holds exactly when `3/2 < ν` and `ν - 3/2 < s`. Thus an
admissible `s < 1/2` exists exactly for `3/2 < ν < 2`.
-/

namespace OMA.S_mo_323465

open MeasureTheory
open scoped FourierTransform

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def sobolevNorm (s : ℝ) (f : SchwartzMap E3 ℂ) : ℝ :=
  Real.sqrt (∫ ξ : E3,
    Real.rpow (1 + ‖ξ‖ ^ 2) s * ‖(𝓕 (f : E3 → ℂ)) ξ‖ ^ 2 ∂volume)

noncomputable def rieszIntegral (ν : ℝ) (f : SchwartzMap E3 ℂ) (v : E3) : ℂ :=
  ∫ w : E3, Complex.ofReal (Real.rpow ‖v - w‖ (-ν)) * f w ∂volume

theorem main :
    ∀ (ν s : ℝ), 0 < ν → ν < 3 →
      ((∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap E3 ℂ,
          eLpNormEssSup (rieszIntegral ν f) volume ≤
            ENNReal.ofReal (C * sobolevNorm s f)) ↔
        (3 / 2 : ℝ) < ν ∧ ν - 3 / 2 < s) := by
  sorry

end OMA.S_mo_323465
