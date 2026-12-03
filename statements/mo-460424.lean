import Mathlib

/-!
# Simultaneous computation of the three Weber modular functions

Source: https://mathoverflow.net/questions/460424
Credit: @bufoproover

For τ in the complex upper half-plane, let η be the Dedekind eta function and
define the ordered triple `(f, f₁, f₂)` at τ by
`exp(-πi/24) η((τ+1)/2) / η(τ)`, `η(τ/2) / η(τ)`, and
`√2 η(2τ) / η(τ)`, with the positive real square root of 2. The definitions
use four eta evaluations. The identity `f f₁ f₂ = √2` reduces this to three.
Can all three values be computed with two eta evaluations? The relation
`f₁^8 + f₂^8 = f^8` gives relations among powers but does not by itself
resolve the root choices. The source also asks whether computing just
`f^24 + f₂^24` and `f₁^6` might be easier.

Here a two-evaluation solution means exact reconstruction at every τ. A finite
list of modular moves takes τ to a point z in the closed standard fundamental
domain `|Re z| ≤ 1/2`, `|z| ≥ 1`. The list is applied in order; `none` denotes
inversion `z ↦ -1/z` and `some n` denotes translation by the integer n. The
only eta evaluations are at `(z+1)/2` and `z/2`. Reconstruction uses
`exp(log(u)/24)` with the principal complex logarithm for the 24th root of
the normalized value, where the normalization uses `q = exp(2πiz)`. The
moves are then undone on the triple in reverse order without further eta
evaluations. Only eta evaluations are counted; no runtime bound is asserted.
-/

namespace OMA.S_mo_460424

noncomputable def weberPhase : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I / 24)

noncomputable def weber (τ : UpperHalfPlane) : ℂ × ℂ × ℂ :=
  let z : ℂ := τ
  let e := ModularForm.eta z
  (weberPhase⁻¹ * ModularForm.eta ((z + 1) / 2) / e,
   ModularForm.eta (z / 2) / e,
   (Real.sqrt 2 : ℂ) * ModularForm.eta (2 * z) / e)

noncomputable def recoverWeber (z : UpperHalfPlane) (a b : ℂ) : ℂ × ℂ × ℂ :=
  let A := weberPhase⁻¹ * a
  let A8 := A ^ (8 : ℕ)
  let B8 := b ^ (8 : ℕ)
  let q := Function.Periodic.qParam 1 (z : ℂ)
  let u := A8 * B8 * (A8 - B8) / (16 * q)
  let e := Complex.exp ((Real.pi : ℂ) * Complex.I * (z : ℂ) / 12) *
    Complex.exp (Complex.log u / 24)
  let x := A / e
  let y := b / e
  (x, y, (Real.sqrt 2 : ℂ) / (x * y))

noncomputable def move (z : UpperHalfPlane) (s : Option ℤ) : UpperHalfPlane :=
  match s with
  | none => ModularGroup.S • z
  | some n => (ModularGroup.T ^ n) • z

noncomputable def undoWeberMove (s : Option ℤ) (v : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  match s with
  | none => (v.1, v.2.2, v.2.1)
  | some n =>
      let m := weberPhase ^ n
      let c := v.2.2 / m ^ (2 : ℕ)
      if n % 2 = 0 then
        (m * v.1, m * v.2.1, c)
      else
        (m * v.2.1, m * v.1, c)

theorem main :
    ∀ τ : UpperHalfPlane, ∃ w : List (Option ℤ),
      let z := w.foldl move τ
      z ∈ ModularGroup.fd ∧
        w.foldr undoWeberMove
          (recoverWeber z
            (ModularForm.eta (((z : ℂ) + 1) / 2))
            (ModularForm.eta ((z : ℂ) / 2))) = weber τ := by
  sorry

end OMA.S_mo_460424
