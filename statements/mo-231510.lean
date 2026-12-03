import Mathlib

/-!
# Volume preserving conjugacy in Hartman-Grobman theorem

Source: https://mathoverflow.net/questions/231510
Credit: @bufoproover

The Hartman-Grobman theorem gives a germ of a homeomorphism h conjugating
a C¹ diffeomorphism germ f at a fixed point x to its hyperbolic differential
Df(x). If f preserves standard volume, can h also be chosen to preserve
standard volume?

The question is stated affirmatively for every finite dimension n, with
coordinates indexed by Fin n. A diffeomorphism germ is represented by a C¹
diffeomorphism between open neighborhoods of x. Hyperbolicity means that no
complex eigenvalue of Df(x) has modulus one. Standard volume is Lebesgue
measure, and a local map preserves volume if it pushes Lebesgue measure on
its source to Lebesgue measure on its target, both restricted to those sets.

The conjugating germ is represented by a homeomorphism between open
neighborhoods of x and 0, sending x to 0. The germ identity
h ∘ f ∘ h⁻¹ = Df(x) is expressed as h(f(y)) = Df(x)(h(y)) on some open
neighborhood of x where both sides are defined.
-/

namespace OMA.S_mo_231510

open MeasureTheory

abbrev Ambient (n : ℕ) := Fin n → ℝ

def PreservesVolume {n : ℕ} (e : OpenPartialHomeomorph (Ambient n) (Ambient n)) : Prop :=
  MeasurePreserving (fun y : e.source => e (y : Ambient n))
    (Measure.comap (Subtype.val : e.source → Ambient n) volume)
    (volume.restrict e.target)

theorem main :
    ∀ (n : ℕ) (x : Ambient n)
      (f : PartialDiffeomorph (modelWithCornersSelf ℝ (Ambient n))
        (modelWithCornersSelf ℝ (Ambient n)) (Ambient n) (Ambient n) 1),
      let e := f.toOpenPartialHomeomorph
      let A := fderiv ℝ (fun y : Ambient n => e y) x
      x ∈ e.source →
      e x = x →
      PreservesVolume e →
      (∀ z : ℂ, ((LinearMap.charpoly A.toLinearMap).map (algebraMap ℝ ℂ)).IsRoot z →
        ‖z‖ ≠ 1) →
      ∃ h : OpenPartialHomeomorph (Ambient n) (Ambient n),
        x ∈ h.source ∧ h x = 0 ∧ PreservesVolume h ∧
          ∃ W : Set (Ambient n), IsOpen W ∧ x ∈ W ∧
            ∀ y ∈ W, y ∈ e.source ∧ y ∈ h.source ∧ e y ∈ h.source ∧
              h (e y) = A (h y) := by
  sorry

end OMA.S_mo_231510
