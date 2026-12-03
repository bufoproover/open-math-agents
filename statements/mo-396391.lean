import Mathlib

/-!
# Explicit dual basis for the cotangent bundle for complex projective space

Source: https://mathoverflow.net/questions/396391
Credit: @bufoproover

The module of global sections of the cotangent bundle of complex projective
space is finitely generated projective and thus has a dual basis. Give an
explicit formula for a dual basis, in particular on the affine chart sending
`(u₁, …, uₙ)` to `[u₁ : … : uₙ : 1]`.

Here `n` is any natural number, and the module is that of smooth real one-forms
over the smooth real-valued functions on the underlying real manifold. A dual
basis is a finite family of global smooth one-forms `αₐ` and global smooth
vector fields `Xₐ` such that `β = ∑ₐ β(Xₐ) αₐ` for every one-form `β`.
The identity is stated fiberwise; the family need not be a local frame.

Homogeneous positions are indexed by `Fin (n + 1)`. In chart `k`, the
coordinate in position `k` is normalized to `1`, and the other coordinates
are listed in order using `Fin n`. Thus `k = Fin.last n` gives the requested
chart. Smoothness and agreement under the differentials of the chart changes
express that the formulas define global sections. Chart changes are used
only at points in the overlap.

The formula uses every ordered pair of homogeneous positions `(i, j)`,
with `false` selecting the real part and `true` the imaginary part of the
`(i, j)` entry of `P = zz*/(z*z)`. The one-form is the real differential of
that scalar function. The corresponding vector field is the infinitesimal
projective action of `(Eᵢⱼ + Eⱼᵢ)/2` or `I(Eᵢⱼ - Eⱼᵢ)/2`, respectively,
where `Eᵢⱼ` is a matrix unit and `I` is the imaginary unit.
-/

namespace OMA.S_mo_396391

open scoped BigOperators ContDiff

abbrev Coordinates (n : ℕ) := Fin n → ℂ

abbrev Covector (n : ℕ) := Coordinates n →L[ℝ] ℝ

abbrev DualIndex (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Bool

noncomputable def homogeneous {n : ℕ} (k : Fin (n + 1))
    (u : Coordinates n) : Fin (n + 1) → ℂ :=
  k.insertNth (α := fun _ => ℂ) 1 u

noncomputable def chartPoint {n : ℕ} (k : Fin (n + 1))
    (u : Coordinates n) : Projectivization ℂ (Fin (n + 1) → ℂ) :=
  Projectivization.mk ℂ (homogeneous k u) (by
    intro h
    have hk : homogeneous k u k = 0 := congrFun h k
    simp [homogeneous, Fin.insertNth_apply_same] at hk)

noncomputable def changeChart {n : ℕ} (k l : Fin (n + 1))
    (u : Coordinates n) : Coordinates n :=
  let z := homogeneous k u
  fun j => z (l.succAbove j) / z l

noncomputable def projectorComponent {n : ℕ} (k : Fin (n + 1))
    (a : DualIndex n) (u : Coordinates n) : ℝ :=
  let z := homogeneous k u
  let p := z a.1 * star (z a.2.1) /
    (∑ j : Fin (n + 1), star (z j) * z j)
  if a.2.2 then p.im else p.re

noncomputable def dualForm {n : ℕ} (k : Fin (n + 1))
    (a : DualIndex n) (u : Coordinates n) : Covector n :=
  fderiv ℝ (projectorComponent k a) u

noncomputable def generator {n : ℕ}
    (a : DualIndex n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  let e := Matrix.single a.1 a.2.1 (1 : ℂ)
  let f := Matrix.single a.2.1 a.1 (1 : ℂ)
  if a.2.2 then (Complex.I / 2) • (e - f) else (1 / 2 : ℂ) • (e + f)

noncomputable def dualVector {n : ℕ} (k : Fin (n + 1))
    (a : DualIndex n) (u : Coordinates n) : Coordinates n :=
  let z := homogeneous k u
  let w := Matrix.mulVec (generator a) z
  fun j => w (k.succAbove j) - z (k.succAbove j) * w k

theorem main : ∀ n : ℕ,
    (∀ (a : DualIndex n) (k : Fin (n + 1)),
      ContDiff ℝ ∞ (dualForm k a) ∧ ContDiff ℝ ∞ (dualVector k a)) ∧
    (∀ (a : DualIndex n) (k l : Fin (n + 1)) (u v : Coordinates n),
      chartPoint k u = chartPoint l v →
      let D := fderiv ℝ (changeChart k l) u
      D (dualVector k a u) = dualVector l a v ∧
        (dualForm l a v).comp D = dualForm k a u) ∧
    (∀ (k : Fin (n + 1)) (u : Coordinates n) (β : Covector n),
      β = ∑ a : DualIndex n, (β (dualVector k a u)) • dualForm k a u) := by
  sorry

end OMA.S_mo_396391
