import Mathlib

/-!
# Integrability of connections with partially vanishing curvature

Source: https://mathoverflow.net/questions/330872
Credit: @bufoproover

Let E → B be a smooth real vector bundle with a connection ∇ and a local
frame (e₁, …, eₙ). In this frame, the components v of a local section V
satisfy ∇V = dv + ωv in components, where column a of the connection
one-form ω gives the components of ∇eₐ. The curvature is
Ω = dω + ½[ω, ω]. If Ω vanishes, a change of frame can make ω vanish
locally, though there can be global topological obstructions.

Suppose instead that ΩV = 0. Must there be a local change of frame in
which the connection one-form annihilates the components of V? The
question expects a negative answer. It also asks for a necessary
condition weaker than the sufficient condition ∇V = 0. The necessary
condition given here is that locally there is a smooth map f into the
typical fiber such that ker df and ker ∇V agree at every point. Being
strictly weaker means that this condition holds for some data satisfying
ΩV = 0 even though ∇V does not vanish on any neighborhood of the point.

Since the question is local, use a chart of the finite-dimensional base
manifold without boundary and the given local frame. The base dimension
m and the rank n are arbitrary. Base and fiber coordinates are indexed
by Fin m and Fin n, respectively, starting at zero. The connection
one-form is represented by its matrix coefficients on the coordinate
basis of the tangent space and evaluated by linear extension. Its
exterior derivative on a pair of tangent vectors is the
antisymmetrization of the derivatives taken with those vectors held
constant in the chart.

The data are smooth on an open set U, and ΩV = 0 is tested at every
point of U on every pair of tangent vectors. A local conclusion at x
in U may use any smaller open neighborhood W of x contained in U.
Maps represented on the whole coordinate space have no conditions
imposed outside their stated domains.

A gauge is a smooth pointwise invertible matrix g on W, taking old
components v to new components gv. The new connection form is
(gω − dg)g⁻¹, so it annihilates the new components precisely when
(gω − dg)v = 0 throughout W on every tangent vector.
-/

namespace OMA.S_mo_330872

open scoped BigOperators ContDiff Matrix.Norms.Elementwise

abbrev Coord (n : ℕ) := Fin n → ℝ

abbrev FiberMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

abbrev ConnectionForm (m n : ℕ) :=
  Coord m → Fin m → FiberMatrix n

noncomputable def formValue {m n : ℕ} (form : ConnectionForm m n)
    (y s : Coord m) : FiberMatrix n :=
  ∑ i : Fin m, s i • form y i

noncomputable def curvature {m n : ℕ} (form : ConnectionForm m n)
    (y s t : Coord m) : FiberMatrix n :=
  (fderiv ℝ (fun z : Coord m => formValue form z t) y) s -
    (fderiv ℝ (fun z : Coord m => formValue form z s) y) t +
    formValue form y s * formValue form y t -
    formValue form y t * formValue form y s

noncomputable def covariantDifferential {m n : ℕ} (form : ConnectionForm m n)
    (v : Coord m → Coord n) (y s : Coord m) : Coord n :=
  (fderiv ℝ v y) s + Matrix.mulVec (formValue form y s) (v y)

def Admissible {m n : ℕ} (U : Set (Coord m)) (x : Coord m)
    (form : ConnectionForm m n) (v : Coord m → Coord n) : Prop :=
  IsOpen U ∧ x ∈ U ∧
    (∀ i : Fin m, ContDiffOn ℝ ∞ (fun y : Coord m => form y i) U) ∧
    ContDiffOn ℝ ∞ v U ∧
    ∀ y ∈ U, ∀ s t : Coord m, Matrix.mulVec (curvature form y s t) (v y) = 0

def HasLocalGauge {m n : ℕ} (U : Set (Coord m)) (x : Coord m)
    (form : ConnectionForm m n) (v : Coord m → Coord n) : Prop :=
  ∃ (W : Set (Coord m)) (g : Coord m → FiberMatrix n),
    IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ g W ∧
      (∀ y ∈ W, IsUnit (g y)) ∧
      ∀ y ∈ W, ∀ s : Coord m,
        Matrix.mulVec (g y * formValue form y s - (fderiv ℝ g y) s) (v y) = 0

def LocallyParallel {m n : ℕ} (U : Set (Coord m)) (x : Coord m)
    (form : ConnectionForm m n) (v : Coord m → Coord n) : Prop :=
  ∃ W : Set (Coord m), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
    ∀ y ∈ W, ∀ s : Coord m, covariantDifferential form v y s = 0

def HasLocalDifferentialKernel {m n : ℕ} (U : Set (Coord m)) (x : Coord m)
    (form : ConnectionForm m n) (v : Coord m → Coord n) : Prop :=
  ∃ (W : Set (Coord m)) (f : Coord m → Coord n),
    IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ f W ∧
      ∀ y ∈ W, ∀ s : Coord m,
        (fderiv ℝ f y) s = 0 ↔ covariantDifferential form v y s = 0

theorem main :
    (∃ (m n : ℕ) (U : Set (Coord m)) (x : Coord m)
        (form : ConnectionForm m n) (v : Coord m → Coord n),
      Admissible U x form v ∧ ¬ HasLocalGauge U x form v) ∧
    (∀ (m n : ℕ) (U : Set (Coord m)) (x : Coord m)
        (form : ConnectionForm m n) (v : Coord m → Coord n),
      Admissible U x form v →
        (HasLocalGauge U x form v → HasLocalDifferentialKernel U x form v) ∧
        (LocallyParallel U x form v → HasLocalDifferentialKernel U x form v)) ∧
    (∃ (m n : ℕ) (U : Set (Coord m)) (x : Coord m)
        (form : ConnectionForm m n) (v : Coord m → Coord n),
      Admissible U x form v ∧ HasLocalDifferentialKernel U x form v ∧
        ¬ LocallyParallel U x form v) := by
  sorry

end OMA.S_mo_330872
