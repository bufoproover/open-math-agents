import Mathlib

/-!
# An algebraic foliation of ℂ² with real coefficients whose all complex limit cycles intersect the real plane ℝ²

Source: https://mathoverflow.net/questions/414036
Credit: @bufoproover

Is there a polynomial vector field on ℝ² such that every complex limit cycle
of the corresponding foliation of ℂ² intersects the real plane ℝ²?
The case of no complex limit cycles is excluded: at least one nonsingular
leaf must have nontrivial holonomy group.

The two component polynomials have real coefficients and no degree bound.
Their variables are indexed by `Fin 2`, with index 0 for the first coordinate
and index 1 for the second. The complexification evaluates the same
polynomials at complex coordinates. The nonsingular foliation is taken on the
complement of the zero set of this complexified field, and the real plane
consists of the points whose two imaginary parts are zero.

A complex limit cycle is a whole nonsingular leaf with a nonidentity
holonomy germ, not the particular loop that produces that germ. Leaf
membership is encoded by finite chains of connected plaques in holomorphic
flow boxes. A holonomy loop is encoded by a chain of `n` plaque transports,
with transverse parametrizations indexed from 0 through `n`. Nearby points
with the same parameter are matched along each plaque. The last
parametrization returns to the initial transversal, and the induced return
map on its parameter must differ from the identity as a germ at 0.
-/

namespace OMA.S_mo_414036

open Filter
open scoped Topology

abbrev Plane := ℂ × ℂ

abbrev RealPolynomial := MvPolynomial (Fin 2) ℝ

noncomputable def complexField (P Q : RealPolynomial) (z : Plane) : Plane :=
  (MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![z.1, z.2] P,
   MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![z.1, z.2] Q)

def IsFlowBox (X : Plane → Plane) (e : OpenPartialHomeomorph Plane Plane) : Prop :=
  (∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧
    e.source = Set.prod U V) ∧
  AnalyticOnNhd ℂ (fun a => e a) e.source ∧
  AnalyticOnNhd ℂ (fun a => e.symm a) e.target ∧
  ∀ a ∈ e.source, X (e a) ≠ 0 ∧
    HasDerivAt (fun t : ℂ => e (t, a.2)) (X (e a)) a.1

def InSamePlaque (e : OpenPartialHomeomorph Plane Plane) (p q : Plane) : Prop :=
  p ∈ e.target ∧ q ∈ e.target ∧ (e.symm p).2 = (e.symm q).2

def OnSameRegularLeaf (X : Plane → Plane) (p q : Plane) : Prop :=
  X p ≠ 0 ∧ X q ≠ 0 ∧
    Relation.ReflTransGen
      (fun a b : Plane => ∃ e : OpenPartialHomeomorph Plane Plane,
        IsFlowBox X e ∧ InSamePlaque e a b) p q

def IsTransversal (X : Plane → Plane) (s : ℂ → Plane) : Prop :=
  X (s 0) ≠ 0 ∧ AnalyticAt ℂ s 0 ∧
    ∃ v : Plane, HasDerivAt s v 0 ∧ ∀ c : ℂ, v ≠ c • X (s 0)

def HasNontrivialHolonomy (X : Plane → Plane) (p : Plane) : Prop :=
  ∃ (n : ℕ) (s : Fin (n + 1) → ℂ → Plane) (h : ℂ → ℂ),
    0 < n ∧ s 0 0 = p ∧
    (∀ i, IsTransversal X (s i)) ∧
    (∀ i : Fin n, ∃ e : OpenPartialHomeomorph Plane Plane,
      IsFlowBox X e ∧
        (∀ᶠ u in 𝓝 (0 : ℂ), InSamePlaque e (s i.castSucc u) (s i.succ u))) ∧
    h 0 = 0 ∧ AnalyticAt ℂ h 0 ∧
    (∀ᶠ u in 𝓝 (0 : ℂ), s (Fin.last n) u = s 0 (h u)) ∧
    ¬ (h =ᶠ[𝓝 (0 : ℂ)] id)

theorem main :
    ∃ P Q : RealPolynomial,
      let X := complexField P Q
      (∃ p : Plane, HasNontrivialHolonomy X p) ∧
        ∀ p : Plane, HasNontrivialHolonomy X p →
          ∃ q : Plane, OnSameRegularLeaf X p q ∧ q.1.im = 0 ∧ q.2.im = 0 := by
  sorry

end OMA.S_mo_414036
