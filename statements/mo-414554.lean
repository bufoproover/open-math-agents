import Mathlib

/-!
# An algebraic foliation of ℂ² which admits a non-algebraic complex limit cycle L with L ∩ ℝ² = ∅

Source: https://mathoverflow.net/questions/414554
Credit: @bufoproover

Does a polynomial vector field on ℝ² induce a singular complex foliation on
ℂ² with a complex limit cycle L that is disjoint from ℝ² and is not an
algebraic leaf? The example cited in the source satisfies the disjointness
condition but has an algebraic leaf.

The two components are real polynomials of unrestricted degree, with
variables indexed by 0 and 1 in coordinate order. Complexification uses the
inclusion of real coefficients into ℂ. The real plane consists of points
whose two imaginary parts are zero.

A leaf is the full leaf through a regular point of the complexified field,
on the complement of its zero set. It is represented by all points reachable
by finite chains of plaques, where a plaque is a slice with constant second
coordinate in a holomorphic flow box onto a product of open disks.
Non-algebraicity means that no nonzero complex polynomial vanishes on the
whole leaf.

A complex limit cycle is a leaf containing a closed curve with nonidentity
holonomy germ. The curve is represented by a closed chain of n plaque
segments, with n positive. Segment i, for 0 ≤ i < n, joins points i and i+1
in box i. Point n is point 0, and box n is box 0. At point i+1 the transition
to box i+1 is evaluated on the transversal of box i obtained by fixing the
first coordinate. The composition of the transverse transitions must fail
to agree with the identity on every neighborhood of the starting transverse
coordinate.
-/

namespace OMA.S_mo_414554

abbrev Plane := ℂ × ℂ

abbrev BoxChart := OpenPartialHomeomorph Plane Plane

def coordinates (z : Plane) (i : Fin 2) : ℂ :=
  if i = 0 then z.1 else z.2

noncomputable def complexify (P Q : MvPolynomial (Fin 2) ℝ) (z : Plane) : Plane :=
  (MvPolynomial.eval₂ (algebraMap ℝ ℂ) (coordinates z) P,
   MvPolynomial.eval₂ (algebraMap ℝ ℂ) (coordinates z) Q)

def realPlane : Set Plane :=
  {z | z.1.im = 0 ∧ z.2.im = 0}

def IsFlowBox (V : Plane → Plane) (e : BoxChart) : Prop :=
  AnalyticOnNhd ℂ (fun z => e z) e.source ∧
  AnalyticOnNhd ℂ (fun z => e.symm z) e.target ∧
  (∃ (a b : ℂ) (r s : ℝ), 0 < r ∧ 0 < s ∧
    e.target = Set.prod (Metric.ball a r) (Metric.ball b s)) ∧
  (∀ z ∈ e.source,
    V z ≠ 0 ∧ fderiv ℂ (fun w => (e w).2) z (V z) = 0)

def SamePlaque (e : BoxChart) (x y : Plane) : Prop :=
  x ∈ e.source ∧ y ∈ e.source ∧ (e x).2 = (e y).2

def leaf (V : Plane → Plane) (p : Plane) : Set Plane :=
  {z | V z ≠ 0 ∧
    Relation.ReflTransGen
      (fun x y => ∃ e : BoxChart, IsFlowBox V e ∧ SamePlaque e x y) p z}

noncomputable def returnMap (e : ℕ → BoxChart) (p : ℕ → Plane) (n : ℕ) (t : ℂ) : ℂ :=
  Nat.rec (motive := fun _ => ℂ) t
    (fun i u => (e (i + 1) ((e i).symm ((e i (p (i + 1))).1, u))).2) n

def IsComplexLimitCycle (V : Plane → Plane) (L : Set Plane) : Prop :=
  ∃ (n : ℕ) (e : ℕ → BoxChart) (p : ℕ → Plane),
    0 < n ∧ p n = p 0 ∧ e n = e 0 ∧
    (∀ i < n, IsFlowBox V (e i) ∧ SamePlaque (e i) (p i) (p (i + 1))) ∧
    L = leaf V (p 0) ∧
    ¬ Filter.EventuallyEq (nhds ((e 0 (p 0)).2)) (returnMap e p n) id

theorem main :
    ∃ (P Q : MvPolynomial (Fin 2) ℝ) (L : Set Plane),
      IsComplexLimitCycle (complexify P Q) L ∧
      Disjoint L realPlane ∧
      (∀ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 →
        ∃ z ∈ L, MvPolynomial.eval (coordinates z) H ≠ 0) := by
  sorry

end OMA.S_mo_414554
