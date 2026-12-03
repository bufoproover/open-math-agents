import Mathlib

/-!
# A concept weaker than geodesibility of flows which is possibly useful in limit cycle theory

Source: https://mathoverflow.net/questions/323126
Credit: @bufoproover

Question 1 asks whether the van der Pol vector field
V(x, y) = (y − (x³ − x), −x) is weakly geodesible on ℝ² with the origin removed.
The affirmative statement is that there exist a smooth Riemannian metric g
and a single smooth real-valued function u on the entire punctured plane
such that, at every point q there, du at q applied to V(q) equals the signed
geodesic curvature of the orbit through q times the g-length of V(q).

Coordinates x and y have indices 0 and 1 in Fin 2. Each orbit is oriented
by V, and the signed curvature pairs the covariant derivative of its
g-unit tangent along itself with the g-unit normal for which the ordered
pair of tangent and normal has the standard orientation of the plane.
The metric is represented by a symmetric positive-definite matrix at each
point, with smooth entries. Functions on the punctured plane are extended
by zero at the origin only to take coordinate derivatives within the open
domain; no smoothness or equation at the origin is required.
-/

namespace OMA.S_mo_323126

open scoped BigOperators ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def domain : Set Plane := {p | p ≠ 0}

abbrev PuncturedPlane := ↥domain

abbrev MetricMatrix := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def inCoordinates {A : Type} [Zero A]
    (f : PuncturedPlane → A) : Plane → A :=
  Function.extend Subtype.val f (fun _ => 0)

noncomputable def vanDerPol (p : PuncturedPlane) : Plane :=
  WithLp.toLp 2 ![p.val 1 - (p.val 0 ^ 3 - p.val 0), -(p.val 0)]

noncomputable def metricPair (G : MetricMatrix) (v w : Plane) : ℝ :=
  dotProduct (fun i => v i) (G.mulVec (fun i => w i))

noncomputable def metricLength (G : MetricMatrix) (v : Plane) : ℝ :=
  Real.sqrt (metricPair G v v)

noncomputable def unitTangent (g : PuncturedPlane → MetricMatrix)
    (p : PuncturedPlane) : Plane :=
  (metricLength (g p) (vanDerPol p))⁻¹ • vanDerPol p

noncomputable def unitNormal (G : MetricMatrix) (t : Plane) : Plane :=
  let cov := G.mulVec (fun i => t i)
  let w : Plane := WithLp.toLp 2 ![-(cov 1), cov 0]
  (metricLength G w)⁻¹ • w

noncomputable def partialMetric (g : PuncturedPlane → MetricMatrix)
    (p : PuncturedPlane) (i j k : Fin 2) : ℝ :=
  fderivWithin ℝ (inCoordinates (fun q => g q j k)) domain p.val
    (EuclideanSpace.single i 1)

noncomputable def christoffel (g : PuncturedPlane → MetricMatrix)
    (p : PuncturedPlane) (k i j : Fin 2) : ℝ :=
  let invG : MetricMatrix := (g p)⁻¹
  (1 / 2 : ℝ) * (∑ l : Fin 2, invG k l *
    (partialMetric g p i j l + partialMetric g p j i l - partialMetric g p l i j))

noncomputable def signedGeodesicCurvature (g : PuncturedPlane → MetricMatrix)
    (p : PuncturedPlane) : ℝ :=
  let t := unitTangent g p
  let dt := fderivWithin ℝ (inCoordinates (unitTangent g)) domain p.val t
  let a : Plane := WithLp.toLp 2 (fun k : Fin 2 =>
    dt k + (∑ i : Fin 2, ∑ j : Fin 2, christoffel g p k i j * t i * t j))
  metricPair (g p) a (unitNormal (g p) t)

theorem main :
    ∃ g : PuncturedPlane → MetricMatrix,
      (∀ i j : Fin 2, ContDiffOn ℝ ∞ (inCoordinates (fun p => g p i j)) domain) ∧
      (∀ p : PuncturedPlane, (g p).PosDef) ∧
      ∃ u : PuncturedPlane → ℝ,
        ContDiffOn ℝ ∞ (inCoordinates u) domain ∧
        ∀ p : PuncturedPlane,
          fderivWithin ℝ (inCoordinates u) domain p.val (vanDerPol p) =
            signedGeodesicCurvature g p * metricLength (g p) (vanDerPol p) := by
  sorry

end OMA.S_mo_323126
