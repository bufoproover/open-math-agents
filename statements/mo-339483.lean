import Mathlib

/-!
# implicit function theorem and harmonic mapping

Source: https://mathoverflow.net/questions/339483
Credit: @bufoproover

Let M and N be smooth Riemannian manifolds of dimensions m and n, and let
G : M × N → ℝⁿ satisfy the implicit function theorem hypotheses along a given
smooth branch Φ : M → N of its zero set. Is there a criterion on G for Φ to
be harmonic, meaning that its tension field Tr(∇dΦ) vanishes?

The manifolds are Hausdorff, second countable, and without boundary. The
domain M may already have been restricted to an open neighborhood on which
the branch is defined. At every x in M, G is smooth at (x, Φ(x)),
G(x, Φ(x)) = 0, and the vertical derivative A = D_y G at (x, Φ(x)) is
invertible. No condition is imposed on other branches of the zero set.

The criterion is that, at every (x, Φ(x)), with L = −A⁻¹ D_x G, the sum of
Hess G applied to (eᵢ, L eᵢ) twice is zero. The Hessian uses the product of
the two Levi-Civita connections and the flat connection on ℝⁿ. Both traces
sum over any orthonormal basis of TₓM indexed by Fin m, from 0 to m − 1,
with the empty sum taken as zero. The tension and Hessian trace are expressed
in the charts at x and Φ(x). The Christoffel map in each chart is computed
by the Koszul formula on constant coordinate vectors, raising the resulting
covector with the coordinate metric.
-/

namespace OMA.S_mo_339483

open Bundle Manifold
open scoped Bundle Manifold ContDiff BigOperators

abbrev Coord (k : ℕ) := EuclideanSpace ℝ (Fin k)

noncomputable def chartDifferential {k : ℕ} {P : Type*}
    [TopologicalSpace P] [ChartedSpace (Coord k) P] (x q : P) :
    TangentSpace (𝓡 k) q →L[ℝ] Coord k :=
  mvfderiv (𝓡 k) (fun z : P => extChartAt (𝓡 k) x z) q

noncomputable def chartMetric {k : ℕ} {P : Type*}
    [TopologicalSpace P] [ChartedSpace (Coord k) P]
    [RiemannianBundle (fun q : P => TangentSpace (𝓡 k) q)]
    (x : P) (p u v : Coord k) : ℝ :=
  let q : P := (extChartAt (𝓡 k) x).symm p
  let d := chartDifferential (k := k) x q
  @inner ℝ (TangentSpace (𝓡 k) q) _ (d.inverse u) (d.inverse v)

noncomputable def chartChristoffel {k : ℕ} {P : Type*}
    [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace (Coord k) P] [IsManifold (𝓡 k) ∞ P]
    [RiemannianBundle (fun q : P => TangentSpace (𝓡 k) q)]
    [IsContMDiffRiemannianBundle (𝓡 k) ∞ (Coord k)
      (fun q : P => TangentSpace (𝓡 k) q)]
    (x : P) (u v : Coord k) : Coord k :=
  let g := chartMetric (k := k) x
  let p := extChartAt (𝓡 k) x x
  let dg := fun (a b c : Coord k) =>
    fderiv ℝ (fun r : Coord k => g r b c) p a
  Function.invFun (fun (z w : Coord k) => g p z w)
    (fun w : Coord k => (dg u v w + dg v u w - dg w u v) / 2)

variable {m n : ℕ} {M N : Type*}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (Coord m) M] [ChartedSpace (Coord n) N]
  [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ N]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 m) x)]
  [RiemannianBundle (fun y : N => TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Coord m)
    (fun x : M => TangentSpace (𝓡 m) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Coord n)
    (fun y : N => TangentSpace (𝓡 n) y)]

noncomputable def coordinateEquation (G : M × N → Coord n) (x : M) (y : N)
    (p : Coord m × Coord n) : Coord n :=
  G ((extChartAt (𝓡 m) x).symm p.1, (extChartAt (𝓡 n) y).symm p.2)

noncomputable def verticalDerivative (G : M × N → Coord n) (x : M) (y : N) :
    Coord n →L[ℝ] Coord n :=
  fderiv ℝ
    (fun v : Coord n =>
      coordinateEquation (m := m) (n := n) G x y (extChartAt (𝓡 m) x x, v))
    (extChartAt (𝓡 n) y y)

noncomputable def tensionInChart (Φ : M → N) (x : M)
    (e : OrthonormalBasis (Fin m) ℝ (TangentSpace (𝓡 m) x)) : Coord n :=
  let f := writtenInExtChartAt (𝓡 m) (𝓡 n) x Φ
  let p := extChartAt (𝓡 m) x x
  let df := fderiv ℝ f p
  ∑ i : Fin m,
    let u := chartDifferential (k := m) x x (e i)
    let v := df u
    fderiv ℝ (fderiv ℝ f) p u u + chartChristoffel (k := n) (Φ x) v v -
      df (chartChristoffel (k := m) x u u)

noncomputable def implicitHessianTrace (G : M × N → Coord n) (x : M) (y : N)
    (e : OrthonormalBasis (Fin m) ℝ (TangentSpace (𝓡 m) x)) : Coord n :=
  let g := coordinateEquation (m := m) (n := n) G x y
  let p := (extChartAt (𝓡 m) x x, extChartAt (𝓡 n) y y)
  let A := verticalDerivative (m := m) (n := n) G x y
  let B := fderiv ℝ (fun u : Coord m => g (u, p.2)) p.1
  ∑ i : Fin m,
    let u := chartDifferential (k := m) x x (e i)
    let v := -(A.inverse (B u))
    let w := (u, v)
    fderiv ℝ (fderiv ℝ g) p w w -
      fderiv ℝ g p (chartChristoffel (k := m) x u u, chartChristoffel (k := n) y v v)

theorem main :
    ∀ (G : M × N → Coord n) (Φ : M → N),
      ContMDiff (𝓡 m) (𝓡 n) ∞ Φ →
      (∀ x : M, ContMDiffAt ((𝓡 m).prod (𝓡 n)) (𝓡 n) ∞ G (x, Φ x)) →
      (∀ x : M, G (x, Φ x) = 0) →
      (∀ x : M, Function.Bijective (verticalDerivative (m := m) (n := n) G x (Φ x))) →
      ((∀ (x : M) (e : OrthonormalBasis (Fin m) ℝ (TangentSpace (𝓡 m) x)),
          tensionInChart (m := m) (n := n) Φ x e = 0) ↔
        (∀ (x : M) (e : OrthonormalBasis (Fin m) ℝ (TangentSpace (𝓡 m) x)),
          implicitHessianTrace (m := m) (n := n) G x (Φ x) e = 0)) := by
  sorry

end OMA.S_mo_339483
