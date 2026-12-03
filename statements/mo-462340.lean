import Mathlib

/-!
# $L^{p}$ estimate for $\Delta|\nabla u|$ on a manifold with bounded Ricci curvature

Source: https://mathoverflow.net/questions/462340
Credit: @bufoproover

For a fixed positive dimension $n$, given any $\delta>0$, does there exist
$\epsilon>0$ such that the following holds? Let $(M^n,g)$ be a Riemannian
manifold with $|\operatorname{Ric}|\leq\epsilon$, and let $u$ be harmonic
in $B_2(x)$. If
\[
|\nabla u|\leq 1,\qquad
\int_{B_2(x)} \bigl||\nabla u|-1\bigr|<\epsilon,\qquad
\int_{B_2(x)}|\nabla^2 u|^{2p}<\epsilon
\]
for an integer $p\geq 1$, must
\[
\int_{B_1(x)}(\Delta|\nabla u|)^p<\delta
\]
hold for that same $p$? The affirmative statement uses one $\epsilon$ for
all manifolds, centers, functions, and exponents in the given dimension.

The manifold is smooth, Hausdorff, second countable, and without boundary.
No completeness or connectedness assumption is imposed. The balls are
open and have the same center; distance is the infimum of Riemannian
lengths of $C^1$ curves on $[0,1]$, with infinite distance if there is no
such curve. The Ricci bound is pointwise on all of $M$, and the gradient
bound is pointwise on $B_2(x)$. The Hessian and Ricci norms are the
Hilbert–Schmidt norms induced by $g$. Coordinates are indexed by
`Fin n`, from zero through $n-1$, and $p$ is a natural number at least one.

The Laplacian is the metric trace of the Hessian. Harmonicity means
smoothness and vanishing Laplacian on $B_2(x)$; the values of $u$ outside
that ball are unrestricted. The integrals are unnormalized and use
Riemannian volume, whose coordinate density is $\sqrt{\det(g_{ij})}$
with respect to Lebesgue measure. In the conclusion the classical
Laplacian of $|\nabla u|$ is taken off the critical set and extended by
zero on the critical set. Its power is signed as written, without an
absolute value, and the conclusion requires a finite Lebesgue integral.
-/

namespace OMA.S_mo_462340

open MeasureTheory
open scoped BigOperators ContDiff ENNReal Manifold

abbrev Coord (n : ℕ) := Fin n → ℝ

abbrev Coefficients (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

abbrev MetricField (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coord n) M] :=
  (x : M) → TangentSpace (𝓘(ℝ, Coord n)) x →L[ℝ]
    TangentSpace (𝓘(ℝ, Coord n)) x →L[ℝ] ℝ

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord n) M]

noncomputable def coordMetric (g : MetricField n M) (x : M) (z : Coord n) :
    Coefficients n :=
  let c : Coord n → M := (chartAt (Coord n) x).symm
  let D := mfderiv (𝓘(ℝ, Coord n)) (𝓘(ℝ, Coord n)) c z
  Matrix.of fun i j =>
    g (c z) (D (Pi.single i (1 : ℝ) : Coord n))
      (D (Pi.single j (1 : ℝ) : Coord n))

def IsSmoothMetric (g : MetricField n M) : Prop :=
  (∀ (x : M) (v w : TangentSpace (𝓘(ℝ, Coord n)) x), g x v w = g x w v) ∧
  (∀ (x : M) (v : TangentSpace (𝓘(ℝ, Coord n)) x), v ≠ 0 → 0 < g x v v) ∧
  ∀ (x : M) (i j : Fin n),
    ContDiffOn ℝ ∞ (fun z => coordMetric (n := n) g x z i j)
      (chartAt (Coord n) x).target

noncomputable def curveLength (g : MetricField n M) (γ : ℝ → M) : ℝ≥0∞ :=
  let I := Set.Icc (0 : ℝ) 1
  ∫⁻ t in I,
    let v := mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Coord n)) γ I t (1 : ℝ)
    ENNReal.ofReal (Real.sqrt (g (γ t) v v))

noncomputable def metricBall (g : MetricField n M) (x : M) (r : ℝ≥0∞) : Set M :=
  {y | sInf {l : ℝ≥0∞ | ∃ γ : ℝ → M,
    γ 0 = x ∧ γ 1 = y ∧
    ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Coord n)) 1 γ (Set.Icc 0 1) ∧
    l = curveLength (n := n) g γ} < r}

def IsRiemannianVolume [MeasurableSpace M] (g : MetricField n M)
    (μ : Measure M) : Prop :=
  ∀ x : M,
    let c := chartAt (Coord n) x
    Measure.map (c : M → Coord n) (μ.restrict c.source) =
      ((volume : Measure (Coord n)).restrict c.target).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (Matrix.det (coordMetric (n := n) g x z))))

noncomputable def partialCoord (i : Fin n) (f : Coord n → ℝ) (z : Coord n) : ℝ :=
  fderiv ℝ f z (Pi.single i (1 : ℝ))

noncomputable def christoffel (G : Coord n → Coefficients n)
    (k i j : Fin n) (z : Coord n) : ℝ :=
  (∑ l : Fin n, ((G z)⁻¹) k l *
    (partialCoord i (fun w => G w j l) z +
     partialCoord j (fun w => G w i l) z -
     partialCoord l (fun w => G w i j) z)) / 2

noncomputable def coordHessian (G : Coord n → Coefficients n)
    (f : Coord n → ℝ) (z : Coord n) : Coefficients n :=
  Matrix.of fun i j =>
    partialCoord i (partialCoord j f) z -
      ∑ k : Fin n, christoffel G k i j z * partialCoord k f z

noncomputable def coordRicci (G : Coord n → Coefficients n) (z : Coord n) :
    Coefficients n :=
  Matrix.of fun i j =>
    ∑ k : Fin n,
      (partialCoord k (christoffel G k i j) z -
        partialCoord j (christoffel G k i k) z +
        ∑ l : Fin n, (christoffel G k k l z * christoffel G l i j z -
          christoffel G k j l z * christoffel G l i k z))

noncomputable def tensorNorm (G A : Coefficients n) : ℝ :=
  let C := G⁻¹
  Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    C i k * C j l * A i j * A k l)

noncomputable def ricciNorm (g : MetricField n M) (x : M) : ℝ :=
  let G := coordMetric (n := n) g x
  let z := chartAt (Coord n) x x
  tensorNorm (G z) (coordRicci G z)

noncomputable def gradNorm (g : MetricField n M) (u : M → ℝ) (x : M) : ℝ :=
  let c := chartAt (Coord n) x
  let z := c x
  let C := (coordMetric (n := n) g x z)⁻¹
  let f : Coord n → ℝ := fun w => u (c.symm w)
  Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
    C i j * partialCoord i f z * partialCoord j f z)

noncomputable def hessianNorm (g : MetricField n M) (u : M → ℝ) (x : M) : ℝ :=
  let c := chartAt (Coord n) x
  let z := c x
  let G := coordMetric (n := n) g x
  tensorNorm (G z) (coordHessian G (fun w => u (c.symm w)) z)

noncomputable def laplaceBeltrami (g : MetricField n M) (u : M → ℝ) (x : M) : ℝ :=
  let c := chartAt (Coord n) x
  let z := c x
  let G := coordMetric (n := n) g x
  Matrix.trace ((G z)⁻¹ * coordHessian G (fun w => u (c.symm w)) z)

noncomputable def laplaceGradNorm (g : MetricField n M) (u : M → ℝ) (x : M) : ℝ := by
  classical
  exact if gradNorm (n := n) g u x = 0 then 0
    else laplaceBeltrami (n := n) g (gradNorm (n := n) g u) x

theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ (δ : ℝ), 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (N : Type*) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
        [ChartedSpace (Coord d) N] [IsManifold (𝓘(ℝ, Coord d)) ∞ N]
        [MeasurableSpace N] [BorelSpace N],
        ∀ (g : MetricField d N) (μ : Measure N),
          IsSmoothMetric (n := d) g →
          IsRiemannianVolume (n := d) g μ →
          (∀ y : N, ricciNorm (n := d) g y ≤ ε) →
          ∀ (x : N) (u : N → ℝ) (p : ℕ), 1 ≤ p →
            let B₂ := metricBall (n := d) g x 2
            let B₁ := metricBall (n := d) g x 1
            ContMDiffOn (𝓘(ℝ, Coord d)) (𝓘(ℝ, ℝ)) ∞ u B₂ →
            (∀ y ∈ B₂, laplaceBeltrami (n := d) g u y = 0) →
            (∀ y ∈ B₂, gradNorm (n := d) g u y ≤ 1) →
            (∫⁻ y in B₂, ENNReal.ofReal (|gradNorm (n := d) g u y - 1|) ∂μ) <
              ENNReal.ofReal ε →
            (∫⁻ y in B₂, ENNReal.ofReal (hessianNorm (n := d) g u y ^ (2 * p)) ∂μ) <
              ENNReal.ofReal ε →
            let f := fun y => laplaceGradNorm (n := d) g u y ^ p
            IntegrableOn f B₁ μ ∧ (∫ y in B₁, f y ∂μ) < δ := by
  sorry

end OMA.S_mo_462340
