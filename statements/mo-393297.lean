import Mathlib

/-!
# 'Contraction-like' inequality: how to deal with the boundary term?

Source: https://mathoverflow.net/questions/393297
Credit: @bufoproover

Let n be a positive integer and let T and ℓ be positive. Let D be diagonal
with positive diagonal entries d₁, …, dₙ, and let B and K be real n-vectors
acting by componentwise multiplication. Let G be an essentially bounded
real n-by-n matrix field on (0,T) × (0,ℓ), with essential supremum norm
at most R. The notation L in the domain of G denotes the same length as ℓ.
Vectors have the Euclidean norm and matrices have its induced operator norm.
Lean indexes the components by Fin n, starting at zero.

For sufficiently small R > 0, show that there is M > 0, independent of
y and ȳ, with the following property. Suppose ȳ belongs to
L∞(0,T; H¹(0,ℓ; ℝⁿ)) and y on [0,T] × [0,ℓ] solves

  ∂ₜ y + D ∂ₓ y + B y = G(t,x) ȳ(t,x)   in (0,T) × (0,ℓ),
  y(t,0) = K ȳ(t,ℓ)                    for t in (0,T),
  y(0,x) = 0                            for x in (0,ℓ).

The arguments are time first throughout, including in the forcing term.
All measures are Lebesgue measures. Spatial H¹ slices are represented by
their absolutely continuous representatives on [0,ℓ], so that ȳ(t,ℓ)
is the endpoint trace for almost every t. The spatial L² norms of the
slices and their derivatives have an essentially bounded sum in time.

A solution is understood weakly: the interior and spatial boundary values
are integrable, and the componentwise integration-by-parts identity holds
against products of C¹ time and space test functions with the time test
vanishing at T. The boundary terms in this identity identify the spatial
traces, and the initial term is zero. Representatives on the inlet and
initial edges take the prescribed values on the indicated open intervals.
Functions are represented by total functions of real variables; values
outside the stated domains are unused.

The required estimate is

  ‖y‖_{L∞(0,T; L²(0,ℓ; ℝⁿ))} + M ‖y(·,ℓ)‖_{L²(0,T; ℝⁿ)}
    ≤ (1/2) (‖ȳ‖_{L∞(0,T; L²(0,ℓ; ℝⁿ))} + M ‖ȳ(·,ℓ)‖_{L²(0,T; ℝⁿ)}).
-/

namespace OMA.S_mo_393297

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def intervalMeasure (a : ℝ) : Measure ℝ :=
  volume.restrict (Set.Ioo 0 a)

noncomputable def rectangleMeasure (T ℓ : ℝ) : Measure (ℝ × ℝ) :=
  (intervalMeasure T).prod (intervalMeasure ℓ)

noncomputable def mixedNorm {n : ℕ} (T ℓ : ℝ)
    (u : ℝ → ℝ → Vec n) : ℝ≥0∞ :=
  essSup (fun t => eLpNorm (u t) 2 (intervalMeasure ℓ)) (intervalMeasure T)

def BoundedSpatialH1 {n : ℕ} (T ℓ : ℝ) (v : ℝ → ℝ → Vec n) : Prop :=
  AEStronglyMeasurable (fun p : ℝ × ℝ => v p.1 p.2) (rectangleMeasure T ℓ) ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᵐ t ∂(intervalMeasure T),
        AbsolutelyContinuousOnInterval (v t) 0 ℓ ∧
        MemLp (v t) 2 (intervalMeasure ℓ) ∧
        MemLp (deriv (v t)) 2 (intervalMeasure ℓ) ∧
        eLpNorm (v t) 2 (intervalMeasure ℓ) +
          eLpNorm (deriv (v t)) 2 (intervalMeasure ℓ) ≤ C

def IsSolution {n : ℕ} (T ℓ : ℝ) (d B K : Fin n → ℝ)
    (G : ℝ × ℝ → Matrix (Fin n) (Fin n) ℝ)
    (y v : ℝ → ℝ → Vec n) : Prop :=
  Integrable (fun p : ℝ × ℝ => y p.1 p.2) (rectangleMeasure T ℓ) ∧
  Integrable (fun t => y t 0) (intervalMeasure T) ∧
  Integrable (fun t => y t ℓ) (intervalMeasure T) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ i : Fin n,
    (y t 0).ofLp i = K i * (v t ℓ).ofLp i) ∧
  (∀ x ∈ Set.Ioo 0 ℓ, y 0 x = 0) ∧
  (∀ (i : Fin n) (a b : ℝ → ℝ),
    ContDiff ℝ 1 a → ContDiff ℝ 1 b → a T = 0 →
      (∫ p : ℝ × ℝ,
        (y p.1 p.2).ofLp i *
          (deriv a p.1 * b p.2 + d i * a p.1 * deriv b p.2) +
        ((Matrix.mulVec (G p) (fun j => (v p.1 p.2).ofLp j)) i -
          B i * (y p.1 p.2).ofLp i) * a p.1 * b p.2
        ∂(rectangleMeasure T ℓ)) =
      d i * (∫ t : ℝ, a t *
        ((y t ℓ).ofLp i * b ℓ - (y t 0).ofLp i * b 0) ∂(intervalMeasure T)))

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (T ℓ : ℝ), 0 < T → 0 < ℓ →
    ∀ (d B K : Fin n → ℝ), (∀ i, 0 < d i) →
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ G : ℝ × ℝ → Matrix (Fin n) (Fin n) ℝ,
        MemLp G ⊤ (rectangleMeasure T ℓ) →
        eLpNorm G ⊤ (rectangleMeasure T ℓ) ≤ ENNReal.ofReal R →
        ∃ M : ℝ, 0 < M ∧
          ∀ y v : ℝ → ℝ → Vec n,
            BoundedSpatialH1 T ℓ v →
            IsSolution T ℓ d B K G y v →
            mixedNorm T ℓ y +
                ENNReal.ofReal M * eLpNorm (fun t => y t ℓ) 2 (intervalMeasure T) ≤
              (1 / 2 : ℝ≥0∞) *
                (mixedNorm T ℓ v +
                  ENNReal.ofReal M * eLpNorm (fun t => v t ℓ) 2 (intervalMeasure T)) := by
  sorry

end OMA.S_mo_393297
