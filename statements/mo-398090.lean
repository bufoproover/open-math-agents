import Mathlib

/-!
# A counterexample to regular boundary points for minimizers of variational integrals under subquadratic growth

Source: https://mathoverflow.net/questions/398090
Credit: @bufoproover

Does there exist an example with a bounded open set Ω in ℝⁿ, where n ≥ 3,
having at least Lipschitz boundary, an exponent 1 < p < 2, a target dimension
N > 1, and a real-valued density f on the product of the closure of Ω, ℝᴺ,
and ℝᴺⁿ, such that for some λ, L > 0 and every (x, y, z) in that product,
λ |z|^p ≤ f(x, y, z) ≤ L (1 + |z|²)^(p/2), and the functional
I[u] = ∫_Ω f(x, u(x), Du(x)) dx has a local minimizer in W₀¹ᵖ(Ω; ℝᴺ)
whose gradient is irregular at every point of the positive-measure part
of a partition of the boundary into a null part and a positive-measure part?

Lipschitz boundary means that near each boundary point, after translation
and an orthogonal change of coordinates, Ω lies above a Lipschitz graph.
Coordinates are zero-indexed; a gradient entry (i, j) is the weak derivative
of target component i in domain direction j, and the matrix norm is Euclidean.
Maps and gradients are represented by functions on the ambient space, with
almost-everywhere equality and integration taken using Lebesgue measure
restricted to Ω. The zero boundary condition is closure of smooth compactly
supported maps in the sum of the Lᵖ norms of the map and its weak gradient.
The density must give an integrable composition for each admissible map and
gradient, so that I is a real-valued integral on this space. Local minimality
is with respect to the same Sobolev norm, and includes global minimality.
The partition is disjoint and uses (n − 1)-dimensional Euclidean Hausdorff
measure; the null part may be empty. At each point of the positive-measure
part, no almost-everywhere representative of the gradient admits an extension
continuous at that point when approached from inside Ω.
-/

namespace OMA.S_mo_398090

open Set MeasureTheory
open scoped ENNReal NNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Gradient (n N : ℕ) := EuclideanSpace ℝ (Fin N × Fin n)

abbrev Density {n : ℕ} (Ω : Set (E n)) (N : ℕ) :=
  ↥(closure Ω) → E N → Gradient n N → ℝ

def HasLipschitzBoundary {n : ℕ} (Ω : Set (E n)) : Prop :=
  ∀ x ∈ frontier Ω,
    ∃ (e : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
      (r : ℝ) (K : ℝ≥0) (g : E (n - 1) → ℝ),
      0 < r ∧ g 0 = 0 ∧ LipschitzOnWith K g (Metric.ball 0 r) ∧
        ∀ y ∈ Metric.ball x r,
          let w := WithLp.ofLp (e (y - x))
          y ∈ Ω ↔ g w.1 < w.2

noncomputable def smoothGradient {n N : ℕ} (v : E n → E N) (x : E n) :
    Gradient n N :=
  WithLp.toLp 2 (fun ij : Fin N × Fin n =>
    (fderiv ℝ v x (EuclideanSpace.single ij.2 (1 : ℝ))) ij.1)

noncomputable def sobolevDist {n N : ℕ} (Ω : Set (E n)) (p : ℝ)
    (u v : E n → E N) (G H : E n → Gradient n N) : ℝ≥0∞ :=
  eLpNorm (fun x => u x - v x) (ENNReal.ofReal p) (volume.restrict Ω) +
    eLpNorm (fun x => G x - H x) (ENNReal.ofReal p) (volume.restrict Ω)

def IsZeroBoundarySobolevPair {n N : ℕ} (Ω : Set (E n)) (hΩ : IsOpen Ω)
    (p : ℝ) (u : E n → E N) (G : E n → Gradient n N) : Prop :=
  let μ := (volume : Measure (E n)).restrict Ω
  let q := ENNReal.ofReal p
  MemLp u q μ ∧ MemLp G q μ ∧
    (∀ (i : Fin N) (j : Fin n)
      (φ : TestFunction (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (E n)) ℝ ⊤),
      (∫ x, (u x) i * fderiv ℝ φ.toFun x (EuclideanSpace.single j (1 : ℝ)) ∂μ) =
        -(∫ x, (G x) (i, j) * φ.toFun x ∂μ)) ∧
    (∀ ε : ℝ≥0∞, 0 < ε →
      ∃ φ : TestFunction (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (E n)) (E N) ⊤,
        sobolevDist Ω p u φ.toFun G (smoothGradient φ.toFun) < ε)

noncomputable def energyDensity {n N : ℕ} {Ω : Set (E n)} (f : Density Ω N)
    (u : E n → E N) (G : E n → Gradient n N) (x : E n) : ℝ := by
  classical
  exact if h : x ∈ closure Ω then f ⟨x, h⟩ (u x) (G x) else 0

noncomputable def energy {n N : ℕ} {Ω : Set (E n)} (f : Density Ω N)
    (u : E n → E N) (G : E n → Gradient n N) : ℝ :=
  ∫ x, energyDensity f u G x ∂(volume.restrict Ω)

theorem main :
    ∃ n N : ℕ, 3 ≤ n ∧ 1 < N ∧
      ∃ p : ℝ, 1 < p ∧ p < 2 ∧
        ∃ (Ω : Set (E n)) (hΩ : IsOpen Ω),
          Bornology.IsBounded Ω ∧ HasLipschitzBoundary Ω ∧
          ∃ (f : Density Ω N) (lam L : ℝ),
            0 < lam ∧ 0 < L ∧
            (∀ (x : ↥(closure Ω)) (y : E N) (z : Gradient n N),
              lam * Real.rpow ‖z‖ p ≤ f x y z ∧
                f x y z ≤ L * Real.rpow (1 + ‖z‖ ^ (2 : ℕ)) (p / 2)) ∧
            (∀ (v : E n → E N) (H : E n → Gradient n N),
              IsZeroBoundarySobolevPair Ω hΩ p v H →
                Integrable (energyDensity f v H) (volume.restrict Ω)) ∧
            ∃ (u : E n → E N) (G : E n → Gradient n N),
              IsZeroBoundarySobolevPair Ω hΩ p u G ∧
              (∃ ε : ℝ≥0∞, 0 < ε ∧
                ∀ (v : E n → E N) (H : E n → Gradient n N),
                  IsZeroBoundarySobolevPair Ω hΩ p v H →
                  sobolevDist Ω p u v G H < ε →
                    energy f u G ≤ energy f v H) ∧
              (let σ : Measure (E n) := Measure.euclideanHausdorffMeasure (n - 1 : ℕ)
               ∃ A B : Set (E n),
                 Disjoint A B ∧ A ∪ B = frontier Ω ∧ σ A = 0 ∧ 0 < σ B ∧
                   ∀ x ∈ B, ¬ ∃ H : E n → Gradient n N,
                     (H =ᵐ[volume.restrict Ω] G) ∧ ContinuousWithinAt H Ω x) := by
  sorry

end OMA.S_mo_398090
