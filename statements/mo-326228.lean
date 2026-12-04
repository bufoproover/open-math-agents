import Mathlib

/-!
# Gram-Schmidt map as a Riemannian submersion

Source: https://mathoverflow.net/questions/326228
Credit: @bufoproover

Equip GL(n, ℝ) and O(n) with the left-invariant Riemannian metrics obtained
from the inner product `trace (U * Vᵀ)` at their identities. Let
`f : GL(n, ℝ) → O(n)` be the map that applies Gram-Schmidt to the columns
in their original order, dividing each orthogonalized column by its positive
Euclidean norm. Is `f` a Riemannian submersion for these metrics? If not, do
there exist smooth Riemannian metrics on the two groups, with no invariance
requirement, for which the same map is a Riemannian submersion?

Rows and columns are indexed by `Fin n` in increasing order. The matrix size
`n` is a natural number, with the empty matrix convention at `n = 0`.
The groups carry their usual smooth structures as subsets of the real
matrix space. At an invertible matrix every matrix is a tangent vector;
at an orthogonal matrix `Q`, a matrix `V` is tangent exactly when `Qᵀ * V`
is skew-symmetric. A smooth metric is a positive-definite symmetric bilinear
form on each tangent space, locally represented by an ambient bilinear form
whose coefficients in the matrix-unit basis vary smoothly. A Riemannian
submersion is smooth, has differential onto the target tangent space at every
point, and preserves the inner product on the orthogonal complement of the
differential kernel.

The statement records that the original metrics work exactly when `n ≤ 1`,
and that replacement metrics exist whenever the original metrics do not work.
-/

namespace OMA.S_mo_326228

open scoped BigOperators
open scoped Matrix.Norms.Elementwise

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def glSet (n : ℕ) : Set (Mat n) := {A | IsUnit A}

def oSet (n : ℕ) : Set (Mat n) :=
  (Matrix.orthogonalGroup (Fin n) ℝ : Set (Mat n))

def orthogonalTangent {n : ℕ} (Q V : Mat n) : Prop :=
  let X : Mat n := Matrix.transpose Q * V
  Matrix.transpose X = -X

noncomputable def gramSchmidtMatrix {n : ℕ} (A : Mat n) : Mat n :=
  let columns : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j => WithLp.toLp 2 (fun i : Fin n => A i j)
  Matrix.of fun i j =>
    WithLp.ofLp (InnerProductSpace.gramSchmidtNormed (𝕜 := ℝ) columns j) i

abbrev MetricValues (n : ℕ) := Mat n → Mat n → Mat n → ℝ

abbrev AmbientForm (n : ℕ) := Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ

noncomputable def leftFrobenius {n : ℕ} : MetricValues n :=
  fun A U V => Matrix.trace ((A⁻¹ * U) * Matrix.transpose (A⁻¹ * V))

def IsSmoothMetricOn {n : ℕ} (s : Set (Mat n))
    (tangent : Mat n → Mat n → Prop) (g : MetricValues n) : Prop :=
  ∀ A ∈ s,
    (∀ U, tangent A U → U ≠ 0 → 0 < g A U U) ∧
    (∀ U V, tangent A U → tangent A V → g A U V = g A V U) ∧
    ∃ (W : Set (Mat n)) (B : Mat n → AmbientForm n),
      IsOpen W ∧ A ∈ W ∧
        (∀ i j, ContDiffOn ℝ (WithTop.some (⊤ : ℕ∞)) (fun P => B P i j) W) ∧
        ∀ P ∈ s ∩ W, ∀ U V,
          tangent P U → tangent P V →
            g P U V =
              ∑ i : Fin n × Fin n, ∑ j : Fin n × Fin n,
                B P i j * U i.1 i.2 * V j.1 j.2

def GramSchmidtSubmersion {n : ℕ} (g h : MetricValues n) : Prop :=
  let f : Mat n → Mat n := gramSchmidtMatrix
  Set.MapsTo f (glSet n) (oSet n) ∧
    ContDiffOn ℝ (WithTop.some (⊤ : ℕ∞)) f (glSet n) ∧
    ∀ A ∈ glSet n,
      let D := fderiv ℝ f A
      Set.range (⇑D) = {V | orthogonalTangent (f A) V} ∧
        ∀ U V,
          (∀ Z, D Z = 0 → g A U Z = 0) →
          (∀ Z, D Z = 0 → g A V Z = 0) →
          g A U V = h (f A) (D U) (D V)

theorem main :
    ∀ n : ℕ,
      (GramSchmidtSubmersion (leftFrobenius (n := n)) leftFrobenius ↔ n ≤ 1) ∧
      (¬ GramSchmidtSubmersion (leftFrobenius (n := n)) leftFrobenius →
        ∃ g h : MetricValues n,
          IsSmoothMetricOn (glSet n) (fun _ _ => True) g ∧
          IsSmoothMetricOn (oSet n) orthogonalTangent h ∧
          GramSchmidtSubmersion g h) := by
  sorry

end OMA.S_mo_326228
