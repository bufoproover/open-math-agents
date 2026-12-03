import Mathlib

/-!
# When is a level set an immersed submanifold?

Source: https://mathoverflow.net/questions/429281
Credit: @bufoproover

Let M be a smooth manifold of dimension n, let f : M → ℝ be smooth, and let
S = f⁻¹({c}) for a value c attained by f. When is S the image of a smooth
immersion Φ : N → M from a manifold N of dimension less than n? The question
suggests that S must have empty interior and asks when N is unique up to
diffeomorphism. The regular-value case, in which S is a closed embedded
hypersurface, motivates the question but is not an assumption.

Manifolds are finite-dimensional, Hausdorff, second countable, and without
boundary. A source need not be connected, and its immersion need not be
injective. Uniqueness means that a source exists and any two sources are
diffeomorphic, without requiring the diffeomorphism to intertwine the maps to M.

The existence criterion is a cover of S by images of smooth embeddings of the
open unit k-ball, for some natural number k < n. The family is indexed by
ℕ starting at zero: a finite nonempty family can be repeated, and its images
need not be disjoint. In dimension zero the ball is a single point.

The source is unique exactly when there is such a cover in just one admissible
dimension k, every connected smooth k-manifold admitting an immersion into M
with image contained in S is diffeomorphic to the open unit k-ball, and no
finite family of smooth immersions of that ball has images whose union is S.
The finite family is indexed by Fin r for some natural number r and is not
required to consist of embeddings.
-/

namespace OMA.S_mo_429281

open Manifold
open scoped Manifold ContDiff

abbrev UnitBall (k : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

def IsSource (n k : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (S : Set M)
    (N : Type*) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] :
    Prop :=
  T2Space N ∧ SecondCountableTopology N ∧ IsManifold (𝓡 k) ∞ N ∧
    ∃ φ : N → M, IsImmersion (𝓡 k) (𝓡 n) ∞ φ ∧ Set.range φ = S

def HasSource.{u,v} (n k : ℕ) {M : Type v} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (S : Set M) : Prop :=
  ∃ (N : Type u) (t : TopologicalSpace N),
    letI : TopologicalSpace N := t
    ∃ a : ChartedSpace (EuclideanSpace ℝ (Fin k)) N,
      letI : ChartedSpace (EuclideanSpace ℝ (Fin k)) N := a
      IsSource n k S N

def UniqueSource.{u,v} (n : ℕ) {M : Type v} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (S : Set M) : Prop :=
  (∃ k : ℕ, k < n ∧ HasSource.{u,v} n k S) ∧
    ∀ (k l : ℕ), k < n → l < n →
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
        (P : Type u) [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin l)) P],
        IsSource n k S N → IsSource n l S P →
          Nonempty (Diffeomorph (𝓡 k) (𝓡 l) N P ∞)

def CountableDiskCover (n k : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (S : Set M) : Prop :=
  ∃ e : ℕ → (UnitBall k → M),
    (∀ i, IsSmoothEmbedding (𝓡 k) (𝓡 n) ∞ (e i)) ∧
      (⋃ i, Set.range (e i)) = S

def FiniteImmersedDiskCover (n k : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (S : Set M) : Prop :=
  ∃ (r : ℕ) (e : Fin r → (UnitBall k → M)),
    (∀ i, IsImmersion (𝓡 k) (𝓡 n) ∞ (e i)) ∧
      (⋃ i, Set.range (e i)) = S

def ConnectedSourcesAreDisks.{u,v} (n k : ℕ) {M : Type v} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (S : Set M) : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
    [ConnectedSpace N] (φ : N → M),
    IsImmersion (𝓡 k) (𝓡 n) ∞ φ → Set.range φ ⊆ S →
      Nonempty (Diffeomorph (𝓡 k) (𝓡 k) N (UnitBall k) ∞)

def LevelSetCriteria.{u,v} : Prop :=
  ∀ (n : ℕ) (M : Type v) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (f : M → ℝ),
    ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f →
    ∀ (c : ℝ), c ∈ Set.range f →
      let S := f ⁻¹' ({c} : Set ℝ)
      ((∃ k : ℕ, k < n ∧ HasSource.{u,v} n k S) ↔
        (∃ k : ℕ, k < n ∧ CountableDiskCover n k S)) ∧
      ((∃ k : ℕ, k < n ∧ HasSource.{u,v} n k S) → interior S = ∅) ∧
      (UniqueSource.{u,v} n S ↔
        ∃ k : ℕ, k < n ∧ CountableDiskCover n k S ∧
          (∀ l : ℕ, l < n → CountableDiskCover n l S → l = k) ∧
          ConnectedSourcesAreDisks.{u,v} n k S ∧
          ¬ FiniteImmersedDiskCover n k S)

theorem main : LevelSetCriteria := by
  sorry

end OMA.S_mo_429281
