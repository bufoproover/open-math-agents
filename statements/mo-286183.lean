import Mathlib

/-!
# Do internal stable sets contain big manifolds?

Source: https://mathoverflow.net/questions/286183
Credit: @bufoproover

Let k be a natural number with k ≥ 2, and let u₁ and u₂ be real-valued
functions on all of ℝ^k, each strictly concave and continuously
differentiable. The strict upper level of uᵢ at x consists of the
points y with uᵢ(y) > uᵢ(x), for i = 1, 2. Let Sₓ be the intersection
of these two upper levels. For each x₀ in ℝ^k, let Vₓ₀ consist of the
points z such that x₀ ∉ S_z and z ∉ Sₓ₀.

Take any subset T of ℝ^k such that x₀ ∈ Vₓ for every x and x₀ in T.
There is no maximality or nonemptiness requirement on T. The question
is whether T cannot contain a k-dimensional submanifold and, if so,
whether one can improve the upper bound on the contained dimensions
to 1.

Dimensions are natural numbers, including zero. A contained
submanifold is nonempty, smooth, embedded, and without boundary.
For containment it suffices to use one chart patch, represented as
the image of a smooth embedding of a nonempty open subset of ℝ^d
into ℝ^k.

The sharp-bound statement is that every contained submanifold has
dimension at most k − 1, and that for each k ≥ 2 this dimension is
attained by some admissible pair of functions and some such T.
Thus 1 is a universal upper bound for fixed k only when k = 2.
-/

namespace OMA.S_mo_286183

open scoped ContDiff Manifold

abbrev RSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

def Admissible {k : ℕ} (u₁ u₂ : RSpace k → ℝ) : Prop :=
  StrictConcaveOn ℝ Set.univ u₁ ∧ ContDiff ℝ 1 u₁ ∧
  StrictConcaveOn ℝ Set.univ u₂ ∧ ContDiff ℝ 1 u₂

def upperIntersection {k : ℕ} (u₁ u₂ : RSpace k → ℝ)
    (x : RSpace k) : Set (RSpace k) :=
  {y | u₁ x < u₁ y ∧ u₂ x < u₂ y}

def incomparableAt {k : ℕ} (u₁ u₂ : RSpace k → ℝ)
    (x₀ : RSpace k) : Set (RSpace k) :=
  {z | x₀ ∉ upperIntersection u₁ u₂ z ∧ z ∉ upperIntersection u₁ u₂ x₀}

def InternallyStable {k : ℕ} (u₁ u₂ : RSpace k → ℝ)
    (T : Set (RSpace k)) : Prop :=
  ∀ x ∈ T, ∀ x₀ ∈ T, x₀ ∈ incomparableAt u₁ u₂ x

def ContainsSubmanifold {k : ℕ} (T : Set (RSpace k)) (d : ℕ) : Prop :=
  ∃ U : TopologicalSpace.Opens (RSpace d),
    Nonempty ↥U ∧
    ∃ f : ↥U → RSpace k,
      Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 k) ∞ f ∧ Set.range f ⊆ T

theorem main :
    ∀ k : ℕ, 2 ≤ k →
      (∀ (u₁ u₂ : RSpace k → ℝ) (T : Set (RSpace k)),
        Admissible u₁ u₂ → InternallyStable u₁ u₂ T →
        ∀ d : ℕ, ContainsSubmanifold T d → d ≤ k - 1) ∧
      (∃ (u₁ u₂ : RSpace k → ℝ) (T : Set (RSpace k)),
        Admissible u₁ u₂ ∧ InternallyStable u₁ u₂ T ∧
        ContainsSubmanifold T (k - 1)) := by
  sorry

end OMA.S_mo_286183
