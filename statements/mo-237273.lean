import Mathlib

/-!
# Zeroes of global sections killed by differential operators

Source: https://mathoverflow.net/questions/237273
Credit: @bufoproover

Let X be a compact connected Riemann surface, let M and N be complex line
bundles on X, and let Φ be an elliptic differential operator from M to N.
For a smooth global section f of M with Φ(f) = 0 and only isolated zeroes,
let Z(f) be the set of points x where f(x) is the zero of the fiber Mₓ.
This set is finite by compactness. Is there a bound |Z(f)| ≤ C(X, Φ)
independent of f? The statement below records the affirmative conjecture.

The Riemann surface is a Hausdorff, second-countable complex manifold of
dimension one without boundary. The bundles are smooth complex line bundles.
Smoothness of sections and coefficients means real C∞ smoothness. The
operator is complex-linear and has some finite order m, with no prescribed
order. In local bundle coordinates the derivatives are indexed by pairs
(i, j) of nonnegative integers with i + j ≤ m, in the real and imaginary
coordinate directions, respectively. The degree-m principal symbol, with
the common factor of the imaginary unit to the power m omitted, must be
nonzero at every nonzero real covector.

A solution is any smooth global section killed pointwise by Φ whose zero
set is discrete in its subspace topology. The bound is a natural number and
counts distinct zeroes without signs or multiplicities. The source contrasts
this count with the signed degree, which is fixed by topology because f is
homotopic through sections to the zero section. It also recalls that a
nonzero global holomorphic function on a compact connected Riemann surface
is constant and has no zeroes.
-/

namespace OMA.S_mo_237273

open Bundle Manifold
open scoped BigOperators ContDiff

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℝ ℂ) ∞ X]

variable (M : X → Type*) [∀ x, TopologicalSpace (M x)]
  [∀ x, AddCommGroup (M x)] [∀ x, Module ℂ (M x)] [∀ x, Module ℝ (M x)]
  [TopologicalSpace (TotalSpace ℂ M)] [FiberBundle ℂ M]
  [VectorBundle ℝ ℂ M]
  [ContMDiffVectorBundle ∞ ℂ M (modelWithCornersSelf ℝ ℂ)]

abbrev SmoothSections :=
  ContMDiffSection (modelWithCornersSelf ℝ ℂ) ℂ ∞ M

def coordinateDomain (x : X) : Set ℂ :=
  {z | z ∈ (chartAt ℂ x).target ∧
    (chartAt ℂ x).symm z ∈ (trivializationAt ℂ M x).baseSet}

noncomputable def sectionInCoordinates (x : X) (f : SmoothSections M) (z : ℂ) : ℂ :=
  let y := (chartAt ℂ x).symm z
  (trivializationAt ℂ M x (TotalSpace.mk' ℂ y (f y))).2

def derivativeIndices (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)).product (Finset.range (m + 1))).filter
    (fun p => p.1 + p.2 ≤ m)

noncomputable def mixedPartial (p : ℕ × ℕ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  iteratedFDeriv ℝ (p.1 + p.2) u z
    (fun k => if k.val < p.1 then (1 : ℂ) else Complex.I)

variable (N : X → Type*) [∀ x, TopologicalSpace (N x)]
  [∀ x, AddCommGroup (N x)] [∀ x, Module ℂ (N x)] [∀ x, Module ℝ (N x)]
  [TopologicalSpace (TotalSpace ℂ N)] [FiberBundle ℂ N]
  [VectorBundle ℝ ℂ N]
  [ContMDiffVectorBundle ∞ ℂ N (modelWithCornersSelf ℝ ℂ)]

def IsEllipticDifferentialOperator (Φ : SmoothSections M → SmoothSections N) : Prop :=
  ∃ m : ℕ, ∀ x : X,
    let U := coordinateDomain M x ∩ coordinateDomain N x
    ∃ a : (ℕ × ℕ) → ℂ → ℂ,
      (∀ p ∈ derivativeIndices m, ContDiffOn ℝ ∞ (a p) U) ∧
      (∀ (f : SmoothSections M) (z : ℂ), z ∈ U →
        sectionInCoordinates N x (Φ f) z =
          ∑ p ∈ derivativeIndices m, a p z * mixedPartial p (sectionInCoordinates M x f) z) ∧
      (∀ z ∈ U, ∀ ξ η : ℝ, (ξ, η) ≠ (0, 0) →
        (∑ i ∈ Finset.range (m + 1), a (i, m - i) z * (ξ : ℂ) ^ i * (η : ℂ) ^ (m - i)) ≠ 0)

theorem main :
    [T2Space X] → [SecondCountableTopology X] → [CompactSpace X] → [ConnectedSpace X] →
    [IsManifold (modelWithCornersSelf ℂ ℂ) ω X] →
    [IsManifold (modelWithCornersSelf ℝ ℂ) ∞ X] →
    [∀ x : X, IsScalarTower ℝ ℂ (M x)] → [∀ x : X, IsScalarTower ℝ ℂ (N x)] →
    [VectorBundle ℂ ℂ M] → [VectorBundle ℂ ℂ N] →
    ∀ Φ : SmoothSections M → SmoothSections N,
      IsEllipticDifferentialOperator M N Φ →
      ∃ C : ℕ, ∀ f : SmoothSections M,
        (∀ x : X, Φ f x = 0) →
        DiscreteTopology ↥({x : X | f x = 0} : Set X) →
        ({x : X | f x = 0} : Set X).encard ≤ ↑C := by
  sorry

end OMA.S_mo_237273
