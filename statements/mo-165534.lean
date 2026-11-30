import Mathlib

/-!
# Solving for a set of points from projections

Source: https://mathoverflow.net/questions/165534
Credit: @bufoproover

Let S be a set of N distinct points in real n-dimensional Euclidean space.
For a vector v, let P_v S be the set of real numbers ⟨v, x⟩ with x in S,
without counting multiplicities. Under what conditions on a prescribed
family V of vectors do the sets P_v S, given for every v in V, uniquely
determine S? The source notes that containing a basis is necessary for
nonempty point sets, but is not sufficient in general, for example when
n = 2 and N = 3.

Here n and N are natural numbers. Coordinates and temporary point labels
are indexed by `Fin n` and `Fin N`, respectively, with empty indexing at
zero. The family V is an arbitrary set, with no finiteness or normalization
requirement. Uniqueness is uniform: any two sets of exactly N points with
the same projection set for each v in V must be equal as unordered sets.

The necessary and sufficient condition is stated as a finite linear test.
Choose a finite subset W of V whose evaluation functionals span the same
space as those of V on homogeneous polynomials of degree N in n variables.
For each w in W, choose a set of edges between two copies of `Fin N`, with
every label on each side incident to at least one edge. Each edge requires
the two points it joins to have the same projection along w. For every
such family of edge sets, the resulting linear solution space must force
one fixed pair of distinct labels on one side to represent the same point,
or must force the two configurations to agree under one fixed permutation
of the labels.
-/

namespace OMA.S_mo_165534

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def projection {n : ℕ} (v : Point n) (S : Finset (Point n)) :
    Finset ℝ := by
  classical
  exact S.image (fun x => inner ℝ v x)

def Determines {n : ℕ} (N : ℕ) (V : Set (Point n)) : Prop :=
  ∀ S T : Finset (Point n), S.card = N → T.card = N →
    (∀ v ∈ V, projection v S = projection v T) → S = T

noncomputable def evaluation {n : ℕ} (N : ℕ) (v : Point n) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin n) ℝ N) →ₗ[ℝ] ℝ :=
  let ev : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ :=
    MvPolynomial.aeval (WithLp.ofLp v)
  ev.toLinearMap.comp (MvPolynomial.homogeneousSubmodule (Fin n) ℝ N).subtype

abbrev Configurations (n N : ℕ) :=
  (Fin N → Point n) × (Fin N → Point n)

noncomputable def leftPoint {n N : ℕ} (i : Fin N) :
    Configurations n N →ₗ[ℝ] Point n :=
  let p : (Fin N → Point n) →ₗ[ℝ] Point n := LinearMap.proj i
  p.comp (LinearMap.fst ℝ (Fin N → Point n) (Fin N → Point n))

noncomputable def rightPoint {n N : ℕ} (i : Fin N) :
    Configurations n N →ₗ[ℝ] Point n :=
  let p : (Fin N → Point n) →ₗ[ℝ] Point n := LinearMap.proj i
  p.comp (LinearMap.snd ℝ (Fin N → Point n) (Fin N → Point n))

noncomputable def coverSpace {n N : ℕ} (W : Finset (Point n))
    (E : ↥W → Finset (Fin N × Fin N)) : Submodule ℝ (Configurations n N) :=
  ⨅ w : ↥W, ⨅ e : ↥(E w),
    LinearMap.ker ((innerSL ℝ w.val).toLinearMap.comp
      (leftPoint (n := n) e.val.1 - rightPoint (n := n) e.val.2))

def passesCoverTest {n : ℕ} (N : ℕ) (W : Finset (Point n)) : Prop :=
  ∀ E : ↥W → Finset (Fin N × Fin N),
    (∀ w : ↥W, (∀ i : Fin N, ∃ j : Fin N, (i, j) ∈ E w) ∧
      (∀ j : Fin N, ∃ i : Fin N, (i, j) ∈ E w)) →
    let L := coverSpace W E
    (∃ i j : Fin N, i ≠ j ∧ L ≤ LinearMap.ker (leftPoint i - leftPoint j)) ∨
    (∃ i j : Fin N, i ≠ j ∧ L ≤ LinearMap.ker (rightPoint i - rightPoint j)) ∨
    (∃ σ : Equiv.Perm (Fin N), ∀ i : Fin N,
      L ≤ LinearMap.ker (leftPoint i - rightPoint (σ i)))

def Claim : Prop :=
    ∀ (n N : ℕ) (V : Set (Point n)),
      Determines N V ↔
        ∃ W : Finset (Point n), (W : Set (Point n)) ⊆ V ∧
          Submodule.span ℝ (evaluation N '' (W : Set (Point n))) =
            Submodule.span ℝ (evaluation N '' V) ∧
          passesCoverTest N W


theorem main : Claim := by
  sorry

end OMA.S_mo_165534
