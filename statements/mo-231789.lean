import Mathlib

/-!
# Lines of a linear subspace are in a variety, the space is in the variety?

Source: https://mathoverflow.net/questions/231789
Credit: @bufoproover

Let L be a linear subspace of projective N-space, let Q be an irreducible
quadric hypersurface in L, and let X be an algebraic variety in projective
N-space. Suppose that for a general point p of Q there is a line in L
through p that is contained in X but not contained in Q. Must X contain L?
If not, what extra condition would suffice? The statement below gives the
affirmative answer without extra conditions. The observation that Q spans L
is motivation, not an additional hypothesis.

We work over an arbitrary algebraically closed field K, with N a natural
number and ambient homogeneous coordinates indexed from 0 through N.
Linear subspaces are projectivizations of vector subspaces, and lines are
projectivizations of vector subspaces of dimension exactly two. If the vector
subspace defining L has dimension m, coordinates on it are indexed by Fin m.
In these coordinates Q is the zero locus in L of an irreducible homogeneous
polynomial of degree two. The variety X is a nonempty irreducible common
zero locus of homogeneous polynomials. Vanishing can be tested on any
nonzero representative of a projective point. For a general point of Q means
for every point of some dense open subset of Q in its relative Zariski
topology; the line may depend on the point.
-/

namespace OMA.S_mo_231789

noncomputable def projectiveZeroLocus {K : Type*} [Field K] {ι : Type*}
    (S : Set (MvPolynomial ι K)) : Set (Projectivization K (ι → K)) :=
  {p | ∀ f ∈ S, MvPolynomial.eval p.rep f = 0}

noncomputable def projectiveZariski (K : Type*) [Field K] (ι : Type*) :
    TopologicalSpace (Projectivization K (ι → K)) :=
  TopologicalSpace.generateFrom
    {U | ∃ f : MvPolynomial ι K,
      (∃ d : ℕ, f.IsHomogeneous d) ∧ U = (projectiveZeroLocus {f})ᶜ}

theorem main : ∀ {K : Type*} [Field K] [IsAlgClosed K] (N : ℕ)
    (L : Submodule K (Fin (N + 1) → K))
    (e : L ≃ₗ[K] (Fin (Module.finrank K L) → K))
    (q : MvPolynomial (Fin (Module.finrank K L)) K)
    (hq : q.IsHomogeneous 2) (hqirr : Irreducible q)
    (S : Set (MvPolynomial (Fin (N + 1)) K))
    (hS : ∀ f ∈ S, ∃ d : ℕ, f.IsHomogeneous d),
    letI : TopologicalSpace (Projectivization K (Fin (N + 1) → K)) :=
      projectiveZariski K (Fin (N + 1))
    let X := projectiveZeroLocus S
    let Q : Set (Projectivization K (Fin (N + 1) → K)) :=
      {p | ∃ h : p.rep ∈ L, MvPolynomial.eval (e ⟨p.rep, h⟩) q = 0}
    IsIrreducible X →
    (∃ U : Set ↥Q, IsOpen U ∧ Dense U ∧
      ∀ p : ↥Q, p ∈ U →
        ∃ M : Submodule K (Fin (N + 1) → K),
          let l := (Submodule.projectivization M).carrier
          Module.finrank K M = 2 ∧ M ≤ L ∧ p.val ∈ l ∧
            ¬ (l ⊆ Q) ∧ l ⊆ X) →
    (Submodule.projectivization L).carrier ⊆ X := by
  sorry

end OMA.S_mo_231789
