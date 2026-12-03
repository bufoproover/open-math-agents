import Mathlib

/-!
# Singling out lower-dimensional components

Source: https://mathoverflow.net/questions/391194
Credit: @bufoproover

Let V be a subset of affine n-space defined by equations of total degree at
most D, meaning that V is their common zero locus. Assume V is not
pure-dimensional. Let V⁻ be the union of the irreducible components of V
whose dimension is strictly less than the top dimension of V, and let d⁻
be the largest dimension of these components. Can we define a variety W
in the same affine space by equations of degree at most D (or ≪ D) so
that V⁻ is contained in W ∩ V and the top dimension of W ∩ V is d⁻?

The field k is algebraically closed, n and D range over the natural
numbers, and the coordinates of affine n-space are indexed by Fin n.
Varieties here are common zero loci of sets of polynomials over k and
need not be irreducible. Components and dimensions are taken in the
Zariski topology and its subspace topologies, with dimension measured by
the number of strict inclusions in a longest chain of irreducible closed
subsets. In the alternative bound ≪ D, the degree bound is C * D for
one positive integer C independent of k, n, D, and V.
-/

namespace OMA.S_mo_391194

def affineZariski (k : Type*) [Field k] (n : ℕ) :
    TopologicalSpace (Fin n → k) :=
  TopologicalSpace.generateFrom
    {U | ∃ I : Ideal (MvPolynomial (Fin n) k),
      U = (MvPolynomial.zeroLocus k I)ᶜ}

def DefinedByDegreeLE {k : Type*} [Field k] {n : ℕ}
    (D : ℕ) (V : Set (Fin n → k)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) k),
    (∀ p ∈ S, p.totalDegree ≤ D) ∧
      V = MvPolynomial.zeroLocus k (Ideal.span S)

def CanSingleOut (bound : ℕ → ℕ) : Prop :=
  ∀ (k : Type*) [Field k] [IsAlgClosed k] (n D : ℕ)
      (V : Set (Fin n → k)),
    letI : TopologicalSpace (Fin n → k) := affineZariski k n
    let lower : Set (Set ↥V) :=
      {C | C ∈ irreducibleComponents ↥V ∧
        topologicalKrullDim ↥C < topologicalKrullDim ↥V}
    DefinedByDegreeLE D V → lower.Nonempty →
      let Vminus : Set (Fin n → k) := (fun x : ↥V => x.val) '' (⋃₀ lower)
      let dminus := ⨆ C : ↥lower, topologicalKrullDim ↥(C.val)
      ∃ W : Set (Fin n → k),
        DefinedByDegreeLE (bound D) W ∧
          Vminus ⊆ W ∩ V ∧ topologicalKrullDim ↥(W ∩ V) = dminus

theorem main :
    let P := CanSingleOut
    P id ∨ ∃ C : ℕ, 0 < C ∧ P (fun D => C * D) := by
  sorry

end OMA.S_mo_391194
