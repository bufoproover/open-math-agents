import Mathlib

/-!
# Rational linear independence of holomorphic functions

Source: https://mathoverflow.net/questions/333475
Credit: @bufoproover

Fix a nonnegative complex dimension m and a full lattice Λ in ℂᵐ, so that
the inclusion identifies Λ ⊗[ℤ] ℝ with ℂᵐ as a real vector space. Call a
real subspace lattice-rational if it has a real basis in Λ, equivalently
if it is the real span of its intersection with Λ.

Let U be an open subset of ℂᵏ, not necessarily connected, and let
f₁, …, fₙ be holomorphic functions from U to ℂᵐ. The dimensions and the
number of functions are natural numbers. The functions are indexed by
`Fin n`, with index i representing fᵢ₊₁, and are represented by ambient
functions whose values outside U are irrelevant. Holomorphic means
complex differentiable on U.

For p in U, let Vₚ be the smallest lattice-rational real subspace
containing all fᵢ(p), and let dₚ be its real dimension. Fix p₀ in U
such that dₚ₀ is maximal over all of U. What can be said about the
loci Vₚ = Vₚ₀ and dₚ = dₚ₀?

For a real subspace W, write A_W for the points of U at which all
fᵢ(p) lie in W. The first locus is A_{Vₚ₀} minus the union of A_W over
all lattice-rational proper subspaces W of Vₚ₀. The second is U minus
the union of A_W over all lattice-rational W of dimension less than
dₚ₀. On the connected component of p₀ in U, both loci are dense Gδ
sets in the relative topology and have full measure, meaning their
complements in that component have ambient Lebesgue measure zero.
-/

namespace OMA.S_mo_333475

open Set MeasureTheory

def LatticeRational {m : ℕ} (Λ : Submodule ℤ (Fin m → ℂ))
    (W : Submodule ℝ (Fin m → ℂ)) : Prop :=
  Submodule.span ℝ ((W : Set (Fin m → ℂ)) ∩ (Λ : Set (Fin m → ℂ))) = W

noncomputable def rationalHull {m : ℕ} (Λ : Submodule ℤ (Fin m → ℂ))
    (S : Set (Fin m → ℂ)) : Submodule ℝ (Fin m → ℂ) :=
  sInf {W : Submodule ℝ (Fin m → ℂ) |
    LatticeRational Λ W ∧ S ⊆ (W : Set (Fin m → ℂ))}

theorem main : ∀ (m k n : ℕ) (Λ : Submodule ℤ (Fin m → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (U : Set (Fin k → ℂ)) (hU : IsOpen U)
    (f : Fin n → (Fin k → ℂ) → (Fin m → ℂ))
    (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (p₀ : Fin k → ℂ) (hp₀ : p₀ ∈ U),
    let V := fun p : Fin k → ℂ => rationalHull Λ (Set.range fun i => f i p)
    let d := fun p : Fin k → ℂ => Module.finrank ℝ (V p)
    (∀ p ∈ U, d p ≤ d p₀) →
      let A := fun W : Submodule ℝ (Fin m → ℂ) =>
        {p : Fin k → ℂ | p ∈ U ∧ ∀ i, f i p ∈ W}
      let S := {p : Fin k → ℂ | p ∈ U ∧ V p = V p₀}
      let T := {p : Fin k → ℂ | p ∈ U ∧ d p = d p₀}
      let C := connectedComponentIn U p₀
      let large := fun P : Set (Fin k → ℂ) =>
        let P_C : Set {p : Fin k → ℂ // p ∈ C} := Subtype.val ⁻¹' P
        Dense P_C ∧ IsGδ P_C ∧ volume (C \ P) = 0
      (S = A (V p₀) \ (⋃ W : {W : Submodule ℝ (Fin m → ℂ) //
        LatticeRational Λ W ∧ W < V p₀}, A W.1)) ∧
      (T = U \ (⋃ W : {W : Submodule ℝ (Fin m → ℂ) //
        LatticeRational Λ W ∧ Module.finrank ℝ W < d p₀}, A W.1)) ∧
      large S ∧ large T := by
  sorry

end OMA.S_mo_333475
