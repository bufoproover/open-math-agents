import Mathlib

/-!
# Order relation between cohomology groups

Source: https://mathoverflow.net/questions/313306
Credit: @bufoproover

Let V be a finite-dimensional vector space over ℚ, internally decomposed
both as the direct sum of V₀ through Vₙ and as the direct sum of X₁, X₂,
and X₃. Assume Vₙ ∩ X₃ = 0. Here n is a natural number. The degree
indices are integers, and Vᵢ = 0 outside 0 ≤ i ≤ n, so the endpoint
arrows are zero. The cochain differentials dᵢ : Vᵢ → Vᵢ₊₁ are represented
by the restrictions of a total differential d with d² = 0. The summands
X₁, X₂, and X₃ have Lean indices 0, 1, and 2, respectively.

For 0 ≤ i < n, dᵢ is nonzero on every vector of the chosen basis of Vᵢ.
For j = 1, 2 it maps Vᵢ ∩ Xⱼ into Vᵢ₊₁ ∩ Xⱼ. Each chosen basis vector
x₃ of X₃ lies in a source degree i with 0 ≤ i < n. If i = n − 1, then
dᵢ(x₃) = α₁x₁ + α₂x₂. If i < n − 1, then
dᵢ(x₃) = α₁x₁ + α₂x₂ + α₃x₃, with the very same x₃ on both sides.
The displayed coefficients are nonzero rationals, and x₁ and x₂ belong
to the chosen bases of X₁ and X₂. The coefficients and the choices of
x₁ and x₂ may depend on the input vector.

The spaces Vᵢ ∩ X₁ form a subcomplex under the restricted differentials.
The source asks two separate questions, each in every degree 0 ≤ i ≤ n:

1. Is the dimension of the intersection of the ambient incoming image
   with the restricted outgoing kernel equal to the dimension of the
   restricted incoming image?
2. Is the rational dimension of the ambient cohomology at least the
   rational dimension of the subcomplex cohomology?

The images and kernels are viewed as subspaces of the relevant degree,
and cohomology is the outgoing kernel modulo the incoming image.
`Question1` and `Question2` state the respective affirmative answers
separately; `main` asserts both.
-/

namespace OMA.S_mo_313306

def Admissible {W : Type*} [AddCommGroup W] [Module ℚ W]
    (n : ℕ) (V : ℤ → Submodule ℚ W) (X : Fin 3 → Submodule ℚ W)
    (d : W →ₗ[ℚ] W) {ι : ℤ → Type*} {κ : Fin 3 → Type*}
    (bV : ∀ i, Module.Basis (ι i) ℚ ↥(V i))
    (bX : ∀ j, Module.Basis (κ j) ℚ ↥(X j)) : Prop :=
  DirectSum.IsInternal V ∧
  DirectSum.IsInternal X ∧
  (∀ i : ℤ, (i < 0 ∨ (n : ℤ) < i) → V i = ⊥) ∧
  (V (n : ℤ) ⊓ X 2 = ⊥) ∧
  (d.comp d = 0) ∧
  (∀ i : ℤ, (V i).map d ≤ V (i + 1)) ∧
  (∀ i : ℤ, 0 ≤ i → i < (n : ℤ) →
    ∀ k : ι i, d (bV i k : W) ≠ 0) ∧
  (∀ i : ℤ, 0 ≤ i → i < (n : ℤ) →
    ∀ j : Fin 3, j ≠ 2 → (V i ⊓ X j).map d ≤ V (i + 1) ⊓ X j) ∧
  (∀ k : κ 2, ∃ i : ℤ,
    0 ≤ i ∧ i < (n : ℤ) ∧ (bX 2 k : W) ∈ V i ∧
      ∃ (p : κ 0) (q : κ 1) (a b : ℚ), a ≠ 0 ∧ b ≠ 0 ∧
        (if i + 1 = (n : ℤ) then
          d (bX 2 k : W) = a • (bX 0 p : W) + b • (bX 1 q : W)
        else
          ∃ c : ℚ, c ≠ 0 ∧
            d (bX 2 k : W) =
              a • (bX 0 p : W) + b • (bX 1 q : W) + c • (bX 2 k : W)))

def Question1 (W : Type*) (ι : ℤ → Type*) (κ : Fin 3 → Type*) : Prop :=
  ∀ [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
    (n : ℕ) (V : ℤ → Submodule ℚ W) (X : Fin 3 → Submodule ℚ W)
    (d : W →ₗ[ℚ] W)
    (bV : ∀ i, Module.Basis (ι i) ℚ ↥(V i))
    (bX : ∀ j, Module.Basis (κ j) ℚ ↥(X j)),
    Admissible n V X d bV bX →
    ∀ i : ℤ, 0 ≤ i → i ≤ (n : ℤ) →
      let B := (V (i - 1)).map d
      let B₁ := (V (i - 1) ⊓ X 0).map d
      let Z₁ := (V i ⊓ X 0) ⊓ LinearMap.ker d
      Module.finrank ℚ ↥(B ⊓ Z₁) = Module.finrank ℚ ↥B₁

def Question2 (W : Type*) (ι : ℤ → Type*) (κ : Fin 3 → Type*) : Prop :=
  ∀ [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
    (n : ℕ) (V : ℤ → Submodule ℚ W) (X : Fin 3 → Submodule ℚ W)
    (d : W →ₗ[ℚ] W)
    (bV : ∀ i, Module.Basis (ι i) ℚ ↥(V i))
    (bX : ∀ j, Module.Basis (κ j) ℚ ↥(X j)),
    Admissible n V X d bV bX →
    ∀ i : ℤ, 0 ≤ i → i ≤ (n : ℤ) →
      let B := (V (i - 1)).map d
      let B₁ := (V (i - 1) ⊓ X 0).map d
      let Z := V i ⊓ LinearMap.ker d
      let Z₁ := (V i ⊓ X 0) ⊓ LinearMap.ker d
      Module.finrank ℚ (↥Z ⧸ B.comap Z.subtype) ≥
        Module.finrank ℚ (↥Z₁ ⧸ B₁.comap Z₁.subtype)

theorem main :
    ∀ (W : Type*) (ι : ℤ → Type*) (κ : Fin 3 → Type*),
      Question1 W ι κ ∧ Question2 W ι κ := by
  sorry

end OMA.S_mo_313306
