import Mathlib

/-!
# Lattice paths in polytopes

Source: https://mathoverflow.net/questions/259513
Credit: @bufoproover

Let P be a polytope in ℝⁿ, with defining facet equations Aᵢx = bᵢ.
Is there an algorithm or a criterion to decide whether every two lattice
points in P, including points on its boundary, can be joined by a lattice
path that stays in P?

The question leaves the lattice open and explicitly accepts a result for
the standard lattice ℤⁿ. In that lattice, a step changes exactly one
coordinate by a nonzero integer. A path is a finite sequence of such
steps, with zero steps allowed. The segment of each step lies in P by
convexity. The pairwise condition is vacuously true if P has no lattice
points.

Coordinates are indexed by `Fin n` and the rows by `Fin m`, both starting
at zero. The equations are oriented so that P is the nonempty bounded
intersection of the closed halfspaces Aᵢx ≤ bᵢ. For a lower-dimensional
polytope, an affine-hull equation can be represented by two opposite
inequalities. The coefficients need not be rational.

The affirmative answer is stated as a finite criterion using exact
inequality comparisons. A containing box of the form [−B, B]ⁿ with
B a natural number exists, and for any such box the comparisons give
the list of integer coordinate vectors in that box satisfying all the
inequalities. A single computable Boolean test on that list must return
true exactly when the pairwise path condition holds. This does not
require a computable encoding of arbitrary real coefficients.
-/

namespace OMA.S_mo_259513

def polytope {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∀ i : Fin m, Matrix.mulVec A x i ≤ b i}

def latticePoints {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℤ) :=
  {z | (fun j => (z j : ℝ)) ∈ polytope A b}

def latticeGraph (n : ℕ) : SimpleGraph (Fin n → ℤ) where
  Adj x y := ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j ≠ i → x j = y j
  symm := by
    try constructor
    intro x y h
    rcases h with ⟨i, hi, hrest⟩
    exact ⟨i, Ne.symm hi, fun j hj => (hrest j hj).symm⟩
  loopless := by
    try constructor
    intro x h
    rcases h with ⟨i, hi, _⟩
    exact hi rfl

def fitsInBox {n : ℕ} (P : Set (Fin n → ℝ)) (B : ℕ) : Prop :=
  ∀ x ∈ P, ∀ j : Fin n, |x j| ≤ (B : ℝ)

noncomputable def feasibleBoxList {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : ℕ) :
    List (List ℤ) := by
  classical
  let e := (Fintype.equivFin (Fin n → Fin (2 * B + 1))).symm
  let points := List.ofFn (fun k => fun j : Fin n => ((e k j).val : ℤ) - (B : ℤ))
  exact points.filterMap
    (fun z => if z ∈ latticePoints A b then some (List.ofFn z) else none)

theorem main :
    ∃ test : List (List ℤ) → Bool,
      Computable test ∧
        ∀ (n m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
          (polytope A b).Nonempty →
          Bornology.IsBounded (polytope A b) →
          (∃ B : ℕ, fitsInBox (polytope A b) B) ∧
            (∀ B : ℕ, fitsInBox (polytope A b) B →
              (test (feasibleBoxList A b B) = true ↔
                ((latticeGraph n).induce (latticePoints A b)).Preconnected)) := by
  sorry

end OMA.S_mo_259513
