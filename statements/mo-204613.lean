import Mathlib

/-!
# scalar multiple of Young symmetrizer

Source: https://mathoverflow.net/questions/204613
Credit: @bufoproover

Fulton and Harris show that for any element x of the complex group algebra
of the symmetric group S_r, the product c_λ x c_λ is a scalar multiple of
c_λ. In particular, c_λ² = n_λ c_λ. For a fixed standard tableau of shape
λ, what is the scalar for an arbitrary permutation x in S_r?

The partition λ of r is represented by its Young diagram with r cells.
Rows and columns are indexed from zero, downward and rightward,
respectively. The tableau labels the cells bijectively by Fin r, with
label k representing k + 1 in the usual numbering. Standard means that
labels increase strictly along rows and down columns.

Let P and Q be the groups of permutations preserving the row and the
column, respectively, of every label. Permutations compose right to left.
The Young symmetrizer c_λ is the unsigned row sum times the signed column
sum, in that order. A permutation x in the product c_λ x c_λ is the
corresponding basis element of the complex group algebra.

The formula to establish is n_λ times the sign of q if x⁻¹ = p q with
p in P and q in Q, and zero if no such factorization exists. The
factorization, when it exists, is unique, so the formula is encoded as a
sum over the matching pairs. Here n_λ is the product of the hook lengths
of all cells, each hook counting its cell once and the cells directly to
its right and directly below it.
-/

namespace OMA.S_mo_204613

abbrev Cells (D : YoungDiagram) := {b : ℕ × ℕ // b ∈ D.cells}

def IsStandard {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) : Prop :=
  (∀ a b : Cells D, a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a < T b) ∧
  (∀ a b : Cells D, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b)

noncomputable def coordinateStabilizer {r : ℕ} {D : YoungDiagram}
    (T : Cells D ≃ Fin r) (coord : ℕ × ℕ → ℕ) :
    Finset (Equiv.Perm (Fin r)) := by
  classical
  exact Finset.univ.filter fun w : Equiv.Perm (Fin r) =>
    ∀ i : Fin r, coord (T.symm (w i)).val = coord (T.symm i).val

noncomputable def complexSign {r : ℕ} (w : Equiv.Perm (Fin r)) : ℂ :=
  ((↑(Equiv.Perm.sign w) : ℤ) : ℂ)

noncomputable def youngSymmetrizer {r : ℕ} {D : YoungDiagram}
    (T : Cells D ≃ Fin r) : MonoidAlgebra ℂ (Equiv.Perm (Fin r)) :=
  ((coordinateStabilizer T Prod.fst).sum fun p => MonoidAlgebra.single p (1 : ℂ)) *
  ((coordinateStabilizer T Prod.snd).sum fun q => MonoidAlgebra.single q (complexSign q))

def hookProduct (D : YoungDiagram) : ℕ :=
  D.cells.prod fun b =>
    (D.rowLen b.1 - (b.2 + 1)) + (D.colLen b.2 - (b.1 + 1)) + 1

noncomputable def sandwichScalar {r : ℕ} {D : YoungDiagram}
    (T : Cells D ≃ Fin r) (x : Equiv.Perm (Fin r)) : ℂ := by
  classical
  exact (hookProduct D : ℂ) *
    ((coordinateStabilizer T Prod.fst).sum fun p =>
      (coordinateStabilizer T Prod.snd).sum fun q =>
        if p * q = x⁻¹ then complexSign q else 0)

theorem main :
    ∀ (r : ℕ) (shape : {D : YoungDiagram // D.card = r}) (T : Cells shape.val ≃ Fin r),
      IsStandard T → ∀ x : Equiv.Perm (Fin r),
        youngSymmetrizer T * MonoidAlgebra.single x (1 : ℂ) * youngSymmetrizer T =
          sandwichScalar T x • youngSymmetrizer T := by
  sorry

end OMA.S_mo_204613
