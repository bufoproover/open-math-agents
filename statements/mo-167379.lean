import Mathlib

/-!
# Characterize the equivalence class of bipartite graphs obtained from each other by elementary row operations on their adjacency matrices

Source: https://mathoverflow.net/questions/167379
Credit: @bufoproover

Fix a real m by n matrix M. Let G be the bipartite graph with parts A and B
of sizes m and n, with an edge between i in A and j in B exactly when M i j
is nonzero. Which graphs G' are the supports of matrices obtained from M
by elementary row operations?

The parts are fixed and labeled by the finite row and column index types,
which may be empty. The graph records only the support, but the starting
matrix M is fixed, not chosen afresh from matrices with the same support.
The operations are row swaps, multiplication of a row by a nonzero real
scalar, and addition of a real multiple of one row to a distinct row.
A finite sequence, including the empty sequence, is represented by an
invertible left multiplier. No column operations are performed.

A solution gives a necessary and sufficient condition for each candidate G'
on these same parts, with G' i denoting the exact neighborhood of i. Let V
be the row space of M and U i the subspace of V vanishing outside G' i.
The criterion is that for each proposed edge i, j some vector in U i has
nonzero j-coordinate, and that for every subset I of A, including the
empty subset, dim V + |I| is at most m plus the dimension of the sum of
the subspaces U i over i in I. The empty sum is the zero subspace.
-/

namespace OMA.S_mo_167379

def Claim : Prop := ∀ {A : Type*} {B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (M : Matrix A B ℝ) (G' : A → Set B),
    let V : Submodule ℝ (B → ℝ) := Submodule.span ℝ (Set.range (fun i : A => M i))
    let U : A → Submodule ℝ (B → ℝ) :=
      fun i => V ⊓ Submodule.pi (G' i)ᶜ (fun _ => (⊥ : Submodule ℝ ℝ))
    (∃ P : Matrix.GeneralLinearGroup A ℝ,
      ∀ i : A, Function.support (fun j : B => ((P : Matrix A A ℝ) * M) i j) = G' i) ↔
      (∀ (i : A) (j : B), j ∈ G' i → ∃ v : B → ℝ, v ∈ U i ∧ v j ≠ 0) ∧
      (∀ I : Finset A,
        Module.finrank ℝ ↥V + I.card ≤ Fintype.card A + Module.finrank ℝ ↥(I.sup U))


theorem main : Claim := by
  sorry

end OMA.S_mo_167379
