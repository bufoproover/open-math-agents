import Mathlib

/-!
# On a permutation module for GL(n,q)

Source: https://mathoverflow.net/questions/201516
Credit: @bufoproover

Let F be a field with q elements, let 1 ≤ r ≤ n, and let G = GL(n,F).
Let X be the set of n × r matrices over F of rank r. The group G acts
transitively on X by left matrix multiplication, and this action extends
complex-linearly to the permutation module ℂX.

Define T from ℂX to ℂGL(r,F) on the basis indexed by X. If the first r
rows of A are linearly independent, send the basis vector for A to the
basis vector for the square block formed by those rows, in their original
order and with all columns retained. Otherwise send it to the zero vector.
With zero-based indexing, the retained rows are 0 through r − 1. The
independence test is that the determinant of the square block is nonzero.
Both complex spaces are represented by finitely supported functions on
their respective bases.

The question asks for a direct, preferably elementary proof that ker T
contains no nonzero G-invariant complex subspace of ℂX. Here elementary
means avoiding detailed information about the irreducible representations
of G. The assertion is stated as the equivalent condition that the
intersection of the kernels of T composed with each left translation by
an element of G is the zero subspace.
-/

namespace OMA.S_mo_201516

abbrev X (F : Type*) [Field F] (n r : ℕ) :=
  {A : Matrix (Fin n) (Fin r) F // A.rank = r}

noncomputable def translate {F : Type*} [Field F] {n r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    (X F n r →₀ ℂ) →ₗ[ℂ] (X F n r →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun A : X F n r =>
    let gA : X F n r :=
      ⟨(g : Matrix (Fin n) (Fin n) F) * A.val, by
        have hg : IsUnit (Matrix.det (g : Matrix (Fin n) (Fin n) F)) := by
          rw [← Matrix.isUnit_iff_isUnit_det]
          exact ⟨g, rfl⟩
        calc
          _ = A.val.rank := by
            first
            | apply Matrix.rank_mul_eq_right_of_isUnit_det <;> exact hg
            | apply Matrix.rank_mul_eq_left_of_isUnit_det <;> exact hg
          _ = r := A.property⟩
    Finsupp.single gA 1

noncomputable def truncate {F : Type*} [Field F] {n r : ℕ} (hrn : r ≤ n) :
    (X F n r →₀ ℂ) →ₗ[ℂ] (Matrix.GeneralLinearGroup (Fin r) F →₀ ℂ) := by
  classical
  exact Finsupp.linearCombination ℂ fun A : X F n r =>
    let B : Matrix (Fin r) (Fin r) F := A.val.submatrix (Fin.castLE hrn) id
    if h : B.det ≠ 0 then
      Finsupp.single (Matrix.GeneralLinearGroup.mkOfDetNeZero B h) 1
    else 0

theorem main :
    ∀ (q n r : ℕ) (F : Type*) [Field F] [Fintype F],
      Fintype.card F = q → 1 ≤ r → ∀ hrn : r ≤ n,
        (⨅ g : Matrix.GeneralLinearGroup (Fin n) F,
          LinearMap.ker ((truncate (F := F) hrn).comp (translate g))) = ⊥ := by
  sorry

end OMA.S_mo_201516
