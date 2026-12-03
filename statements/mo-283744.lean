import Mathlib

/-!
# Extending a Theorem of Brualdi to Matrices with Infinitely Many Rows

Source: https://mathoverflow.net/questions/283744
Credit: @bufoproover

Does Brualdi's transportation criterion still hold for a matrix with
countably infinitely many rows and a positive finite number `n` of columns?
The prescribed row sums `r` and column sums `s` are strictly positive real
numbers, and each family has total sum 1. ([mathoverflow.net](https://mathoverflow.net/questions/283744/extending-a-theorem-of-brualdi-to-matrices-with-infinitely-many-rows))

The source numbers rows from 1 onward and columns from 1 through `n`.
In Lean, `i : ℕ` denotes row `i + 1`, and `j : Fin n` denotes column
`j.val + 1`. The Boolean matrix `P` prescribes the exact support: a solution
is a nonnegative real matrix that is positive at every `true` entry and zero
at every `false` entry, with row sums `r` and convergent column sums `s`.

The proposed extension says that such a matrix exists if and only if the
following cut criterion holds. Take any set `K` of rows, possibly infinite,
and any subset `J` of the columns. If the block with rows in `K` and columns
outside `J` has no `true` entry, then the total row sum over `K` is at most
the total column sum over `J`, with equality if and only if the block with
rows outside `K` and columns in `J` also has no `true` entry. Empty and full
sets are included, and a block with no positions has no `true` entry.
-/

namespace OMA.S_mo_283744

def CutCondition {n : ℕ} (P : Matrix ℕ (Fin n) Bool)
    (r : ℕ → ℝ) (s : Fin n → ℝ) : Prop :=
  ∀ (K : Set ℕ) (J : Finset (Fin n)),
    (∀ (i : ℕ) (j : Fin n), i ∈ K → j ∉ J → P i j = false) →
    let rK := tsum (fun i : ↥K => r i.val)
    let sJ := J.sum s
    rK ≤ sJ ∧
      (rK = sJ ↔ ∀ (i : ℕ) (j : Fin n), i ∉ K → j ∈ J → P i j = false)

theorem main :
    ∀ (n : ℕ) (P : Matrix ℕ (Fin n) Bool) (r : ℕ → ℝ) (s : Fin n → ℝ),
      0 < n →
      (∀ i, 0 < r i) →
      (∀ j, 0 < s j) →
      Summable r →
      tsum r = 1 →
      Finset.univ.sum s = 1 →
      ((∃ A : Matrix ℕ (Fin n) ℝ,
          (∀ i j, 0 ≤ A i j) ∧
          (∀ i j, A i j = 0 ↔ P i j = false) ∧
          (∀ i, Finset.univ.sum (fun j => A i j) = r i) ∧
          (∀ j, Summable (fun i => A i j) ∧ tsum (fun i => A i j) = s j)) ↔
        CutCondition P r s) := by
  sorry

end OMA.S_mo_283744
