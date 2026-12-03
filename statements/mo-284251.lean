import Mathlib

/-!
# Rank of Truncations of Block Binomial Coefficient Matrices

Source: https://mathoverflow.net/questions/284251/rank-of-truncations-of-block-binomial-coefficient-matrices
Credit: @bufoproover

The post asks for a method to compute the exact rank of a truncation from
`n`, `m`, and the selected row and column indices. It also asks for a
nontrivial upper bound depending on those selections.

Use the block sizes and right shifts of the displayed example, which differ
from the prose dimensions and the printed row-shift formula. For
`0 ≤ m ≤ n`, blocks are indexed from `0` through `m`, and block `r` has local
indices `0` through `n - r`. Flat indices start at zero and run in block
order, then in local order. At row `(r, j)` and column `(s, k)` the entry is
`choose j (k - (r - s))` if `s ≤ r` and `r - s ≤ k`, and zero otherwise.
Selections are arbitrary subsets of the row and column indices, without
repetitions. Rank is over the rationals.

The exact-rank method here uses signed counts of disjoint path families.
To go from `(r, j)` to `(s, k)`, start at height zero in block `r` with `j`
steps remaining. Each step either stays level or raises the height by one.
The final height must be `k + s - r`. Then traverse the chain with total
index `k + s` from block `r` down to block `s`, including both endpoints.
The two stages have separate vertices. In the first stage, a vertex is
specified by block, steps remaining, and height. In the chain stage, it is
specified by total index and block.

For two lists of `t` distinct selected indices, one of rows and one of
columns, count all vertex-disjoint path families joining the lists, weighted
by the sign of the permutation pairing them. The rank is the largest `t`
for which some such lists give a nonzero signed count. The empty family has
count one. Counting without signs instead gives an upper bound. This bound
can be smaller than the dimension bound: for `n = 4` and `m = 0`, with rows
`0, 1, 4` and columns `0, 2, 3`, the first two rows can each reach only
column `0`.
-/

namespace OMA.S_mo_284251

open scoped BigOperators

abbrev BlockIndex (n m : ℕ) :=
  Σ r : Fin (m + 1), Fin (n - r.val + 1)

def blockPascal (n m : ℕ) : Matrix (BlockIndex n m) (BlockIndex n m) ℚ :=
  Matrix.of fun a b =>
    let d := a.1.val - b.1.val
    if b.1.val ≤ a.1.val ∧ d ≤ b.2.val then
      (Nat.choose a.2.val (b.2.val - d) : ℚ)
    else 0

def disjointPaths {n m t : ℕ} (a b : Fin t → BlockIndex n m)
    (rises : Fin t → Finset (Fin n)) : Prop :=
  let r := fun i => (a i).1.val
  let j := fun i => (a i).2.val
  let s := fun i => (b i).1.val
  let q := fun i => s i + (b i).2.val
  let height := fun (i : Fin t) (u : Fin (n + 1)) =>
    ((rises i).filter fun v => u.val ≤ v.val).card
  (∀ i : Fin t, s i ≤ r i ∧ r i + (rises i).card = q i ∧
    (∀ v ∈ rises i, v.val < j i)) ∧
  (∀ i l : Fin t, i ≠ l → r i = r l →
    ∀ u : Fin (n + 1), u.val ≤ j i → u.val ≤ j l → height i u ≠ height l u) ∧
  (∀ i l : Fin t, i ≠ l → q i = q l → r i < s l ∨ r l < s i)

noncomputable def pathCount {n m t : ℕ} (signed : Bool)
    (a b : Fin t → BlockIndex n m) : ℤ := by
  classical
  exact ∑ π : Equiv.Perm (Fin t),
    (if signed then (Equiv.Perm.sign π : ℤ) else 1) *
      ((Finset.univ.filter (disjointPaths a (fun i => b (π i)))).card : ℤ)

noncomputable def pathRank {n m : ℕ} (signed : Bool)
    (rows cols : Finset (BlockIndex n m)) : ℕ := by
  classical
  exact ((Finset.range (min rows.card cols.card + 1)).filter
    (fun t => ∃ (f : Fin t ↪ ↥rows) (g : Fin t ↪ ↥cols),
      pathCount signed (fun i => (f i).val) (fun i => (g i).val) ≠ 0)).sup id

theorem main :
    ∀ (n m : ℕ), m ≤ n →
      ∀ (rows cols : Finset (BlockIndex n m)),
        let A := (blockPascal n m).submatrix
          (fun i : ↥rows => i.val) (fun i : ↥cols => i.val)
        A.rank = pathRank true rows cols ∧ A.rank ≤ pathRank false rows cols := by
  sorry

end OMA.S_mo_284251
