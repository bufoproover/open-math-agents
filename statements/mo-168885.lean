import Mathlib

/-!
# d-regular partitions and permutations

Source: https://mathoverflow.net/questions/168885
Credit: @bufoproover

A partition of the labels 1 through n is d-regular if no two distinct labels
at distance less than d lie in the same block. For example, the partition
with blocks {1, 4} and {2, 3, 5} is not 2-regular because 2 and 3 are
consecutive. The source recalls the Bell number B_(n-d+1) for the partition
count when that index is nonnegative, referring to the work of A. Kasraoui.

For permutations, replace blocks by cycles: every pair of distinct labels
in the same cycle must have absolute difference at least d. Thus
(1 4)(2 3 5) is not 2-regular. How many d-regular permutations are there
on n elements?

Here n is a natural number and d is a positive integer, with no upper bound
on d. The value of an element of `Fin n` is one less than its original
label, which preserves all differences. Fixed points are singleton cycles.
Each permutation is counted once, regardless of how its cycles are written.

The exact count is given by a subset recurrence. Set F(∅) = 1, counting
the empty permutation. For a nonempty set S of remaining labels, sum
(|C| − 1)! F(S \ C) over subsets C of S that contain its least label and
whose distinct labels are pairwise at distance at least d. The factorial
counts the cyclic orders on C. Deleting C does not renumber any labels.
The requested count is F evaluated on the full label set.
-/

namespace OMA.S_mo_168885

def LabelSeparated {n : ℕ} (d : ℕ) (x y : Fin n) : Prop :=
  (d : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)|

noncomputable def subsetCount {n : ℕ} (d : ℕ) (s : Finset (Fin n)) : ℕ :=
  (measure (fun t : Finset (Fin n) => t.card)).wf.fix
    (C := fun _ => ℕ)
    (fun t recur => by
      classical
      exact
        if ht : t.Nonempty then
          t.powerset.sum fun c =>
            if hc : t.min' ht ∈ c ∧ (↑c : Set (Fin n)).Pairwise (LabelSeparated d) then
              Nat.factorial (c.card - 1) * recur (t \ c) (by
                change (t \ c).card < t.card
                apply Finset.card_lt_card
                refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
                · intro x hx
                  exact (Finset.mem_sdiff.mp hx).1
                · intro heq
                  have hm : t.min' ht ∈ t \ c := by
                    rw [heq]
                    exact Finset.min'_mem t ht
                  exact (Finset.mem_sdiff.mp hm).2 hc.1)
            else 0
        else 1) s

def Claim : Prop := ∀ n d : ℕ, 0 < d →
    Nat.card {σ : Equiv.Perm (Fin n) //
      ∀ x y : Fin n, x ≠ y → σ.SameCycle x y → LabelSeparated d x y} =
      subsetCount d (Finset.univ : Finset (Fin n))


theorem main : Claim := by
  sorry

end OMA.S_mo_168885
