import Mathlib

/-!
# A balls into bins problem with combinatorial constraints

Source: https://mathoverflow.net/questions/330704
Credit: @bufoproover

There are m balls and n initially empty bins, with m ≥ n. Each bin has
the same even capacity c. At each step, use fresh randomness to choose
uniformly among the bins whose current load is less than c, and put one
ball into the chosen bin.

Given a positive integer n' ≤ n, find the minimum number of placements
after which the expected number of bins with load at least c / 2 is at
least n'. Also find the minimum number of placements after which the
expected number of full bins is at least n'.

The capacity is a nonnegative integer. Bins and placement steps are
indexed from zero, and the load before step t counts placements with
indices strictly less than t. The expectation is taken after a fixed
number k of placements, not at a random stopping time. The admissible
counts are 0 through min(m, n * c), inclusive. Each answer is `some k`
for the least admissible count meeting the target, or `none` if no
admissible count meets it.

The exact answers are computed by a histogram recurrence. A histogram
has one entry for each load from 0 to c inclusive, counting bins at that
load. Initially all n bins have load zero. A move from load j to j + 1,
for j < c, has weight equal to the number of bins at load j divided by
the number of non-full bins. The recurrence is compared with the
expectation obtained directly from the probabilities of placement
histories.
-/

namespace OMA.S_mo_330704

open scoped BigOperators

def historyLoad {n k : ℕ} (h : Fin k → Fin n) (t : ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun s : Fin k => s.val < t ∧ h s = i)).card

noncomputable def historyWeight {n k : ℕ} (c : ℕ) (h : Fin k → Fin n) : ℚ :=
  ∏ t : Fin k,
    if historyLoad h t.val (h t) < c then
      let available :=
        (Finset.univ.filter (fun i : Fin n => historyLoad h t.val i < c)).card
      (1 : ℚ) / (available : ℚ)
    else 0

noncomputable def historyExpectation (n c r k : ℕ) : ℚ :=
  ∑ h : (Fin k → Fin n), historyWeight c h *
    ((Finset.univ.filter (fun i : Fin n => r ≤ historyLoad h k i)).card : ℚ)

abbrev Histogram (n c : ℕ) := Fin (c + 1) → Fin (n + 1)

noncomputable def histogramTransition {n c : ℕ}
    (a b : Histogram n c) (j : Fin c) : ℚ := by
  classical
  exact
    if 0 < (a j.castSucc).val ∧
        (∀ l : Fin (c + 1), (b l).val =
          (a l).val - (if l = j.castSucc then 1 else 0) +
            (if l = j.succ then 1 else 0)) then
      ((a j.castSucc).val : ℚ) / ((n - (a (Fin.last c)).val : ℕ) : ℚ)
    else 0

noncomputable def histogramMass (n c : ℕ) : ℕ → Histogram n c → ℚ
  | 0, b => by
      classical
      exact
        if (∀ l : Fin (c + 1), (b l).val = (if l.val = 0 then n else 0)) then
          1
        else 0
  | k + 1, b =>
      ∑ a : Histogram n c, histogramMass n c k a *
        (∑ j : Fin c, histogramTransition a b j)

noncomputable def histogramExpectation (n c r k : ℕ) : ℚ :=
  ∑ a : Histogram n c, histogramMass n c k a *
    (∑ l : Fin (c + 1), if r ≤ l.val then ((a l).val : ℚ) else 0)

noncomputable def firstPlacement (m n c n' : ℕ) (expectation : ℕ → ℚ) : Option ℕ :=
  ((Finset.range (min m (n * c) + 1)).filter
    (fun k => (n' : ℚ) ≤ expectation k)).min

theorem main :
    ∀ (m n c n' : ℕ), n ≤ m → Even c → 0 < n' → n' ≤ n →
      firstPlacement m n c n' (histogramExpectation n c (c / 2)) =
          firstPlacement m n c n' (historyExpectation n c (c / 2)) ∧
      firstPlacement m n c n' (histogramExpectation n c c) =
          firstPlacement m n c n' (historyExpectation n c c) := by
  sorry

end OMA.S_mo_330704
