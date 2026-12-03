import Mathlib

/-!
# Identifying poisoned wines, with a twist

Source: https://mathoverflow.net/questions/277981/identifying-poisoned-wines-with-a-twist
Credit: @bufoproover

What is the fewest number of taste-testers needed to locate the poisoned
bottle by the end of 24 hours? There are n bottles, with n at least two
(the motivating case is 1000), exactly one of which contains poison and
exactly one different bottle of which contains antidote. A tester shows
adverse effects if and only if they taste the poison but not the antidote.
The antidote alone has no adverse effect.

The bottles are indexed from 0 through n - 1 and the m testers from 0
through m - 1. Each tester is assigned a subset of the bottles in advance,
and all outcomes are observed after a single round. An assignment succeeds
if any two possible ordered poison–antidote pairs with different poisoned
bottles give different Boolean outcome vectors. Neither identifying the
antidote nor treating the antidote alone as poisonous is part of this question.

The exact minimum is expressed by a finite sum. For each set of conflicting
pairs of scenarios, count the single-tester pools that give equal outcomes
on every conflict in that set. The alternating sum of the mth powers of
these counts counts the successful assignments with m testers. The minimum
is the number of zero counts for m from 0 through n - 2: adding testers
cannot destroy success, and testing all but one bottle individually suffices.
-/

namespace OMA.S_mo_277981

open scoped BigOperators

abbrev Scenario (n : ℕ) := Fin n × Fin n

def adverse {n : ℕ} (pool : Finset (Fin n)) (x : Scenario n) : Bool :=
  decide (x.1 ∈ pool ∧ x.2 ∉ pool)

def conflicts (n : ℕ) : Finset (Scenario n × Scenario n) :=
  (Finset.univ : Finset (Scenario n × Scenario n)).filter
    (fun c => c.1.1 ≠ c.1.2 ∧ c.2.1 ≠ c.2.2 ∧ c.1.1 ≠ c.2.1)

def IdentifiesPoison {n m : ℕ} (design : Fin m → Finset (Fin n)) : Prop :=
  ∀ c ∈ conflicts n,
    (fun i : Fin m => adverse (design i) c.1) ≠
      (fun i : Fin m => adverse (design i) c.2)

def matchingPoolCount {n : ℕ} (C : Finset (Scenario n × Scenario n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun pool => (C.filter (fun c => adverse pool c.1 ≠ adverse pool c.2)).card = 0)).card

def separatingDesignCount (n m : ℕ) : ℤ :=
  ∑ C ∈ (conflicts n).powerset,
    (-1 : ℤ) ^ C.card * (matchingPoolCount C : ℤ) ^ m

theorem main : ∀ n : ℕ, 2 ≤ n →
    IsLeast {m : ℕ | ∃ design : Fin m → Finset (Fin n), IdentifiesPoison design}
      (∑ m ∈ Finset.range (n - 1), if separatingDesignCount n m = 0 then (1 : ℕ) else 0) := by
  sorry

end OMA.S_mo_277981
