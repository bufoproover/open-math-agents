import Mathlib

/-!
# Joint distribution on order statistics and sample history

Source: https://mathoverflow.net/questions/236434
Credit: @bufoproover

Let `X_1, ..., X_t` be independent samples, each uniformly distributed on
`{1, ..., P}`. What is the joint probability mass function of
`(X_{t-k}, ..., X_t, X_(t-k), ..., X_(t))`, where `X_(j)` is the `j`-th
smallest observation, counting ties with multiplicity?

Sample positions and ranks are one-based. The displayed endpoints are
inclusive, so each block has `k + 1` entries, with `P ≥ 1` and `0 ≤ k < t`.
In Lean, `Fin` indices are zero-based, and `v : Fin P` represents the
sample value `v.val + 1`. The proposed sample block `a` and order-statistic
block `b` are integer-valued, so the formula includes impossible inputs.

The source gives the one-rank cumulative probabilities as binomial tails
with parameters `t` and `r_i = i / P` for `0 ≤ i ≤ P`, and obtains the
one-rank point masses by taking successive differences. The question asks
for the joint mass, allowing ties. The formula below counts the ordered
prefixes of length `t - (k + 1)` that can precede `a`, then divides by `P^t`.
A prefix is counted only if `a` is in the support and, at each requested
one-based rank, fewer than that many combined entries are strictly below
the proposed value and at least that many are at or below it.
-/

namespace OMA.S_mo_236434

noncomputable def prefixCount (P n : ℕ) {m : ℕ} (a b : Fin m → ℤ) : ℕ := by
  classical
  exact
    (Finset.univ.filter fun u : Fin n → Fin P =>
      let values := List.ofFn (fun j => ((u j).val : ℤ) + 1) ++ List.ofFn a
      (∀ i : Fin m, 1 ≤ a i ∧ a i ≤ (P : ℤ)) ∧
        ∀ i : Fin m,
          (values.filter (fun z => decide (z < b i))).length ≤ n + i.val ∧
          n + i.val < (values.filter (fun z => decide (z ≤ b i))).length).card

theorem main :
    ∀ (P t k : ℕ) (hP : 0 < P) (hk : k < t) (a b : Fin (k + 1) → ℤ),
      letI : MeasurableSpace (Fin t → Fin P) := ⊤
      let j : Fin (k + 1) → Fin t := fun i =>
        ⟨t - (k + 1) + i.val, by
          have hi : i.val < k + 1 := i.isLt
          omega⟩
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin t → Fin P))
        {s : Fin t → Fin P | ∀ i : Fin (k + 1),
          ((s (j i)).val : ℤ) + 1 = a i ∧
          ((s (Tuple.sort s (j i))).val : ℤ) + 1 = b i}).toReal =
        (prefixCount P (t - (k + 1)) a b : ℝ) / (P : ℝ) ^ t := by
  sorry

end OMA.S_mo_236434
