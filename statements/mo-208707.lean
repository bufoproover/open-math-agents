import Mathlib

/-!
# Hamming weight probability of projections

Source: https://mathoverflow.net/questions/208707
Credit: @bufoproover

Fix real numbers `s, t ∈ (0, 1)` and `c > 1`. For each natural number `n`,
draw `⌊2^(n^t)⌋` independent uniform binary vectors of length `2^n`, each
with Hamming weight `⌊2^(n − n^s)⌋`. Repeated vectors are allowed. Each
vector is represented by the subset of coordinates on which it is one,
so the draw is uniform over subsets of the prescribed cardinality.

Project each vector onto its first `⌊2^(n/c)⌋` coordinates. Indices start
at zero, and projected Hamming weight counts the members of the support
in that initial segment. All three floors are natural-number floors.
The question is whether the probability that at least one projected
weight is strictly less than `2^(n/(c*d))` for some real `d > 1` is close
to one or close to zero. The threshold is not rounded. The existential
quantifier over `d` is inside the event, so `d` is not fixed before
taking the limit. The statement below gives the answer that this
probability tends to one as `n` tends to infinity.
-/

namespace OMA.S_mo_208707

noncomputable def projectionProbability (s t c : ℝ) (n : ℕ) : ℝ := by
  classical
  let N : ℕ := 2 ^ n
  let m := Nat.floor (Real.rpow 2 (Real.rpow (n : ℝ) t))
  let k := Nat.floor (Real.rpow 2 ((n : ℝ) - Real.rpow (n : ℝ) s))
  let p := Nat.floor (Real.rpow 2 ((n : ℝ) / c))
  let samples : Finset (Fin m → {a : Finset (Fin N) // a.card = k}) :=
    Finset.univ
  let successes := samples.filter fun v =>
    ∃ i : Fin m, ∃ d : ℝ, 1 < d ∧
      (((v i).val.filter fun j => j.val < p).card : ℝ) <
        Real.rpow 2 ((n : ℝ) / (c * d))
  exact (successes.dens : ℝ)

theorem main :
    ∀ s t c : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 → 1 < c →
      Filter.Tendsto (projectionProbability s t c) Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_mo_208707
