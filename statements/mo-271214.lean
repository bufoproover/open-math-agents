import Mathlib

/-!
# Cardinality of compact doubling metric spaces with fast growing covering numbers

Source: https://mathoverflow.net/questions/271214
Credit: @bufoproover

Does the covering-number criterion for continuum cardinality extend from
compact doubling ultrametric spaces to arbitrary compact doubling metric
spaces?

Let X be a compact metric space. Let K be the least natural number such that
for every x in X and every real r > 0, the open ball of radius r about x can
be covered by at most K open balls of radius r / 2, with centers anywhere in
X. Require K ≥ 2, so the doubling exponent s = log₂ K is positive.

For each real ε > 0, let N_ε(X) be the minimum number of open balls of radius ε,
centered in X, needed to cover X. The hypothesis N_ε(X) ∈ Ω(ε^(-s)) as ε tends
to zero means that there are real constants c > 0 and δ > 0 such that for every
0 < ε < δ, every finite set of centers whose open ε-balls cover X has at
least c * ε^(-s) elements. The asserted conclusion is that X has cardinality
equal to the continuum.
-/

namespace OMA.S_mo_271214

open Set

variable (X : Type*) [MetricSpace X]

theorem main :
    IsCompact (Set.univ : Set X) →
    ∀ K : ℕ, 2 ≤ K →
      IsLeast {L : ℕ | ∀ (x : X) (r : ℝ), 0 < r →
        ∃ C : Finset X, C.card ≤ L ∧
          Metric.ball x r ⊆ (⋃ y ∈ C, Metric.ball y (r / 2))} K →
      (∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
        ∀ ε : ℝ, 0 < ε → ε < δ →
          ∀ C : Finset X, (Set.univ : Set X) ⊆ (⋃ y ∈ C, Metric.ball y ε) →
            c * Real.rpow ε (-(Real.logb 2 (K : ℝ))) ≤ (C.card : ℝ)) →
      Cardinal.mk X = Cardinal.continuum := by
  sorry

end OMA.S_mo_271214
