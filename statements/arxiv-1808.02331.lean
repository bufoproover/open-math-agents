import Mathlib

/-!
# Composites In Semirings of Boolean Groups

Source: https://arxiv.org/abs/1808.02331
Credit: @bufoproover

Conjecture 1. Let G be any finite group, including the trivial group.
The n-th grade of the group semiring ℕ[G] consists of the elements whose
coefficients sum to n. A composite is a nonzero nonunit that can be
written as a product of two nonunits. Each composite element is counted
once, regardless of how many factorizations it has.

For every fixed positive integer K, restrict to integers n ≥ 2 with
at most K prime factors, counted with multiplicity. The fraction of
elements in the n-th grade that are composite tends to zero as the
least prime factor of n tends to infinity.
-/

namespace OMA.S_arxiv_1808_02331

open scoped Topology

def grade (G : Type*) (n : ℕ) : Set (MonoidAlgebra ℕ G) :=
  {x | x.coeff.sum (fun _ a => a) = n}

def compositeGrade (G : Type*) [Group G] (n : ℕ) : Set (MonoidAlgebra ℕ G) :=
  {x | x ∈ grade G n ∧ x ≠ 0 ∧ ¬ IsUnit x ∧ ¬ Irreducible x}

def Claim : Prop :=
    ∀ (G : Type*) [Group G] [Finite G] (K : ℕ), 0 < K →
      Filter.Tendsto
        (fun n : ℕ => ((compositeGrade G n).ncard : ℝ) / ((grade G n).ncard : ℝ))
        (Filter.comap Nat.minFac Filter.atTop ⊓
          Filter.principal {n : ℕ | 2 ≤ n ∧ n.primeFactorsList.length ≤ K})
        (𝓝 (0 : ℝ))


theorem main : Claim := by
  sorry

end OMA.S_arxiv_1808_02331
