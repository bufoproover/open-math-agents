import Mathlib

/-!
# Erdős–Turán inequality for complex numbers

Source: https://mathoverflow.net/questions/414387
Credit: @bufoproover

For each size N, consider the points i cₙ ± γₙ for 0 ≤ n ≤ N, with
c₀ = γ₀ = 0 and cₙ, γₙ > 0 for 1 ≤ n ≤ N. The heights and angles may
depend on N. Count the origin once and both signs for each positive index.

Suppose that the Fourier sum 1 + 2 ∑_{n=1}^N exp(−cₙ m) cos(γₙ m)
is O(exp(−m)) for integer frequencies 1 ≤ m < M(N), with a single bound
constant independent of N and m. The natural-number cutoff M(N) is
comparable to N: for all sufficiently large N it lies between two fixed
positive multiples of N.

Must the real parts be uniformly distributed? As in the source count of
2N + 1 points, the angles are the indexed list consisting of 0 and both
signs of each γₙ, counted with multiplicity. Reduce them modulo 2π to
[0, 2π). Uniform distribution means that for every half-open interval
[a, b) with 0 ≤ a ≤ b ≤ 2π, the proportion of the list in that interval
tends to (b − a)/(2π) as N tends to infinity.
-/

namespace OMA.S_mo_414387

open scoped BigOperators

noncomputable def intervalCount {N : ℕ} (γ : Fin (N + 1) → ℝ) (a b : ℝ) : ℕ := by
  classical
  exact
    (Finset.univ.filter fun j : Fin (N + 1) ⊕ Fin N =>
      toIcoMod (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) 0
        (Sum.elim γ (fun n : Fin N => -(γ n.succ)) j) ∈ Set.Ico a b).card

theorem main :
    ∀ (c γ : (N : ℕ) → Fin (N + 1) → ℝ) (M : ℕ → ℕ),
      (∀ N : ℕ, c N 0 = 0 ∧ γ N 0 = 0) →
      (∀ (N : ℕ) (n : Fin N), 0 < c N n.succ ∧ 0 < γ N n.succ) →
      (∃ L U : ℝ, 0 < L ∧ 0 < U ∧
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          L * (N : ℝ) ≤ (M N : ℝ) ∧ (M N : ℝ) ≤ U * (N : ℝ)) →
      (∃ C : ℝ, 0 < C ∧
        ∀ N : ℕ, 1 ≤ N → ∀ m : ℕ, 1 ≤ m → m < M N →
          |1 + 2 * (∑ n : Fin N,
            Real.exp (-(c N n.succ * (m : ℝ))) *
              Real.cos (γ N n.succ * (m : ℝ)))| ≤ C * Real.exp (-(m : ℝ))) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
        Filter.Tendsto
          (fun N : ℕ => (intervalCount (γ N) a b : ℝ) / (2 * (N : ℝ) + 1))
          Filter.atTop (nhds ((b - a) / (2 * Real.pi))) := by
  sorry

end OMA.S_mo_414387
