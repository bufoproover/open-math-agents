import Mathlib

/-!
# Smallest degree of approximating polynomial

Source: https://mathoverflow.net/questions/204138
Credit: @bufoproover

Partition the Boolean cube {0,1}ⁿ into disjoint sets S₀ and S₁. Take
ε ∈ [1/2, 1) and put B = ((1 + ε) / (3ε - 1))².

In the forward direction, let f be a real polynomial in n variables that
vanishes on S₀ and takes values in [1 - ε, 1 + ε] on S₁, with at least two
distinct values on S₁. Find a real univariate polynomial h such that h ∘ f
vanishes on S₀ and takes values in [1, B] on S₁. What degree suffices?
Is it of order (1 + ε) / (B - 1) as ε tends to 1 from below?

In the reverse direction, let f vanish on S₀ and take values in [1, B] on S₁,
without a nonconstancy requirement. Find h such that h ∘ f vanishes on S₀
and takes values in [1 - ε, 1 + ε] on S₁. What degree suffices, and is the
proposed estimate (B - 1) / (1 + ε) = O(1) for 1/2 < ε < 1 correct?

The coordinates are indexed by Fin n for n ∈ ℕ. Vanishing means pointwise
equality to zero, with no separate nonemptiness requirement. A degree bound d
means that h has natural degree at most d, using natural degree zero for the
zero polynomial. The bound is uniform over n, the partition, and f, but h may
depend on the instance. The statement gives the exact sufficient bounds in
both directions, using the first-kind Chebyshev polynomial in the forward direction.
-/

namespace OMA.S_mo_204138

def UniformDegree (input output : Set ℝ) (imageCondition : Set ℝ → Prop)
    (d : ℕ) : Prop :=
  ∀ (n : ℕ) (S₀ S₁ : Set (Fin n → ℝ)),
    S₀ ∪ S₁ = {x : Fin n → ℝ | ∀ i, x i = 0 ∨ x i = 1} →
    Disjoint S₀ S₁ →
    ∀ f : MvPolynomial (Fin n) ℝ,
      let F : (Fin n → ℝ) → ℝ := fun x => MvPolynomial.eval x f
      (∀ x ∈ S₀, F x = 0) →
      Set.MapsTo F S₁ input →
      imageCondition (F '' S₁) →
      ∃ h : Polynomial ℝ,
        h.natDegree ≤ d ∧
        (∀ x ∈ S₀, h.eval (F x) = 0) ∧
        Set.MapsTo (fun x => h.eval (F x)) S₁ output

theorem main :
    ∀ (ε : ℝ), ε ∈ Set.Ico (1 / 2 : ℝ) 1 → ∀ d : ℕ,
      let B : ℝ := ((1 + ε) / (3 * ε - 1)) ^ 2
      let I := Set.Icc (1 - ε) (1 + ε)
      let J := Set.Icc 1 B
      (UniformDegree I J Set.Nontrivial d ↔
        (B + 1) / (B - 1) ≤ (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (1 / ε)) ∧
      (UniformDegree J I (fun _ => True) d ↔
        1 ≤ d ∧ ((B - 1) / (B + 1) ≤ ε ∨ 2 ≤ d)) := by
  sorry

end OMA.S_mo_204138
