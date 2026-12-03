import Mathlib

/-!
# Relation between two different functionals: $\lVert p^{-\max}_{-\varepsilon}\rVert$ and $\kappa_p^{-1}(1-\varepsilon)$

Source: https://mathoverflow.net/questions/332062
Credit: @bufoproover

Let `p` be a nonnegative, non-increasing real sequence in ℓ¹ with ℓ¹ norm
one. For every tolerance `0 < ε ≤ 1`, the source takes `k ≥ 1` to be the
least index for which the tail starting at `k` has mass at most `ε`.
The source indexes from one, so Lean index `i` represents source index `i + 1`
and the cutoff in Lean is `m = k - 1`. The functional `Φ(ε, p)` is the
2/3-quasinorm after removing the first entry and the entire tail starting
at `m`: sum the 2/3 powers over `1 ≤ i < m` and raise that sum to the
3/2 power. An empty sum is zero, and only one largest entry is removed
if there is a tie.

The K-functional `κ_p(t)` is the infimum of `‖a‖₁ + t ‖b‖₂` over all
real sequences `a ∈ ℓ¹` and `b ∈ ℓ²` with `a + b = p` coordinatewise.
Use the same formula at `t = 0`. For the right inverse at `1 - ε`,
take `Ψ(ε, p)` to be the infimum of all `t ≥ 0` with
`κ_p(t) ≥ 1 - ε`; in particular `Ψ(1, p) = 0`.

The question asks for a direct proof of the two-sided comparison
`x^α Φ(c x, p) ≤ Ψ(c x, p) ≤ x^β Φ(C x, p)`. The constants `c, C`
are positive and the exponents `α, β` are real, all independent of `p`
and `x`. Interpret `‖p‖₂ ≪ 1` as `‖p‖₂ < δ` for a universal positive
threshold `δ`, which may be chosen at most `1/2`, the scale suggested
in the source. The bounds must hold for every such `p` and every real
`x` for which both `c x` and `C x` belong to `(0, 1]`.
-/

namespace OMA.S_mo_332062

open scoped BigOperators ENNReal

abbrev Seq (q : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) q

def asL2 (p : Seq 1) : Seq 2 :=
  ⟨fun i => p i, by
    have hp : Memℓp (fun i : ℕ => p i) 1 := p.property
    exact hp.of_exponent_ge (by norm_num : (1 : ℝ≥0∞) ≤ 2)⟩

noncomputable def Phi (ε : ℝ) (p : Seq 1) : ℝ :=
  let m : ℕ := sInf {j : ℕ | (∑' i : ℕ, p (j + i)) ≤ ε}
  Real.rpow (∑ i ∈ Finset.Ico 1 m, Real.rpow (p i) (2 / 3)) (3 / 2)

noncomputable def kappa (p : Seq 1) (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (a : Seq 1) (b : Seq 2),
    (∀ i : ℕ, a i + b i = p i) ∧ r = ‖a‖ + t * ‖b‖}

noncomputable def Psi (ε : ℝ) (p : Seq 1) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ 1 - ε ≤ kappa p t}

theorem main :
    ∃ (δ c C α β : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ (p : Seq 1), (∀ i : ℕ, 0 ≤ p i) →
        Antitone (fun i : ℕ => p i) → ‖p‖ = 1 → ‖asL2 p‖ < δ →
        ∀ x : ℝ, c * x ∈ Set.Ioc 0 1 → C * x ∈ Set.Ioc 0 1 →
          Real.rpow x α * Phi (c * x) p ≤ Psi (c * x) p ∧
            Psi (c * x) p ≤ Real.rpow x β * Phi (C * x) p := by
  sorry

end OMA.S_mo_332062
