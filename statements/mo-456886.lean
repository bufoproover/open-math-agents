import Mathlib

/-!
# Square hidden number problem

Source: https://mathoverflow.net/questions/456886
Credit: @bufoproover

Let `p` be a known prime and `m` an unknown residue modulo `p`. Given the
values `m + x_i^2` for many randomly chosen distinct hidden residues `x_i`,
with `N ≫ log p`, can one deduce `m`? Can one also deduce `m` if the
observations are instead `m + C_i * x_i^2` for known coefficients `C_i`?
The expected answer is yes in both cases.

Here `1 ≤ N ≤ p`, and `i` runs from `0` to `N - 1`. The ordered tuple of
hidden residues is sampled uniformly without replacement. The coefficients
are fixed before sampling and may be any residues modulo `p`, including
zero. Deduction means that `m` is the only residue consistent with the
observations and some ordered tuple of `N` distinct hidden residues. No
running-time bound is imposed.

The convention for `N ≫ log p` is that for every positive error tolerance
`ε` there is a positive constant `K` such that, whenever `N ≥ K * log p`,
the probability that a different residue is also consistent is at most
`ε`, uniformly in `p`, `m`, and the coefficients. The logarithm is natural.
-/

namespace OMA.S_mo_456886

noncomputable def ambiguityProbability {p N : ℕ} (hp : p.Prime)
    (C : Fin N → ZMod p) (m : ZMod p) : ℝ := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let samples := (Finset.univ : Finset (Fin N → ZMod p)).filter
    (fun x => Function.Injective x)
  let ambiguous := samples.filter fun x =>
    ∃ a : ZMod p, a ≠ m ∧
      ∃ z : Fin N → ZMod p, Function.Injective z ∧
        ∀ i, a + C i * z i ^ 2 = m + C i * x i ^ 2
  exact (ambiguous.card : ℝ) / (samples.card : ℝ)

theorem main :
    ∀ ε : ℝ, 0 < ε →
      ∃ K : ℝ, 0 < K ∧
        ∀ (p : ℕ) (hp : p.Prime) (N : ℕ),
          1 ≤ N → N ≤ p → K * Real.log (p : ℝ) ≤ (N : ℝ) →
            ∀ m : ZMod p,
              ambiguityProbability hp (fun _ : Fin N => 1) m ≤ ε ∧
              (∀ C : Fin N → ZMod p, ambiguityProbability hp C m ≤ ε) := by
  sorry

end OMA.S_mo_456886
