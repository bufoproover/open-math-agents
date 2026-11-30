import Mathlib

/-!
# Fact similar to Ostrowski numeration for reals

Source: https://mathoverflow.net/questions/181963
Credit: @bufoproover

Let α be an irrational real number with regular continued fraction expansion
[a₀; a₁, a₂, …], where a₀ is the integer part of α. Index convergents from
zero: pₙ/qₙ is [a₀; a₁, …, aₙ] in lowest terms with qₙ positive. Put
θₙ = qₙα − pₙ. The source notes that θₙ has sign (−1)ⁿ and that
|θₙ| > |θₙ₊₁|.

The source claims that for every real β in the open interval (−α, −α + 1)
there is exactly one integer sequence d indexed by the natural numbers
starting at zero such that:
* 0 ≤ d₀ < a₀;
* for every i > 0, 0 ≤ dᵢ ≤ aᵢ₊₁;
* for every i > 0, if dᵢ = aᵢ₊₁ then dᵢ₋₁ = 0;
* d₂ᵢ ≠ aᵢ₊₁ for infinitely many natural numbers i, with aᵢ₊₁ as written;
* the real series with terms dᵢθᵢ, starting at i = 0, converges to β.

Mathlib stores a₀ as the head and aₙ₊₁ as the partial denominator at
index n. The default zero for an absent partial denominator is never
used for irrational α. Uniqueness is equality of the entire sequence.

The claim is formalized as written. It is false: for α = √2 − 1 and
β = 0, the interval condition holds but a₀ = 0, so no first digit is
possible.
-/

namespace OMA.S_mo_181963

noncomputable def partialQuotient (α : ℝ) : ℕ → ℝ
  | 0 => (GenContFract.of α).h
  | Nat.succ n => ((GenContFract.of α).partDens.get? n).getD 0

noncomputable def theta (α : ℝ) (n : ℕ) : ℝ :=
  (GenContFract.of α).dens n * α - (GenContFract.of α).nums n

def Claim : Prop :=
    ∀ α : ℝ, Irrational α →
      ∀ β ∈ Set.Ioo (-α) (-α + 1),
        ∃! d : ℕ → ℤ,
          let terms : ℕ → ℝ := fun i => (d i : ℝ) * theta α i
          (0 ≤ d 0 ∧ (d 0 : ℝ) < partialQuotient α 0) ∧
          (∀ i : ℕ, 0 < i → 0 ≤ d i ∧ (d i : ℝ) ≤ partialQuotient α (i + 1)) ∧
          (∀ i : ℕ, 0 < i → (d i : ℝ) = partialQuotient α (i + 1) → d (i - 1) = 0) ∧
          Set.Infinite {i : ℕ | (d (2 * i) : ℝ) ≠ partialQuotient α (i + 1)} ∧
          Summable terms ∧ β = (∑' i, terms i)


theorem main : Claim := by
  sorry

end OMA.S_mo_181963
