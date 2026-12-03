import Mathlib

/-!
# A question on infinite arithmetic progressions

Source: https://mathoverflow.net/questions/403416
Credit: @bufoproover

The question is motivated by asking whether the positive integers accepted in
binary by a finite automaton contain an infinite arithmetic progression.

Let `B` be a finite set of natural numbers and `T` a finite set of pairs
`(mⱼ, aⱼ)`, indexed from `1` through `t`, with `mⱼ > 0` and `aⱼ ∈ ℕ`.
Under the additional constraint in Edit1, each `mⱼ` is a power of `2` and
`aⱼ < mⱼ`. Natural numbers include zero, so the exponent may be zero.
Either finite set may be empty.

Start with `S₀ = B`. For each `i ∈ ℕ`, form `Sᵢ₊₁` by retaining `Sᵢ` and
adjoining `n * mⱼ + aⱼ` for every `n ∈ Sᵢ` and every pair in `T`.
Let `S` be the union of all stages, including stage zero.

Given `B` and `T`, can one decide whether `S` contains an infinite arithmetic
progression? Such a progression has first term `b ∈ ℕ` and common difference
`d > 0`, with `b + n * d ∈ S` for every `n ∈ ℕ`, starting at zero.
The affirmative answer asserts a single total computable Boolean decision
procedure. Its inputs are lists enumerating the two finite sets; order and
repetition do not affect the answer on valid inputs.
-/

namespace OMA.S_mo_403416

def stage (B : Finset ℕ) (T : Finset (ℕ × ℕ)) : ℕ → Set ℕ
  | 0 => (B : Set ℕ)
  | i + 1 =>
      stage B T i ∪ {s | ∃ n ∈ stage B T i, ∃ p ∈ T, s = n * p.1 + p.2}

def orbit (B : Finset ℕ) (T : Finset (ℕ × ℕ)) : Set ℕ :=
  ⋃ i : ℕ, stage B T i

theorem main :
    ∃ decideAP : List ℕ → List (ℕ × ℕ) → Bool,
      Computable₂ decideAP ∧
        ∀ (bs : List ℕ) (ts : List (ℕ × ℕ)),
          (∀ p ∈ ts.toFinset, 0 < p.1 ∧ (∃ k : ℕ, p.1 = 2 ^ k) ∧ p.2 < p.1) →
          (decideAP bs ts = true ↔
            ∃ b d : ℕ, 0 < d ∧ ∀ n : ℕ, b + n * d ∈ orbit bs.toFinset ts.toFinset) := by
  sorry

end OMA.S_mo_403416
