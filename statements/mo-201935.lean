import Mathlib

/-!
# A question on Pythagorean triples

Source: https://mathoverflow.net/questions/201935
Credit: @bufoproover

A Pythagorean triple is a triple of positive natural numbers `(a, b, c)`
satisfying `a^2 + b^2 = c^2`. Which such triples have `a * b` a square
residue modulo `c^2`?

Here being a square residue means that some natural number `x`, possibly
zero, satisfies `x^2 ≡ a * b (mod c^2)`. The characterization is that
every prime divisor of `c / gcd(gcd(a, b), c)` is congruent to `1` modulo
`8`. The triple need not be primitive.
-/

namespace OMA.S_mo_201935

def Claim : Prop :=
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ) →
      ((∃ x : ℕ, Nat.ModEq (c ^ 2) (x ^ 2) (a * b)) ↔
        (∀ p : ℕ, Nat.Prime p → p ∣ (c / Nat.gcd (Nat.gcd a b) c) →
          Nat.ModEq 8 p 1))


theorem main : Claim := by
  sorry

end OMA.S_mo_201935
