import Mathlib

/-!
# Does this follow from a version of the Strong Approximation Theorem?

Source: https://mathoverflow.net/questions/296160
Credit: @bufoproover

Work in the polynomial ring F₂[x], where F₂ is the two-element field and x is
the indeterminate. Write Q(A,B,C,D) for
(A² + AB + B²) + x(C² + CD + D²). Let Λ(x) be the set of ordered quadruples
(A,B,C,D) of polynomials such that Q(A,B,C,D) = (x + 1)^r' for some
nonnegative integer r', and both A - 1 and B are congruent to zero modulo x.

Let h be any irreducible polynomial of degree 4. For arbitrary nonnegative
integers r and l and polynomials a,b,c,d satisfying
Q(a,b,c,d) ≡ (x + 1)^r modulo h^l, there exists (A,B,C,D) in Λ(x) with
A ≡ a, B ≡ b, C ≡ c, and D ≡ d, each modulo h^l.

Congruence modulo a polynomial means that the polynomial divides the
difference. The exponents r, l, and r' may be zero; in particular, l = 0
means congruence modulo 1. The exponent r' of the lift need not equal r.
-/

namespace OMA.S_mo_296160

open Polynomial

abbrev P := Polynomial (ZMod 2)

noncomputable def normForm (A B C D : P) : P :=
  (A ^ 2 + A * B + B ^ 2) + X * (C ^ 2 + C * D + D ^ 2)

def Lambda : Set (P × P × P × P) :=
  fun (A, B, C, D) =>
    (∃ r' : ℕ, normForm A B C D = (X + 1) ^ r') ∧
      ((X : P) ∣ A - 1) ∧ ((X : P) ∣ B)

theorem main :
    ∀ h : P, Irreducible h → h.natDegree = 4 →
      ∀ (r l : ℕ) (a b c d : P),
        (h ^ l ∣ normForm a b c d - (X + 1) ^ r) →
          ∃ A B C D : P,
            (A, B, C, D) ∈ Lambda ∧
              (h ^ l ∣ A - a) ∧ (h ^ l ∣ B - b) ∧
              (h ^ l ∣ C - c) ∧ (h ^ l ∣ D - d) := by
  sorry

end OMA.S_mo_296160
