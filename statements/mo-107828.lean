import Mathlib

/-!
# Elements whose conjugates are of the same absolute value in cyclotomic fields

Source: https://mathoverflow.net/questions/107828
Credit: @bufoproover

Let k be an odd integer, p a rational prime, and ζ a primitive pth root of
unity in ℂ. Let K = ℚ(ζ) inside ℂ and let σ generate Gal(K/ℚ), so that
σ sends ζ to ζ^g for some primitive root g modulo p. Which z in K have
the same complex modulus as each of their conjugates σ^r(z)? In particular,
which z satisfy |σ^r(z)|² = kp + 1 for every r?

In both questions r runs from 0 through p − 2 inclusive, with σ^0 the
identity. The prime 2 is included, k need not be positive, and z need not
be nonzero or an algebraic integer. The absolute value is the complex
modulus under the inclusion K ⊆ ℂ, not a field norm.

The classification tests equal moduli by rationality of z times its
complex conjugate. For m = kp + 1, it gives an existence criterion and
describes all solutions from any one solution z₀. For odd p the criterion
is that m be positive and that the q-adic valuation of m be even at each
prime q ≠ p whose residue has even multiplicative order modulo p. For
p = 2 the criterion is that m be an integer square. The solutions, when
there are any, are ε z₀ u / star u, with u nonzero in K and ε equal to
1 or −1, where star is complex conjugation.
-/

namespace OMA.S_mo_107828

theorem main : ∀ (k : ℤ) (_hk : Odd k) (p : ℕ) (_hp : Nat.Prime p)
    (ζ : ℂ) (_hζ : IsPrimitiveRoot ζ p),
    let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    ∀ (σ : K ≃ₐ[ℚ] K), Subgroup.zpowers σ = ⊤ →
      let m : ℤ := k * (p : ℤ) + 1
      let modulus (z : K) (r : ℕ) : ℝ := ‖((σ ^ r) z : ℂ)‖
      let fixedSquare (z : K) : Prop :=
        ∀ r : ℕ, r ≤ p - 2 → (modulus z r) ^ (2 : ℕ) = (m : ℝ)
      (∀ z : K, (∀ r : ℕ, r ≤ p - 2 → modulus z 0 = modulus z r) ↔
        ∃ a : ℚ, (z : ℂ) * star (z : ℂ) = (a : ℂ)) ∧
      ((∃ z : K, fixedSquare z) ↔
        (if p = 2 then IsSquare m
         else 0 < m ∧ ∀ q : ℕ, Nat.Prime q → q ≠ p →
           Even (orderOf (q : ZMod p)) → Even (padicValInt q m))) ∧
      (∀ z₀ : K, fixedSquare z₀ → ∀ z : K, fixedSquare z ↔
        ∃ (u : K) (ε : ℤ), u ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
          (z : ℂ) = (ε : ℂ) * (z₀ : ℂ) * (u : ℂ) / star (u : ℂ)) := by
  sorry

end OMA.S_mo_107828
