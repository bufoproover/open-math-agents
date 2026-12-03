import Mathlib

/-!
# power series and roots of unity

Source: https://mathoverflow.net/questions/307081
Credit: @bufoproover

Let `p` be an odd prime and let `X` and `Y` be distinct subsets of the complex
`p`-th roots of unity with `|X| = |Y| = n`. Set
`f(t) = (∑ x ∈ X, x^t) − (∑ y ∈ Y, y^t)`. If the leading term at zero is
`f(t) = a t^k + o(t^k)`, what values of `k` are possible in terms of `p` and `n`?

Use the principal logarithm to define `x^t`, and take `t` to zero through
nonzero complex numbers. Both `n` and `k` are natural numbers. An order `k`
is possible if at least one such pair `X, Y` admits the expansion with a
nonzero complex coefficient `a`. The two subsets may overlap.

The full set of possible orders is expressed by the multiplicities of `1`
in the integer polynomials `∑ j ∈ A, Z^j − ∑ j ∈ B, Z^j`, where `A` and `B`
run over distinct `n`-element subsets of `Fin p`. The label `j` ranges from
`0` to `p − 1` and represents the root `exp(2πi (j − ⌊p/2⌋)/p)`, whose
principal argument lies in `(-π, π)`.
-/

namespace OMA.S_mo_307081

open scoped BigOperators

noncomputable def orderSpectrum (p n : ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin p)).powersetCard n).offDiag.image fun AB =>
    Polynomial.rootMultiplicity 1
      ((∑ j ∈ AB.1, (Polynomial.X : Polynomial ℤ) ^ j.val) -
       (∑ j ∈ AB.2, (Polynomial.X : Polynomial ℤ) ^ j.val))

theorem main :
    ∀ p n k : ℕ, Nat.Prime p → Odd p →
      (k ∈ orderSpectrum p n ↔
        ∃ X Y : Finset ℂ,
          X ⊆ Polynomial.nthRootsFinset p (1 : ℂ) ∧
          Y ⊆ Polynomial.nthRootsFinset p (1 : ℂ) ∧
          X.card = n ∧ Y.card = n ∧ X ≠ Y ∧
          ∃ a : ℂ, a ≠ 0 ∧
            Asymptotics.IsLittleO (nhdsWithin (0 : ℂ) ({0} : Set ℂ)ᶜ)
              (fun t : ℂ =>
                (∑ x ∈ X, Complex.cpow x t) -
                (∑ y ∈ Y, Complex.cpow y t) - a * t ^ k)
              (fun t : ℂ => t ^ k)) := by
  sorry

end OMA.S_mo_307081
