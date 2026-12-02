import Mathlib

/-!
# A392603: Numbers k such that A380459(A276086(k)) has no divisors of the form p^p, for any prime p.

Source: https://oeis.org/A392603
Credit: @bufoproover

For every term `a(n)` of A392603, the conjecture is that `A267263(a(n))`
and, equivalently, `A276150(a(n))` are at most 4. The sequence lists the
qualifying nonnegative integers `k` in increasing order, starting at index 1.
The statement below ranges over the values `k`, not their indices. ([oeis.org](https://oeis.org/A392603))

Primorial digit positions are numbered from 0, with successive prime radices
2, 3, 5, and so on. The place value at each position is the product of all
earlier radices, with empty product 1. The digit is the natural-number
quotient by that place value, reduced modulo the radix. A267263 counts the
nonzero digits, A276150 sums the digits, and A276086 uses the digits as
exponents of their respective prime radices. For input `k`, positions 0
through `k` suffice for these finite sums and products; later digits are zero. ([oeis.org](https://oeis.org/A267263))

A value `k` qualifies exactly when `m = A276086(k)` is squarefree and the
Leibniz summands `m / p`, one for each prime factor `p` of `m`, add without
carries in primorial base. This means that at every position the sum of
the digits of these quotients is strictly smaller than the radix there.
The empty sum for `m = 1` is included. ([oeis.org](https://oeis.org/A392603))
-/

namespace OMA.S_oeis_a392603

open Nat

noncomputable def radix (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

noncomputable def primorialDigit (k i : ℕ) : ℕ :=
  (k / primorial (radix i - 1)) % radix i

noncomputable def A276086 (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).prod (fun i => radix i ^ primorialDigit k i)

noncomputable def A267263 (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter (fun i => primorialDigit k i ≠ 0)).card

noncomputable def A276150 (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sum (primorialDigit k)

def CarryFree (m : ℕ) : Prop :=
  ∀ i : ℕ, m.primeFactors.sum (fun p => primorialDigit (m / p) i) < radix i

theorem main :
    ∀ k : ℕ,
      let m := A276086 k
      Squarefree m → CarryFree m → A267263 k ≤ 4 ∧ A276150 k ≤ 4 := by
  sorry

end OMA.S_oeis_a392603
