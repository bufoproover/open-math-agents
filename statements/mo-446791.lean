import Mathlib

/-!
# Trapezoid-free subsets of the plane obtained by deleting lines

Source: https://mathoverflow.net/questions/446791
Credit: @bufoproover

Question 1. Let n be a positive integer and let A, B, C be arbitrary subsets
of the cyclic group ℤ/nℤ, with all sums taken modulo n. For every a' ∈ A,
b' ∈ B, and c' ∈ C, assume that each of the following intersections has
at most one element:

* (A + b') ∩ (B + a') ∩ (−C)
* (A + c') ∩ (−B) ∩ (C + a')
* (−A) ∩ (B + c') ∩ (C + b')

Here adding an element to a set translates the set, and negating a set
negates each of its elements. Each intersection is counted by the
corresponding system of two equations on an ordered triple (a, b, c) in
A × B × C, obtained by substituting the two indicated primed entries into
a + b + c = 0, one at a time.

How many ordered triples (a, b, c) in A × B × C satisfy a + b + c = 0,
counting each triple once? The source asks whether there is a linear
upper bound, or even the sharp upper bound n. This statement gives the
proposed bound n, which is attained by A = {0} and B = C = ℤ/nℤ.
-/

namespace OMA.S_mo_446791

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (A B C : Finset (ZMod n)),
      let T := A.product (B.product C)
      (∀ a' ∈ A, ∀ b' ∈ B, ∀ c' ∈ C,
        (T.filter (fun x =>
          a' + x.2.1 + x.2.2 = 0 ∧ x.1 + b' + x.2.2 = 0)).card ≤ 1 ∧
        (T.filter (fun x =>
          a' + x.2.1 + x.2.2 = 0 ∧ x.1 + x.2.1 + c' = 0)).card ≤ 1 ∧
        (T.filter (fun x =>
          x.1 + b' + x.2.2 = 0 ∧ x.1 + x.2.1 + c' = 0)).card ≤ 1) →
      (T.filter (fun x => x.1 + x.2.1 + x.2.2 = 0)).card ≤ n := by
  sorry

end OMA.S_mo_446791
