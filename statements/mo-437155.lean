import Mathlib

/-!
# Is the cover of m and n contained in a lattice in ℚ²?

Source: https://mathoverflow.net/questions/437155
Credit: @bufoproover

For integers m and n strictly greater than 1, the cover of m and n is the
set A of pairs (x, y) of nonnegative rational numbers such that mn + 1
divides m^x + n^y. The powers are real powers, and divisibility means
that the sum equals mn + 1 times an integer.

Does there exist a vector u in ℚ² and a basis (v, w) of ℚ² over ℚ such
that A is contained in the lattice B = {u + i v + j w | i, j ∈ ℤ}?
The shift and basis are chosen once for each m and n and must work for
every pair in A. Both the coordinates and the basis are indexed by
Fin 2, with x and v at index 0 and y and w at index 1. The integer
coefficients i and j are cast to ℚ for scalar multiplication.
-/

namespace OMA.S_mo_437155

def cover (m n : ℤ) : Set (Fin 2 → ℚ) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧
    ∃ k : ℤ,
      Real.rpow (m : ℝ) (p 0 : ℝ) + Real.rpow (n : ℝ) (p 1 : ℝ) =
        ((m * n + 1 : ℤ) : ℝ) * (k : ℝ)}

def affineLattice (u : Fin 2 → ℚ) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)) :
    Set (Fin 2 → ℚ) :=
  {p | ∃ i j : ℤ, p = u + (i : ℚ) • b 0 + (j : ℚ) • b 1}

theorem main :
    ∀ m n : ℤ, 1 < m → 1 < n →
      ∃ (u : Fin 2 → ℚ) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)),
        cover m n ⊆ affineLattice u b := by
  sorry

end OMA.S_mo_437155
