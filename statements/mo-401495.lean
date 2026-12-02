import Mathlib

/-!
# Dimension of the cartesian product of a poset and a chain

Source: https://mathoverflow.net/questions/401495
Credit: @bufoproover

Let P be a finite poset, and for each natural number n let the n-element
chain be `Fin n`, ordered as 0, …, n − 1. If m and n are natural numbers
with 1 < m < n, is the dimension of P × Fin m equal to the dimension of
P × Fin n? The statement asserts that they are equal.

All products have the coordinatewise order. The dimension of a finite poset
Q is the least natural number d for which Q admits an order embedding into a
product of d totally ordered sets, indexed by `Fin d`. An order embedding
preserves and reflects the order. The product with zero factors is a
singleton. No nonemptiness assumption is imposed on P.
-/

namespace OMA.S_mo_401495

noncomputable def orderDimension.{u} (Q : Type u) [PartialOrder Q] [Finite Q] : ℕ :=
  sInf {d : ℕ |
    ∃ (C : Fin d → Type u) (hC : ∀ i, LinearOrder (C i)),
      letI : ∀ i, LinearOrder (C i) := hC
      Nonempty (Q ↪o ((i : Fin d) → C i))}

theorem main :
    ∀ (P : Type*) [PartialOrder P] [Finite P] (m n : ℕ),
      1 < m → m < n → orderDimension (P × Fin m) = orderDimension (P × Fin n) := by
  sorry

end OMA.S_mo_401495
