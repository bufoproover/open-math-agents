import Mathlib

/-!
# A closed point in the closure of any point in the closure of any point of an irreducible scheme

Source: https://mathoverflow.net/questions/328311
Credit: @bufoproover

Given any nonnegative integer n, including zero, can an irreducible scheme X
have the following property: every point of codimension at most n has a
closed point in its closure, but some point of codimension exactly n + 1
has no closed point in its closure? The statement asserts that this is
possible for every n.

Irreducibility refers to the underlying topological space and includes
nonemptiness. The codimension of a point x is the supremum of the lengths
of strictly increasing chains of irreducible closed subsets starting at
the closure of {x}, with length counted by the number of strict inclusions.
This is the coheight in Mathlib's specialization order, in which y ≤ x
means that y belongs to the closure of {x}. Unbounded chain lengths give
infinite codimension, which is excluded by every finite bound n. The
generic point is the unique point of codimension zero.

All closures are taken in X, and a point is closed if its singleton is
closed in X.
-/

namespace OMA.S_mo_328311

open AlgebraicGeometry

theorem main :
    ∀ n : ℕ, ∃ X : Scheme, IrreducibleSpace X ∧
      (∀ x : X, Order.coheight (Specialization.toEquiv x) ≤ (n : ENat) →
        ∃ z : X, z ∈ closure ({x} : Set X) ∧ IsClosed ({z} : Set X)) ∧
      (∃ x : X, Order.coheight (Specialization.toEquiv x) = ((n + 1 : ℕ) : ENat) ∧
        ¬ (∃ z : X, z ∈ closure ({x} : Set X) ∧ IsClosed ({z} : Set X))) := by
  sorry

end OMA.S_mo_328311
