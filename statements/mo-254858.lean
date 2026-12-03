import Mathlib

/-!
# Does every non-type-I factor's projection lattice admit a dense embedding of the standard continuum-collapsing poset?

Source: https://mathoverflow.net/questions/254858
Credit: @bufoproover

Let R be a non-type-I von Neumann factor acting on a separable complex Hilbert
space. A factor is a nonzero von Neumann algebra whose center consists of the
scalar multiples of the identity. A factor is of type I if it contains a
minimal nonzero projection.

Let P(R) be the complete lattice of self-adjoint idempotents in R, ordered by
p ≤ q if and only if the range of p is contained in the range of q.
Let P⁺(R) be P(R) with the zero projection removed, with the inherited order.

Let C be the standard forcing poset for collapsing the continuum to ω.
Its elements are sequences of any finite length n, indexed by 0 through n − 1,
including the empty sequence. Their entries are ordinals strictly below the
initial ordinal of the cardinal 2^ℵ₀. The order is reverse inclusion of the
sequences as functions: s ≤ t if and only if t is a prefix of s.

Must there exist an order embedding φ from C into P⁺(R) with order-dense
range in the forcing sense? That is, φ must preserve and reflect the order,
and for every p in P⁺(R) there must be an s in C with φ(s) ≤ p.
-/

namespace OMA.S_mo_254858

abbrev CollapseCondition :=
  List {a : Ordinal.{0} // a < Cardinal.ord Cardinal.continuum}

def collapseOrder : LE CollapseCondition where
  le s t := List.IsPrefix t s

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev NonzeroProjection (R : VonNeumannAlgebra H) :=
  {p : H →L[ℂ] H // p ∈ R.toStarSubalgebra ∧ IsStarProjection p ∧ p ≠ 0}

def projectionOrder (R : VonNeumannAlgebra H) : LE (NonzeroProjection R) where
  le p q := p.val.toLinearMap.range ≤ q.val.toLinearMap.range

def IsTypeI (R : VonNeumannAlgebra H) : Prop :=
  letI : LE (NonzeroProjection R) := projectionOrder R
  ∃ p : NonzeroProjection R, ∀ q : NonzeroProjection R, q ≤ p → q = p

theorem main :
    ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K] [Nontrivial K] [TopologicalSpace.SeparableSpace K]
      (R : VonNeumannAlgebra K),
      Algebra.IsCentral ℂ ↥(R.toStarSubalgebra.toSubalgebra) →
      ¬ IsTypeI R →
      letI : LE CollapseCondition := collapseOrder
      letI : LE (NonzeroProjection R) := projectionOrder R
      ∃ φ : CollapseCondition ↪o NonzeroProjection R,
        ∀ p : NonzeroProjection R, ∃ s : CollapseCondition, φ s ≤ p := by
  sorry

end OMA.S_mo_254858
