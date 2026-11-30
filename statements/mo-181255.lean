import Mathlib

/-!
# Dimension of the sum of images of transpose

Source: https://mathoverflow.net/questions/181255
Credit: @bufoproover

Let `K` be a finite field of cardinality `q`. Index the rows and columns of
the square matrices by `Fin n`, using zero-based indices. For an arbitrary
set `E` of allowed row-column positions, let `W` be the span of the matrix
units at those positions, and let `Wᵗ` be the space of their transposes.

For matrices `A` and `B` acting on column vectors, define `rank(A,B)` as the
dimension of the sum of their images. Define `f(W)` by summing
`1 / q ^ rank(A,B)` in the rationals over all ordered pairs from `W`,
including pairs with `A = B`.

The question is to characterize the supports for which `f(W) ≥ f(Wᵗ)`.
The support criterion compares two sums: for each subset `S` of rows, count
its neighboring columns `N(S)` using the allowed positions and add
`(q - 1) ^ |S| / q ^ (2 * |N(S)|)`. Include every subset, including the
empty subset and the full row set. Compute the second sum with rows and
columns interchanged. The inequality holds exactly when the first sum is
at least the second.
-/

namespace OMA.S_mo_181255

open scoped BigOperators

def supportSpace {n : ℕ} (K : Type*) [Field K]
    (E : Finset (Fin n × Fin n)) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  Submodule.span K
    ((fun ij : Fin n × Fin n => Matrix.single ij.1 ij.2 (1 : K)) ''
      (E : Set (Fin n × Fin n)))

noncomputable def pairRank {n : ℕ} {K : Type*} [Field K]
    (A B : Matrix (Fin n) (Fin n) K) : ℕ :=
  let S : Submodule K (Fin n → K) :=
    (Matrix.mulVecLin A).range ⊔ (Matrix.mulVecLin B).range
  Module.finrank K ↥S

noncomputable def f {n : ℕ} {K : Type*} [Field K] [Fintype K]
    (W : Submodule K (Matrix (Fin n) (Fin n) K)) : ℚ := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  exact ∑ A : W, ∑ B : W, 1 / (Fintype.card K : ℚ) ^ pairRank A.val B.val

def transposeSupport {n : ℕ} (E : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  E.image Prod.swap

def neighbors {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun j => ∃ i ∈ S, (i, j) ∈ E

def neighborhoodSum {n : ℕ} (q : ℕ) (E : Finset (Fin n × Fin n)) : ℚ :=
  (Finset.univ : Finset (Fin n)).powerset.sum fun S =>
    ((q : ℚ) - 1) ^ S.card / (q : ℚ) ^ (2 * (neighbors E S).card)

def Claim : Prop :=
    ∀ (n : ℕ) (K : Type*) [Field K] [Fintype K] (E : Finset (Fin n × Fin n)),
      f (supportSpace K E) ≥ f (supportSpace K (transposeSupport E)) ↔
        neighborhoodSum (Fintype.card K) E ≥
          neighborhoodSum (Fintype.card K) (transposeSupport E)


theorem main : Claim := by
  sorry

end OMA.S_mo_181255
