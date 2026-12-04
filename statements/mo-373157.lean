import Mathlib

/-!
# A question related to Young symmetrizers

Source: https://mathoverflow.net/questions/373157
Credit: @bufoproover

Let T be any filling of the Young diagram of a partition λ of n by the labels
1 through n, each used exactly once, with no increasing condition. Let R(T)
consist of the permutations preserving each row as a set, and C(T) of those
preserving each column as a set. In the integral group algebra of Sₙ, let P(T)
be the sum over R(T), and let N(T) be the sum over C(T) weighted by permutation
sign. The usual Young symmetrizer is P(T)N(T) or N(T)P(T), depending on convention.

The source asks for useful formulas or representations of P(T)N(T)P(T), and
in particular for a reasonable way to tell whether the coefficient of any
given permutation g is positive, negative, or zero. It notes that this
coefficient depends only on the double coset R(T)gR(T).

Here n is the number of cells of the diagram, a label a in `Fin n` represents
a.val + 1, and row and column indices start at zero. Put
Aᵢⱼ = |row i ∩ g(row j)| for the nonempty rows i and j. The formula below
states that the coefficient of g is the product of all Aᵢⱼ! times the
coefficient of the monomial with exponents Aᵢⱼ in the product, over the
nonempty columns, of the determinants of the leading square submatrices of
(xᵢⱼ) of the corresponding column heights. Empty products are 1. Since the
factorial product is positive, extracting this one polynomial coefficient
determines the sign. In the successive multiplications one may discard
monomials with any exponent exceeding its target in A. No running-time
bound is asserted.
-/

namespace OMA.S_mo_373157

open scoped BigOperators

abbrev Tableau (μ : YoungDiagram) :=
  {c : ℕ × ℕ // c ∈ μ} ≃ Fin μ.card

noncomputable def rowSum {μ : YoungDiagram} (T : Tableau μ) :
    MonoidAlgebra ℤ (Equiv.Perm (Fin μ.card)) := by
  classical
  exact ∑ p : Equiv.Perm (Fin μ.card),
    if ∀ a : Fin μ.card, (T.symm (p a)).val.1 = (T.symm a).val.1 then
      MonoidAlgebra.single p 1
    else 0

noncomputable def signedColumnSum {μ : YoungDiagram} (T : Tableau μ) :
    MonoidAlgebra ℤ (Equiv.Perm (Fin μ.card)) := by
  classical
  exact ∑ q : Equiv.Perm (Fin μ.card),
    if ∀ a : Fin μ.card, (T.symm (q a)).val.2 = (T.symm a).val.2 then
      MonoidAlgebra.single q (Equiv.Perm.sign q : ℤ)
    else 0

def overlap {μ : YoungDiagram} (T : Tableau μ) (g : Equiv.Perm (Fin μ.card))
    (i j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin μ.card)).filter fun a =>
    (T.symm (g a)).val.1 = i ∧ (T.symm a).val.1 = j).card

noncomputable def overlapExponents {μ : YoungDiagram} (T : Tableau μ)
    (g : Equiv.Perm (Fin μ.card)) : (ℕ × ℕ) →₀ ℕ :=
  ∑ i ∈ Finset.range (μ.colLen 0), ∑ j ∈ Finset.range (μ.colLen 0),
    Finsupp.single (i, j) (overlap T g i j)

noncomputable def columnDetProduct (μ : YoungDiagram) :
    MvPolynomial (ℕ × ℕ) ℤ :=
  ∏ k ∈ Finset.range (μ.rowLen 0),
    Matrix.det (Matrix.of fun (i j : Fin (μ.colLen k)) =>
      (MvPolynomial.X (i.val, j.val) : MvPolynomial (ℕ × ℕ) ℤ))

theorem main :
    ∀ (μ : YoungDiagram) (T : Tableau μ) (g : Equiv.Perm (Fin μ.card)),
      (rowSum T * signedColumnSum T * rowSum T).coeff g =
        (∏ i ∈ Finset.range (μ.colLen 0), ∏ j ∈ Finset.range (μ.colLen 0),
          (Nat.factorial (overlap T g i j) : ℤ)) *
          MvPolynomial.coeff (overlapExponents T g) (columnDetProduct μ) := by
  sorry

end OMA.S_mo_373157
