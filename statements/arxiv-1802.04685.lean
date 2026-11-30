import Mathlib

/-!
# The two-dimensional Centralizer Conjecture

Source: https://arxiv.org/abs/1802.04685
Credit: @bufoproover

Let D be an integral domain of characteristic zero, and let A, B, and w
belong to D[x,y]. If the Jacobian determinant of A and B is invertible in
D[x,y] and the Jacobian determinant of A and w is zero, then w belongs to
D[A]. This means that there exists a univariate polynomial f over D whose
evaluation at A is w.

The variables x and y are indexed by 0 and 1 in Fin 2, respectively. The
Jacobian determinant of P and Q is `P_x * Q_y - P_y * Q_x`, where the
subscripts denote formal partial derivatives.
-/

namespace OMA.S_arxiv_1802_04685

noncomputable def jacobianDet {D : Type*} [CommRing D]
    (P Q : MvPolynomial (Fin 2) D) : MvPolynomial (Fin 2) D :=
  MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
    MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q

def Claim : Prop := ∀ (D : Type*) [CommRing D] [IsDomain D] [CharZero D]
    (A B w : MvPolynomial (Fin 2) D),
    IsUnit (jacobianDet A B) → jacobianDet A w = 0 →
    ∃ f : Polynomial D, Polynomial.aeval A f = w

theorem main : Claim := by
  sorry

end OMA.S_arxiv_1802_04685
