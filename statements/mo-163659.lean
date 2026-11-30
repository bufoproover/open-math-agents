import Mathlib

/-!
# Characterization(?) of coersive(?) elements in the special linear group

Source: https://mathoverflow.net/questions/163659
Credit: @bufoproover

Choose any matrix norm ‖·‖, for example the Frobenius norm
‖A‖ = √(tr (A Aᵀ)). For a real threshold x, let Sₓ consist of the
special linear matrices A for which both ‖A‖ < x and ‖A⁻¹‖ < x.
Can membership in Sₓ be characterized another way? Separately, for a
fixed real constant C, can the matrices satisfying ‖A⁻¹‖ ≤ C ‖A‖
be characterized without using Sₓ?

Rows and columns are indexed by `Fin n` for `n : ℕ`, with the usual
empty-matrix convention at n = 0. The norm is on real matrices and
is represented by a seminorm that vanishes only at zero. Integer
matrices are included by viewing their entries as real numbers.
The norm is fixed in both tests, and C is fixed before varying A;
there is no assertion that one C works for every A.

The alternate tests use the adjugate, computed from A as the transpose
of its signed cofactor matrix, in place of computing a matrix inverse.
Each test must agree with its original inequality or pair of inequalities
for every A of determinant one.
-/

namespace OMA.S_mo_163659

def Claim : Prop :=
    ∀ (n : ℕ) (N : Seminorm ℝ (Matrix (Fin n) (Fin n) ℝ)),
      (∀ M, N M = 0 → M = 0) →
      (∀ (x : ℝ) (A : Matrix.SpecialLinearGroup (Fin n) ℝ),
        (N ↑A < x ∧ N ↑(A⁻¹) < x) ↔
          (N ↑A < x ∧ N (Matrix.adjugate ↑A) < x)) ∧
      (∀ (C : ℝ) (A : Matrix.SpecialLinearGroup (Fin n) ℝ),
        N ↑(A⁻¹) ≤ C * N ↑A ↔ N (Matrix.adjugate ↑A) ≤ C * N ↑A)


theorem main : Claim := by
  sorry

end OMA.S_mo_163659
