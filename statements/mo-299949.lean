import Mathlib

/-!
# Diagonal elements of Hermitian matrices with given eigenvalues

Source: https://mathoverflow.net/questions/299949
Credit: @bufoproover

Without a column-space constraint, the Schur–Horn theorem characterizes the
possible diagonals by majorization: after sorting both real vectors in
non-increasing order, their total sums must agree and each sum of the first
`k` diagonal entries must be at most the corresponding eigenvalue sum for
`1 ≤ k < n`.

Now fix a spectrum consisting of `r` nonzero real eigenvalues and `n - r`
zeros, counted with multiplicity, and fix an `r`-dimensional complex subspace
`S` of `ℂ^n`. Which real vectors occur as the diagonal of a complex Hermitian
matrix with this spectrum and with column space exactly `S`, the span of its
eigenvectors for nonzero eigenvalues? Does this set admit an easy
characterization?

Here `0 ≤ r ≤ n`, and `Fin n` and `Fin r` index coordinates and nonzero
eigenvalues from zero. The spectrum is specified by the characteristic
polynomial, so its listing need not be sorted. The diagonal is read in the
given coordinates without sorting, since the subspace is fixed in those
coordinates.

The characterization is stated as a finite polynomial feasibility test.
Choose once an `n × r` matrix `Q` with orthonormal columns spanning `S`.
A candidate diagonal `d` occurs exactly when there is a Hermitian `r × r`
matrix `H` satisfying the linear equations `diag(Q H Qᴴ) = d` and the
power-trace equations `tr(H^k) = ∑ j, λ_j^k` for every `1 ≤ k ≤ r`.
The real entries of `d` and the real eigenvalues are embedded in `ℂ` in
these equations. If `r = 0`, there are no power-trace equations.
-/

namespace OMA.S_mo_299949

open scoped BigOperators

theorem main :
    ∀ (n r : ℕ), r ≤ n →
      ∀ (eigenvalues : Fin r → ℝ), (∀ j, eigenvalues j ≠ 0) →
        ∀ (S : Submodule ℂ (Fin n → ℂ)), Module.finrank ℂ S = r →
          ∃ Q : Matrix (Fin n) (Fin r) ℂ,
            (Q.conjTranspose * Q : Matrix (Fin r) (Fin r) ℂ) = 1 ∧
            LinearMap.range (Matrix.toLin' Q) = S ∧
            ∀ d : Fin n → ℝ,
              (∃ A : Matrix (Fin n) (Fin n) ℂ,
                A.IsHermitian ∧
                A.diag = (fun i => (d i : ℂ)) ∧
                A.charpoly = (Polynomial.X : Polynomial ℂ) ^ (n - r) *
                  (∏ j : Fin r, (Polynomial.X - Polynomial.C (eigenvalues j : ℂ))) ∧
                LinearMap.range (Matrix.toLin' A) = S) ↔
              (∃ H : Matrix (Fin r) (Fin r) ℂ,
                H.IsHermitian ∧
                Matrix.diag ((Q * H : Matrix (Fin n) (Fin r) ℂ) *
                  Q.conjTranspose : Matrix (Fin n) (Fin n) ℂ) =
                  (fun i => (d i : ℂ)) ∧
                ∀ k : ℕ, 1 ≤ k → k ≤ r →
                  (H ^ k).trace = ∑ j : Fin r, (eigenvalues j : ℂ) ^ k) := by
  sorry

end OMA.S_mo_299949
