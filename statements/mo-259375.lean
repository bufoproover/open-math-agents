import Mathlib

/-!
# Maximize a tricky function on $SU(n)$

Source: https://mathoverflow.net/questions/259375
Credit: @bufoproover

Given a nonzero $\xi \in \mathfrak{su}(n)$ and $G \in SU(n)$, set
$Q(U) = \operatorname{Tr}(G^\dagger U)GU^\dagger -
\operatorname{Tr}(U^\dagger G)UG^\dagger$.
What is the maximum of $\operatorname{Tr}(\xi^\dagger Q(U))$ over $U \in SU(n)$,
and which $U$ attains it, if one can be given?

The dimension $n$ is a natural number, and matrices have complex entries with rows
and columns indexed by `Fin n`, from $0$ through $n-1$. The symbol $\dagger$ denotes
conjugate transpose. The group $SU(n)$ consists of unitary matrices of determinant
one, and $\mathfrak{su}(n)$ consists of skew-Hermitian matrices of trace zero.
The objective trace is real, so the formal statement orders its real part.

Write $\xi = S\operatorname{diag}(i\lambda_j)S^\dagger$ with $S$ unitary and the
$\lambda_j$ real, listed with multiplicity and without any ordering requirement.
The answer is the attained minimum of $R^2/(2t)$ over $t>0$ and $s\in\mathbb R$,
where $r_j=\sqrt{t^2+(\lambda_j-s)^2}$ and $R=\sum_j r_j$. At a minimizing pair,
set $D=\operatorname{diag}((t-i(\lambda_j-s))/r_j)$ and $W=SDS^\dagger G$.
A maximizing matrix is $zW$, where $|z|=1$ and $z^n\det(W)=1$.
-/

namespace OMA.S_mo_259375

open scoped BigOperators Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def Q {n : ℕ} (G U : Mat n) : Mat n :=
  Matrix.trace (Gᴴ * U) • (G * Uᴴ) - Matrix.trace (Uᴴ * G) • (U * Gᴴ)

noncomputable def radius (a t s : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 + (a - s) ^ 2)

noncomputable def valueFormula {n : ℕ} (eig : Fin n → ℝ) (t s : ℝ) : ℝ :=
  (∑ j : Fin n, radius (eig j) t s) ^ 2 / (2 * t)

theorem main :
    ∀ (n : ℕ) (ξ G : Mat n),
      ξ ≠ 0 →
      ξ ∈ skewAdjoint (Mat n) →
      Matrix.trace ξ = 0 →
      G ∈ Matrix.specialUnitaryGroup (Fin n) ℂ →
      ∃ (S : Mat n) (eig : Fin n → ℝ) (t s : ℝ) (z : ℂ),
        let D : Mat n := Matrix.diagonal (fun j =>
          ((t : ℂ) - Complex.I * ((eig j - s : ℝ) : ℂ)) / (radius (eig j) t s : ℂ))
        let W : Mat n := S * D * Sᴴ * G
        let f : Mat n → ℝ := fun U => Complex.re (Matrix.trace (ξᴴ * Q G U))
        S ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        ξ = S * Matrix.diagonal (fun j => Complex.I * (eig j : ℂ)) * Sᴴ ∧
        0 < t ∧
        (∀ (u v : ℝ), 0 < u → valueFormula eig t s ≤ valueFormula eig u v) ∧
        IsGreatest (f '' (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Mat n)))
          (valueFormula eig t s) ∧
        ‖z‖ = 1 ∧
        z ^ n * Matrix.det W = 1 ∧
        z • W ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ∧
        f (z • W) = valueFormula eig t s := by
  sorry

end OMA.S_mo_259375
