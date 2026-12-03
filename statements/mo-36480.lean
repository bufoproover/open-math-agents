import Mathlib

/-!
# What subspaces of n-tuples of rational functions can be the solution space to a system of differential equations?

Source: https://mathoverflow.net/questions/36480
Credit: @bufoproover

Let `K = ℂ(x)` be the field of rational functions in one variable. Fix the
coordinate basis of `Kⁿ`, and let `V` be a `ℂ`-subspace of `Kⁿ`. When does `V`
consist of exactly the rational tuples satisfying some finite homogeneous
system of linear differential equations with coefficients in `K`? The
number of equations is not prescribed. An operator is a finite sum of
terms `a_r (d/dx)^r` with `a_r ∈ K` and `r ≥ 0`; order zero acts by
multiplication, and differentiation on `K` is given by the quotient rule.
Each row applies its operator in column `j` to component `j` and sums over
all columns. A tuple is a solution if every row sum is zero in `K`, as a
rational function. The counts `m` and `n` are natural numbers; the source
indices `1` through `m` and `1` through `n` are represented by `Fin m` and
`Fin n`, with empty ranges interpreted vacuously.

For one component the source anticipates that the possibilities are all of
`K` and the finite-dimensional `ℂ`-subspaces of `K`. It asks for a
classification in higher dimensions and notes that every `K`-subspace is
realizable by equations of order zero. The criterion stated here is that
a square matrix of differential operators carries `V` onto a product of
`n` subspaces of `K`, each either all of `K` or finite-dimensional over
`ℂ`, and has an inverse of the same kind. The two inverse identities are
required on all of `Kⁿ`.
-/

namespace OMA.S_mo_36480

open scoped BigOperators

abbrev K := RatFunc ℂ

noncomputable def ratDerivative (f : K) : K :=
  let p := f.num
  let q := f.denom
  (algebraMap (Polynomial ℂ) K
    (Polynomial.derivative p * q - p * Polynomial.derivative q)) /
    (algebraMap (Polynomial ℂ) K q) ^ 2

abbrev DiffOp := ℕ →₀ K

noncomputable def applyOperator (a : DiffOp) (f : K) : K :=
  a.sum fun r c => c * (ratDerivative^[r]) f

noncomputable def applyMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) DiffOp) (f : Fin n → K) : Fin m → K :=
  fun i => ∑ j : Fin n, applyOperator (A i j) (f j)

theorem main :
    ∀ (n : ℕ) (V : Submodule ℂ (Fin n → K)),
      (∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) DiffOp),
        ∀ f : Fin n → K, f ∈ V ↔ applyMatrix A f = 0) ↔
      (∃ (P Q : Matrix (Fin n) (Fin n) DiffOp) (W : Fin n → Submodule ℂ K),
        Function.LeftInverse (applyMatrix Q) (applyMatrix P) ∧
        Function.RightInverse (applyMatrix Q) (applyMatrix P) ∧
        (∀ i, W i = ⊤ ∨ FiniteDimensional ℂ ↥(W i)) ∧
        (∀ f : Fin n → K, f ∈ V ↔ ∀ i, applyMatrix P f i ∈ W i)) := by
  sorry

end OMA.S_mo_36480
