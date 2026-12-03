import Mathlib

/-!
# When is an intersection of quadrics empty

Source: https://mathoverflow.net/questions/219151
Credit: @bufoproover

Is there an easy way to tell when the intersection of a set of quadrics (in complex projective
space) is empty? Assume you know the quadrics explicitly.

For each natural number `n`, the coordinates of complex projective `n`-space are indexed by
`Fin (n + 1)`, from `0` through `n`. The given set `Q` consists of homogeneous quadratic
polynomials over `ℂ`; a zero equation, if present, imposes no condition. A projective solution
is represented by a nonzero coordinate vector at which every polynomial in `Q` vanishes.
Thus the intersection is empty exactly when every common zero is the zero vector.

The affirmative answer is a uniform coefficient test. For each `n`, a degree `D ≥ 2` can
be fixed before `Q` is given. The intersection is empty if and only if the products
`x^a * q`, for all `q ∈ Q` and all nonnegative exponent vectors `a` of total degree
`D - 2`, span the entire space of homogeneous polynomials of degree `D` over `ℂ`.
For an explicitly listed finite system, this says that the matrix with these products
as coefficient columns and the degree-`D` monomials as rows has full row rank.
-/

namespace OMA.S_mo_219151

theorem main :
    ∀ n : ℕ, ∃ D : ℕ, 2 ≤ D ∧
      ∀ Q : Set (MvPolynomial (Fin (n + 1)) ℂ),
        (∀ q ∈ Q, q.IsHomogeneous 2) →
        ((∀ x : Fin (n + 1) → ℂ, (∀ q ∈ Q, MvPolynomial.eval x q = 0) → x = 0) ↔
          Submodule.span ℂ
              {p : MvPolynomial (Fin (n + 1)) ℂ |
                ∃ q ∈ Q, ∃ a : Fin (n + 1) →₀ ℕ,
                  a.degree = D - 2 ∧ p = MvPolynomial.monomial a (1 : ℂ) * q} =
            MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ D) := by
  sorry

end OMA.S_mo_219151
