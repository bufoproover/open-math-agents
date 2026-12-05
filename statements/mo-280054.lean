import Mathlib

/-!
# Necessary and Sufficient condition for Sharpness of Bombieri and Vaaler's result on Siegel's lemma?

Source: https://mathoverflow.net/questions/280054
Credit: @bufoproover

Let A be the integer coefficient matrix of m homogeneous linear equations in n
unknowns, with n > m. The entries are not all zero and have absolute value at
most B. We index rows and columns by `Fin m` and `Fin n`, starting at zero.
The determinant quotient and the asserted kernel rank implicitly require A
to have full row rank over ℚ.

Let Λ be the lattice of integer solutions to Ax = 0, and let d = n − m.
Write D for the positive gcd of the absolute determinants of the m-by-m
minors, using every row and any m distinct columns. The column order does not
affect the gcd. Write H = det(Λ) for the Euclidean covolume in the real span
of Λ, given by D⁻¹ √det(AAᵀ), and let U = H^(1/d) be the Bombieri–Vaaler
bound. Given 0 < α < 1, an α-factor gap means α U ≤ M ≤ U, where M is the
minimum sup norm of a nonzero vector in Λ. The sup norm is the maximum
absolute coordinate. The zero vector belongs to Λ but is excluded from M,
as required for the Siegel-lemma question.

For k = 1, …, d, the k-th sup-norm successive minimum of Λ is the least
nonnegative radius whose closed sup-norm ball contains k linearly independent
vectors of Λ. Independence is tested over ℚ, equivalently over ℝ for these
vectors. In the formal product, i in `Fin d` indexes minimum i + 1.

1. Does the existence of a natural number T in the closed interval
   [0, d^(d/2) H] with α^d T ≤ ∏_{k=1}^d λ_{k,∞}(Λ) ≤ T guarantee an
   α-factor gap? The exponent d/2 is real. The first conjunct states the
   affirmative form of this question.
2. If the proposed test is not sufficient, what condition does guarantee
   the gap? Independently of the first conjunct, a sufficient condition is
   that an integer basis matrix G of Λ admit a rational left inverse L for
   which α U times the sum of the absolute entries of each row is at most 1.
   The columns of G are indexed by `Fin d` and must generate the entire
   integer kernel, not just its rational span. A nonzero solution has a
   nonzero integer coefficient in this basis, and the corresponding row
   of L bounds that coefficient in terms of the solution's sup norm.
   The exact finite test is also stated: the only solution with every
   absolute coordinate at most ⌈α U⌉ − 1 must be zero.
-/

namespace OMA.S_mo_280054

open scoped BigOperators

noncomputable def maximalMinorGcd {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin m → Fin n)).filter Function.Injective).gcd
    (fun c => (A.submatrix id c).det.natAbs)

noncomputable def kernelCovolume {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) : ℝ :=
  (maximalMinorGcd A : ℝ)⁻¹ * Real.sqrt ((A * A.transpose).det : ℝ)

noncomputable def supNormSuccessiveMinimum {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧
    ∃ v : Fin k → Fin n → ℤ,
      LinearIndependent ℚ (fun (i : Fin k) (j : Fin n) => (v i j : ℚ)) ∧
      ∀ i : Fin k, A.mulVec (v i) = 0 ∧ ‖v i‖ ≤ r}

theorem main :
    ∀ (m n : ℕ), m < n →
    ∀ (A : Matrix (Fin m) (Fin n) ℤ) (B : ℝ), A ≠ 0 →
    (∀ i j, ‖A i j‖ ≤ B) →
    (A.map (fun a : ℤ => (a : ℚ))).rank = m →
    ∀ (α : ℝ), 0 < α → α < 1 →
      let d := n - m
      let H := kernelCovolume A
      let U := Real.rpow H (1 / (d : ℝ))
      let P := ∏ i : Fin d, supNormSuccessiveMinimum A (i.val + 1)
      let M := sInf {r : ℝ | ∃ x : Fin n → ℤ,
        x ≠ 0 ∧ A.mulVec x = 0 ∧ r = ‖x‖}
      let gap : Prop := α * U ≤ M ∧ M ≤ U
      ((∃ T : ℕ, (0 : ℝ) ≤ (T : ℝ) ∧
        (T : ℝ) ≤ Real.rpow (d : ℝ) ((d : ℝ) / 2) * H ∧
        α ^ d * (T : ℝ) ≤ P ∧ P ≤ (T : ℝ)) → gap) ∧
      ((∃ (G : Matrix (Fin n) (Fin d) ℤ) (L : Matrix (Fin d) (Fin n) ℚ),
        (∀ x : Fin n → ℤ, A.mulVec x = 0 ↔
          ∃ z : Fin d → ℤ, G.mulVec z = x) ∧
        L * G.map (fun a : ℤ => (a : ℚ)) = 1 ∧
        (∀ i : Fin d, α * U * (∑ j : Fin n, ‖L i j‖) ≤ 1)) → gap) ∧
      (gap ↔ ∀ x : Fin n → ℤ,
        (∀ j : Fin n, |x j| ≤ Int.ceil (α * U) - 1) →
        A.mulVec x = 0 → x = 0) := by
  sorry

end OMA.S_mo_280054
