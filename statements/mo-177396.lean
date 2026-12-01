import Mathlib

/-!
# Homogenous polynomially convex hull of $[0,1]^n$

Source: https://mathoverflow.net/questions/177396
Credit: @bufoproover

For each positive integer d, determine exactly which z in ℂ^d admit a real
constant C > 0 such that |p(z)| ≤ C sup_{x ∈ [0,1]^d} |p(x)| for every
homogeneous polynomial p in d variables. The constant may depend on z but
must work for all polynomials and all degrees. The source asks for the
interior as a fallback and notes that the set contains the open polydisk of
radius 1/1000.

Coordinates are indexed by Fin d, the cube is closed and real and is embedded
coordinatewise in ℂ^d, and the polynomials have complex coefficients and may
have any nonnegative homogeneous degree. The exact description below is a
membership test for the entire set: for each positive degree m, index G_m
and v_m by the nonnegative exponent tuples of sum m. The entries of G_m are
the products of 1 / (1 + α_j + β_j), and the entries of v_m are the monomials
z^α. Membership is equivalent to the real part of v_m^* G_m⁻¹ v_m being at
most (m + 1)^(2d) for every such m, where * denotes conjugate transpose.
-/

namespace OMA.S_mo_177396

open scoped BigOperators

abbrev Exponents (d m : ℕ) :=
  ↥(Finset.Nat.antidiagonalTuple d m)

noncomputable def cubeSup {d : ℕ} (p : MvPolynomial (Fin d) ℂ) : ℝ :=
  sSup ((fun x : Fin d → ℝ => ‖MvPolynomial.eval (fun j => (x j : ℂ)) p‖) ''
    Set.Icc (0 : Fin d → ℝ) 1)

noncomputable def gram (d m : ℕ) : Matrix (Exponents d m) (Exponents d m) ℂ :=
  Matrix.of fun a b =>
    ∏ j : Fin d, (1 + (a.val j : ℂ) + (b.val j : ℂ))⁻¹

noncomputable def gramEvaluation {d : ℕ} (m : ℕ) (z : Fin d → ℂ) : ℝ := by
  classical
  let v : Exponents d m → ℂ := fun a => ∏ j : Fin d, z j ^ (a.val j)
  exact Complex.re
    (dotProduct (fun a => star (v a)) (Matrix.mulVec ((gram d m)⁻¹) v))

def Claim : Prop :=
    ∀ (d : ℕ), 0 < d → ∀ z : Fin d → ℂ,
      (∃ C : ℝ, 0 < C ∧
        ∀ (m : ℕ) (p : MvPolynomial (Fin d) ℂ),
          p.IsHomogeneous m → ‖MvPolynomial.eval z p‖ ≤ C * cubeSup p) ↔
      (∀ m : ℕ, 1 ≤ m → gramEvaluation m z ≤ ((m : ℝ) + 1) ^ (2 * d))


theorem main : Claim := by
  sorry

end OMA.S_mo_177396
