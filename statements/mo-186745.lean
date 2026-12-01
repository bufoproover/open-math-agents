import Mathlib

/-!
# Counting cosets of matrices of determinant > 1 under the action of a congruence subgroup

Source: https://mathoverflow.net/questions/186745
Credit: @bufoproover

For `m > 1` and `N > 1`, what is the size of `Γ⁰(N) \ M₂(m, ℤ)`?
The parameters are represented by natural numbers. The set `M₂(m, ℤ)`
consists of all two-by-two integer matrices of determinant `m`, with rows
and columns indexed by `Fin 2`. The subgroup `Γ⁰(N)` consists of
determinant-one integer matrices whose upper-right entry, at row `0` and
column `1`, is divisible by `N`. The quotient counts orbits under left
multiplication: `A` and `B` represent the same orbit exactly when
`B = g * A` for some `g` in `Γ⁰(N)`.

The source gives the level-one count as the sum of the positive divisors
of `m`. For `N > 1`, the exact count is that divisor sum times the product
of `(p + 1) * p^(vₚ(N) - 1)` over the distinct prime divisors `p` of `N`,
where `vₚ(N)` is the exponent of `p` in `N`. No coprimality condition is
imposed on `m` and `N`.
-/

namespace OMA.S_mo_186745

open scoped BigOperators

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℤ

abbrev SL₂ := Matrix.SpecialLinearGroup (Fin 2) ℤ

def detMatrices (m : ℕ) : Type :=
  {A : Mat₂ // A.det = (m : ℤ)}

def gammaUpper (N : ℕ) : Subgroup SL₂ where
  carrier := {g | (N : ℤ) ∣ (g : Mat₂) 0 1}
  one_mem' := by
    change (N : ℤ) ∣ (1 : Mat₂) 0 1
    have h : (0 : Fin 2) ≠ 1 := by decide
    simp [Matrix.one_apply, h, Ne.symm h]
  mul_mem' := by
    intro a b ha hb
    change (N : ℤ) ∣ (a : Mat₂) 0 1 at ha
    change (N : ℤ) ∣ (b : Mat₂) 0 1 at hb
    change (N : ℤ) ∣ ((a : Mat₂) * (b : Mat₂)) 0 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)
  inv_mem' := by
    intro a ha
    let A : Mat₂ := (a : Mat₂)
    let B : Mat₂ := ((a⁻¹ : SL₂) : Mat₂)
    change (N : ℤ) ∣ A 0 1 at ha
    change (N : ℤ) ∣ B 0 1
    have hAB : A * B = 1 :=
      congrArg (fun g : SL₂ => (g : Mat₂)) (mul_inv_cancel a)
    have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact a.property
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h₀ : A 0 0 * B 0 1 + A 0 1 * B 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, h01, Ne.symm h01]
        using congrArg (fun M : Mat₂ => M 0 1) hAB
    have h₁ : A 1 0 * B 0 1 + A 1 1 * B 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
        using congrArg (fun M : Mat₂ => M 1 1) hAB
    have hB : B 0 1 = -(A 0 1) := by
      linear_combination A 1 1 * h₀ - A 0 1 * h₁ - B 0 1 * hd
    obtain ⟨k, hk⟩ := ha
    exact ⟨-k, by rw [hB, hk, mul_neg]⟩

noncomputable def leftAction (N m : ℕ) :
    MulAction ↥(gammaUpper N) (detMatrices m) where
  smul g A := ⟨(g.val : Mat₂) * A.val, by
    have hg : (g.val : Mat₂).det = 1 := g.val.property
    rw [Matrix.det_mul, hg, one_mul]
    exact A.property⟩
  one_smul A := by
    apply Subtype.ext
    change (1 : Mat₂) * A.val = A.val
    exact one_mul _
  mul_smul g h A := by
    apply Subtype.ext
    change ((g.val : Mat₂) * (h.val : Mat₂)) * A.val =
      (g.val : Mat₂) * ((h.val : Mat₂) * A.val)
    exact mul_assoc _ _ _

noncomputable def orbitQuotient (N m : ℕ) : Type :=
  letI := leftAction N m
  Quotient (MulAction.orbitRel ↥(gammaUpper N) (detMatrices m))

def Claim : Prop := ∀ (m N : ℕ), 1 < m → 1 < N →
    Nat.card (orbitQuotient N m) =
      ArithmeticFunction.sigma 1 m *
        (∏ p ∈ N.primeFactors, (p + 1) * p ^ (N.factorization p - 1))


theorem main : Claim := by
  sorry

end OMA.S_mo_186745
