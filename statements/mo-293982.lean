import Mathlib

/-!
# Characters on PGL(2)

Source: https://mathoverflow.net/questions/293982
Credit: @bufoproover

Let p be a prime and F a p-adic number field, meaning a finite extension of ℚₚ.
Write O_F for its ring of integers and 𝔭 for its maximal ideal. In the unit
filtration, the ideal in the source's expression 1 + pʳOₚ is read as 𝔭ʳ.
A character means a one-dimensional multiplicative character with values in ℂˣ.
Matrices of size two are indexed by `Fin 2`, and PGL₂(F) is GL₂(F) modulo its
center.

Is every character ψ of PGL₂(F) pulled back to GL₂(F) as χ ∘ det for a unique
character χ of Fˣ, and does χ ∘ det descend precisely when χ is trivial on
the subgroup of squares (Fˣ)²? How do the conductors of ψ and χ compare?

Levels are nonnegative integers. On Fˣ take U₀ = O_Fˣ and Uᵣ = 1 + 𝔭ʳ for
r ≥ 1. On PGL₂(F) take the image of GL₂(O_F) at level zero and the image of
the kernel of reduction modulo 𝔭ʳ in GL₂(O_F) at level r ≥ 1. A conductor
exponent is the least level at which the character is trivial on the
corresponding subgroup. The two characters in the determinant factorization
are to have the same conductor exponent.

The last question asks for a subgroup of the form (Fˣ)²Uᵣ that detects
descent and a conductor bound. Triviality on (Fˣ)²Uᵣ corresponds to conductor
at most r. For the requested strict bound, conductor less than r corresponds
instead to triviality on (Fˣ)²Uᵣ₋₁ for r ≥ 1. No conductor exponent is less
than zero.
-/

namespace OMA.S_mo_293982

variable (p : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F] [Algebra ℚ_[p] F]

noncomputable def ringOfIntegers : Subring F :=
  letI : Algebra ℤ_[p] F :=
    ((algebraMap ℚ_[p] F).comp (PadicInt.subring p).subtype).toAlgebra
  (integralClosure ℤ_[p] F).toSubring

noncomputable def maximalIdeal : Ideal (ringOfIntegers p F) :=
  (⊥ : Ideal (ringOfIntegers p F)).jacobson

noncomputable def unitLevel (r : ℕ) : Subgroup Fˣ :=
  let U : Subgroup ((ringOfIntegers p F)ˣ) :=
    match r with
    | 0 => ⊤
    | n + 1 =>
        (Units.map (Ideal.Quotient.mk (maximalIdeal p F ^ (n + 1))).toMonoidHom).ker
  U.map (Units.map (ringOfIntegers p F).subtype.toMonoidHom)

noncomputable def project :
    Matrix.GeneralLinearGroup (Fin 2) F →* Matrix.ProjGenLinGroup (Fin 2) F :=
  QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) F))

noncomputable def projectiveLevel (r : ℕ) :
    Subgroup (Matrix.ProjGenLinGroup (Fin 2) F) :=
  let K : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ringOfIntegers p F)) :=
    match r with
    | 0 => ⊤
    | n + 1 =>
        (Matrix.GeneralLinearGroup.map (n := Fin 2)
          (Ideal.Quotient.mk (maximalIdeal p F ^ (n + 1)))).ker
  K.map ((project F).comp
    (Matrix.GeneralLinearGroup.map (n := Fin 2) (ringOfIntegers p F).subtype))

abbrev squares : Subgroup Fˣ :=
  (powMonoidHom (α := Fˣ) 2).range

def isDeterminantPullback (ψ : Matrix.ProjGenLinGroup (Fin 2) F →* ℂˣ)
    (χ : Fˣ →* ℂˣ) : Prop :=
  ψ.comp (project F) = χ.comp Matrix.GeneralLinearGroup.det

def hasConductor {G : Type*} [Group G] (K : ℕ → Subgroup G)
    (χ : G →* ℂˣ) (n : ℕ) : Prop :=
  IsLeast {r : ℕ | K r ≤ χ.ker} n

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F],
    (∀ ψ : Matrix.ProjGenLinGroup (Fin 2) F →* ℂˣ,
      ∃! χ : Fˣ →* ℂˣ, isDeterminantPullback F ψ χ) ∧
    (∀ χ : Fˣ →* ℂˣ, squares F ≤ χ.ker ↔
      ∃ ψ : Matrix.ProjGenLinGroup (Fin 2) F →* ℂˣ, isDeterminantPullback F ψ χ) ∧
    (∀ (ψ : Matrix.ProjGenLinGroup (Fin 2) F →* ℂˣ) (χ : Fˣ →* ℂˣ),
      isDeterminantPullback F ψ χ →
        ∃ n : ℕ, hasConductor (unitLevel p F) χ n ∧
          hasConductor (projectiveLevel p F) ψ n) ∧
    (∀ (r : ℕ) (χ : Fˣ →* ℂˣ), (squares F ⊔ unitLevel p F r) ≤ χ.ker ↔
      ∃ (ψ : Matrix.ProjGenLinGroup (Fin 2) F →* ℂˣ) (n : ℕ),
        isDeterminantPullback F ψ χ ∧ hasConductor (projectiveLevel p F) ψ n ∧ n ≤ r) ∧
    (∀ (r : ℕ) (χ : Fˣ →* ℂˣ), 0 < r →
      ((squares F ⊔ unitLevel p F (r - 1)) ≤ χ.ker ↔
        ∃ (ψ : Matrix.ProjGenLinGroup (Fin 2) F →* ℂˣ) (n : ℕ),
          isDeterminantPullback F ψ χ ∧ hasConductor (projectiveLevel p F) ψ n ∧ n < r)) := by
  sorry

end OMA.S_mo_293982
