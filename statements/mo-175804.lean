import Mathlib

/-!
# Find a symmetric polynomial with a projection divisible by a known polynomial

Source: https://mathoverflow.net/questions/175804
Credit: @bufoproover

Let Q be the quartic in R, s₁, s₂, s₃, s₄, d₁, d₂ given below. Find a
nonzero homogeneous polynomial P of least possible degree in those seven
variables and d₃, d₄, and give a parameterized description of all minimizers.
The coefficients are rational. Every permutation of the four indices acts
on the s and d variables simultaneously and fixes R; P must be invariant
under all these permutations. In Lean, index i in the source is represented
by i - 1 in Fin 4, or in Fin 2 for the two retained d variables.

The projection sets d₃ and d₄ to zero and leaves the other variables unchanged.
It must be divisible by Q without remainder. Ordinary divisibility permits
a zero projection, whereas the nonzero-projection reading excludes it.
Minimality is tested separately under each reading. The parameters need not
be unique: in the nonzero-projection family the remainder is parameterized
by rational linear combinations of permutation sums of degree-six monomials
involving at least three distinct d variables.
-/

namespace OMA.S_mo_175804

open scoped BigOperators

abbrev Vars (n : ℕ) := Option (Fin 4 ⊕ Fin n)

abbrev Poly (n : ℕ) := MvPolynomial (Vars n) ℚ

noncomputable def r (n : ℕ) : Poly n :=
  MvPolynomial.X none

noncomputable def s (n : ℕ) (i : Fin 4) : Poly n :=
  MvPolynomial.X (some (Sum.inl i))

noncomputable def d {n : ℕ} (i : Fin n) : Poly n :=
  MvPolynomial.X (some (Sum.inr i))

noncomputable def quartic {n : ℕ} (u v : Poly n) : Poly n :=
  let a := r n - s n 0 - s n 1 - s n 2 - s n 3
  let b := r n + s n 0 + s n 1 - s n 2 - s n 3
  let c := r n + s n 0 - s n 1 + s n 2 + s n 3
  let e := r n - s n 0 + s n 1 + s n 2 + s n 3
  (u ^ 2 - b * c) * (u ^ 2 - a * e) +
    (v ^ 2 - a * c) * (v ^ 2 - b * e) +
    2 * u ^ 2 * v ^ 2 - a * b * c * e

noncomputable def Q : Poly 2 :=
  quartic (d (0 : Fin 2)) (d (1 : Fin 2))

noncomputable def project (P : Poly 4) : Poly 2 :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun
      | none => r 2
      | some (Sum.inl i) => s 2 i
      | some (Sum.inr i) =>
          if i = 0 then d (0 : Fin 2) else if i = 1 then d (1 : Fin 2) else 0)
    P

def permVars (σ : Equiv.Perm (Fin 4)) : Vars 4 → Vars 4
  | none => none
  | some (Sum.inl i) => some (Sum.inl (σ i))
  | some (Sum.inr i) => some (Sum.inr (σ i))

def Admissible (nz : Bool) (P : Poly 4) : Prop :=
  P ≠ 0 ∧
    (∀ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P = P) ∧
    P.IsHomogeneous P.totalDegree ∧
    (Q ∣ project P) ∧
    (nz = true → project P ≠ 0)

def IsMinimizer (nz : Bool) (P : Poly 4) : Prop :=
  Admissible nz P ∧
    ∀ F : Poly 4, Admissible nz F → P.totalDegree ≤ F.totalDegree

noncomputable def permSum (P : Poly 4) : Poly 4 :=
  ∑ σ : Equiv.Perm (Fin 4), MvPolynomial.rename (permVars σ) P

noncomputable def cubic : Poly 4 :=
  MvPolynomial.rename (fun i : Fin 4 => (some (Sum.inr i) : Vars 4))
    (MvPolynomial.esymm (Fin 4) ℚ 3)

noncomputable def sextic : Poly 4 :=
  MvPolynomial.C (1 / 4 : ℚ) *
    permSum (d (0 : Fin 4) * d (1 : Fin 4) *
      quartic (d (0 : Fin 4)) (d (1 : Fin 4)))

def SexticMonomial :=
  {e : Vars 4 →₀ ℕ //
    e.sum (fun _ k => k) = 6 ∧
      3 ≤ (Finset.univ.filter (fun i : Fin 4 => e (some (Sum.inr i)) ≠ 0)).card}

noncomputable def sexticRemainder (a : SexticMonomial →₀ ℚ) : Poly 4 :=
  a.sum (fun e c => permSum (MvPolynomial.monomial e.val c))

def Claim : Prop :=
    (∀ P : Poly 4, IsMinimizer false P ↔
      ∃ c : ℚ, c ≠ 0 ∧ P = MvPolynomial.C c * cubic) ∧
    (∀ P : Poly 4, IsMinimizer true P ↔
      ∃ (c : ℚ) (a : SexticMonomial →₀ ℚ),
        c ≠ 0 ∧ P = MvPolynomial.C c * sextic + sexticRemainder a)


theorem main : Claim := by
  sorry

end OMA.S_mo_175804
