import Mathlib

/-!
# On a lemma of projective dimension

Source: https://mathoverflow.net/questions/467031
Credit: @bufoproover

Let `A = R ⊕ A₁ ⊕ A₂ ⊕ ⋯` be a locally finite ℕ-graded algebra over a
field `k`, with finite-dimensional degree-zero algebra `R = A₀`. Local
finiteness means that every `Aᵢ`, including `A₀`, is finite-dimensional
over `k`. Let `M` be a nonzero graded right `A`-module of finite projective
dimension. The question asks for a proof of Lemma 3.2: if, for some `n : ℕ`,
graded `Extⁱ_A(M, A)` vanishes for every `i : ℕ` other than `n`, then
`pd_A M = n`. There is no nonvanishing hypothesis at `n`.

The algebra grading is extended by zero in negative degrees. Modules
are ℤ-graded, with no boundedness or finite generation assumption.
Right `A`-modules are represented by left modules over the opposite
ring. Graded morphisms preserve degree. Vanishing of graded Ext means
that in a graded projective resolution, every cocycle of internal degree
`t : ℤ` with values in the right regular module is a coboundary of the
same degree. A degree-`t` map sends grade `s` to grade `s + t`.
Cohomological degrees start at zero, where the only coboundary is zero:
the chain differential from degree zero to itself is zero.

Projective dimension is computed on the underlying module, which gives
the same value as in the graded category. A graded projective is a
summand of a graded free module and hence projective after forgetting the
grading. Conversely, the degree-zero part of an ungraded splitting of a
graded surjection is a graded splitting. Applying this to the syzygies
of a graded free resolution gives equality of the two dimensions.
-/

namespace OMA.S_mo_467031

open CategoryTheory

abbrev RightModule.{u} (A : Type u) [Ring A] :=
  ModuleCat.{u} (MulOpposite A)

abbrev RightRegular (A : Type*) [Ring A] : RightModule A :=
  ModuleCat.of (MulOpposite A) (MulOpposite A)

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

def IsRightGrading (𝒜 : ℤ → Submodule k A) {M : RightModule A}
    (ℳ : ℤ → AddSubgroup M) : Prop :=
  DirectSum.IsInternal ℳ ∧
    ∀ (r s : ℤ) (a : A) (x : M), a ∈ 𝒜 r → x ∈ ℳ s →
      MulOpposite.op a • x ∈ ℳ (s + r)

def PreservesGrading {M N : RightModule A}
    (ℳ : ℤ → AddSubgroup M) (𝒩 : ℤ → AddSubgroup N) (f : M ⟶ N) : Prop :=
  ∀ (s : ℤ) (x : M), x ∈ ℳ s → f x ∈ 𝒩 s

def HomogeneousToRegular (𝒜 : ℤ → Submodule k A) {M : RightModule A}
    (ℳ : ℤ → AddSubgroup M) (t : ℤ) (f : M ⟶ RightRegular A) : Prop :=
  ∀ (s : ℤ) (x : M), x ∈ ℳ s → MulOpposite.unop (f x) ∈ 𝒜 (s + t)

noncomputable def resolutionAugmentation {M : RightModule A}
    (P : ProjectiveResolution M) : P.complex.X 0 ⟶ M :=
  P.π.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 M).hom

def GradedExtVanishes (𝒜 : ℤ → Submodule k A) {M : RightModule A}
    (ℳ : ℤ → AddSubgroup M) (i : ℕ) : Prop :=
  ∃ (P : ProjectiveResolution M)
    (pieces : (j : ℕ) → ℤ → AddSubgroup (P.complex.X j)),
    (∀ j, IsRightGrading 𝒜 (pieces j)) ∧
    (∀ j, PreservesGrading (pieces (j + 1)) (pieces j) (P.complex.d (j + 1) j)) ∧
    PreservesGrading (pieces 0) ℳ (resolutionAugmentation P) ∧
    ∀ (t : ℤ) (f : P.complex.X i ⟶ RightRegular A),
      HomogeneousToRegular 𝒜 (pieces i) t f →
      P.complex.d (i + 1) i ≫ f = 0 →
      ∃ g : P.complex.X (i - 1) ⟶ RightRegular A,
        HomogeneousToRegular 𝒜 (pieces (i - 1)) t g ∧
          P.complex.d i (i - 1) ≫ g = f

theorem main :
    ∀ (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜],
      (∀ s : ℤ, s < 0 → 𝒜 s = ⊥) →
      (∀ j : ℕ, FiniteDimensional k (𝒜 (j : ℤ))) →
      ∀ (M : RightModule A) (ℳ : ℤ → AddSubgroup M),
        IsRightGrading 𝒜 ℳ →
        ¬ Limits.IsZero M →
        projectiveDimension M < ⊤ →
        ∀ n : ℕ, (∀ i : ℕ, i ≠ n → GradedExtVanishes 𝒜 ℳ i) →
          projectiveDimension M = ((n : ENat) : WithBot ENat) := by
  sorry

end OMA.S_mo_467031
