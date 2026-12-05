import Mathlib

/-!
# Does the pentagon axiom force the associativity constraint to be a natural isomorphism?

Source: https://mathoverflow.net/questions/453111
Credit: @bufoproover

The MathOverflow question is by Sébastien Palcoux. The credit above is for
the formalization.

Given a fusion ring, consider the polynomial pentagon equations for maps
`a_{X,Y,Z} : (X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)`. For all `X, Y, Z, T`, the equation is
`a_{X,Y,Z ⊗ T} ∘ a_{X ⊗ Y,Z,T} =
  (id_X ⊗ a_{Y,Z,T}) ∘ a_{X,Y ⊗ Z,T} ∘ (a_{X,Y,Z} ⊗ id_T)`.
Assume the simplified unit axiom: if any of `X, Y, Z` is the tensor unit,
then `a_{X,Y,Z}` is the identity under the unit identifications. Must every
component be an isomorphism?

Scalars lie in an algebraically closed field `K` of arbitrary characteristic.
The fusion ring is specified by a finite set `I` of simple labels, a unit
label `u`, a duality involution, and natural-number multiplicities `N x y w`
for the output `w` of `x ⊗ y`. The table satisfies associativity and the two
unit laws. Duality reverses products, and the unit occurs in `x ⊗ y` with
multiplicity one if `y` is dual to `x` and with multiplicity zero otherwise.

For every triple of simple inputs and every simple output, the component
matrix has columns indexed by left-bracketed fusion paths and rows indexed
by right-bracketed fusion paths. Intermediate labels range over all of `I`.
A vertex with inputs `x, y` and output `w` has a zero-based multiplicity
index in `Fin (N x y w)`, so multiplicity zero contributes no indices.
The unit identities match paths after deleting the unit input and its
unique multiplicity-one vertex. Each pentagon edge applies the component
matrix to the part being reassociated and preserves the label and
multiplicity index of the unchanged vertex. The pentagon is imposed for
all four simple inputs and every simple output; on direct sums the
components are extended additively and naturally from these blocks.

A solution is any family of matrices satisfying the unit identities and
the pentagon, without any assumed invertibility. The affirmative assertion
is that each block admits a two-sided inverse with the row and column
index types interchanged, including when the path types are empty.
-/

namespace OMA.S_mo_453111

open scoped BigOperators

variable {I : Type*} {K : Type*}

def IsFusionTable [Fintype I] [DecidableEq I]
    (N : I → I → I → ℕ) (u : I) (dual : I → I) : Prop :=
  (∀ x y z w : I,
    (∑ p : I, N x y p * N p z w) = (∑ q : I, N y z q * N x q w)) ∧
  (∀ x w : I, N u x w = (if x = w then 1 else 0)) ∧
  (∀ x w : I, N x u w = (if x = w then 1 else 0)) ∧
  Function.Involutive dual ∧
  (∀ x y w : I, N (dual y) (dual x) (dual w) = N x y w) ∧
  (∀ x y : I, N x y u = (if y = dual x then 1 else 0))

abbrev LeftPath (N : I → I → I → ℕ) (x y z w : I) :=
  Σ p : I, Fin (N x y p) × Fin (N p z w)

abbrev RightPath (N : I → I → I → ℕ) (x y z w : I) :=
  Σ q : I, Fin (N y z q) × Fin (N x q w)

abbrev AssocMatrices (N : I → I → I → ℕ) (K : Type*) :=
  ∀ x y z w : I, Matrix (RightPath N x y z w) (LeftPath N x y z w) K

def UnitNormalized [Field K] {N : I → I → I → ℕ}
    (u : I) (A : AssocMatrices N K) : Prop :=
  (∀ y z w (r : RightPath N u y z w) (l : LeftPath N u y z w),
    A u y z w r l = (if r.2.1.val = l.2.2.val then 1 else 0)) ∧
  (∀ x z w (r : RightPath N x u z w) (l : LeftPath N x u z w),
    A x u z w r l = (if r.2.2.val = l.2.2.val then 1 else 0)) ∧
  (∀ x y w (r : RightPath N x y u w) (l : LeftPath N x y u w),
    A x y u w r l = (if r.2.2.val = l.2.1.val then 1 else 0))

-- (((x y) z) t)
abbrev FarLeft (N : I → I → I → ℕ) (x y z t w : I) :=
  Σ p : I, Σ q : I, Fin (N x y p) × Fin (N p z q) × Fin (N q t w)

-- ((x y) (z t))
abbrev SplitPath (N : I → I → I → ℕ) (x y z t w : I) :=
  Σ p : I, Σ q : I, Fin (N x y p) × Fin (N z t q) × Fin (N p q w)

-- ((x (y z)) t)
abbrev MiddleLeft (N : I → I → I → ℕ) (x y z t w : I) :=
  Σ p : I, Σ q : I, Fin (N y z p) × Fin (N x p q) × Fin (N q t w)

-- (x ((y z) t))
abbrev MiddleRight (N : I → I → I → ℕ) (x y z t w : I) :=
  Σ p : I, Σ q : I, Fin (N y z p) × Fin (N p t q) × Fin (N x q w)

-- (x (y (z t)))
abbrev FarRight (N : I → I → I → ℕ) (x y z t w : I) :=
  Σ p : I, Σ q : I, Fin (N z t p) × Fin (N y p q) × Fin (N x q w)

def onFusionPaths {S U V : Type*} [DecidableEq S] [Zero K]
    {R C : S → Type*} (blocks : ∀ s : S, Matrix (R s) (C s) K)
    (rows : U → Sigma R) (cols : V → Sigma C) : Matrix U V K :=
  (Matrix.blockDiagonal' blocks).submatrix rows cols

def Pentagon [Fintype I] [DecidableEq I] [Field K]
    {N : I → I → I → ℕ} (A : AssocMatrices N K) : Prop :=
  ∀ x y z t w : I,
    let short₁ : Matrix (SplitPath N x y z t w) (FarLeft N x y z t w) K :=
      onFusionPaths
        (S := Σ p : I, Fin (N x y p))
        (R := fun s => RightPath N s.1 z t w)
        (C := fun s => LeftPath N s.1 z t w)
        (fun s => A s.1 z t w)
        (fun | ⟨p, q, i, j, k⟩ => ⟨⟨p, i⟩, ⟨q, j, k⟩⟩)
        (fun | ⟨p, q, i, j, k⟩ => ⟨⟨p, i⟩, ⟨q, j, k⟩⟩)
    let short₂ : Matrix (FarRight N x y z t w) (SplitPath N x y z t w) K :=
      onFusionPaths
        (S := Σ p : I, Fin (N z t p))
        (R := fun s => RightPath N x y s.1 w)
        (C := fun s => LeftPath N x y s.1 w)
        (fun s => A x y s.1 w)
        (fun | ⟨p, q, i, j, k⟩ => ⟨⟨p, i⟩, ⟨q, j, k⟩⟩)
        (fun | ⟨p, q, i, j, k⟩ => ⟨⟨q, j⟩, ⟨p, i, k⟩⟩)
    let long₁ : Matrix (MiddleLeft N x y z t w) (FarLeft N x y z t w) K :=
      onFusionPaths
        (S := Σ q : I, Fin (N q t w))
        (R := fun s => RightPath N x y z s.1)
        (C := fun s => LeftPath N x y z s.1)
        (fun s => A x y z s.1)
        (fun | ⟨p, q, i, j, k⟩ => ⟨⟨q, k⟩, ⟨p, i, j⟩⟩)
        (fun | ⟨p, q, i, j, k⟩ => ⟨⟨q, k⟩, ⟨p, i, j⟩⟩)
    let long₂ : Matrix (MiddleRight N x y z t w) (MiddleLeft N x y z t w) K :=
      onFusionPaths
        (S := Σ p : I, Fin (N y z p))
        (R := fun s => RightPath N x s.1 t w)
        (C := fun s => LeftPath N x s.1 t w)
        (fun s => A x s.1 t w)
        (fun | ⟨p, q, i, j, k⟩ => ⟨⟨p, i⟩, ⟨q, j, k⟩⟩)
        (fun | ⟨p, q, i, j, k⟩ => ⟨⟨p, i⟩, ⟨q, j, k⟩⟩)
    let long₃ : Matrix (FarRight N x y z t w) (MiddleRight N x y z t w) K :=
      onFusionPaths
        (S := Σ q : I, Fin (N x q w))
        (R := fun s => RightPath N y z t s.1)
        (C := fun s => LeftPath N y z t s.1)
        (fun s => A y z t s.1)
        (fun | ⟨p, q, i, j, k⟩ => ⟨⟨q, k⟩, ⟨p, i, j⟩⟩)
        (fun | ⟨p, q, i, j, k⟩ => ⟨⟨q, k⟩, ⟨p, i, j⟩⟩)
    let long₁₂ : Matrix (MiddleRight N x y z t w) (FarLeft N x y z t w) K :=
      long₂ * long₁
    (short₂ * short₁ : Matrix (FarRight N x y z t w) (FarLeft N x y z t w) K) =
      long₃ * long₁₂

theorem main :
    ∀ [Fintype I] [DecidableEq I] [Field K] [IsAlgClosed K]
      (N : I → I → I → ℕ) (u : I) (dual : I → I) (A : AssocMatrices N K),
      IsFusionTable N u dual → UnitNormalized u A → Pentagon A →
      ∀ x y z w : I,
        ∃ B : Matrix (LeftPath N x y z w) (RightPath N x y z w) K,
          B * A x y z w =
              (1 : Matrix (LeftPath N x y z w) (LeftPath N x y z w) K) ∧
          A x y z w * B =
              (1 : Matrix (RightPath N x y z w) (RightPath N x y z w) K) := by
  sorry

end OMA.S_mo_453111
