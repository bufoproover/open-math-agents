import Mathlib

/-!
# Ring theoretic characterisation of symmetric algebras

Source: https://mathoverflow.net/questions/289045
Credit: @bufoproover

Let `k` be any finite field and `A` any finite-dimensional associative unital
`k`-algebra, not necessarily commutative. The question asks whether the
following direction of the infinite-field criterion also holds over finite
fields: if `top(A)` and `soc(A)` are isomorphic as `A`-bimodules and `[A,A]`
contains no nonzero right ideal of `A`, then `A` is symmetric.

Here `top(A)` is `A/J(A)`, where `J(A)` is the Jacobson radical, and `soc(A)`
is the socle of the right regular module, the sum of all minimal nonzero
right ideals. Both carry the natural left and right multiplication actions.
The bimodule isomorphism is expressed as a `k`-linear equivalence preserving
both actions, tested on representatives in `A`. Right ideals are represented
as left ideals of the opposite ring. The subspace `[A,A]` is the `k`-linear
span of `xy - yx` for all `x,y` in `A`.

Symmetry means that `A` admits a nondegenerate symmetric `k`-bilinear form
`β` satisfying `β (xy) z = β x (yz)` for all `x,y,z` in `A`.
-/

namespace OMA.S_mo_289045

noncomputable def rightSocle (k : Type*) (A : Type*) [Field k] [Ring A]
    [Algebra k A] : Submodule k A :=
  (Submodule.restrictScalars k (sSup {I : Ideal Aᵐᵒᵖ | IsAtom I})).comap
    (MulOpposite.opLinearEquiv k : A ≃ₗ[k] Aᵐᵒᵖ).toLinearMap

def topIsSocle (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A] : Prop :=
  let J : Submodule k A := Submodule.restrictScalars k (Ring.jacobson A)
  ∃ e : (A ⧸ J) ≃ₗ[k] rightSocle k A,
    ∀ a x b : A,
      (e (J.mkQ (a * x * b)) : A) = a * (e (J.mkQ x) : A) * b

def commutatorSpan (k : Type*) (A : Type*) [Field k] [Ring A]
    [Algebra k A] : Submodule k A :=
  Submodule.span k {z : A | ∃ x y : A, z = x * y - y * x}

theorem main :
    ∀ (k : Type*) (A : Type*) [Field k] [Finite k] [Ring A] [Algebra k A]
      [FiniteDimensional k A],
      topIsSocle k A →
      (∀ I : Ideal Aᵐᵒᵖ,
        (∀ x : A, MulOpposite.op x ∈ I → x ∈ commutatorSpan k A) → I = ⊥) →
      ∃ β : LinearMap.BilinForm k A,
        β.Nondegenerate ∧ β.IsSymm ∧
          ∀ x y z : A, β (x * y) z = β x (y * z) := by
  sorry

end OMA.S_mo_289045
