import Mathlib

/-!
# Is -1 a sum of Hermitian squares in associative *-envelopes of formally real Jordan algebras?

Source: https://mathoverflow.net/questions/279144
Credit: @bufoproover

Can there exist a formally real unital special Jordan algebra J over ℝ and an
associative *-envelope A of J in which -1 is a finite sum of Hermitian squares?

Here A is a unital associative complex algebra with 1 ≠ 0 and a conjugate-linear
involution that reverses multiplication. The real vector space J is a subspace
of A by restriction of scalars from ℂ to ℝ. It contains the unit of A, consists
of self-adjoint elements, and is closed under the Jordan product
x • y = (xy + yx)/2. The squares for this Jordan product are the ordinary
squares xx in A. Formal reality means that if a finite family in J has sum
of Jordan squares zero, then every member of the family is zero. The envelope
condition means that J generates A as a unital complex *-algebra.

A Hermitian square in A is star(a) * a for any a in A, with no requirement
that a belong to J or be self-adjoint. Both finite sums are indexed by Fin n,
which labels the n terms by 0 through n - 1. Lengths are natural numbers;
the empty sum is zero and hence cannot witness the equality with -1.
-/

namespace OMA.S_mo_279144

open scoped BigOperators

theorem main :
    ∃ (A : Type*) (rA : Ring A),
      letI : Ring A := rA
      ∃ (cA : Algebra ℂ A) (sA : StarRing A),
        letI : Algebra ℂ A := cA
        letI : StarRing A := sA
        ∃ hA : StarModule ℂ A,
          letI : StarModule ℂ A := hA
          letI : Module ℝ A := Module.compHom A (algebraMap ℝ ℂ)
          Nontrivial A ∧
            ∃ J : Submodule ℝ A,
              (1 : A) ∈ J ∧
              (∀ x : J, IsSelfAdjoint (x : A)) ∧
              (∀ x y : A, x ∈ J → y ∈ J →
                (1 / 2 : ℝ) • (x * y + y * x) ∈ J) ∧
              (∀ (n : ℕ) (x : Fin n → J),
                (∑ i, (x i : A) * (x i : A)) = 0 → ∀ i, x i = 0) ∧
              StarAlgebra.adjoin ℂ (J : Set A) = ⊤ ∧
              (∃ (n : ℕ) (a : Fin n → A),
                (∑ i, star (a i) * a i) = (-1 : A)) := by
  sorry

end OMA.S_mo_279144
