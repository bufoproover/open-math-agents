import Mathlib

/-!
# Is the secondary Euler characteristic a categorical trace?

Source: https://mathoverflow.net/questions/379144
Credit: @bufoproover

Let k be a field and X a cochain complex whose cohomology groups Hⁿ(X)
are finite-dimensional over k and vanish in all but finitely many degrees
n ∈ ℤ. Its ordinary Euler characteristic, the sum of (-1)ⁿ dimₖ Hⁿ(X),
is the categorical trace of the identity of X in the derived category of
k-vector spaces. The secondary Euler characteristic χ₂(X) is the sum of
(-1)ⁿ n dimₖ Hⁿ(X). Is the secondary Euler characteristic, and likewise
each higher Euler characteristic, a categorical trace?

For weight order j ≥ 1, replace n by the generalized integer binomial
coefficient binom(n,j), including for negative n. Order 1 gives χ₂.
The sum is taken over any finite set containing all degrees with nonzero
cohomology.

The affirmative statement asks for an endomorphism of X in the derived
category inducing multiplication by binom(n,j) on Hⁿ(X). Its trace is
computed in the graded cohomology model, where tensor products are graded
by total degree and the symmetry on degrees i and l is the ordinary swap
multiplied by (-1)^(i*l). The trace is the composite of coevaluation, the
endomorphism tensored with the identity on the dual, the symmetry, and
evaluation. The integer Euler characteristic is compared with the trace
via the map ℤ → k, also in positive characteristic.
-/

namespace OMA.S_mo_379144

open CategoryTheory
open scoped MonoidalCategory

abbrev VectorSpaces.{u} (k : Type u) [Field k] := ModuleCat.{u} k

def traceWithPairing {C : Type*} [Category C] [MonoidalCategory C]
    {V W : C} (p : ExactPairing V W) (swap : V ⊗ W ≅ W ⊗ V) (f : V ⟶ V) :
    (𝟙_ C) ⟶ (𝟙_ C) :=
  letI := p
  ExactPairing.coevaluation V W ≫ (f ▷ W) ≫ swap.hom ≫ ExactPairing.evaluation V W

theorem main :
    ∀ (k : Type*) [Field k],
    letI := HasDerivedCategory.standard (VectorSpaces k)
    letI : MonoidalCategory (GradedObject ℤ (VectorSpaces k)) := by
      first
      | exact GradedObject.monoidalCategory
      | exact GradedObject.monoidalCategory (I := ℤ) (C := VectorSpaces k)
      | infer_instance
    ∃ s : SymmetricCategory (GradedObject ℤ (VectorSpaces k)),
      let braid := @BraidedCategory.braiding
        (GradedObject ℤ (VectorSpaces k)) _ _ s.toBraidedCategory
      (∀ (A B : GradedObject ℤ (VectorSpaces k)) (i l n : ℤ) (h : i + l = n),
        GradedObject.Monoidal.ιTensorObj A B i l n h ≫ (braid A B).hom n =
          ((-1 : ℤ) ^ (i * l).natAbs) •
            ((BraidedCategory.braiding (A i) (B l)).hom ≫
              GradedObject.Monoidal.ιTensorObj B A l i n ((add_comm l i).trans h))) ∧
      ∀ X : DerivedCategory (VectorSpaces k),
        let V : GradedObject ℤ (VectorSpaces k) := fun n =>
          (DerivedCategory.homologyFunctor (VectorSpaces k) n).obj X
        (∀ n : ℤ, Module.Finite k ↥(V n)) →
        ∀ (S : Finset ℤ), (∀ n : ℤ, n ∉ S → Limits.IsZero (V n)) →
        ∀ (j : ℕ), 0 < j →
          ∃ (f : X ⟶ X) (W : GradedObject ℤ (VectorSpaces k))
            (p : ExactPairing V W),
            let g : V ⟶ V := fun n =>
              (DerivedCategory.homologyFunctor (VectorSpaces k) n).map f
            (∀ n : ℤ, g n = Ring.choose n j • 𝟙 (V n)) ∧
            (∀ n : ℤ, (traceWithPairing p (braid V W) g) n =
              (S.sum fun i => (-1 : ℤ) ^ i.natAbs * Ring.choose i j *
                (Module.finrank k ↥(V i) : ℤ)) •
                𝟙 ((𝟙_ (GradedObject ℤ (VectorSpaces k))) n)) := by
  sorry

end OMA.S_mo_379144
