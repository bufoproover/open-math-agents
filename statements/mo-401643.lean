import Mathlib

/-!
# Does the category of rings embed fully faithfully into the category of 𝔽₁-algebras?

Source: https://mathoverflow.net/questions/401643
Credit: @bufoproover

In the approach considered here, 𝔽₁-vector spaces are pointed sets and
𝔽₁-algebras are commutative monoids with an absorbing zero. Morphisms of
these algebras preserve multiplication, zero, and one.

Does there exist a fully faithful functor from commutative unital rings
to 𝔽₁-algebras? Does one exist from commutative unital semirings instead?
Ring and semiring homomorphisms preserve zero and one, and trivial objects
are allowed. The source and target carriers lie in the same arbitrary
universe.

A fully faithful functor must induce a bijection on every hom-set. It need
not be the forgetful functor that discards addition, and it need not be
injective on objects. The two existence propositions are named separately,
and `main` states a negative answer to each.
-/

namespace OMA.S_mo_401643

open CategoryTheory

abbrev F1Alg.{u} : Type (u + 1) :=
  Bundled (CommMonoidWithZero : Type u → Type u)

def f1AlgCategory.{u} : Category.{u} F1Alg.{u} where
  Hom A B :=
    letI : CommMonoidWithZero A.α := A.str
    letI : CommMonoidWithZero B.α := B.str
    A.α →*₀ B.α
  id A :=
    letI : CommMonoidWithZero A.α := A.str
    MonoidWithZeroHom.id A.α
  comp {A B C} f g :=
    letI : CommMonoidWithZero A.α := A.str
    letI : CommMonoidWithZero B.α := B.str
    letI : CommMonoidWithZero C.α := C.str
    MonoidWithZeroHom.comp g f
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

abbrev RingEmbeddingExists.{u} : Prop :=
  letI : Category.{u} F1Alg.{u} := f1AlgCategory.{u}
  ∃ F : CommRingCat.{u} ⥤ F1Alg.{u}, F.Full ∧ F.Faithful

abbrev SemiringEmbeddingExists.{u} : Prop :=
  letI : Category.{u} F1Alg.{u} := f1AlgCategory.{u}
  ∃ F : CommSemiRingCat.{u} ⥤ F1Alg.{u}, F.Full ∧ F.Faithful

abbrev NegativeAnswers.{u} : Prop :=
  (¬ RingEmbeddingExists.{u}) ∧ (¬ SemiringEmbeddingExists.{u})

theorem main : NegativeAnswers := by
  sorry

end OMA.S_mo_401643
