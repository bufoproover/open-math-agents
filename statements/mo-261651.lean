import Mathlib

/-!
# Quillen adjunction and properness

Source: https://mathoverflow.net/questions/261651
Credit: @bufoproover

Let L : A ⥤ B be left adjoint to R in a Quillen adjunction of model
categories, with A left proper. Take any span a ← b → c in A whose right leg
b → c is a cofibration. The source observes that its ordinary pushout
a ⊔_b c is a homotopy pushout in A and asks whether the ordinary pushout
L(a) ⊔_{L(b)} L(c) of the image span must be a homotopy pushout in B.
The statement below gives the negative answer: this does not hold in general.

Model categories are taken in the Mathlib sense. The Quillen condition is
that L preserves cofibrations and trivial cofibrations. Left properness
means that pushout along any cofibration preserves weak equivalences.
An ordinary pushout is a homotopy pushout if the canonical comparison from
the pushout of a Reedy-cofibrant replacement is a weak equivalence. For a
span, such a replacement has a cofibrant middle object, two cofibration
legs, and a commuting map to the original span that is a weak equivalence
at each of the three objects. The image span uses L itself, not its derived
functor. No left properness assumption is made on B.
-/

namespace OMA.S_mo_261651

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

def IsLeftProper (C : Type*) [Category.{_} C] [ModelCategory C] : Prop :=
  ∀ {x y : C} (i : x ⟶ y), Cofibration i →
    (weakEquivalences C).IsStableUnderCobaseChangeAlong i

noncomputable def IsHomotopyPushout {C : Type*} [Category.{_} C]
    [ModelCategory C] {a b c : C} (f : b ⟶ a) (g : b ⟶ c) : Prop :=
  ∃ (a' b' c' : C) (f' : b' ⟶ a') (g' : b' ⟶ c')
    (pa : a' ⟶ a) (pb : b' ⟶ b) (pc : c' ⟶ c),
    IsCofibrant b' ∧ Cofibration f' ∧ Cofibration g' ∧
    WeakEquivalence pa ∧ WeakEquivalence pb ∧ WeakEquivalence pc ∧
    f' ≫ pa = pb ≫ f ∧ g' ≫ pc = pb ≫ g ∧
    ∃ k : pushout f' g' ⟶ pushout f g,
      pushout.inl f' g' ≫ k = pa ≫ pushout.inl f g ∧
      pushout.inr f' g' ≫ k = pc ≫ pushout.inr f g ∧
      WeakEquivalence k

theorem main :
    ¬ (∀ (A : Type*) (B : Type*) [Category.{_} A] [Category.{_} B]
      [ModelCategory A] [ModelCategory B] (L : A ⥤ B) (R : B ⥤ A),
      (L ⊣ R) →
      cofibrations A ≤ (cofibrations B).inverseImage L →
      trivialCofibrations A ≤ (trivialCofibrations B).inverseImage L →
      IsLeftProper A →
      ∀ (a b c : A) (f : b ⟶ a) (g : b ⟶ c),
        Cofibration g → IsHomotopyPushout (L.map f) (L.map g)) := by
  sorry

end OMA.S_mo_261651
