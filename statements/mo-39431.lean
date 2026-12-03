import Mathlib

/-!
# The residue class functor from a Frobenius category to its stable category induces a functor on cube-shaped diagrams - is it dense?

Source: https://mathoverflow.net/questions/39431
Credit: @bufoproover

Let E be a Frobenius category: an additive category with a Quillen exact
structure and enough bijective objects. The exact structure specifies the
kernel-cokernel pairs that count as conflations. An object is bijective if it
is both projective with respect to the admissible epimorphisms and injective
with respect to the admissible monomorphisms. Enough means that every object
admits an admissible epimorphism from a bijective object and an admissible
monomorphism into a bijective object.

Let the stable category of E be its factor category modulo the full
subcategory of bijective objects, and let R be the residue class functor.
The stable category has the same objects as E, and two parallel morphisms
have the same residue class if their difference factors through a bijective
object. For complexes over an additive category with the degreewise split
exact structure, R is the canonical functor to the homotopy category.

Let D be Δ₁ × Δ₁ × Δ₁, with Δ₁ the ordered category 0 → 1. Thus D has
vertices in Fin 2 × Fin 2 × Fin 2 and a unique arrow between two vertices
when the first is coordinatewise at most the second. Diagrams of shape D
are covariant functors, and R(D) acts on them by postcomposition with R.

Is R(D) dense, meaning surjective on isomorphism classes, for every
Frobenius category E? In other words, is every cube in the stable category
naturally isomorphic to the image of some strictly commutative cube in E?
The conjectured answer is no: for some Frobenius category there is a stable
cube for which no such strict cube and natural isomorphism exist.
-/

namespace OMA.S_mo_39431

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category C] [Preadditive C]

def admissibleMono (S : ObjectProperty (ShortComplex C)) : MorphismProperty C :=
  fun ⦃X Y⦄ f =>
    ∃ (Z : C) (g : Y ⟶ Z) (w : f ≫ g = 0),
      S { X₁ := X, X₂ := Y, X₃ := Z, f := f, g := g, zero := w }

def admissibleEpi (S : ObjectProperty (ShortComplex C)) : MorphismProperty C :=
  fun ⦃Y Z⦄ g =>
    ∃ (X : C) (f : X ⟶ Y) (w : f ≫ g = 0),
      S { X₁ := X, X₂ := Y, X₃ := Z, f := f, g := g, zero := w }

def IsQuillenExact (S : ObjectProperty (ShortComplex C)) : Prop :=
  (∀ K : ShortComplex C, S K →
    Nonempty (IsLimit (KernelFork.ofι K.f K.zero)) ∧
    Nonempty (IsColimit (CokernelCofork.ofπ K.g K.zero))) ∧
  S.IsClosedUnderIsomorphisms ∧
  (admissibleMono S).IsMultiplicative ∧
  (admissibleEpi S).IsMultiplicative ∧
  (∀ {A B A' : C} (i : A ⟶ B) (f : A ⟶ A'), admissibleMono S i →
    ∃ (B' : C) (g : B ⟶ B') (j : A' ⟶ B'),
      IsPushout i f g j ∧ admissibleMono S j) ∧
  (∀ {A B B' : C} (p : A ⟶ B) (f : B' ⟶ B), admissibleEpi S p →
    ∃ (A' : C) (g : A' ⟶ A) (q : A' ⟶ B'),
      IsPullback g q p f ∧ admissibleEpi S q)

def IsBijectiveObject (S : ObjectProperty (ShortComplex C)) (P : C) : Prop :=
  (∀ {X Y : C} (p : X ⟶ Y), admissibleEpi S p →
    ∀ f : P ⟶ Y, ∃ g : P ⟶ X, g ≫ p = f) ∧
  (∀ {X Y : C} (i : X ⟶ Y), admissibleMono S i →
    ∀ f : X ⟶ P, ∃ g : Y ⟶ P, i ≫ g = f)

def IsFrobenius (S : ObjectProperty (ShortComplex C)) : Prop :=
  IsQuillenExact S ∧
  (∀ X : C, ∃ (P : C) (p : P ⟶ X), IsBijectiveObject S P ∧ admissibleEpi S p) ∧
  (∀ X : C, ∃ (I : C) (i : X ⟶ I), IsBijectiveObject S I ∧ admissibleMono S i)

def stableRel (S : ObjectProperty (ShortComplex C)) : HomRel C :=
  fun ⦃X Y⦄ f g =>
    ∃ (P : C) (a : X ⟶ P) (b : P ⟶ Y), IsBijectiveObject S P ∧ f - g = a ≫ b

abbrev Cube := Fin 2 × Fin 2 × Fin 2

theorem main :
    ¬ (∀ (E : Type*) [Category E] [Preadditive E] [HasFiniteBiproducts E]
      (S : ObjectProperty (ShortComplex E)), IsFrobenius S →
        ∀ F : Cube ⥤ CategoryTheory.Quotient (stableRel S),
          ∃ G : Cube ⥤ E,
            Nonempty ((G ⋙ CategoryTheory.Quotient.functor (stableRel S)) ≅ F)) := by
  sorry

end OMA.S_mo_39431
