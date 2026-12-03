import Mathlib

/-!
# Characterization of pseudo monomorphisms and pseudo epimorphisms in Cat

Source: https://mathoverflow.net/questions/321971
Credit: @bufoproover

Is there a known characterization (and possibly a reference) for pseudomono
and pseudoepi in Cat?

For lax-epi, and small categories, the answer is in the paper
On functors which are lax epimorphisms (Adámek, El Bashir, Sobral, Velebil 2001).

Here Cat is the 2-category of small categories, functors, and natural
transformations in a fixed but arbitrary universe. A functor is pseudomonic
if postcomposition with it lifts natural isomorphisms uniquely, and
pseudoepic if precomposition with it lifts natural isomorphisms uniquely.
The tests range over all small categories in the same universe.

The affirmative answer is stated as two characterizations. A functor F
is pseudomonic exactly when it is faithful and every isomorphism between
the images of two objects lifts to an isomorphism between those objects.
It is pseudoepic exactly when the fold from the bicategorical pushout of
the two copies of F to its codomain is an equivalence. The pushout
property uses cocones commuting up to natural isomorphism and all
compatible natural transformations between cocones. The fold is
specified by the cocone with two identity legs and the identity
comparison isomorphism.
-/

namespace OMA.S_mo_321971

open CategoryTheory

def PseudoMono.{u} {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) : Prop :=
  ∀ (X : Type u) [SmallCategory X] (G H : X ⥤ A)
    (e : (G ⋙ F) ≅ (H ⋙ F)),
    ∃! d : G ≅ H, ∀ x : X, F.map (d.hom.app x) = e.hom.app x

def PseudoEpi.{u} {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) : Prop :=
  ∀ (X : Type u) [SmallCategory X] (G H : B ⥤ X)
    (e : (F ⋙ G) ≅ (F ⋙ H)),
    ∃! d : G ≅ H, ∀ a : A, d.hom.app (F.obj a) = e.hom.app a

def IsSelfPushout.{u} {A B P : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory P]
    (F : A ⥤ B) (i j : B ⥤ P) (e : (F ⋙ i) ≅ (F ⋙ j)) : Prop :=
  ∀ (X : Type u) [SmallCategory X],
    (∀ (G H : B ⥤ X) (d : (F ⋙ G) ≅ (F ⋙ H)),
      ∃ (K : P ⥤ X) (l : (i ⋙ K) ≅ G) (r : (j ⋙ K) ≅ H),
        ∀ a : A, l.hom.app (F.obj a) ≫ d.hom.app a =
          K.map (e.hom.app a) ≫ r.hom.app (F.obj a)) ∧
    (∀ (K L : P ⥤ X) (l : (i ⋙ K) ⟶ (i ⋙ L))
        (r : (j ⋙ K) ⟶ (j ⋙ L)),
      (∀ a : A, l.app (F.obj a) ≫ L.map (e.hom.app a) =
        K.map (e.hom.app a) ≫ r.app (F.obj a)) →
      ∃! t : K ⟶ L, (∀ b : B, t.app (i.obj b) = l.app b) ∧
        (∀ b : B, t.app (j.obj b) = r.app b))

theorem main : ∀ {A B : Type _} [SmallCategory A] [SmallCategory B] (F : A ⥤ B),
    (PseudoMono F ↔ F.Faithful ∧
      ∀ a b : A, Function.Surjective (fun e : a ≅ b => F.mapIso e)) ∧
    (PseudoEpi F ↔
      ∃ (P : Type _) (cP : SmallCategory P),
        letI : SmallCategory P := cP
        ∃ (i j : B ⥤ P) (e : (F ⋙ i) ≅ (F ⋙ j)) (K : P ⥤ B)
          (l : (i ⋙ K) ≅ 𝟭 B) (r : (j ⋙ K) ≅ 𝟭 B),
          IsSelfPushout F i j e ∧ K.IsEquivalence ∧
          ∀ a : A, l.hom.app (F.obj a) =
            K.map (e.hom.app a) ≫ r.hom.app (F.obj a)) := by
  sorry

end OMA.S_mo_321971
