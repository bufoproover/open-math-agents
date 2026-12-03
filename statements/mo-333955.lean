import Mathlib

/-!
# Is every Grothendieck category with a generator a category of sheaves?

Source: https://mathoverflow.net/questions/333955
Credit: @bufoproover

The Gabriel–Popescu theorem represents every Grothendieck category with a
generator as a left exact localization of a module category. Given a
Grothendieck category C with a generator, the question asks:

1. Is there a Grothendieck topos X such that C is equivalent to the category
   of abelian group objects in X?
2. Is there a ringed Grothendieck topos (X, O) such that C is equivalent to
   the category of O-modules?
3. Is there such a representation as in (2) with (X, O) locally ringed?

The statement gives a negative answer to each of the three universal questions.

Small sets, hom sets of C, and the objects and arrows of a presenting site
are taken in universe u. The objects of C lie in universe max (u + 1) v.
The Grothendieck abelian hypothesis includes the existence of a generator.
Every small site is allowed. On a presentation (D, J), abelian group objects
are represented by sheaves of abelian groups, and internal modules by sheaves
of modules. Rings in (2) are associative and unital, not necessarily
commutative, and modules are unital left modules. In (3) the ring is
commutative. If zero and one agree over U, the empty sieve must cover U.
For each section x over U, there must be a covering sieve on whose arrows
the restriction of either x or 1 - x is a unit. The choice may vary with
the arrow. The required equivalences are equivalences of categories.
-/

namespace OMA.S_mo_333955

open CategoryTheory

def IsLocallyRinged.{u} {D : Type u} [SmallCategory D]
    {J : GrothendieckTopology D} (R : Sheaf J RingCat.{u}) : Prop :=
  (∀ (U : D) (x y : R.obj.obj (Opposite.op U)), x * y = y * x) ∧
  (∀ U : D, (0 : R.obj.obj (Opposite.op U)) = 1 → (⊥ : Sieve U) ∈ J U) ∧
  (∀ (U : D) (x : R.obj.obj (Opposite.op U)),
    ∃ S : Sieve U, S ∈ J U ∧
      ∀ (V : D) (f : V ⟶ U), S.arrows f →
        let y := RingCat.Hom.hom (R.obj.map f.op) x
        IsUnit y ∨ IsUnit (1 - y))

def NoUniversalSheafRepresentations.{u, v} : Prop :=
  (¬ (∀ (C : Type (max (u + 1) v)) [Category.{u} C] [Abelian C]
      [IsGrothendieckAbelian.{u} C],
    ∃ (D : Type u) (d : SmallCategory D),
      letI : SmallCategory D := d
      ∃ J : GrothendieckTopology D, Nonempty (C ≌ Sheaf J AddCommGrpCat.{u}))) ∧
  (¬ (∀ (C : Type (max (u + 1) v)) [Category.{u} C] [Abelian C]
      [IsGrothendieckAbelian.{u} C],
    ∃ (D : Type u) (d : SmallCategory D),
      letI : SmallCategory D := d
      ∃ (J : GrothendieckTopology D) (R : Sheaf J RingCat.{u}),
        Nonempty (C ≌ SheafOfModules.{u} R))) ∧
  (¬ (∀ (C : Type (max (u + 1) v)) [Category.{u} C] [Abelian C]
      [IsGrothendieckAbelian.{u} C],
    ∃ (D : Type u) (d : SmallCategory D),
      letI : SmallCategory D := d
      ∃ (J : GrothendieckTopology D) (R : Sheaf J RingCat.{u}),
        IsLocallyRinged R ∧ Nonempty (C ≌ SheafOfModules.{u} R)))

theorem main : NoUniversalSheafRepresentations.{_, _} := by
  sorry

end OMA.S_mo_333955
