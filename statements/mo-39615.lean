import Mathlib

/-!
# The Mapping Cylinder of a Pullback Square

Source: https://mathoverflow.net/questions/39615
Credit: @bufoproover

Suppose the square with horizontal maps `f : X → Y` and `g : A → B`
and vertical maps `q : X → A` and `p : Y → B` is a pullback, and both
`q` and `p` are Hurewicz fibrations. Is the induced map `m : M → N`
from the mapping cylinder of `f` to the mapping cylinder of `g` also
a Hurewicz fibration? The theorem states the proposed affirmative answer
in ordinary topological spaces, with no closed-image hypothesis on `g`
and no compactly generated replacement.

The interval `I` is the closed real interval `[0,1]` with its subspace
topology. The mapping cylinder of `f` is the quotient of the disjoint
union of `X × I` and `Y` obtained by identifying `(x, 0)` with `f x`.
The map `m` is induced by `(x, t) ↦ (q x, t)` on `X × I` and by `p`
on `Y`. All products carry the ordinary product topology.

A Hurewicz fibration has the exact homotopy lifting property for every
parameter space `Z` in the ambient universe: every continuous homotopy
on `Z × I` with a prescribed continuous lift at time `0` admits a
continuous lift on `Z × I` that agrees with the prescribed lift at
time `0`. The weak covering homotopy property alone does not suffice.
-/

namespace OMA.S_mo_39615

open CategoryTheory CategoryTheory.Limits

abbrev Cylinder.{u} (Z : TopCat.{u}) : TopCat.{u} :=
  TopCat.of (Z × ↥unitInterval)

noncomputable def atZero.{u} (Z : TopCat.{u}) : Z ⟶ Cylinder Z :=
  TopCat.ofHom
    ⟨fun z : Z => (z, (0 : ↥unitInterval)), continuous_id.prodMk continuous_const⟩

noncomputable def cylinderMap.{u} {X A : TopCat.{u}} (q : X ⟶ A) :
    Cylinder X ⟶ Cylinder A :=
  TopCat.ofHom
    ⟨fun z : X × ↥unitInterval => (q.hom z.1, z.2),
      (q.hom.continuous.comp continuous_fst).prodMk continuous_snd⟩

def IsHurewiczFibration.{u} {E D : TopCat.{u}} (r : E ⟶ D) : Prop :=
  ∀ Z : TopCat.{u}, HasLiftingProperty (atZero Z) r

noncomputable def MappingCylinder.{u} {X Y : TopCat.{u}} (f : X ⟶ Y) :
    TopCat.{u} :=
  pushout (atZero X) f

noncomputable def mappingCylinderMap.{u} {X Y A B : TopCat.{u}}
    {f : X ⟶ Y} {g : A ⟶ B} (q : X ⟶ A) (p : Y ⟶ B)
    (h : f ≫ p = q ≫ g) : MappingCylinder f ⟶ MappingCylinder g :=
  show pushout (atZero X) f ⟶ pushout (atZero A) g from
    pushout.desc
      (cylinderMap q ≫ pushout.inl (atZero A) g)
      (p ≫ pushout.inr (atZero A) g)
      (by
        have hz : atZero X ≫ cylinderMap q = q ≫ atZero A := rfl
        calc
          atZero X ≫ (cylinderMap q ≫ pushout.inl (atZero A) g) =
              q ≫ (atZero A ≫ pushout.inl (atZero A) g) := by
                simp only [← Category.assoc, hz]
          _ = q ≫ (g ≫ pushout.inr (atZero A) g) := by
                rw [pushout.condition]
          _ = f ≫ (p ≫ pushout.inr (atZero A) g) := by
                simp only [← Category.assoc, h])

theorem main :
    ∀ (X Y A B : TopCat.{_}) (f : X ⟶ Y) (g : A ⟶ B) (q : X ⟶ A) (p : Y ⟶ B)
      (sq : IsPullback f q p g),
      IsHurewiczFibration q → IsHurewiczFibration p →
        IsHurewiczFibration (mappingCylinderMap q p sq.w) := by
  sorry

end OMA.S_mo_39615
