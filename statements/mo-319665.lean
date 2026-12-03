import Mathlib

/-!
# Could we form the homotopy category of a dg-category by inverting homotopic invertible morphisms?

Source: https://mathoverflow.net/questions/319665
Credit: @bufoproover

Let k be a field and C a dg-category over k. The category Z⁰(C) has the
same objects as C and the degree-zero cocycles as morphisms. The homotopy
category H⁰(C) has the same objects, and its morphisms from x to y are
Z⁰(C)(x,y) modulo B⁰(C)(x,y), the degree-zero coboundaries.

Let W consist of all morphisms in Z⁰(C) whose classes are isomorphisms in
H⁰(C). Form the ordinary categorical localization W⁻¹Z⁰(C) by inverting W.
The quotient functor induces a natural functor W⁻¹Z⁰(C) → H⁰(C).
Must these categories be equivalent? The negative answer in general is
stated as the negation of the universal assertion that an equivalence of
categories exists, without requiring it to be the natural functor.

A dg-category is taken to be enriched in unbounded, integer-indexed
cochain complexes of k-vector spaces, with differential raising degree
by one and the signed tensor differential. The field and vector-space
carriers use the same Lean universe, independently of the object
universe. A degree-zero cocycle is represented by a cochain map from
the tensor unit, k concentrated in degree zero. Two such maps are
cochain-homotopic precisely when their cocycles differ by the
differential of an element of degree −1.
-/

namespace OMA.S_mo_319665

open CategoryTheory
open scoped HomologicalComplex

abbrev Cochains.{u} (k : Type u) [Field k] :=
  CochainComplex (ModuleCat.{u} k) ℤ

abbrev CycleCat.{u, v} (k : Type u) [Field k] (C : Type v)
    [EnrichedCategory (Cochains k) C] :=
  ForgetEnrichment (Cochains k) C

def boundaryRel.{u, v} (k : Type u) [Field k] (C : Type v)
    [EnrichedCategory (Cochains k) C] : HomRel (CycleCat k C) := by
  intro X Y f g
  let H : Cochains k :=
    EnrichedCategory.Hom (V := Cochains k) (X : C) (Y : C)
  change MonoidalCategoryStruct.tensorUnit (Cochains k) ⟶ H at f g
  exact Nonempty (Homotopy f g)

abbrev HZero.{u, v} (k : Type u) [Field k] (C : Type v)
    [EnrichedCategory (Cochains k) C] :=
  CategoryTheory.Quotient (boundaryRel k C)

def W.{u, v} (k : Type u) [Field k] (C : Type v)
    [EnrichedCategory (Cochains k) C] : MorphismProperty (CycleCat k C) := by
  intro X Y f
  exact IsIso ((CategoryTheory.Quotient.functor (boundaryRel k C)).map f)

theorem main : ¬ (∀ (k : Type*) [Field k] (C : Type*) [EnrichedCategory (Cochains k) C],
    Nonempty ((W k C).Localization ≌ HZero k C)) := by
  sorry

end OMA.S_mo_319665
