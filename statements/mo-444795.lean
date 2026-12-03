import Mathlib

/-!
# Is totality a (large) cocompleteness condition?

Source: https://mathoverflow.net/questions/444795
Credit: @bufoproover

A locally small category `A` is total if its Yoneda embedding into the
category of all set-valued presheaves on `A` has a left adjoint. Is there
a single class `Φ` of weights, independent of `A`, such that a locally
small category is total exactly when it is `Φ`-cocomplete? A weight is
a presheaf `W` on a category `K`, with no smallness requirement on `K`
and with class-valued presheaves allowed. A category is `Φ`-cocomplete
if for every weight `W` in `Φ` and every diagram `D : K ⥤ A`, the
weighted colimit of `D` by `W` exists in `A`. The statement below gives
the negative answer.

Small sets are modeled by `Type u`. The ambient universe
`max (u + 1) v` accommodates the objects and morphisms of the categories
and the values of the weights, with smaller data allowed via universe
lifts. Local smallness means that the hom types have representatives in
`Type u`, and `shrinkYoneda` uses these representatives to give the
set-valued Yoneda embedding. The weighted colimit is the ordinary
colimit of `D` pulled back along the projection from the opposite of
the category of elements of `W` to `K`. Its vertex must belong to `A`;
in particular, for the category of small sets the vertex must be a small
set even when the weight or its domain is large.
-/

namespace OMA.S_mo_444795

open CategoryTheory CategoryTheory.Limits

abbrev TotalityCharacterizedByWeights.{u, v} : Prop :=
  ∃ Φ : (∀ (K : Type (max (u + 1) v)) [Category.{max (u + 1) v} K],
      (Kᵒᵖ ⥤ Type (max (u + 1) v)) → Prop),
    ∀ (A : Type (max (u + 1) v)) [Category.{max (u + 1) v} A] [LocallySmall.{u} A],
      (∀ (K : Type (max (u + 1) v)) [Category.{max (u + 1) v} K]
        (W : Kᵒᵖ ⥤ Type (max (u + 1) v)), Φ K W →
          ∀ D : K ⥤ A, HasColimit ((CategoryOfElements.π W).leftOp ⋙ D)) ↔
        (shrinkYoneda : A ⥤ (Aᵒᵖ ⥤ Type u)).IsRightAdjoint

theorem main : ¬ TotalityCharacterizedByWeights := by
  sorry

end OMA.S_mo_444795
