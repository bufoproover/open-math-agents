import Mathlib

/-!
# Need to know if a certain full subcategory of Top is cartesian closed

Source: https://mathoverflow.net/questions/358772
Credit: @bufoproover

Consider the full subcategory of Top on the spaces X such that, for every subset
A of X, A is closed in X if and only if A ∩ K is closed in K for every subspace
K of X for which every open cover has a countable subcover. This is the
Lindelöf condition, which the source calls countably compact. Each K has the
induced topology, and A ∩ K is represented by the preimage of A under the
subtype inclusion. No separation axiom is imposed, and morphisms are all
continuous maps between the qualifying spaces.

Is this full subcategory cartesian closed? The statement gives the negative
answer: the subcategory does not admit finite products for which product with
each object has a right adjoint. The products and adjoints are taken in the
full subcategory itself.
-/

namespace OMA.S_mo_358772

open CategoryTheory

def closednessTest.{u} : ObjectProperty TopCat.{u} := fun X =>
  ∀ A : Set X, IsClosed A ↔
    ∀ K : Set X, LindelofSpace ↥K →
      IsClosed (Set.preimage (Subtype.val : ↥K → X) A)

def CartesianClosed.{v, u} (C : Type u) [Category.{v} C] : Prop :=
  ∃ h : CartesianMonoidalCategory C,
    letI : CartesianMonoidalCategory C := h
    Nonempty (MonoidalClosed C)

theorem main : ¬ CartesianClosed (ObjectProperty.FullSubcategory closednessTest) := by
  sorry

end OMA.S_mo_358772
