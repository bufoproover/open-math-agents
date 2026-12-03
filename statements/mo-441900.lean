import Mathlib

/-!
# Right transferred model structure on the category of algebras in the Grothendieck topos

Source: https://mathoverflow.net/questions/441900
Credit: @bufoproover

Let M be a Grothendieck topos equipped with a model structure, and let T be a
multisorted finitary algebraic theory with set of sorts S. Does the model
structure on M^S transfer to the category of T-algebras in M along the
free–forgetful adjunction? The expected answer is negative: a solution is a
choice of M, its model structure, and T for which the adjunction exists but
there is no right transferred model structure.

A Grothendieck topos is a category equivalent to the category of sheaves of
sets on a small site. A theory is presented as a small category with finite
products and an S-indexed family of objects such that every object is
isomorphic to a finite product of members of the family. The factors are
indexed by Fin n for any natural number n, including the empty product at
n = 0, and sorts may repeat. Algebras are finite-product-preserving functors
from T to M, with natural transformations as morphisms. The forgetful
functor restricts an algebra to its sorts, viewed as a functor from the
discrete category on S.

The site, theory, sorts, sheaf values, and hom-sets of M are small in the
same universe. Model categories have all limits and colimits of small
diagrams in that universe. The model structure on M^S is taken pointwise:
a right transfer must make an algebra morphism a fibration, respectively
a weak equivalence, exactly when its component at every sort is one in M.
-/

namespace OMA.S_mo_441900

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

def IsGrothendieckTopos.{u} (M : Type (u + 1)) [Category.{u} M] : Prop :=
  ∃ (D : Type u) (cD : SmallCategory D),
    letI := cD
    ∃ J : GrothendieckTopology D, Nonempty (M ≌ Sheaf J (Type u))

def GeneratesByFiniteProducts.{u} {S T : Type u} [SmallCategory T]
    [HasFiniteProducts T] (sorts : S → T) : Prop :=
  ∀ X : T, ∃ (n : ℕ) (s : Fin n → S),
    Nonempty (X ≅ (∏ᶜ (fun i : Fin n => sorts (s i))))

abbrev AlgebraObjects.{u} (T : Type u) (M : Type (u + 1))
    [SmallCategory T] [Category.{u} M] : ObjectProperty (T ⥤ M) :=
  fun F => PreservesFiniteProducts F

noncomputable def underlying.{u} (M : Type (u + 1)) [Category.{u} M]
    {S T : Type u} [SmallCategory T] (sorts : S → T) :
    (AlgebraObjects T M).FullSubcategory ⥤ (Discrete S ⥤ M) :=
  (AlgebraObjects T M).ι ⋙
    (Functor.whiskeringLeft (Discrete S) T M).obj (Discrete.functor sorts)

def HasRightTransfer.{u} {A M : Type (u + 1)} [Category.{u} A] [Category.{u} M]
    [ModelCategory M] {S : Type u} (U : A ⥤ (Discrete S ⥤ M)) : Prop :=
  HasLimitsOfSize.{u, u} A ∧ HasColimitsOfSize.{u, u} A ∧
    ∃ model : ModelCategory A,
      letI := model
      ∀ ⦃X Y : A⦄ (f : X ⟶ Y),
        (Fibration f ↔ ∀ s : S, Fibration ((U.map f).app (Discrete.mk s))) ∧
        (WeakEquivalence f ↔ ∀ s : S, WeakEquivalence ((U.map f).app (Discrete.mk s)))

def RightTransferCounterexample.{u} : Prop :=
  ∃ (M : Type (u + 1)) (cM : Category.{u} M),
    letI := cM
    IsGrothendieckTopos M ∧
      ∃ model : ModelCategory M,
        letI := model
        ∃ (S T : Type u) (cT : SmallCategory T),
          letI := cT
          ∃ (hT : HasFiniteProducts T) (sorts : S → T),
            letI := hT
            GeneratesByFiniteProducts sorts ∧
              (underlying M sorts).IsRightAdjoint ∧
              ¬ HasRightTransfer (underlying M sorts)

theorem main : RightTransferCounterexample := by
  sorry

end OMA.S_mo_441900
