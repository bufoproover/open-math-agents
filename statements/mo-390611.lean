import Mathlib

/-!
# Ring of global sections of a functor CRing → Set

Source: https://mathoverflow.net/questions/390611
Credit: @bufoproover

Let U : CRing → Set be the forgetful functor. For any functor F : CRing → Set,
let O(F) be the class of natural transformations from F to U. Pointwise ring
operations make O(F) a commutative ring except that its carrier need not be a
set. If F is represented by S, then O(F) is isomorphic to S by the Yoneda
lemma. For schemes, O(F) is the ring of global sections, since U is the
functor of points of the affine line; it is a set for schemes and algebraic
spaces.

Which functors F have O(F) a set? Failing a general classification, the
source asks for one for continuous functors, meaning functors that preserve
small limits, and failing that asks for sufficient conditions.

In the universe formulation, the rings and the values of F have carriers in
Type u, for an arbitrary universe u. Rings are commutative with identity,
including the zero ring, and ring homomorphisms preserve identity. Saying
that O(F) is a set means that its type is equivalent to a type in Type u.

The criterion stated here is that O(F) is a set exactly when F admits a
universal map to a representable functor. This means that there are a ring A
and a natural transformation η : F → Hom(A, −) such that for every ring S
and every natural transformation α : F → Hom(S, −), there is a unique ring
homomorphism f : S → A for which composing η with precomposition by f
gives α.
-/

namespace OMA.S_mo_390611

open CategoryTheory

abbrev HasSmallGlobalSections.{u} (F : CommRingCat.{u} ⥤ Type u) : Prop :=
  Small.{u} (F ⟶ forget CommRingCat.{u})

theorem main :
    ∀ F : CommRingCat ⥤ Type _,
      HasSmallGlobalSections F ↔
        ∃ (A : CommRingCat) (η : F ⟶ coyoneda.obj (Opposite.op A)),
          ∀ (S : CommRingCat) (α : F ⟶ coyoneda.obj (Opposite.op S)),
            ∃! f : S ⟶ A, η ≫ coyoneda.map (Quiver.Hom.op f) = α := by
  sorry

end OMA.S_mo_390611
