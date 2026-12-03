import Mathlib

/-!
# Verdier Quotient a quotient?

Source: https://mathoverflow.net/questions/248753
Credit: @bufoproover

Let C be a triangulated subcategory of a triangulated category D, and let
Q : D ⥤ D/C be the Verdier quotient, constructed as a localization. Is D/C
a quotient category of D in the sense of the Wikipedia article, with Q as
the quotient projection?

Here C is a full subcategory specified by a triangulated object property.
The Verdier projection is the canonical localization at the morphisms
whose cone is isomorphic to an object of C. A quotient in the sense asked
about keeps the objects and identifies parallel morphisms by a congruence
compatible with composition. Since the canonical localization keeps the
objects, it is such a quotient precisely when Q is full: every arrow
Q(X) ⟶ Q(Y) must be the image of an arrow X ⟶ Y. If Q is full, the
congruence identifies exactly the parallel arrows with equal image under Q.

The answer is negative in general: Q need not be full.
-/

namespace OMA.S_mo_248753

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Triangulated

theorem main :
    ¬ (∀ (D : Type*) [Category.{_} D] [Preadditive D]
      [Limits.HasZeroObject D] [HasShift D ℤ]
      [∀ n : ℤ, (shiftFunctor D n).Additive]
      [Pretriangulated D] [IsTriangulated D]
      (C : ObjectProperty D) [C.IsTriangulated], (C.trW.Q).Full) := by
  sorry

end OMA.S_mo_248753
