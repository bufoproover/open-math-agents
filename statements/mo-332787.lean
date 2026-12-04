import Mathlib

/-!
# Category of separated presheaves (over any site)

Source: https://mathoverflow.net/questions/332787/category-of-separated-presheaves-over-any-site
Credit: @bufoproover

On a fixed site, separated presheaves form a reflective full subcategory of
all presheaves. Does reflectivity still hold when the site varies?

Let C have as objects pairs consisting of a site `(B, J)` and a presheaf
`P : Bᵒᵖ ⥤ Type w`. A site is a category equipped with a Grothendieck
topology. The object universe `u`, morphism universe `v`, and presheaf value
universe `w` are arbitrary and fixed throughout C.

A morphism from `((B, J), P)` to `((B', J'), P')` is a pair consisting of
a functor `f : B ⥤ B'` and a natural transformation `P ⟶ f.op ⋙ P'`.
There is no compatibility condition on `f` with either topology.
Composition uses composition of the base functors and composition of the
natural transformations after whiskering the second one by the opposite
of the first base functor.

Take the full subcategory on objects whose presheaf is separated for its
own topology: two sections that agree on every arrow of a covering sieve
are equal. The question asks whether the inclusion of this full subcategory
has a left adjoint, with no requirement that the left adjoint preserve the
underlying site.
-/

namespace OMA.S_mo_332787

open CategoryTheory

def forgetTopology.{v, u} :=
  inducedFunctor
    (fun S : (Σ B : Cat.{v, u}, GrothendieckTopology (↑B : Type u)) => S.1)

def oppositePresheafFibers.{v, u, w} :
    (Cat.{v, u})ᵒᵖ ⥤ Cat.{max u w, max u v (w + 1)} where
  obj B := Cat.of (((↑(B.unop) : Type u)ᵒᵖ ⥤ Type w)ᵒᵖ)
  map f :=
    ((CategoryTheory.Functor.whiskeringLeft _ _ (Type w)).obj
      f.unop.toFunctor.op).op.toCatHom
  map_id _ := by rfl
  map_comp _ _ := by rfl

abbrev SitePresheaves.{v, u, w} :=
  (Grothendieck (forgetTopology.{v, u}.op ⋙ oppositePresheafFibers.{v, u, w}))ᵒᵖ

def separated.{v, u, w} : ObjectProperty SitePresheaves.{v, u, w} :=
  fun X =>
    let S : Σ B : Cat.{v, u}, GrothendieckTopology (↑B : Type u) := X.unop.base.unop
    let P : (↑(S.1) : Type u)ᵒᵖ ⥤ Type w := Opposite.unop X.unop.fiber
    Presieve.IsSeparated S.2 P

theorem main : separated.ι.IsRightAdjoint := by
  sorry

end OMA.S_mo_332787
