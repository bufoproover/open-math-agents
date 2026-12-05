import Mathlib

/-!
# extending local modules to global modules

Source: https://mathoverflow.net/questions/37964
Credit: @bufoproover

For an arbitrary scheme `X` and any point `x` of `X`, does the stalk functor
`QCoh(X) ⥤ Mod(𝒪_{X,x})`, sending `M` to `M_x`, have a functorial right
inverse? In other words, can each `𝒪_{X,x}`-module `N` be extended to a
quasi-coherent `𝒪_X`-module `F(N)` with `F(N)_x ≅ N` naturally in `N`?

The first edit asks the stronger open-restriction question: for every open
subset `U` of `X`, does restriction `QCoh(X) ⥤ QCoh(U)` have a functorial
right inverse? No quasi-separatedness assumption on `X` or quasi-compactness
assumption on the inclusion of `U` is imposed.

Both questions are stated affirmatively. A right inverse is required only up
to natural isomorphism with the identity, not by strict equality or by an
adjunction. The module categories use all module homomorphisms, and module
carriers are taken in the universe of the scheme. Each `QCoh` is the full
subcategory of quasi-coherent modules, and `U` has its open subscheme structure.

The stalk functor is implemented by pullback along `Spec 𝒪_{X,x} ⟶ X`
followed by global sections as an `𝒪_{X,x}`-module. This computes the stalk
since the closed point of `Spec 𝒪_{X,x}` has the whole spectrum as its only
open neighborhood and the canonical map induces an isomorphism on its local ring.
-/

namespace OMA.S_mo_37964

open AlgebraicGeometry CategoryTheory

abbrev quasiCoherent (X : Scheme) : ObjectProperty X.Modules :=
  SheafOfModules.isQuasicoherent X.ringCatSheaf

abbrev QCoh (X : Scheme) := (quasiCoherent X).FullSubcategory

noncomputable def stalkFunctor (X : Scheme) (x : X) :
    QCoh X ⥤ ModuleCat (X.presheaf.stalk x) :=
  (quasiCoherent X).ι ⋙
    Scheme.Modules.pullback (X.fromSpecStalk x) ⋙
    moduleSpecΓFunctor (R := X.presheaf.stalk x)

noncomputable def restrictFunctor (X : Scheme) (U : X.Opens) :
    QCoh X ⥤ QCoh (U : Scheme) :=
  (quasiCoherent (U : Scheme)).lift
    ((quasiCoherent X).ι ⋙ Scheme.Modules.restrictFunctor U.ι) (by
      intro M
      letI : SheafOfModules.IsQuasicoherent M.obj := M.property
      change SheafOfModules.IsQuasicoherent
        ((Scheme.Modules.restrictFunctor U.ι).obj M.obj)
      exact Scheme.Modules.isQuasicoherent_restrictFunctor U.ι M.obj)

theorem main :
    ∀ (X : Scheme),
      (∀ (x : X),
        ∃ F : ModuleCat (X.presheaf.stalk x) ⥤ QCoh X,
          Nonempty (F ⋙ stalkFunctor X x ≅ 𝟭 (ModuleCat (X.presheaf.stalk x)))) ∧
      (∀ (U : X.Opens),
        ∃ F : QCoh (U : Scheme) ⥤ QCoh X,
          Nonempty (F ⋙ restrictFunctor X U ≅ 𝟭 (QCoh (U : Scheme)))) := by
  sorry

end OMA.S_mo_37964
