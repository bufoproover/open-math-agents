import OMAStatements.S_mo_238660
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.Discrete

open CategoryTheory CategoryTheory.FreeMonoidalCategory OMA.S_mo_238660

namespace OMA.S_mo_238660

theorem normalize_bracketing {A : Type*} (p : FreeMagma A) (n : NormalMonoidalObject A) :
    (tensorBracketing p).normalizeObj n =
      ((orderedFactors p).head :: (orderedFactors p).tail).foldl NormalMonoidalObject.tensor n := by
  induction p generalizing n with
  | ih1 a => rfl
  | ih2 p q hp hq =>
    change (tensorBracketing q).normalizeObj ((tensorBracketing p).normalizeObj n) =
      ((orderedFactors p * orderedFactors q).head :: (orderedFactors p * orderedFactors q).tail).foldl
        NormalMonoidalObject.tensor n
    rw [hp, hq, ← List.foldl_append]
    rfl

theorem eval_bracketing {A S : Type*} [Semigroup S] (f : A → S) (p : FreeMagma A) :
    (projectObj (fun a => (⟨(f a : WithOne S)⟩ : Discrete (WithOne S)))
      (tensorBracketing p)).as = ((FreeMagma.lift f p : S) : WithOne S) := by
  let g : A → Discrete (WithOne S) := fun a => ⟨↑(f a)⟩
  change (projectObj g (tensorBracketing p)).as = ↑(FreeMagma.lift f p)
  induction p with
  | ih1 a => rfl
  | ih2 p q hp hq =>
    change (projectObj g (tensorBracketing p)).as * (projectObj g (tensorBracketing q)).as =
      ↑(FreeMagma.lift f p * FreeMagma.lift f q)
    rw [hp, hq, WithOne.coe_mul]

end OMA.S_mo_238660

theorem OMA.solution : type_of% @OMA.S_mo_238660.main := by
  intro A p q h
  constructor
  · have e : (tensorBracketing p).normalizeObj .unit =
        (tensorBracketing q).normalizeObj .unit := by
      rw [normalize_bracketing, normalize_bracketing, h]
    have e' : (fullNormalize A).obj (tensorBracketing p) =
        (fullNormalize A).obj (tensorBracketing q) := Discrete.ext e
    let i := (fullNormalizeIso A).app (tensorBracketing p)
    let j := (fullNormalizeIso A).app (tensorBracketing q)
    refine ⟨i.hom ≫ inclusion.map (eqToHom e') ≫ j.inv, trivial, ?_⟩
    intro k _
    exact Subsingleton.elim _ _
  · intro S _ f hk
    obtain ⟨k⟩ := hk
    let g : A → Discrete (WithOne S) := fun a => ⟨↑(f a)⟩
    have e : (projectObj g (tensorBracketing p)).as = (projectObj g (tensorBracketing q)).as :=
      Discrete.eq_of_hom ((project g).map k)
    rw [eval_bracketing, eval_bracketing] at e
    exact WithOne.coe_injective e
