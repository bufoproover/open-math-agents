import OMAStatements.S_mo_332787

open CategoryTheory Opposite OMA.S_mo_332787

namespace OMA.S_mo_332787

universe v u w

abbrev SiteBase :=
  InducedCategory Cat.{v, u}
    (fun S : (Σ B : Cat.{v, u}, GrothendieckTopology (↑B : Type u)) => S.1)

def trivialBase (S : SiteBase.{v, u}) : SiteBase.{v, u} := ⟨S.1, ⊥⟩

def trivialObject (X : SitePresheaves.{v, u, w}) : SitePresheaves.{v, u, w} :=
  op ⟨op (trivialBase X.unop.base.unop), X.unop.fiber⟩

lemma trivialObject_separated (X : SitePresheaves.{v, u, w}) : separated (trivialObject X) := by
  exact Presieve.isSheaf_bot.isSeparated

lemma trivialObject_iso (X : SitePresheaves.{v, u, w}) : Nonempty (trivialObject X ≅ X) := by
  let i : trivialBase X.unop.base.unop ≅ X.unop.base.unop :=
    InducedCategory.isoMk (Iso.refl _)
  let j : X.unop ≅ (trivialObject X).unop :=
    Grothendieck.isoMk i.op (Iso.refl _)
  exact ⟨j.op⟩

lemma separated_essSurj : (separated.{v, u, w}).ι.EssSurj := by
  constructor
  intro X
  exact ⟨⟨trivialObject X, trivialObject_separated X⟩, trivialObject_iso X⟩

end OMA.S_mo_332787

theorem OMA.solution : type_of% @OMA.S_mo_332787.main := by
  letI : separated.ι.EssSurj := separated_essSurj
  letI : separated.ι.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  infer_instance
