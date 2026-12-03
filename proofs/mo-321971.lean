import OMAStatements.S_mo_321971

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_321971

universe u
variable {A B : Type u} [SmallCategory A] [SmallCategory B] {F : A ⥤ B}

lemma mono_obj (h : PseudoMono F) (a b : A) (e : F.obj a ≅ F.obj b) :
    ∃! p : a ≅ b, F.mapIso p = e := by
  let X := Discrete (ULift.{u} Unit)
  let x : X := ⟨⟨()⟩⟩
  let G := (Functor.const X).obj a
  let H := (Functor.const X).obj b
  let E : (G ⋙ F) ≅ (H ⋙ F) := NatIso.ofComponents (fun _ => e) (by
    intro i j f
    simp [G, H])
  obtain ⟨d, hd, hu⟩ := h X G H E
  refine ⟨d.app x, Iso.ext (hd x), ?_⟩
  intro p hp
  let D : G ≅ H := (Functor.const X).mapIso p
  have hD : D = d := hu D (fun _ => congrArg Iso.hom hp)
  exact congrArg (fun q : G ≅ H => q.app x) hD

lemma mono_character (F : A ⥤ B) : PseudoMono F ↔ F.Faithful ∧
    ∀ a b : A, Function.Surjective (fun e : a ≅ b => F.mapIso e) := by
  constructor
  · intro h
    refine ⟨⟨?_⟩, fun a b e => (mono_obj h a b e).exists⟩
    intro a b f g hfg
    let X := AsSmall.{u} WalkingParallelPair
    let G : X ⥤ A := AsSmall.down ⋙ parallelPair f f
    let H : X ⥤ A := AsSmall.down ⋙ parallelPair g g
    let E : (G ⋙ F) ≅ (H ⋙ F) := NatIso.ofComponents (fun x =>
      Iso.refl ((G ⋙ F).obj x)) (by
      rintro ⟨x⟩ ⟨y⟩ ⟨k⟩
      change WalkingParallelPairHom x y at k
      change F.map ((parallelPair f f).map k) ≫ 𝟙 _ = 𝟙 _ ≫ F.map ((parallelPair g g).map k)
      rw [Category.comp_id, Category.id_comp]
      cases k with
      | left => exact hfg
      | right => exact hfg
      | id => rfl)
    obtain ⟨d, hd, _⟩ := h X G H E
    let x : X := ⟨WalkingParallelPair.zero⟩
    let y : X := ⟨WalkingParallelPair.one⟩
    have hx : d.app x = Iso.refl a :=
      (mono_obj h a a (Iso.refl _)).unique (Iso.ext (hd x)) (by simp)
    have hy : d.app y = Iso.refl b :=
      (mono_obj h b b (Iso.refl _)).unique (Iso.ext (hd y)) (by simp)
    have hn := d.hom.naturality (show x ⟶ y from ⟨WalkingParallelPairHom.left⟩)
    change f ≫ (d.app y).hom = (d.app x).hom ≫ g at hn
    rw [hx, hy] at hn
    exact (Category.comp_id f).symm.trans (hn.trans (Category.id_comp g))
  · rintro ⟨hf, hs⟩ X _ G H e
    letI := hf
    choose p hp using fun x => hs (G.obj x) (H.obj x) (e.app x)
    have hp' (x : X) : F.map (p x).hom = e.hom.app x := congrArg Iso.hom (hp x)
    let D : G ≅ H := NatIso.ofComponents p (by
      intro x y f
      apply F.map_injective
      simpa only [Functor.map_comp, hp', ← Functor.comp_map] using e.hom.naturality f)
    refine ⟨D, hp', ?_⟩
    intro q hq
    apply Iso.ext
    ext x
    exact F.map_injective ((hq x).trans (hp' x).symm)

lemma epi_iso_ext (h : PseudoEpi F) {X : Type u} [SmallCategory X]
    {G H : B ⥤ X} {p q : G ≅ H}
    (w : ∀ a : A, p.hom.app (F.obj a) = q.hom.app (F.obj a)) : p = q :=
  (h X G H (Functor.isoWhiskerLeft F q)).unique w (fun _ => rfl)

def arrowTest {X : Type u} [SmallCategory X] {G H : B ⥤ X} (p : G ⟶ H) : B ⥤ Arrow X where
  obj b := Arrow.mk (p.app b)
  map f := Arrow.homMk' (G.map f) (H.map f) (p.naturality f)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

lemma epi_trans_ext (h : PseudoEpi F) {X : Type u} [SmallCategory X]
    {G H : B ⥤ X} {p q : G ⟶ H} (w : ∀ a : A, p.app (F.obj a) = q.app (F.obj a)) : p = q := by
  let E : (F ⋙ arrowTest p) ≅ (F ⋙ arrowTest q) := NatIso.ofComponents (fun a =>
    Arrow.isoMk' _ _ (Iso.refl _) (Iso.refl _) (by simpa using (w a).symm)) (by
      intro a b f
      ext <;> simp [arrowTest])
  obtain ⟨d, hd, _⟩ := h (Arrow X) (arrowTest p) (arrowTest q) E
  let dl : G ≅ G := Functor.isoWhiskerRight d Arrow.leftFunc
  let dr : H ≅ H := Functor.isoWhiskerRight d Arrow.rightFunc
  have hl : dl = Iso.refl G := epi_iso_ext h (fun a => congrArg Arrow.Hom.left (hd a))
  have hr : dr = Iso.refl H := epi_iso_ext h (fun a => congrArg Arrow.Hom.right (hd a))
  ext b
  have hw := (d.hom.app b).w
  change dl.hom.app b ≫ q.app b = p.app b ≫ dr.hom.app b at hw
  simpa [hl, hr] using hw.symm

lemma epi_self (h : PseudoEpi F) : IsSelfPushout F (𝟭 B) (𝟭 B) (Iso.refl (F ⋙ 𝟭 B)) := by
  intro X _
  constructor
  · intro G H d
    obtain ⟨p, hp, _⟩ := h X G H d
    refine ⟨G, G.leftUnitor, G.leftUnitor ≪≫ p, ?_⟩
    intro a
    simpa using (hp a).symm
  · intro K L l r w
    let l' : K ⟶ L := K.leftUnitor.inv ≫ l ≫ L.leftUnitor.hom
    let r' : K ⟶ L := K.leftUnitor.inv ≫ r ≫ L.leftUnitor.hom
    have hl (b : B) : l'.app b = l.app b := by simp [l']
    have hr (b : B) : r'.app b = r.app b := by simp [r']
    have heq : l' = r' := epi_trans_ext h (fun a => by
      rw [hl, hr]
      simpa using w a)
    refine ⟨l', ⟨hl, fun b => (congrArg (fun t : K ⟶ L => t.app b) heq).trans (hr b)⟩, ?_⟩
    intro t ht
    ext b
    exact (ht.1 b).trans (hl b).symm

lemma fold_slide {P X : Type u} [SmallCategory P] [SmallCategory X]
    {i j : B ⥤ P} {K : P ⥤ B} (l : (i ⋙ K) ≅ 𝟭 B) (r : (j ⋙ K) ≅ 𝟭 B)
    (G H : B ⥤ X) {b : B} {f : i.obj b ⟶ j.obj b}
    (hf : K.map f = l.hom.app b ≫ r.inv.app b) (x y : G.obj b ⟶ H.obj b) :
    (G.map (l.hom.app b) ≫ x ≫ H.map (l.inv.app b)) ≫ (K ⋙ H).map f =
      (K ⋙ G).map f ≫ (G.map (r.hom.app b) ≫ y ≫ H.map (r.inv.app b)) ↔ x = y := by
  simp only [Functor.comp_map, hf, Functor.map_comp, Category.assoc]
  have h₁ : H.map (l.inv.app b) ≫ H.map (l.hom.app b) = 𝟙 _ := by
    rw [← H.map_comp, l.inv_hom_id_app, H.map_id]
  have h₂ : G.map (r.inv.app b) ≫ G.map (r.hom.app b) = 𝟙 _ := by
    rw [← G.map_comp, r.inv_hom_id_app, G.map_id]
  rw [← Category.assoc (H.map (l.inv.app b)), h₁, Category.id_comp,
      ← Category.assoc (G.map (r.inv.app b)), h₂, Category.id_comp, cancel_epi, cancel_mono]

lemma epi_of_fold {P : Type u} [SmallCategory P] {i j : B ⥤ P}
    {e : (F ⋙ i) ≅ (F ⋙ j)} {K : P ⥤ B} [K.IsEquivalence]
    (l : (i ⋙ K) ≅ 𝟭 B) (r : (j ⋙ K) ≅ 𝟭 B)
    (hs : IsSelfPushout F i j e)
    (hc : ∀ a : A, l.hom.app (F.obj a) = K.map (e.hom.app a) ≫ r.hom.app (F.obj a)) :
    PseudoEpi F := by
  let ff := (Functor.FullyFaithful.ofFullyFaithful K).whiskeringRight B
  let p : i ≅ j := ff.preimageIso (l ≪≫ r.symm)
  have hp (b : B) : K.map (p.hom.app b) = l.hom.app b ≫ r.inv.app b :=
    congrArg (fun t : (i ⋙ K) ⟶ (j ⋙ K) => t.app b) (ff.map_preimage (l ≪≫ r.symm).hom)
  have hc' (a : A) : K.map (e.hom.app a) = l.hom.app (F.obj a) ≫ r.inv.app (F.obj a) := by
    rw [hc a, Category.assoc, r.hom_inv_id_app]
    exact (Category.comp_id (K.map (e.hom.app a))).symm
  have hpe (a : A) : p.hom.app (F.obj a) = e.hom.app a :=
    K.map_injective ((hp _).trans (hc' a).symm)
  intro X _ G H d
  obtain ⟨T, L, R, hT⟩ := (hs X).1 G H d
  let D : G ≅ H := L.symm ≪≫ Functor.isoWhiskerRight p T ≪≫ R
  have hD (a : A) : D.hom.app (F.obj a) = d.hom.app a := by
    change L.inv.app (F.obj a) ≫ T.map (p.hom.app (F.obj a)) ≫ R.hom.app (F.obj a) = _
    rw [hpe]
    simpa only [Category.assoc, Iso.inv_hom_id_app_assoc] using
      congrArg (fun f => L.inv.app (F.obj a) ≫ f) (hT a).symm
  refine ⟨D, hD, ?_⟩
  intro q hq
  let L' : (i ⋙ (K ⋙ G)) ⟶ (i ⋙ (K ⋙ H)) :=
    Functor.whiskerRight l.hom G ≫ q.hom ≫ Functor.whiskerRight l.inv H
  let R' : (j ⋙ (K ⋙ G)) ⟶ (j ⋙ (K ⋙ H)) :=
    Functor.whiskerRight r.hom G ≫ D.hom ≫ Functor.whiskerRight r.inv H
  obtain ⟨t, ⟨htl, htr⟩, _⟩ := (hs X).2 (K ⋙ G) (K ⋙ H) L' R' (fun a =>
    (fold_slide l r G H (hc' a) _ _).2 ((hq a).trans (hD a).symm))
  apply Iso.ext
  ext b
  have w := t.naturality (p.hom.app b)
  rw [htl, htr] at w
  exact (fold_slide l r G H (hp b) _ _).1 w.symm

end OMA.S_mo_321971

open OMA.S_mo_321971

theorem OMA.solution : type_of% @OMA.S_mo_321971.main := by
  intro A B _ _ F
  refine ⟨mono_character F, ?_⟩
  constructor
  · intro h
    refine ⟨B, inferInstance, 𝟭 B, 𝟭 B, Iso.refl (F ⋙ 𝟭 B), 𝟭 B,
      (𝟭 B).leftUnitor, (𝟭 B).leftUnitor, epi_self h, inferInstance, ?_⟩
    intro a
    simp
  · rintro ⟨P, cP, i, j, e, K, l, r, hs, hK, hc⟩
    letI := cP
    letI := hK
    exact epi_of_fold l r hs hc