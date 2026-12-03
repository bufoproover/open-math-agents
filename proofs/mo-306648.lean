import OMAStatements.S_mo_306648

open CategoryTheory Opposite
open scoped CategoryTheory.Prod

namespace OMA.S_mo_306648

universe u

abbrev J := SimplexCategoryᵒᵖ
abbrev L := AsSmall.{u} J
abbrev upJ : J ⥤ L.{u} := AsSmall.up
abbrev downJ : L.{u} ⥤ J := AsSmall.down
abbrev T : Cat.{u,u} ⥤ Cat.{u,u} := simplicialObjects
abbrev eps (ε : T.{u} ⟶ 𝟭 Cat.{u,u}) (C : Cat.{u,u}) : (J ⥤ C) ⥤ C :=
  (ε.app C).toFunctor
abbrev unitAt (ε : T.{u} ⟶ 𝟭 Cat.{u,u}) : J :=
  downJ.obj ((eps ε (Cat.of L.{u})).obj upJ)
abbrev post (C D : Cat.{u,u}) (f : C ⥤ D) : (J ⥤ C) ⥤ (J ⥤ D) :=
  (CategoryTheory.Functor.whiskeringRight J C D).obj f

lemma eps_nat (ε : T.{u} ⟶ 𝟭 Cat.{u,u}) {C D : Cat.{u,u}} (f : C ⥤ D) :
    eps ε C ⋙ f = post C D f ⋙ eps ε D := by
  exact (congrArg Cat.Hom.toFunctor (ε.naturality f.toCatHom)).symm

lemma counit_obj (ε : T.{u} ⟶ 𝟭 Cat.{u,u}) (C : Cat.{u,u}) (F : J ⥤ C) :
    (eps ε C).obj F = F.obj (unitAt ε) := by
  let B : Cat.{u,u} := Cat.of L.{u}
  let f : B ⥤ C := downJ ⋙ F
  have q := CategoryTheory.Functor.congr_obj (eps_nat ε f).symm upJ
  change (eps ε C).obj (upJ.{u} ⋙ (downJ.{u} ⋙ F)) = _ at q
  have h : upJ.{u} ⋙ (downJ.{u} ⋙ F) = F := by rfl
  rw [h] at q
  exact q

abbrev arrowDiag {C : Cat.{u,u}} {F G : J ⥤ C} (α : F ⟶ G) : J ⥤ Arrow C where
  obj x := Arrow.mk (α.app x)
  map f := Arrow.homMk' (F.map f) (G.map f) (α.naturality f)
  map_id x := by ext <;> simp
  map_comp f g := by ext <;> simp

lemma counit_map_proj (ε : T.{u} ⟶ 𝟭 Cat.{u,u}) {D C : Cat.{u,u}} (v : D ⥤ C)
    {I A : J ⥤ D} (s : I ⟶ A) :
    v.map (eqToHom (counit_obj ε D I).symm ≫ (eps ε D).map s ≫ eqToHom (counit_obj ε D A)) =
      eqToHom (counit_obj ε C (I ⋙ v)).symm ≫
        (eps ε C).map ((post D C v).map s) ≫ eqToHom (counit_obj ε C (A ⋙ v)) := by
  have h := CategoryTheory.Functor.congr_hom (eps_nat ε v) s
  change v.map ((eps ε D).map s) = _ at h
  rw [v.map_comp, v.map_comp, eqToHom_map, eqToHom_map, h]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

lemma counit_eq (ε : T.{u} ⟶ 𝟭 Cat.{u,u}) (C : Cat.{u,u}) :
    eps ε C = (evaluation J C).obj (unitAt ε) := by
  refine CategoryTheory.Functor.ext (counit_obj ε C) ?_
  intro F G α
  let D : Cat.{u,u} := Cat.of (Arrow C)
  let I := arrowDiag (𝟙 F)
  let A := arrowDiag α
  let s : I ⟶ A :=
    { app := fun x => Arrow.homMk' (𝟙 _) (α.app x) (by simp)
      naturality := by intro x y f; ext <;> simp [I, A] }
  have hl : (post D C Arrow.leftFunc).map s = 𝟙 F := by ext; rfl
  have hr : (post D C Arrow.rightFunc).map s = α := by ext; rfl
  let e := unitAt ε
  let pF : (eps ε C).obj F = F.obj e := counit_obj ε C F
  let pG : (eps ε C).obj G = G.obj e := counit_obj ε C G
  let q : Arrow.mk (𝟙 (F.obj e)) ⟶ Arrow.mk (α.app e) :=
    eqToHom (counit_obj ε D I).symm ≫ (eps ε D).map s ≫ eqToHom (counit_obj ε D A)
  have ql : Arrow.leftFunc.map q = 𝟙 (F.obj e) := by
    have h := counit_map_proj ε (D := D) (C := C) Arrow.leftFunc s
    change Arrow.leftFunc.map q = eqToHom pF.symm ≫
      (eps ε C).map ((post D C Arrow.leftFunc).map s) ≫ eqToHom pF at h
    have m : (eps ε C).map ((post D C Arrow.leftFunc).map s) = 𝟙 ((eps ε C).obj F) :=
      (congrArg (fun f : F ⟶ F => (eps ε C).map f) hl).trans ((eps ε C).map_id F)
    exact h.trans ((congrArg (fun f => eqToHom pF.symm ≫ f ≫ eqToHom pF) m).trans (by simp))
  have qr : Arrow.rightFunc.map q = eqToHom pF.symm ≫ (eps ε C).map α ≫ eqToHom pG := by
    have h := counit_map_proj ε (D := D) (C := C) Arrow.rightFunc s
    change Arrow.rightFunc.map q = eqToHom pF.symm ≫
      (eps ε C).map ((post D C Arrow.rightFunc).map s) ≫ eqToHom pG at h
    exact h.trans (congrArg (fun f : F ⟶ G => eqToHom pF.symm ≫ (eps ε C).map f ≫ eqToHom pG) hr)
  have w₀ : (Arrow.leftFunc.map q : F.obj e ⟶ F.obj e) ≫ α.app e =
      𝟙 (F.obj e) ≫ (Arrow.rightFunc.map q : F.obj e ⟶ G.obj e) := Arrow.w_mk q
  have w : 𝟙 (F.obj e) ≫ α.app e =
      𝟙 (F.obj e) ≫ eqToHom pF.symm ≫ (eps ε C).map α ≫ eqToHom pG :=
    (congrArg (fun f : F.obj e ⟶ F.obj e => f ≫ α.app e) ql.symm).trans
      (w₀.trans (congrArg (fun f : F.obj e ⟶ G.obj e => 𝟙 (F.obj e) ≫ f) qr))
  have k : α.app e = eqToHom pF.symm ≫ (eps ε C).map α ≫ eqToHom pG := by
    simpa only [Category.id_comp] using w
  change (eps ε C).map α = eqToHom pF ≫ α.app e ≫ eqToHom pG.symm
  rw [k, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]

lemma extract (ε : T.{u} ⟶ 𝟭 Cat.{u,u}) (δ : T.{u} ⟶ T.{u} ⋙ T.{u})
    (hl : ∀ X, δ.app X ≫ ε.app (T.obj X) = 𝟙 (T.obj X))
    (hr : ∀ X, δ.app X ≫ T.map (ε.app X) = 𝟙 (T.obj X)) :
    ∃ (e : J) (B : J ⥤ J ⥤ J), B.obj e = 𝟭 J ∧ B.flip.obj e = 𝟭 J := by
  let X : Cat.{u,u} := Cat.of L.{u}
  let Q : J ⥤ J ⥤ X := (δ.app X).toFunctor.obj upJ
  let e := unitAt ε
  have h₁ : Q.obj e = upJ := (counit_obj ε (T.obj X) Q).symm.trans
    (CategoryTheory.Functor.congr_obj (congrArg Cat.Hom.toFunctor (hl X)) upJ)
  have h₂ : Q.flip.obj e = upJ := by
    have h := CategoryTheory.Functor.congr_obj (congrArg Cat.Hom.toFunctor (hr X)) upJ
    change Q ⋙ eps ε X = upJ at h
    rw [counit_eq] at h
    exact h
  refine ⟨e, Q ⋙ (CategoryTheory.Functor.whiskeringRight J X J).obj downJ, ?_, ?_⟩
  · change Q.obj e ⋙ downJ = 𝟭 J
    rw [h₁]
    rfl
  · change Q.flip.obj e ⋙ downJ = 𝟭 J
    rw [h₂]
    rfl

lemma unit_comm {C : Type u} [Category C] (e : C) (B : C ⥤ C ⥤ C)
    (h₁ : B.obj e = 𝟭 C) (h₂ : B.flip.obj e = 𝟭 C) (f g : e ⟶ e) : f ≫ g = g ≫ f := by
  have hf := CategoryTheory.Functor.congr_hom h₂ f
  have hg := CategoryTheory.Functor.congr_hom h₁ g
  let p : (B.obj e).obj e = e := CategoryTheory.Functor.congr_obj h₁ e
  change (B.map f).app e = eqToHom p ≫ f ≫ eqToHom p.symm at hf
  change (B.obj e).map g = eqToHom p ≫ g ≫ eqToHom p.symm at hg
  have w := (B.map f).naturality g
  change (B.obj e).map g ≫ (B.map f).app e = (B.map f).app e ≫ (B.obj e).map g at w
  rw [hf, hg] at w
  simpa [Category.assoc] using congrArg (fun m => eqToHom p.symm ≫ m ≫ eqToHom p) w.symm

lemma cross_maps {C : Type u} [Category C] (e x : C) (B : C ⥤ C ⥤ C)
    (h₁ : B.obj e = 𝟭 C) (h₂ : B.flip.obj e = 𝟭 C)
    (a : e ⟶ x) (b₀ b₁ : x ⟶ e) (k₀ : a ≫ b₀ = 𝟙 e) (k₁ : a ≫ b₁ = 𝟙 e) :
    ∃ (Z : C) (s t : x ⟶ Z) (c d : Z ⟶ e),
      s ≫ c = b₀ ∧ t ≫ c = b₁ ∧ s ≫ d = b₁ ∧ t ≫ d = b₀ := by
  let U := CategoryTheory.Functor.uncurry.obj B
  let p (y : C) : U.obj (e,y) = y := CategoryTheory.Functor.congr_obj h₁ y
  let q (y : C) : U.obj (y,e) = y := CategoryTheory.Functor.congr_obj h₂ y
  have leq {y z : C} (f : y ⟶ z) : U.map (𝟙 e ×ₘ f) =
      eqToHom (p y) ≫ f ≫ eqToHom (p z).symm := by
    change (B.map (𝟙 e)).app y ≫ (B.obj e).map f = _
    rw [B.map_id]
    change 𝟙 _ ≫ (B.obj e).map f = _
    rw [Category.id_comp]
    exact CategoryTheory.Functor.congr_hom h₁ f
  have req {y z : C} (f : y ⟶ z) : U.map (f ×ₘ 𝟙 e) =
      eqToHom (q y) ≫ f ≫ eqToHom (q z).symm := by
    change (B.map f).app e ≫ (B.obj z).map (𝟙 e) = _
    rw [(B.obj z).map_id, Category.comp_id]
    exact CategoryTheory.Functor.congr_hom h₂ f
  let s : x ⟶ U.obj (x,x) := eqToHom (p x).symm ≫ U.map (a ×ₘ 𝟙 x)
  let t : x ⟶ U.obj (x,x) := eqToHom (q x).symm ≫ U.map (𝟙 x ×ₘ a)
  let c (i j : x ⟶ e) : U.obj (x,x) ⟶ e := U.map (i ×ₘ j) ≫ eqToHom (p e)
  have hs (i j : x ⟶ e) (hi : a ≫ i = 𝟙 e) : s ≫ c i j = j := by
    have hh : (a ×ₘ 𝟙 x) ≫ (i ×ₘ j) = (𝟙 e ×ₘ j) := by simp [prod_comp, hi]
    calc
      _ = eqToHom (p x).symm ≫ U.map ((a ×ₘ 𝟙 x) ≫ (i ×ₘ j)) ≫ eqToHom (p e) := by
        simp only [s, c, U.map_comp, Category.assoc]
      _ = j := by rw [hh, leq]; simp [Category.assoc]
  have ht (i j : x ⟶ e) (hj : a ≫ j = 𝟙 e) : t ≫ c i j = i := by
    have hh : (𝟙 x ×ₘ a) ≫ (i ×ₘ j) = (i ×ₘ 𝟙 e) := by simp [prod_comp, hj]
    calc
      _ = eqToHom (q x).symm ≫ U.map ((𝟙 x ×ₘ a) ≫ (i ×ₘ j)) ≫ eqToHom (p e) := by
        simp only [t, c, U.map_comp, Category.assoc]
      _ = i := by rw [hh, req]; simp [Category.assoc]
  exact ⟨_, s, t, c b₁ b₀, c b₀ b₁, hs b₁ b₀ k₁, ht b₁ b₀ k₀, hs b₀ b₁ k₀, ht b₀ b₁ k₁⟩

abbrev sc (n : ℕ) : SimplexCategory := SimplexCategory.mk n

def constHom {a b : SimplexCategory} (i : Fin (b.len + 1)) : a ⟶ b :=
  SimplexCategory.Hom.mk ⟨fun _ => i, fun _ _ _ => le_rfl⟩

lemma noTensor (e : J) (B : J ⥤ J ⥤ J) (h₁ : B.obj e = 𝟭 J) (h₂ : B.flip.obj e = 𝟭 J) : False := by
  have ez : e = op (sc 0) := by
    by_contra h
    have hn : e.unop.len ≠ 0 := fun he => h (by rw [← op_unop e]; congr 1; exact SimplexCategory.ext he)
    let i : Fin (e.unop.len + 1) := ⟨1, by omega⟩
    let f : e.unop ⟶ e.unop := constHom 0
    let g : e.unop ⟶ e.unop := constHom i
    have hc := congrArg Quiver.Hom.unop (unit_comm e B h₁ h₂ f.op g.op)
    change g ≫ f = f ≫ g at hc
    have hv := congrArg (fun k : e.unop ⟶ e.unop => k.toOrderHom 0) hc
    change (0 : Fin (e.unop.len + 1)) = i at hv
    have hh := congrArg Fin.val hv
    change (0 : ℕ) = 1 at hh
    omega
  subst e
  let x : J := op (sc 1)
  let a : op (sc 0) ⟶ x := (constHom (a := sc 1) (b := sc 0) 0).op
  let b₀ : x ⟶ op (sc 0) := (constHom (a := sc 0) (b := sc 1) 0).op
  let b₁ : x ⟶ op (sc 0) := (constHom (a := sc 0) (b := sc 1) 1).op
  have hsub (b : x ⟶ op (sc 0)) : a ≫ b = 𝟙 _ := by
    apply Quiver.Hom.unop_inj
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    exact Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨Z, s, t, c, d, hs, ht, hd, he⟩ := cross_maps _ x B h₁ h₂ a b₀ b₁ (hsub _) (hsub _)
  let cv := c.unop.toOrderHom 0
  let dv := d.unop.toOrderHom 0
  have hval {m : x ⟶ Z} {n : Z ⟶ op (sc 0)} {b : x ⟶ op (sc 0)} (hh : m ≫ n = b) :
      m.unop.toOrderHom (n.unop.toOrderHom 0) = b.unop.toOrderHom 0 :=
    congrArg (fun k : x ⟶ op (sc 0) => k.unop.toOrderHom 0) hh
  have hsc : s.unop.toOrderHom cv = (0 : Fin 2) := hval hs
  have htc : t.unop.toOrderHom cv = (1 : Fin 2) := hval ht
  have hsd : s.unop.toOrderHom dv = (1 : Fin 2) := hval hd
  have htd : t.unop.toOrderHom dv = (0 : Fin 2) := hval he
  rcases le_total cv dv with h | h
  · have h' := t.unop.toOrderHom.monotone h
    rw [htc, htd] at h'
    exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) h'
  · have h' := s.unop.toOrderHom.monotone h
    rw [hsd, hsc] at h'
    exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) h'

end OMA.S_mo_306648

open OMA.S_mo_306648

theorem OMA.solution : type_of% @OMA.S_mo_306648.main := by
  rintro ⟨G, hG⟩
  cases G with
  | mk H ε δ ha hl hr =>
    change H = T at hG
    subst H
    obtain ⟨e, B, h₁, h₂⟩ := extract ε δ hl hr
    exact noTensor e B h₁ h₂
