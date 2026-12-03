import OMAStatements.S_mo_258131

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Preadditive CategoryTheory.Category CategoryTheory.Functor
open OMA.S_mo_258131
open ZeroObject

universe u v

namespace EndCounterexample

lemma mono_splits {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {X Y : C} (f : X ⟶ Y) [Mono f] : ∃ r : Y ⟶ X, f ≫ r = 𝟙 X := by
  obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle f
  have hh : h = 0 := (Triangle.mor₃_eq_zero_iff_mono₁ _ ht).2 (inferInstanceAs (Mono f))
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ (Triangle.mk f g h).invRotate
    (inv_rot_of_distTriang _ ht) (𝟙 X) (by
      change (-((shiftFunctor C (-1 : ℤ)).map h) ≫
        (shiftFunctorCompIsoId C (1 : ℤ) (-1 : ℤ) (by norm_num)).hom.app X) ≫ 𝟙 X = 0
      rw [hh, (shiftFunctor C (-1 : ℤ)).map_zero]
      simp only [neg_zero, zero_comp])
  exact ⟨r, hr.symm⟩

lemma obstruction {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    (F G : T ⥤ T) [F.CommShift ℤ] [G.CommShift ℤ] [F.Additive] [G.Additive]
    [F.IsTriangulated] [G.IsTriangulated] (a : F ⟶ G) [NatTrans.CommShift a ℤ]
    (ha : ∀ X, ∃ r : G.obj X ⟶ F.obj X, a.app X ≫ r = 𝟙 _)
    (hn : ∀ b : G ⟶ F, a ≫ b ≠ 𝟙 F) :
    ¬ @AdmitsTriangulation (ExactEndofunctor T) (exactEndofunctorCategory T) := by
  intro h
  letI : Category (ExactEndofunctor T) := exactEndofunctorCategory T
  let A : ExactEndofunctor T := ⟨F, ⟨inferInstance, ⟨inferInstance, inferInstance⟩⟩⟩
  let B : ExactEndofunctor T := ⟨G, ⟨inferInstance, ⟨inferInstance, inferInstance⟩⟩⟩
  let f : A ⟶ B := ⟨a, inferInstance⟩
  have hm : Mono f := by
    constructor
    intro Z g₁ g₂ he
    apply Subtype.ext
    apply NatTrans.ext
    funext X
    obtain ⟨r, hr⟩ := ha X
    have hh := congrArg (fun k : Z ⟶ B => k.1.app X) he
    change g₁.1.app X ≫ a.app X = g₂.1.app X ≫ a.app X at hh
    calc
      g₁.1.app X = (g₁.1.app X ≫ a.app X) ≫ r := by rw [assoc, hr, Category.comp_id]
      _ = (g₂.1.app X ≫ a.app X) ≫ r := congrArg (fun z => z ≫ r) hh
      _ = g₂.1.app X := by rw [assoc, hr, Category.comp_id]
  obtain ⟨p, z, s, aa, t, _⟩ := h
  letI := p
  letI := z
  letI := s
  letI := aa
  letI := t
  obtain ⟨r, hr⟩ := mono_splits f
  exact hn r.1 (congrArg Subtype.val hr)

namespace Lift
section
variable (A : Type) [Category.{0} A] [Preadditive A] [HasZeroObject A]
  [HasShift A ℤ] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A] [IsTriangulated A]

abbrev L := ULiftHom.{v} (ULift.{u} A)
abbrev E : A ≌ L.{u,v} A := ULiftHomULiftCategory.equiv A
abbrev U := (E.{u,v} A).functor
abbrev D := (E.{u,v} A).inverse

noncomputable instance : Preadditive (L.{u,v} A) :=
  Preadditive.ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful (D.{u,v} A))
instance : (D.{u,v} A).Additive := Functor.FullyFaithful.additive_ofFullyFaithful _
instance : (U.{u,v} A).Additive := by
  constructor
  intro X Y f g
  apply (D.{u,v} A).map_injective
  rw [(D A).map_add]
  rfl
noncomputable instance : HasZeroObject (L.{u,v} A) :=
  ⟨⟨(U.{u,v} A).obj (0 : A), IsZero.of_full_of_faithful_of_isZero (D.{u,v} A) _ (isZero_zero A)⟩⟩

noncomputable abbrev ls (n : ℤ) : L.{u,v} A ⥤ L.{u,v} A := D A ⋙ shiftFunctor A n ⋙ U A
noncomputable abbrev li (n : ℤ) : U.{u,v} A ⋙ ls A n ≅ shiftFunctor A n ⋙ U.{u,v} A := Iso.refl _
noncomputable instance : HasShift (L.{u,v} A) ℤ := HasShift.induced (U.{u,v} A) ℤ (ls A) (li A)
noncomputable instance : (U.{u,v} A).CommShift ℤ := Functor.CommShift.ofInduced (U.{u,v} A) ℤ (ls A) (li A)
noncomputable instance : (D.{u,v} A).CommShift ℤ := (E.{u,v} A).commShiftInverse ℤ
noncomputable instance : (E.{u,v} A).CommShift ℤ := (E.{u,v} A).commShift_of_functor ℤ
instance (n : ℤ) : (shiftFunctor (L.{u,v} A) n).Additive := by
  change (ls A n).Additive
  infer_instance

noncomputable instance : Pretriangulated (L.{u,v} A) where
  distinguishedTriangles := {T | (D.{u,v} A).mapTriangle.obj T ∈ distTriang A}
  isomorphic_distinguished T hT T' i := isomorphic_distinguished _ hT _ ((D.{u,v} A).mapTriangle.mapIso i)
  contractible_distinguished X := by
    change (D.{u,v} A).mapTriangle.obj (contractibleTriangle X) ∈ distTriang A
    apply (Triangle.distinguished_iff_of_isZero₃ _ ((D.{u,v} A).map_isZero (isZero_zero _))).2
    change IsIso ((D.{u,v} A).map (𝟙 X))
    infer_instance
  distinguished_cocone_triangle {X Y} f := by
    obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle ((D.{u,v} A).map f)
    refine ⟨(U A).obj Z, (U A).map g, (U A).map (h ≫ (((D A).commShiftIso (1 : ℤ)).inv.app X)), ?_⟩
    change Triangle.mk ((D A).map f) g ((h ≫ ((D A).commShiftIso (1 : ℤ)).inv.app X) ≫ ((D A).commShiftIso (1 : ℤ)).hom.app X) ∈ distTriang A
    simpa using ht
  rotate_distinguished_triangle T := by
    change (D.{u,v} A).mapTriangle.obj T ∈ distTriang A ↔ (D.{u,v} A).mapTriangle.obj T.rotate ∈ distTriang A
    rw [rotate_distinguished_triangle]
    exact ⟨fun h => isomorphic_distinguished _ h _ ((D A).mapTriangleRotateIso.app T).symm,
      fun h => isomorphic_distinguished _ h _ ((D A).mapTriangleRotateIso.app T)⟩
  complete_distinguished_triangle_morphism T T' hT hT' a b h := by
    have h' : (D A).map T.mor₁ ≫ (D A).map b = (D A).map a ≫ (D A).map T'.mor₁ := by rw [← Functor.map_comp, ← Functor.map_comp, h]
    obtain ⟨c, hc, hc'⟩ := complete_distinguished_triangle_morphism _ _ hT hT' ((D A).map a) ((D A).map b) h'
    change (D A).obj T.obj₃ ⟶ (D A).obj T'.obj₃ at c
    change (D A).map T.mor₂ ≫ c = (D A).map b ≫ (D A).map T'.mor₂ at hc
    refine ⟨(D A).preimage c, (D A).map_injective (by simpa only [Functor.map_comp, Functor.map_preimage] using hc), (D A).map_injective ?_⟩
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, ← cancel_mono (((D A).commShiftIso (1 : ℤ)).hom.app T'.obj₁), Category.assoc, Category.assoc, Functor.commShiftIso_hom_naturality]
    change ((D A).map T.mor₃ ≫ ((D A).commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫ (shiftFunctor A (1 : ℤ)).map ((D A).map a) =
      c ≫ ((D A).map T'.mor₃ ≫ ((D A).commShiftIso (1 : ℤ)).hom.app T'.obj₁) at hc'
    simpa only [Category.assoc] using hc'

instance : (D.{u,v} A).IsTriangulated := ⟨fun _ h => h⟩
instance : IsTriangulated (L.{u,v} A) := IsTriangulated.of_fully_faithful_triangulated_functor (D.{u,v} A)
instance : (U.{u,v} A).IsTriangulated := by
  have : (E.{u,v} A).symm.functor.IsTriangulated := inferInstanceAs ((D.{u,v} A).IsTriangulated)
  exact ((E.{u,v} A).symm.toAdjunction).isTriangulated_rightAdjoint

variable {A}

abbrev conj (F : A ⥤ A) : L.{u,v} A ⥤ L.{u,v} A := (D A ⋙ F) ⋙ U A

lemma conj_retract {F G : A ⥤ A} (a : F ⟶ G) (b : conj.{u,v} G ⟶ conj.{u,v} F)
    (h : whiskerRight (whiskerLeft (D.{u,v} A) a) (U A) ≫ b = 𝟙 _) : ∃ r : G ⟶ F, a ≫ r = 𝟙 F := by
  let r : G ⟶ F :=
    { app := fun X => (D.{u,v} A).map (b.app ((U A).obj X))
      naturality := fun X Y f => by
        have hn := congrArg (fun m => (D.{u,v} A).map m) (b.naturality ((U A).map f))
        simp only [Functor.map_comp] at hn
        exact hn }
  refine ⟨r, ?_⟩
  ext X
  have hm := congrArg (fun m => (D.{u,v} A).map m) (NatTrans.congr_app h ((U A).obj X))
  simp only [NatTrans.comp_app, NatTrans.id_app, whiskerLeft_app, whiskerRight_app, Functor.map_comp] at hm
  exact hm

lemma lift_obstruction (F G : A ⥤ A) [F.CommShift ℤ] [G.CommShift ℤ] [F.Additive] [G.Additive]
    [F.IsTriangulated] [G.IsTriangulated] (a : F ⟶ G) [NatTrans.CommShift a ℤ]
    (ha : ∀ X, ∃ r : G.obj X ⟶ F.obj X, a.app X ≫ r = 𝟙 _)
    (hn : ∀ b : G ⟶ F, a ≫ b ≠ 𝟙 F) :
    ¬ @AdmitsTriangulation (ExactEndofunctor (L.{u,v} A)) (exactEndofunctorCategory _) := by
  let h := whiskerRight (whiskerLeft (D.{u,v} A) a) (U.{u,v} A)
  have : NatTrans.CommShift h ℤ := inferInstanceAs (NatTrans.CommShift (whiskerRight (whiskerLeft (D.{u,v} A) a) (U.{u,v} A)) ℤ)
  apply obstruction (conj.{u,v} F) (conj.{u,v} G) h
  · intro X
    obtain ⟨r, hr⟩ := ha ((D.{u,v} A).obj X)
    refine ⟨(U.{u,v} A).map r, ?_⟩
    change (U.{u,v} A).map (a.app ((D.{u,v} A).obj X)) ≫ (U.{u,v} A).map r = 𝟙 _
    rw [← Functor.map_comp, hr]
    exact (U.{u,v} A).map_id _
  · intro b hb
    obtain ⟨r, hr⟩ := conj_retract.{u,v} a b hb
    exact hn r hr
end
end Lift

abbrev sh := ComplexShape.up ℤ

section
variable {C : Type*} [Category C] [Preadditive C]
variable {F G : C ⥤ C} [F.Additive] [G.Additive] (α : F ⟶ G)

lemma chain_split (K : CochainComplex C ℤ)
    (r : ∀ X, G.obj X ⟶ F.obj X) (hr : ∀ X, α.app X ≫ r X = 𝟙 _)
    (s : ∀ i j, K.X j ⟶ K.X i)
    (hs : ∀ i j, K.d i j ≫ s i j ≫ K.d i j = K.d i j) :
    ∃ t : (G.mapHomologicalComplex sh).obj K ⟶ (F.mapHomologicalComplex sh).obj K,
      (α.mapHomologicalComplex sh).app K ≫ t = 𝟙 _ := by
  let p (i : ℤ) : K.X i ⟶ K.X i := K.d i (i+1) ≫ s i (i+1)
  let q (i : ℤ) : K.X i ⟶ K.X i := s (i-1) i ≫ K.d (i-1) i
  have hpp (i : ℤ) : p i ≫ p i = p i := by
    calc
      p i ≫ p i = (K.d i (i+1) ≫ s i (i+1) ≫ K.d i (i+1)) ≫ s i (i+1) := by simp only [p, assoc]
      _ = p i := by rw [hs]
  have hqp (i : ℤ) : q i ≫ p i = 0 := by
    simp only [p, q, assoc, HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]
  let t0 (i : ℤ) : G.obj (K.X i) ⟶ F.obj (K.X i) :=
    (𝟙 _ - G.map (q i)) ≫ r (K.X i) ≫ (𝟙 _ - F.map (p i)) +
    G.map (s (i-1) i) ≫ r (K.X (i-1)) ≫ F.map (K.d (i-1) i) +
    G.map (p i) ≫ r (K.X i) ≫ F.map (p i)
  have hcomm (i j : ℤ) (hij : sh.Rel i j) : G.map (K.d i j) ≫ t0 j = t0 i ≫ F.map (K.d i j) := by
    change i + 1 = j at hij
    have hp : p i ≫ K.d i j = K.d i j := by
      subst j
      simpa [p, assoc] using hs i (i+1)
    have he : j - 1 = i := by omega
    have hq : K.d i j ≫ q j = K.d i j :=
      (congrArg (fun x => K.d i j ≫ s x j ≫ K.d x j) he).trans (hs i j)
    have hdq : K.d i j ≫ p j = 0 := by simp only [p, ← assoc, HomologicalComplex.d_comp_d, zero_comp]
    have hdp : K.d (i-1) i ≫ K.d i j = 0 := K.d_comp_d _ _ _
    simp only [t0, comp_add, add_comp, assoc, comp_sub, sub_comp, id_comp, comp_id,
      ← Functor.map_comp, ← Functor.map_comp_assoc, hq, hdq, hdp, hp, Functor.map_zero,
      zero_comp, comp_zero, sub_self, zero_add, add_zero]
    refine (congrArg (fun x => G.map (K.d i j ≫ s x j) ≫ r (K.X x) ≫ F.map (K.d x j)) he).trans ?_
    subst j
    rfl
  refine ⟨⟨t0, fun i j hij => (hcomm i j hij).symm⟩, ?_⟩
  ext i
  change α.app (K.X i) ≫ t0 i = 𝟙 _
  have hh (j k : ℤ) (f : K.X j ⟶ K.X k) {Z : C} (g : F.obj (K.X k) ⟶ Z) :
      α.app (K.X j) ≫ G.map f ≫ r (K.X k) ≫ g = F.map f ≫ g := by
    rw [← α.naturality_assoc, ← assoc (α.app (K.X k)), hr, id_comp]
  have hh' (f : K.X i ⟶ K.X i) : (α.app (K.X i) ≫ G.map f) ≫ r (K.X i) = F.map f := by
    rw [← α.naturality, assoc, hr, comp_id]
  simp only [t0, comp_add, comp_sub, sub_comp, id_comp, comp_id, hh, ← assoc (α.app (K.X i)), hh', hr,
    ← Functor.map_comp, hqp, hpp, Functor.map_zero, sub_zero, q]
  abel

lemma shift_mod : NatTrans.CommShift (α.mapHomotopyCategory sh) ℤ := by
  let Q := HomotopyCategory.quotient C sh
  have : NatTrans.CommShift (α.mapHomologicalComplex sh) ℤ := by
    constructor
    intro n
    ext K i
    simp
    change 𝟙 (F.obj (K.X (i+n))) ≫ α.app (K.X (i+n)) = α.app (K.X (i+n)) ≫ 𝟙 _
    simp
  let b := α.mapHomotopyCategory sh
  let bf := F.mapHomotopyCategoryFactors sh
  let bg := G.mapHomotopyCategoryFactors sh
  have h : whiskerLeft Q b = bf.hom ≫ whiskerRight (α.mapHomologicalComplex sh) Q ≫ bg.inv := by
    ext K
    change Q.map ((α.mapHomologicalComplex sh).app K) = 𝟙 _ ≫ Q.map ((α.mapHomologicalComplex sh).app K) ≫ 𝟙 _
    simp
  have : NatTrans.CommShift (whiskerLeft Q b) ℤ := h ▸ inferInstance
  constructor
  intro n
  ext X
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  have hh := NatTrans.congr_app (NatTrans.shift_comm (whiskerLeft Q b) n) K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.commShiftIso_comp_hom_app, assoc] at hh ⊢
  rw [← cancel_epi ((F.mapHomotopyCategory sh).map ((Q.commShiftIso n).hom.app K))]
  simpa only [assoc, ← b.naturality_assoc] using hh

noncomputable def J : C ⥤ CochainComplex C ℤ where
  obj X := { X := fun _ => X, d := fun _ _ => 0, shape := by intros; rfl }
  map f := { f := fun _ => f }

lemma eval_q {K L : CochainComplex C ℤ} (a b : K ⟶ L)
    (hK : ∀ i j, K.d i j = 0) (hL : ∀ i j, L.d i j = 0)
    (h : (HomotopyCategory.quotient C sh).map a = (HomotopyCategory.quotient C sh).map b) : a.f 0 = b.f 0 := by
  have hh := (HomotopyCategory.homotopyOfEq a b h).comm 0
  simpa [dNext, prevD, hK, hL] using hh

lemma retract_base (r : G.mapHomotopyCategory sh ⟶ F.mapHomotopyCategory sh)
    (hr : α.mapHomotopyCategory sh ≫ r = 𝟙 _) : ∃ t : G ⟶ F, α ≫ t = 𝟙 F := by
  classical
  let Q := HomotopyCategory.quotient C sh
  let f := F.mapHomologicalComplex sh
  let g := G.mapHomologicalComplex sh
  let A (X : C) := (J : C ⥤ _).obj X
  let t (X : C) : g.obj (A X) ⟶ f.obj (A X) := Q.preimage (r.app (Q.obj (A X)))
  have ht (X : C) : Q.map (t X) = r.app (Q.obj (A X)) := Q.map_preimage _
  let τ : G ⟶ F :=
    { app := fun X => (t X).f 0
      naturality := by
        intro X Y m
        let k := (J : C ⥤ _).map m
        apply eval_q (g.map k ≫ t Y) (t X ≫ f.map k)
          (by intro i j; exact G.map_zero _ _) (by intro i j; exact F.map_zero _ _)
        rw [Q.map_comp, Q.map_comp, ht, ht]
        exact r.naturality (Q.map k) }
  refine ⟨τ, ?_⟩
  ext X
  apply eval_q ((α.mapHomologicalComplex sh).app (A X) ≫ t X) (𝟙 (f.obj (A X)))
    (by intro i j; exact F.map_zero _ _) (by intro i j; exact F.map_zero _ _)
  rw [Q.map_comp, ht, Q.map_id]
  exact NatTrans.congr_app hr (Q.obj (A X))

lemma point_split
    (ha : ∀ X, ∃ r : G.obj X ⟶ F.obj X, α.app X ≫ r = 𝟙 _)
    (hs : ∀ (X Y : C) (d : X ⟶ Y), ∃ s : Y ⟶ X, d ≫ s ≫ d = d)
    (X : HomotopyCategory C sh) : ∃ r, (α.mapHomotopyCategory sh).app X ≫ r = 𝟙 _ := by
  classical
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  choose r hr using ha
  choose s hs using hs
  obtain ⟨t, ht⟩ := chain_split α K r hr (fun i j => s _ _ (K.d i j)) (fun i j => hs _ _ (K.d i j))
  let Q := HomotopyCategory.quotient C sh
  refine ⟨Q.map t, ?_⟩
  change Q.map ((α.mapHomologicalComplex sh).app K) ≫ Q.map t = 𝟙 _
  rw [← Q.map_comp, ht, Q.map_id]
end

namespace GermExample
open Filter

abbrev V := ModuleCat.{0} ℚ
abbrev GG (X : V) := (atTop : Filter ℕ).Germ X

noncomputable def gMap {X Y : V} (f : X ⟶ Y) : GG X →ₗ[ℚ] GG Y where
  toFun := Germ.map f.hom
  map_add' := by
    intro a b
    induction a using Germ.inductionOn with | _ a =>
    induction b using Germ.inductionOn with | _ b =>
    exact congrArg (fun t : ℕ → Y => (t : GG Y)) (funext fun i => map_add f.hom (a i) (b i))
  map_smul' := by
    intro k a
    induction a using Germ.inductionOn with | _ a =>
    exact congrArg (fun t : ℕ → Y => (t : GG Y)) (funext fun i => map_smul f.hom k (a i))

noncomputable def GF : V ⥤ V where
  obj X := ModuleCat.of ℚ (GG X)
  map f := ModuleCat.ofHom (gMap f)
  map_id X := by ext a; induction a using Germ.inductionOn; rfl
  map_comp f g := by ext a; induction a using Germ.inductionOn; rfl

instance : GF.Additive where
  map_add := by intros; ext a; induction a using Germ.inductionOn; rfl

noncomputable def eta : 𝟭 V ⟶ GF where
  app X := ModuleCat.ofHom
    { toFun := fun x => Germ.const (l := atTop) x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  naturality := by intros; ext a; rfl

inductive Code : Type
  | k | free | zero | plus (x y : Code) | germ (x : Code)

noncomputable abbrev real : Code → V := Code.rec (motive := fun _ => V)
  (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ (ℕ →₀ ℚ)) (ModuleCat.of ℚ PUnit)
  (fun _ _ x y => x ⊞ y) (fun _ x => GF.obj x)

noncomputable abbrev C := InducedCategory V real
noncomputable abbrev incl : C ⥤ V := inducedFunctor real
noncomputable instance : Preadditive C := Preadditive.ofFullyFaithful (fullyFaithfulInducedFunctor real)
noncomputable abbrev mkHom {X Y : C} (f : real X ⟶ real Y) : X ⟶ Y := ⟨f⟩

noncomputable instance : HasZeroObject C where
  zero := ⟨(Code.zero : C), IsZero.of_full_of_faithful_of_isZero incl _ (by
    change IsZero (ModuleCat.of ℚ PUnit)
    exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance)⟩

noncomputable instance : HasBinaryBiproducts C where
  has_binary_biproduct x y := by
    let b : BinaryBicone x y :=
      { pt := Code.plus x y
        fst := mkHom (biprod.fst : real x ⊞ real y ⟶ real x)
        snd := mkHom (biprod.snd : real x ⊞ real y ⟶ real y)
        inl := mkHom (biprod.inl : real x ⟶ real x ⊞ real y)
        inr := mkHom (biprod.inr : real y ⟶ real x ⊞ real y)
        inl_fst := incl.map_injective biprod.inl_fst
        inl_snd := incl.map_injective biprod.inl_snd
        inr_fst := incl.map_injective biprod.inr_fst
        inr_snd := incl.map_injective biprod.inr_snd }
    exact ⟨⟨b, isBinaryBilimitOfTotal _ (incl.map_injective biprod.total)⟩⟩

noncomputable abbrev G : C ⥤ C where
  obj x := Code.germ x
  map f := mkHom (GF.map f.hom)
  map_id _ := incl.map_injective (GF.map_id _)
  map_comp _ _ := incl.map_injective (GF.map_comp _ _)

instance : G.Additive where
  map_add := by intros; apply incl.map_injective; exact GF.map_add

noncomputable def e : 𝟭 C ⟶ G where
  app X := mkHom (eta.app (real X))
  naturality _ _ f := incl.map_injective (eta.naturality f.hom)

lemma no_base_retract (r : G ⟶ 𝟭 C) (hr : e ≫ r = 𝟙 (𝟭 C)) : False := by
  let w : GG (real Code.free) := Germ.ofFun (l := atTop) (fun n : ℕ => Finsupp.single n (1 : ℚ))
  let rk : GG (real Code.k) →ₗ[ℚ] ℚ := (r.app Code.k).hom.hom
  let out : ℕ →₀ ℚ := (r.app Code.free).hom.hom w
  have hn (f : real Code.free ⟶ real Code.k) : rk (gMap f w) = f.hom out := by
    exact congrArg (fun a : G.obj (Code.free : C) ⟶ (𝟭 C).obj (Code.k : C) => a.hom.hom w)
      (r.naturality (mkHom (X := Code.free) (Y := Code.k) f))
  let proj (n : ℕ) : real Code.free ⟶ real Code.k := ModuleCat.ofHom (Finsupp.lapply n)
  have hz (n : ℕ) : gMap (proj n) w = (0 : GG (real Code.k)) := by
    change Germ.ofFun (l := atTop) (fun m : ℕ => (Finsupp.single m (1 : ℚ)) n) =
      Germ.ofFun (l := atTop) (fun _ : ℕ => (0 : ℚ))
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_gt_atTop n] with m hm
    simp [Ne.symm (Nat.ne_of_gt hm)]
  have ho : out = 0 := by
    ext n
    have h := hn (proj n)
    rw [hz n, map_zero] at h
    exact h.symm
  let f : real Code.free ⟶ real Code.k := ModuleCat.ofHom (Finsupp.lsum ℚ (fun _ : ℕ => LinearMap.id))
  have h1 : gMap f w = Germ.const (l := atTop) (1 : ℚ) := by
    change Germ.ofFun (l := atTop) (fun n : ℕ => f.hom (Finsupp.single n (1 : ℚ))) =
      Germ.ofFun (l := atTop) (fun _ : ℕ => (1 : ℚ))
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun n => by simp [f])
  have h := hn f
  rw [ho, h1] at h
  have hh : rk (Germ.const (l := atTop) (1 : ℚ)) = 1 :=
    congrArg (fun a : 𝟭 C ⟶ 𝟭 C => (a.app Code.k).hom.hom (1 : ℚ)) hr
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (hh.symm.trans (h.trans (map_zero f.hom)))

lemma base_split (X : C) : ∃ r : G.obj X ⟶ X, e.app X ≫ r = 𝟙 X := by
  let i := (eta.app (real X)).hom
  have hi : Function.Injective i := by
    intro x y h
    exact Germ.const_inj.mp h
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨mkHom (ModuleCat.ofHom r), incl.map_injective (ModuleCat.hom_ext hr)⟩

lemma regular (X Y : C) (f : X ⟶ Y) : ∃ s : Y ⟶ X, f ≫ s ≫ f = f := by
  let g := f.hom.hom
  let r := g.rangeRestrict
  have surj : Function.Surjective r := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨s, hs⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  let i := g.range.subtype
  let t := i.leftInverse
  have ht : t.comp i = LinearMap.id := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨mkHom (ModuleCat.ofHom (s.comp t)), incl.map_injective (ModuleCat.hom_ext ?_)⟩
  change g.comp ((s.comp t).comp g) = g
  ext x
  change g (s (t (g x))) = g x
  have htx : t (g x) = r x := LinearMap.congr_fun ht (r x)
  rw [htx]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (r x))

noncomputable abbrev K := HomotopyCategory C sh

lemma counterexample : ¬ @AdmitsTriangulation (ExactEndofunctor (Lift.L.{u,v} K)) (exactEndofunctorCategory _) := by
  let a := e.mapHomotopyCategory sh
  have : NatTrans.CommShift a ℤ := shift_mod e
  apply Lift.lift_obstruction _ _ a
  · exact point_split e base_split regular
  · intro r hr
    obtain ⟨b, hb⟩ := retract_base e r hr
    exact no_base_retract b hb

end GermExample
end EndCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_258131.main := by
  intro H
  exact EndCounterexample.GermExample.counterexample (H _)
