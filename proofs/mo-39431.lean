import OMAStatements.S_mo_39431

open CategoryTheory CategoryTheory.Limits OMA.S_mo_39431
open scoped ZeroObject

namespace CubeWork

abbrev R := ZMod 8
abbrev M := FGModuleCat.{0} R
abbrev S {C : Type*} [Category C] [Preadditive C] : ObjectProperty (ShortComplex C) := fun K => K.ShortExact
abbrev Q (C : Type*) [Category C] [Preadditive C] := CategoryTheory.Quotient (@stableRel C _ _ S)
abbrev q (C : Type*) [Category C] [Preadditive C] : C ⥤ Q C := CategoryTheory.Quotient.functor _

lemma am {C : Type*} [Category C] [Abelian C] {X Y : C} (f : X ⟶ Y) : admissibleMono S f ↔ Mono f := by
  constructor
  · rintro ⟨Z,g,w,h⟩
    exact h.mono_f
  · intro hf
    exact ⟨cokernel f, cokernel.π f, cokernel.condition f, ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) hf inferInstance⟩

lemma ae {C : Type*} [Category C] [Abelian C] {X Y : C} (f : X ⟶ Y) : admissibleEpi S f ↔ Epi f := by
  constructor
  · rintro ⟨Z,g,w,h⟩
    exact h.epi_g
  · intro hf
    exact ⟨kernel f, kernel.ι f, kernel.condition f, ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel f) inferInstance hf⟩

lemma exactS {C : Type*} [Category C] [Abelian C] : IsQuillenExact (@S C _ _) := by
  refine ⟨fun K h => ⟨⟨h.fIsKernel⟩, ⟨h.gIsCokernel⟩⟩, ⟨fun e h => ShortComplex.shortExact_of_iso e h⟩, ?_, ?_, ?_, ?_⟩
  · have h : admissibleMono (@S C _ _) = MorphismProperty.monomorphisms C := by
      funext X Y f
      exact propext (am f)
    rw [h]
    infer_instance
  · have h : admissibleEpi (@S C _ _) = MorphismProperty.epimorphisms C := by
      funext X Y f
      exact propext (ae f)
    rw [h]
    infer_instance
  · intro A B A' i f hi
    have := (am _).1 hi
    exact ⟨pushout i f, pushout.inl i f, pushout.inr i f, IsPushout.of_hasPushout i f, (am _).2 inferInstance⟩
  · intro A B B' p f hp
    have := (ae _).1 hp
    exact ⟨pullback p f, pullback.fst p f, pullback.snd p f, IsPullback.of_hasPullback p f, (ae _).2 inferInstance⟩

lemma bij {C : Type*} [Category C] [Abelian C] (P : C) : IsBijectiveObject S P ↔ Projective P ∧ Injective P := by
  constructor
  · intro h
    exact ⟨⟨fun f e _ => h.1 e ((ae e).2 inferInstance) f⟩, ⟨fun f i _ => h.2 i ((am i).2 inferInstance) f⟩⟩
  · rintro ⟨hp, hi⟩
    exact ⟨fun e he f => @Projective.factors _ _ _ hp _ _ f e ((ae e).1 he), fun i hi' f => @Injective.factors _ _ _ hi _ _ f i ((am i).1 hi')⟩

instance relCon {C : Type*} [Category C] [Abelian C] : Congruence (@stableRel C _ _ S) where
  comp_left := by
    rintro X Y Z f g g' ⟨P,a,b,hP,he⟩
    exact ⟨P,f ≫ a,b,hP,by rw [Category.assoc, ← he, Preadditive.comp_sub]⟩
  comp_right := by
    rintro X Y Z f f' g ⟨P,a,b,hP,he⟩
    exact ⟨P,a,b ≫ g,hP,by rw [← Category.assoc, ← he, Preadditive.sub_comp]⟩
  equivalence := by
    intro X Y
    constructor
    · intro f
      exact ⟨0,0,0,(bij _).2 ⟨inferInstance,inferInstance⟩,by simp⟩
    · rintro f g ⟨P,a,b,hP,he⟩
      exact ⟨P,-a,b,hP,by rw [Preadditive.neg_comp, ← he, neg_sub]⟩
    · rintro f g h ⟨P,a,b,hP,he⟩ ⟨Q,c,d,hQ,ht⟩
      obtain ⟨hp, hp'⟩ := (bij _).1 hP
      obtain ⟨hq, hq'⟩ := (bij _).1 hQ
      refine ⟨P ⊞ Q,biprod.lift a c,biprod.desc b d,(bij _).2 ⟨inferInstance,inferInstance⟩,?_⟩
      rw [biprod.lift_desc, ← he, ← ht]
      abel

lemma pullFrob {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] (e : C ≌ D)
    (h : IsFrobenius (@S D _ _)) : IsFrobenius (@S C _ _) := by
  refine ⟨exactS, ?_, ?_⟩
  · intro X
    obtain ⟨P,p,hP,hp⟩ := h.2.1 (e.functor.obj X)
    have := (ae p).1 hp
    have := e.inverse.map_epi p
    exact ⟨e.inverse.obj P, e.inverse.map p ≫ e.unitIso.inv.app X,
      (bij _).2 ⟨(e.symm.map_projective_iff _).2 ((bij P).1 hP).1, (e.symm.map_injective_iff _).2 ((bij P).1 hP).2⟩,
      (ae _).2 inferInstance⟩
  · intro X
    obtain ⟨P,p,hP,hp⟩ := h.2.2 (e.functor.obj X)
    have := (am p).1 hp
    have := e.inverse.map_mono p
    exact ⟨e.inverse.obj P, e.unitIso.hom.app X ≫ e.inverse.map p,
      (bij _).2 ⟨(e.symm.map_projective_iff _).2 ((bij P).1 hP).1, (e.symm.map_injective_iff _).2 ((bij P).1 hP).2⟩,
      (am _).2 inferInstance⟩

section
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]

def eqlift (e : C ≌ D) [e.functor.Additive] : Q C ⥤ Q D := CategoryTheory.Quotient.lift _ (e.functor ⋙ q D) (by
  rintro X Y f g ⟨P,a,b,hP,h⟩
  obtain ⟨hp,hi⟩ := (bij P).1 hP
  apply CategoryTheory.Quotient.sound
  refine ⟨e.functor.obj P, e.functor.map a, e.functor.map b,
    (bij _).2 ⟨(e.map_projective_iff _).2 hp, (e.map_injective_iff _).2 hi⟩, ?_⟩
  rw [← e.functor.map_sub, h, e.functor.map_comp])

lemma densityTransfer (e : C ≌ D) [e.functor.Additive] [e.inverse.Additive]
    (H : ∀ F : Cube ⥤ Q C, ∃ G : Cube ⥤ C, Nonempty ((G ⋙ q C) ≅ F))
    (F : Cube ⥤ Q D) : ∃ G : Cube ⥤ D, Nonempty ((G ⋙ q D) ≅ F) := by
  have : e.symm.functor.Additive := ‹e.inverse.Additive›
  let U := eqlift e.symm
  let V := eqlift e
  have hV : q C ⋙ V = e.functor ⋙ q D := rfl
  have hUV : q D ⋙ (U ⋙ V) = (e.inverse ⋙ e.functor) ⋙ q D := rfl
  let W : U ⋙ V ≅ 𝟭 (Q D) := CategoryTheory.Quotient.natIsoLift _
    (eqToIso hUV ≪≫ Functor.isoWhiskerRight e.counitIso (q D) ≪≫ Functor.leftUnitor (q D) ≪≫ (Functor.rightUnitor (q D)).symm)
  obtain ⟨G,⟨i⟩⟩ := H (F ⋙ U)
  exact ⟨G ⋙ e.functor, ⟨Functor.associator G e.functor (q D) ≪≫
    Functor.isoWhiskerLeft G (eqToIso hV.symm) ≪≫
    (Functor.associator G (q C) V).symm ≪≫
    Functor.isoWhiskerRight i V ≪≫ Functor.associator F U V ≪≫ Functor.isoWhiskerLeft F W ≪≫ Functor.rightUnitor F⟩⟩
end

abbrev lin {X Y : M} (f : X ⟶ Y) : X →ₗ[R] Y := f.hom.hom
abbrev wrap {X Y : M} (f : X →ₗ[R] Y) : X ⟶ Y := ⟨ModuleCat.ofHom f⟩
abbrev incl : M ⥤ ModuleCat R := forget₂ M (ModuleCat R)

lemma monoLin {X Y : M} (f : X ⟶ Y) : Mono f ↔ Function.Injective (lin f) := by
  change Mono f ↔ Function.Injective (incl.map f)
  rw [← ModuleCat.mono_iff_injective]
  exact ⟨fun h => incl.map_mono f, Functor.mono_of_mono_map incl⟩

lemma epiLin {X Y : M} (f : X ⟶ Y) : Epi f ↔ Function.Surjective (lin f) := by
  change Epi f ↔ Function.Surjective (incl.map f)
  rw [← ModuleCat.epi_iff_surjective]
  exact ⟨fun h => incl.map_epi f, Functor.epi_of_epi_map incl⟩

lemma lin_inj {X Y : M} {f g : X ⟶ Y} (h : lin f = lin g) : f = g := by
  ext x
  exact LinearMap.congr_fun h x

@[simp] lemma lin_comp {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : lin (f ≫ g) x = lin g (lin f x) := rfl
@[simp] lemma lin_id (X : M) (x : X) : lin (𝟙 X) x = x := rfl
@[simp] lemma lin_zero {X Y : M} (x : X) : lin (0 : X ⟶ Y) x = 0 := rfl
@[simp] lemma lin_sub {X Y : M} (f g : X ⟶ Y) (x : X) : lin (f - g) x = lin f x - lin g x := rfl

instance : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective (Int.castRingHom R) ZMod.intCast_surjective

lemma baerR : Module.Baer R R := by
  intro I g
  let a := Submodule.IsPrincipal.generator I
  let a' : I := ⟨a, Submodule.IsPrincipal.generator_mem I⟩
  have h : ∃ b : R, a * b = g a' := by
    have hfin : ∀ a c : R, (∀ t : R, t * a = 0 → t * c = 0) → ∃ b : R, a * b = c := by decide
    apply hfin
    intro t ht
    have hz : t • a' = 0 := Subtype.ext ht
    simpa using congrArg g hz
  obtain ⟨b, hb⟩ := h
  refine ⟨LinearMap.mulRight R b, ?_⟩
  intro x hx
  obtain ⟨r, hr⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
  have hs : (⟨x, hx⟩ : I) = r • a' := Subtype.ext hr
  rw [hs, g.map_smul, ← hb]
  change x * b = r * (a * b)
  rw [hr, smul_eq_mul, mul_assoc]

lemma separate (X : M) (x : X) (hx : x ≠ 0) : ∃ f : X →ₗ[R] R, f x ≠ 0 := by
  let p : R →ₗ[R] X := (LinearMap.id : R →ₗ[R] R).smulRight x
  let I : Ideal R := p.ker
  let a := Submodule.IsPrincipal.generator I
  have hf : ∀ a : R, (∃ b : R, b * a = 1) ∨ (∃ b : R, b ≠ 0 ∧ a * b = 0) := by decide
  obtain ⟨b, hb, hab⟩ : ∃ b : R, b ≠ 0 ∧ a * b = 0 := by
    rcases hf a with ⟨b,hb⟩ | h
    · exfalso
      apply hx
      have hm : a ∈ I := Submodule.IsPrincipal.generator_mem I
      change p a = 0 at hm
      have he := p.map_smul b a
      rw [hm, smul_zero, smul_eq_mul, hb] at he
      simpa [p] using he
    · exact h
  let q : R →ₗ[R] R := LinearMap.mulRight R b
  have hker : p.ker ≤ q.ker := by
    intro r hr
    obtain ⟨s,hs⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hr
    change r * b = 0
    rw [hs, smul_eq_mul, mul_assoc, hab, mul_zero]
  let g : p.range →ₗ[R] R := (p.ker.liftQ q hker).comp p.quotKerEquivRange.symm.toLinearMap
  obtain ⟨f,hf⟩ := baerR.extension_property p.range.subtype Subtype.val_injective g
  refine ⟨f, ?_⟩
  have he := LinearMap.congr_fun hf (p.rangeRestrict 1)
  change f (p 1) = (p.ker.liftQ q hker) (p.quotKerEquivRange.symm (p.rangeRestrict 1)) at he
  have h₁ : p.quotKerEquivRange.symm (p.rangeRestrict 1) = p.ker.mkQ 1 := by
    apply p.quotKerEquivRange.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [h₁] at he
  change f (p 1) = q 1 at he
  have he' : f x = b := by simpa [p, q] using he
  rwa [he']

abbrev freeObj (ι : Type) [Finite ι] : M := FGModuleCat.of R (ι → R)

lemma free_good (ι : Type) [Finite ι] : Projective (freeObj ι) ∧ Injective (freeObj ι) := by
  constructor
  · constructor
    intro X Y f p hp
    obtain ⟨g,hg⟩ := Module.projective_lifting_property (lin p) (lin f) ((epiLin p).1 hp)
    exact ⟨wrap g, lin_inj hg⟩
  · constructor
    intro X Y f i hi
    classical
    have h : ∀ j : ι, ∃ g : Y →ₗ[R] R, g.comp (lin i) = (LinearMap.proj j).comp (lin f) := fun j =>
      baerR.extension_property (lin i) ((monoLin i).1 hi) ((LinearMap.proj j).comp (lin f))
    choose g hg using h
    refine ⟨wrap (LinearMap.pi g), lin_inj ?_⟩
    ext x j
    exact LinearMap.congr_fun (hg j) x

lemma free_epi (X : M) : ∃ n : ℕ, ∃ f : freeObj (Fin n) ⟶ X, Epi f := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' R X
  exact ⟨n,wrap p,(epiLin _).2 hp⟩

lemma frobM : IsFrobenius (@S M _ _) := by
  refine ⟨exactS, ?_, ?_⟩
  · intro X
    obtain ⟨n,p,hp⟩ := free_epi X
    exact ⟨_,p,(bij _).2 (free_good (Fin n)),(ae _).2 hp⟩
  · intro X
    have hfin : Finite X := by
      obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' R X
      exact Finite.of_surjective p hp
    let ι := X →ₗ[R] R
    have hι : Finite ι := Finite.of_injective (fun f : ι => (f : X → R)) DFunLike.coe_injective
    let p : X →ₗ[R] (ι → R) := LinearMap.pi fun f => f
    refine ⟨freeObj ι,wrap p,(bij _).2 (free_good ι),(am _).2 ((monoLin _).2 ?_)⟩
    apply (LinearMap.ker_eq_bot).1
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    by_contra hn
    obtain ⟨f,hf⟩ := separate X x hn
    exact hf (congrFun (LinearMap.mem_ker.1 hx) f)

instance mod2 : Module R (ZMod 2) := AddCommGroup.zmodModule (by decide : ∀ x : ZMod 2, (8 : ℕ) • x = 0)
instance mod4 : Module R (ZMod 4) := AddCommGroup.zmodModule (by decide : ∀ x : ZMod 4, (8 : ℕ) • x = 0)
abbrev A : M := FGModuleCat.of R (ZMod 4)
abbrev B : M := FGModuleCat.of R (ZMod 2)
abbrev Ra : M := FGModuleCat.of R R

abbrev f : A ⟶ B := wrap ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toZModLinearMap 8)
abbrev p : Ra ⟶ A := wrap ((ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)).toAddMonoidHom.toZModLinearMap 8)
def g : B ⟶ A := wrap (show ZMod 2 →ₗ[R] ZMod 4 from
  { toFun := fun x => (x.val : ZMod 4) * 2, map_add' := by decide, map_smul' := by decide })
def i : A ⟶ Ra := wrap (show ZMod 4 →ₗ[R] R from
  { toFun := fun x => (x.val : R) * 2, map_add' := by decide, map_smul' := by decide })

lemma freeR : IsBijectiveObject S Ra := by
  apply (bij _).2
  constructor
  · constructor
    intro X Y f p hp
    obtain ⟨g,hg⟩ := Module.projective_lifting_property (lin p) (lin f) ((epiLin p).1 hp)
    exact ⟨wrap g, lin_inj hg⟩
  · constructor
    intro X Y f i hi
    obtain ⟨g,hg⟩ := baerR.extension_property (lin i) ((monoLin i).1 hi) (lin f)
    exact ⟨wrap g, lin_inj hg⟩

lemma fg : f ≫ g = i ≫ p := by
  apply lin_inj
  apply LinearMap.ext
  exact (show ∀ x : ZMod 4, lin g (lin f x) = lin p (lin i x) by decide)

lemma gf : g ≫ f = 0 := by
  apply lin_inj
  apply LinearMap.ext
  exact (show ∀ x : ZMod 2, lin f (lin g x) = 0 by decide)

lemma fone : lin f 1 = 1 := by decide
lemma gone : lin g 1 = (2:R) • (1:A) := by decide
lemma annA : ∀ x : A, (4:R) • x = 0 := by decide
lemma annB : ∀ x : B, (2:R) • x = 0 := by decide
lemma fkill : ∀ x : A, (2:R) • x = 0 → lin f x = 0 := by decide
lemma four : (4:R) = 2 * 2 := by decide
lemma annB' (x : B) : (4:R) • x = 0 := by rw [four, mul_smul, annB]

def K (X : M) : Prop := (∀ x : X, (4:R) • x = 0 → ∃ y : X, x = (2:R) • y) ∧
  (∀ x : X, (2:R) • x = 0 → ∃ y : X, x = (4:R) • y)

lemma freeK (ι : Type) [Finite ι] : K (freeObj ι) := by
  classical
  have h₄ : ∀ x : R, 4*x = 0 → ∃ y : R, x = 2*y := by decide
  have h₂ : ∀ x : R, 2*x = 0 → ∃ y : R, x = 4*y := by decide
  constructor
  · intro x hx
    have hh (j : ι) : ∃ y : R, x j = 2*y := h₄ _ (congrFun hx j)
    choose y hy using hh
    exact ⟨y,funext hy⟩
  · intro x hx
    have hh (j : ι) : ∃ y : R, x j = 4*y := h₂ _ (congrFun hx j)
    choose y hy using hh
    exact ⟨y,funext hy⟩

lemma retrK {X Y : M} (a : X ⟶ Y) (b : Y ⟶ X) (h : a ≫ b = 𝟙 X) (k : K Y) : K X := by
  have hb (x : X) : lin b (lin a x) = x := by
    simpa using LinearMap.congr_fun (congrArg (fun z => lin z) h) x
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := k.1 (lin a x) (by rw [← LinearMap.map_smul, hx, map_zero])
    refine ⟨lin b y, ?_⟩
    rw [← hb x, hy, LinearMap.map_smul]
  · intro x hx
    obtain ⟨y,hy⟩ := k.2 (lin a x) (by rw [← LinearMap.map_smul, hx, map_zero])
    refine ⟨lin b y, ?_⟩
    rw [← hb x, hy, LinearMap.map_smul]

lemma projK (P : M) (hp : Projective P) : K P := by
  obtain ⟨n,b,hb⟩ := free_epi P
  obtain ⟨a,ha⟩ := @Projective.factors _ _ _ hp _ _ (𝟙 P) b hb
  exact retrK a b ha (freeK (Fin n))

lemma rEq {X Y : M} {f g : X ⟶ Y} (h : (q M).map f = (q M).map g) : stableRel S f g :=
  (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h

lemma diff4 {X Y : M} {f g : X ⟶ Y} (h : (q M).map f = (q M).map g) (x : X) (hx : (4:R) • x = 0) :
    ∃ y : Y, lin f x - lin g x = (2:R) • y := by
  obtain ⟨P,a,b,hP,hab⟩ := rEq h
  obtain ⟨z,hz⟩ := (projK P ((bij P).1 hP).1).1 (lin a x) (by rw [← LinearMap.map_smul,hx,map_zero])
  exact ⟨lin b z, by simpa [hz] using LinearMap.congr_fun (congrArg (fun w => lin w) hab) x⟩

lemma diff2 {X Y : M} {f g : X ⟶ Y} (h : (q M).map f = (q M).map g) (x : X) (hx : (2:R) • x = 0) :
    ∃ y : Y, lin f x - lin g x = (4:R) • y := by
  obtain ⟨P,a,b,hP,hab⟩ := rEq h
  obtain ⟨z,hz⟩ := (projK P ((bij P).1 hP).1).2 (lin a x) (by rw [← LinearMap.map_smul,hx,map_zero])
  exact ⟨lin b z, by simpa [hz] using LinearMap.congr_fun (congrArg (fun w => lin w) hab) x⟩

abbrev p0 : Cube := (0,0,0)
abbrev p1 : Cube := (0,0,1)
abbrev p2 : Cube := (0,1,0)
abbrev p3 : Cube := (0,1,1)
abbrev p4 : Cube := (1,0,0)
abbrev p5 : Cube := (1,0,1)
abbrev p6 : Cube := (1,1,0)
abbrev p7 : Cube := (1,1,1)
instance (x y : Cube) : Decidable (x ≤ y) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (x y : Cube) : Subsingleton (x ⟶ y) := inferInstanceAs (Subsingleton ((_ ⟶ _) × (_ ⟶ _) × (_ ⟶ _)))
abbrev ar (x y : Cube) (h : x ≤ y := by decide) : x ⟶ y := (homOfLE h.1, homOfLE h.2.1, homOfLE h.2.2)
lemma lh {x y : Cube} (m : x ⟶ y) : x ≤ y := ⟨leOfHom m.1, leOfHom m.2.1, leOfHom m.2.2⟩

section
variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C]
abbrev objs (A B O : C) (x : Cube) : C := if x = p0 ∨ x = p3 then A else if x = p1 ∨ x = p7 then B else O
variable {A B O : C} (f : A ⟶ B) (g : B ⟶ A)
def cm (x y : Cube) : objs A B O x ⟶ objs A B O y :=
  if e : x = y then eqToHom (congrArg (objs A B O) e) else
  if e : x = p0 ∧ y = p1 then by rcases e with ⟨rfl,rfl⟩; exact f else
  if e : x = p1 ∧ y = p3 then by rcases e with ⟨rfl,rfl⟩; exact g else
  if e : x = p3 ∧ y = p7 then by rcases e with ⟨rfl,rfl⟩; exact f else 0
lemma cm_eq (x : Cube) : cm (O := O) f g x x = 𝟙 _ := by simp [cm]
lemma cm01 : cm (O := O) f g p0 p1 = f := by rfl
lemma cm13 : cm (O := O) f g p1 p3 = g := by rfl
lemma cm37 : cm (O := O) f g p3 p7 = f := by rfl

def edge (x y : Cube) : Prop := (x = p0 ∧ y = p1) ∨ (x = p1 ∧ y = p3) ∨ (x = p3 ∧ y = p7)
instance (x y : Cube) : Decidable (edge x y) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
lemma cmZero {x y : Cube} (h : x ≠ y) (he : ¬edge x y) : cm (O := O) f g x y = 0 := by
  simp only [edge, not_or] at he
  simp [cm, h, he.1, he.2.1, he.2.2]
lemma noedge {x y z : Cube} (h : x ≤ y) (h' : y ≤ z) (n : x ≠ y) (n' : y ≠ z) : ¬ edge x z := by
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  all_goals obtain ⟨a,b,c⟩ := y
  · exact (show ∀ a b c : Fin 2, p0 ≤ (a,b,c) → (a,b,c) ≤ p1 → p0 ≠ (a,b,c) → (a,b,c) ≠ p1 → False by decide) a b c h h' n n'
  · exact (show ∀ a b c : Fin 2, p1 ≤ (a,b,c) → (a,b,c) ≤ p3 → p1 ≠ (a,b,c) → (a,b,c) ≠ p3 → False by decide) a b c h h' n n'
  · exact (show ∀ a b c : Fin 2, p3 ≤ (a,b,c) → (a,b,c) ≤ p7 → p3 ≠ (a,b,c) → (a,b,c) ≠ p7 → False by decide) a b c h h' n n'

def cube (T : C ⥤ D) (hfg : T.map (f ≫ g) = T.map 0) (hgf : T.map (g ≫ f) = T.map 0) : Cube ⥤ D where
  obj x := T.obj (objs A B O x)
  map {x y} _ := T.map (cm f g x y)
  map_id x := by rw [cm_eq, T.map_id]
  map_comp {x y z} m n := by
    by_cases hx : x = y
    · subst y
      rw [cm_eq, T.map_id, Category.id_comp]
    by_cases hy : y = z
    · subst z
      rw [cm_eq, T.map_id, Category.comp_id]
    have hxz : x ≠ z := by
      intro he
      subst z
      exact hx (le_antisymm (lh m) (lh n))
    rw [cmZero f g hxz (noedge (lh m) (lh n) hx hy), ← T.map_comp]
    by_cases hxy : edge x y
    · by_cases hyz : edge y z
      · rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases hyz with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
        all_goals try (exfalso; revert h; decide)
        · rw [cm01, cm13]
          exact hfg.symm
        · rw [cm13, cm37]
          exact hgf.symm
      · rw [cmZero f g hy hyz, comp_zero]
    · rw [cmZero f g hx hxy, zero_comp]
end

abbrev atMap (G : Cube ⥤ M) (x y : Cube) (h : x ≤ y := by decide) : G.obj x →ₗ[R] G.obj y := lin (G.map (ar x y h))
lemma atMap_comp (G : Cube ⥤ M) (x y z : Cube) {xy : x ≤ y} {yz : y ≤ z} (a : G.obj x) :
    (atMap G y z yz) ((atMap G x y xy) a) = (atMap G x z (le_trans xy yz)) a := by
  change lin (G.map (ar x y xy) ≫ G.map (ar y z yz)) a = _
  rw [← G.map_comp, Subsingleton.elim (ar x y xy ≫ ar y z yz) (ar x z (le_trans xy yz))]

lemma obstruct (G : Cube ⥤ M) (k2 : K (G.obj p2)) (k4 : K (G.obj p4)) (k5 : K (G.obj p5)) (k6 : K (G.obj p6))
    (a : G.obj p0) (b : G.obj p1) (c : G.obj p3) (p : G.obj p7 →ₗ[R] B)
    (ha : (4:R) • a = 0) (hb : (2:R) • b = 0)
    (h01 : ∃ v, (atMap G p0 p1) a - b = (2:R) • v)
    (h13 : ∃ w, (atMap G p1 p3) b - (2:R) • c = (4:R) • w)
    (h37 : ∀ x : G.obj p3, (2:R) • x = 0 → p ((atMap G p3 p7) x) = 0)
    (hc : p ((atMap G p3 p7) c) ≠ 0) : False := by
  obtain ⟨e,he⟩ := k2.1 ((atMap G p0 p2) a) (by rw [← LinearMap.map_smul, ha, map_zero])
  obtain ⟨f,hf⟩ := k4.1 ((atMap G p0 p4) a) (by rw [← LinearMap.map_smul, ha, map_zero])
  obtain ⟨v,hv⟩ := h01
  obtain ⟨w,hw⟩ := h13
  have h26 : (2:R) • (atMap G p2 p6) e = (2:R) • (atMap G p4 p6) f := by
    rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← he, ← hf, atMap_comp, atMap_comp]
  obtain ⟨q,hq⟩ := k6.2 ((atMap G p2 p6) e - (atMap G p4 p6) f) (by rw [smul_sub, h26, sub_self])
  have heq : p ((atMap G p2 p7) e) = p ((atMap G p4 p7) f) := by
    have hh := congrArg (fun x => p ((atMap G p6 p7) x)) hq
    rw [map_sub, map_sub, atMap_comp, atMap_comp, LinearMap.map_smul, LinearMap.map_smul, annB'] at hh
    exact sub_eq_zero.mp hh
  obtain ⟨t,ht⟩ := k5.2 ((atMap G p1 p5) b) (by rw [← LinearMap.map_smul, hb, map_zero])
  have h45 : (2:R) • (atMap G p4 p5) f = (atMap G p1 p5) b + (2:R) • (atMap G p1 p5) v := by
    rw [← LinearMap.map_smul, ← hf, atMap_comp, ← atMap_comp G p0 p1 p5 (xy := by decide) (yz := by decide)]
    rw [sub_eq_iff_eq_add.mp hv, map_add, LinearMap.map_smul, add_comm]
  have h45' : (2:R) • ((atMap G p4 p5) f - (atMap G p1 p5) v - (2:R) • t) = 0 := by
    rw [smul_sub, smul_sub, h45, add_sub_cancel_right, ← mul_smul, ← four, ht, sub_self]
  obtain ⟨s,hs⟩ := k5.2 _ h45'
  have hfq : p ((atMap G p4 p7) f) = p ((atMap G p1 p7) v) := by
    have hh := congrArg (fun x => p ((atMap G p5 p7) x)) hs
    simp only [map_sub, LinearMap.map_smul, atMap_comp, annB, annB', sub_zero] at hh
    exact sub_eq_zero.mp hh
  have h23 : (2:R) • (atMap G p2 p3) e = (atMap G p1 p3) b + (2:R) • (atMap G p1 p3) v := by
    rw [← LinearMap.map_smul, ← he, atMap_comp, ← atMap_comp G p0 p1 p3 (xy := by decide) (yz := by decide)]
    rw [sub_eq_iff_eq_add.mp hv, map_add, LinearMap.map_smul, add_comm]
  have h23' : (2:R) • ((atMap G p2 p3) e - (atMap G p1 p3) v - c - (2:R) • w) = 0 := by
    rw [smul_sub, smul_sub, smul_sub, h23, add_sub_cancel_right, hw, ← mul_smul, ← four, sub_self]
  have hh := h37 _ h23'
  simp only [map_sub, LinearMap.map_smul, atMap_comp, annB, sub_zero] at hh
  rw [heq, hfq, sub_self, zero_sub, neg_eq_zero] at hh
  exact hc hh

lemma counter : ∃ F : Cube ⥤ Q M, ¬ ∃ G : Cube ⥤ M, Nonempty ((G ⋙ q M) ≅ F) := by
  have hfg : (q M).map (f ≫ g) = (q M).map 0 := by
    apply CategoryTheory.Quotient.sound
    exact ⟨Ra,i,p,freeR,by rw [sub_zero,fg]⟩
  have hgf : (q M).map (g ≫ f) = (q M).map 0 := congrArg (fun x => (q M).map x) gf
  let F := cube (O := (0 : M)) f g (q M) hfg hgf
  refine ⟨F, ?_⟩
  rintro ⟨G, ⟨e⟩⟩
  have hU (x : Cube) : ∃ a : G.obj x ⟶ objs A B 0 x, (q M).map a = e.hom.app x := (q M).map_surjective _
  have hV (x : Cube) : ∃ a : objs A B 0 x ⟶ G.obj x, (q M).map a = e.inv.app x := (q M).map_surjective _
  choose u hu using hU
  choose v hv using hV
  have kinv (x : Cube) (hz : objs A B 0 x = 0) : K (G.obj x) := by
    have zz : IsZero (objs A B 0 x) := by
      rw [hz]
      exact isZero_zero M
    have h : (q M).map (u x ≫ v x) = (q M).map (𝟙 (G.obj x)) := by
      rw [(q M).map_comp, hu, hv, (q M).map_id]
      exact (e.app x).hom_inv_id
    rw [zz.eq_of_tgt (u x) 0, zero_comp] at h
    obtain ⟨P,a,b,hP,hab⟩ := rEq h.symm
    rw [sub_zero] at hab
    exact retrK a b hab.symm (projK P ((bij P).1 hP).1)
  have invNat {x y : Cube} (a : x ⟶ y) :
      (q M).map (v x ≫ G.map a) = (q M).map (cm (O := (0 : M)) f g x y ≫ v y) := by
    rw [(q M).map_comp, (q M).map_comp, hv, hv]
    exact (e.inv.naturality a).symm
  have homNat {x y : Cube} (a : x ⟶ y) :
      (q M).map (G.map a ≫ u y) = (q M).map (u x ≫ cm (O := (0 : M)) f g x y) := by
    rw [(q M).map_comp, (q M).map_comp, hu, hu]
    exact e.hom.naturality a
  let va : A ⟶ G.obj p0 := v p0
  let vb : B ⟶ G.obj p1 := v p1
  let vc : A ⟶ G.obj p3 := v p3
  let vd : B ⟶ G.obj p7 := v p7
  let uc : G.obj p3 ⟶ A := u p3
  let ud : G.obj p7 ⟶ B := u p7
  refine obstruct G (kinv p2 rfl) (kinv p4 rfl) (kinv p5 rfl) (kinv p6 rfl)
    (lin va 1) (lin vb 1) (lin vc 1) (lin ud) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← LinearMap.map_smul, annA, map_zero]
  · rw [← LinearMap.map_smul, annB, map_zero]
  · have h := invNat (ar p0 p1)
    change (q M).map (va ≫ G.map (ar p0 p1)) = (q M).map (f ≫ vb) at h
    simpa only [lin_comp,fone] using diff4 h (1:A) (annA 1)
  · have h := invNat (ar p1 p3)
    change (q M).map (vb ≫ G.map (ar p1 p3)) = (q M).map (g ≫ vc) at h
    simpa only [lin_comp,gone,LinearMap.map_smul] using diff2 h (1:B) (annB 1)
  · intro x hx
    have h := homNat (ar p3 p7)
    change (q M).map (G.map (ar p3 p7) ≫ ud) = (q M).map (uc ≫ f) at h
    obtain ⟨y,hy⟩ := diff2 h x hx
    have hh : (2:R) • lin uc x = 0 := by rw [← LinearMap.map_smul,hx,map_zero]
    simpa only [lin_comp, fkill _ hh, annB', sub_zero] using hy
  · have h := invNat (ar p3 p7)
    change (q M).map (vc ≫ G.map (ar p3 p7)) = (q M).map (f ≫ vd) at h
    obtain ⟨y,hy⟩ := diff4 h (1:A) (annA 1)
    have hh := congrArg (lin ud) hy
    have h' : (q M).map (v p7 ≫ u p7) = (q M).map (𝟙 B) := by
      rw [(q M).map_comp, hv, hu, (q M).map_id]
      exact (e.app p7).inv_hom_id
    change (q M).map (vd ≫ ud) = (q M).map (𝟙 B) at h'
    obtain ⟨z,hz⟩ := diff2 h' (1:B) (annB 1)
    have hf' : lin ud (lin vd 1) = 1 := by
      exact sub_eq_zero.mp (by simpa only [lin_comp,lin_id,annB'] using hz)
    have hh' : lin ud ((atMap G p3 p7) (lin vc 1)) - (1:B) = 0 := by
      simpa only [lin_comp,fone,map_sub,LinearMap.map_smul,annB,hf'] using hh
    rw [sub_eq_zero.mp hh']
    exact one_ne_zero

abbrev T := SmallModel.{0} M
universe u v
abbrev C := ULiftHom.{v} (ULift.{u} T)

lemma finish (H : ∀ (E : Type u) [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
      (S : ObjectProperty (ShortComplex E)), IsFrobenius S →
        ∀ F : Cube ⥤ CategoryTheory.Quotient (stableRel S),
          ∃ G : Cube ⥤ E, Nonempty ((G ⋙ CategoryTheory.Quotient.functor (stableRel S)) ≅ F)) : False := by
  let : Category.{0} (ULift.{u} T) := uliftCategory T
  let e : C.{u,v} ≌ M := ((ULift.equivalence).trans ULiftHom.equiv).symm.trans (equivSmallModel M).symm
  let : Preadditive C.{u,v} := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  have : HasFiniteProducts C.{u,v} := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let : Abelian C.{u,v} := abelianOfEquivalence e.functor
  have : HasFiniteBiproducts C.{u,v} := HasFiniteBiproducts.of_hasFiniteProducts
  have : e.functor.Additive := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  have : e.inverse.Additive := e.additive_inverse_of_FullyFaithful
  obtain ⟨F,hF⟩ := counter
  exact hF (densityTransfer e (H C S (pullFrob e frobM)) F)

end CubeWork

theorem OMA.solution : type_of% @OMA.S_mo_39431.main := by
  intro H
  exact CubeWork.finish H
