import OMAStatements.S_mo_248753

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Triangulated Limits ZeroObject

namespace OMA.VerdierExample

abbrev A := FGModuleRepr ℤ

noncomputable abbrev J : A ≌ FGModuleCat.{0} ℤ := (FGModuleRepr.embed.{0} ℤ).asEquivalence

noncomputable instance : Preadditive A := Preadditive.ofFullyFaithful J.fullyFaithfulFunctor

instance : HasFiniteLimits A := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence J.functor⟩

noncomputable instance : Abelian A := abelianOfEquivalence J.functor

abbrev K := HomotopyCategory A (ComplexShape.up ℤ)

noncomputable instance : HasDerivedCategory.{0} A := HasDerivedCategory.standard A

abbrev I := FGModuleCat.of ℤ ℤ

def m : I ⟶ I := FGModuleCat.ofHom (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

lemma m_mono : Mono m := by
  apply Functor.mono_of_mono_map (forget₂ (FGModuleCat ℤ) (ModuleCat ℤ))
  apply (ModuleCat.mono_iff_injective _).2
  change ∀ ⦃x y : ℤ⦄, (2 : ℤ) * x = 2 * y → x = y
  intro x y h
  omega

lemma m_not_split (r : I ⟶ I) (hr : m ≫ r = 𝟙 I) : False := by
  have hh := congrArg (fun f : I ⟶ I => f.hom.hom (1 : ℤ)) hr
  change r.hom.hom (1 + 1 : ℤ) = 1 at hh
  rw [map_add] at hh
  let z : ℤ := r.hom.hom (1 : ℤ)
  have hz : z + z = 1 := hh
  omega

lemma non_split_exists : ∃ (X : A) (f : X ⟶ X), Mono f ∧ ∀ r, f ≫ r ≠ 𝟙 X := by
  have : Mono m := m_mono
  refine ⟨J.inverse.obj I, J.inverse.map m, inferInstance, ?_⟩
  intro r hr
  obtain ⟨r', rfl⟩ := J.inverse.map_surjective r
  apply m_not_split r'
  apply J.inverse.map_injective
  simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using hr

lemma stalk_zero {B : Type*} [Category B] [Abelian B] (X Y : B) (n m : ℤ) (h : n ≠ m)
    (f : (CochainComplex.singleFunctor B n).obj X ⟶ (CochainComplex.singleFunctor B m).obj Y) :
    f = 0 := by
  ext i
  change f.f i = 0
  by_cases hi : i = n
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (hi.trans_ne h)).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _

lemma q_not_full {B : Type*} [Category B] [Abelian B] [HasDerivedCategory B]
    {X : B} (f : X ⟶ X) [Mono f] (hf : ∀ r, f ≫ r ≠ 𝟙 X) :
    ¬ (DerivedCategory.Q (C := B)).Full := by
  intro h
  let S := ShortComplex.cokernelSequence f
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f)
    ‹Mono f› (inferInstance : Epi (cokernel.π f))
  let T := hs.singleTriangle
  have ht : T ∈ distTriang (DerivedCategory B) := hs.singleTriangle_distinguished
  let K₁ := (CochainComplex.singleFunctor B 0).obj S.X₁
  let K₃ := (CochainComplex.singleFunctor B 0).obj S.X₃
  let Q := DerivedCategory.Q (C := B)
  have : Q.Full := h
  let e : Q.obj (K₁⟦(1 : ℤ)⟧) ≅ (Q.obj K₁)⟦(1 : ℤ)⟧ := (Q.commShiftIso 1).app K₁
  let δ : Q.obj K₃ ⟶ (Q.obj K₁)⟦(1 : ℤ)⟧ := T.mor₃
  obtain ⟨g, hg⟩ := Q.map_surjective (δ ≫ e.inv)
  let i : K₁⟦(1 : ℤ)⟧ ≅ (CochainComplex.singleFunctor B (-1)).obj S.X₁ :=
    ((CochainComplex.singleFunctors B).shiftIso 1 (-1) 0 (by decide)).app S.X₁
  have hg₀ : g = 0 := by
    have zz := stalk_zero S.X₃ S.X₁ 0 (-1) (by decide) (g ≫ i.hom)
    simpa using congrArg (fun a => a ≫ i.inv) zz
  have ht₀ : T.mor₃ = 0 := by
    rw [hg₀, Functor.map_zero] at hg
    change δ = 0
    simpa using congrArg (fun a => a ≫ e.hom) hg.symm
  obtain ⟨r, hr⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang T ht) (𝟙 T.obj₁) (by
    simp [Triangle.invRotate, ht₀] <;> exact zero_comp)
  let U := DerivedCategory.singleFunctor B 0
  obtain ⟨r', hr'⟩ := U.map_surjective (show U.obj X ⟶ U.obj X from r)
  apply hf r'
  apply U.map_injective
  change (𝟙 (U.obj X)) = U.map f ≫ r at hr
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hr']
  exact hr.symm

lemma liftFull {K₀ : Type*} [Category K₀] [Preadditive K₀] [HasZeroObject K₀]
    [HasShift K₀ ℤ] [∀ n : ℤ, (shiftFunctor K₀ n).Additive]
    [Pretriangulated K₀] [IsTriangulated K₀]
    {D : Type*} [Category D] (E : K₀ ≌ D)
    (h : ∀ [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
      [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
      (P : ObjectProperty D) [P.IsTriangulated], P.trW.Q.Full)
    (P : ObjectProperty K₀) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] : P.trW.Q.Full := by
  let F := E.functor
  have : F.IsEquivalence := E.isEquivalence_functor
  let Z : ObjectProperty K₀ := IsZero
  have : Z.ContainsZero := ⟨0, isZero_zero _, isZero_zero _⟩
  have : Z.IsTriangulated := by
    refine { toIsTriangulatedClosed₂ := ?_, isStableUnderShiftBy := ?_ }
    · intro n
      constructor
      intro X hX
      exact (shiftFunctor K₀ n).map_isZero hX
    · constructor
      intro T hT h₁ h₃
      exact Z.le_isoClosure _ (T.isZero₂_of_isZero₁₃ hT h₁ h₃)
  let W := Z.trW
  have : W.HasLeftCalculusOfFractions := (inferInstance : Z.trW.HasLeftCalculusOfFractions)
  have : W.IsCompatibleWithTriangulation := (inferInstance : Z.trW.IsCompatibleWithTriangulation)
  have : F.IsLocalization W := by
    apply Functor.IsLocalization.of_isEquivalence
    rintro X Y f ⟨Y', g, k, hT, hZ⟩
    exact ((Triangle.mk f g k).isZero₃_iff_isIso₁ hT).mp hZ
  letI : Preadditive D := Localization.preadditive F W
  letI : HasZeroObject D := ⟨⟨F.obj 0, (Functor.map_isZero F (isZero_zero K₀))⟩⟩
  letI : HasShift D ℤ := HasShift.localized F W ℤ
  letI : F.CommShift ℤ := Functor.CommShift.localized F W ℤ
  have : F.Additive := Localization.functor_additive F W
  have (n : ℤ) : (shiftFunctor D n).Additive := by
    rw [Localization.functor_additive_iff F W]
    exact Functor.additive_of_iso (F.commShiftIso n)
  letI : Pretriangulated D := Triangulated.Localization.pretriangulated F W
  have : F.IsTriangulated := Triangulated.Localization.isTriangulated_functor F W
  have : IsTriangulated D := Triangulated.Localization.isTriangulated F W
  let P' := P.map F
  have : P'.IsTriangulated := (inferInstance : (P.map F).IsTriangulated)
  have : P'.trW.Q.Full := h P'
  have pe : P'.inverseImage F = P := by
    funext X
    apply propext
    constructor
    · rintro ⟨Y, hY, ⟨i⟩⟩
      exact P.prop_of_iso (E.fullyFaithfulFunctor.preimageIso i) hY
    · intro hX
      exact ⟨X, hX, ⟨Iso.refl _⟩⟩
  have we : P.trW = P'.trW.inverseImage F := by
    ext X Y f
    change P.trW f ↔ P'.trW (F.map f)
    have hw := P'.inverseImage_trW_iff F (s := f)
    rwa [pe] at hw
  let Φ := LocalizerMorphism.ofEq (F := F) we
  have : Φ.functor.IsEquivalence := ‹F.IsEquivalence›
  have : Φ.IsInduced := ⟨we.symm⟩
  have : Φ.IsLocalizedEquivalence := Φ.isLocalizedEquivalence_of_isInduced
  let L := F ⋙ P'.trW.Q
  have : L.IsLocalization P.trW := (inferInstance : (Φ.functor ⋙ P'.trW.Q).IsLocalization P.trW)
  have : L.Full := (inferInstance : (F ⋙ P'.trW.Q).Full)
  have : (L ⋙ (Localization.equivalenceFromModel L P.trW).inverse).Full := inferInstance
  exact Functor.Full.of_iso (Localization.compEquivalenceFromModelInverseIso L P.trW)

end OMA.VerdierExample

open OMA.VerdierExample

theorem OMA.solution : type_of% @OMA.S_mo_248753.main := by
  intro h
  let E := ULiftHomULiftCategory.equiv K
  let P := HomotopyCategory.subcategoryAcyclic OMA.VerdierExample.A
  have : P.trW.Q.Full := liftFull E (fun P => h _ P) P
  let L := DerivedCategory.Qh (C := OMA.VerdierExample.A)
  have : L.IsLocalization P.trW := (inferInstance : (DerivedCategory.Qh (C := OMA.VerdierExample.A)).IsLocalization (HomotopyCategory.subcategoryAcyclic OMA.VerdierExample.A).trW)
  have : (P.trW.Q ⋙ (Localization.equivalenceFromModel L P.trW).functor).Full := inferInstance
  have : L.Full := Functor.Full.of_iso (Localization.qCompEquivalenceFromModelFunctorIso L P.trW)
  let G := HomotopyCategory.quotient OMA.VerdierExample.A (ComplexShape.up ℤ)
  have : (G ⋙ L).Full := inferInstance
  have hQ : (DerivedCategory.Q (C := OMA.VerdierExample.A)).Full :=
    Functor.Full.of_iso (DerivedCategory.quotientCompQhIso OMA.VerdierExample.A)
  obtain ⟨X, f, hm, hn⟩ := non_split_exists
  exact q_not_full f hn hQ
