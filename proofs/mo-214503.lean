import OMAStatements.S_mo_214503

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_214503

lemma oma_affine_cancel {a b : integerBase ⟶ affineChart}
    (h : genericMap ≫ a = genericMap ≫ b) : a = b := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective a
  obtain ⟨g, rfl⟩ := Spec.map_surjective b
  change Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)) ≫ Spec.map f =
    Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)) ≫ Spec.map g at h
  have hh := Spec.map_injective (by simpa only [Spec.map_comp] using h :
    Spec.map (f ≫ CommRingCat.ofHom (algebraMap ℤ ℚ)) =
      Spec.map (g ≫ CommRingCat.ofHom (algebraMap ℤ ℚ)))
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply (FaithfulSMul.algebraMap_injective ℤ ℚ)
  exact congrArg (fun k : CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℚ => k.hom x) hh

lemma oma_generic (x : integerBase) : genericMap (default : Spec (CommRingCat.of ℚ)) ⤳ x := by
  let d : PrimeSpectrum ℚ := (default : Spec (CommRingCat.of ℚ))
  let y : PrimeSpectrum ℤ := x
  have hp : genericMap (default : Spec (CommRingCat.of ℚ)) = PrimeSpectrum.comap (algebraMap ℤ ℚ) d :=
    Spec.map_apply (CommRingCat.ofHom (algebraMap ℤ ℚ)) (default : Spec (CommRingCat.of ℚ))
  rw [hp]
  have hh : PrimeSpectrum.comap (algebraMap ℤ ℚ) d ⤳ y := by
    rw [← PrimeSpectrum.le_iff_specializes]
    intro n hn
    have hn' : algebraMap ℤ ℚ n ∈ (default : Spec (CommRingCat.of ℚ)).asIdeal := hn
    have hz : algebraMap ℤ ℚ n = 0 := by simpa using hn'
    have : n = 0 := (FaithfulSMul.algebraMap_injective ℤ ℚ) (by simpa using hz)
    simp [this]
  exact hh

lemma oma_origin_outside : chartOrigin (default : Spec (CommRingCat.of ℚ)) ∉ Set.range overlap.ι := by
  rw [Scheme.Opens.range_ι]
  change ¬ (Polynomial.X : Polynomial ℤ) ∉ (chartOrigin (default : Spec (CommRingCat.of ℚ)) : PrimeSpectrum (Polynomial ℤ)).asIdeal
  intro h
  apply h
  have hp : chartOrigin (default : Spec (CommRingCat.of ℚ)) =
      PrimeSpectrum.comap (Polynomial.eval₂RingHom (algebraMap ℤ ℚ) 0) (default : Spec (CommRingCat.of ℚ)) :=
    Spec.map_apply (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap ℤ ℚ) 0)) (default : Spec (CommRingCat.of ℚ))
  rw [hp]
  change Polynomial.eval₂RingHom (algebraMap ℤ ℚ) 0 Polynomial.X ∈ (default : Spec (CommRingCat.of ℚ)).asIdeal
  simp

lemma oma_zero : ∃ z : integerBase ⟶ affineChart, genericMap ≫ z = chartOrigin := by
  let f : CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℤ :=
    CommRingCat.ofHom (Polynomial.evalRingHom 0)
  refine ⟨Spec.map f, ?_⟩
  change Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)) ≫ Spec.map f =
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap ℤ ℚ) 0))
  rw [← Spec.map_comp]
  congr 1
  ext x <;> simp [f]

lemma oma_restrict {Y : Scheme} (p : Y ⟶ integerBase) (s : integerBase ⟶ Y)
    (hs : s ≫ p = 𝟙 integerBase) :
    restrictToGeneric p s hs ≫ pullback.fst p genericMap = genericMap ≫ s := by
  exact pullback.lift_fst (genericMap ≫ s) (𝟙 rationalBase) _

lemma oma_terminal {Y : Scheme} (p : Y ⟶ integerBase) (s : integerBase ⟶ Y) :
    s ≫ p = 𝟙 integerBase := by
  exact specZIsTerminal.hom_ext _ _

lemma oma_unique {Y : Scheme} (j k : affineChart ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]
    (cover : ∀ x : Y, x ∈ Set.range j ∨ x ∈ Set.range k)
    (apart : j (chartOrigin (default : Spec (CommRingCat.of ℚ))) ∉ Set.range k)
    (z : integerBase ⟶ affineChart) (hz : genericMap ≫ z = chartOrigin)
    (s : integerBase ⟶ Y) (hs : genericMap ≫ s = chartOrigin ≫ j) : s = z ≫ j := by
  have hpoint : s (genericMap (default : Spec (CommRingCat.of ℚ))) =
      j (chartOrigin (default : Spec (CommRingCat.of ℚ))) :=
    congrArg (fun f : rationalBase ⟶ Y => f (default : Spec (CommRingCat.of ℚ))) hs
  have hsub : Set.range s ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rcases cover (s x) with h | h
    · exact h
    · exfalso
      apply apart
      rw [← hpoint]
      exact (oma_generic x).mem_open ((IsOpenImmersion.isOpen_range k).preimage s.continuous) h
  let a := IsOpenImmersion.lift j s hsub
  have ha : a ≫ j = s := IsOpenImmersion.lift_fac j s hsub
  have e : a = z := by
    apply oma_affine_cancel
    apply (cancel_mono j).mp
    simp only [Category.assoc, ha, hs, hz]
  rw [← ha, e]

lemma oma_charts (X : PushoutCocone overlap.ι overlap.ι) (hX : IsColimit X) :
    IsOpenImmersion X.inl ∧ IsOpenImmersion X.inr ∧
    (∀ x : X.pt, x ∈ Set.range X.inl ∨ x ∈ Set.range X.inr) ∧
    (∀ a b : affineChart, X.inl a = X.inr b → a ∈ Set.range overlap.ι ∧ b ∈ Set.range overlap.ι) := by
  let F := span overlap.ι overlap.ι
  let e : X.pt ≅ colimit F := hX.coconePointUniqueUpToIso (colimit.isColimit F)
  have he (j : WalkingSpan) : X.ι.app j ≫ e.hom = colimit.ι F j :=
    hX.fac (colimit.cocone F) j
  have hl : X.inl ≫ e.hom = pushout.inl overlap.ι overlap.ι := he _
  have hr : X.inr ≫ e.hom = pushout.inr overlap.ι overlap.ι := he _
  have hl' : X.inl = pushout.inl overlap.ι overlap.ι ≫ e.inv := by
    simp [← hl, Category.assoc]
  have hr' : X.inr = pushout.inr overlap.ι overlap.ι ≫ e.inv := by
    simp [← hr, Category.assoc]
  have hlopen : IsOpenImmersion (pushout.inl overlap.ι overlap.ι) :=
    show IsOpenImmersion (colimit.ι F WalkingSpan.left) from inferInstance
  have hropen : IsOpenImmersion (pushout.inr overlap.ι overlap.ι) :=
    show IsOpenImmersion (colimit.ι F WalkingSpan.right) from inferInstance
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl']; exact IsOpenImmersion.comp _ _
  · rw [hr']; exact IsOpenImmersion.comp _ _
  · intro x
    obtain ⟨j, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F (e.hom x)
    have hh : X.ι.app j y = x := by
      apply e.hom.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, he]
      exact hy
    obtain (_ | _ | _) := j
    · left
      have hzero : overlap.ι ≫ X.inl = X.ι.app (none : WalkingSpan) := X.w WalkingSpan.Hom.fst
      exact ⟨overlap.ι y, (congrArg (fun m : overlap.toScheme ⟶ X.pt => m y) hzero).trans hh⟩
    · exact Or.inl ⟨y, hh⟩
    · exact Or.inr ⟨y, hh⟩
  · intro a b hab
    have hm : pushout.inl overlap.ι overlap.ι a = pushout.inr overlap.ι overlap.ι b := by
      calc
        _ = e.hom (X.inl a) := congrArg (fun m : affineChart ⟶ colimit F => m a) hl.symm
        _ = e.hom (X.inr b) := congrArg (fun x : X.pt => e.hom x) hab
        _ = _ := congrArg (fun m : affineChart ⟶ colimit F => m b) hr
    obtain ⟨k, fi, fj, z, hza, hzb⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp hm
    change @WidePushoutShape.Hom WalkingPair k WalkingSpan.left at fi
    change @WidePushoutShape.Hom WalkingPair k WalkingSpan.right at fj
    cases fi <;> cases fj
    exact ⟨⟨z, hza⟩, ⟨z, hzb⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_214503.main := by
  intro X hX i p
  obtain ⟨hl, hr, hc, hi⟩ := oma_charts X hX
  obtain ⟨z, hz⟩ := oma_zero
  let j := if i then X.inr else X.inl
  let k := if i then X.inl else X.inr
  have hj : IsOpenImmersion j := by cases i <;> first | exact hl | exact hr
  have hk : IsOpenImmersion k := by cases i <;> first | exact hl | exact hr
  have hcover (x : X.pt) : x ∈ Set.range j ∨ x ∈ Set.range k := by
    cases i
    · exact hc x
    · exact (hc x).symm
  have hapart : j (chartOrigin (default : Spec (CommRingCat.of ℚ))) ∉ Set.range k := by
    rintro ⟨y, hy⟩
    apply oma_origin_outside
    cases i
    · exact (hi _ _ hy.symm).1
    · exact (hi _ _ hy).2
  have hsection := oma_terminal p (z ≫ j)
  refine ⟨z ≫ j, ⟨hsection, ?_⟩, ?_⟩
  · exact (oma_restrict p _ hsection).trans (by rw [← Category.assoc, hz])
  · rintro s ⟨hs, he⟩
    exact @oma_unique X.pt j k hj hk hcover hapart z hz s ((oma_restrict p s hs).symm.trans he)