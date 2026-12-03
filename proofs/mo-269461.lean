import OMAStatements.S_mo_269461

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

lemma OMA.affineSurjectionOfCompact (X : Scheme) [CompactSpace X] :
    ∃ (Y : Scheme) (f : Y ⟶ X), IsAffine Y ∧ AlgebraicGeometry.Surjective f := by
  let C := X.affineCover.finiteSubcover
  letI (i : C.I₀) : IsAffine (C.X i) := by
    dsimp [C, Scheme.OpenCover.finiteSubcover_X]
    infer_instance
  refine ⟨∐ C.X, Sigma.desc C.f, inferInstance, ⟨?_⟩⟩
  intro x
  obtain ⟨y, hy⟩ := C.covers x
  refine ⟨Sigma.ι C.X (C.idx x) y, ?_⟩
  rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  exact hy

theorem OMA.solution : type_of% @OMA.S_mo_269461.main := by
  intro k _ _ X pX _ _ _ hqc _
  letI : QuasiCompact pX := hqc
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace pX
  obtain ⟨Y, f, hY, hf⟩ := OMA.affineSurjectionOfCompact X
  exact ⟨Y, f ≫ pX, f, hY, hf, rfl⟩
