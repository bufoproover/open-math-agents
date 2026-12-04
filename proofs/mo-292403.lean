import OMAStatements.S_mo_292403

open Set TopologicalSpace Topology AlgebraicGeometry

namespace OMA

lemma mo292403_clopen_avoiding {T : Type*} [TopologicalSpace T]
    (x : T) {K : Set T} (hK : IsCompact K)
    (hd : Disjoint K (⋂ s : {s : Set T // IsClopen s ∧ x ∈ s}, (s : Set T))) :
    ∃ C : Set T, IsClopen C ∧ x ∈ C ∧ Disjoint K C := by
  obtain ⟨I, hI⟩ := hK.elim_finite_subfamily_closed
    (fun s : {s : Set T // IsClopen s ∧ x ∈ s} => (s : Set T)) (fun s => s.2.1.1)
    (disjoint_iff_inter_eq_empty.mp hd)
  refine ⟨⋂ s ∈ I, (s : Set T), isClopen_biInter_finset (fun s _ => s.2.1),
    mem_iInter₂.2 (fun s _ => s.2.2), disjoint_iff_inter_eq_empty.mpr hI⟩

lemma mo292403_component {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [PrespectralSpace T] [QuasiSeparatedSpace T] (x : T) :
    connectedComponent x = ⋂ s : {s : Set T // IsClopen s ∧ x ∈ s}, (s : Set T) := by
  apply Subset.antisymm connectedComponent_subset_iInter_isClopen
  let Q := ⋂ s : {s : Set T // IsClopen s ∧ x ∈ s}, (s : Set T)
  have hx : x ∈ Q := mem_iInter.2 fun s => s.2.2
  refine IsPreconnected.subset_connectedComponent ?_ hx
  have hQ : IsClosed Q := isClosed_iInter fun s => s.2.1.1
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hQ]
  intro A B hA hB hcover hdisj
  obtain ⟨U, hUc, hUo, hAU, hUB⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between hA.isCompact hB.isOpen_compl
      hdisj.subset_compl_right
  obtain ⟨V, hVc, hVo, hBV, hVA⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between hB.isCompact hA.isOpen_compl
      hdisj.symm.subset_compl_right
  have hK : IsCompact ((U ∩ V) ∪ (U ∪ V)ᶜ) :=
    (hUc.inter_of_isOpen hVc hUo hVo).union (hUo.union hVo).isClosed_compl.isCompact
  have hKQ : Disjoint ((U ∩ V) ∪ (U ∪ V)ᶜ) Q := by
    refine disjoint_left.mpr fun y hy hyQ => ?_
    rcases hcover hyQ with ha | hb
    · rcases hy with huv | hn
      · exact hVA huv.2 ha
      · exact hn (Or.inl (hAU ha))
    · rcases hy with huv | hn
      · exact hUB huv.1 hb
      · exact hn (Or.inr (hBV hb))
  obtain ⟨C, hC, hxC, hKC⟩ := mo292403_clopen_avoiding x hK hKQ
  have hCUV : C ⊆ U ∪ V := by
    intro y hy
    by_contra hn
    exact disjoint_left.mp hKC (Or.inr hn) hy
  have hsep : C ∩ U ∩ V = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    exact disjoint_left.mp hKC (Or.inl ⟨hy.1.2, hy.2⟩) hy.1.1
  have hCU := isClopen_inter_of_disjoint_cover_clopen' hC hCUV hUo hVo hsep
  have hmem {D : Set T} (hD : IsClopen D) (hxD : x ∈ D) : Q ⊆ D :=
    iInter_subset (fun s : {s : Set T // IsClopen s ∧ x ∈ s} => (s : Set T)) ⟨D, hD, hxD⟩
  by_cases hxu : x ∈ U
  · left
    intro y hy
    exact (hcover hy).resolve_right (hUB (hmem hCU ⟨hxC, hxu⟩ hy).2)
  · right
    intro y hy
    exact (hcover hy).resolve_left (fun ha => hmem hCU.compl (fun hx' => hxu hx'.2) hy
      ⟨hmem hC hxC hy, hAU ha⟩)

lemma mo292403_prespectral (X : Scheme) : PrespectralSpace X := by
  apply PrespectralSpace.of_isTopologicalBasis X.isBasis_affineOpens
  rintro _ ⟨V, hV, rfl⟩
  exact IsAffineOpen.isCompact hV

lemma mo292403_local {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [PrespectralSpace T] [QuasiSeparatedSpace T] {Z U : Set T} {x : T}
    (hZ : IsClosed Z) (hU : IsOpen U) (hUc : IsCompact U) (hx : x ∈ Z)
    (hZU : Z ⊆ U) (hcomp : connectedComponentIn U x = Z) : connectedComponent x = Z := by
  classical
  obtain ⟨V, hVc, hVo, hUV, hVZ⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    hU.isClosed_compl.isCompact hZ.isOpen_compl (compl_subset_compl.mpr hZU)
  have he := hU.isOpenEmbedding_subtypeVal
  let : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  let : PrespectralSpace U := he.prespectralSpace
  let : QuasiSeparatedSpace U := QuasiSeparatedSpace.of_isOpenEmbedding he
  let u : U := ⟨x, hZU hx⟩
  have hu : Subtype.val '' connectedComponent u = Z :=
    (connectedComponentIn_eq_image (hZU hx)).symm.trans hcomp
  have hK : IsCompact (Subtype.val ⁻¹' V : Set U) := by
    have h := IsInducing.subtypeVal (t := U) |>.isCompact_preimage'
      (hUc.inter_of_isOpen hVc hU hVo) (by simp : U ∩ V ⊆ range (Subtype.val : U → T))
    simpa using h
  have hD : Disjoint (Subtype.val ⁻¹' V : Set U) (connectedComponent u) := by
    refine disjoint_left.mpr fun y hy hy' => hVZ hy ?_
    rw [← hu]
    exact ⟨y, hy', rfl⟩
  rw [mo292403_component u] at hD
  obtain ⟨C, hC, huC, hdisj⟩ := mo292403_clopen_avoiding u hK hD
  let D : Set T := Subtype.val '' C
  have hDU : D ⊆ U := fun _ ⟨y, _, hy⟩ => hy ▸ y.property
  have hDc : Dᶜ = V ∪ Subtype.val '' Cᶜ := by
    ext y
    constructor
    · intro hy
      by_cases hyU : y ∈ U
      · exact Or.inr ⟨⟨y, hyU⟩, fun hc => hy ⟨⟨y, hyU⟩, hc, rfl⟩, rfl⟩
      · exact Or.inl (hUV hyU)
    · rintro (hyV | ⟨v, hv, rfl⟩) ⟨w, hw, hw'⟩
      · exact disjoint_left.mp hdisj (show w.val ∈ V from hw' ▸ hyV) hw
      · exact hv ((Subtype.ext hw') ▸ hw)
  have hcl : IsClopen D := ⟨isOpen_compl_iff.mp (hDc ▸ hVo.union (he.isOpenMap _ hC.1.isOpen_compl)),
    he.isOpenMap _ hC.2⟩
  apply Subset.antisymm
  · rw [← hcomp]
    exact isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent
      ((hcl.connectedComponent_subset ⟨u, huC, rfl⟩).trans hDU)
  · rw [← hcomp, ← connectedComponentIn_univ]
    exact connectedComponentIn_mono x (subset_univ U)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_292403.main := by
  intro X hX hqs Z hZ
  rintro ⟨U, hU, hZU, x, hx, hcomp⟩
  let _ := OMA.mo292403_prespectral X
  exact ⟨x, hx, OMA.mo292403_local hZ U.isOpen hU.isCompact hx hZU hcomp⟩
