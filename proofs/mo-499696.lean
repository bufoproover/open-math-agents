import OMAStatements.S_mo_499696

open Set Topology

namespace M499696

open OMA.S_mo_499696

lemma global_clopen {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {S : Set X} (h : GloballyConstructible S) : IsClopen S := by
  have aux (A : Set X) (ho : IsOpen A) (hr : RetroCompact A) : IsClopen A := by
    have hc : IsCompact A := by simpa using hr univ isOpen_univ isCompact_univ
    exact ⟨hc.isClosed, ho⟩
  obtain ⟨n, U, V, hU, hV, rfl⟩ := h
  exact isClopen_iUnion_of_finite fun i =>
    (aux (U i) (hU i).1 (hU i).2).inter (isClopen_univ.diff (aux (V i) (hV i).1 (hV i).2))

lemma retro_on_patch {X : Type} [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] {W : Set X} (hW : IsOpen W)
    {y : X} (hy : y ∉ W) (S : Set W) : RetroCompact S := by
  intro V ho hc
  have hcl : IsClopen (Subtype.val '' V) :=
    ⟨(hc.image continuous_subtype_val).isClosed, hW.isOpenEmbedding_subtypeVal.isOpenMap V ho⟩
  have he : Subtype.val '' V = ∅ := by
    rcases isClopen_iff.mp hcl with he | hu
    · exact he
    · have : y ∈ Subtype.val '' V := hu.symm ▸ mem_univ y
      obtain ⟨v, _, rfl⟩ := this
      exact (hy v.property).elim
  have hv : V = ∅ := image_eq_empty.mp he
  simp [hv]

lemma locally_of_open {X : Type} [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] [Nontrivial X] {S : Set X} (hS : IsOpen S) :
    Constructible S := by
  intro x
  obtain ⟨y, hy⟩ := exists_ne x
  let W : Set X := {y}ᶜ
  have hW : IsOpen W := isClosed_singleton.isOpen_compl
  have retro (A : Set W) : RetroCompact A := retro_on_patch hW (y := y) (by simp [W]) A
  refine ⟨W, hW, by simpa [W, eq_comm] using hy, ?_⟩
  let A : Set W := Subtype.val ⁻¹' S
  refine ⟨1, fun _ => A, fun _ => ∅, fun _ => ⟨hS.preimage continuous_subtype_val, retro A⟩,
    fun _ => ⟨isOpen_empty, retro ∅⟩, ?_⟩
  change A = ⋃ _ : Fin 1, A ∩ (univ \ ∅)
  ext z
  simp only [diff_empty, inter_univ, mem_iUnion]
  exact ⟨fun hz => ⟨0, hz⟩, fun ⟨_, hz⟩ => hz⟩

lemma fail_on_connected {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [PreconnectedSpace X] [Nontrivial X] :
    ¬ ∀ S : Set X, Constructible S ↔ GloballyConstructible S := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let S : Set X := {x}ᶜ
  have hS : IsOpen S := isClosed_singleton.isOpen_compl
  rcases isClopen_iff.mp (global_clopen ((h S).mp (locally_of_open hS))) with he | hu
  · have hy : y ∈ S := by simpa [S, eq_comm] using hxy
    simp [he] at hy
  · have hx : x ∈ S := hu.symm ▸ mem_univ x
    simp [S] at hx

end M499696

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main) := by
  intro h
  exact M499696.fail_on_connected (X := ↥unitInterval) (h ↥unitInterval inferInstance)
