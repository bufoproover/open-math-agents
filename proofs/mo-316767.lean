import OMAStatements.S_mo_316767

open Set

namespace OMA.S_mo_316767

abbrev Carrier := ℕ × Bool

def Down (S : Set Carrier) : Prop :=
  ∀ ⦃m n : ℕ⦄ (b : Bool), m ≤ n → (n, b) ∈ S → (m, b) ∈ S

abbrev base : TopologicalSpace Carrier where
  IsOpen := Down
  isOpen_univ := by
    intro m n b h hx
    exact mem_univ _
  isOpen_inter := by
    intro U V hU hV m n b h hx
    exact ⟨hU b h hx.1, hV b h hx.2⟩
  isOpen_sUnion := by
    intro C hC m n b h hx
    obtain ⟨W, hW, hw⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨W, hW, hC W hW b h hw⟩

abbrev linked (n : ℕ) (b : Bool) : TopologicalSpace Carrier where
  IsOpen S := Down S ∧ ((n, b) ∈ S → (0, !b) ∈ S)
  isOpen_univ := ⟨base.isOpen_univ, fun _ => mem_univ _⟩
  isOpen_inter U V hU hV :=
    ⟨base.isOpen_inter U V hU.1 hV.1, fun h => ⟨hU.2 h.1, hV.2 h.2⟩⟩
  isOpen_sUnion C hC := by
    refine ⟨base.isOpen_sUnion C (fun W hW => (hC W hW).1), ?_⟩
    intro hx
    obtain ⟨W, hW, hw⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨W, hW, (hC W hW).2 hw⟩

lemma other_eq {c b : Bool} (h : c ≠ b) : c = !b := by
  cases b <;> cases c <;> simp_all

lemma linked_preconnected (n : ℕ) (b : Bool) : @PreconnectedSpace Carrier (linked n b) := by
  refine (@preconnectedSpace_iff_univ Carrier (linked n b)).2 ?_
  intro U V hU hV hcov hUne hVne
  change Down U ∧ ((n, b) ∈ U → (0, !b) ∈ U) at hU
  change Down V ∧ ((n, b) ∈ V → (0, !b) ∈ V) at hV
  have roots (W : Set Carrier) (hW : Down W ∧ ((n, b) ∈ W → (0, !b) ∈ W))
      (hn : (n, b) ∈ W) (c : Bool) : (0, c) ∈ W := by
    by_cases he : c = b
    · subst c
      exact hW.1 b (Nat.zero_le n) hn
    · rw [other_eq he]
      exact hW.2 hn
  rcases hcov (mem_univ ((n, b) : Carrier)) with hn | hn
  · rcases hVne with ⟨⟨m, c⟩, _, hx⟩
    exact ⟨(0, c), mem_univ _, roots U hU hn c, hV.1 c (Nat.zero_le m) hx⟩
  · rcases hUne with ⟨⟨m, c⟩, _, hx⟩
    exact ⟨(0, c), mem_univ _, hU.1 c (Nat.zero_le m) hx, roots V hV hn c⟩

def slice (b : Bool) : Set Carrier := {x | x.2 = b}

lemma missing_slice (t : TopologicalSpace Carrier) (hc : @PreconnectedSpace _ t) :
    ∃ b, ¬ @IsOpen _ t (slice b) := by
  by_cases hf : @IsOpen _ t (slice false)
  · refine ⟨true, fun ht => ?_⟩
    have hp := (@preconnectedSpace_iff_univ _ t).1 hc
    have hcov : (univ : Set Carrier) ⊆ slice false ∪ slice true := by
      rintro ⟨n, b⟩ _
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨x, _, hx, hy⟩ := hp _ _ hf ht hcov
      ⟨(0, false), mem_univ _, rfl⟩ ⟨(0, true), mem_univ _, rfl⟩
    change x.2 = false at hx
    change x.2 = true at hy
    exact Bool.false_ne_true (hx.symm.trans hy)
  · exact ⟨false, hf⟩

lemma missing_point (t : TopologicalSpace Carrier) (b : Bool)
    (hb : ¬ @IsOpen _ t (slice b)) : ∃ n : ℕ, (n, b) ∉ @interior _ t (slice b) := by
  classical
  by_contra h
  apply hb
  apply (@subset_interior_iff_isOpen _ t _).1
  rintro ⟨n, c⟩ hc
  change c = b at hc
  subst c
  by_contra hn
  exact h ⟨n, hn⟩

lemma refinement (t : TopologicalSpace Carrier) (ht : base ≤ t)
    (b : Bool) (n : ℕ) (hn : (n, b) ∉ @interior _ t (slice b)) :
    linked (n + 1) b ≤ t ∧ base ≤ linked (n + 1) b ∧ t ≠ linked (n + 1) b := by
  classical
  refine ⟨TopologicalSpace.le_def.mpr ?_, TopologicalSpace.le_def.mpr ?_, ?_⟩
  · intro W hW
    have hD : Down W := TopologicalSpace.le_def.mp ht W hW
    change Down W ∧ ((n + 1, b) ∈ W → (0, !b) ∈ W)
    refine ⟨hD, fun hw => ?_⟩
    by_contra hz
    have hsub : W ⊆ slice b := by
      rintro ⟨k, c⟩ hx
      change c = b
      by_contra he
      have hh := hD c (Nat.zero_le k) hx
      rw [other_eq he] at hh
      exact hz hh
    exact hn (@interior_maximal _ t _ _ hsub hW (n, b) (hD b (Nat.le_succ n) hw))
  · intro W hW
    exact hW.1
  · intro heq
    let W : Set Carrier := {x | x.2 = b ∧ x.1 ≤ n}
    have hsub : W ⊆ slice b := fun _ hx => hx.1
    have hW : @IsOpen _ (linked (n + 1) b) W := by
      change Down W ∧ ((n + 1, b) ∈ W → (0, !b) ∈ W)
      refine ⟨?_, fun hx => (Nat.not_succ_le_self n hx.2).elim⟩
      intro i j c hij hx
      exact ⟨hx.1, hij.trans hx.2⟩
    rw [← heq] at hW
    exact hn (@interior_maximal _ t _ _ hsub hW (n, b) ⟨rfl, le_rfl⟩)

end OMA.S_mo_316767

open OMA.S_mo_316767

theorem OMA.solution : type_of% @OMA.S_mo_316767.main := by
  intro h
  obtain ⟨t, ht, hc, hm⟩ := h Carrier base
  obtain ⟨b, hb⟩ := missing_slice t hc
  obtain ⟨n, hn⟩ := missing_point t b hb
  obtain ⟨hle, hbase, hne⟩ := refinement t ht b n hn
  exact hne (hm _ hbase hle (linked_preconnected (n + 1) b)).symm