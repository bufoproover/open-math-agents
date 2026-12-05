import OMAStatements.S_mo_332991

namespace OMA

lemma mo332991_span_proper {d m : ℕ} (q : Fin m → EuclideanSpace ℝ (Fin d))
    (hm : m < d) : Submodule.span ℝ (Set.range q) ≠ ⊤ := by
  intro h
  have hle := finrank_le_of_span_eq_top h
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, Fintype.card_fin]
  rw [hd, Fintype.card_fin] at hle
  exact (not_le_of_gt hm) hle

lemma mo332991_update_injective {ι X : Type} [DecidableEq ι] {v : ι → X}
    (hv : Function.Injective v) {i : ι} {w : X} (hw : ∀ j, j ≠ i → v j ≠ w) :
    Function.Injective (Function.update v i w) := by
  intro j l h
  by_cases hj : j = i
  · subst j
    by_contra hl
    exact hw l (Ne.symm hl) (by simpa [Function.update_of_ne (Ne.symm hl)] using h.symm)
  · by_cases hl : l = i
    · subst l
      exact (hw j hj (by simpa [Function.update_of_ne hj] using h)).elim
    · exact hv (by simpa [Function.update_of_ne hj, Function.update_of_ne hl] using h)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_332991.main := by
  classical
  intro d n
  constructor
  · let b := EuclideanSpace.basisFun (Fin d) ℝ
    refine ⟨fun _ => b, ?_⟩
    intro v v' h
    funext i
    apply b.repr.injective
    ext l
    simpa only [b.repr_apply_apply] using h i l
  · intro k hk q
    obtain ⟨i, hi⟩ : ∃ i, k i < d := by
      by_contra! h
      have hle : (∑ _ : Fin n, d) ≤ ∑ j, k j := Finset.sum_le_sum fun j _ => h j
      exact (not_le_of_gt hk) (by simpa using hle)
    let W := Submodule.span ℝ (Set.range (q i))
    refine ⟨i, W, OMA.mo332991_span_proper (q i) hi, W.reflection, ?_⟩
    intro v hv hinj hout hfresh
    let v' := Function.update v i (W.reflection (v i))
    refine ⟨v', ?_, OMA.mo332991_update_injective hinj hfresh, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simpa [v', W.reflection.norm_map] using hv i
      · simpa [v', Function.update_of_ne hj] using hv j
    · intro heq
      apply hout
      apply (Submodule.reflection_eq_self_iff (v i)).mp
      simpa [v'] using congrFun heq i
    · intro j l
      by_cases hj : j = i
      · subst j
        have hmem : q i l ∈ W := Submodule.subset_span ⟨l, rfl⟩
        have h := W.reflection.inner_map_map (q i l) (v i)
        rw [Submodule.reflection_mem_subspace_eq_self hmem] at h
        simpa [v'] using h
      · simp [v', Function.update_of_ne hj]