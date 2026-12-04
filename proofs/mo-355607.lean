import OMAStatements.S_mo_355607

lemma OMA.mo355607_threshold {A B : Type*} (g : A → B → ℝ) (t : ℝ) :
    (t : EReal) ≤ (⨅ a : A, ⨆ b : B, (g a b : EReal)) ↔
      ∀ s : ℝ, s < t → ∀ a : A, ∃ b : B, s ≤ g a b := by
  classical
  constructor
  · intro h s hs a
    have hst : (s : EReal) < (t : EReal) := EReal.coe_lt_coe_iff.mpr hs
    have ha : (t : EReal) ≤ ⨆ b : B, (g a b : EReal) :=
      h.trans (iInf_le (fun a : A => ⨆ b : B, (g a b : EReal)) a)
    by_contra hn
    apply (not_le_of_gt (hst.trans_le ha))
    exact iSup_le (fun b => EReal.coe_le_coe_iff.mpr (le_of_not_ge (fun hb => hn ⟨b, hb⟩)))
  · intro h
    apply le_iInf
    intro a
    by_contra hn
    obtain ⟨s, hs, hst⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hn)
    obtain ⟨b, hb⟩ := h s (EReal.coe_lt_coe_iff.mp hst) a
    exact (not_le_of_gt hs) ((EReal.coe_le_coe_iff.mpr hb).trans
      (le_iSup (fun b : B => (g a b : EReal)) b))

lemma OMA.mo355607_cuts (u v : EReal) :
    u = v ↔ ∀ t : ℝ, ((t : EReal) ≤ u ↔ (t : EReal) ≤ v) := by
  constructor
  · rintro rfl t
    rfl
  · intro h
    have compare (a b : EReal) (hab : ∀ t : ℝ, (t : EReal) ≤ a → (t : EReal) ≤ b) :
        a ≤ b := by
      by_contra hn
      obtain ⟨t, ht, hta⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hn)
      exact (not_le_of_gt ht) (hab t hta.le)
    exact le_antisymm (compare u v (fun t => (h t).mp)) (compare v u (fun t => (h t).mpr))

theorem OMA.solution : type_of% @OMA.S_mo_355607.main := by
  intro m n X Y hX hY f
  refine (OMA.mo355607_cuts _ _).trans ?_
  exact forall_congr' (fun t =>
    iff_congr (OMA.mo355607_threshold f t) (OMA.mo355607_threshold (fun y x => f x y) t))
