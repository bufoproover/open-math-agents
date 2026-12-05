import OMAStatements.S_mo_420295

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  constructor
  · constructor
    · intro h
      obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hs k (Ext.mk₀ φ) rfl h
      obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective s.X₂ k).2 x
      rw [Ext.mk₀_comp_mk₀] at hx
      exact ⟨ψ, (Ext.mk₀_bijective s.X₁ k).1 hx⟩
    · rintro ⟨ψ, hψ⟩
      rw [← hψ, ← Ext.mk₀_comp_mk₀]
      exact hs.extClass_comp_assoc (Ext.mk₀ ψ)
  · intro ψ₀ h₀ ψ hψ
    have hz : s.f ≫ (ψ - ψ₀) = 0 := by
      rw [Preadditive.comp_sub, hψ, h₀, sub_self]
    obtain ⟨θ, hθ⟩ := CokernelCofork.IsColimit.desc' hs.gIsCokernel (ψ - ψ₀) hz
    change s.g ≫ θ = ψ - ψ₀ at hθ
    have he : ψ = ψ₀ + s.g ≫ θ := by
      rw [hθ, add_comm, sub_add_cancel]
    letI : Epi s.g := hs.epi_g
    refine ⟨θ, he, ?_⟩
    intro θ' hθ'
    exact (cancel_epi s.g).1 (add_left_cancel (hθ'.symm.trans he))
