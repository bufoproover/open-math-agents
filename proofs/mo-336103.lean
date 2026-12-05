import OMAStatements.S_mo_336103

open scoped Pointwise

namespace OMA.S_mo_336103

lemma oma_dense_triple {G : Type*} [Group G] [Finite G] (X : Set G)
    (h : Nat.card G / 2 < X.ncard) : (X * X) * X = Set.univ := by
  classical
  have hs : X * X = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    let Y : Set G := (fun b : G => g * b⁻¹) '' X
    have hY : Y.ncard = X.ncard :=
      Set.ncard_image_of_injective X (fun _ _ hab => inv_injective (mul_left_cancel hab))
    have hsum : Nat.card G < X.ncard + Y.ncard := by omega
    obtain ⟨a, ha, hay⟩ := Set.nonempty_inter_of_lt_ncard_add_ncard hsum
    change a ∈ (fun b : G => g * b⁻¹) '' X at hay
    rcases hay with ⟨b, hb, rfl⟩
    exact Set.mem_mul.mpr ⟨g * b⁻¹, ha, b, hb, by simp⟩
  obtain ⟨x, hx⟩ := (Set.ncard_pos (s := X)).mp (show 0 < X.ncard by omega)
  apply Set.eq_univ_of_forall
  intro g
  exact Set.mem_mul.mpr ⟨g * x⁻¹, by simp [hs], x, hx, by simp⟩

lemma oma_odd_witness {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] :
    ∃ X : Set (Equiv.Perm α), X.ncard = (Fintype.card α).factorial / 2 ∧
      Subgroup.closure X = ⊤ ∧ (X * X) * X ≠ Set.univ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let τ := Equiv.swap x y
  have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hxy
  let X : Set (Equiv.Perm α) := {g | Equiv.Perm.sign g = -1}
  refine ⟨X, ?_, ?_, ?_⟩
  · let A : Set (Equiv.Perm α) := ↑(alternatingGroup α)
    have heq : (fun g => τ * g) '' A = X := by
      ext g
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' : Equiv.Perm.sign p = 1 := Equiv.Perm.mem_alternatingGroup.mp hp
        change Equiv.Perm.sign (τ * p) = -1
        simp [hτ, hp']
      · intro hg
        change Equiv.Perm.sign g = -1 at hg
        refine ⟨τ⁻¹ * g, Equiv.Perm.mem_alternatingGroup.mpr ?_, by simp⟩
        simp [hτ, hg]
    rw [← heq, Set.ncard_image_of_injective A (fun _ _ h => mul_left_cancel h)]
    change Nat.card (alternatingGroup α) = _
    rw [Nat.card_eq_fintype_card]
    exact card_alternatingGroup
  · apply top_unique
    rw [← Equiv.Perm.closure_isSwap (α := α)]
    apply Subgroup.closure_mono
    rintro g ⟨a, b, hab, rfl⟩
    exact Equiv.Perm.sign_swap hab
  · intro heq
    have hm : (1 : Equiv.Perm α) ∈ (X * X) * X := heq ▸ Set.mem_univ _
    obtain ⟨ab, hab, c, hc, he⟩ := Set.mem_mul.mp hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hab
    change Equiv.Perm.sign a = -1 at ha
    change Equiv.Perm.sign b = -1 at hb
    change Equiv.Perm.sign c = -1 at hc
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    apply hne
    simpa [ha, hb, hc] using congrArg (Equiv.Perm.sign (α := α)) he

end OMA.S_mo_336103

theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  have hfactor : Nat.factorial 3 / 2 = 3 := by decide
  refine ⟨?_, ?_⟩
  · intro X hX _
    apply Finset.coe_injective
    rw [Finset.coe_mul, Finset.coe_mul, Finset.coe_univ]
    apply OMA.S_mo_336103.oma_dense_triple
    simpa only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
      hfactor, Set.ncard_coe_finset] using hX
  · intro t ht
    change ∀ X : Finset (Equiv.Perm (Fin 3)), t < X.card →
      Subgroup.closure (X : Set (Equiv.Perm (Fin 3))) = ⊤ → X * X * X = Finset.univ at ht
    obtain ⟨X, hX, hgen, hbad⟩ := OMA.S_mo_336103.oma_odd_witness (α := Fin 3)
    let Y := (Set.toFinite X).toFinset
    have hY : (Y : Set (Equiv.Perm (Fin 3))) = X := by simp [Y]
    have hc : Y.card = 3 := by
      rw [← Set.ncard_coe_finset, hY, hX, Fintype.card_fin, hfactor]
    by_contra h
    have he := ht Y (by omega) (by rwa [hY])
    apply hbad
    have he' := congrArg (fun Z : Finset (Equiv.Perm (Fin 3)) =>
      (Z : Set (Equiv.Perm (Fin 3)))) he
    simpa only [Finset.coe_mul, Finset.coe_univ, hY] using he'