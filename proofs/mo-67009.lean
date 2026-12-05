import OMAStatements.S_mo_67009

open OMA.S_mo_67009

lemma mo67009_complement {R : Type*} [Ring R] [IsSemisimpleRing R]
    (J : TwoSidedIdeal R) : ∃ L : TwoSidedIdeal R, IsCompl L J := by
  let L : TwoSidedIdeal R := TwoSidedIdeal.mk' {x | ∀ j ∈ J, j * x = 0}
    (by simp) (by intro a b ha hb j hj; rw [mul_add, ha j hj, hb j hj, add_zero])
    (by intro a ha j hj; rw [mul_neg, ha j hj, neg_zero])
    (by intro a b hb j hj; rw [← mul_assoc]; exact hb _ (J.mul_mem_right _ _ hj))
    (by intro a b ha j hj; rw [← mul_assoc, ha j hj, zero_mul])
  have hL (x : R) : x ∈ L ↔ ∀ j ∈ J, j * x = 0 := by simp [L]
  obtain ⟨K, hK⟩ := exists_isCompl J.asIdeal
  have hKL : ∀ x ∈ K, x ∈ L := by
    intro x hx
    apply (hL x).2
    intro j hj
    have h₁ : j * x ∈ J.asIdeal := J.mul_mem_right _ _ hj
    have h₂ : j * x ∈ K := K.mul_mem_left _ hx
    exact Submodule.disjoint_def.mp hK.disjoint _ h₁ h₂
  have hz : ∀ x ∈ J ⊓ L, x = 0 := by
    intro x hx
    obtain ⟨P, hP⟩ := exists_isCompl (J ⊓ L).asIdeal
    have hone : (1 : R) ∈ (J ⊓ L).asIdeal ⊔ P := by rw [hP.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨i, hi, p, hp, hp'⟩ := Submodule.mem_sup.mp hone
    have hxp : x ∈ P := by
      have he : x = x * p := by
        have hh : x * i = 0 := (hL i).1 ((TwoSidedIdeal.mem_inf R).mp hi).2 x ((TwoSidedIdeal.mem_inf R).mp hx).1
        calc
          x = x * 1 := (mul_one _).symm
          _ = x * p := by rw [← hp', mul_add, hh, zero_add]
      rw [he]
      exact P.mul_mem_left _ hp
    exact Submodule.disjoint_def.mp hP.disjoint _ hx hxp
  refine ⟨L, ?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    intro x hx
    exact (TwoSidedIdeal.mem_bot R).mpr (hz _ (by simpa only [inf_comm] using hx))
  · rw [codisjoint_iff_le_sup]
    intro x _
    have hx : x ∈ J.asIdeal ⊔ K := by rw [hK.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
    exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mem_sup_right hj) (TwoSidedIdeal.mem_sup_left (hKL _ hk))

theorem OMA.solution : type_of% @OMA.S_mo_67009.main := by
  intro k G V _ _ _ _ _ _ ρ hcard
  letI : NeZero (Nat.card G : k) := ⟨by simpa only [Nat.card_eq_fintype_card] using hcard⟩
  letI : IsSemisimpleRing (MonoidAlgebra k G) := inferInstance
  letI : IsSemisimpleRing (QuotAlg ρ) :=
    (annEnd ρ).ringCon.mk'.isSemisimpleRing_of_surjective (annEnd ρ).ringCon.mk'_surjective
  exact mo67009_complement (annI ρ)
