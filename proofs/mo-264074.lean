import OMAStatements.S_mo_264074

open OMA.S_mo_264074

namespace OMA

noncomputable def moRot (a c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, 0, -c; 0, 1, 0; c, 0, a]

noncomputable def moMat (a c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, 0, c; 0, 1, 0; 0, 0, 0]

noncomputable def moDiag : Fin 3 → ℝ := ![1, 1, 0]

lemma moSVD (a c : ℝ) (h : a ^ 2 + c ^ 2 = 1) :
    IsOrderedSVD (moMat a c) 1 (moRot a c) moDiag := by
  refine ⟨(Matrix.orthogonalGroup _ _).one_mem, ?_, ?_, ?_, ?_⟩
  · apply (Matrix.mem_orthogonalGroup_iff _ _).2
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply, moRot,
        Fin.ext_iff, Matrix.cons_val_two] <;> nlinarith
  · intro i
    fin_cases i <;> norm_num [moDiag]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [moDiag, Matrix.cons_val_two] <;>
      (exfalso; revert hij; decide)
  · rw [one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, moDiag, moRot, moMat,
        Matrix.cons_val_two]

lemma moBasis (a c : ℝ) (ha : a ≠ 0) :
    HasLeadingColumnBasis (moMat a c) (by decide : 2 ≤ 3) := by
  unfold HasLeadingColumnBasis
  dsimp only
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have h0 := congrFun hg (0 : Fin 3)
    have h1 := congrFun hg (1 : Fin 3)
    change g 0 * a + g 1 * 0 = 0 at h0
    change g 0 * 0 + g 1 * 1 = 0 at h1
    simp at h0 h1
    fin_cases i
    · exact h0.resolve_right ha
    · exact h1
  · intro j hj
    have hj' : j = 2 := by apply Fin.ext; change j.val = 2; omega
    subst j
    have hmem : (fun r : Fin 3 => moMat a c r (Fin.castLE (by decide : 2 ≤ 3) (0 : Fin 2))) ∈
        Submodule.span ℝ (Set.range (fun j : Fin 2 => fun r : Fin 3 => moMat a c r (Fin.castLE (by decide : 2 ≤ 3) j))) :=
      Submodule.subset_span ⟨0, rfl⟩
    have heq : (fun r : Fin 3 => moMat a c r 2) =
        (c / a) • (fun r : Fin 3 => moMat a c r (Fin.castLE (by decide : 2 ≤ 3) (0 : Fin 2))) := by
      funext r
      fin_cases r
      · change c = c / a * a
        field_simp
      · change (0 : ℝ) = c / a * 0
        simp
      · change (0 : ℝ) = c / a * 0
        simp
    rw [heq]
    exact Submodule.smul_mem _ _ hmem

lemma moSwapEntry {n : ℕ} (u v r j : Fin n) :
    Matrix.swap ℝ u v r j = if j = Equiv.swap u v r then 1 else 0 := by
  rw [Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]

lemma moPermZero : Matrix.swap ℝ (0 : Fin 3) 1 = !![0, 1, 0; 1, 0, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rw [moSwapEntry] <;>
    first | (rw [if_pos (by decide)]; rfl) | (rw [if_neg (by decide)]; rfl)

lemma moPermOne : Matrix.swap ℝ (1 : Fin 3) 1 = !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rw [moSwapEntry] <;>
    first | (rw [if_pos (by decide)]; rfl) | (rw [if_neg (by decide)]; rfl)

lemma moBlockZero (a c : ℝ) :
    swapBlock (by decide : 0 < 2) (by decide : 2 ≤ 3) (moRot a c) 0 = !![0, -c; 0, a] := by
  unfold swapBlock
  dsimp only
  rw [show Fin.castLE (by decide : 2 ≤ 3) (0 : Fin 2) = (0 : Fin 3) from rfl,
    show (⟨2 - 1, by decide⟩ : Fin 3) = 1 from rfl, moPermZero]
  ext i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_three]
  · change (1 : ℝ) * 0 + 0 * 1 + 0 * 0 = 0
    simp
  · change (1 : ℝ) * (-c) + 0 * 0 + 0 * a = -c
    simp
  · change (0 : ℝ) * 0 + 0 * 1 + 1 * 0 = 0
    simp
  · change (0 : ℝ) * (-c) + 0 * 0 + 1 * a = a
    simp

lemma moBlockOne (a c : ℝ) :
    swapBlock (by decide : 0 < 2) (by decide : 2 ≤ 3) (moRot a c) 1 = !![1, 0; 0, a] := by
  unfold swapBlock
  dsimp only
  rw [show Fin.castLE (by decide : 2 ≤ 3) (1 : Fin 2) = (1 : Fin 3) from rfl,
    show (⟨2 - 1, by decide⟩ : Fin 3) = 1 from rfl, moPermOne]
  ext i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_three]
  · change (0 : ℝ) * 0 + 1 * 1 + 0 * 0 = 1
    simp
  · change (0 : ℝ) * (-c) + 1 * 0 + 0 * a = 0
    simp
  · change (0 : ℝ) * 0 + 0 * 1 + 1 * 0 = 0
    simp
  · change (0 : ℝ) * (-c) + 0 * 0 + 1 * a = a
    simp

lemma moSmall {M : Matrix (Fin 2) (Fin 2) ℝ} {i j : Fin 2} {z : ℝ}
    (hz : 0 ≤ z) (h : ∀ r, M r j = if r = i then z else 0) :
    smallestSingularValue M ≤ z := by
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j 1
  have hx : x ∈ Metric.sphere 0 1 := by simp [x]
  have hMx : Matrix.toEuclideanLin M x = EuclideanSpace.single i z := by
    ext r
    simp [Matrix.toLpLin_apply, x, PiLp.single_apply, h]
  unfold smallestSingularValue
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro y ⟨v, hv, rfl⟩
    exact norm_nonneg _
  · refine ⟨x, hx, ?_⟩
    simp [hMx, Real.norm_eq_abs, abs_of_nonneg hz]

end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_264074.main := by
  intro h
  obtain ⟨b, hb, hbound⟩ := h 3 3 2 (by decide) (by decide) (by decide)
  let a : ℝ := min b 1 / 2
  have ha : 0 < a := div_pos (lt_min hb zero_lt_one) (by norm_num)
  have hab : a < b := by dsimp [a]; linarith [min_le_left b (1 : ℝ)]
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [min_le_right b (1 : ℝ)]
  let c := Real.sqrt (1 - a ^ 2)
  have hc : a ^ 2 + c ^ 2 = 1 := by
    dsimp [c]
    rw [Real.sq_sqrt (by nlinarith [mul_nonneg (le_of_lt ha) (sub_nonneg.mpr ha1)])]
    ring
  obtain ⟨i, _, hi⟩ := hbound _ _ _ _ (OMA.moSVD a c hc) (OMA.moBasis a c ha.ne')
  have hs : smallestSingularValue (swapBlock (by decide : 0 < 2) (by decide : 2 ≤ 3) (OMA.moRot a c) i) ≤ a := by
    fin_cases i
    · change smallestSingularValue (swapBlock (by decide : 0 < 2) (by decide : 2 ≤ 3) (OMA.moRot a c) 0) ≤ a
      rw [OMA.moBlockZero]
      refine (OMA.moSmall (i := 0) (j := 0) (z := 0) le_rfl ?_).trans ha.le
      intro r
      fin_cases r <;> rfl
    · change smallestSingularValue (swapBlock (by decide : 0 < 2) (by decide : 2 ≤ 3) (OMA.moRot a c) 1) ≤ a
      rw [OMA.moBlockOne]
      apply OMA.moSmall (i := 1) (j := 1) ha.le
      intro r
      fin_cases r <;> rfl
  exact (not_le_of_gt hab) (hi.trans hs)
