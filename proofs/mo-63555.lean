import OMAStatements.S_mo_63555

open Matrix Finset
open scoped Matrix

namespace OMA.S_mo_63555

lemma prefixSplitQ {n : ℕ} (j : Fin n) (f : Fin n → ℝ) (hz : ∀ k, j < k → f k = 0) :
    ∑ k, f k = (∑ k ∈ Iio j, f k) + f j := by
  rw [add_comm, ← sum_insert (show j ∉ Iio j by simp)]
  symm
  apply sum_subset (subset_univ _)
  intro k _ hk
  apply hz
  by_contra h
  apply hk
  rcases lt_or_eq_of_le (le_of_not_gt h) with h' | rfl
  · exact mem_insert_of_mem (mem_Iio.mpr h')
  · exact mem_insert_self _ _

lemma diagProdQ {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.IsLowerTriangular) (hb : B.IsLowerTriangular) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [mul_apply, prefixSplitQ i _ (fun k hk => by rw [ha hk, zero_mul])]
  rw [sum_eq_zero (fun k hk => by
    have hki : k < i := mem_Iio.mp hk
    rw [hb hki, mul_zero]), zero_add]

lemma unitTriQ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsLowerTriangular)
    (hp : ∀ i, 0 < A i i) : IsUnit A.det := by
  rw [det_of_isLowerTriangular A ha]
  exact (Finset.prod_pos (fun i _ => hp i)).ne'.isUnit

lemma columnFormQ {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ} {z d : Fin n → ℝ}
    (ht : F.IsLowerTriangular) (hd : ∀ i, F i i = d i) (hd0 : ∀ i, d i ≠ 0)
    (hg : F * Fᵀ = 1 + vecMulVec z z) :
    ∃ c : Fin n → ℝ, (∀ j, c j = z j * (1 - ∑ k ∈ Iio j, c k ^ 2) / d j) ∧
      ∀ i j, j < i → F i j = z i * c j := by
  let step (j : Fin n) (r : ∀ k : Fin n, k < j → ℝ) : ℝ :=
    z j * (1 - ∑ k ∈ Iio j, if h : k < j then r k h ^ 2 else 0) / d j
  let c : Fin n → ℝ := (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop)).fix step
  have hc (j : Fin n) : c j = z j * (1 - ∑ k ∈ Iio j, c k ^ 2) / d j := by
    calc
      c j = step j (fun k _ => c k) := WellFounded.fix_eq _ _ _
      _ = _ := by
        unfold step
        have hs : (∑ k ∈ Iio j, if h : k < j then c k ^ 2 else 0) = ∑ k ∈ Iio j, c k ^ 2 := by
          apply sum_congr rfl
          intro k hk
          rw [dif_pos (mem_Iio.mp hk)]
        rw [hs]
  refine ⟨c, hc, ?_⟩
  suffices ∀ j i, j < i → F i j = z i * c j by
    intro i j hij
    exact this j i hij
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro i hji
    have h := congrFun (congrFun hg i) j
    simp only [mul_apply, transpose_apply, Matrix.add_apply, one_apply, vecMulVec_apply,
      if_neg (ne_of_gt hji), zero_add] at h
    rw [prefixSplitQ j _ (fun k hk => by rw [ht hk, mul_zero]), hd] at h
    have hsum : (∑ k ∈ Iio j, F i k * F j k) = (z i * z j) * ∑ k ∈ Iio j, c k ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hkj := mem_Iio.mp hk
      rw [ih k hkj i (hkj.trans hji), ih k hkj j hkj]
      ring
    rw [hsum] at h
    apply mul_right_cancel₀ (hd0 j)
    rw [hc j, mul_assoc, div_mul_cancel₀ _ (hd0 j)]
    linarith only [h, show z i * (z j * (1 - ∑ k ∈ Iio j, c k ^ 2)) =
      z i * z j - (z i * z j) * ∑ k ∈ Iio j, c k ^ 2 by ring]

lemma updateMulQ {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ} {z d c : Fin n → ℝ}
    (ht : F.IsLowerTriangular) (hd : ∀ i, F i i = d i)
    (hc : ∀ i j, j < i → F i j = z i * c j) (M : Matrix (Fin n) (Fin n) ℝ) :
    applyUpdate d z c M = F * M := by
  ext i j
  rw [mul_apply, prefixSplitQ i _ (fun k hk => by rw [ht hk, zero_mul]), hd]
  unfold applyUpdate
  rw [add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [hc i k (mem_Iio.mp hk), mul_assoc]

end OMA.S_mo_63555

open OMA.S_mo_63555

theorem OMA.solution : type_of% @OMA.S_mo_63555.main := by
  intro n L J D v hL hJ pL pJ h
  let z := J⁻¹ *ᵥ v
  let d := fun i => L i i / J i i
  let F := J⁻¹ * L
  have tL : L.IsLowerTriangular := hL
  have tJ : J.IsLowerTriangular := hJ
  have uJ := unitTriQ tJ pJ
  have uL := unitTriQ tL pL
  letI := invertibleOfIsUnitDet J uJ
  have tF : F.IsLowerTriangular := (blockTriangular_inv_of_blockTriangular tJ).mul tL
  have hJF : J * F = L := by
    change J * (J⁻¹ * L) = L
    rw [← mul_assoc, mul_nonsing_inv _ uJ, one_mul]
  have hdiag (i : Fin n) : F i i = d i := by
    apply (eq_div_iff (pJ i).ne').2
    rw [mul_comm, ← diagProdQ tJ tF, hJF]
  have hd0 (i : Fin n) : d i ≠ 0 := (div_pos (pL i) (pJ i)).ne'
  have hIJ : J⁻¹ * J = 1 := nonsing_inv_mul _ uJ
  have hg : F * Fᵀ = 1 + vecMulVec z z := by
    have hid : J⁻¹ * (J * Jᵀ) * (J⁻¹)ᵀ = 1 := by
      rw [← mul_assoc J⁻¹ J Jᵀ, hIJ, one_mul, ← transpose_mul, hIJ, transpose_one]
    have hv : J⁻¹ * vecMulVec v v * (J⁻¹)ᵀ = vecMulVec z z := by
      rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
    calc
      F * Fᵀ = J⁻¹ * (L * Lᵀ) * (J⁻¹)ᵀ := by simp only [F, transpose_mul, mul_assoc]
      _ = 1 + vecMulVec z z := by rw [h, mul_add, add_mul, hid, hv]
  obtain ⟨c, hrec, hc⟩ := columnFormQ tF hdiag hd0 hg
  refine ⟨c, hrec, ?_⟩
  change J⁻¹ * D * (J⁻¹)ᵀ = (applyUpdate d z c (applyUpdate d z c (L⁻¹ * D * (L⁻¹)ᵀ))ᵀ)ᵀ
  simp only [updateMulQ tF hdiag hc, transpose_mul, transpose_transpose]
  have hFL : F * L⁻¹ = J⁻¹ := by
    change (J⁻¹ * L) * L⁻¹ = J⁻¹
    rw [mul_assoc, mul_nonsing_inv _ uL, mul_one]
  symm
  calc
    _ = ((F * L⁻¹) * D) * (F * L⁻¹)ᵀ := by simp only [transpose_mul, mul_assoc]
    _ = _ := by rw [hFL]
