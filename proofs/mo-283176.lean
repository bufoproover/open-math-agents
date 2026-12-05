import OMAStatements.S_mo_283176

namespace OMA.S_mo_283176

abbrev Bits (n k : ℕ) := Fin (n - k) → Fin k → Bool

def fillBlock {n k : ℕ} (x : Bits n k) : Matrix (Fin n) (Fin n) Bool :=
  fun i j => if hj : j.val < k then
    if hi : i.val < k then decide (i = j)
    else x ⟨i.val - k, by have := i.isLt; omega⟩ ⟨j.val, hj⟩
  else false

lemma fillBlock_rank {n k : ℕ} (hk : k ≤ n) (x : Bits n k) :
    ((fillBlock x).map fun b => if b then (1 : ℚ) else 0).rank = k := by
  let A := (fillBlock x).map fun b => if b then (1 : ℚ) else 0
  let f := Fin.castLE hk
  change A.rank = k
  apply le_antisymm
  · rw [Matrix.rank_eq_finrank_span_cols]
    have h : Submodule.span ℚ (Set.range A.col) ≤
        Submodule.span ℚ (Set.range (A.col ∘ f)) := by
      apply Submodule.span_le.mpr
      rintro v ⟨j, rfl⟩
      by_cases hj : j.val < k
      · exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
      · have hz : A.col j = 0 := by
          funext i
          change (if fillBlock x i j then (1 : ℚ) else 0) = 0
          simp [fillBlock, hj]
        rw [hz]
        exact Submodule.zero_mem _
    exact (Submodule.finrank_mono h).trans (by simpa [Set.finrank] using finrank_range_le_card (R := ℚ) (A.col ∘ f))
  · have hI : A.submatrix f f = 1 := by
      ext i j
      change (if fillBlock x (f i) (f j) then (1 : ℚ) else 0) = (1 : Matrix (Fin k) (Fin k) ℚ) i j
      rw [Matrix.one_apply]
      simp [fillBlock, f, i.isLt, j.isLt]
    have h := Matrix.rank_submatrix_le A f f
    rw [hI] at h
    simpa using h

lemma fillBlock_injective {n k : ℕ} (hk : k ≤ n) :
    Function.Injective (fillBlock (n := n) (k := k)) := by
  intro x y h
  funext u v
  let i : Fin n := ⟨k + u.val, by have := u.isLt; omega⟩
  have hi : ¬i.val < k := by dsimp [i]; omega
  have hsub : (⟨i.val - k, by have := i.isLt; omega⟩ : Fin (n-k)) = u := by
    apply Fin.ext
    simp [i]
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) Bool => A i (Fin.castLE hk v)) h
  simpa [fillBlock, v.isLt, hi, hsub] using he

end OMA.S_mo_283176

theorem OMA.solution : type_of% @OMA.S_mo_283176.main := by
  intro n k hk
  let f (x : OMA.S_mo_283176.Bits n k) : {A : Matrix (Fin n) (Fin n) Bool //
      (A.map fun b => if b then (1 : ℚ) else 0).rank = k} :=
    ⟨OMA.S_mo_283176.fillBlock x, OMA.S_mo_283176.fillBlock_rank hk x⟩
  have hc : Nat.card (OMA.S_mo_283176.Bits n k) = 2 ^ (k * (n - k)) := by
    simp [OMA.S_mo_283176.Bits, Nat.card_eq_fintype_card, pow_mul]
  rw [← hc]
  exact Nat.card_le_card_of_injective f (fun _ _ h => OMA.S_mo_283176.fillBlock_injective hk (congrArg Subtype.val h))
