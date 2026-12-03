import OMAStatements.S_mo_265658

open scoped BigOperators

namespace OMA.S_mo_265658

lemma finiteBounds {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (C : ℝ) (hC : 0 < C) :
    (∑ i, f i) < C ↔ ∃ (q : ℕ) (a : ι → ℕ),
      0 < q ∧ (∑ i, a i) < q ∧ ∀ i, (q : ℝ) * f i ≤ (a i : ℝ) * C := by
  classical
  constructor
  · intro h
    have hd : 0 < C - ∑ i, f i := sub_pos.mpr h
    obtain ⟨q, hq⟩ := exists_nat_gt ((Fintype.card ι : ℝ) * C / (C - ∑ i, f i))
    have hqr : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) hq
    have hgap := (div_lt_iff₀ hd).mp hq
    let a (i : ι) : ℕ := Nat.ceil ((q : ℝ) * f i / C)
    refine ⟨q, a, by exact_mod_cast hqr, ?_, ?_⟩
    · have hbound (i : ι) : (a i : ℝ) * C ≤ (q : ℝ) * f i + C := by
        have hi := (Nat.ceil_lt_add_one
          (div_nonneg (mul_nonneg hqr.le (hf i)) hC.le)).le
        calc
          (a i : ℝ) * C ≤ ((q : ℝ) * f i / C + 1) * C :=
            mul_le_mul_of_nonneg_right hi hC.le
          _ = (q : ℝ) * f i + C := by rw [add_mul, div_mul_cancel₀ _ hC.ne', one_mul]
      have hs : (∑ i, (a i : ℝ)) * C < (q : ℝ) * C := by
        calc
          _ = ∑ i, (a i : ℝ) * C := Finset.sum_mul ..
          _ ≤ ∑ i, ((q : ℝ) * f i + C) := Finset.sum_le_sum fun i _ => hbound i
          _ = (q : ℝ) * (∑ i, f i) + (Fintype.card ι : ℝ) * C := by
            simp [Finset.sum_add_distrib, Finset.mul_sum]
          _ < _ := by rw [mul_sub] at hgap; linarith
      exact_mod_cast (lt_of_mul_lt_mul_right hs hC.le)
    · intro i
      exact (div_le_iff₀ hC).mp (Nat.le_ceil _)
  · rintro ⟨q, a, hq, ha, hab⟩
    have ha' : (∑ i, (a i : ℝ)) < (q : ℝ) := by exact_mod_cast ha
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    apply lt_of_mul_lt_mul_left _ hq'.le
    calc
      (q : ℝ) * (∑ i, f i) = ∑ i, (q : ℝ) * f i := Finset.mul_sum ..
      _ ≤ ∑ i, (a i : ℝ) * C := Finset.sum_le_sum fun i _ => hab i
      _ = (∑ i, (a i : ℝ)) * C := (Finset.sum_mul ..).symm
      _ < (q : ℝ) * C := mul_lt_mul_of_pos_right ha' hC

lemma certificatePower (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow x (281 / 100) ^ (100 : ℕ) = x ^ (281 : ℕ) := by
  rw [← Real.rpow_natCast, Real.rpow_eq_pow, ← Real.rpow_mul hx]
  have he : (281 / 100 : ℝ) * (↑(100 : ℕ) : ℝ) = ↑(281 : ℕ) := by norm_num
  rw [he, Real.rpow_natCast]

lemma summandNonneg (t m : ℕ) :
    0 ≤ (2 : ℝ) ^ t * Real.rpow (m : ℝ) (281 / 100) :=
  mul_nonneg (pow_nonneg (by norm_num) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma powCertificate (n q a t m : ℕ) :
    (q : ℝ) * ((2 : ℝ) ^ t * Real.rpow (m : ℝ) (281 / 100)) ≤
        (a : ℝ) * Real.rpow (n : ℝ) (281 / 100) ↔
      q ^ 100 * (2 : ℕ) ^ (100 * t) * m ^ 281 ≤ a ^ 100 * n ^ 281 := by
  calc
    _ ↔ ((q : ℝ) * ((2 : ℝ) ^ t * Real.rpow (m : ℝ) (281 / 100))) ^ (100 : ℕ) ≤
        ((a : ℝ) * Real.rpow (n : ℝ) (281 / 100)) ^ (100 : ℕ) :=
      (pow_le_pow_iff_left₀ (mul_nonneg (Nat.cast_nonneg _) (summandNonneg _ _))
        (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (by norm_num)).symm
    _ ↔ _ := by
      simp only [mul_pow, certificatePower _ (Nat.cast_nonneg _), ← pow_mul,
        mul_comm t 100, ← mul_assoc]
      constructor <;> intro h <;> exact_mod_cast h

end OMA.S_mo_265658

open OMA.S_mo_265658

theorem OMA.solution : type_of% @OMA.S_mo_265658.main := by
  right
  intro n k sizes cuts h
  have hn : 0 < n := by
    obtain ⟨G, B, hG, hB, hc⟩ := h
    obtain ⟨v⟩ := hG.nonempty
    exact Nat.zero_lt_of_lt v.isLt
  have hC : 0 < Real.rpow (n : ℝ) (281 / 100) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  rw [finiteBounds _ (fun i => summandNonneg _ _) _ hC]
  simp only [powCertificate]
