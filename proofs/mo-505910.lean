import OMAStatements.S_mo_505910
import Mathlib.Tactic

namespace OMA.S_mo_505910

lemma minor_xy_example : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  norm_num [minor, x, y, MvPowerSeries.pderiv_pow,
    MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

lemma minor_xxy_example : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  norm_num [minor, x, y, Derivation.leibniz, smul_eq_mul, MvPowerSeries.pderiv_pow,
    MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

lemma minor_yxy_example : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  norm_num [minor, x, y, Derivation.leibniz, smul_eq_mul, MvPowerSeries.pderiv_pow,
    MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

lemma jac_two_example : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
  unfold Jac
  congr 1
  ext p
  change (∃ i j : Fin 2, i < j ∧ p = minor (![x ^ 2, y ^ 2] i) (![x ^ 2, y ^ 2] j)) ↔ _
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    revert hij
    fin_cases i <;> fin_cases j <;> intro hij <;>
      first | (exfalso; revert hij; decide) | exact minor_xy_example
  · rintro rfl
    exact ⟨0, 1, by decide, minor_xy_example.symm⟩

lemma jac_three_example :
    Jac ![x ^ 2, y ^ 2, x * y ^ 2] = Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
  unfold Jac
  congr 1
  ext p
  change (∃ i j : Fin 3, i < j ∧ p = minor (![x ^ 2, y ^ 2, x * y ^ 2] i)
    (![x ^ 2, y ^ 2, x * y ^ 2] j)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    revert hij
    fin_cases i <;> fin_cases j <;> intro hij <;> try (exfalso; revert hij; decide)
    · exact Or.inl minor_xy_example
    · exact Or.inr (Or.inl minor_xxy_example)
    · exact Or.inr (Or.inr minor_yxy_example)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, minor_xy_example.symm⟩
    · exact ⟨0, 2, by decide, minor_xxy_example.symm⟩
    · exact ⟨1, 2, by decide, minor_yxy_example.symm⟩

lemma not_mem_example : (-2 * y ^ 3 : R) ∉ Ideal.span {4 * x * y} := by
  intro h
  have hd : x ∣ (-2 * y ^ 3 : R) := dvd_trans ⟨4 * y, by ring⟩ (Ideal.mem_span_singleton.mp h)
  have hc := MvPowerSeries.X_dvd_iff.mp hd (Finsupp.single 1 3)
    (Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1))
  rw [show (-2 : R) = MvPowerSeries.C (-2 : ℂ) by rw [map_neg, map_ofNat],
    MvPowerSeries.coeff_C_mul] at hc
  norm_num [y, MvPowerSeries.coeff_X_pow] at hc

end OMA.S_mo_505910

open OMA.S_mo_505910

theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  refine ⟨?_, jac_two_example, jac_three_example, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_mono
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      exact hp.imp_right Or.inl
    · apply Ideal.span_le.mpr
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [jac_two_example, jac_three_example]
    apply lt_of_le_not_ge
    · apply Ideal.span_mono
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      exact Or.inl hp
    · intro h
      apply not_mem_example
      apply h
      apply Ideal.subset_span
      exact Or.inr (Or.inr rfl)