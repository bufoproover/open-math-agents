import OMAStatements.S_mo_280054

open scoped BigOperators Matrix
open OMA.S_mo_280054

namespace MO280054

def a : Matrix (Fin 1) (Fin 3) ℤ := !![1, 16, 0]
def v : Fin 3 → ℤ := ![0, 0, 1]
def w : Fin 3 → ℤ := ![-16, 1, 0]

lemma rank_a : (a.map (fun z : ℤ => (z : ℚ))).rank = 1 := by
  let C : Matrix (Fin 3) (Fin 1) ℚ := !![1; 0; 0]
  have hC : a.map (fun z : ℤ => (z : ℚ)) * C = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [a, C, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have h := Matrix.rank_mul_le_left (a.map (fun z : ℤ => (z : ℚ))) C
  rw [hC, Matrix.rank_one, Fintype.card_fin] at h
  exact le_antisymm (by simpa using Matrix.rank_le_card_height (a.map (fun z : ℤ => (z : ℚ)))) h

lemma covolume : kernelCovolume a = Real.sqrt 257 := by
  classical
  have hg : maximalMinorGcd a = 1 := by
    unfold maximalMinorGcd
    have hm : (fun _ : Fin 1 => (0 : Fin 3)) ∈
        (Finset.univ : Finset (Fin 1 → Fin 3)).filter Function.Injective := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => Subsingleton.elim _ _⟩
    have hd := Finset.gcd_dvd (f := fun c => (a.submatrix id c).det.natAbs) hm
    have hv : (a.submatrix id (fun _ => (0 : Fin 3))).det.natAbs = 1 := by
      norm_num [Matrix.det_fin_one, a]
    rw [hv] at hd
    exact Nat.dvd_one.mp hd
  have hh : (a * a.transpose).det = 257 := by
    rw [Matrix.det_fin_one]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (1 : ℤ) * 1 + (16 * 16 + (0 * 0 + 0)) = 257
    norm_num
  unfold kernelCovolume
  rw [hg, hh]
  norm_num

lemma v_ne : v ≠ 0 := by
  intro h
  have hh := congrFun h (2 : Fin 3)
  change (1 : ℤ) = 0 at hh
  norm_num at hh

lemma av : a.mulVec v = 0 := by
  ext i
  fin_cases i
  norm_num [a, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma aw : a.mulVec w = 0 := by
  ext i
  fin_cases i
  norm_num [a, w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma norm_v : ‖v‖ ≤ (1 : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;> norm_num [v, Int.norm_eq_abs]

lemma norm_w : ‖w‖ ≤ (16 : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;> norm_num [w, Int.norm_eq_abs]

lemma one_le_radius {k : ℕ} (i : Fin k) {r : ℝ}
    (hr : r ∈ {s : ℝ | 0 ≤ s ∧ ∃ b : Fin k → Fin 3 → ℤ,
      LinearIndependent ℚ (fun j l => (b j l : ℚ)) ∧
      ∀ j, a.mulVec (b j) = 0 ∧ ‖b j‖ ≤ s}) : 1 ≤ r := by
  obtain ⟨hr, b, hb, h⟩ := hr
  have hne := hb.ne_zero i
  have hex : ∃ j, b i j ≠ 0 := by
    by_contra! hh
    apply hne
    funext j
    simp [hh j]
  obtain ⟨j, hj⟩ := hex
  have hle := (pi_norm_le_iff_of_nonneg hr).mp (h i).2 j
  apply le_trans _ hle
  rw [Int.norm_eq_abs]
  have habs : (1 : ℤ) ≤ |b i j| := by
    rw [le_abs]
    omega
  exact_mod_cast habs

lemma min_bounds : (supNormSuccessiveMinimum a 1 = 1) ∧
    1 ≤ supNormSuccessiveMinimum a 2 ∧ supNormSuccessiveMinimum a 2 ≤ 16 := by
  unfold supNormSuccessiveMinimum
  have h1 : (1 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ∃ b : Fin 1 → Fin 3 → ℤ,
      LinearIndependent ℚ (fun i j => (b i j : ℚ)) ∧
      ∀ i, a.mulVec (b i) = 0 ∧ ‖b i‖ ≤ r} := by
    refine ⟨by norm_num, fun _ => v, ?_, fun _ => ⟨av, norm_v⟩⟩
    rw [Fintype.linearIndependent_iff]
    intro c h i
    have he := congrFun h (2 : Fin 3)
    fin_cases i
    simpa [v, Finset.sum_apply] using he
  have h2 : (16 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ∃ b : Fin 2 → Fin 3 → ℤ,
      LinearIndependent ℚ (fun i j => (b i j : ℚ)) ∧
      ∀ i, a.mulVec (b i) = 0 ∧ ‖b i‖ ≤ r} := by
    refine ⟨by norm_num, ![v, w], ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c h i
      fin_cases i
      · have he := congrFun h (2 : Fin 3)
        simpa [Fin.sum_univ_two, v, w, Finset.sum_apply] using he
      · have he := congrFun h (1 : Fin 3)
        simpa [Fin.sum_univ_two, v, w, Finset.sum_apply] using he
    · intro i
      fin_cases i
      · exact ⟨av, norm_v.trans (by norm_num)⟩
      · exact ⟨aw, norm_w⟩
  refine ⟨le_antisymm (csInf_le ⟨1, fun _ => one_le_radius (0 : Fin 1)⟩ h1)
    (le_csInf ⟨1, h1⟩ (fun _ => one_le_radius (0 : Fin 1))),
    le_csInf ⟨16, h2⟩ (fun _ => one_le_radius (0 : Fin 2)),
    csInf_le ⟨1, fun _ => one_le_radius (0 : Fin 2)⟩ h2⟩

end MO280054

open MO280054

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280054.main) := by
  intro h
  have ha : a ≠ 0 := by
    intro hz
    have he := congrFun (congrFun hz (0 : Fin 1)) (0 : Fin 3)
    norm_num [a] at he
  have hb : ∀ i j, ‖a i j‖ ≤ (16 : ℝ) := by
    intro i j
    fin_cases i
    fin_cases j <;> norm_num [a, Int.norm_eq_abs]
  have hg := (h 1 3 (by norm_num) a 16 ha hb rank_a (1 / 4) (by norm_num) (by norm_num)).1
  have hs : (16 : ℝ) < Real.sqrt 257 := by
    have hh := Real.sq_sqrt (show (0 : ℝ) ≤ 257 by norm_num)
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (Real.sqrt_nonneg 257) (show (0 : ℝ) ≤ 16 by norm_num))]
  have hp : (∏ i : Fin 2, supNormSuccessiveMinimum a (i.val + 1)) = supNormSuccessiveMinimum a 2 := by
    rw [Fin.prod_univ_two]
    change supNormSuccessiveMinimum a 1 * supNormSuccessiveMinimum a 2 = _
    rw [min_bounds.1, one_mul]
  have ht := hg (by
    refine ⟨16, by norm_num, ?_, ?_, ?_⟩
    · change (16 : ℝ) ≤ (2 : ℝ) ^ (2 / 2 : ℝ) * kernelCovolume a
      rw [covolume, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      linarith
    · change (1 / 4 : ℝ) ^ (2 : ℕ) * (16 : ℝ) ≤ ∏ i : Fin 2, supNormSuccessiveMinimum a (i.val + 1)
      rw [hp]
      norm_num
      exact min_bounds.2.1
    · change (∏ i : Fin 2, supNormSuccessiveMinimum a (i.val + 1)) ≤ (16 : ℝ)
      rw [hp]
      exact min_bounds.2.2)
  have hl := ht.1
  change (1 / 4 : ℝ) * (kernelCovolume a) ^ (1 / 2 : ℝ) ≤
    sInf {r : ℝ | ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ a.mulVec x = 0 ∧ r = ‖x‖} at hl
  rw [covolume, ← Real.sqrt_eq_rpow] at hl
  have hu : sInf {r : ℝ | ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ a.mulVec x = 0 ∧ r = ‖x‖} ≤ ‖v‖ := by
    refine csInf_le ⟨0, ?_⟩ ⟨v, v_ne, av, rfl⟩
    rintro _ ⟨x, hx, hax, rfl⟩
    exact norm_nonneg x
  have hh := hl.trans (hu.trans norm_v)
  have hle : Real.sqrt (Real.sqrt 257) ≤ 4 := by linarith
  have hsq := Real.sq_sqrt (Real.sqrt_nonneg 257)
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (Real.sqrt_nonneg (Real.sqrt 257)) (show (0 : ℝ) ≤ 4 by norm_num))]
