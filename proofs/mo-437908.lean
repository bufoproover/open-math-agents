import OMAStatements.S_mo_437908

namespace OMA437908

open OMA.S_mo_437908
open scoped Matrix.Norms.Operator

abbrev A := Matrix (Fin 2) (Fin 2) ℂ

noncomputable local instance : TopologicalSpace Aˣ :=
  TopologicalSpace.induced (fun u : Aˣ => (u : A)) inferInstance

def D : A := Matrix.diagonal ![1, -1]

def conj (u : Aˣ) (B : A) : A := (↑(u⁻¹) : A) * B * (u : A)

lemma conj_norm (u : Aˣ) (hu : u ∈ quasiUnitarySet A) (B : A) :
    ‖conj u B‖ = ‖B‖ := by
  have h := (show Isometry (conj u) from hu).dist_eq B 0
  simpa [conj, dist_zero_right] using h

lemma conj_add_smul (u : Aˣ) (z : ℂ) :
    conj u (1 + z • D) = 1 + z • conj u D := by
  simp [conj, mul_add, add_mul]

lemma norm_rows (B : A) : ‖B‖ = max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [Matrix.linfty_opNorm_def, h]
  simp

lemma norm_sq (t : ℝ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ‖(1 : ℂ) + ((t : ℂ) * Complex.I) * s‖ ^ 2 = 1 + t ^ 2 := by
  rcases hs with rfl | rfl <;>
    rw [Complex.sq_norm, Complex.normSq_apply] <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two]

lemma norm_test (t : ℝ) : ‖(1 : A) + ((t : ℂ) * Complex.I) • D‖ ≤ 1 + t ^ 2 := by
  have hmat : (1 : A) + ((t : ℂ) * Complex.I) • D =
      Matrix.diagonal (fun i => 1 + ((t : ℂ) * Complex.I) * (![1, -1] : Fin 2 → ℂ) i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D, Matrix.smul_apply]
    · simp [D, Matrix.smul_apply, h]
  rw [hmat, Matrix.linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have h := norm_sq t ((![1, -1] : Fin 2 → ℂ) i) (by fin_cases i <;> simp)
  by_contra! hlt
  nlinarith [sq_nonneg (t ^ 2), sq_nonneg t, mul_pos (sub_pos.mpr hlt)
    (show 0 < ‖(1 : ℂ) + ((t : ℂ) * Complex.I) * (![1, -1] : Fin 2 → ℂ) i‖ + (1 + t ^ 2) by positivity)]

lemma test_row (u : Aˣ) (hu : u ∈ quasiUnitarySet A) (t : ℝ) :
    ‖1 + ((t : ℂ) * Complex.I) * conj u D 0 0‖ + |t| * ‖conj u D 0 1‖ ≤ 1 + t ^ 2 := by
  let B := conj u (1 + ((t : ℂ) * Complex.I) • D)
  have h : ‖B 0 0‖ + ‖B 0 1‖ ≤ ‖B‖ := norm_rows B ▸ le_max_left _ _
  dsimp only [B] at h
  rw [conj_norm u hu, conj_add_smul] at h
  apply le_trans _ (norm_test t)
  simpa [Matrix.add_apply, Matrix.smul_apply, norm_mul, Complex.norm_real, mul_assoc] using h

lemma off_zero (u : Aˣ) (hu : u ∈ quasiUnitarySet A) : conj u D 0 1 = 0 := by
  by_contra hne
  let t := ‖conj u D 0 1‖ / 2
  have ht : 0 < t := div_pos (norm_pos_iff.mpr hne) (by norm_num)
  have hp := test_row u hu t
  have hm : ‖1 - ((t : ℂ) * Complex.I) * conj u D 0 0‖ + t * ‖conj u D 0 1‖ ≤ 1 + t ^ 2 := by
    simpa [Complex.ofReal_neg, abs_neg, abs_of_pos ht, neg_mul, sub_eq_add_neg] using test_row u hu (-t)
  rw [abs_of_pos ht] at hp
  have htri := norm_add_le (1 + ((t : ℂ) * Complex.I) * conj u D 0 0)
    (1 - ((t : ℂ) * Complex.I) * conj u D 0 0)
  rw [show (1 + ((t : ℂ) * Complex.I) * conj u D 0 0) +
      (1 - ((t : ℂ) * Complex.I) * conj u D 0 0) = 2 by ring, Complex.norm_ofNat] at htri
  have ht' : ‖conj u D 0 1‖ = 2 * t := by dsimp [t]; ring
  rw [ht'] at hp hm
  nlinarith [sq_pos_of_pos ht]

def switch : A := !![0, 1; 1, 0]

lemma switch_sq : switch * switch = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [switch, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

def flipUnit : Aˣ := ⟨switch, switch, switch_sq, switch_sq⟩

lemma flip_entries (B : A) : conj flipUnit B 0 0 = B 1 1 ∧ conj flipUnit B 0 1 = B 1 0 ∧
    conj flipUnit B 1 0 = B 0 1 ∧ conj flipUnit B 1 1 = B 0 0 := by
  change (switch * B * switch) 0 0 = _ ∧ (switch * B * switch) 0 1 = _ ∧
    (switch * B * switch) 1 0 = _ ∧ (switch * B * switch) 1 1 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [switch]

lemma flip_mem : flipUnit ∈ quasiUnitarySet A := by
  change Isometry (conj flipUnit)
  apply Isometry.of_dist_eq
  intro B C
  rw [dist_eq_norm, dist_eq_norm, show conj flipUnit B - conj flipUnit C = conj flipUnit (B - C) by
    simp [conj, mul_sub, sub_mul]]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := flip_entries (B - C)
  rw [norm_rows, norm_rows (B - C), h₀, h₁, h₂, h₃, max_comm, add_comm ‖(B - C) 1 1‖, add_comm ‖(B - C) 0 1‖]

lemma one_mem : (1 : Aˣ) ∈ quasiUnitarySet A := by
  have h : conj (1 : Aˣ) = id := by
    funext B
    simp [conj]
  change Isometry (conj 1)
  rw [h]
  exact isometry_id

lemma continuous_val : Continuous (fun u : Aˣ => (u : A)) := continuous_induced_dom

noncomputable def arc (z : ℂ) : A := !![(1 + z) / 2, (1 - z) / 2; (1 - z) / 2, (1 + z) / 2]

lemma arc_mul (z w : ℂ) : arc z * arc w = arc (z * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [arc, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma arc_one : arc 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [arc, Matrix.one_apply]

lemma arc_neg_one : arc (-1) = switch := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [arc, switch]

noncomputable def walk (t : ℝ) : Aˣ := by
  let z := Complex.exp ((t : ℂ) * (↑Real.pi * Complex.I))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  exact ⟨arc z, arc z⁻¹, by rw [arc_mul, mul_inv_cancel₀ hz, arc_one],
    by rw [arc_mul, inv_mul_cancel₀ hz, arc_one]⟩

lemma walk_zero : walk 0 = 1 := by
  apply Units.ext
  change arc (Complex.exp (((0 : ℝ) : ℂ) * (↑Real.pi * Complex.I))) = 1
  simp [arc_one]

lemma walk_one : walk 1 = flipUnit := by
  apply Units.ext
  change arc (Complex.exp (((1 : ℝ) : ℂ) * (↑Real.pi * Complex.I))) = switch
  simp [arc_neg_one]

lemma arc_cont : Continuous arc := by
  have h : arc = (fun z : ℂ => (2⁻¹ : ℂ) • (1 + switch) + (z / 2) • (1 - switch)) := by
    funext z
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [arc, switch, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
  rw [h]
  exact continuous_const.add ((continuous_id.div_const (2 : ℂ)).smul continuous_const)

lemma walk_cont : Continuous walk := by
  have hc : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * (↑Real.pi * Complex.I))) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  exact (continuous_induced_rng (f := fun u : Aˣ => (u : A)) (g := walk)).2 (arc_cont.comp hc)

noncomputable def label (u : Aˣ) : ℝ := ‖(u : A) 0 1‖ - ‖(u : A) 1 1‖

lemma label_cont : Continuous label := by
  have h (i : Fin 2) : Continuous (fun u : Aˣ => (u : A) i 1) :=
    (continuous_apply 1).comp ((continuous_apply i).comp continuous_val)
  exact (h 0).norm.sub (h 1).norm

lemma label_ne_zero (u : Aˣ) (hu : u ∈ quasiUnitarySet A) : label u ≠ 0 := by
  intro h
  have heq : ‖(u : A) 0 1‖ = ‖(u : A) 1 1‖ := sub_eq_zero.mp h
  have hzero : ¬ ((u : A) 0 1 = 0 ∧ (u : A) 1 1 = 0) := by
    rintro ⟨h0, h1⟩
    have hu' : (↑(u⁻¹) : A) * (u : A) = 1 := by simp
    have hh := congrArg (fun B : A => B 1 1) hu'
    simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1] at hh
  have h0 : (u : A) 0 1 ≠ 0 := fun h0 => hzero ⟨h0, norm_eq_zero.mp (heq.symm.trans (by simp [h0]))⟩
  have h1 : (u : A) 1 1 ≠ 0 := fun h1 => hzero ⟨norm_eq_zero.mp (heq.trans (by simp [h1])), h1⟩
  have hm : (u : A) * conj u D = D * (u : A) := by
    calc
      _ = ((u : A) * ↑(u⁻¹)) * D * ↑u := by simp only [conj, mul_assoc]
      _ = _ := by simp
  have e0 : (u : A) 0 1 * conj u D 1 1 = (u : A) 0 1 := by
    have he := congrArg (fun B : A => B 0 1) hm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, off_zero u hu, mul_zero, zero_add] at he
    simpa [D] using he
  have e1 : (u : A) 1 1 * conj u D 1 1 = -(u : A) 1 1 := by
    have he := congrArg (fun B : A => B 1 1) hm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, off_zero u hu, mul_zero, zero_add] at he
    simpa [D] using he
  have a : conj u D 1 1 = 1 := mul_left_cancel₀ h0 (by simpa using e0)
  have b : conj u D 1 1 = -1 := mul_left_cancel₀ h1 (by simpa using e1)
  rw [a] at b
  norm_num at b

lemma impossible : ¬ IsDeformationRetract (quasiUnitarySet A) := by
  rintro ⟨f, hf, ⟨F⟩⟩
  have hfix (u : Aˣ) (hu : u ∈ quasiUnitarySet A) : f u = u := (F.fst_eq_snd hu).symm
  let g := fun t : ℝ => label (f (walk t))
  have hcont : Continuous g := label_cont.comp (f.continuous.comp walk_cont)
  have h0 : g 0 = -1 := by
    dsimp only [g]
    rw [walk_zero, hfix _ one_mem]
    simp [label]
  have h1 : g 1 = 1 := by
    dsimp only [g]
    rw [walk_one, hfix _ flip_mem]
    change ‖switch 0 1‖ - ‖switch 1 1‖ = 1
    simp [switch]
  have hm : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := by rw [h0, h1]; norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : ℝ) 1 hcont hm
  exact label_ne_zero (f (walk t)) (hf _) ht

end OMA437908

theorem OMA.solution : type_of% @OMA.S_mo_437908.main := by
  open scoped Matrix.Norms.Operator in
  refine ⟨OMA437908.A, Matrix.linftyOpNormedRing, ⟨inferInstance⟩, ?_, OMA437908.impossible⟩
  exact FiniteDimensional.complete ℂ _
