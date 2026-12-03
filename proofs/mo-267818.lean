import OMAStatements.S_mo_267818

open OMA.S_mo_267818
open scoped BigOperators

namespace OMA.Mo267818

abbrev T := Torus 1 2

lemma zero_ne_one : (0 : T) ≠ 1 := by
  intro h
  exact (show (0 : ZMod 2) ≠ 1 by decide) (congrFun h 0)

lemma site_cases (x : T) : x = 0 ∨ x = 1 := by
  have h : x 0 = 0 ∨ x 0 = 1 := by
    generalize x 0 = a
    fin_cases a <;> first | (left; rfl) | (right; rfl)
  rcases h with h | h
  · left
    funext i
    fin_cases i
    exact h
  · right
    funext i
    fin_cases i
    exact h

lemma sites : (Finset.univ : Finset T) = {0, 1} := by
  classical
  ext x
  simp [site_cases x]

@[local simp] lemma adj01 : Adjacent (0 : T) 1 := by
  refine ⟨zero_ne_one, 0, Or.inl ?_, ?_⟩
  · change (0 : ZMod 2) - 1 = 1
    decide
  · intro j hj
    exact (hj (Subsingleton.elim _ _)).elim

@[local simp] lemma adj10 : Adjacent (1 : T) 0 := by
  refine ⟨Ne.symm zero_ne_one, 0, Or.inl ?_, ?_⟩
  · change (1 : ZMod 2) - 0 = 1
    decide
  · intro j hj
    exact (hj (Subsingleton.elim _ _)).elim

@[local simp] lemma adj_irrefl (x : T) : ¬ Adjacent x x := fun h => h.1 rfl

lemma pairs : neighborPairs 1 2 = {(0, 1), (1, 0)} := by
  classical
  ext ⟨x,y⟩
  rcases site_cases x with rfl | rfl <;> rcases site_cases y with rfl | rfl <;>
    simp [neighborPairs, zero_ne_one, Ne.symm zero_ne_one]

lemma char11 : phase (1 : T) 1 = -1 := by
  rw [phase, Fin.sum_univ_one]
  change ZMod.stdAddChar ((1 : ℤ) : ZMod 2) = -1
  rw [ZMod.stdAddChar_coe]
  rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / (↑(2 : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

lemma char0 (p : T) : phase p 0 = 1 := by
  simp [phase]

lemma lap : dispersion 1 (1 : T) = 2 := by
  classical
  have h : (Finset.univ : Finset T).filter (Adjacent 0) = {1} := by
    ext x
    rcases site_cases x with rfl | rfl
    · simp [zero_ne_one]
    · simp
  simp [dispersion, h, char11]
  ring

lemma edgeGreen : green 1 (0 : T) 1 = ((-(1 / 4 : ℝ)) : ℂ) ∧
    green 1 (1 : T) 0 = ((-(1 / 4 : ℝ)) : ℂ) := by
  classical
  have hn : (Finset.univ : Finset T).erase 0 = {1} := by
    ext x
    rcases site_cases x with rfl | rfl <;> simp [Ne.symm zero_ne_one]
  have hsub : (0 : T) - 1 = 1 := by
    funext i
    change (0 : ZMod 2) - 1 = 1
    decide
  constructor <;> simp [green, hn, hsub, char11, lap] <;> ring

lemma denom_pos (J β : ℝ) : 0 < ∑ σ : Configuration 1 2, gibbsWeight J β σ := by
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma corr_diag (J β : ℝ) (x : T) : correlation J β x x = 1 := by
  unfold correlation
  have hspin (σ : Configuration 1 2) : spin (σ x) * spin (σ x) = 1 := by
    cases σ x <;> norm_num [spin]
  simp_rw [mul_assoc, hspin, mul_one, div_self (denom_pos J β).ne']

lemma corr_lower (J β : ℝ) (x y : T) : -1 ≤ correlation J β x y := by
  unfold correlation
  apply (le_div_iff₀ (denom_pos J β)).2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  have hw : 0 ≤ gibbsWeight J β σ := (Real.exp_pos _).le
  cases σ x <;> cases σ y <;> simp [spin] <;> linarith

lemma corr_symm (J β : ℝ) (x y : T) : correlation J β x y = correlation J β y x := by
  unfold correlation
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  ring

lemma fourier : ∀ p : T, p ≠ 0 →
    (∑ x : T, phase p x * (correlation 1 (1/16) 0 x : ℂ)).re ≤
      (1 / (2 * ((1/16 : ℝ) : ℂ) * dispersion 1 p)).re := by
  classical
  intro p hp
  rcases site_cases p with rfl | rfl
  · exact (hp rfl).elim
  rw [sites, Finset.sum_insert (by simp [zero_ne_one]), Finset.sum_singleton,
    char0, char11, lap, corr_diag]
  have hlo := corr_lower 1 (1/16) 0 1
  norm_num [Complex.add_re, Complex.div_re, Complex.mul_re, Complex.normSq_apply]
  linarith

end OMA.Mo267818

open OMA.Mo267818

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267818.main) := by
  classical
  intro h
  have hi := (h 1 2 (by decide) 1 (1/16) (by norm_num) (by norm_num)).mp fourier (fun _ => 1)
  rw [pairs, sites] at hi
  simp [Finset.sum_insert, Ne.symm zero_ne_one, edgeGreen.1, edgeGreen.2,
    corr_diag, Complex.add_re] at hi
  norm_num [Complex.normSq_apply] at hi
  rw [corr_symm 1 (1/16) (1 : T) 0] at hi
  linarith
