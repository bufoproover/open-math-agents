import OMAStatements.S_mo_280610

open OMA.S_mo_280610

namespace OMA280610

def partition : Fin 4 → ℕ := ![1, 0, 0, 0]

lemma partition_antitone : Antitone partition := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (by revert h; decide)

lemma one_box (z : Fin 4 → ℂ) : schur partition z = ∑ j, z j := by
  have hc : columnHeight partition 0 = 1 := by decide
  change (Matrix.of (fun i j : Fin 1 =>
    elementary z ((columnHeight partition i.val : ℤ) - i.val + j.val))).det = _
  rw [Matrix.det_fin_one]
  change elementary z ((columnHeight partition 0 : ℤ) - 0 + 0) = _
  rw [hc]
  change (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 1, ∏ j ∈ s, z j) = _
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

lemma exp_shift (x : ℝ) : Complex.exp (((x + Real.pi : ℝ) : ℂ) * Complex.I) =
    -Complex.exp ((x : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add_pi_mul_I]

end OMA280610

open OMA280610

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280610.main) := by
  intro h
  let a : ℝ := Real.pi / 3
  let b : ℝ := Real.pi / 2
  let θ : Fin 4 → ℝ := ![a, b, a + Real.pi, b + Real.pi]
  have hb : ∀ j, θ j ∈ Set.Icc 0 (2 * Real.pi) := by
    intro j
    fin_cases j <;> simp [θ, a, b, Set.mem_Icc] <;> constructor <;> linarith [Real.pi_pos]
  have hg : Finset.univ.gcd (exponent partition) = 1 := by
    apply Nat.dvd_one.mp
    exact Finset.gcd_dvd (s := Finset.univ) (f := exponent partition)
      (Finset.mem_univ (2 : Fin 4))
  have hz : schur partition (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) = 0 := by
    rw [one_box, Fin.sum_univ_four]
    change Complex.exp ((a : ℂ) * Complex.I) + Complex.exp ((b : ℂ) * Complex.I) +
      Complex.exp (((a + Real.pi : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((b + Real.pi : ℝ) : ℂ) * Complex.I) = 0
    rw [exp_shift, exp_shift]
    abel
  obtain ⟨i, hi, he⟩ := (h 3 partition partition_antitone (by rfl) hg θ hb).mp hz
  have hi0 : i = 0 := by
    fin_cases i <;> first | rfl | exact False.elim (by revert hi; decide)
  subst i
  have hh := he 0
  change Real.pi / 3 = 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) at hh
  norm_num at hh
  linarith [Real.pi_pos]
