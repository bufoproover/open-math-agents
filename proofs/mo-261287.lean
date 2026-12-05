import OMAStatements.S_mo_261287

open MeasureTheory
open scoped BigOperators

namespace OMA

lemma recurrence_moments (m : ℕ → ℝ) (d : ℕ) (c roots weights : Fin d → ℝ)
    (hr : ∀ i, roots i ^ d = ∑ j : Fin d, c j * roots i ^ (j : ℕ))
    (hm : ∀ k : ℕ, m (k + d) = ∑ j : Fin d, c j * m (k + (j : ℕ)))
    (hinit : ∀ j : Fin d, m (j : ℕ) = ∑ i : Fin d, weights i * roots i ^ (j : ℕ)) :
    ∀ k : ℕ, m k = ∑ i : Fin d, weights i * roots i ^ k := by
  let M (k : ℕ) := ∑ i : Fin d, weights i * roots i ^ k
  have hM (k : ℕ) : M (k + d) = ∑ j : Fin d, c j * M (k + (j : ℕ)) := by
    simp only [M, pow_add, hr, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  change ∀ k : ℕ, m k = M k
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < d
    · exact hinit ⟨k, hk⟩
    · obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = l + d := ⟨k - d, by omega⟩
      rw [hm, hM]
      refine Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (ih _ ?_)
      have := j.isLt
      omega

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  classical
  intro m d _ c roots weights _ hw hr hm hinit
  let ν (i : Fin d) : Measure ℝ := ENNReal.ofReal (weights i) • Measure.dirac (roots i)
  refine ⟨∑ i, ν i, ?_, ?_⟩
  · constructor
    rw [Measure.finsetSum_apply]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    simp [ν, Measure.smul_apply]
  · intro k
    have hf (i : Fin d) : Integrable (fun x : ℝ => x ^ k) (ν i) :=
      (integrable_dirac (by simp) : Integrable (fun x : ℝ => x ^ k)
        (Measure.dirac (roots i))).smul_measure ENNReal.ofReal_ne_top
    refine ⟨integrable_finsetSum_measure.mpr (fun i _ => hf i), ?_⟩
    rw [integral_finsetSum_measure (fun i _ => hf i)]
    simpa [ν, ENNReal.toReal_ofReal, hw, smul_eq_mul] using
      (OMA.recurrence_moments m d c roots weights hr hm hinit k).symm
