import OMAStatements.S_mo_310754
import Mathlib.Analysis.SpecificLimits.Basic

open Filter

namespace OMA.S_mo_310754

lemma geometric_tail {a : ℝ} {X : ℕ → ℝ} (ha : 0 ≤ a) (hinit : 0 ≤ X 1)
    (hrec : ∀ t, X (t + 2) = Real.sqrt (a * X (t + 1) ^ 2 +
        (X (t + 1) ^ 2 - a * X t ^ 2) * (2 - X (t + 1)) ^ 2 / X (t + 1) ^ 2))
    (m : ℕ) (hm : X (m + 1) = 2) (n : ℕ) :
    X (m + 1 + n) = 2 * (Real.sqrt a) ^ n := by
  have hpos : ∀ j : ℕ, 0 ≤ X (j + 1) := by
    intro j
    cases j with
    | zero => exact hinit
    | succ j =>
      change 0 ≤ X (j + 2)
      rw [hrec]
      exact Real.sqrt_nonneg _
  have hc2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
  have hroot (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (a * x ^ 2) = Real.sqrt a * x := by
    rw [Real.sqrt_mul ha, Real.sqrt_sq_eq_abs, abs_of_nonneg hx]
  have hstep (j : ℕ) : X (m + 1 + j + 1) = Real.sqrt a * X (m + 1 + j) := by
    induction j with
    | zero =>
      change X (m + 2) = Real.sqrt a * X (m + 1)
      have hz : (2 - X (m + 1)) ^ 2 = 0 := by norm_num [hm]
      rw [hrec m, hz, mul_zero, zero_div, add_zero, hroot _ (hpos m)]
    | succ j ih =>
      change X (m + 1 + j + 2) = Real.sqrt a * X (m + 1 + j + 1)
      have hz : X (m + 1 + j + 1) ^ 2 - a * X (m + 1 + j) ^ 2 = 0 := by
        rw [ih, mul_pow, hc2, sub_self]
      rw [hrec (m + 1 + j), hz, zero_mul, zero_div, add_zero, hroot _ (hpos (m + 1 + j))]
  induction n with
  | zero => simpa only [Nat.add_zero, pow_zero, mul_one] using hm
  | succ n ih =>
    change X (m + 1 + n + 1) = 2 * (Real.sqrt a) ^ (n + 1)
    rw [hstep n, ih, pow_succ]
    ring

end OMA.S_mo_310754

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro a X ha ha' hzero hinit hrec hex
  obtain ⟨k, hk⟩ := hex
  cases k with
  | zero => rw [hzero] at hk; norm_num at hk
  | succ m =>
    have hc : Real.sqrt a < 1 := by simpa using Real.sqrt_lt_sqrt ha.le ha'
    have hlim : Tendsto (fun n : ℕ => (Real.sqrt a) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_iff.mpr (by simpa [abs_of_nonneg (Real.sqrt_nonneg a)] using hc)
    have hlim' : Tendsto (fun n : ℕ => 2 * (Real.sqrt a) ^ n) atTop (nhds 0) := by
      simpa only [mul_zero] using hlim.const_mul (2 : ℝ)
    apply (tendsto_add_atTop_iff_nat (m + 1)).mp
    refine hlim'.congr (fun n => ?_)
    rw [Nat.add_comm n (m + 1), OMA.S_mo_310754.geometric_tail ha.le hinit.le hrec m hk n]
