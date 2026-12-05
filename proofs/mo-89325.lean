import OMAStatements.S_mo_89325
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

open MeasureTheory Set OMA.S_mo_89325

lemma OMA.gaussianZeroNorm (b x : ℝ) (hx : 0 ≤ x) :
    ‖integrand 0 b x‖ = x⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  have he : -(x : ℂ) ^ 2 / 2 + Complex.I * x * b =
      ((-(x ^ 2) / 2 : ℝ) : ℂ) + Complex.I * ((x * b : ℝ) : ℂ) := by
    push_cast
    ring
  rw [integrand, he, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
    Real.sqrt_sq hx, abs_of_nonneg (inv_nonneg.mpr hx)]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_89325.main := by
  intro b h
  have hi : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) := by
    apply ((h.norm.const_mul (Real.exp (1 / 2))).integrableOn (s := Ioc 0 1)).mono'
      measurable_inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx0.le), OMA.gaussianZeroNorm b x hx0.le]
    calc
      x⁻¹ = x⁻¹ * Real.exp 0 := by simp
      _ ≤ x⁻¹ * Real.exp (1 / 2 + -(x ^ 2) / 2) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (inv_nonneg.mpr hx0.le)
        nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx1)]
      _ = _ := by rw [Real.exp_add]; ring
  have hj : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    ⟨hi, hi.mono_set (Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0) ▸ empty_subset _)⟩
  simp [intervalIntegrable_inv_iff, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hj
