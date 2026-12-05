import OMAStatements.S_mo_229254

open Polynomial
open OMA.S_mo_229254 (P5 P6)

theorem OMA.solution : type_of% @OMA.S_mo_229254.main := by
  constructor
  · intro a1 a2 a3 a4 p q r h
    have H : (X ^ 5 - C (a1 + 5) * X ^ 4 + C (a2 + 10) * X ^ 3 -
        C (a3 + 10) * X ^ 2 + C (a4 + 5) * X - C 1 : Polynomial ℂ) =
        X ^ 5 + C (p + r) * X ^ 4 + C (p*r + q + 1) * X ^ 3 +
        C (p + q*r - 1) * X ^ 2 + C (q - r) * X - C 1 := by
      apply Polynomial.funext
      intro x
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      rw [h x]
      ring
    have h1 := congrArg (fun f : Polynomial ℂ => f.coeff 4) H
    have h2 := congrArg (fun f : Polynomial ℂ => f.coeff 3) H
    have h3 := congrArg (fun f : Polynomial ℂ => f.coeff 2) H
    have h4 := congrArg (fun f : Polynomial ℂ => f.coeff 1) H
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1 h2 h3 h4
    norm_num at h1 h2 h3 h4
    have e1 : a1 = -p-r-5 := by linear_combination -h1
    have e2 : a2 = p*r+q-9 := by linear_combination h2
    have e3 : a3 = -p-q*r-9 := by linear_combination -h3
    have e4 : a4 = q-r-5 := by linear_combination h4
    rw [e1, e2, e3, e4, P5]
    ring
  · intro a1 a2 a3 a4 a5 p q r s h
    have H : (X ^ 6 - C (a1 + 6) * X ^ 5 + C (a2 + 15) * X ^ 4 -
        C (a3 + 20) * X ^ 3 + C (a4 + 15) * X ^ 2 - C (a5 + 6) * X + C 1 : Polynomial ℂ) =
        X ^ 6 + C (p+r) * X ^ 5 + C (p*r+q+s) * X ^ 4 + C (p*s+q*r-2) * X ^ 3 +
        C (q*s-p-r) * X ^ 2 + C (-q-s) * X + C 1 := by
      apply Polynomial.funext
      intro x
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      rw [h x]
      ring
    have h1 := congrArg (fun f : Polynomial ℂ => f.coeff 5) H
    have h2 := congrArg (fun f : Polynomial ℂ => f.coeff 4) H
    have h3 := congrArg (fun f : Polynomial ℂ => f.coeff 3) H
    have h4 := congrArg (fun f : Polynomial ℂ => f.coeff 2) H
    have h5 := congrArg (fun f : Polynomial ℂ => f.coeff 1) H
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1 h2 h3 h4 h5
    norm_num at h1 h2 h3 h4 h5
    have e1 : a1 = -p-r-6 := by linear_combination -h1
    have e2 : a2 = p*r+q+s-15 := by linear_combination h2
    have e3 : a3 = -p*s-q*r-18 := by linear_combination -h3
    have e4 : a4 = q*s-p-r-15 := by linear_combination h4
    have e5 : a5 = q+s-6 := by linear_combination -h5
    rw [e1, e2, e3, e4, e5, P6]
    ring
