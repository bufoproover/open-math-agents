import OMAStatements.S_mo_450199
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

lemma OMA.mo450199_deriv (a d c n : ℝ) :
    deriv (fun x : ℝ => (1 / 2 : ℝ) * c * (1 + n) * (d ^ 2 - (x - a - d) ^ 2) + n) =
      fun x => -(c * (1 + n)) * (x - a - d) := by
  funext x
  have h : HasDerivAt (fun y : ℝ => y - a - d) 1 x :=
    ((hasDerivAt_id' x).sub_const a).sub_const d
  have hp := HasDerivAt.const_sub (d ^ 2) (h.fun_pow 2)
  calc
    _ = _ := (HasDerivAt.add_const n (HasDerivAt.const_mul ((1 / 2 : ℝ) * c * (1 + n)) hp)).deriv
    _ = _ := by norm_num <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro h
  have hineq := h 1 0 0 2 (by norm_num) (by norm_num) (by norm_num) 1
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 from ⟨by norm_num, by norm_num⟩)
  have hv : deriv (OMA.S_mo_450199.v 1 0 0 2) =
      fun x : ℝ => -(1 * (1 + 0)) * (x - 0 - (2 - 0) / 2) :=
    OMA.mo450199_deriv 0 ((2 - 0) / 2) 1 0
  have hlin (x : ℝ) : deriv (OMA.S_mo_450199.v 1 0 0 2) x = -(x - 1) := by
    rw [hv]
    norm_num
  have hvv : deriv (deriv (OMA.S_mo_450199.v 1 0 0 2)) 1 = -1 := by
    rw [show deriv (OMA.S_mo_450199.v 1 0 0 2) = fun x : ℝ => -(x - 1) from funext hlin]
    exact (HasDerivAt.fun_neg (HasDerivAt.sub_const 1 (hasDerivAt_id' (1 : ℝ)))).deriv
  rw [hvv] at hineq
  norm_num [OMA.S_mo_450199.v] at hineq
