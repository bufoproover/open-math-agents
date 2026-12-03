import OMAStatements.S_mo_195862

open scoped BigOperators
open OMA.S_mo_195862

namespace OMA

def ydTwo : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)
def ydOne : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)

lemma ydTwo_cells : ydTwo.cells = {(0, 0), (0, 1)} := by
  change YoungDiagram.cellsOfRowLens [2] = _
  decide

lemma ydOne_cells : ydOne.cells = {(0, 0)} := by
  change YoungDiagram.cellsOfRowLens [1] = _
  decide

lemma ydOne_transpose : ydOne.transpose = ydOne := by
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, ← YoungDiagram.mem_cells,
    ydOne_cells]
  simp [Prod.mk.injEq, and_comm]

lemma armTwo0 : arm ydTwo (0, 0) = 1 := by
  have h : ydTwo.rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, ydTwo_cells]
    decide
  norm_num [arm, h]

lemma armTwo1 : arm ydTwo (0, 1) = 0 := by
  have h : ydTwo.rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, ydTwo_cells]
    decide
  norm_num [arm, h]

lemma armOne0 : arm ydOne (0, 0) = 0 := by
  have h : ydOne.rowLen 0 = 1 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, ydOne_cells]
    decide
  norm_num [arm, h]

lemma legOne0 : leg ydOne (0, 0) = 0 := by
  have h : ydOne.colLen 0 = 1 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, ydOne_cells]
    decide
  norm_num [leg, h]

lemma legOne1 : leg ydOne (0, 1) = -1 := by
  have h : ydOne.colLen 1 = 0 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, ydOne_cells]
    decide
  norm_num [leg, h]

lemma legTwo0 : leg ydTwo (0, 0) = 0 := by
  have h : ydTwo.colLen 0 = 1 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, ydTwo_cells]
    decide
  norm_num [leg, h]

open LaurentPolynomial in
lemma content_poly :
    f ydTwo + f ydOne + f ydTwo * f ydOne * (T 1 + T (-1) - 2) =
      (T 2 + 1 + T (-1) : LaurentPolynomial ℤ) := by
  have h : (0, 0) ∉ ({(0, 1)} : Finset (ℕ × ℕ)) := by decide
  simp only [f, ydTwo_cells, ydOne_cells, Finset.sum_insert h, Finset.sum_singleton,
    Nat.cast_zero, Nat.cast_one, sub_zero, T_zero, mul_one,
    add_mul, mul_add, mul_sub, ← T_add]
  norm_num
  ring

lemma coeff_example : contentCoeffs ydTwo ydOne.transpose =
    Finsupp.single (2 : ℤ) 1 + Finsupp.single 0 1 + Finsupp.single (-1) 1 := by
  rw [ydOne_transpose, contentCoeffs, content_poly]
  rfl

lemma support_example : (contentCoeffs ydTwo ydOne.transpose).support = {2, 0, -1} := by
  rw [coeff_example]
  ext k
  by_cases h₂ : k = 2
  · subst k
    norm_num [Finsupp.mem_support_iff, Finsupp.single_apply]
  by_cases h₀ : k = 0
  · subst k
    norm_num [Finsupp.mem_support_iff, Finsupp.single_apply]
  by_cases hm : k = -1
  · subst k
    norm_num [Finsupp.mem_support_iff, Finsupp.single_apply]
  simp [Finsupp.mem_support_iff, Finsupp.single_apply, h₂, h₀, hm]

lemma ratfunc_example :
    let b : RatFunc ℚ := RatFunc.X
    (1 - b * 2) * (1 + b) * (1 + b) ≠ (1 + b * 2) * (1 + b * (-1)) := by
  dsimp
  intro h
  let X : Polynomial ℚ := Polynomial.X
  have h' : (1 - X * 2) * (1 + X) * (1 + X) =
      (1 + X * 2) * (1 + X * (-1)) := by
    apply RatFunc.algebraMap_injective ℚ
    simpa only [X, map_mul, map_add, map_sub, map_ofNat, map_one, map_neg, RatFunc.algebraMap_X] using h
  have hv := congrArg (Polynomial.eval (1 / 2 : ℚ)) h'
  norm_num [X] at hv

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195862.main) := by
  intro H
  have h := H OMA.ydTwo OMA.ydOne
  dsimp only at h
  have hL : (0, 0) ∉ ({(0, 1)} : Finset (ℕ × ℕ)) := by decide
  have hR : (2 : ℤ) ∉ ({0, -1} : Finset ℤ) := by decide
  have hR' : (0 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
  rw [ydTwo_cells, ydOne_cells, support_example, coeff_example] at h
  simp only [Finset.prod_insert hL, Finset.prod_insert hR, Finset.prod_insert hR',
    Finset.prod_singleton, legOne0, legOne1, legTwo0, armOne0, armTwo0, armTwo1] at h
  norm_num [Finsupp.single_apply] at h
  apply ratfunc_example
  have hi := congrArg (fun x : RatFunc ℚ => x⁻¹) h
  simpa [one_div, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using hi