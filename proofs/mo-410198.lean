import OMAStatements.S_mo_410198

namespace OMA.S_mo_410198

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def folding (x : E 3) : E 2 :=
  WithLp.toLp 2 ![x 0 + x 1, x 0 * x 1 * (1 + x 2)]

lemma folding_zero_coord (x : E 3) : folding x 0 = x 0 + x 1 := rfl

lemma folding_one_coord (x : E 3) : folding x 1 = x 0 * x 1 * (1 + x 2) := rfl

lemma line_coord {n : ℕ} (x y : E n) (t : ℝ) (i : Fin n) :
    (AffineMap.lineMap x y t) i = (1 - t) * x i + t * y i := by
  rw [AffineMap.lineMap_apply_module]
  rfl

lemma folding_affine : IsSeparatelyAffine folding := by
  intro j x y h t
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  apply PiLp.ext
  intro i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl <;>
    simp only [line_coord, folding_zero_coord, folding_one_coord]
  all_goals
    rcases hj with rfl | rfl | rfl
    · simp only [h 1 (by decide), h 2 (by decide)] <;> ring
    · simp only [h 0 (by decide), h 2 (by decide)] <;> ring
    · simp only [h 0 (by decide), h 1 (by decide)] <;> ring

lemma folding_surj : Function.Surjective folding := by
  intro y
  let a : ℝ := if y 0 = 1 then 2 else 1
  have ha : a ≠ 0 := by dsimp [a]; split <;> norm_num
  have hb : y 0 - a ≠ 0 := by
    dsimp [a]
    split_ifs with h
    · rw [h]; norm_num
    · exact sub_ne_zero.mpr h
  let b : ℝ := y 0 - a
  let c : ℝ := y 1 / (a * b) - 1
  refine ⟨WithLp.toLp 2 ![a, b, c], ?_⟩
  apply PiLp.ext
  intro i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · change a + (y 0 - a) = y 0
    ring
  · change a * b * (1 + (y 1 / (a * b) - 1)) = y 1
    calc
      _ = (y 1 / (a * b)) * (a * b) := by ring
      _ = y 1 := div_mul_cancel₀ _ (mul_ne_zero ha hb)

lemma folding_at_zero : folding 0 = 0 := by
  apply PiLp.ext
  intro i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl <;> simp [folding_zero_coord, folding_one_coord]

lemma folding_local : IsLocalBoundaryPoint folding 0 := by
  refine ⟨?_, 1, by norm_num, ?_⟩
  · rw [Set.range_eq_univ.mpr folding_surj, interior_univ]
    trivial
  · rw [folding_at_zero]
    rintro ⟨ε, hε, hball⟩
    let y : E 2 := WithLp.toLp 2 ![0, ε / 2]
    have hy : y ∈ Metric.ball (0 : E 2) ε := by
      rw [Metric.mem_ball, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      change √(‖(0 : ℝ)‖ ^ 2 + ‖ε / 2‖ ^ 2) < ε
      rw [norm_zero, zero_pow (by decide), zero_add, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    obtain ⟨x, hx, hxy⟩ := hball hy
    have hxnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
    have hx2 : 0 ≤ 1 + x 2 := by
      have hh : |x 2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (2 : Fin 3)
      linarith [neg_abs_le (x 2)]
    have hsum : x 0 + x 1 = 0 := congrArg (fun z : E 2 => z 0) hxy
    have hprod : x 0 * x 1 * (1 + x 2) = ε / 2 := congrArg (fun z : E 2 => z 1) hxy
    have hneg : x 1 = -x 0 := by linarith
    have hnonpos : x 0 * x 1 ≤ 0 := by rw [hneg]; nlinarith [sq_nonneg (x 0)]
    linarith [mul_nonpos_of_nonpos_of_nonneg hnonpos hx2]

end OMA.S_mo_410198

open OMA.S_mo_410198

theorem OMA.solution : type_of% @OMA.S_mo_410198.main := by
  exact ⟨2, 3, folding, by decide, folding_affine, 0, folding_local⟩
