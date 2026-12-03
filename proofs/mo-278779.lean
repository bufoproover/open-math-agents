import OMAStatements.S_mo_278779

open OMA.S_mo_278779

lemma OMA.scale_mo_278779 (a b : ℝ) (ha : a ≠ 0) :
    (b * a) • ((0, 1 / a) : ℝ × ℝ) = (0, b) := by
  apply Prod.ext
  · change (b * a) * 0 = 0
    exact mul_zero _
  · change (b * a) * (1 / a) = b
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_278779.main := by
  constructor
  · intro E _ _ x y
    constructor
    · intro h a _
      exact h a
    · intro h t
      by_cases ht : t = 0
      · simp [ht]
      · exact h t ht
  · intro a ha
    constructor
    · unfold AlphaIsoscelesOrthogonal
      have h₁ := OMA.scale_mo_278779 a 1 ha
      rw [one_mul] at h₁
      rw [h₁]
      change ‖((2 + 0, 1 + 1) : ℝ × ℝ)‖ = ‖((2 - 0, 1 - 1) : ℝ × ℝ)‖
      norm_num [Prod.norm_mk, Real.norm_eq_abs, max_def]
    · intro h
      have hh := h (2 * a)
      rw [OMA.scale_mo_278779 a 2 ha] at hh
      change ‖((2 + 0, 1 + 2) : ℝ × ℝ)‖ = ‖((2 - 0, 1 - 2) : ℝ × ℝ)‖ at hh
      norm_num [Prod.norm_mk, Real.norm_eq_abs, max_def] at hh
