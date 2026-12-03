import OMAStatements.S_mo_462606

open OMA.S_mo_462606

lemma oma462606_bound (t : ℝ) (ht : 0 ≤ t) (hs : t ^ 2 ≤ 2) :
    (t * Real.log t) ^ 2 ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | hp
  · simp
  by_cases h : t ≤ 1
  · have ha := (Real.abs_log_mul_self_lt t hp h).le
    rw [mul_comm] at ha
    have h₀ := (abs_le.mp ha).1
    have h₁ := (abs_le.mp ha).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₀)]
  · have h₁ : 1 ≤ t := le_of_lt (lt_of_not_ge h)
    have h₂ : t ≤ 3 / 2 := by nlinarith
    have hl := Real.log_le_sub_one_of_pos hp
    have hp' := Real.log_nonneg h₁
    have hu : t * Real.log t ≤ 1 := by
      calc
        t * Real.log t ≤ (3 / 2) * (1 / 2) :=
          mul_le_mul h₂ (by linarith) hp' (by norm_num)
        _ ≤ 1 := by norm_num
    have hb : 0 ≤ t * Real.log t := mul_nonneg ht hp'
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hb]

lemma oma462606_id : SatisfiesLogSquare (LinearMap.id : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)) := by
  classical
  intro f hf hn
  let m := Finset.univ.expect (fun b : Bool => (f b) ^ 2)
  have hm : m = ((f false) ^ 2 + (f true) ^ 2) / 2 := by
    simp [m, Fintype.expect_eq_sum_div_card, add_comm]
  have hpos : 0 < m := by
    by_contra! hh
    apply hf
    funext b
    cases b <;> simp <;> nlinarith [sq_nonneg (f false), sq_nonneg (f true)]
  have hs : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt hpos.le
  have hsp := Real.sqrt_pos.2 hpos
  have hright : Finset.univ.expect (fun x => (LinearMap.id : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)) f x * f x) = m := by
    simp [m, pow_two]
  rw [hright]
  change Finset.univ.expect (fun b : Bool =>
    if f b = 0 then 0 else (f b) ^ 2 * (Real.log (f b / Real.sqrt m)) ^ 2) ≤ m
  calc
    _ ≤ Finset.univ.expect (fun _ : Bool => m) := by
      apply Finset.expect_le_expect
      intro b _
      split_ifs with hz
      · exact hpos.le
      have hb : (f b) ^ 2 ≤ 2 * m := by
        cases b <;> nlinarith [sq_nonneg (f false), sq_nonneg (f true)]
      have hq : (f b / Real.sqrt m) ^ 2 ≤ 2 := by
        rw [div_pow, hs, div_le_iff₀ hpos]
        exact hb
      have hh := oma462606_bound _ (div_nonneg (hn b) hsp.le) hq
      rw [mul_pow, div_pow, hs, div_mul_eq_mul_div, div_le_iff₀ hpos, one_mul] at hh
      exact hh
    _ = m := Fintype.expect_const m

lemma oma462606_lift_id {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    coordinateLift i LinearMap.id f x = f x := by
  change f (Function.update x i (x i)) = f x
  rw [Function.update_eq_self]

lemma oma462606_expect_point {α : Type} [Fintype α] [DecidableEq α] (a : α) (r : ℝ) :
    Finset.univ.expect (fun x => if x = a then r else 0) = r / (Fintype.card α : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  simp

lemma oma462606_log : 18 < Real.log 512 ^ 2 := by
  have hlog : Real.log 512 = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = 2 ^ (9 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog]
  have hb := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at hb
  nlinarith only [hb, sq_nonneg (Real.log 2 - 1 / 2)]

set_option maxRecDepth 2048 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462606.main) := by
  classical
  intro h
  let a : Fin 18 → Bool := fun _ => false
  let f : (Fin 18 → Bool) → ℝ := fun x => if x = a then 1 else 0
  have hf : f ≠ 0 := by
    intro he
    have he' := congrFun he a
    simp [f] at he'
  have hn (x : Fin 18 → Bool) : 0 ≤ f x := by dsimp [f]; split <;> norm_num
  have hh := h 18 (by norm_num) (fun _ => LinearMap.id) (fun _ => oma462606_id) f hf hn
  have hc : Fintype.card (Fin 18 → Bool) = 262144 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_num
  have hnorm : uniformL2Norm f = 1 / 512 := by
    unfold uniformL2Norm
    have he : (fun x => f x ^ 2) = fun x => if x = a then (1 : ℝ) else 0 := by
      funext x
      by_cases hx : x = a <;> simp [f, hx]
    rw [he, oma462606_expect_point, hc]
    norm_num only [Nat.cast_ofNat]
  have hl : (fun x => if f x = 0 then (0 : ℝ) else
      f x ^ 2 * Real.log (f x / uniformL2Norm f) ^ 2) =
      fun x => if x = a then Real.log 512 ^ 2 else 0 := by
    funext x
    by_cases hx : x = a <;> simp [f, hx, hnorm] <;> norm_num
  have hr (x : Fin 18 → Bool) :
      (∑ i : Fin 18, coordinateLift i LinearMap.id) f x * f x =
        if x = a then 18 else 0 := by
    rw [LinearMap.sum_apply, Finset.sum_apply]
    simp only [oma462606_lift_id, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hx : x = a <;> simp [hx, f]
  rw [hl, show (fun x => (∑ i : Fin 18, coordinateLift i LinearMap.id) f x * f x) =
    (fun x => if x = a then 18 else 0) from funext hr,
    oma462606_expect_point, oma462606_expect_point, hc] at hh
  exact (not_le_of_gt oma462606_log) ((div_le_div_iff_of_pos_right
    (by norm_num : (0 : ℝ) < ↑(262144 : ℕ))).mp hh)
