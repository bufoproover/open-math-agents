import OMAStatements.S_mo_235496
import Mathlib

open Real Set Filter Topology
open scoped BigOperators

namespace OMA.S_mo_235496

def GridLC (f : ℤ → ℝ) : Prop :=
  (∀ i, 0 ≤ f i) ∧ ∀ i j : ℤ, i < j → f i * f j ≤ f (i+1) * f (j-1)

lemma GridLC.forward {f : ℤ → ℝ} (H : GridLC f) {p : ℝ} (hp : 0 ≤ p) :
    GridLC (fun i => f i + p * f (i+1)) := by
  refine ⟨fun i => add_nonneg (H.1 _) (mul_nonneg hp (H.1 _)), ?_⟩
  intro i j hij
  by_cases e : j = i + 1
  · subst j
    rw [add_sub_cancel_right]
    exact le_of_eq (mul_comm _ _)
  have h1 := H.2 i j hij
  have h2 := H.2 (i+1) (j+1) (by omega)
  have h3 := (H.2 i (j+1) (by omega)).trans (by simpa using H.2 (i+1) j (by omega))
  simp only [add_sub_cancel_right] at h2 h3
  simp only [sub_add_cancel]
  linarith only [h1, mul_le_mul_of_nonneg_left h2 (sq_nonneg p), mul_le_mul_of_nonneg_left h3 hp]

lemma GridLC.reflect {f : ℤ → ℝ} (H : GridLC f) : GridLC (fun i => f (-i)) := by
  refine ⟨fun i => H.1 _, fun i j hij => ?_⟩
  have E := H.2 (-j) (-i) (by omega)
  rw [show -j+1 = -(j-1) by omega, show -i-1 = -(i+1) by omega] at E
  simpa only [mul_comm] using E

lemma GridLC.backward {f : ℤ → ℝ} (H : GridLC f) {p : ℝ} (hp : 0 ≤ p) :
    GridLC (fun i => f i + p * f (i-1)) := by
  simpa [sub_eq_add_neg, add_comm] using (H.reflect.forward hp).reflect

noncomputable def gridCut (M : ℕ) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  if 0 < i ∧ i < M then f i else 0

lemma GridLC.cut {f : ℤ → ℝ} (H : GridLC f) (M : ℕ) : GridLC (gridCut M f) := by
  have hh (i : ℤ) : 0 ≤ gridCut M f i := by
    unfold gridCut
    split <;> first | exact H.1 _ | rfl
  refine ⟨hh, fun i j hij => ?_⟩
  by_cases hi : 0 < i ∧ i < (M : ℤ)
  · by_cases hj : 0 < j ∧ j < (M : ℤ)
    · have hi' : 0 < i+1 ∧ i+1 < (M : ℤ) := by omega
      have hj' : 0 < j-1 ∧ j-1 < (M : ℤ) := by omega
      simpa only [gridCut, if_pos hi, if_pos hj, if_pos hi', if_pos hj'] using H.2 i j hij
    · rw [show gridCut M f j = 0 by exact if_neg hj, mul_zero]
      exact mul_nonneg (hh _) (hh _)
  · rw [show gridCut M f i = 0 by exact if_neg hi, zero_mul]
    exact mul_nonneg (hh _) (hh _)

lemma GridLC.scale {f : ℤ → ℝ} (H : GridLC f) {p : ℝ} (hp : 0 ≤ p) :
    GridLC (fun i => p * f i) := by
  refine ⟨fun _ => mul_nonneg hp (H.1 _), fun i j hij => ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (H.2 i j hij) (sq_nonneg p)]

lemma GridLC.delta (j : ℤ) {b : ℝ} (hb : 0 ≤ b) : GridLC (fun k => if k = j then b else 0) := by
  have hh (i : ℤ) : 0 ≤ (if i = j then b else 0) := by split <;> first | exact hb | rfl
  refine ⟨hh, fun i k hik => ?_⟩
  by_cases hi : i = j
  · have hk : k ≠ j := by omega
    simp only [hi, hk, if_true, if_false, mul_zero]
    exact mul_nonneg (hh _) (hh _)
  · simp only [if_neg hi, zero_mul]
    exact mul_nonneg (hh _) (hh _)

lemma GridLC.mid {f : ℤ → ℝ} (H : GridLC f) (i d : ℤ) : f (i-d) * f (i+d) ≤ (f i)^2 := by
  suffices hh : ∀ n : ℕ, f (i-(n : ℤ)) * f (i+(n : ℤ)) ≤ (f i)^2 by
    by_cases hd : 0 ≤ d
    · simpa [Int.toNat_of_nonneg hd] using hh d.toNat
    · have he : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
      simpa [he, sub_eq_add_neg, mul_comm] using hh (-d).toNat
  intro n
  induction n with
  | zero => simp [pow_two]
  | succ n IH =>
    refine (H.2 (i-((n+1 : ℕ) : ℤ)) (i+((n+1 : ℕ) : ℤ)) (by omega)).trans ?_
    rw [show i-((n+1 : ℕ) : ℤ)+1 = i-(n : ℤ) by omega,
        show i+((n+1 : ℕ) : ℤ)-1 = i+(n : ℤ) by omega]
    exact IH

noncomputable def gridFreq (M r : ℕ) : ℝ := π * r / M
noncomputable def gridSin (M r : ℕ) (i : ℤ) : ℝ := sin (gridFreq M r * i)
noncomputable def gridMul (p : ℝ) (M r : ℕ) : ℝ :=
  1 - (2*p/(1+p)^2) * (1 - cos (gridFreq M r))
noncomputable def gridK (p : ℝ) (M m : ℕ) (i j : ℤ) : ℝ :=
  ∑ r ∈ Finset.range (M - 1), gridMul p M (r+1) ^ m * gridSin M (r+1) i * gridSin M (r+1) j

lemma grid_cos_sum {M : ℕ} (hM : 0 < M) {k : ℤ} (hk : k ≠ 0)
    (hlo : -(2*(M : ℤ)) < k) (hhi : k < 2*(M : ℤ)) :
    (∑ r ∈ Finset.range (M-1), cos ((r+1 : ℕ) * (π * k / M))) = -(1 + cos (k * π))/2 := by
  let t : ℝ := π * k / M
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have ht : (M : ℝ) * t = k * π := by dsimp [t]; field_simp
  have hpos : t/2 ≠ 0 := by
    have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    dsimp [t]
    exact div_ne_zero (div_ne_zero (mul_ne_zero pi_ne_zero hkr) hMr.ne') (by norm_num)
  have htn : -π < t/2 := by
    have hh : -(2*(M : ℝ)) < (k : ℝ) := by exact_mod_cast hlo
    dsimp [t]
    rw [div_div, lt_div_iff₀ (by positivity : 0 < (M : ℝ)*2)]
    nlinarith [mul_lt_mul_of_pos_left hh pi_pos]
  have htp : t/2 < π := by
    have hh : (k : ℝ) < 2*(M : ℝ) := by exact_mod_cast hhi
    dsimp [t]
    rw [div_div, div_lt_iff₀ (by positivity : 0 < (M : ℝ)*2)]
    nlinarith [mul_lt_mul_of_pos_left hh pi_pos]
  have hsin : sin (t/2) ≠ 0 := by
    rcases lt_or_gt_of_ne hpos with h | h
    · exact (sin_neg_of_neg_of_neg_pi_lt h htn).ne
    · exact (sin_pos_of_pos_of_lt_pi h htp).ne'
  have H (r : ℕ) : 2 * sin (t/2) * cos ((r+1 : ℕ) * t) =
      sin (((r+1 : ℕ) : ℝ)*t + t/2) - sin ((r : ℝ)*t + t/2) := by
    have E : (r : ℝ)*t + t/2 = ((r+1 : ℕ) : ℝ)*t - t/2 := by push_cast; ring
    rw [E, sin_add, sin_sub]
    ring
  change (∑ r ∈ Finset.range (M-1), cos ((r+1 : ℕ) * t)) = _
  have HH : 2 * sin (t/2) * (∑ r ∈ Finset.range (M-1), cos ((r+1 : ℕ) * t)) =
      sin (((M-1 : ℕ) : ℝ)*t + t/2) - sin (t/2) := by
    rw [Finset.mul_sum]
    simp_rw [H]
    let f := fun n : ℕ => sin ((n : ℝ)*t + t/2)
    change (∑ r ∈ Finset.range (M-1), (f (r+1) - f r)) = _
    have E : ∀ n : ℕ, (∑ r ∈ Finset.range n, (f (r+1) - f r)) = f n - f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [E]; simp [f]
  have HE : ((M-1 : ℕ) : ℝ)*t + t/2 = (k : ℝ)*π - t/2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, ← ht]
    ring
  rw [HE, sin_sub, sin_int_mul_pi, zero_mul, zero_sub] at HH
  apply (mul_right_inj' (show 2 * sin (t/2) ≠ 0 from mul_ne_zero (by norm_num) hsin)).mp
  linear_combination HH

lemma grid_initial (p : ℝ) (M : ℕ) {i j : ℤ} (hi : 0 < i ∧ i < (M : ℤ))
    (hj : 0 < j ∧ j < (M : ℤ)) : gridK p M 0 i j = if i = j then (M : ℝ)/2 else 0 := by
  have hM : 0 < M := by omega
  unfold gridK
  simp only [pow_zero, one_mul]
  have E (r : ℕ) : gridSin M (r+1) i * gridSin M (r+1) j =
      (cos ((r+1 : ℕ) * (π * ((i-j : ℤ) : ℝ) / M)) -
        cos ((r+1 : ℕ) * (π * ((i+j : ℤ) : ℝ) / M)))/2 := by
    have E (k : ℤ) : ((r+1 : ℕ) : ℝ) * (π * k / M) = gridFreq M (r+1) * k := by
      unfold gridFreq; ring
    rw [E, E, Int.cast_sub, Int.cast_add, mul_sub, mul_add, cos_sub, cos_add, gridSin, gridSin]
    ring
  simp_rw [E, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← div_eq_mul_inv]
  have H := grid_cos_sum hM (k := i+j) (by omega) (by omega) (by omega)
  rw [H]
  have P : cos ((i+j : ℤ) * π) = cos ((i-j : ℤ) * π) := by
    rw [show ((i+j : ℤ) : ℝ) * π = ((i-j : ℤ) : ℝ)*π+(j : ℝ)*(2*π) by push_cast; ring, cos_add_int_mul_two_pi]
  rw [P]
  by_cases h : i = j
  · subst j
    simp [Nat.cast_sub (show 1 ≤ M by omega)]
  · rw [if_neg h, grid_cos_sum hM (by omega) (by omega) (by omega), sub_self, zero_div]

lemma grid_sin_pair (M r : ℕ) (i : ℤ) :
    gridSin M r (i-1) + gridSin M r (i+1) = 2 * cos (gridFreq M r) * gridSin M r i := by
  simp only [gridSin, Int.cast_sub, Int.cast_add, Int.cast_one, mul_sub, mul_add, mul_one, sin_add, sin_sub]
  ring

lemma grid_step {p : ℝ} (hp : 0 ≤ p) (M m : ℕ) (i j : ℤ) :
    gridK p M (m+1) i j = ((1+p)^2)⁻¹ * (p * gridK p M m (i-1) j +
      (1+p^2) * gridK p M m i j + p * gridK p M m (i+1) j) := by
  simp only [gridK, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [pow_succ]
  have He : gridMul p M (r+1) = ((1+p)^2)⁻¹ * (1+p^2+2*p*cos (gridFreq M (r+1))) := by
    unfold gridMul
    field_simp
    ring
  nth_rw 2 [He]
  have H := grid_sin_pair M (r+1) i
  linear_combination -(((1+p)^2)⁻¹*p * gridMul p M (r+1) ^ m * gridSin M (r+1) j) * H

lemma grid_zero (p : ℝ) (M m : ℕ) (j : ℤ) : gridK p M m 0 j = 0 := by
  simp [gridK, gridSin]

lemma grid_end (p : ℝ) {M : ℕ} (hM : 0 < M) (m : ℕ) (j : ℤ) : gridK p M m M j = 0 := by
  apply Finset.sum_eq_zero
  intro r hr
  have H : gridFreq M (r+1) * (M : ℝ) = ((r+1 : ℕ) : ℝ) * π := by
    unfold gridFreq
    have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  have HH : gridSin M (r+1) (M:ℤ) = 0 := by
    unfold gridSin
    rw [Int.cast_natCast, H, sin_nat_mul_pi]
  simp only [HH, mul_zero, zero_mul]

lemma grid_lc {p : ℝ} (hp : 0 ≤ p) {M : ℕ} (hM : 0 < M) {j : ℤ}
    (hj : 0 < j ∧ j < (M : ℤ)) (m : ℕ) : GridLC (gridCut M (fun i => gridK p M m i j)) := by
  induction m with
  | zero =>
    convert GridLC.delta j (show (0 : ℝ) ≤ (M : ℝ)/2 by positivity) using 1
    funext i
    by_cases hi : 0 < i ∧ i < (M : ℤ)
    · rw [gridCut, if_pos hi, grid_initial p M hi hj]
    · rw [gridCut, if_neg hi, if_neg (show i ≠ j from fun e => hi (e ▸ hj))]
  | succ m IH =>
    let f := gridCut M (fun i => gridK p M m i j)
    have H2 := (((IH.backward hp).forward hp).scale (p := ((1+p)^2)⁻¹) (by positivity)).cut M
    convert H2 using 1
    funext i
    unfold gridCut
    split
    · rename_i hi
      have he : ∀ k : ℤ, 0 ≤ k → k ≤ (M : ℤ) → f k = gridK p M m k j := by
        intro k hk hk'
        by_cases h : 0 < k ∧ k < (M : ℤ)
        · simp only [f, gridCut, if_pos h]
        · have : k = 0 ∨ k = (M : ℤ) := by omega
          rcases this with rfl | rfl
          · simp [f, gridCut, grid_zero]
          · simp [f, gridCut, grid_end p hM]
      change gridK p M (m+1) i j = ((1+p)^2)⁻¹ * (f i + p * f (i-1) + p * (f (i+1) + p * f (i+1-1)))
      rw [add_sub_cancel_right, he i (by omega) (by omega), he (i-1) (by omega) (by omega), he (i+1) (by omega) (by omega), grid_step hp]
      ring
    · rfl

noncomputable def gp (T : ℝ) (M : ℕ) : ℝ := T / π^2 / (M : ℝ)^2

lemma inv_grid : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

lemma gp_lim (T : ℝ) : Tendsto (gp T) atTop (𝓝 0) := by
  have E : gp T = fun M : ℕ => (T/π^2) * ((M:ℝ)⁻¹)^2 := by
    funext M
    simp only [gp, inv_pow, div_eq_mul_inv]
  rw [E]
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] using (inv_grid.pow 2).const_mul (T/π^2)

lemma freq_halve (M r : ℕ) : 1 - cos (gridFreq M r) = 2 * sin (gridFreq M r/2)^2 := by
  have H := cos_two_mul (gridFreq M r/2)
  rw [show 2 * (gridFreq M r/2) = gridFreq M r by ring] at H
  linarith [sin_sq_add_cos_sq (gridFreq M r/2)]

lemma gridMul_lim (T : ℝ) (r : ℕ) :
    Tendsto (fun M : ℕ => gridMul (gp T M) M r) atTop (𝓝 1) := by
  have H : Tendsto (fun M => gridFreq M r) atTop (𝓝 0) := by
    simpa [gridFreq, div_eq_mul_inv] using inv_grid.const_mul (π * r)
  have hc : Tendsto (fun M => cos (gridFreq M r)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cos.continuousAt (x := 0)).tendsto.comp H
  have h₁ : Tendsto (fun M => 1 + gp T M) atTop (𝓝 1) := by simpa using (gp_lim T).const_add 1
  have h₂ : Tendsto (fun M => (2 * gp T M)/ (1+gp T M)^2) atTop (𝓝 0) := by
    simpa [Pi.div_def] using ((gp_lim T).const_mul 2).div (h₁.pow 2) (by norm_num)
  simpa [gridMul] using (h₂.mul (hc.const_sub 1)).const_sub 1

lemma grid_cost_limit (T : ℝ) (r : ℕ) : Tendsto
    (fun M : ℕ => (M : ℝ)^4 * (1 - gridMul (gp T M) M r)) atTop (𝓝 (T*(r : ℝ)^2)) := by
  have H : Tendsto (fun M => gridFreq M r / 2) atTop (𝓝 0) := by
    simpa [gridFreq, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using (inv_grid.const_mul (π * r)).div_const 2
  have hs : Tendsto (fun M => sinc (gridFreq M r/2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.continuousAt (x := 0)).tendsto.comp H
  have h₁ : Tendsto (fun M => 1 + gp T M) atTop (𝓝 1) := by simpa using (gp_lim T).const_add 1
  have h₂ : Tendsto (fun M => T*(r : ℝ)^2 * sinc (gridFreq M r/2)^2 / (1+gp T M)^2)
      atTop (𝓝 (T*(r : ℝ)^2)) := by
    simpa [Pi.div_def] using ((hs.pow 2).const_mul (T * (r : ℝ)^2)).div (h₁.pow 2) (by norm_num)
  apply h₂.congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have Hsin (x : ℝ) : sin x = x * sinc x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [sinc_of_ne_zero hx]; field_simp
  rw [gridMul, sub_sub_cancel, freq_halve, Hsin]
  generalize sinc (gridFreq M r / 2) = s
  generalize (1 + gp T M) ^ 2 = b
  unfold gp gridFreq
  by_cases hb : b = 0
  · simp [hb]
  · field_simp

lemma grid_pow_limit (T : ℝ) (r : ℕ) : Tendsto
    (fun M : ℕ => gridMul (gp T M) M r ^ (M^4)) atTop (𝓝 (exp (-T*(r : ℝ)^2))) := by
  have hc := grid_cost_limit T r
  have ha := gridMul_lim T r
  have htop : Tendsto (fun M : ℕ => exp (-((M : ℝ)^4 * (1 - gridMul (gp T M) M r))))
      atTop (𝓝 (exp (-T*(r : ℝ)^2))) := by
    simpa only [Function.comp_def, neg_mul] using continuous_exp.continuousAt.tendsto.comp hc.neg
  have hbot : Tendsto (fun M : ℕ => exp (-((M : ℝ)^4 * (1 - gridMul (gp T M) M r)) / gridMul (gp T M) M r))
      atTop (𝓝 (exp (-T*(r : ℝ)^2))) := by
    simpa only [Function.comp_def, Pi.div_def, div_one, neg_mul] using continuous_exp.continuousAt.tendsto.comp (hc.neg.div ha one_ne_zero)
  have HH : ∀ᶠ M in atTop, 0 < gridMul (gp T M) M r := ha.eventually (lt_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot htop ?_ ?_
  · filter_upwards [HH] with M hM
    set y := gridMul (gp T M) M r
    change 0 < y at hM
    change exp (-((M : ℝ)^4*(1-y))/y) ≤ y^(M^4)
    have H := log_le_sub_one_of_pos (inv_pos.mpr hM)
    rw [log_inv] at H
    have A : -(1-y)/y ≤ log y := by rw [show -(1-y)/y = 1-y⁻¹ by field_simp; ring]; linarith
    rw [show y^(M^4) = exp ((M : ℝ)^4 * log y) by rw [← Nat.cast_pow, exp_nat_mul, exp_log hM]]
    apply exp_le_exp.mpr
    rw [show -((M : ℝ)^4*(1-y))/y = (M : ℝ)^4 * (-(1-y)/y) by ring]
    exact mul_le_mul_of_nonneg_left A (by positivity)
  · filter_upwards [HH] with M hM
    set y := gridMul (gp T M) M r
    change 0 < y at hM
    change y^(M^4) ≤ exp (-((M : ℝ)^4*(1-y)))
    rw [show y^(M^4) = exp ((M : ℝ)^4 * log y) by rw [← Nat.cast_pow, exp_nat_mul, exp_log hM]]
    apply exp_le_exp.mpr
    rw [show -((M : ℝ)^4 * (1-y)) = (M : ℝ)^4 * (y-1) by ring]
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hM) (by positivity)

lemma grid_pow_bound {T : ℝ} (hT : 0 < T) {M r : ℕ} (hM : 0 < M) (hr : r ≤ M)
    (hp : gp T M ≤ 1) :
    ‖gridMul (gp T M) M r ^ (M^4)‖ ≤ exp (-(T/π^2)*(r : ℝ)^2) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let p := gp T M
  have hp0 : 0 ≤ p := by dsimp [p, gp]; positivity
  have hp' : p ≤ 1 := hp
  have hden : 0 < (1+p)^2 := by positivity
  have hcos := neg_one_le_cos (gridFreq M r)
  have hy : 0 ≤ gridMul p M r := by
    unfold gridMul
    rw [div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ hden]
    nlinarith [sq_nonneg (1-p), mul_nonneg hp0 (show 0 ≤ cos (gridFreq M r) + 1 by linarith)]
  have hs : (r : ℝ)/M ≤ sin (gridFreq M r/2) := by
    have hrat : (r : ℝ)/M ≤ 1 := (div_le_one hM').2 (by exact_mod_cast hr)
    have H := le_sin_mul (show (0 : ℝ) ≤ (r : ℝ)/M by positivity) hrat
    convert H using 2 <;> unfold gridFreq <;> ring
  have hs2 : ((r : ℝ)/M)^2 ≤ sin (gridFreq M r/2)^2 := pow_le_pow_left₀ (by positivity) hs 2
  have coeff : p/2 ≤ 2*p/(1+p)^2 := by
    rw [le_div_iff₀ hden]
    have hh : (1+p)^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp') hp0]
    nlinarith [mul_le_mul_of_nonneg_left hh hp0]
  have hcost : (T/π^2)*(r : ℝ)^2 ≤ (M : ℝ)^4 * (1 - gridMul p M r) := by
    have He : (T/π^2)*(r : ℝ)^2 = (M : ℝ)^4 * ((p/2) * (2*((r : ℝ)/M)^2)) := by
      unfold p gp
      field_simp
    rw [He, gridMul, sub_sub_cancel, freq_halve]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul coeff (mul_le_mul_of_nonneg_left hs2 (by norm_num)) (by positivity) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy _)]
  calc
    _ ≤ exp (-(1-gridMul p M r)) ^ (M^4) := by
      apply pow_le_pow_left₀ hy
      linarith [add_one_le_exp (-(1-gridMul p M r))]
    _ ≤ _ := by rw [← exp_nat_mul]; apply exp_le_exp.mpr; push_cast; linarith

noncomputable def mode (r : ℕ) : ℝ := π * (r+1 : ℕ)

lemma summable_exp_mode {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Summable (fun r : ℕ => exp (-T * ((r+1 : ℕ) : ℝ)^2) * mode r ^ k) := by
  have HG : Summable (fun r : ℕ => (r : ℝ)^k * exp (-T)^r) := by
    exact summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_lt_one_iff.mpr (neg_neg_of_pos hT))
  have HG' := (summable_nat_add_iff 1).mpr HG
  apply Summable.of_norm_bounded (HG'.mul_left (π^k))
  intro r
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold mode; positivity), mode, mul_pow, ← exp_nat_mul]
  have H : (1 : ℝ) ≤ (r+1 : ℕ) := by exact_mod_cast Nat.succ_pos r
  have E : exp (-T * ((r+1 : ℕ) : ℝ)^2) ≤ exp (((r+1 : ℕ) : ℝ)* -T) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hT.le (mul_nonneg (show (0 : ℝ) ≤ (r+1 : ℕ) by positivity) (sub_nonneg.2 H))]
  exact (mul_le_mul_of_nonneg_right E (by positivity : 0 ≤ π^k * ((r+1 : ℕ) : ℝ)^k)).trans_eq (by ring)

noncomputable def heatC (T b : ℝ) (r : ℕ) : ℝ := exp (-T * ((r+1 : ℕ) : ℝ)^2) * sin (mode r * b)
noncomputable def heat (T b x : ℝ) : ℝ := ∑' r : ℕ, heatC T b r * sin (mode r * x)
noncomputable def heatD (T b x : ℝ) : ℝ := ∑' r : ℕ, heatC T b r * (mode r * cos (mode r * x))
noncomputable def heatDD (T b x : ℝ) : ℝ := ∑' r : ℕ, heatC T b r * (-(mode r)^2 * sin (mode r * x))

lemma heat_deriv {T : ℝ} (hT : 0 < T) (b x : ℝ) : HasDerivAt (heat T b) (heatD T b x) x := by
  unfold heat heatD
  refine hasDerivAt_tsum (g := fun r y => heatC T b r * sin (mode r * y))
    (g' := fun r y => heatC T b r * (mode r * cos (mode r * y))) (summable_exp_mode hT 1) ?_ ?_ (y₀ := 0) ?_ x
  · intro r y
    have D := (((hasDerivAt_id y).const_mul (mode r)).sin.const_mul (heatC T b r))
    convert D using 1 <;> try rfl
    simp only [id_eq]
    ring
  · intro r y
    have P : 0 ≤ mode r := by unfold mode; positivity
    simp only [heatC, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg P, pow_one]
    calc
      _ ≤ exp (-T * ((r+1 : ℕ) : ℝ)^2) * 1 * (mode r * 1) := by gcongr <;> first | exact abs_sin_le_one _ | exact abs_cos_le_one _
      _ = _ := by ring
  · simp

lemma heatD_deriv {T : ℝ} (hT : 0 < T) (b x : ℝ) : HasDerivAt (heatD T b) (heatDD T b x) x := by
  unfold heatD heatDD
  refine hasDerivAt_tsum (g := fun r y => heatC T b r * (mode r * cos (mode r * y)))
    (g' := fun r y => heatC T b r * (-(mode r)^2 * sin (mode r * y))) (summable_exp_mode hT 2) ?_ ?_ (y₀ := 0) ?_ x
  · intro r y
    have D := ((((hasDerivAt_id y).const_mul (mode r)).cos.const_mul (mode r)).const_mul (heatC T b r))
    convert D using 1 <;> try rfl
    simp only [id_eq]
    ring
  · intro r y
    simp only [heatC, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_neg, abs_of_nonneg (sq_nonneg (mode r))]
    calc
      _ ≤ exp (-T * ((r+1 : ℕ) : ℝ)^2) * 1 * ((mode r)^2 * 1) := by gcongr <;> exact abs_sin_le_one _
      _ = _ := by ring
  · apply Summable.of_norm_bounded (summable_exp_mode hT 1)
    intro r
    have P : 0 ≤ mode r := by unfold mode; positivity
    simp only [heatC, mul_zero, cos_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg P, pow_one]
    calc
      _ ≤ exp (-T * ((r+1 : ℕ) : ℝ)^2) * 1 * mode r := by gcongr; exact abs_sin_le_one _
      _ = _ := by ring

lemma gridK_lim {T x b : ℝ} (hT : 0 < T) {i j : ℕ → ℤ}
    (hi : Tendsto (fun M : ℕ => ((i M : ℤ) : ℝ)/(M : ℝ)) atTop (𝓝 x))
    (hj : Tendsto (fun M : ℕ => ((j M : ℤ) : ℝ)/(M : ℝ)) atTop (𝓝 b)) :
    Tendsto (fun M : ℕ => gridK (gp T M) M (M^4) (i M) (j M)) atTop (𝓝 (heat T b x)) := by
  let F := fun (M r : ℕ) => if r < M-1 then
    gridMul (gp T M) M (r+1) ^ (M^4) * gridSin M (r+1) (i M) * gridSin M (r+1) (j M) else 0
  have H (M : ℕ) : (∑' r, F M r) = gridK (gp T M) M (M^4) (i M) (j M) := by
    classical
    rw [tsum_eq_sum (s := Finset.range (M-1)) (fun r hr => by simp only [F, if_neg (fun h => hr (Finset.mem_range.mpr h))])]
    unfold gridK
    apply Finset.sum_congr rfl
    intro r hr
    simp [F, Finset.mem_range.mp hr]
  simp_rw [← H]
  unfold heat
  have hs : Summable (fun r : ℕ => exp (-(T/π^2)*((r+1 : ℕ) : ℝ)^2)) := by
    simpa using summable_exp_mode (show 0 < T/π^2 by positivity) 0
  apply tendsto_tsum_of_dominated_convergence hs
  · intro r
    have sin_lim {k : ℕ → ℤ} {y : ℝ} (hk : Tendsto (fun M : ℕ => ((k M : ℤ) : ℝ)/(M : ℝ)) atTop (𝓝 y)) :
        Tendsto (fun M => gridSin M (r+1) (k M)) atTop (𝓝 (sin (mode r*y))) := by
      have HH := continuous_sin.continuousAt.tendsto.comp (hk.const_mul (mode r))
      convert HH using 1
      funext M
      simp only [gridSin, gridFreq, mode, Function.comp_apply, div_eq_mul_inv]
      ring
    rw [show heatC T b r * sin (mode r*x) = exp (-T * ((r+1 : ℕ) : ℝ)^2) * sin (mode r*x) * sin (mode r*b) by unfold heatC; ring]
    refine (((grid_pow_limit T (r+1)).mul (sin_lim hi)).mul (sin_lim hj)).congr' ?_
    filter_upwards [eventually_gt_atTop (r+1)] with M hM
    have hh : r < M-1 := by omega
    simp only [F, if_pos hh]
  · filter_upwards [eventually_gt_atTop 0, (gp_lim T).eventually (Iio_mem_nhds zero_lt_one)] with M hM hp r
    by_cases hr : r < M-1
    · simp only [F, hr, if_true, norm_mul]
      unfold gridSin
      simp only [Real.norm_eq_abs]
      calc
        _ ≤ |gridMul (gp T M) M (r+1) ^ (M^4)| * 1 * 1 := by gcongr <;> exact abs_sin_le_one _
        _ ≤ _ := by simpa [Real.norm_eq_abs] using grid_pow_bound hT hM (r := r+1) (by omega) (le_of_lt hp)
    · simp [F, hr, (exp_pos _).le]

noncomputable def gridIndex (x : ℝ) (M : ℕ) : ℤ := ⌊(M : ℝ)*x⌋

lemma floor_lim (x : ℝ) : Tendsto (fun M : ℕ => ((gridIndex x M : ℤ) : ℝ)/(M : ℝ)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ inv_grid
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have A := Int.floor_le ((M : ℝ)*x)
  have B := Int.lt_floor_add_one ((M : ℝ)*x)
  unfold gridIndex
  have E : x - (⌊(M : ℝ)*x⌋ : ℝ)/M = (x*(M : ℝ) - ⌊(M : ℝ)*x⌋)/M := by field_simp
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hM').mpr (by linarith))), neg_sub, E]
  rw [← one_div, div_le_div_iff_of_pos_right hM']
  linarith

lemma grid_inside {i : ℕ → ℤ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Tendsto (fun M : ℕ => ((i M : ℤ) : ℝ)/(M : ℝ)) atTop (𝓝 x)) :
    ∀ᶠ M in atTop, 0 < i M ∧ i M < (M : ℤ) := by
  filter_upwards [hi.eventually (Ioo_mem_nhds hx.1 hx.2), eventually_gt_atTop 0] with M h hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have A := (div_pos_iff_of_pos_right hM').mp h.1
  have B := (div_lt_one hM').mp h.2
  exact ⟨by exact_mod_cast A, by exact_mod_cast B⟩

lemma heat_mid {T b x s : ℝ} (hT : 0 < T) (hb : b ∈ Icc 0 1) (hx : x ∈ Ioo 0 1)
    (hs₁ : x-s ∈ Ioo 0 1) (hs₂ : x+s ∈ Ioo 0 1) :
    heat T b (x-s) * heat T b (x+s) ≤ (heat T b x)^2 := by
  by_cases hb' : b ∈ Ioo (0 : ℝ) 1
  · have hm : Tendsto (fun M : ℕ => ((gridIndex x M-gridIndex s M : ℤ) : ℝ)/(M : ℝ)) atTop (𝓝 (x-s)) := by
      simpa only [Int.cast_sub, sub_div] using (floor_lim x).sub (floor_lim s)
    have hp : Tendsto (fun M : ℕ => ((gridIndex x M+gridIndex s M : ℤ) : ℝ)/(M : ℝ)) atTop (𝓝 (x+s)) := by
      simpa only [Int.cast_add, add_div] using (floor_lim x).add (floor_lim s)
    have A := (gridK_lim hT hm (floor_lim b)).mul (gridK_lim hT hp (floor_lim b))
    have B := (gridK_lim hT (floor_lim x) (floor_lim b)).pow 2
    apply le_of_tendsto_of_tendsto A B
    filter_upwards [grid_inside hs₁ hm, grid_inside hs₂ hp, grid_inside hx (floor_lim x),
      grid_inside hb' (floor_lim b), eventually_gt_atTop 0] with M h₁ h₂ h₃ hj hM
    have gp_nonneg : 0 ≤ gp T M := by unfold gp; positivity
    simpa only [gridCut, if_pos h₁, if_pos h₂, if_pos h₃] using
      (grid_lc gp_nonneg hM hj (M^4)).mid (gridIndex x M) (gridIndex s M)
  · have hb0 : b = 0 ∨ b = 1 := by
      rcases hb with ⟨ha, hc⟩
      by_cases e : b = 0
      · exact Or.inl e
      · exact Or.inr (le_antisymm hc (not_lt.mp fun h => hb' ⟨lt_of_le_of_ne ha (fun hh => e hh.symm), h⟩))
    rcases hb0 with rfl | rfl
    · simp [heat, heatC]
    · have hh (r : ℕ) : sin (mode r) = 0 := by rw [mode, mul_comm, sin_nat_mul_pi]
      simp [heat, heatC, hh]

lemma local_min_second {g : ℝ → ℝ} {d : ℝ} (h : IsLocalMin g 0)
    (hg : Differentiable ℝ g) (hd : HasDerivAt (deriv g) d 0) : 0 ≤ d := by
  have h0 : deriv g 0 = 0 := h.deriv_eq_zero
  by_contra! hn
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually (gt_mem_nhds hn)
  have he : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ), deriv g z < 0 := by
    filter_upwards [hs, self_mem_nhdsWithin] with z hz hz'
    rw [slope_def_field, h0, sub_zero, sub_zero] at hz
    exact lt_of_not_ge (fun hz0 => (not_lt_of_ge (div_nonneg hz0 (le_of_lt hz'))) hz)
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨ε,hε,hεv⟩ := Metric.mem_nhds_iff.1 (inter_mem he h)
  obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope g (show 0 < ε/2 by positivity)
    hg.continuous.continuousOn hg.differentiableOn
  have hm : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  have hm' : z ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz.1]
    linarith [hz.2]
  have A : g 0 ≤ g (ε/2) := (hεv hm).2
  have B := (hεv hm').1 hz.1
  rw [hz', sub_zero] at B
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr A) (by positivity))) B

lemma mid_to_deriv {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (x : ℝ)
    (H : ∀ᶠ s : ℝ in 𝓝 0, f (x-s) * f (x+s) ≤ (f x)^2) : f'' x * f x ≤ (f' x)^2 := by
  let g := fun s => (f x)^2 - f (x-s) * f (x+s)
  have hg : IsLocalMin g 0 := by
    filter_upwards [H] with s hs
    dsimp [g]
    rw [sub_zero, add_zero, ← pow_two, sub_self]
    exact sub_nonneg.mpr hs
  have L (s : ℝ) : HasDerivAt (fun z => x-z) (-1) s := by simpa using (hasDerivAt_id s).const_sub x
  have R (s : ℝ) : HasDerivAt (fun z => x+z) 1 s := by simpa using (hasDerivAt_id s).const_add x
  have G (s : ℝ) : HasDerivAt g (f' (x-s) * f (x+s) - f (x-s) * f' (x+s)) s := by
    convert ((((h1 (x-s)).comp s (L s)).mul ((h1 (x+s)).comp s (R s))).const_sub ((f x)^2)) using 1 <;> try rfl
    change _ = -(f' (x-s) * (-1) * f (x+s) + f (x-s) * (f' (x+s) * 1))
    ring
  have G' : deriv g = fun s => f' (x-s) * f (x+s) - f (x-s) * f' (x+s) := funext fun s => (G s).deriv
  have GG : HasDerivAt (deriv g) (2 * ((f' x)^2 - f'' x * f x)) 0 := by
    rw [G']
    convert ((((h2 (x-0)).comp 0 (L 0)).mul ((h1 (x+0)).comp 0 (R 0))).sub
        (((h1 (x-0)).comp 0 (L 0)).mul ((h2 (x+0)).comp 0 (R 0)))) using 1 <;> try rfl
    change _ = f'' (x-0) * (-1) * f (x+0) + f' (x-0) * (f' (x+0) * 1) -
      (f' (x-0) * (-1) * f' (x+0) + f (x-0) * (f'' (x+0) * 1))
    simp only [sub_zero, add_zero]
    ring
  linarith [local_min_second hg (fun s => (G s).differentiableAt) GG]

lemma heat_lc {T b x : ℝ} (hT : 0 < T) (hb : b ∈ Icc 0 1) (hx : x ∈ Ioo 0 1) :
    heatDD T b x * heat T b x ≤ (heatD T b x)^2 := by
  apply mid_to_deriv (heat_deriv hT b) (heatD_deriv hT b)
  have L : Tendsto (fun s : ℝ => x-s) (𝓝 0) (𝓝 x) := by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_sub x
  have R : Tendsto (fun s : ℝ => x+s) (𝓝 0) (𝓝 x) := by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_add x
  filter_upwards [L.eventually (Ioo_mem_nhds hx.1 hx.2), R.eventually (Ioo_mem_nhds hx.1 hx.2)] with s hs₁ hs₂
  exact heat_mid hT hb hx hs₁ hs₂

lemma theta_expansion {q : ℝ} (hq : 0 < q) (hq' : q < 1) (z : ℝ) :
    thetaThree z q = 1 + 2 * ∑' r : ℕ, exp (log q * ((r+1 : ℕ) : ℝ)^2) * cos (2 * ((r+1 : ℕ) : ℝ) * z) := by
  let τ : ℂ := -Complex.I * ↑(log q / π)
  have hτ : 0 < τ.im := by
    simp [τ, Complex.mul_im, Complex.neg_im]
    exact div_neg_of_neg_of_pos (log_neg hq hq') pi_pos
  let f : ℤ → ℝ := fun n => exp (log q * (n : ℝ)^2) * cos (2 * (n : ℝ) * z)
  have H := (hasSum_jacobiTheta₂_term (↑(z / π)) hτ).map Complex.reCLM Complex.reCLM.continuous
  have hf : HasSum f (thetaThree z q) := by
    convert H using 1
    · funext n
      simp only [f, Function.comp_apply, Complex.reCLM_apply, jacobiTheta₂_term]
      have A : 2 * (π : ℂ) * Complex.I * (n : ℂ) * ↑(z / π) + (π : ℂ) * Complex.I * (n : ℂ)^2 * τ =
          ↑(log q * (n : ℝ)^2) + ↑(2 * (n : ℝ) * z) * Complex.I := by
        dsimp [τ]
        push_cast
        field_simp [show (π : ℂ) ≠ 0 by exact_mod_cast pi_ne_zero]
        linear_combination (-↑(log q) * (n : ℂ)^2) * Complex.I_sq
      rw [A, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_im, zero_mul, sub_zero]
    · rfl
  have he (n : ℤ) : f (-n) = f n := by
    simp only [f, Int.cast_neg, neg_sq, mul_neg, neg_mul, cos_neg]
  have hs : Summable (fun r : ℕ => f ((r+1 : ℕ) : ℤ)) :=
    hf.summable.comp_injective (show Function.Injective (fun r : ℕ => ((r+1 : ℕ) : ℤ)) from by
      intro a b hab
      change ((a+1 : ℕ) : ℤ) = ((b+1 : ℕ) : ℤ) at hab
      exact Nat.add_right_cancel (Int.ofNat_inj.mp hab))
  have hn : HasSum (fun r : ℕ => f (-((r+1 : ℕ) : ℤ))) (∑' r : ℕ, f ((r+1 : ℕ) : ℤ)) := by
    simpa only [he] using hs.hasSum
  have hs' := hs.hasSum.of_add_one_of_neg_add_one hn
  rw [hf.unique hs']
  simp only [f, Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, exp_zero, zero_mul, cos_zero, mul_one, Int.cast_natCast]
  ring

lemma theta_heat {q : ℝ} (hq : q ∈ Ioo 0 1) (b y : ℝ) :
    thetaThree ((b-y)*π/2) q - thetaThree ((b-y-2*b)*π/2) q = 4 * heat (-log q) b y := by
  have hT : 0 < -log q := neg_pos.mpr (log_neg hq.1 hq.2)
  have hs : Summable (fun r : ℕ => exp (log q * ((r+1 : ℕ) : ℝ)^2)) := by
    simpa using summable_exp_mode hT 0
  have hsc (v : ℝ) : Summable (fun r : ℕ => exp (log q * ((r+1 : ℕ) : ℝ)^2) * cos (2 * ((r+1 : ℕ) : ℝ) * v)) := by
    apply Summable.of_norm_bounded hs
    intro r
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  rw [theta_expansion hq.1 hq.2, theta_expansion hq.1 hq.2]
  unfold heat heatC
  rw [show ∀ a b : ℝ, 1 + 2 * a - (1 + 2 * b) = 2 * (a-b) by intros; ring]
  rw [← (hsc _).tsum_sub (hsc _), ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro r
  rw [neg_neg]
  rw [show 2 * ((r+1 : ℕ) : ℝ) * ((b-y)*π/2) = mode r * b - mode r * y by unfold mode; ring]
  rw [show 2 * ((r+1 : ℕ) : ℝ) * ((b-y-2*b)*π/2) = -(mode r * b + mode r * y) by unfold mode; ring]
  rw [cos_neg, cos_sub, cos_add]
  ring

lemma heat_reduce (T b : ℝ) : ∃ c ∈ Icc (0 : ℝ) 1, ∃ e : ℝ,
    heat T b = fun x => e * heat T c x := by
  let k : ℤ := ⌊b/2⌋
  let s := b - 2*(k : ℝ)
  have hs₀ : 0 ≤ s := by dsimp [s,k]; linarith [Int.floor_le (b/2)]
  have hs₂ : s < 2 := by dsimp [s,k]; linarith [Int.lt_floor_add_one (b/2)]
  have he (r : ℕ) : sin (mode r * b) = sin (mode r * s) := by
    rw [show mode r * b = mode r * s + ((r+1 : ℕ) * k : ℤ) * (2*π) by dsimp [s,mode]; push_cast; ring]
    exact sin_add_int_mul_two_pi _ _
  by_cases hs₁ : s ≤ 1
  · refine ⟨s, ⟨hs₀, hs₁⟩, 1, ?_⟩
    funext x
    simp only [one_mul, heat, heatC, he]
  · refine ⟨2-s, ⟨by linarith, by linarith⟩, -1, ?_⟩
    funext x
    simp only [heat, heatC, ← tsum_mul_left, he]
    apply tsum_congr
    intro r
    rw [show mode r * (2-s) = -(mode r * s) + ((r+1 : ℕ) : ℝ) * (2*π) by dsimp [mode]; ring]
    rw [sin_add_nat_mul_two_pi, sin_neg]
    ring

lemma affine_transport {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (a b c x : ℝ)
    (H : f'' ((b-x)/a) * f ((b-x)/a) ≤ (f' ((b-x)/a))^2) :
    let g := fun z => c * f ((b-z)/a)
    deriv (deriv g) x * g x ≤ (deriv g x)^2 := by
  dsimp
  let v := fun z => (b-z)/a
  have V (z : ℝ) : HasDerivAt v (-1/a) z := ((hasDerivAt_id z).const_sub b).div_const a
  have D : deriv (fun z => c * f (v z)) = fun z => (c*(-1/a)) * f' (v z) := by
    funext z
    convert (((h1 (v z)).comp z (V z)).const_mul c).deriv using 1 <;> first | rfl | ring
  change deriv (deriv (fun z => c * f (v z))) x * (c * f (v x)) ≤ (deriv (fun z => c * f (v z)) x)^2
  rw [D]
  have E := (((h2 (v x)).comp x (V x)).const_mul (c*(-1/a))).deriv
  change deriv (fun z => (c*(-1/a)) * f' (v z)) x = (c*(-1/a)) * (f'' (v x) * (-1/a)) at E
  rw [E]
  have HH := mul_le_mul_of_nonneg_left H (sq_nonneg (c*(-1/a)))
  linarith only [HH]

end OMA.S_mo_235496

open OMA.S_mo_235496

theorem OMA.solution : type_of% @OMA.S_mo_235496.main := by
  intro q l h hq hq' hl x hx
  let δ := h-l
  have hδ : 0 < δ := sub_pos.mpr hl
  let T := -log q
  have hT : 0 < T := neg_pos.mpr (log_neg hq hq')
  have hy : (h-x)/δ ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨div_pos (sub_pos.mpr hx.2) hδ, (div_lt_one hδ).mpr (sub_lt_sub_left hx.1 h)⟩
  obtain ⟨b, hb, e, he⟩ := heat_reduce T (h/δ)
  let f := thetaDifference l h q
  have hf : f = fun z => (4*e) * heat T b ((h-z)/δ) := by
    funext z
    have E := theta_heat (q := q) ⟨hq, hq'⟩ (h/δ) ((h-z)/δ)
    rw [show (h/δ-(h-z)/δ)*π/2 = z*π/(2*δ) by field_simp; ring,
        show (h/δ-(h-z)/δ-2*(h/δ))*π/2 = (z-2*h)*π/(2*δ) by field_simp; ring] at E
    change f z = _ at E
    rw [E]
    change 4 * heat T (h/δ) ((h-z)/δ) = _
    rw [he]
    ring
  change deriv (deriv f) x * f x ≤ (deriv f x)^2
  rw [hf]
  exact affine_transport (heat_deriv hT b) (heatD_deriv hT b) δ h (4*e) x (heat_lc hT hb hy)
