import OMAStatements.S_mo_296403

open MeasureTheory Set Filter intervalIntegral Asymptotics
open scoped BigOperators
namespace OMA.S_mo_296403

noncomputable def osc (r : ℤ) (x : ℝ) : ℂ := Real.fourierChar ((r : ℝ) * x)
noncomputable def poly (S : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) : ℂ := ∑ r ∈ S, c r * osc r x
noncomputable abbrev band (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
noncomputable abbrev den (r : ℤ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * r
noncomputable def saw (x : ℝ) : ℂ := (Int.fract x : ℝ)
noncomputable def box (a b : ℝ) : ℝ → ℂ := (Ico a b).indicator (fun _ => 1)
noncomputable def rate (R : ℕ) : ℝ := 1/((R : ℝ)+1)
lemma saw_on (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : saw x = (x : ℂ) := by rw [saw, Int.fract_eq_self.mpr hx]
lemma osc_exp (r : ℤ) (x : ℝ) : osc r x = Complex.exp (den r * (x : ℂ)) := by
  rw [osc, Real.fourierChar_apply]; push_cast; congr 1; ring
@[simp] lemma osc_zero (x : ℝ) : osc 0 x = 1 := by simp [osc_exp, den]
@[simp] lemma osc_at_zero (r : ℤ) : osc r 0 = 1 := by simp [osc_exp]
@[simp] lemma osc_norm (r : ℤ) (x : ℝ) : ‖osc r x‖ = 1 := Circle.norm_coe _
lemma osc_add (r s : ℤ) (x : ℝ) : osc (r+s) x = osc r x * osc s x := by
  unfold osc; rw [Int.cast_add, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
lemma osc_add_x (r : ℤ) (x y : ℝ) : osc r (x+y) = osc r x * osc r y := by
  unfold osc; rw [mul_add, AddChar.map_add_eq_mul, Circle.coe_mul]
@[simp] lemma osc_at_one (r : ℤ) : osc r 1 = 1 := by
  rw [osc_exp]; convert Complex.exp_int_mul_two_pi_mul_I r using 2 <;> push_cast <;> ring
lemma osc_neg (r : ℤ) (x : ℝ) : osc (-r) x = (starRingEnd ℂ) (osc r x) := by
  unfold osc; rw [Int.cast_neg, neg_mul, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
lemma osc_cont (r : ℤ) : Continuous (osc r) := by unfold osc; simp_rw [Real.fourierChar_apply]; fun_prop
lemma poly_cont (S : Finset ℤ) (c : ℤ → ℂ) : Continuous (poly S c) :=
  continuous_finsetSum _ (fun j _ => continuous_const.mul (osc_cont j))
lemma den_ne (r : ℤ) (hr : r ≠ 0) : den r ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hr)
lemma osc_int (r : ℤ) (hr : r ≠ 0) (a b : ℝ) :
    (∫ x in a..b, osc r x) = (osc r b - osc r a) / den r := by
  simp only [osc_exp]; exact integral_exp_mul_complex (den_ne r hr)
lemma osc_chord (x : ℝ) : ‖osc 1 x - 1‖ = ‖2 * Real.sin (Real.pi * x)‖ := by
  rw [osc_exp]
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * x)
  convert h using 3 <;> push_cast <;> ring
lemma zero_band (R : ℕ) : 0 ∈ band R := by simp
lemma card_band (R : ℕ) : (band R).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
lemma poly_single (S : Finset ℤ) (hs : 0 ∈ S) (d : ℂ) (x : ℝ) :
    poly S (fun j => if j = 0 then d else 0) x = d := by
  unfold poly; rw [Finset.sum_eq_single_of_mem 0 hs]
  · simp
  · intro j _ hj; simp [hj]
lemma poly_add (S : Finset ℤ) (c d : ℤ → ℂ) (x : ℝ) :
    poly S (fun j => c j + d j) x = poly S c x + poly S d x := by
  simp only [poly, add_mul, Finset.sum_add_distrib]
lemma poly_sub (S : Finset ℤ) (c d : ℤ → ℂ) (x : ℝ) :
    poly S (fun j => c j - d j) x = poly S c x - poly S d x := by
  simp only [poly, sub_mul, Finset.sum_sub_distrib]
lemma poly_mul (S : Finset ℤ) (c : ℤ → ℂ) (d : ℂ) (x : ℝ) :
    poly S (fun j => d * c j) x = d * poly S c x := by
  simp only [poly, mul_assoc, Finset.mul_sum]

noncomputable def geom (n : ℕ) (x : ℝ) : ℂ := ∑ j ∈ Finset.range n, osc j x
noncomputable def ker (n : ℕ) (x : ℝ) : ℝ := ‖geom n x‖ ^ 4
noncomputable def mass (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1/2, ker n x
noncomputable def mom (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1/2, x * ker n x
lemma ker_cont (n : ℕ) : Continuous (ker n) := ((continuous_finsetSum _ (fun j _ => osc_cont (j : ℕ))).norm).pow 4
lemma ker_nonneg (n : ℕ) (x : ℝ) : 0 ≤ ker n x := by unfold ker; positivity
lemma ker_flip (n : ℕ) (x : ℝ) : ker n (1 - x) = ker n x := by
  unfold ker
  have h : geom n (1-x) = (starRingEnd ℂ) (geom n x) := by
    unfold geom; rw [map_sum]; apply Finset.sum_congr rfl; intro j _
    rw [sub_eq_add_neg, osc_add_x, osc_at_one, one_mul, ← osc_neg]
    simp only [osc_exp, den, Complex.ofReal_neg, Int.cast_neg, mul_neg, neg_mul]
  rw [h, Complex.norm_conj]
lemma geom_le (n : ℕ) (x : ℝ) : ‖geom n x‖ ≤ n := by
  unfold geom; simpa using norm_sum_le (Finset.range n) (fun j => osc j x)
lemma geom_tail (n : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) : ‖geom n x‖ ≤ 1 / x := by
  have h₁ : 2*x ≤ Real.sin (Real.pi*x) := by
    have h := Real.mul_le_sin (x := Real.pi*x) (by positivity) (by nlinarith [Real.pi_pos])
    calc
      2*x = 2 / Real.pi * (Real.pi*x) := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := h
  have h₂ : 4*x ≤ ‖osc 1 x - 1‖ := by
    rw [osc_chord, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hp (j : ℕ) : osc j x = osc 1 x ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ, osc_add, ih, pow_succ]
  have he : geom n x * (osc 1 x - 1) = osc n x - 1 := by
    simp only [geom, hp]; exact geom_sum_mul _ _
  have h₃ := norm_sub_le (osc (n : ℤ) x) (1 : ℂ)
  rw [← he, norm_mul, osc_norm, norm_one] at h₃
  apply (le_div_iff₀ hx).mpr
  nlinarith [mul_le_mul_of_nonneg_left h₂ (norm_nonneg (geom n x))]
lemma geom_head (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : (n : ℝ) * x ≤ 1/16) : (n : ℝ)/2 ≤ ‖geom n x‖ := by
  have hj (j : ℕ) (hn : j ∈ Finset.range n) : ‖osc j x - 1‖ ≤ 1/2 := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * j * x)
    have he : osc (j : ℤ) x = Complex.exp (Complex.I * ((2 * Real.pi * j * x : ℝ) : ℂ)) := by
      rw [osc_exp]; unfold den; push_cast; congr 1; ring
    rw [← he, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    have hπ := Real.pi_lt_four
    have hn' : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hn).le
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hn' hx, mul_le_mul_of_nonneg_right hπ.le (show 0 ≤ (j : ℝ)*x by positivity)])
  have he : geom n x - (n : ℂ) = ∑ j ∈ Finset.range n, (osc j x - 1) := by simp [geom, Finset.sum_sub_distrib]
  have h := norm_sum_le (Finset.range n) (fun j => osc (j : ℤ) x - 1)
  rw [← he] at h
  have hh : ‖geom n x - (n : ℂ)‖ ≤ (n : ℝ)/2 := h.trans (by simpa [div_eq_mul_inv] using Finset.sum_le_sum hj)
  have ht := norm_sub_le (geom n x) (geom n x - (n : ℂ))
  rw [sub_sub_cancel, Complex.norm_natCast] at ht; linarith
lemma mass_lb (n : ℕ) (hn : 0 < n) : (n : ℝ)^3/256 ≤ mass n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let t : ℝ := 1/(16 * n)
  have ht : 0 ≤ t := by positivity
  have ht' : t ≤ 1/2 := by dsimp [t]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have h := integral_mono_on (μ := volume) ht (continuous_const.intervalIntegrable 0 t)
    ((ker_cont n).intervalIntegrable 0 t) (fun x (hx : x ∈ Icc 0 t) => show ((n : ℝ)/2)^4 ≤ ker n x from by
      unfold ker; gcongr
      apply geom_head n hx.1
      calc
        (n : ℝ)*x ≤ (n : ℝ)*t := by gcongr; exact hx.2
        _ = 1/16 := by dsimp [t]; field_simp)
  have hl : (∫ x in (0:ℝ)..t, ker n x) ≤ mass n :=
    integral_mono_interval (le_refl _) ht ht' (ae_of_all _ (ker_nonneg n)) ((ker_cont n).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const] at h
  have hh : (t - 0) • ((n : ℝ)/2)^4 = (n : ℝ)^3/256 := by dsimp [t]; field_simp; ring
  rw [hh] at h; exact h.trans hl
lemma mom_ub (n : ℕ) (hn : 2 ≤ n) : mom n ≤ (n : ℝ)^2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let t : ℝ := 1/(n : ℝ)
  have ht : 0 < t := by positivity
  have ht' : t ≤ 1/2 := by dsimp [t]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hi : Continuous (fun x : ℝ => x * ker n x) := continuous_id.mul (ker_cont n)
  have hi₁ : Continuous (fun x : ℝ => x * (n : ℝ)^4) := continuous_id.mul continuous_const
  have hb := integral_mono_on (μ := volume) ht.le (hi.intervalIntegrable _ _)
    (hi₁.intervalIntegrable 0 t) (fun x (hx : x ∈ Icc 0 t) =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (geom_le n x) 4) hx.1)
  rw [intervalIntegral.integral_mul_const, integral_id] at hb
  have he : (t ^ 2 - 0 ^ 2) / 2 * (n : ℝ)^4 = (n : ℝ)^2 / 2 := by dsimp [t]; field_simp; ring
  rw [he] at hb
  have hne : ∀ x ∈ uIcc t (1/2), x ≠ 0 := by
    rw [uIcc_of_le ht']; exact fun x hx => (ht.trans_le hx.1).ne'
  have hi' : IntervalIntegrable (fun x : ℝ => x ^ (-3 : ℤ)) volume t (1/2) :=
    (continuousOn_id.zpow₀ (-3 : ℤ) (fun x hx => Or.inl (hne x hx))).intervalIntegrable
  have hc := integral_mono_on (μ := volume) ht' (hi.intervalIntegrable _ _) hi' (fun x (hx : x ∈ Icc t (1/2)) => by
    have hx' := ht.trans_le hx.1
    calc
      x * ker n x ≤ x * (1/x)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (geom_tail n hx' hx.2) 4) hx'.le
      _ = x ^ (-3 : ℤ) := by rw [zpow_neg]; field_simp <;> ring)
  rw [integral_zpow (Or.inr ⟨by norm_num, fun h => hne 0 h rfl⟩)] at hc
  norm_num at hc
  have ht2 : t ^ 2 = ((n : ℝ)^2)⁻¹ := by dsimp [t]; rw [one_div, inv_pow]
  have htail : (∫ x in t..1/2, x * ker n x) ≤ (n : ℝ)^2/2 := by
    apply hc.trans
    rw [ht2, inv_inv]
    linarith
  unfold mom
  rw [← integral_add_adjacent_intervals (hi.intervalIntegrable 0 t) (hi.intervalIntegrable t (1/2))]
  linarith

abbrev quad := (ℕ × ℕ) × (ℕ × ℕ)
def qidx (q : quad) : ℤ := (q.1.1 : ℤ) - q.1.2 + q.2.1 - q.2.2
noncomputable def qset (n : ℕ) : Finset quad :=
    ((Finset.range n) ×ˢ (Finset.range n)) ×ˢ ((Finset.range n) ×ˢ (Finset.range n))
lemma ker_eq_sum (n : ℕ) (x : ℝ) : (ker n x : ℂ) = ∑ q ∈ qset n, osc (qidx q) x := by
  have he : (ker n x : ℂ) = (geom n x * (starRingEnd ℂ) (geom n x)) ^ 2 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, ker]; push_cast; ring
  rw [he, pow_two]
  have hh : geom n x * (starRingEnd ℂ) (geom n x) =
       ∑ q ∈ (Finset.range n ×ˢ Finset.range n), osc ((q.1 : ℤ) - q.2) x := by
    unfold geom
    rw [map_sum, Finset.sum_mul, Finset.sum_product]
    simp_rw [Finset.mul_sum, sub_eq_add_neg, osc_add, osc_neg]
  rw [hh, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [qset, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [show qidx (a,b) = ((a.1 : ℤ)-a.2) + ((b.1 : ℤ)-b.2) by unfold qidx; ring, osc_add]
lemma ker_is_poly (R n : ℕ) (hn : 2 * (n-1) ≤ R) :
    ∃ c : ℤ → ℂ, ∀ x, (ker n x : ℂ) = poly (band R) c x := by
  classical
  refine ⟨fun r => ((qset n).filter (fun q => qidx q = r)).card, fun x => ?_⟩
  rw [ker_eq_sum, poly]
  have h q (hq : q ∈ qset n) : qidx q ∈ band R := by
    simp only [qset, Finset.mem_product, Finset.mem_range] at hq
    simp only [band, Finset.mem_Icc, qidx]; omega
  rw [← Finset.sum_fiberwise_of_maps_to h (fun q => osc (qidx q) x)]
  apply Finset.sum_congr rfl
  intro r _
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro q hq
  rw [(Finset.mem_filter.mp hq).2]

lemma primitive_poly (R : ℕ) (K : ℝ → ℝ) (c : ℤ → ℂ)
    (hc : ∀ x, (K x : ℂ) = poly (band R) c x) (M : ℝ)
    (hM : (∫ x in (0:ℝ)..1, K x) = M) (hM' : M ≠ 0) :
    ∃ d : ℤ → ℂ, ∀ x, poly (band R) d x = ((1/2 + x - (∫ t in (0:ℝ)..x, K t)/M : ℝ) : ℂ) := by
  let e : ℤ → ℂ := fun r => if r = 0 then 0 else c r / den r
  have he (x : ℝ) : ((∫ t in (0:ℝ)..x, K t : ℝ) : ℂ) = c 0 * (x : ℂ) +
      (poly (band R) e x - ∑ r ∈ band R, e r) := by
    rw [← intervalIntegral.integral_ofReal, show (fun t => (K t : ℂ)) = poly (band R) c from funext hc]
    unfold poly
    rw [intervalIntegral.integral_finsetSum, ← Finset.sum_sub_distrib, ← poly_single (band R) (zero_band R) (c 0 * (x : ℂ)) x, poly, ← Finset.sum_add_distrib]
    · apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul]
      by_cases hj : j = 0
      · subst j; simp [e]
      · rw [osc_int j hj, osc_at_zero]
        simp only [e, hj, if_false, zero_mul, zero_add]
        ring
    · intro j _; exact (continuous_const.mul (osc_cont j)).intervalIntegrable _ _
  have h0 : c 0 = (M : ℂ) := by
    have h := he 1; simpa [hM, poly] using h.symm
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast hM'
  let d : ℤ → ℂ := fun r => (if r = 0 then (1/2 : ℂ) + (∑ j ∈ band R, e j) / M else 0) - (M : ℂ)⁻¹ * e r
  refine ⟨d, fun x => ?_⟩
  dsimp only [d]
  rw [poly_sub, poly_single _ (zero_band R), poly_mul]
  push_cast
  rw [he, h0]
  field_simp
  ring
lemma primitive_half (K : ℝ → ℝ) (hflip : ∀ x, K (1-x) = K x) :
    ∀ x : ℝ, (∫ t in (1-x)..1, K t) = ∫ t in (0:ℝ)..x, K t := by
  intro x
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := x) K 1
  simpa [hflip] using h.symm
lemma primitive_mass (K : ℝ → ℝ) (hK : Continuous K) (hflip : ∀ x, K (1-x) = K x) :
    (∫ x in (0:ℝ)..1, K x) = 2*(∫ x in (0:ℝ)..1/2, K x) := by
  have h := primitive_half K hflip (1/2)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at h
  rw [← integral_add_adjacent_intervals (hK.intervalIntegrable 0 (1/2)) (hK.intervalIntegrable (1/2) 1), h]
  ring
lemma primitive_bound (K : ℝ → ℝ) (hK : Continuous K) (hflip : ∀ x, K (1-x) = K x)
    (hnon : ∀ x, 0 ≤ K x) (A : ℝ) (hA : (∫ t in (0:ℝ)..1/2, K t) = A) (hpos : 0 < A) :
    (∫ x in (0:ℝ)..1, ‖saw x - ((1/2 + x - (∫ t in (0:ℝ)..x, K t)/(2*A) : ℝ) : ℂ)‖) =
      (∫ t in (0:ℝ)..1/2, t * K t) / A := by
  let I : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, K t
  have hI (a b : ℝ) : I a + (∫ t in a..b, K t) = I b :=
    integral_add_adjacent_intervals (hK.intervalIntegrable _ _) (hK.intervalIntegrable _ _)
  have hM : I 1 = 2*A := (primitive_mass K hK hflip).trans (by rw [hA])
  change I (1/2) = A at hA
  have hIflip (x : ℝ) : I (1-x) = 2*A - I x := by
    have h := hI (1-x) 1
    have h' : (∫ t in (1-x)..1, K t) = I x := primitive_half K hflip x
    rw [h',hM] at h; linarith
  have hsub (x : ℝ) : |I (1-x)/(2*A) - 1/2| = |I x/(2*A) - 1/2| := by
    rw [hIflip, show (2*A-I x)/(2*A)-1/2 = -(I x/(2*A)-1/2) by field_simp; ring, abs_neg]
  rw [integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1) (g := fun x => |I x/(2*A)-1/2|)]
  · have hIcont : Continuous I := continuous_primitive (μ := volume) (fun a b => hK.intervalIntegrable a b) 0
    have hcont : Continuous (fun x => |I x/(2*A)-1/2|) := ((hIcont.div_const _).sub continuous_const).abs
    have hhalf := primitive_half (fun x => |I x/(2*A)-1/2|) hsub (1/2)
    rw [show (1:ℝ)-1/2=1/2 by norm_num] at hhalf
    rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (1/2)) (hcont.intervalIntegrable (1/2) 1), hhalf, ← two_mul]
    have he : (∫ x in (0:ℝ)..1/2, |I x/(2*A)-1/2|) = (∫ x in (0:ℝ)..1/2, (∫ t in x..1/2, K t)) / (2*A) := by
      rw [← intervalIntegral.integral_div]
      apply integral_congr
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
      intro x hx
      have h₁ := hI x (1/2)
      have h₂ : 0 ≤ ∫ t in x..1/2, K t := integral_nonneg hx.2 (fun t _ => hnon t)
      have h₃ : I x/(2*A)-1/2 = -(∫ t in x..1/2, K t)/(2*A) := by field_simp; linarith
      dsimp only
      rw [h₃, neg_div, abs_neg, abs_of_nonneg (div_nonneg h₂ (by positivity))]
    rw [he]
    have hd (x : ℝ) : HasDerivAt (fun x => x * (I x - A)) (I x - A + x * K x) x := by
      have h₁ : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have h₂ : HasDerivAt (fun t => I t - A) (K x) x := (hK.integral_hasStrictDerivAt 0 x).hasDerivAt.sub_const A
      apply (h₁.mul h₂).congr_deriv
      ring
    have hi₁ : IntervalIntegrable (fun x => I x - A) volume 0 (1/2) := (hIcont.sub continuous_const).intervalIntegrable _ _
    have hi₂ : IntervalIntegrable (fun x => x * K x) volume 0 (1/2) := (continuous_id.mul hK).intervalIntegrable _ _
    have h := integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hi₁.add hi₂)
    rw [hA, sub_self, mul_zero, zero_mul, sub_zero, integral_add hi₁ hi₂] at h
    have ht : (∫ x in (0:ℝ)..1/2, ∫ t in x..1/2, K t) = -(∫ x in (0:ℝ)..1/2, (I x - A)) := by
      rw [← intervalIntegral.integral_neg]
      apply integral_congr
      intro x _
      have hh := hI x (1/2)
      dsimp only; linarith
    rw [ht]
    field_simp
    linarith
  · intro x hx
    dsimp only
    rw [saw_on x ⟨hx.1.le, hx.2⟩, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    change |x - (1/2 + x - I x/(2*A))| = _
    congr 1
    ring
lemma saw_upper : ∀ᶠ R in atTop, ∃ c, approximationError saw (band R) c ≤ 512 * rate R := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with R hR
  let n := R/2+1
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm := mass_lb n (by omega)
  have hpos : 0 < mass n := lt_of_lt_of_le (by positivity) hm
  obtain ⟨c,hc⟩ := ker_is_poly R n (by dsimp [n]; omega)
  obtain ⟨d,hd⟩ := primitive_poly R _ c hc (2*mass n) (primitive_mass _ (ker_cont n) (ker_flip n)) (by positivity)
  refine ⟨d, ?_⟩
  change (∫ x in (0:ℝ)..1, ‖saw x - poly (band R) d x‖) ≤ _
  simp_rw [hd]
  rw [primitive_bound _ (ker_cont n) (ker_flip n) (ker_nonneg n) (mass n) rfl hpos]
  change mom n / mass n ≤ _
  have h : mom n / mass n ≤ 256 / (n : ℝ) := by
    apply (div_le_iff₀ hpos).mpr
    refine (mom_ub n hn).trans ?_
    calc
      (n : ℝ)^2 = (256 / (n : ℝ)) * ((n : ℝ)^3/256) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have hnr : (R : ℝ)+1 ≤ 2*(n : ℝ) := by exact_mod_cast (show R+1 ≤ 2*n by dsimp [n]; omega)
  refine h.trans ?_
  unfold rate
  rw [mul_one_div]
  apply (div_le_div_iff₀ hn' (by positivity)).mpr
  linarith

lemma saw_per : Function.Periodic saw 1 := by intro x; simp [saw, Int.fract_add_one]
lemma saw_meas : Measurable saw := by
  unfold saw Int.fract
  exact Complex.continuous_ofReal.measurable.comp (measurable_id.sub ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp Int.measurable_floor))
lemma saw_norm_le (x : ℝ) : ‖saw x‖ ≤ 1 := by
  rw [saw, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
  exact (Int.fract_lt_one x).le
lemma int_bounded {f : ℝ → ℂ} (hf : Measurable f) (h : ∀ x, ‖f x‖ ≤ 1) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := (1:ℝ)) (μ := volume) (s := uIoc a b) (by rw [Real.volume_uIoc]; simp)).mono' hf.aestronglyMeasurable (ae_of_all _ h)
lemma box_int (a b : ℝ) : IntervalIntegrable (box a b) volume 0 1 := by
  apply int_bounded (measurable_const.indicator measurableSet_Ico)
  intro x; by_cases h : x ∈ Ico a b <;> simp [box,h]
lemma saw_shift (a x : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    saw (x-a) = ((x-a + if x < a then 1 else 0 : ℝ) : ℂ) := by
  split_ifs with h
  · rw [← saw_per (x-a), saw_on]
    exact ⟨by linarith [ha.2,hx.1], by linarith⟩
  · rw [saw_on, add_zero]
    exact ⟨by linarith, by linarith [hx.2,ha.1]⟩
lemma box_eq (a b x : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hx : x ∈ Ico (0:ℝ) 1) :
    box a b x = (↑(b-a) : ℂ) + saw (x-b) - saw (x-a) := by
  rw [saw_shift b x ⟨ha.trans hab,hb⟩ hx, saw_shift a x ⟨ha,hab.trans hb⟩ hx]
  unfold box
  by_cases hxa : x < a
  · rw [indicator_of_notMem (fun h : x ∈ Ico a b => (not_le_of_gt hxa) h.1)]
    simp only [hxa, hxa.trans_le hab, if_true]
    push_cast; ring
  · by_cases hxb : x < b
    · rw [indicator_of_mem (show x ∈ Ico a b from ⟨le_of_not_gt hxa,hxb⟩)]
      simp only [hxa,hxb,if_true,if_false]
      push_cast; ring
    · rw [indicator_of_notMem (fun h : x ∈ Ico a b => hxb h.2)]
      simp only [hxa,hxb,if_false]
      push_cast; ring
lemma poly_periodic (S : Finset ℤ) (c : ℤ → ℂ) : Function.Periodic (poly S c) 1 := by
  intro x; simp only [poly, osc_add_x, osc_at_one, mul_one]
lemma poly_shift (S : Finset ℤ) (c : ℤ → ℂ) (a x : ℝ) :
    poly S (fun r => c r * osc r (-a)) x = poly S c (x-a) := by
  unfold poly
  simp only [sub_eq_add_neg, osc_add_x]
  apply Finset.sum_congr rfl
  intro r _; ring
lemma box_upper (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∀ᶠ R in atTop, ∃ c, approximationError (box a b) (band R) c ≤ 1024 * rate R := by
  filter_upwards [saw_upper] with R hR
  obtain ⟨c,hc⟩ := hR
  let d : ℤ → ℂ := fun r => (if r = 0 then (↑(b-a) : ℂ) else 0) + (c r * osc r (-b) - c r * osc r (-a))
  refine ⟨d, ?_⟩
  change (∫ x in (0:ℝ)..1, ‖box a b x - poly (band R) d x‖) ≤ _
  let e : ℝ → ℂ := fun x => saw x - poly (band R) c x
  have hp : Function.Periodic (fun x => ‖e x‖) 1 := by
    intro x
    change ‖saw (x+1) - poly (band R) c (x+1)‖ = ‖saw x - poly (band R) c x‖
    rw [saw_per x, poly_periodic _ _ x]
  have hs (t : ℝ) : (∫ x in (0:ℝ)..1, ‖e (x-t)‖) = approximationError saw (band R) c := by
    change _ = (∫ x in (0:ℝ)..1, ‖e x‖)
    rw [integral_comp_sub_right (fun x => ‖e x‖)]
    simpa [show (1:ℝ)-t = 0-t+1 by ring] using hp.intervalIntegral_add_eq (0-t) 0
  have hi (t : ℝ) : IntervalIntegrable (fun x => e (x-t)) volume 0 1 := by
    apply IntervalIntegrable.sub
    · exact int_bounded (saw_meas.comp (measurable_id.sub_const t)) (fun x => saw_norm_le (x-t)) _ _
    · exact ((poly_cont _ _).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  rw [integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1) (g := fun x => ‖e (x-b) - e (x-a)‖)]
  · have hh := integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1) (((hi b).sub (hi a)).norm)
        ((hi b).norm.add (hi a).norm) (fun x _ => norm_sub_le (e (x-b)) (e (x-a)))
    refine hh.trans ?_
    rw [integral_add (hi b).norm (hi a).norm, hs, hs]
    linarith
  · intro x hx
    dsimp only [d]
    rw [box_eq a b x ha hab hb ⟨hx.1.le,hx.2⟩, poly_add, poly_single _ (zero_band R), poly_sub, poly_shift, poly_shift]
    congr 1
    dsimp [e]
    ring

noncomputable def coeff (f : ℝ → ℂ) (r : ℤ) : ℂ := ∫ x in (0 : ℝ)..1, f x * osc r x
lemma osc_orth (r : ℤ) (hr : r ≠ 0) : (∫ x in (0 : ℝ)..1, osc r x) = 0 := by simp [osc_int r hr]
lemma coeff_poly_zero (S : Finset ℤ) (c : ℤ → ℂ) (r : ℤ) (hr : -r ∉ S) : coeff (poly S c) r = 0 := by
  unfold coeff poly
  simp_rw [Finset.sum_mul, mul_assoc, ← osc_add]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro j hj
    rw [intervalIntegral.integral_const_mul, osc_orth, mul_zero]
    intro h; apply hr; rwa [show -r = j by omega]
  · intro j _; exact (continuous_const.mul (osc_cont _)).intervalIntegrable _ _
lemma error_lower (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1)
    (S : Finset ℤ) (c : ℤ → ℂ) (r : ℤ) (hr : -r ∉ S) :
    ‖coeff f r‖ ≤ approximationError f S c := by
  have hi : IntervalIntegrable (fun x => f x * osc r x) volume 0 1 := hf.mul_continuousOn (osc_cont r).continuousOn
  have hj : IntervalIntegrable (fun x => poly S c x * osc r x) volume 0 1 := ((poly_cont S c).mul (osc_cont r)).intervalIntegrable _ _
  have he : (∫ x in (0 : ℝ)..1, (f x - poly S c x) * osc r x) = coeff f r := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hi hj]
    change coeff f r - coeff (poly S c) r = _
    rw [coeff_poly_zero S c r hr, sub_zero]
  change _ ≤ (∫ x in (0:ℝ)..1, ‖f x - poly S c x‖)
  rw [← he]
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun x => (f x - poly S c x) * osc r x) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [norm_mul, osc_norm, mul_one] using h
lemma osc_deriv (r : ℤ) (x : ℝ) : HasDerivAt (osc r) (den r * osc r x) x := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (den r * z)) (Complex.exp (den r * (x : ℂ)) * den r) (x : ℂ) :=
    (Complex.hasDerivAt_exp _).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul (den r)) |>.congr_deriv (by simp)
  have he : (fun y : ℝ => Complex.exp (den r * (y : ℂ))) = osc r := funext (fun y => (osc_exp r y).symm)
  rw [osc_exp, mul_comm (den r), ← he]
  exact h.comp_ofReal
lemma hor (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
  have he : (⇑Complex.ofRealCLM : ℝ → ℂ) = (fun t : ℝ => (t : ℂ)) := funext Complex.ofRealCLM_apply
  rw [← he]
  exact Complex.ofRealCLM.hasDerivAt
lemma coeff_saw (r : ℤ) (hr : r ≠ 0) : coeff saw r = 1 / den r := by
  unfold coeff
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1) (g := fun x : ℝ => (x : ℂ) * osc r x) (fun x hx => by dsimp only; rw [saw_on x ⟨hx.1.le, hx.2⟩])]
  have h (x : ℝ) : HasDerivAt (fun t : ℝ => (t - 1 / den r) * osc r t / den r) ((x : ℂ) * osc r x) x := by
    apply (((hor x).sub_const (1 / den r)).mul (osc_deriv r x) |>.div_const (den r)).congr_deriv
    field_simp [den_ne r hr]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) ((Complex.continuous_ofReal.mul (osc_cont r)).intervalIntegrable _ _)]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, osc_at_one, osc_at_zero, mul_one, zero_sub]
  ring
lemma box_coeff (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (r : ℤ) (hr : r ≠ 0) :
    coeff (box a b) r = (osc r b - osc r a) / den r := by
  unfold coeff
  rw [← osc_int r hr, integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_of_le hab]
  have he : (fun x => box a b x * osc r x) = (Ico a b).indicator (osc r) := by
    funext x; by_cases h : x ∈ Ico a b <;> simp [box,h]
  rw [he, MeasureTheory.integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
  have hj : (Ico a b ∩ Ioc (0:ℝ) 1 : Set ℝ) =ᵐ[(volume : Measure ℝ)] Ioc a b := by
    have hae (u : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ u := by rw [ae_iff]; simp
    filter_upwards [hae a,hae b] with x hxa hxb
    change (x ∈ (Ico a b ∩ Ioc (0:ℝ) 1 : Set ℝ)) = (x ∈ Ioc a b)
    apply propext
    simp only [mem_inter_iff, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,_⟩; exact ⟨lt_of_le_of_ne h₁ hxa.symm,h₂.le⟩
    · rintro ⟨h₁,h₂⟩; exact ⟨⟨h₁.le,lt_of_le_of_ne h₂ hxb⟩, ha.trans_lt h₁,h₂.trans hb⟩
  rw [Measure.restrict_congr_set hj]
lemma box_positive (a b : ℝ) (h : 0 < b-a) (h' : b-a < 1) : 0 < ‖osc 1 b - osc 1 a‖ := by
  have hh : osc 1 b - osc 1 a = osc 1 a * (osc 1 (b-a) - 1) := by
    rw [mul_sub, mul_one, ← osc_add_x, show a+(b-a)=b by ring]
  rw [hh, norm_mul, osc_norm, one_mul, osc_chord]
  have hs := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * (b-a)) (by positivity) (by nlinarith [Real.pi_pos])
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  positivity
lemma chord_pair (a b : ℝ) (r : ℤ) :
    ‖osc 1 b - osc 1 a‖ ≤ ‖osc r b - osc r a‖ + ‖osc (r+1) b - osc (r+1) a‖ := by
  have h := norm_add_le ((osc r a - osc r b) * osc 1 b) (osc (r+1) b - osc (r+1) a)
  have he : (osc r a - osc r b) * osc 1 b + (osc (r+1) b - osc (r+1) a) = osc r a * (osc 1 b - osc 1 a) := by rw [osc_add r 1 b, osc_add r 1 a]; ring
  rw [he, norm_mul, osc_norm, one_mul, norm_mul, osc_norm, mul_one, norm_sub_rev (osc r a)] at h
  exact h
lemma missing_pair (R : ℕ) (S : Finset ℤ) (hs : S.card = 2*R+1) :
    ∃ r : ℤ, 0 < r ∧ r+1 ≤ 4*((R : ℤ)+1) ∧ -r ∉ S ∧ -(r+1) ∉ S := by
  let F := S.image (fun z : ℤ => (-z-1)/2)
  let B := Finset.Icc (0 : ℤ) (2 * (R : ℤ)+1)
  have hc : F.card < B.card := by
    have h := Finset.card_image_le (s := S) (f := fun z : ℤ => (-z-1)/2)
    change F.card ≤ S.card at h
    rw [hs] at h
    dsimp only [B]; rw [Int.card_Icc]; omega
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp (fun h => (not_le_of_gt hc) (Finset.card_le_card h))
  simp only [B, Finset.mem_Icc] at hj
  refine ⟨2*j+1, by omega, by omega, ?_, ?_⟩
  all_goals
    intro hh
    apply hj'
    apply Finset.mem_image.mpr
    exact ⟨_, hh, by omega⟩
lemma den_bound (r : ℤ) (R : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 4*((R:ℤ)+1)) :
    ‖den r‖ ≤ (8*Real.pi) * ((R : ℝ)+1) := by
  have h : (r : ℝ) ≤ 4*((R : ℝ)+1) := by exact_mod_cast hr'
  have hn : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  simp only [den, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, Complex.norm_intCast, abs_of_nonneg hn]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
lemma lower_of_coeff_pair (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (δ : ℝ)
    (hl : ∀ r : ℤ, 0 < r → δ ≤ ‖den r * coeff f r‖ + ‖den (r+1) * coeff f (r+1)‖)
    (R : ℕ) (S : Finset ℤ) (hs : S.card = 2*R+1) (c : ℤ → ℂ) :
    (δ / (16*Real.pi))*rate R ≤ approximationError f S c := by
  obtain ⟨r,hr,hR,hm,hm'⟩ := missing_pair R S hs
  have ha := error_lower f hf S c r hm
  have hb := error_lower f hf S c (r+1) hm'
  have h := hl r hr
  have h₁ := mul_le_mul (den_bound r R hr.le (by omega)) ha (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (den_bound (r+1) R (by omega) hR) hb (norm_nonneg _) (by positivity)
  rw [norm_mul (den r), norm_mul (den (r+1))] at h
  unfold rate
  rw [div_mul_div_comm, mul_one]
  apply (div_le_iff₀ (by positivity : 0 < 16*Real.pi*((R : ℝ)+1))).mpr
  linarith
lemma saw_pair (r : ℤ) (hr : 0 < r) : (1 : ℝ) ≤ ‖den r * coeff saw r‖ + ‖den (r+1) * coeff saw (r+1)‖ := by
  have hh (j : ℤ) (hj : j ≠ 0) : den j * coeff saw j = 1 := by
    rw [coeff_saw j hj]; field_simp [den_ne j hj]
  rw [hh r (by omega), hh (r+1) (by omega)]
  norm_num
lemma box_pair (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (r : ℤ) (hr : 0 < r) :
    ‖osc 1 b - osc 1 a‖ ≤ ‖den r * coeff (box a b) r‖ + ‖den (r+1) * coeff (box a b) (r+1)‖ := by
  have hh (j : ℤ) (hj : j ≠ 0) : den j * coeff (box a b) j = osc j b - osc j a := by
    rw [box_coeff a b ha hab hb j hj]; field_simp [den_ne j hj]
  rw [hh r (by omega), hh (r+1) (by omega)]
  exact chord_pair a b r

lemma error_nonneg (f : ℝ → ℂ) (S : Finset ℤ) (c : ℤ → ℂ) : 0 ≤ approximationError f S c :=
  intervalIntegral.integral_nonneg (by norm_num) (fun x _ => norm_nonneg _)
lemma best_bounds (f : ℝ → ℂ) (R : ℕ) (A : ℝ)
    (hl : ∀ S : Finset ℤ, S.card = 2*R+1 → ∀ c, A ≤ approximationError f S c) :
    A ≤ sparseError f R ∧ sparseError f R ≤ degreeError f R ∧
      ∀ c, degreeError f R ≤ approximationError f (band R) c := by
  have hnon : {d : ℝ | ∃ c, d = approximationError f (band R) c}.Nonempty := ⟨_, fun _ => 0, rfl⟩
  have hnon' : {d : ℝ | ∃ (S : Finset ℤ) (c : ℤ → ℂ), S.card = 2*R+1 ∧ d = approximationError f S c}.Nonempty :=
    ⟨_, band R, fun _ => 0, card_band R, rfl⟩
  have hh : BddBelow {d : ℝ | ∃ (S : Finset ℤ) (c : ℤ → ℂ), S.card = 2*R+1 ∧ d = approximationError f S c} := by
    refine ⟨0, ?_⟩; rintro d ⟨S,c,_,rfl⟩; apply error_nonneg
  have hh' : BddBelow {d : ℝ | ∃ c, d = approximationError f (band R) c} := by
    refine ⟨0, ?_⟩; rintro d ⟨c,rfl⟩; apply error_nonneg
  refine ⟨le_csInf hnon' ?_, le_csInf hnon ?_, fun c => csInf_le hh' ⟨c,rfl⟩⟩
  · rintro d ⟨S,c,hS,rfl⟩; exact hl S hS c
  · rintro d ⟨c,rfl⟩; exact csInf_le hh ⟨band R,c,card_band R,rfl⟩
lemma theta_core (g : ℕ → ℝ) {L U : ℝ} (hL : 0 < L)
    (hl : ∀ R, L * rate R ≤ g R) (hu : ∀ᶠ R in atTop, g R ≤ U * rate R) :
    g =Θ[atTop] rate := by
  have hr (R : ℕ) : 0 < rate R := by unfold rate; positivity
  have hg (R : ℕ) : 0 ≤ g R := (mul_pos hL (hr R)).le.trans (hl R)
  refine ⟨IsBigO.of_bound U ?_, IsBigO.of_bound L⁻¹ ?_⟩
  · filter_upwards [hu] with R hR
    simpa [Real.norm_eq_abs, abs_of_nonneg (hg R), abs_of_nonneg (hr R).le] using hR
  · apply Eventually.of_forall
    intro R
    rw [Real.norm_of_nonneg (hr R).le, Real.norm_of_nonneg (hg R), ← div_eq_inv_mul, le_div_iff₀ hL]
    simpa [mul_comm] using hl R
lemma theta_best (f : ℝ → ℂ) {L U : ℝ} (hL : 0 < L)
    (hl : ∀ R (S : Finset ℤ), S.card = 2*R+1 → ∀ c, L * rate R ≤ approximationError f S c)
    (hu : ∀ᶠ R in atTop, ∃ c, approximationError f (band R) c ≤ U * rate R) :
    degreeError f =Θ[atTop] rate ∧ sparseError f =Θ[atTop] rate := by
  have hb R := best_bounds f R (L * rate R) (hl R)
  have hd : ∀ᶠ R in atTop, degreeError f R ≤ U * rate R := by
    filter_upwards [hu] with R hR
    obtain ⟨c,hc⟩ := hR
    exact ((hb R).2.2 c).trans hc
  refine ⟨theta_core _ hL (fun R => (hb R).1.trans (hb R).2.1) hd, theta_core _ (U := U) hL (fun R => (hb R).1) ?_⟩
  filter_upwards [hd] with R hR using (hb R).2.1.trans hR
lemma approximation_ae {f g : ℝ → ℂ} (h : f =ᵐ[(volume : Measure ℝ)] g) (S : Finset ℤ) (c : ℤ → ℂ) :
    approximationError f S c = approximationError g S c := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h] with x hx _
  change f x = g x at hx
  rw [hx]
lemma degree_ae {f g : ℝ → ℂ} (h : f =ᵐ[(volume : Measure ℝ)] g) : degreeError f = degreeError g := by
  funext R; unfold degreeError; simp_rw [approximation_ae h]
lemma sparse_ae {f g : ℝ → ℂ} (h : f =ᵐ[(volume : Measure ℝ)] g) : sparseError f = sparseError g := by
  funext R; unfold sparseError; simp_rw [approximation_ae h]
lemma interval_endpoints (I : Set ℝ) (hI : I.OrdConnected) (hsub : I ⊆ Icc 0 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ Ioo a b ⊆ I ∧ I ⊆ Icc a b := by
  by_cases he : I.Nonempty
  · have hl : BddBelow I := ⟨0, fun x hx => (hsub hx).1⟩
    have hh : BddAbove I := ⟨1, fun x hx => (hsub hx).2⟩
    refine ⟨sInf I, sSup I, le_csInf he (fun x hx => (hsub hx).1), csInf_le_csSup he hl hh,
      csSup_le he (fun x hx => (hsub hx).2), ?_, fun x hx => ⟨csInf_le hl hx, le_csSup hh hx⟩⟩
    intro x hx
    obtain ⟨u,hu,hux⟩ := exists_lt_of_csInf_lt he hx.1
    obtain ⟨v,hv,hxv⟩ := exists_lt_of_lt_csSup he hx.2
    exact Set.Icc_subset I hu hv (show x ∈ Icc u v from ⟨hux.le,hxv.le⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at he; subst I
    exact ⟨0,0,le_rfl,le_rfl,by norm_num,by simp,by simp⟩
lemma endpoints_ae (I : Set ℝ) {a b : ℝ} (hi : Ioo a b ⊆ I) (hj : I ⊆ Icc a b) :
    (I.indicator fun _ => (1:ℂ)) =ᵐ[(volume : Measure ℝ)] box a b := by
  classical
  have hae (u : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ u := by rw [ae_iff]; simp
  filter_upwards [hae a, hae b] with x ha hb
  have he : x ∈ I ↔ x ∈ Ico a b := by
    constructor
    · intro h; exact ⟨(hj h).1, lt_of_le_of_ne (hj h).2 hb⟩
    · intro h; exact hi ⟨lt_of_le_of_ne h.1 ha.symm,h.2⟩
  by_cases h : x ∈ I
  · rw [indicator_of_mem h, box, indicator_of_mem (he.mp h)]
  · rw [indicator_of_notMem h, box, indicator_of_notMem (mt he.mpr h)]
lemma endpoints_len (I : Set ℝ) {a b : ℝ} (hab : a ≤ b) (hi : Ioo a b ⊆ I) (hj : I ⊆ Icc a b) :
    (volume : Measure ℝ).real I = b-a := by
  have he : (volume : Measure ℝ) I = ENNReal.ofReal (b-a) := by
    apply le_antisymm
    · exact (measure_mono hj).trans_eq Real.volume_Icc
    · exact Real.volume_Ioo.symm.trans_le (measure_mono hi)
  exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_ofReal (sub_nonneg.mpr hab))
lemma best_zero (f : ℝ → ℂ) (d : ℂ) (hf : ∀ x ∈ Ioo (0:ℝ) 1, f x = d) (R : ℕ) :
    degreeError f R = 0 ∧ sparseError f R = 0 := by
  have h := best_bounds f R 0 (fun S _ c => error_nonneg f S c)
  let c : ℤ → ℂ := fun r => if r = 0 then d else 0
  have hz : approximationError f (band R) c = 0 := by
    change (∫ x in (0:ℝ)..1, ‖f x - poly (band R) c x‖) = 0
    rw [integral_congr_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1) (g := fun _ => 0)]
    · simp
    · intro x hx
      dsimp only [c]
      rw [poly_single _ (zero_band R), hf x hx, sub_self, norm_zero]
  have hd := (h.2.2 c).trans_eq hz
  exact ⟨le_antisymm hd (h.1.trans h.2.1), le_antisymm (h.2.1.trans hd) h.1⟩

end OMA.S_mo_296403

open OMA.S_mo_296403

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  constructor
  · intro I hI hsub
    obtain ⟨a,b,ha,hab,hb,hi,hj⟩ := interval_endpoints I hI hsub
    dsimp only
    rw [degree_ae (endpoints_ae I hi hj), sparse_ae (endpoints_ae I hi hj), endpoints_len I hab hi hj]
    constructor
    · rintro ⟨hl,hu⟩
      exact theta_best (box a b) (div_pos (box_positive a b hl hu) (by positivity))
        (lower_of_coeff_pair _ (box_int a b) _ (box_pair a b ha hab hb)) (box_upper a b ha hab hb)
    · intro h R
      rcases h with h | h
      · have he : b = a := by linarith
        subst b
        exact best_zero (box a a) 0 (by intro x hx; simp [box]) R
      · have he : a = 0 := by linarith
        have he' : b = 1 := by linarith
        subst a; subst b
        exact best_zero (box 0 1) 1 (by intro x hx; exact indicator_of_mem (show x ∈ Ico 0 1 from ⟨hx.1.le,hx.2⟩) _) R
  · exact theta_best saw (div_pos (by norm_num : (0:ℝ) < 1) (by positivity))
      (lower_of_coeff_pair _ (int_bounded saw_meas saw_norm_le 0 1) _ saw_pair) saw_upper
