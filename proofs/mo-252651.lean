import OMAStatements.S_mo_252651

open MeasureTheory Set Filter Metric MvPolynomial
open scoped Topology ContDiff Convolution
namespace OMA.S_mo_252651

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev P (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℝ
noncomputable def mon {n : ℕ} (b : Fin n → ℕ) (x : V n) : ℝ := ∏ r, x r ^ b r
noncomputable def wf {n : ℕ} (m : ℕ) (c : ℝ) (y : V n) := Real.exp (-(c * ‖y‖^(2*m)))

lemma norm_sq {n : ℕ} (x : V n) : ‖x‖ ^ 2 = ∑ r, x r ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x

lemma gamma_radial (s p : ℝ) (hs : 0 < s) (hp : 0 < p) :
    (∫ r : ℝ in Ioi 0, r ^ (s - 1) * Real.exp (-r ^ p)) = Real.Gamma (s / p) / p := by
  apply (eq_div_iff hp.ne').2
  rw [mul_comm, ← integral_const_mul, Real.Gamma_eq_integral (div_pos hs hp)]
  rw [← integral_comp_rpow_Ioi (fun r : ℝ => Real.exp (-r) * r ^ (s / p - 1)) hp.ne']
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have h : 0 < r := hr
  simp only [abs_of_pos hp, smul_eq_mul]
  rw [← Real.rpow_mul h.le]
  have H : p - 1 + p * (s / p - 1) = s - 1 := by field_simp; ring
  rw [← H, Real.rpow_add h]
  ring

lemma mon_smul {n : ℕ} (b : Fin n → ℕ) (t : ℝ) (w : V n) :
    mon b (t • w) = t ^ (∑ i, b i) * mon b w := by
  rw [← Finset.prod_pow_eq_pow_sum]
  simp [mon, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]

lemma polar_factor {n : ℕ} (hn : 0 < n) (b : Fin n → ℕ) (f : ℝ → ℝ) :
    (∫ x : V n, mon b x * f ‖x‖) =
      (∫ w : sphere (0 : V n) 1, mon b w.val ∂(volume : Measure (V n)).toSphere) *
      ∫ r : ℝ in Ioi 0, r ^ (n - 1 + ∑ i, b i) * f r := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  let μ : Measure (V n) := volume
  let g (z : sphere (0 : V n) 1 × Ioi (0 : ℝ)) := mon b z.1.val * (z.2.val ^ (∑ i, b i) * f z.2.val)
  calc
    _ = ∫ x : ({(0 : V n)}ᶜ : Set (V n)), mon b x.val * f ‖x.val‖ ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton (0 : V n)).compl (fun x => mon b x * f ‖x‖), restrict_compl_singleton]
    _ = ∫ z, g z ∂μ.toSphere.prod (Measure.volumeIoiPow (n-1)) := by
      have M := μ.measurePreserving_homeomorphUnitSphereProd
      rw [finrank_euclideanSpace, Fintype.card_fin] at M
      rw [← M.integral_comp (Homeomorph.measurableEmbedding _) g]
      apply integral_congr_ae
      filter_upwards with x
      have H := homeomorphUnitSphereProd_symm_apply_coe (V n) ((homeomorphUnitSphereProd (V n)) x)
      simp only [Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_apply_snd_coe] at H
      dsimp only [g]
      rw [homeomorphUnitSphereProd_apply_snd_coe]
      nth_rw 1 [H]
      rw [mon_smul]
      ring
    _ = _ := by
      unfold g
      rw [integral_prod_mul (fun w : sphere (0 : V n) 1 => mon b w.val) (fun r : Ioi (0 : ℝ) => r.val ^ (∑ i, b i) * f r.val)]
      congr 1
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul (by fun_prop), integral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => Real.toNNReal (r^(n-1)) • (r ^ (∑ i, b i) * f r))]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _), smul_eq_mul, pow_add]
      ring

lemma radial_pow (n B m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (∫ r : ℝ in Ioi 0, r ^ (n - 1 + B) * Real.exp (-r ^ (2*m))) =
      Real.Gamma (((n : ℝ) + B) / (2*m)) / (2*m) := by
  have H := gamma_radial ((n : ℝ) + B) (2*m) (by positivity) (by positivity)
  rw [← H]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have hn' : ((n - 1 + B : ℕ) : ℝ) = (n : ℝ) + B - 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  have hm' : ((2*m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
  rw [← hn', ← hm', Real.rpow_natCast, Real.rpow_natCast]

lemma mom1 (b : ℕ) :
    (∫ x : ℝ, x^b * Real.exp (-x^2)) = if Even b then Real.Gamma ((b / 2 : ℕ) + (1/2 : ℝ)) else 0 := by
  let f (x : ℝ) := x^b * Real.exp (-x^2)
  have F : Integrable f := by
    simpa only [f, Real.rpow_natCast, one_mul, neg_mul] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num) (s := (b : ℝ)) (by bound)
  change ∫ x, f x = _
  rw [← integral_add_compl measurableSet_Ioi F, compl_Ioi, ← integral_comp_neg_Ioi 0 f]
  simp only [neg_zero]
  have E : ∀ x, f (-x) = (-1 : ℝ)^b * f x := by
    intro x
    dsimp only [f]
    rw [neg_sq, neg_eq_neg_one_mul x, mul_pow, mul_assoc]
  simp_rw [E, integral_const_mul]
  by_cases h : Even b
  · rw [if_pos h, h.neg_one_pow, one_mul]
    have H : (∫ x : ℝ in Ioi 0, f x) = Real.Gamma (((b : ℝ) + 1) / 2) / 2 := by
      simpa [f, Real.rpow_natCast] using gamma_radial ((b : ℝ) + 1) 2 (by positivity) (by norm_num)
    rw [H]
    have B : b = 2 * (b / 2) := by obtain ⟨c, hc⟩ := h; omega
    have C : (b : ℝ) = 2 * ((b / 2 : ℕ) : ℝ) := by exact_mod_cast B
    rw [show ((b : ℝ) + 1) / 2 = ((b / 2 : ℕ) : ℝ) + 1 / 2 by linarith]
    ring
  · rw [if_neg h, (Nat.not_even_iff_odd.mp h).neg_one_pow]
    ring

lemma momGaussian {n : ℕ} (b : Fin n → ℕ) :
    (∫ x : V n, mon b x * Real.exp (-‖x‖^2)) =
      ∏ r, if Even (b r) then Real.Gamma ((b r / 2 : ℕ) + (1/2 : ℝ)) else 0 := by
  have H := (PiLp.volume_preserving_toLp (Fin n)).integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun x : V n => mon b x * Real.exp (-‖x‖^2))
  rw [← H]
  have E (x : Fin n → ℝ) : mon b (WithLp.toLp 2 x) * Real.exp (-‖WithLp.toLp 2 x‖^2) =
      ∏ r, x r ^ b r * Real.exp (-x r ^ 2) := by
    rw [norm_sq, ← Finset.sum_neg_distrib, Real.exp_sum, mon, ← Finset.prod_mul_distrib]
  change (∫ x : Fin n → ℝ, mon b (WithLp.toLp 2 x) * Real.exp (-‖WithLp.toLp 2 x‖^2)) = _
  simp_rw [E]
  rw [integral_fintype_prod_volume_eq_prod (fun r x => x ^ b r * Real.exp (-x ^ 2))]
  simp_rw [mom1]

lemma moment {n : ℕ} (m : ℕ) (hm : 0 < m) (hn : 0 < n) (b : Fin n → ℕ) :
    (∫ x : V n, mon b x * Real.exp (-‖x‖^(2*m))) = momentWeight m b := by
  let A := ∫ w : sphere (0 : V n) 1, mon b w.val ∂(volume : Measure (V n)).toSphere
  let S : ℝ := (n : ℝ) + ((∑ r, b r : ℕ) : ℝ)
  have hs : 0 < S := by dsimp [S]; positivity
  have HE : (∫ x : V n, mon b x * Real.exp (-‖x‖^(2*m))) = A * (Real.Gamma (S / (2*m)) / (2*m)) :=
    (polar_factor hn b (fun r => Real.exp (-r^(2*m)))).trans (by rw [radial_pow n _ m hn hm])
  have HG : A * (Real.Gamma (S / 2) / 2) = ∏ r, if Even (b r) then Real.Gamma ((b r / 2 : ℕ) + (1/2 : ℝ)) else 0 := by
    rw [← momGaussian]
    have H := polar_factor hn b (fun r => Real.exp (-r^(2*1)))
    rw [radial_pow n _ 1 hn (by decide)] at H
    simpa [S, A] using H.symm
  rw [HE, momentWeight]
  split_ifs with h
  · dsimp only
    simp_rw [if_pos (h _)] at HG
    have hs' : S = n + 2 * ∑ r : Fin n, ((b r / 2 : ℕ) : ℝ) := by
      unfold S
      rw [Nat.cast_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      have H : b r = 2 * (b r / 2) := by obtain ⟨k, hk⟩ := h r; omega
      exact_mod_cast H
    have HE : S/2 = (n : ℝ)/2 + ∑ r : Fin n, ((b r / 2 : ℕ) : ℝ) := by rw [hs']; ring
    rw [← HE, ← HG, ← hs']
    have H₀ := (Real.Gamma_pos_of_pos (show 0 < S/2 by positivity)).ne'
    have Hm : (m : ℝ) ≠ 0 := by positivity
    field_simp
  · push Not at h
    obtain ⟨r, hr⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)] at HG
    have hpos : 0 < Real.Gamma (S/2) / 2 := by
      exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (by norm_num)
    rcases mul_eq_zero.mp HG with hA | hB
    · rw [hA, zero_mul]
    · exact (hpos.ne' hB).elim

lemma mon_le {n : ℕ} (b : Fin n → ℕ) (x : V n) : ‖mon b x‖ ≤ ‖x‖ ^ (∑ r, b r) := by
  rw [mon, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro r hr
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x r) _

lemma exp_bound (m d : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 ≤ r) :
    r ^ d * Real.exp (-(c * r ^ (2*m))) ≤ 1 + (d.factorial : ℝ) / c ^ d := by
  by_cases h : r ≤ 1
  · have h₁ : r^d ≤ 1 := pow_le_one₀ hr h
    have h₂ : Real.exp (-(c * r ^ (2*m))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc
      _ ≤ 1 * 1 := mul_le_mul h₁ h₂ (Real.exp_nonneg _) zero_le_one
      _ = 1 := mul_one 1
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h₁ : r^d ≤ (r^(2*m))^d := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (le_of_not_ge h) (Nat.le_mul_of_pos_left _ (by omega))
    have hx := Real.pow_div_factorial_le_exp (c * r^(2*m)) (by positivity) d
    have hf : 0 < (d.factorial : ℝ) := by positivity
    have hc' : 0 < c ^ d := by positivity
    have h₃ : (r^(2*m))^d ≤ (↑d.factorial / c^d) * Real.exp (c * r^(2*m)) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀' hc').2
      simpa only [mul_pow, mul_comm (Real.exp (c * r^(2*m))) (d.factorial : ℝ)] using (div_le_iff₀ hf).1 hx
    apply le_trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg _))
    have E : Real.exp (c * r^(2*m)) * Real.exp (-(c * r^(2*m))) = 1 := by rw [← Real.exp_add]; simp
    calc
      _ ≤ (↑d.factorial / c^d * Real.exp (c*r^(2*m))) * Real.exp (-(c * r^(2*m))) :=
        mul_le_mul_of_nonneg_right h₃ (Real.exp_nonneg _)
      _ ≤ _ := by rw [mul_assoc, E, mul_one]; linarith

lemma radial_int {n : ℕ} (hn : 0 < n) (m d : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : V n => ‖x‖ ^ d * wf m c x) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  unfold wf
  rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ => r^d * Real.exp (-(c * r^(2*m))))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ← mul_assoc, ← pow_add]
  simpa only [Real.rpow_natCast, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := (2*m : ℕ)) (s := (n-1+d : ℕ))
      (b := c) (by linarith [Nat.cast_nonneg (α := ℝ) (n-1+d)]) (by exact_mod_cast (show 0 < 2*m by omega)) hc

lemma eval_bound {n : ℕ} (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 < c) (p : MvPolynomial (Fin n) ℝ) :
    ∃ C, ∀ x : V n, ‖eval (fun r => x r) p * wf m c x‖ ≤ C := by
  let d : (Fin n →₀ ℕ) → ℕ := fun s => ∑ r, s r
  refine ⟨∑ s ∈ p.support, ‖coeff s p‖ * (1 + ((d s).factorial : ℝ) / c ^ d s), fun x => ?_⟩
  rw [eval_eq', Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro s hs
  unfold wf
  rw [norm_mul, norm_mul, mul_assoc, Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_right (mon_le s x) (Real.exp_nonneg _)).trans
  exact exp_bound m _ hm c hc _ (norm_nonneg _)

lemma mon_int {n : ℕ} (hn : 0 < n) (m : ℕ) (hm : 0 < m) (b : Fin n → ℕ) :
    Integrable (fun x : V n => mon b x * wf m 1 x) := by
  refine (radial_int (n := n) hn m (∑ r, b r) hm 1 (by norm_num)).mono'
    (Continuous.aestronglyMeasurable (by unfold mon wf; fun_prop)) ?_
  exact .of_forall fun x => by
    unfold wf
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mon_le b x) (Real.exp_nonneg _)

noncomputable def xy {n : ℕ} (x y : V n) : Fin n ⊕ Fin n → ℝ := Sum.elim (fun r => x r) (fun r => y r)
noncomputable def qt {n : ℕ} (m : ℕ) (c : ℝ) : MvPolynomial (Fin n) ℝ := C (-c) * (∑ r : Fin n, X r ^ 2)^m
noncomputable def dseq {n : ℕ} (a : Fin n → ℕ) := (List.finRange n).flatMap (fun r => List.replicate (a r) r)

lemma eq_qt {n : ℕ} (m : ℕ) (c : ℝ) (y : V n) : eval (fun r => y r) (qt m c) = -(c * ‖y‖^(2*m)) := by
  simp [qt, map_mul, map_pow, map_sum, ← norm_sq, pow_mul]

lemma q_delta {n : ℕ} (m : ℕ) (c : ℝ) (x y : V n) :
    eval (xy x y) (C (-c) * deltaPoly n m) = -(c * ‖x+y‖^(2*m)) + c * ‖y‖^(2*m) := by
  have E (r : Fin n) : x r + y r = (x+y) r := rfl
  simp only [xy, deltaPoly, map_mul, map_pow, map_sum, map_sub, map_add, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
  simp only [E, ← norm_sq, ← pow_mul]
  ring

lemma iter_family {n : ℕ} {A : Type*} (B : Fin n → A → A) (F : A → V n → ℝ)
    (H : ∀ r p x t, HasDerivAt (fun t : ℝ => F p (x + t • EuclideanSpace.single r (1 : ℝ)))
      (F (B r p) (x + t • EuclideanSpace.single r (1 : ℝ))) t)
    (r : Fin n) (p : A) (k : ℕ) (x : V n) (t : ℝ) :
    iteratedDeriv k (fun t : ℝ => F p (x + t • EuclideanSpace.single r (1 : ℝ))) t =
      F ((B r)^[k] p) (x + t • EuclideanSpace.single r (1 : ℝ)) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t : ℝ => F p (x + t • EuclideanSpace.single r (1 : ℝ))) =
      fun t : ℝ => F ((B r)^[k] p) (x + t • EuclideanSpace.single r (1 : ℝ)) from funext ih, Function.iterate_succ_apply']
    exact (H r _ x t).deriv

lemma fold_repl {n : ℕ} {A : Type*} (B : Fin n → A → A) (r : Fin n) (k : ℕ) (p : A) :
    (List.replicate k r).foldr B p = (B r)^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

lemma fold_family {n : ℕ} {A : Type*} (B : Fin n → A → A) (F : A → V n → ℝ)
    (H : ∀ r p x t, HasDerivAt (fun t : ℝ => F p (x + t • EuclideanSpace.single r (1 : ℝ)))
      (F (B r p) (x + t • EuclideanSpace.single r (1 : ℝ))) t)
    (a : Fin n → ℕ) (p : A) : multiDeriv a (F p) = F ((dseq a).foldr B p) := by
  unfold multiDeriv dseq
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [List.foldr_cons, ih, List.flatMap_cons, List.foldr_append, fold_repl]
    funext x
    simpa only [zero_smul, add_zero] using iter_family B F H r _ (a r) x 0

lemma conv_eq {n : ℕ} (m : ℕ) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (superGaussian m ⟨t, ht.1, ht.2.le⟩ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      superGaussian m ⟨1-t, sub_pos.mpr ht.2, sub_le_self _ ht.1.le⟩) =
        fun x : V n => ∫ y : V n, wf m t y * wf m (1-t) (x+y) := by
  funext x
  unfold convolution
  calc
    _ = ∫ y : V n, (superGaussian m ⟨t, ht.1, ht.2.le⟩ (-y)) *
        (superGaussian m ⟨1-t, sub_pos.mpr ht.2, sub_le_self _ ht.1.le⟩ (x - (-y))) := by
          rw [← (Measure.measurePreserving_neg (volume : Measure (V n))).integral_comp
             (Homeomorph.neg (V n)).measurableEmbedding]
          rfl
    _ = _ := by simp [superGaussian, wf, sub_neg_eq_add]

lemma subexp {n : ℕ} (m : ℕ) (t : ℝ) (x y : V n) :
    wf m t y * wf m (1-t) (x+y) = wf m 1 y * Real.exp (eval (xy x y) (C (t-1) * deltaPoly n m)) := by
  rw [show t-1 = -(1-t) by ring, q_delta]
  unfold wf
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

lemma line_deriv {n : ℕ} (v x : V n) (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • v) v t := by
  have h : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
  simpa only [one_smul] using h.const_add x

lemma coord_deriv {n : ℕ} (r s : Fin n) (x : V n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single r (1 : ℝ)) s) (if r = s then 1 else 0) t := by
  have H := (EuclideanSpace.proj (𝕜 := ℝ) s).hasFDerivAt.comp_hasDerivAt t (line_deriv (EuclideanSpace.single r 1) x t)
  simpa [PiLp.single_apply, Pi.single_apply, Function.comp_def, eq_comm] using H

lemma eval_deriv {σ : Type*} [DecidableEq σ] (r : σ) (p : MvPolynomial σ ℝ)
    (z : ℝ → σ → ℝ) (t : ℝ) (hz : ∀ s, HasDerivAt (fun t => z t s) (if r = s then 1 else 0) t) :
    HasDerivAt (fun t => eval (z t) p) (eval (z t) (pderiv r p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using hasDerivAt_const t a
  | add p q ihp ihq => simp only [map_add]; exact ihp.add ihq
  | mul_X p s ih =>
    have H := ih.mul (hz s)
    simp only [map_mul, pderiv_mul, map_add, pderiv_X, eval_X, Pi.single_apply, apply_ite, map_one, map_zero, eq_comm] at H ⊢
    exact H

lemma eval_cont {σ : Type*} {n : ℕ} (p : MvPolynomial σ ℝ)
    (z : V n → σ → ℝ) (hz : ∀ s, Continuous (fun x => z x s)) : Continuous (fun x => eval (z x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous (fun _ : V n => a))
  | add p q ihp ihq => simp only [map_add]; exact ihp.add ihq
  | mul_X p s ih => simp only [map_mul, eval_X]; exact ih.mul (hz s)

lemma evalExp_deriv {σ : Type*} [DecidableEq σ] (r : σ) (p q : MvPolynomial σ ℝ)
    (z : ℝ → σ → ℝ) (t : ℝ) (hz : ∀ s, HasDerivAt (fun t => z t s) (if r = s then 1 else 0) t) :
    HasDerivAt (fun t => eval (z t) p * Real.exp (eval (z t) q))
      (eval (z t) (pderiv r p + p * pderiv r q) * Real.exp (eval (z t) q)) t := by
  have H := (eval_deriv r p z t hz).mul (eval_deriv r q z t hz).exp
  have E : eval (z t) (pderiv r p + p * pderiv r q) * Real.exp (eval (z t) q) =
    eval (z t) (pderiv r p) * Real.exp (eval (z t) q) + eval (z t) p * (Real.exp (eval (z t) q) * eval (z t) (pderiv r q)) := by
    simp only [map_add, map_mul]; ring
  rw [E]
  exact H

lemma lift_diff {n : ℕ} {A : Type*} (B : Fin n → A → A) (G : A → V n → ℝ)
    (H : ∀ r p x t, HasDerivAt (fun t : ℝ => G p (x + t • EuclideanSpace.single r (1 : ℝ)))
      (G (B r p) (x + t • EuclideanSpace.single r (1 : ℝ))) t)
    (hc : ∀ p, Continuous (G p)) (hb : ∀ p, ∃ C, ∀ x, ‖G p x‖ ≤ C)
    (W : V n → ℝ) (hw : Integrable W) (r : Fin n) (p : A) (x : V n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y : V n, W y * G p (x + t • EuclideanSpace.single r (1 : ℝ) + y))
      (∫ y : V n, W y * G (B r p) (x + t • EuclideanSpace.single r (1 : ℝ) + y)) t := by
  obtain ⟨C, hC⟩ := hb p
  obtain ⟨C', hC'⟩ := hb (B r p)
  let v := EuclideanSpace.single r (1 : ℝ)
  have M (q : A) (z : V n) : AEStronglyMeasurable (fun y : V n => W y * G q (z + y)) :=
    hw.aestronglyMeasurable.mul (((hc q).comp (continuous_const.add continuous_id)).aestronglyMeasurable)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => W y * G p (x+t • v+y)) (F' := fun t y => W y * G (B r p) (x+t • v+y))
    (s := Set.univ) univ_mem (Eventually.of_forall (fun t => M _ _))
    ((hw.norm.mul_const C).mono' (M _ _) (.of_forall fun y => by rw [norm_mul]; gcongr; exact hC _))
    (M _ _) (.of_forall fun y t _ => by rw [norm_mul]; gcongr; exact hC' _)
    (hw.norm.mul_const C') (.of_forall fun y t _ => by
      simpa only [add_right_comm] using (H r p (x+y) t).const_mul (W y))).2

noncomputable def dp {n : ℕ} (r : Fin n) : P n →ₗ[ℝ] P n := (pderiv (Sum.inl r)).toLinearMap
noncomputable def bp {n : ℕ} (q : P n) (r : Fin n) (p : P n) : P n := dp r p + p * dp r q
noncomputable def blist {n : ℕ} (q : P n) (l : List (Fin n)) (p : P n) : P n := l.foldr (bp q) p
noncomputable def dlist {n : ℕ} (l : List (Fin n)) : P n →ₗ[ℝ] P n := l.foldr (fun r g => (dp r).comp g) LinearMap.id
noncomputable def T {n : ℕ} (q : P n) (k : ℕ) : P n := ∑ j ∈ Finset.range k, C ((j.factorial : ℝ)⁻¹) * q^j

lemma analytic_step {n : ℕ} (m : ℕ) (hm : 0 < m) (hn : 0 < n) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (a : Fin n → ℕ) :
    multiDeriv a (superGaussian m ⟨t, ht.1, ht.2.le⟩ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      superGaussian m ⟨1-t, sub_pos.mpr ht.2, sub_le_self _ ht.1.le⟩) 0 =
      ∫ y : V n, wf m 1 y * eval (xy 0 y) (blist (C (t-1) * deltaPoly n m) (dseq a) 1) := by
  have hW : Integrable (wf (n := n) m t) := by
    simpa only [pow_zero, one_mul] using radial_int (n := n) hn m 0 hm t ht.1
  let B (r : Fin n) (p : MvPolynomial (Fin n) ℝ) := pderiv r p + p * pderiv r (qt m (1-t))
  let G (p : MvPolynomial (Fin n) ℝ) (x : V n) := eval (fun r => x r) p * wf m (1-t) x
  have HG : ∀ r p x u, HasDerivAt (fun u : ℝ => G p (x + u • EuclideanSpace.single r (1 : ℝ)))
      (G (B r p) (x + u • EuclideanSpace.single r (1 : ℝ))) u := by
    intro r p x u
    simpa only [G, B, eq_qt, wf] using evalExp_deriv r p (qt m (1-t)) _ u (fun s => coord_deriv r s x u)
  have HC (p) : Continuous (G p) := by
    unfold G wf
    refine (eval_cont p _ fun r => (EuclideanSpace.proj (𝕜 := ℝ) r).continuous).mul ?_
    fun_prop
  let F (p) (x : V n) := ∫ y : V n, wf m t y * G p (x+y)
  have Hf : ∀ r p x u, HasDerivAt (fun u : ℝ => F p (x + u • EuclideanSpace.single r (1 : ℝ)))
       (F (B r p) (x + u • EuclideanSpace.single r (1 : ℝ))) u :=
    lift_diff B G HG HC (eval_bound m hm (1-t) (sub_pos.mpr ht.2)) _ hW
  rw [conv_eq m t ht, show (fun x : V n => ∫ y : V n, wf m t y * wf m (1-t) (x+y)) = F 1 by simp [F, G], fold_family B F Hf]
  unfold F
  apply integral_congr_ae
  filter_upwards with y
  let q : P n := C (t-1) * deltaPoly n m
  let F' (p : P n) (x : V n) := wf m 1 y * (eval (xy x y) p * Real.exp (eval (xy x y) q))
  let J (p) (x : V n) := wf m t y * G p (x+y)
  have HJ : ∀ r p x u, HasDerivAt (fun u : ℝ => J p (x + u • EuclideanSpace.single r (1 : ℝ)))
       (J (B r p) (x + u • EuclideanSpace.single r (1 : ℝ))) u := by
    intro r p x u
    simpa only [J, add_right_comm] using (HG r p (x+y) u).const_mul (wf m t y)
  have HF' : ∀ r p x u, HasDerivAt (fun u : ℝ => F' p (x + u • EuclideanSpace.single r (1 : ℝ)))
       (F' (bp q r p) (x + u • EuclideanSpace.single r (1 : ℝ))) u := by
    intro r p x u
    have H (s : Fin n ⊕ Fin n) : HasDerivAt (fun u => xy (x + u • EuclideanSpace.single r (1 : ℝ)) y s)
        (if Sum.inl r = s then 1 else 0) u := by
      cases s with
      | inl s => simpa [xy] using coord_deriv r s x u
      | inr s => simpa [xy] using hasDerivAt_const u (y s)
    exact (evalExp_deriv (Sum.inl r) p q _ u H).const_mul _
  have E : J 1 = F' 1 := by
    funext x
    simpa [J, F', G, q] using subexp m t x y
  change J ((dseq a).foldr B 1) 0 = wf m 1 y * eval (xy 0 y) ((dseq a).foldr (bp q) 1)
  rw [← fold_family B J HJ, E, fold_family (bp q) F' HF']
  have Q : eval (xy 0 y) q = 0 := by
    dsimp [q]; rw [show t-1 = -(1-t) by ring, q_delta]; simp
  simp [F', Q]

lemma tsucc {n : ℕ} (q : P n) (k : ℕ) : T q (k+1) = T q k + C ((k.factorial : ℝ)⁻¹) * q^k := Finset.sum_range_succ _ _

lemma dt {n : ℕ} (q : P n) (r : Fin n) (k : ℕ) : dp r (T q (k+1)) = dp r q * T q k := by
  induction k with
  | zero => simp [T, dp]
  | succ k ih =>
    rw [tsucc q (k+1), map_add, ih, tsucc q k, mul_add]
    congr 1
    change pderiv (Sum.inl r) (C ((((k+1).factorial : ℕ) : ℝ)⁻¹) * q^(k+1)) = _
    rw [pderiv_C_mul, pderiv_pow, Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc]
    have H : (C ((((k+1).factorial : ℕ) : ℝ)⁻¹) : P n) * ((k+1 : ℕ) : P n) = C ((k.factorial : ℝ)⁻¹) := by
      rw [← map_natCast C, ← map_mul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    rw [H]
    change _ = pderiv (Sum.inl r) q * (C _ * q^k)
    ring

lemma dpstep {n : ℕ} (q : P n) (r : Fin n) (p u : P n) (k : ℕ) :
    ∃ v : P n, dp r (p * T q (k+1) + q^(k+1)*u) = bp q r p * T q k + q^k*v := by
  refine ⟨dp r p * C ((k.factorial : ℝ)⁻¹) + ((k+1 : ℕ) : P n)*dp r q*u + q*dp r u, ?_⟩
  have hmul (a b : P n) : dp r (a*b) = dp r a*b + a*dp r b := pderiv_mul
  have hpow : dp r (q^(k+1)) = ((k+1 : ℕ) : P n)*q^k*dp r q := by
    change pderiv (Sum.inl r) (q^(k+1)) = ((k+1 : ℕ) : P n)*q^k*pderiv (Sum.inl r) q
    simpa only [Nat.add_sub_cancel] using (pderiv_pow (f := q) (i := Sum.inl r) (n := k+1))
  rw [map_add, hmul, hmul, dt, hpow, tsucc, pow_succ]
  unfold bp
  ring

lemma dlist_t {n : ℕ} (q : P n) (l : List (Fin n)) (p u : P n) (k : ℕ) :
    ∃ v : P n, dlist l (p * T q (k+l.length) + q^(k+l.length)*u) = blist q l p * T q k + q^k*v := by
  induction l generalizing k with
  | nil => exact ⟨u, by simp [dlist, blist]⟩
  | cons r l ih =>
    have h : k+(r::l).length = (k+1)+l.length := by simp; omega
    rw [h]
    obtain ⟨v, hv⟩ := ih (k+1)
    obtain ⟨w, hw⟩ := dpstep q r (blist q l p) v k
    refine ⟨w, ?_⟩
    change dp r (dlist l _) = bp q r (blist q l p) * T q k + q^k * w
    rw [hv, hw]

lemma dlist_t_zero {n : ℕ} (q : P n) (l : List (Fin n)) (z : Fin n ⊕ Fin n → ℝ)
    (hz : eval z q = 0) : eval z (dlist l (T q (l.length+1))) = eval z (blist q l 1) := by
  obtain ⟨v, hv⟩ := dlist_t q l 1 0 1
  simp only [one_mul, mul_zero, add_zero, pow_one, Nat.add_comm 1 l.length] at hv
  rw [hv, map_add, map_mul, map_mul, hz]
  simp [T]

noncomputable def weight {n : ℕ} (d : Fin n ⊕ Fin n →₀ ℕ) : ℝ := ∏ r : Fin n, ((d (Sum.inl r)).factorial : ℝ)
noncomputable def wd {n : ℕ} (d : Fin n ⊕ Fin n →₀ ℕ) (p : P n) : ℝ := coeff d p * weight d
noncomputable def exps {n : ℕ} (l : List (Fin n)) : Fin n ⊕ Fin n →₀ ℕ := l.foldr (fun r d => Finsupp.single (Sum.inl r) 1 + d) 0

lemma wd_dp {n : ℕ} (r : Fin n) (d : Fin n ⊕ Fin n →₀ ℕ) (p : P n) :
    wd d (dp r p) = wd (d + Finsupp.single (Sum.inl r) 1) p := by
  classical
  let e : Fin n ⊕ Fin n →₀ ℕ := Finsupp.single (Sum.inl r) 1
  have E : weight (d + e) = weight d * ((d (Sum.inl r) : ℝ)+1) := by
    unfold weight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
    have F : (∏ s ∈ (Finset.univ.erase r), (((d+e) (Sum.inl s)).factorial : ℝ)) =
        ∏ s ∈ (Finset.univ.erase r), ((d (Sum.inl s)).factorial : ℝ) := by
      apply Finset.prod_congr rfl
      intro s hs
      have e0 : e (Sum.inl s) = 0 := Finsupp.single_eq_of_ne (fun h => (Finset.ne_of_mem_erase hs) (Sum.inl.inj h))
      simp only [Finsupp.add_apply, e0, add_zero]
    rw [F]
    simp only [e, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  unfold wd
  change coeff d (pderiv (Sum.inl r) p) * _ = _
  rw [coeff_pderiv, show Finsupp.single (Sum.inl r) 1 = e from rfl, E]
  ring

lemma wd_dlist {n : ℕ} (l : List (Fin n)) (d : Fin n ⊕ Fin n →₀ ℕ) (p : P n) :
    wd d (dlist l p) = wd (d + exps l) p := by
  induction l generalizing d with
  | nil => simp [dlist, exps]
  | cons r l ih =>
    change wd d (dp r (dlist l p)) = wd (d + (Finsupp.single (Sum.inl r) 1 + exps l)) p
    rw [wd_dp, ih, add_assoc]

lemma dlist_mon {n : ℕ} (l : List (Fin n)) (d : Fin n ⊕ Fin n →₀ ℕ) (c : ℝ) :
    dlist l (monomial d c) = if exps l ≤ d then monomial (d - exps l) (c * weight d / weight (d - exps l)) else 0 := by
  classical
  apply MvPolynomial.ext
  intro a
  have ha : 0 < weight a := by unfold weight; positivity
  apply (mul_left_inj' ha.ne').mp
  change wd a (dlist l (monomial d c)) = _
  rw [wd_dlist]
  by_cases H : d = a + exps l
  · subst d
    rw [if_pos (by exact le_add_left le_rfl : exps l ≤ a + exps l), add_tsub_cancel_right]
    unfold wd
    rw [coeff_monomial, coeff_monomial, if_pos rfl, if_pos rfl, div_mul_cancel₀ _ ha.ne']
  · have ha' : exps l ≤ d → d - exps l ≠ a := fun h e => H (by rw [← e, tsub_add_cancel_of_le h])
    unfold wd
    rw [coeff_monomial, if_neg H, zero_mul]
    split_ifs with h
    · rw [coeff_monomial, if_neg (ha' h), zero_mul]
    · simp

lemma ev_coeff {n : ℕ} (l : List (Fin n)) (a : Fin n → ℕ)
    (hl : ∀ r, exps l (Sum.inl r) = a r) (hr : ∀ r, exps l (Sum.inr r) = 0) (p : P n) (y : V n) :
    eval (xy 0 y) (dlist l p) = (∏ r, ((a r).factorial : ℝ)) *
      ∑ d ∈ p.support, if ∀ r, d (Sum.inl r) = a r then coeff d p * (∏ r, y r ^ d (Sum.inr r)) else 0 := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [dlist_mon]
  have he (r : Fin n) : (d - exps l) (Sum.inr r) = d (Sum.inr r) := by simp [hr]
  by_cases h : ∀ r, d (Sum.inl r) = a r
  · have H : exps l ≤ d := by
      intro j
      cases j <;> simp [hl, hr, h]
    have hL (r : Fin n) : (d - exps l) (Sum.inl r) = 0 := by simp [hl, h]
    rw [if_pos h, if_pos H, eval_monomial]
    have E : (d - exps l).prod (fun j k => xy 0 y j ^ k) = ∏ r, y r ^ d (Sum.inr r) := by
      calc
        _ = ∏ j : Fin n ⊕ Fin n, xy 0 y j ^ (d-exps l) j := by
          exact Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => by
            have hzero := Finsupp.notMem_support_iff.mp hj
            change xy 0 y j ^ (d - exps l) j = 1
            rw [hzero, pow_zero])
        _ = _ := by
          rw [Fintype.prod_sum_type]
          simp only [hL, he, pow_zero, Finset.prod_const_one, one_mul, xy, Sum.elim_inr]
    rw [E]
    simp [weight, hL, h] <;> ring
  · rw [if_neg h, mul_zero]
    split_ifs with H
    · rw [eval_monomial]
      apply mul_eq_zero_of_right
      push Not at h
      obtain ⟨r, hh⟩ := h
      have hpos : (d - exps l) (Sum.inl r) ≠ 0 := by
        have hh' : exps l (Sum.inl r) ≤ d (Sum.inl r) := H (Sum.inl r)
        rw [hl] at hh'
        change d (Sum.inl r) - exps l (Sum.inl r) ≠ 0
        rw [hl]
        omega
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hpos) (by
        change xy 0 y (Sum.inl r) ^ (d - exps l) (Sum.inl r) = 0
        rw [show xy 0 y (Sum.inl r) = 0 from rfl, zero_pow hpos])
    · exact map_zero _

lemma len_dseq {n : ℕ} (a : Fin n → ℕ) : (dseq a).length = ∑ r, a r := by
  rw [dseq, List.length_flatMap]
  simp only [List.length_replicate]
  rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

lemma exps_dseq {n : ℕ} (a : Fin n → ℕ) (j : Fin n ⊕ Fin n) :
    exps (dseq a) j = ∑ r : Fin n, if Sum.inl r = j then a r else 0 := by
  let f (r : Fin n) := if Sum.inl r = j then a r else 0
  have A (l l' : List (Fin n)) : exps (l++l') = exps l + exps l' := by
    induction l with
    | nil => simp [exps]
    | cons r l ih =>
      change Finsupp.single (Sum.inl r) 1 + exps (l++l') = (Finsupp.single (Sum.inl r) 1 + exps l) + exps l'
      rw [ih, add_assoc]
  have R (r : Fin n) (k : ℕ) : exps (List.replicate k r) j = if Sum.inl r = j then k else 0 := by
    induction k with
    | zero => simp [exps]
    | succ k ih =>
      rw [List.replicate_succ]
      change ((Finsupp.single (Sum.inl r) 1 : Fin n ⊕ Fin n →₀ ℕ) + exps (List.replicate k r)) j = _
      rw [Finsupp.add_apply, ih, Finsupp.single_apply]
      split <;> simp [*, Nat.add_comm]
  have H (l : List (Fin n)) : exps (l.flatMap (fun r => List.replicate (a r) r)) j = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons r l ih => rw [List.flatMap_cons, A, Finsupp.add_apply, ih, R]; rfl
  rw [dseq, H, ← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

lemma integrated_p {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a : Fin n → ℕ) (p : P n) :
    Integrable (fun y : V n => wf m 1 y * eval (xy 0 y) (dlist (dseq a) p)) ∧
      (∫ y : V n, wf m 1 y * eval (xy 0 y) (dlist (dseq a) p)) = (∏ r, ((a r).factorial : ℝ)) *
        ∑ d ∈ p.support, if ∀ r, d (Sum.inl r) = a r then coeff d p * momentWeight m (fun r => d (Sum.inr r)) else 0 := by
  classical
  let g (d : Fin n ⊕ Fin n →₀ ℕ) (y : V n) := if ∀ r, d (Sum.inl r) = a r then
    coeff d p * (mon (fun r => d (Sum.inr r)) y * wf m 1 y) else 0
  have hg (d) : Integrable (g d) := by
    unfold g
    split_ifs
    · exact (mon_int hn m hm _).const_mul _
    · exact integrable_zero _ _ _
  have hl (r : Fin n) : exps (dseq a) (Sum.inl r) = a r := by
    rw [exps_dseq]
    simp [Finset.sum_ite_eq']
  have hr (r : Fin n) : exps (dseq a) (Sum.inr r) = 0 := by simp [exps_dseq]
  have E (y : V n) : wf m 1 y * eval (xy 0 y) (dlist (dseq a) p) = (∏ r, ((a r).factorial : ℝ)) * ∑ d ∈ p.support, g d y := by
    rw [ev_coeff _ _ hl hr, mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    unfold g
    split_ifs <;> simp only [mon, mul_zero] <;> ring
  simp_rw [E]
  refine ⟨(integrable_finsetSum _ (fun d _ => hg d)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun d _ => hg d)]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  unfold g
  split_ifs <;> simp only [integral_zero, integral_const_mul, wf, one_mul, moment m hm hn]

lemma pointwise {n : ℕ} (m : ℕ) (hm : 0 < m) (hn : 0 < n) (a : Fin n → ℕ) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    multiDeriv a (superGaussian m ⟨t, ht.1, ht.2.le⟩ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      superGaussian m ⟨1-t, sub_pos.mpr ht.2, sub_le_self _ ht.1.le⟩) 0 =
      (∏ r, (Nat.factorial (a r) : ℝ)) *
      (∑ k ∈ Finset.range ((∑ r, a r) + 1), ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (1-t)^k *
          (∑ d ∈ ((deltaPoly n m)^k).support, if ∀ r, d (Sum.inl r) = a r then
              MvPolynomial.coeff d ((deltaPoly n m)^k) * momentWeight m (fun r => d (Sum.inr r)) else 0)) := by
  classical
  let p (k : ℕ) := deltaPoly n m ^ k
  let c (k : ℕ) := (k.factorial : ℝ)⁻¹ * (t-1)^k
  let q : P n := C (t-1) * deltaPoly n m
  let l := dseq a
  have Q (y : V n) : eval (xy 0 y) q = 0 := by
    dsimp [q]; rw [show t-1 = -(1-t) by ring, q_delta]; simp
  have E (y : V n) : wf m 1 y * eval (xy 0 y) (blist q l 1) =
      ∑ k ∈ Finset.range (l.length+1), c k * (wf m 1 y * eval (xy 0 y) (dlist l (p k))) := by
    rw [← dlist_t_zero q l _ (Q y)]
    unfold q
    simp only [T, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, ← map_pow, ← mul_assoc, ← (C : ℝ →+* P n).map_mul, ← smul_eq_C_mul, map_smul, smul_eval]
    dsimp [c, p, smul_eq_mul]
    ring
  rw [analytic_step m hm hn t ht a]
  change (∫ y : V n, wf m 1 y * eval (xy 0 y) (blist q l 1)) = _
  simp_rw [E]
  rw [integral_finsetSum _ (fun k _ => ((integrated_p hn hm a (p k)).1).const_mul (c k))]
  simp_rw [integral_const_mul, (integrated_p hn hm a _).2]
  rw [show l.length = ∑ r, a r from len_dseq a, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have E' : c k = ((-1 : ℝ)^k / (k.factorial : ℝ)) * (1-t)^k := by
    unfold c
    rw [show t-1 = (-1)*(1-t) by ring, mul_pow]
    ring
  rw [E']
  dsimp only [p]
  ring

lemma beta_nat (i j k : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ i * (1 - t) ^ (j + k)) = ProbabilityTheory.beta ((i : ℝ) + 1) ((j : ℝ) + (k : ℝ) + 1) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal _ _ (by positivity) (by positivity), Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    simp only [Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_right, Complex.ofReal_natCast]
    rw [← Nat.cast_add, Complex.cpow_natCast, Complex.cpow_natCast]
    norm_cast
  · rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Complex.betaIntegral_convergent (by simpa using (show 0 < (i : ℝ) + 1 by positivity))
      (by simpa using (show 0 < (j : ℝ) + (k : ℝ) + 1 by positivity))

lemma glue (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (i j : ℕ) (a : Fin n → ℕ) :
    coefficient m i j a = explicitCoefficient m i j a := by
  classical
  let c : ℝ := ∏ r, (Nat.factorial (a r) : ℝ)
  let s := Finset.range ((∑ r, a r) + 1)
  let b (k : ℕ) := ∑ d ∈ ((deltaPoly n m)^k).support,
    if ∀ r, d (Sum.inl r) = a r then MvPolynomial.coeff d ((deltaPoly n m)^k) * momentWeight m (fun r => d (Sum.inr r)) else 0
  let w (k : ℕ) := (-1 : ℝ)^k / (Nat.factorial k : ℝ)
  have H : coefficient m i j a = ∫ t in (0 : ℝ)..1, c * ∑ k ∈ s, (w k * b k) * (t ^ i * (1 - t) ^ (j + k)) := by
    unfold coefficient
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only
    rw [dif_pos ht, pointwise m hm hn a t ht]
    change t^i * (1-t)^j * (c * ∑ k ∈ s, w k * (1-t)^k * b k) = _
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [pow_add]
    ring
  rw [H, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, beta_nat]
    unfold explicitCoefficient
    change c * (∑ k ∈ s, (w k * b k) * _) = c * (∑ k ∈ s, w k * _ * b k)
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    ring
  · intro k hk
    apply Continuous.intervalIntegrable
    fun_prop

end OMA.S_mo_252651

theorem OMA.solution : type_of% @OMA.S_mo_252651.main := by
  exact OMA.S_mo_252651.glue