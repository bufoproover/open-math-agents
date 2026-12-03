import OMAStatements.S_mo_404443

open OMA.S_mo_404443 Asymptotics Filter MeasureTheory MvPolynomial
open scoped Topology BigOperators Interval

namespace OMA404443

abbrev E := Fin 2 → ℂ
abbrev P := MvPolynomial (Fin 2) ℂ
abbrev Idx := Σ n : ℕ, Fin (n+1)
abbrev Near {X : Type*} [NormedAddCommGroup X] (k : ℕ) (f g : X → ℂ) : Prop :=
  (fun z => f z - g z) =O[𝓝 0] (fun z => ‖z‖ ^ k)

lemma near_add {k : ℕ} {f g F G : E → ℂ} (h : Near k f F) (j : Near k g G) :
    Near k (fun x => f x + g x) (fun x => F x + G x) := by
  have H := h.add j
  have eq : (fun x => f x - F x + (g x - G x)) = (fun x => f x + g x - (F x + G x)) := by
    funext x; ring
  rwa [eq] at H

lemma big_const {f : E → ℂ} (h : Continuous f) : f =O[𝓝 0] (fun _ => (1 : ℝ)) := by
  apply (isBigO_one_iff ℝ).mpr
  refine ⟨‖f 0‖ + 1, ?_⟩
  exact h.continuousAt.norm.eventually_lt_const (by linarith) |>.mono fun x hx => hx.le

lemma near_mul {k : ℕ} {f g F G : E → ℂ} (h : Near k f F) (j : Near k g G)
    (hg : Continuous g) (hF : Continuous F) :
    Near k (fun x => f x * g x) (fun x => F x * G x) := by
  have H := h.mul (big_const hg)
  have J := (big_const hF).mul j
  simp only [mul_one] at H
  simp only [one_mul] at J
  have K := H.add J
  have eq : (fun x => (f x - F x) * g x + F x * (g x - G x)) = (fun x => f x * g x - F x * G x) := by
    funext x; ring
  rwa [eq] at K

lemma near_trans {X : Type*} [NormedAddCommGroup X] {k : ℕ} {f g F : X → ℂ}
    (h : Near k f g) (j : Near k g F) : Near k f F := by
  simpa only [sub_add_sub_cancel] using h.add j

lemma near_refl {X : Type*} [NormedAddCommGroup X] (k : ℕ) (f : X → ℂ) : Near k f f := by
  apply IsBigO.of_bound 0
  simp

lemma poly_diff (p : P) : Differentiable ℂ (fun z : E => eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [differentiable_const]
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (differentiable_apply i)

lemma near_comp {k : ℕ} (hk : k ≠ 0) {f F : E → ℂ} (h : Near k f F)
    (hc : Continuous f) (hF : Differentiable ℂ F)
    (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) :
    ∃ c : ℕ → ℂ, Near k (φ ∘ f)
      (fun z => ∑ i ∈ Finset.range k, c i * (F z - F 0) ^ i) := by
  have hh : (fun z => f z - F z) =O[𝓝 (0 : E)] (fun z => ‖z - 0‖ ^ k) := by simpa using h
  have eq : f 0 = F 0 := sub_eq_zero.mp (hh.eq_zero_of_norm_pow hk)
  obtain ⟨p, hp⟩ := hφ.analyticAt (z := F 0)
  refine ⟨p.coeff, ?_⟩
  have tay := hp.isBigO_sub_partialSum_pow k
  have A : Tendsto (fun z => f z - F 0) (𝓝 0) (𝓝 0) := by
    have H : ContinuousAt (fun z => f z - F 0) 0 := hc.continuousAt.sub continuousAt_const
    simpa only [ContinuousAt, eq, sub_self] using H
  have B : (fun z => f z - F 0) =O[𝓝 0] (fun z => ‖z‖) := by
    have HF := (hF 0).isBigO_sub.norm_right
    have Hk : (fun z : E => ‖z‖ ^ k) =O[𝓝 0] fun z => ‖z‖ := by
      rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hk) with H | H
      · subst k; simpa only [pow_one] using (isBigO_refl (fun z : E => ‖z‖) (𝓝 0))
      · simpa using (isLittleO_pow_sub_pow_sub (0 : E) H).isBigO
    have H := (h.trans Hk).add (by simpa using HF : (fun z => F z - F 0) =O[𝓝 0] fun z => ‖z‖)
    simpa only [sub_add_sub_cancel] using H
  apply near_trans (g := fun z => ∑ i ∈ Finset.range k, p.coeff i * (f z - F 0) ^ i)
  · have H := (tay.comp_tendsto A).trans (B.norm_left.pow k)
    simpa [Function.comp_def, FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul, mul_comm, add_sub_cancel] using H
  · have base : Near k (fun z => f z - F 0) (fun z => F z - F 0) := by
      simpa [Near, sub_sub_sub_cancel_right] using h
    have powr (i : ℕ) : Near k (fun z => (f z - F 0)^i) (fun z => (F z - F 0)^i) := by
      induction i with
      | zero => simpa only [pow_zero] using near_refl k (fun _ : E => (1 : ℂ))
      | succ i ih => simpa only [pow_succ] using near_mul ih base (hc.sub continuous_const) ((hF.continuous.sub continuous_const).pow i)
    have H (s : Finset ℕ) : Near k (fun z => ∑ i ∈ s, p.coeff i * (f z - F 0)^i)
        (fun z => ∑ i ∈ s, p.coeff i * (F z - F 0)^i) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using near_refl k (fun _ : E => (0 : ℂ))
      | insert i s hj ih =>
        simpa only [Finset.sum_insert hj] using near_add
          (near_mul (near_refl k fun _ : E => p.coeff i) (powr i)
            ((hc.sub continuous_const).pow i) continuous_const) ih
    exact H _

lemma update_norm (z : E) (i : Fin 2) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ‖Function.update z i ((t : ℂ) * z i)‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (norm_le_pi_norm z i)
  · rw [Function.update_of_ne hj]
    exact norm_le_pi_norm z j

lemma path_cont (i : Fin 2) : Continuous (fun zt : E × ℝ => Function.update zt.1 i ((zt.2 : ℂ) * zt.1 i)) := by
  apply continuous_pi fun j => ?_
  by_cases eq : j = i
  · subst j
    simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_of_ne eq]
    fun_prop

lemma int_cont (i : Fin 2) (f : E → ℂ) (hf : Continuous f) : Continuous (coordinateIntegral i f) := by
  apply (continuous_apply i).mul
  exact (intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun z t => f (Function.update z i ((t : ℂ) * z i))) (μ := volume) (a₀ := 0)
    (hf.comp (path_cont i))).comp (continuous_id.prodMk continuous_const)

lemma int_near {k : ℕ} (i : Fin 2) {f F : E → ℂ} (h : Near k f F)
    (hf : Continuous f) (hF : Continuous F) : Near k (coordinateIntegral i f) (coordinateIntegral i F) := by
  obtain ⟨C, hC, H⟩ := h.exists_pos
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp H.bound
  apply IsBigO.of_bound C
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr, Metric.ball_mem_nhds (0 : E) zero_lt_one] with z hz hz1
  rw [Metric.mem_ball, dist_zero_right] at hz hz1
  simp only [coordinateIntegral, ← mul_sub, norm_mul]
  have cf : Continuous (fun t : ℝ => f (Function.update z i ((t : ℂ) * z i))) :=
    hf.comp ((path_cont i).comp (continuous_const.prodMk continuous_id))
  have cF : Continuous (fun t : ℝ => F (Function.update z i ((t : ℂ) * z i))) :=
    hF.comp ((path_cont i).comp (continuous_const.prodMk continuous_id))
  rw [← intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cF.intervalIntegrable _ _)]
  have B : ‖∫ t in (0 : ℝ)..1, f (Function.update z i ((t : ℂ) * z i)) -
      F (Function.update z i ((t : ℂ) * z i))‖ ≤ C * ‖z‖ ^ k := by
    have L := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C * ‖z‖ ^ k) (f := fun t : ℝ => f (Function.update z i ((t : ℂ) * z i)) -
        F (Function.update z i ((t : ℂ) * z i)))
    simp only [sub_zero, abs_one, mul_one] at L
    apply L
    intro t ht
    have ht' := Set.uIoc_subset_uIcc ht
    rw [Set.uIcc_of_le zero_le_one] at ht'
    let w := Function.update z i ((t : ℂ) * z i)
    have U : ‖w‖ ≤ ‖z‖ := update_norm z i t ht'
    have K := hball w (by simpa only [Metric.mem_ball, dist_zero_right] using U.trans_lt hz)
    exact (by simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using K :
      ‖f w - F w‖ ≤ C * ‖w‖ ^ k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) U k) hC.le)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm z i).trans hz1.le)).trans B

noncomputable def pint {K : Type*} [CommRing K] [Algebra ℚ K] (i : Fin 2) (p : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K :=
  ∑ d ∈ p.support, monomial (d + Finsupp.single i 1) (p.coeff d * algebraMap ℚ K (1 / ((d i : ℚ) + 1)))

lemma pint_map {K : Type*} [CommRing K] [Algebra ℚ K] (e : K →ₐ[ℚ] ℂ) (he : Function.Injective e) (i : Fin 2)
    (p : MvPolynomial (Fin 2) K) : MvPolynomial.map e.toRingHom (pint i p) = pint i (MvPolynomial.map e.toRingHom p) := by
  unfold pint
  rw [MvPolynomial.support_map_of_injective p (f := e.toRingHom) he]
  simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_map, map_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [show e.toRingHom (algebraMap ℚ K (1 / ((d i : ℚ) + 1))) =
    algebraMap ℚ ℂ (1 / ((d i : ℚ) + 1)) from e.commutes _]

lemma mon_ev (w : E) (m : Fin 2 →₀ ℕ) (b : ℂ) : eval w (monomial m b) = b * ∏ j : Fin 2, w j ^ m j := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]

lemma mon_int (i : Fin 2) (d : Fin 2 →₀ ℕ) (a : ℂ) (z : E) :
    coordinateIntegral i (fun w => eval w (monomial d a)) z =
      eval z (monomial (d + Finsupp.single i 1) (a * algebraMap ℚ ℂ (1 / ((d i : ℚ) + 1)))) := by
  have H (t : ℝ) : (∏ j : Fin 2, Function.update z i ((t : ℂ) * z i) j ^ d j) =
      (t : ℂ) ^ d i * (∏ j : Fin 2, z j ^ d j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase (Finset.univ : Finset (Fin 2)) (fun j => z j ^ d j) (Finset.mem_univ i)]
    rw [Function.update_self, mul_pow, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have H' : (∏ j : Fin 2, z j ^ ((d + Finsupp.single i 1 : Fin 2 →₀ ℕ) j)) =
      z i * (∏ j : Fin 2, z j ^ d j) := by
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    have J : (∏ j : Fin 2, z j ^ (Finsupp.single i (1 : ℕ)) j) = z i := by
      rw [Finset.prod_eq_single i]
      · rw [Finsupp.single_eq_same, pow_one]
      · intro j _ hj
        rw [Finsupp.single_eq_of_ne hj, pow_zero]
      · simp
    rw [J, mul_comm]
  have hp : (∫ t in (0 : ℝ)..1, (t : ℂ) ^ d i) = 1 / ((d i : ℂ) + 1) := by
    simp_rw [← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal, integral_pow]
    norm_num
  simp only [coordinateIntegral, mon_ev, H, H']
  have eq (t : ℝ) : a * ((t : ℂ) ^ d i * (∏ j : Fin 2, z j ^ d j)) =
      (t : ℂ) ^ d i * (a * ∏ j : Fin 2, z j ^ d j) := by ring
  simp_rw [eq]
  rw [intervalIntegral.integral_mul_const, hp]
  simp only [map_div₀, map_one, map_add, map_natCast]
  ring

lemma pint_eval (i : Fin 2) (p : P) (z : E) :
    coordinateIntegral i (fun w => eval w p) z = eval z (pint i p) := by
  have hh (w : E) : eval w p = ∑ d ∈ p.support, eval w (monomial d (p.coeff d)) := by
    simp_rw [mon_ev]
    exact eval_eq' w p
  simp only [coordinateIntegral, hh, pint, map_sum]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro d _
    exact mon_int i d _ z
  · intro d _
    simp only [mon_ev]
    apply Continuous.intervalIntegrable
    apply continuous_const.mul
    apply continuous_finsetProd _
    intro j _
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne h]
      fun_prop

noncomputable abbrev A (s : Finset ℂ) := Algebra.adjoin ℚ (s : Set ℂ)
noncomputable def PS (s : Finset ℂ) : Subring P := (MvPolynomial.map (A s).val.toRingHom).range

lemma ps_iff (s : Finset ℂ) (p : P) : p ∈ PS s ↔ ∀ d, p.coeff d ∈ A s := by
  constructor
  · rintro ⟨q, rfl⟩ d
    rw [coeff_map]
    exact (q.coeff d).property
  · intro h
    apply mem_range_map_iff_coeffs_subset.mpr
    rintro _ hc
    obtain ⟨d, _, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h d⟩, rfl⟩

lemma ps_mono {s t : Finset ℂ} (h : s ⊆ t) : PS s ≤ PS t := by
  intro p hp
  exact (ps_iff t p).mpr fun d => Algebra.adjoin_mono (by exact h) ((ps_iff s p).mp hp d)

lemma ps_C {s : Finset ℂ} {a : ℂ} (ha : a ∈ A s) : (C a : P) ∈ PS s := by
  exact ⟨C ⟨a, ha⟩, by simp⟩

lemma ps_zero_val {s : Finset ℂ} {p : P} (hp : p ∈ PS s) : eval 0 p ∈ A s := by
  rw [eval_zero, constantCoeff_eq]
  exact (ps_iff s p).mp hp 0

def Approx (f : E → ℂ) : Prop := Continuous f ∧
  ∃ B : ℕ, ∀ k : ℕ, k ≠ 0 → ∃ (s : Finset ℂ) (p : P), s.card ≤ B*k ∧ p ∈ PS s ∧ Near k f (fun z => eval z p)

lemma app_const (a : ℂ) : Approx (fun _ => a) := by
  classical
  refine ⟨continuous_const, 1, fun k hk => ⟨{a}, C a, by simpa using Nat.one_le_iff_ne_zero.mpr hk,
    ps_C (Algebra.subset_adjoin (Finset.mem_singleton_self _)), ?_⟩⟩
  simpa using near_refl k (fun _ : E => a)

lemma app_proj (i : Fin 2) : Approx (fun z => z i) := by
  refine ⟨continuous_apply i, 0, fun k _ => ⟨∅, X i, by simp, ⟨X i, by simp⟩, ?_⟩⟩
  simpa using near_refl k (fun z : E => z i)

lemma app_add {f g : E → ℂ} (hf : Approx f) (hg : Approx g) : Approx (fun z => f z + g z) := by
  classical
  obtain ⟨cf, B, HB⟩ := hf
  obtain ⟨cg, D, HD⟩ := hg
  refine ⟨cf.add cg, B+D, fun k hk => ?_⟩
  obtain ⟨s, p, hs, hp, H⟩ := HB k hk
  obtain ⟨t, q, ht, hq, J⟩ := HD k hk
  refine ⟨s∪t, p+q, ?_, (PS _).add_mem (ps_mono Finset.subset_union_left hp) (ps_mono Finset.subset_union_right hq), ?_⟩
  · rw [Nat.add_mul]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)
  · simpa only [map_add] using near_add H J

lemma app_mul {f g : E → ℂ} (hf : Approx f) (hg : Approx g) : Approx (fun z => f z * g z) := by
  classical
  obtain ⟨cf, B, HB⟩ := hf
  obtain ⟨cg, D, HD⟩ := hg
  refine ⟨cf.mul cg, B+D, fun k hk => ?_⟩
  obtain ⟨s, p, hs, hp, H⟩ := HB k hk
  obtain ⟨t, q, ht, hq, J⟩ := HD k hk
  refine ⟨s∪t, p*q, ?_, (PS _).mul_mem (ps_mono Finset.subset_union_left hp) (ps_mono Finset.subset_union_right hq), ?_⟩
  · rw [Nat.add_mul]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)
  · simpa only [map_mul] using near_mul H J cg (poly_diff p).continuous

lemma app_comp {f : E → ℂ} (hf : Approx f) (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) : Approx (φ ∘ f) := by
  classical
  obtain ⟨cf, B, HB⟩ := hf
  refine ⟨hφ.continuous.comp cf, B+1, fun k hk => ?_⟩
  obtain ⟨s, p, hs, hp, H⟩ := HB k hk
  obtain ⟨c, hc⟩ := near_comp hk H cf (poly_diff p) φ hφ
  let t := (Finset.range k).image c
  let q := ∑ j ∈ Finset.range k, C (c j) * (p - C (eval 0 p)) ^ j
  have hp' := ps_mono (t := s∪t) Finset.subset_union_left hp
  refine ⟨s∪t, q, ?_, ?_, ?_⟩
  · rw [Nat.add_mul, one_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs (Finset.card_image_le.trans_eq (Finset.card_range k)))
  · apply sum_mem
    intro j hj
    exact (PS _).mul_mem (ps_C (Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))))
      ((PS _).pow_mem ((PS _).sub_mem hp' (ps_C (ps_zero_val hp'))) _)
  · simpa only [q, map_sum, map_mul, map_pow, map_sub, eval_C] using hc

lemma app_int (i : Fin 2) {f : E → ℂ} (hf : Approx f) : Approx (coordinateIntegral i f) := by
  obtain ⟨cf, B, HB⟩ := hf
  refine ⟨int_cont i f cf, B, fun k hk => ?_⟩
  obtain ⟨s, p, hs, hp, H⟩ := HB k hk
  refine ⟨s, pint i p, hs, ?_, ?_⟩
  · rcases hp with ⟨q, rfl⟩
    exact ⟨pint i q, pint_map (A s).val Subtype.val_injective i q⟩
  · have H' := int_near i H cf (poly_diff p).continuous
    have eq : coordinateIntegral i (fun w => eval w p) = fun z => eval z (pint i p) := funext (pint_eval i p)
    rwa [eq] at H'

lemma stage_app (r : ℕ) {f : E → ℂ} (hf : f ∈ stage 2 r) : Approx f := by
  induction r generalizing f with
  | zero =>
    obtain ⟨i, rfl⟩ := hf
    exact app_proj i
  | succ r ih =>
    change f ∈ stage 2 r ∨ _ at hf
    rcases hf with hf | ⟨m, p, g, hg, rfl⟩ | ⟨g, φ, hg, hφ, rfl⟩ | ⟨i, g, hg, rfl⟩
    · exact ih hf
    · induction p using MvPolynomial.induction_on with
      | C a => simpa only [eval_C] using app_const a
      | add p q hp hq => simpa only [map_add] using app_add hp hq
      | mul_X p i hp => simpa only [map_mul, eval_X] using app_mul hp (ih (hg i))
    · exact app_comp (ih hg) φ hφ
    · exact app_int i (ih hg)

lemma alg_ind : ∃ a : ℕ → ℂ, AlgebraicIndependent ℚ a := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℚ ℂ
  have H : Infinite ι := by
    by_contra! ht
    have hcι : Countable ι := inferInstance
    have hpol : Countable (MvPolynomial ι ℚ) := by
      apply Cardinal.mk_le_aleph0_iff.mp
      exact MvPolynomial.cardinalMk_le_max.trans (max_le (max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
        (Cardinal.mk_le_aleph0_iff.mpr hcι)) le_rfl)
    have hc : Countable (Algebra.adjoin ℚ (Set.range x)) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact (aeval (R := ℚ) x).rangeRestrict_surjective.countable
    have := hx.isAlgebraic
    have cnt : Countable ℂ := by
      apply Set.countable_univ_iff.mp
      simpa only [Algebra.IsAlgebraic.isAlgebraic (R := ↥(Algebra.adjoin ℚ (Set.range x))), Set.ofPred_true] using
        Algebraic.countable (↥(Algebra.adjoin ℚ (Set.range x))) ℂ
    exact not_countable (α := ℝ) (Complex.ofReal_injective.countable)
  let e := Infinite.natEmbedding ι
  exact ⟨x ∘ e, hx.1.comp e e.injective⟩

lemma alg_bound {ι : Type} [Fintype ι] (x : ι → ℂ) (h : AlgebraicIndependent ℚ x)
    (s : Finset ℂ) (hs : ∀ i, x i ∈ A s) : Fintype.card ι ≤ s.card := by
  have hex : ∀ i, ∃ p : MvPolynomial ↥s ℚ, aeval (fun j : ↥s => (j : ℂ)) p = x i := by
    intro i
    have H : x i ∈ Algebra.adjoin ℚ (s : Set ℂ) := hs i
    rw [← Subtype.range_val (s := (s : Set ℂ)), Algebra.adjoin_range_eq_range_aeval] at H
    exact H
  choose y hy using hex
  have H : AlgebraicIndependent ℚ y := by
    apply AlgebraicIndependent.of_comp (f := aeval (fun j : ↥s => (j : ℂ)))
    simpa [Function.comp_def, hy] using h
  have H' := H.lift_cardinalMk_le_trdeg
  simpa [MvPolynomial.trdeg_of_isDomain] using H'

lemma scale_ind {ι : Type} {x : ι → ℂ} (h : AlgebraicIndependent ℚ x) (r : ι → ℚ)
    (hr : ∀ i, r i ≠ 0) : AlgebraicIndependent ℚ (fun i => (r i : ℂ) * x i) := by
  let T : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ := aeval (fun i => C (r i) * X i)
  let S : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ := aeval (fun i => C (r i)⁻¹ * X i)
  have hinv : S.comp T = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, T, aeval_X]
    rw [map_mul]
    simp only [S, aeval_C, aeval_X, algebraMap_eq]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hr i), map_one, one_mul]
  have eq : aeval (fun i => (r i : ℂ) * x i) = (aeval x).comp T := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, T, map_mul, aeval_C]
    rfl
  rw [AlgebraicIndependent, eq]
  apply Function.Injective.comp h
  intro a b hab
  have H := congrArg S hab
  change (S.comp T) a = (S.comp T) b at H
  simpa [hinv] using H

lemma small_ind : ∃ a : Idx → ℂ, AlgebraicIndependent ℚ a ∧
    ∀ n j, ‖a ⟨n,j⟩‖ ≤ 1 / ((n+1 : ℝ) * (n.factorial : ℝ)) := by
  obtain ⟨x, hx⟩ := alg_ind
  let e := Encodable.encode (α := Idx)
  let y := x ∘ e
  have hy := hx.comp e Encodable.encode_injective
  have H (i : Idx) : ∃ r : ℚ, r ≠ 0 ∧ ‖(r : ℂ) * y i‖ ≤
      1 / ((i.1+1 : ℝ) * (i.1.factorial : ℝ)) := by
    let b := ((i.1+1 : ℝ) * (i.1.factorial : ℝ))
    have hb : 0 < b := by dsimp [b]; positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (b * ‖y i‖)
    have hN' : 0 < (N : ℝ) := (mul_nonneg hb.le (norm_nonneg _)).trans_lt hN
    have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN'.ne'
    refine ⟨(N : ℚ)⁻¹, inv_ne_zero hn, ?_⟩
    rw [Rat.cast_inv, Rat.cast_natCast, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact (div_le_div_iff₀ hN' hb).2 (by linarith)
  choose r hr hrb using H
  exact ⟨_, scale_ind hy r hr, fun n j => hrb ⟨n,j⟩⟩

noncomputable def ml (n : ℕ) (j : Fin (n+1)) : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (if i.val < j.val then (0 : Fin 2) else 1))

lemma ml_eval (n : ℕ) (j : Fin (n+1)) (z : E) : ml n j (fun _ => z) = z 0 ^ j.val * z 1 ^ (n-j.val) := by
  simp only [ml, ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    ContinuousLinearMap.proj_apply, Fin.prod_ofFn, apply_ite z, Finset.prod_ite]
  have h₁ : (Finset.univ.filter fun i : Fin n => i.val < j.val).card = j.val := by
    simpa only [Fintype.card_subtype] using (Fintype.card_congr (show {i : Fin n // i.val < j.val} ≃ Fin j.val from
      { toFun := fun i => ⟨i.1.val, i.2⟩
        invFun := fun i => ⟨⟨i.val, i.isLt.trans_le (Nat.le_of_lt_succ j.isLt)⟩, i.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })).trans (Fintype.card_fin _)
  have h₂ := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => i.val < j.val)
  simp only [h₁, Finset.card_univ, Fintype.card_fin] at h₂
  simp only [Finset.prod_const, h₁, show (Finset.univ.filter fun i : Fin n => ¬ i.val < j.val).card = n-j.val by omega]

lemma ml_norm (n : ℕ) (j : Fin (n+1)) : ‖ml n j‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro z
  simp only [ml, ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    ContinuousLinearMap.proj_apply, Fin.prod_ofFn, norm_prod, one_mul]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (z i) _)

noncomputable def wit (a : Idx → ℂ) : FormalMultilinearSeries ℂ E ℂ :=
  fun n => ∑ j : Fin (n+1), a ⟨n,j⟩ • ml n j

lemma wit_rad (a : Idx → ℂ)
    (ha : ∀ n j, ‖a ⟨n,j⟩‖ ≤ 1 / ((n+1 : ℝ) * (n.factorial : ℝ))) : (wit a).radius = ⊤ := by
  have H (n : ℕ) : ‖wit a n‖ ≤ 1 / (n.factorial : ℝ) := by
    calc
      ‖wit a n‖ ≤ ∑ j : Fin (n+1), ‖a ⟨n,j⟩ • ml n j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin (n+1), 1 / ((n+1 : ℝ) * (n.factorial : ℝ)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (ml_norm n j)).trans (ha n j)
      _ = _ := by simp; field_simp
  by_contra hn
  let r := (wit a).radius.toNNReal + 1
  have L : (r : ENNReal) ≤ (wit a).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound (C := Real.exp r)
    intro n
    calc
      ‖wit a n‖ * (r : ℝ) ^ n ≤ (1 / (n.factorial : ℝ)) * (r : ℝ)^n :=
        mul_le_mul_of_nonneg_right (H n) (pow_nonneg r.coe_nonneg _)
      _ = (r : ℝ)^n / n.factorial := by ring
      _ ≤ Real.exp r := Real.pow_div_factorial_le_exp r r.coe_nonneg n
  have L' : r ≤ (wit a).radius.toNNReal := by
    exact_mod_cast (ENNReal.coe_toNNReal hn).symm ▸ L
  dsimp [r] at L'
  linarith

noncomputable def idxExp (n : ℕ) (j : Fin (n+1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j.val + Finsupp.single 1 (n-j.val)

lemma idx_degree (n : ℕ) (j : Fin (n+1)) : (idxExp n j).degree = n := by
  simp only [idxExp, map_add, Finsupp.degree_single]
  omega

noncomputable def hp (a : Idx → ℂ) (n : ℕ) : P :=
  ∑ j : Fin (n+1), monomial (idxExp n j) (a ⟨n,j⟩)

lemma hp_hom (a : Idx → ℂ) (n : ℕ) : (hp a n).IsHomogeneous n := by
  apply (mem_homogeneousSubmodule _ _).mp
  apply sum_mem
  intro j _
  apply (mem_homogeneousSubmodule _ _).mpr
  exact isHomogeneous_monomial (a ⟨n,j⟩) (idx_degree n j)

lemma hp_eval (a : Idx → ℂ) (n : ℕ) (z : E) : eval z (hp a n) = wit a n (fun _ => z) := by
  simp only [hp, map_sum, wit, ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul,
    ml_eval, eval_monomial]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  simp [Fin.prod_univ_two, idxExp, Finsupp.add_apply, Finsupp.single_apply]

lemma hp_coeff (a : Idx → ℂ) (n : ℕ) (j : Fin (n+1)) : coeff (idxExp n j) (hp a n) = a ⟨n,j⟩ := by
  classical
  rw [hp, coeff_sum]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    intro e
    apply hb
    apply Fin.ext
    simpa [idxExp, Finsupp.add_apply, Finsupp.single_apply] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) e
  · simp

lemma near_line {k : ℕ} {f g : E → ℂ} (h : Near k f g) (z : E) :
    Near k (fun t : ℂ => f (t • z)) (fun t : ℂ => g (t • z)) := by
  have H : Tendsto (fun t : ℂ => t • z) (𝓝 0) (𝓝 0) := by
    have H : ContinuousAt (fun t : ℂ => t • z) 0 := continuousAt_id.smul continuousAt_const
    simpa [ContinuousAt] using H
  have K : (fun t : ℂ => ‖t • z‖ ^ k) =O[𝓝 0] (fun t : ℂ => ‖t‖ ^ k) := by
    apply IsBigO.of_bound (‖z‖ ^ k)
    exact Eventually.of_forall fun t => by simp [norm_smul, mul_pow, mul_comm]
  exact (h.comp_tendsto H).trans K

lemma big_coeff (c : ℕ → ℂ) {k : ℕ} {f : ℂ → ℂ}
    (h : f =O[𝓝 0] (fun t : ℂ => ‖t‖ ^ k))
    (ha : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0) :
    ∀ d < k, c d = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    have H := ha.isBigO_sub_partialSum_pow (d+1)
    have Hsum (t : ℂ) : (FormalMultilinearSeries.ofScalars ℂ c).partialSum (d+1) t = c d * t^d := by
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      have hz : ∑ i ∈ Finset.range d, c i * t^i = 0 := Finset.sum_eq_zero fun i hi => by
        rw [ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).trans hd), zero_mul]
      rw [hz, zero_add]
    simp only [zero_add, Hsum] at H
    have L := (isLittleO_pow_sub_pow_sub (0 : ℂ) hd)
    have M := (isLittleO_pow_sub_pow_sub (0 : ℂ) (Nat.lt_succ_self d))
    have K := (h.trans_isLittleO (by simpa using L : (fun t : ℂ => ‖t‖ ^ k) =o[𝓝 0] fun t : ℂ => ‖t‖ ^ d)).sub
      (H.trans_isLittleO (by simpa using M : (fun t : ℂ => ‖t‖ ^ (d+1)) =o[𝓝 0] fun t : ℂ => ‖t‖ ^ d))
    simp only [sub_sub_cancel] at K
    have KN : (fun t : ℂ => c d * t^d) =o[𝓝[≠] 0] (fun t : ℂ => ‖t‖ ^ d) := K.mono nhdsWithin_le_nhds
    by_contra hc
    have B := (KN.def (show 0 < ‖c d‖ / 2 by positivity))
    have nz : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, hne⟩ := (B.and nz).exists
    simp only [norm_mul, norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg t) d)] at ht
    have hpos : 0 < ‖t‖ ^ d := pow_pos (norm_pos_iff.mpr hne) _
    have hle := le_of_mul_le_mul_right ht hpos
    have hp : 0 < ‖c d‖ := norm_pos_iff.mpr hc
    linarith

lemma hom_scale (p : P) (n : ℕ) (hp : p.IsHomogeneous n) (t : ℂ) (z : E) :
    eval (t • z) p = t^n * eval z p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have he := hp (mem_support_iff.mp hd)
  have de : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
    ext i
    fin_cases i <;> simp [Finsupp.add_apply, Finsupp.single_apply]
  have H : d 0 + d 1 = n := by
    rw [de, map_add, Finsupp.weight_single, Finsupp.weight_single] at he
    simpa using he
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, ← H, pow_add]
  ring

lemma poly_line (p : P) (z : E) : HasFPowerSeriesAt (fun t : ℂ => eval (t • z) p)
    (FormalMultilinearSeries.ofScalars ℂ (fun n => eval z (homogeneousComponent n p))) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  apply Eventually.of_forall
  intro t
  simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  have H (n : ℕ) : eval (t • z) (homogeneousComponent n p) = t^n * eval z (homogeneousComponent n p) :=
    hom_scale _ n (homogeneousComponent_isHomogeneous n p) t z
  simp_rw [← H]
  have HS : HasSum (fun n => eval (t • z) (homogeneousComponent n p))
      (∑ n ∈ Finset.range (p.totalDegree+1), eval (t • z) (homogeneousComponent n p)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [homogeneousComponent_eq_zero n p (by simpa using hn), map_zero]
  rwa [← map_sum, sum_homogeneousComponent] at HS

lemma wit_line (a : Idx → ℂ) (hr : (wit a).radius = ⊤) (z : E) :
    HasFPowerSeriesAt (fun t : ℂ => (wit a).sum (t • z))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => eval z (hp a n))) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  apply Eventually.of_forall
  intro t
  simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  have H (n : ℕ) : eval (t • z) (hp a n) = t^n * eval z (hp a n) := hom_scale _ _ (hp_hom a n) t z
  simp_rw [← H, hp_eval]
  have hw := ((wit a).hasFPowerSeriesOnBall (by simp [hr])).hasSum
    (y := t • z) (by simp [hr])
  simpa using hw

lemma compare {f : E → ℂ} {k : ℕ} {p : P} (h : Near k f (fun z => eval z p))
    (q : ℕ → P) (hq : ∀ z : E, HasFPowerSeriesAt (fun t : ℂ => f (t • z))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => eval z (q n))) 0) :
    ∀ d < k, q d = homogeneousComponent d p := by
  intro d hd
  apply MvPolynomial.funext
  intro z
  have H := (hq z).sub (poly_line p z)
  rw [← FormalMultilinearSeries.ofScalars_sub] at H
  exact sub_eq_zero.mp (big_coeff _ (near_line h z) H d hd)

lemma impossible (a : Idx → ℂ) (ha : AlgebraicIndependent ℚ a)
    (B : ℕ) (h : ∀ k : ℕ, k ≠ 0 → ∃ s : Finset ℂ, s.card ≤ B*k ∧
      ∀ i : Idx, i.1 < k → a i ∈ A s) : False := by
  let N := 2*B+1
  let e (ij : Fin N × Fin N) : Idx := ⟨ij.1.val+ij.2.val, ⟨ij.1.val, by omega⟩⟩
  have he : Function.Injective e := by
    intro i j h
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun x : Idx => x.2.val) h
    change i.1.val+i.2.val = j.1.val+j.2.val at h₁
    change i.1.val = j.1.val at h₂
    exact Prod.ext (Fin.ext h₂) (Fin.ext (by omega))
  obtain ⟨s, hs, hmem⟩ := h (2*N) (by dsimp [N]; omega)
  have H := alg_bound (a ∘ e) (ha.comp e he) s (fun i => hmem (e i) (by dsimp [e]; omega))
  have K : N*N ≤ B*(2*N) := (by simpa using H : N*N ≤ s.card).trans hs
  have L : B*(2*N) < N*N := by
    rw [← Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right <;> dsimp [N] <;> omega
  omega

end OMA404443

open OMA404443

theorem OMA.solution : type_of% @OMA.S_mo_404443.main := by
  intro h
  obtain ⟨a, ha, hb⟩ := small_ind
  have hr := wit_rad a hb
  have hd : Differentiable ℂ (wit a).sum := fun z =>
    ((wit a).analyticOnNhd z (by simp [hr])).differentiableAt
  obtain ⟨r, hstage⟩ := h 2 (by norm_num) (wit a).sum hd
  obtain ⟨_, B, H⟩ := stage_app r hstage
  apply impossible a ha B
  intro k hk
  obtain ⟨s, p, hs, hps, hnear⟩ := H k hk
  refine ⟨s, hs, ?_⟩
  rintro ⟨n,j⟩ hn
  have eq := compare hnear (hp a) (wit_line a hr) n hn
  have coef := congrArg (coeff (idxExp n j)) eq
  rw [hp_coeff, coeff_homogeneousComponent, if_pos (idx_degree n j)] at coef
  rw [coef]
  exact (ps_iff s p).mp hps _