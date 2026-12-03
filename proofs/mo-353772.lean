import OMAStatements.S_mo_353772

open MeasureTheory ProbabilityTheory Filter Set intervalIntegral
open scoped Topology

namespace OMA.S_mo_353772

noncomputable def P (m : Measure ℝ) (x : ℝ) : ℝ := ∫ z in (0 : ℝ)..x, cdf m z
noncomputable def J (m : Measure ℝ) (x u : ℝ) : ℝ := P m (x+u) - P m x

lemma uIoc_fin (a b : ℝ) : (volume : Measure ℝ) (uIoc a b) ≠ ⊤ := by
  exact ne_of_lt ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top)

lemma cdf_int (m : Measure ℝ) (x a b : ℝ) :
    IntervalIntegrable (fun z => cdf m (x+z)) volume a b := by
  rw [intervalIntegrable_iff]
  apply Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (uIoc_fin a b)).integrable
  · exact ((monotone_cdf m).measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg m _)] using cdf_le_one m (x+z))

lemma cdf_int_id (m : Measure ℝ) (a b : ℝ) : IntervalIntegrable (cdf m : ℝ → ℝ) volume a b := by
  simpa only [zero_add] using cdf_int m 0 a b

lemma P_sub (m : Measure ℝ) (x y : ℝ) : P m y - P m x = ∫ z in x..y, cdf m z := by
  have h := integral_add_adjacent_intervals (cdf_int_id m 0 x) (cdf_int_id m x y)
  unfold P
  linarith

lemma P_cont (m : Measure ℝ) : Continuous (P m) := by
  apply Metric.continuous_iff.2
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq, P_sub]
  apply lt_of_le_of_lt _ hy
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  simpa [abs_sub_comm] using (norm_integral_le_of_norm_le_const (a := x) (b := y)
    (C := 1) (f := (cdf m : ℝ → ℝ)) (fun z _ => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg m z)] using cdf_le_one m z))

lemma J_eq (m : Measure ℝ) (x u : ℝ) : J m x u = ∫ z in (0 : ℝ)..u, cdf m (x+z) := by
  unfold J
  rw [P_sub]
  simpa only [add_zero] using (integral_comp_add_left (a := 0) (b := u) (cdf m : ℝ → ℝ) x).symm

lemma J_bound (m : Measure ℝ) (x u : ℝ) : |J m x u| ≤ |u| := by
  rw [J_eq, ← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const (a := 0) (b := u)
    (C := 1) (f := fun z => cdf m (x+z)) (fun z _ => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg m _)] using cdf_le_one m (x+z)))

lemma J_mono (m : Measure ℝ) {x y u v : ℝ} (hxy : x ≤ y) (huv : u ≤ v) :
    J m y u - J m x u ≤ J m y v - J m x v := by
  have key (w : ℝ) : J m w v - J m w u = ∫ z in u..v, cdf m (w+z) := by
    have h := integral_add_adjacent_intervals (cdf_int m w 0 u) (cdf_int m w u v)
    rw [J_eq, J_eq]
    linarith
  have h := intervalIntegral.integral_mono huv (cdf_int m x u v) (cdf_int m y u v)
    (fun z => monotone_cdf m (add_le_add_left hxy z))
  rw [← key x, ← key y] at h
  linarith

lemma J_lim (m : Measure ℝ) {l : Filter ℝ} [l.IsCountablyGenerated] {c : ℝ}
    (h : ∀ z : ℝ, Tendsto (fun x => cdf m (x+z)) l (𝓝 c)) (u : ℝ) :
    Tendsto (fun x => J m x u) l (𝓝 (c*u)) := by
  have hh : Tendsto (fun x => ∫ z in (0 : ℝ)..u, cdf m (x+z)) l
      (𝓝 (∫ z in (0 : ℝ)..u, c)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact Eventually.of_forall (fun x => ((monotone_cdf m).measurable.comp
        (measurable_const.add measurable_id)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun x => Eventually.of_forall (fun z _ => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg m _)] using cdf_le_one m (x+z)))
    · exact intervalIntegrable_iff.2 (integrableOn_const (uIoc_fin 0 u))
    · exact Eventually.of_forall (fun z _ => h z)
  simpa only [J_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hh

noncomputable def K (m : Measure ℝ) (a b x u : ℝ) : ℝ := Real.exp (-a*u^2 - b*J m x u)
noncomputable def G (a b u : ℝ) : ℝ := Real.exp (b^2/(2*a)) * Real.exp (-(a/2)*u^2)

lemma K_bound (m : Measure ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (x u : ℝ) :
    K m a b x u ≤ G a b u := by
  unfold K G
  rw [← Real.exp_add, Real.exp_le_exp]
  have h₁ : -J m x u ≤ |u| := (neg_le_abs _).trans (J_bound m x u)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hb
  have h₃ : b*|u| - (a/2)*u^2 ≤ b^2/(2*a) := by
    apply (le_div_iff₀ (show 0 < 2*a by positivity)).2
    have hh := sq_nonneg (a*|u|-b)
    rw [sub_sq, mul_pow, sq_abs] at hh
    nlinarith only [hh]
  linarith

lemma K_cont_u (m : Measure ℝ) (a b x : ℝ) : Continuous (K m a b x) := by
  unfold K J
  have hp := P_cont m
  fun_prop

lemma J_cont_x (m : Measure ℝ) (u : ℝ) : Continuous (fun x => J m x u) := by
  unfold J
  exact ((P_cont m).comp (continuous_id.add continuous_const)).sub (P_cont m)

lemma G_int {a : ℝ} (ha : 0 < a) (b : ℝ) : Integrable (G a b) := by
  exact (integrable_exp_neg_mul_sq (show 0 < a/2 by positivity)).const_mul _

lemma G_weight_int {a : ℝ} (ha : 0 < a) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun u => ‖-u/t‖ * G a b u) := by
  have hh := ((integrable_mul_exp_neg_mul_sq (show 0 < a/2 by positivity)).norm).const_mul
    (Real.exp (b^2/(2*a)) / t)
  convert hh using 1
  ext u
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos ht, abs_of_pos (Real.exp_pos _), G]
  ring

lemma weight_bound (m : Measure ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (w : ℝ → ℝ) (x u : ℝ) : ‖w u * K m a b x u‖ ≤ ‖w u‖ * G a b u := by
  have hp : 0 < K m a b x u := Real.exp_pos _
  rw [norm_mul, Real.norm_eq_abs (K m a b x u), abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (K_bound m ha hb x u) (norm_nonneg _)

lemma K_weight_int (m : Measure ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {w : ℝ → ℝ} (hw : Continuous w) (hi : Integrable (fun u => ‖w u‖ * G a b u)) (x : ℝ) :
    Integrable (fun u => w u * K m a b x u) := by
  exact Integrable.mono' hi ((hw.mul (K_cont_u m a b x)).aestronglyMeasurable)
    (Eventually.of_forall (weight_bound m ha hb w x))

lemma K_int (m : Measure ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (x : ℝ) :
    Integrable (K m a b x) := by
  simpa using K_weight_int m ha hb (w := fun _ => 1) continuous_const (by simpa using G_int ha b) x

lemma int_pos_aux {f : ℝ → ℝ} (hi : Integrable f) (hp : ∀ u, 0 < f u) : 0 < ∫ u, f u := by
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun u => (hp u).le)) hi]
  have h : Function.support f = univ := Set.eq_univ_of_forall (fun u => (hp u).ne')
  simp [h]

noncomputable def D (m : Measure ℝ) (a b x : ℝ) : ℝ := ∫ u, K m a b x u
noncomputable def N (m : Measure ℝ) (a b t x : ℝ) : ℝ := ∫ u, (-u/t) * K m a b x u
noncomputable def Q (m : Measure ℝ) (a b t x : ℝ) : ℝ := N m a b t x / D m a b x

lemma D_pos (m : Measure ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (x : ℝ) : 0 < D m a b x :=
  int_pos_aux (K_int m ha hb x) (fun _ => Real.exp_pos _)

lemma Q_mono (m : Measure ℝ) {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) :
    Monotone (Q m a b t) := by
  intro x y hxy
  let R : ℝ → ℝ := fun u => Real.exp (-b * (J m y u - J m x u))
  have hR : Antitone R := by
    intro u v huv
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (J_mono m hxy huv) (neg_nonpos.mpr hb)
  have hKR (u : ℝ) : K m a b y u = R u * K m a b x u := by
    unfold K R
    rw [← Real.exp_add]
    congr 1
    ring
  let q := Q m a b t x
  let α := R (-t*q)
  let L : ℝ → ℝ → ℝ := fun z u => (-u/t - q) * K m a b z u
  have hw : Continuous (fun u : ℝ => -u/t) := continuous_id.neg.div_const t
  have hi (z : ℝ) : Integrable (fun u => (-u/t) * K m a b z u) :=
    K_weight_int m ha hb hw (G_weight_int ha b ht) z
  have hL (z : ℝ) : Integrable (L z) := by
    simpa only [L, sub_mul, Pi.sub_def] using (hi z).sub ((K_int m ha hb z).const_mul q)
  have hLi (z : ℝ) : (∫ u, L z u) = N m a b t z - q * D m a b z := by
    simp only [L, N, D, sub_mul, MeasureTheory.integral_sub (hi z) ((K_int m ha hb z).const_mul q), MeasureTheory.integral_const_mul]
  have hzero : N m a b t x - q * D m a b x = 0 := by
    dsimp only [q, Q]
    rw [div_mul_cancel₀ _ (D_pos m ha hb x).ne', sub_self]
  have hpt (u : ℝ) : 0 ≤ L y u - α * L x u := by
    simp only [L, hKR u]
    have heq : (-u/t - q) * (R u * K m a b x u) - α * ((-u/t - q) * K m a b x u) =
        ((-u/t - q) * (R u - α)) * K m a b x u := by ring
    rw [heq]
    apply mul_nonneg _ (Real.exp_pos _).le
    rcases le_total u (-t*q) with h | h
    · apply mul_nonneg _ (sub_nonneg.mpr (hR h))
      apply sub_nonneg.mpr
      exact (le_div_iff₀ ht).2 (by nlinarith only [h])
    · apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr (hR h))
      apply sub_nonpos.mpr
      exact (div_le_iff₀ ht).2 (by nlinarith only [h])
  have hI : 0 ≤ ∫ u, L y u - α * L x u := MeasureTheory.integral_nonneg hpt
  rw [MeasureTheory.integral_sub (hL y) ((hL x).const_mul α), MeasureTheory.integral_const_mul,
    hLi, hLi, hzero, mul_zero, sub_zero] at hI
  change q ≤ N m a b t y / D m a b y
  exact (le_div_iff₀ (D_pos m ha hb y)).2 (by linarith)

lemma K_lim (m : Measure ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {w j : ℝ → ℝ} (hw : Continuous w) (hi : Integrable (fun u => ‖w u‖ * G a b u))
    {l : Filter ℝ} [l.IsCountablyGenerated] (hj : ∀ u, Tendsto (fun x => J m x u) l (𝓝 (j u))) :
    Tendsto (fun x => ∫ u, w u * K m a b x u) l
      (𝓝 (∫ u, w u * Real.exp (-a*u^2 - b*j u))) := by
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u => ‖w u‖ * G a b u)
  · exact Eventually.of_forall (fun x => (hw.mul (K_cont_u m a b x)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun x => Eventually.of_forall (weight_bound m ha hb w x))
  · exact hi
  · apply Eventually.of_forall
    intro u
    exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hj u))))

lemma Q_cont (m : Measure ℝ) {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) :
    Continuous (Q m a b t) := by
  apply continuous_iff_continuousAt.2
  intro x
  have hj (u : ℝ) := (J_cont_x m u).continuousAt (x := x)
  have hn : Tendsto (N m a b t) (𝓝 x) (𝓝 (N m a b t x)) :=
    K_lim m ha hb (continuous_id.neg.div_const t) (G_weight_int ha b ht) hj
  have hd : Tendsto (D m a b) (𝓝 x) (𝓝 (D m a b x)) := by
    unfold D
    simpa only [K, one_mul] using K_lim m ha hb (w := fun _ => 1) continuous_const
      (by simpa using G_int ha b) hj
  exact hn.div hd (D_pos m ha hb x).ne'

lemma linear_gauss (a t c : ℝ) (ha : 0 < a) (ht : 0 < t) :
    let k := fun u : ℝ => Real.exp (-a*u^2 - (2*a*t)*(c*u))
    0 < (∫ u, k u) ∧ (∫ u, (-u/t)*k u) = c * (∫ u, k u) := by
  dsimp only
  let k := fun u : ℝ => Real.exp (-a*u^2 - (2*a*t)*(c*u))
  let g := fun u : ℝ => Real.exp (a*(t*c)^2) * Real.exp (-a*u^2)
  change 0 < (∫ u, k u) ∧ (∫ u, (-u/t)*k u) = c * (∫ u, k u)
  have he (u : ℝ) : k (-(t*c)+u) = g u := by
    unfold k g
    rw [← Real.exp_add]
    congr 1
    ring
  have hd : (∫ u, k u) = ∫ u, g u := by
    rw [← integral_add_left_eq_self k (-(t*c))]
    simp only [he]
  have hg : Integrable g := (integrable_exp_neg_mul_sq ha).const_mul _
  have hgu : Integrable (fun u => (-u/t)*g u) := by
    convert (integrable_mul_exp_neg_mul_sq ha).const_mul (-Real.exp (a*(t*c)^2)/t) using 1
    ext u
    unfold g
    ring
  have hz : (∫ u, (-u/t)*g u) = 0 := by
    have hh := integral_neg_eq_self (fun u => (-u/t)*g u) (volume : Measure ℝ)
    simp only [g, neg_neg, neg_sq] at hh
    rw [show (fun u : ℝ => u/t*(Real.exp (a*(t*c)^2)*Real.exp (-a*u^2))) =
       (fun u : ℝ => -((-u/t)* (Real.exp (a*(t*c)^2)*Real.exp (-a*u^2)))) by
         ext u; ring, MeasureTheory.integral_neg] at hh
    dsimp only [g]
    linarith
  rw [hd]
  refine ⟨int_pos_aux hg (fun u => by unfold g; positivity), ?_⟩
  rw [← integral_add_left_eq_self (fun u => (-u/t)*k u) (-(t*c))]
  simp only [he]
  have hfun (u : ℝ) : (-( -(t*c)+u)/t)*g u = (-u/t)*g u + c*g u := by
    field_simp [ht.ne']
    ring
  simp only [hfun, MeasureTheory.integral_add hgu (hg.const_mul c), hz, zero_add, MeasureTheory.integral_const_mul]

lemma Q_lim (m : Measure ℝ) {a b t c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t)
    (hab : b = 2*a*t) {l : Filter ℝ} [l.IsCountablyGenerated]
    (h : ∀ z : ℝ, Tendsto (fun x => cdf m (x+z)) l (𝓝 c)) :
    Tendsto (Q m a b t) l (𝓝 c) := by
  let k := fun u : ℝ => Real.exp (-a*u^2 - b*(c*u))
  have hn : Tendsto (N m a b t) l (𝓝 (∫ u, (-u/t)*k u)) :=
    K_lim m ha hb (continuous_id.neg.div_const t) (G_weight_int ha b ht) (J_lim m h)
  have hd : Tendsto (D m a b) l (𝓝 (∫ u, k u)) := by
    unfold D
    simpa only [one_mul] using K_lim m ha hb (w := fun _ => 1) continuous_const
      (by simpa using G_int ha b) (J_lim m h)
  have he : 0 < (∫ u, k u) ∧ (∫ u, (-u/t)*k u) = c * (∫ u, k u) := by
    simpa only [k, hab] using linear_gauss a t c ha ht
  have hq := hn.div hd he.1.ne'
  rw [he.2, mul_div_cancel_right₀ _ he.1.ne'] at hq
  exact hq

lemma Q_eq (m : Measure ℝ) (σ t : ℝ) (ht : 0 < t) :
    burgersValue m σ t = Q m ((1/σ^2)/(2*t)) (1/σ^2) t := by
  funext x
  have hh (u : ℝ) : coleHopfKernel m σ t x (x+u) = K m ((1/σ^2)/(2*t)) (1/σ^2) x u := by
    unfold coleHopfKernel K J
    rw [P_sub]
    congr 1
    ring
  unfold burgersValue Q N D
  rw [if_neg ht.ne']
  rw [← integral_add_left_eq_self (fun y => (x-y)/t * coleHopfKernel m σ t x y) x,
    ← integral_add_left_eq_self (coleHopfKernel m σ t x) x]
  simp only [hh, sub_add_eq_sub_sub, sub_self, zero_sub]

end OMA.S_mo_353772

open OMA.S_mo_353772 in
theorem OMA.solution : type_of% @OMA.S_mo_353772.main := by
  intro m hm σ T hσ hT t ht
  dsimp only
  by_cases hz : t = 0
  · subst t
    rw [show burgersValue m σ 0 = (cdf m : ℝ → ℝ) by
      funext x
      simp [burgersValue]]
    exact ⟨monotone_cdf m, (cdf m).right_continuous, tendsto_cdf_atBot m, tendsto_cdf_atTop m⟩
  · have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    rw [Q_eq m σ t hp]
    have hb : 0 < 1/σ^2 := by positivity
    have ha : 0 < (1/σ^2)/(2*t) := by positivity
    have hab : 1/σ^2 = 2*((1/σ^2)/(2*t))*t := by field_simp [hp.ne']
    refine ⟨Q_mono m ha hb.le hp, fun x => (Q_cont m ha hb.le hp).continuousAt.continuousWithinAt, ?_, ?_⟩
    · apply Q_lim m ha hb.le hp hab
      intro z
      exact (tendsto_cdf_atBot m).comp (tendsto_atBot_add_const_right _ z tendsto_id)
    · apply Q_lim m ha hb.le hp hab
      intro z
      exact (tendsto_cdf_atTop m).comp (tendsto_atTop_add_const_right _ z tendsto_id)