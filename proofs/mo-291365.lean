import OMAStatements.S_mo_291365

open Filter Topology MeasureTheory

namespace OMA.DualityProof

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma normLine (hs : OMA.S_mo_291365.IsUniformlySmooth X) {x : X} (hx : x ≠ 0)
    (h : X) (f : X →L[ℝ] ℝ) (hf : ‖f‖ = 1) (hfx : f x = ‖x‖) :
    HasDerivAt (fun t : ℝ => ‖x + t • h‖) (f h) 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd : 0 < ‖h‖ + 1 := by positivity
  obtain ⟨δ, hδ, hu⟩ := hs (ε / (‖h‖ + 1)) (div_pos hε hd)
  let a : ℝ := ‖x‖⁻¹
  have ha (v : X) : ‖a • v‖ = a * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  have hax : ‖a • x‖ = 1 := by
    rw [ha]
    exact inv_mul_cancel₀ hr.ne'
  have hc : Continuous (fun t : ℝ => ‖a • (t • h)‖) :=
    (continuous_const.smul (continuous_id.smul continuous_const)).norm
  have he : ∀ᶠ t : ℝ in 𝓝 0, ‖a • (t • h)‖ < δ :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [he] with t ht
  have hh := hu (a • x) (a • (t • h)) hax ht.le
  rw [← smul_add, ← smul_sub, ha, ha, ha] at hh
  have hsm : ‖x + t • h‖ + ‖x - t • h‖ ≤ 2 * ‖x‖ + (ε / (‖h‖ + 1)) * ‖t • h‖ := by
    calc
      _ = ‖x‖ * (a * ‖x + t • h‖ + a * ‖x - t • h‖) := by
        dsimp [a]
        field_simp [hr.ne']
      _ ≤ ‖x‖ * (2 + ε / (‖h‖ + 1) * (a * ‖t • h‖)) :=
        mul_le_mul_of_nonneg_left hh hr.le
      _ = _ := by
        dsimp [a]
        field_simp [hr.ne', hd.ne']
  have hl (v : X) : f v ≤ ‖v‖ := by
    have hv := f.le_opNorm v
    rw [hf, one_mul, Real.norm_eq_abs] at hv
    exact (le_abs_self _).trans hv
  have hp := hl (x + t • h)
  have hm := hl (x - t • h)
  simp only [map_add, map_sub, map_smul, hfx, smul_eq_mul] at hp hm
  have hεh : ε / (‖h‖ + 1) * ‖h‖ ≤ ε := by
    calc
      _ ≤ ε / (‖h‖ + 1) * (‖h‖ + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ _ hd.ne'
  have hb := mul_le_mul_of_nonneg_right hεh (abs_nonneg t)
  rw [norm_smul, Real.norm_eq_abs] at hsm
  simp only [zero_smul, add_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith : 0 ≤ ‖x + t • h‖ - ‖x‖ - t * f h)]
  linarith only [hsm, hm, hb]

lemma powerLine {p : ℝ} (hp : 1 < p) (hs : OMA.S_mo_291365.IsUniformlySmooth X)
    (x h : X) : ∃ d : ℝ, HasDerivAt (fun t : ℝ => ‖x + t • h‖ ^ p / p) d 0 := by
  by_cases hx : x = 0
  · subst x
    refine ⟨0, ?_⟩
    have hd : HasDerivAt (fun r : ℝ => r ^ p) 0 0 := by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using
        (Real.hasDerivAt_rpow_const (x := 0) (p := p) (Or.inr hp.le))
    have he : Continuous (fun t : ℝ => ‖t • h‖) :=
      (continuous_id.smul continuous_const).norm
    have ht : Tendsto (fun t : ℝ => ‖t • h‖) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul, norm_zero] using (he.continuousAt (x := (0 : ℝ))).tendsto
    have hh : 0 < ‖h‖ + 1 := by positivity
    have hn : 0 < p := by linarith
    have hder : HasDerivAt (fun t : ℝ => ‖t • h‖ ^ p) 0 0 := by
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hb := hd.isLittleO.bound (div_pos hε hh)
      filter_upwards [ht.eventually hb] with t ht'
      simp only [sub_zero, smul_zero, zero_smul, norm_zero, Real.zero_rpow hn.ne',
        norm_smul, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (norm_nonneg h)] at ht' ⊢
      have hεh : ε / (‖h‖ + 1) * ‖h‖ ≤ ε := by
        calc
          _ ≤ ε / (‖h‖ + 1) * (‖h‖ + 1) := by gcongr; linarith
          _ = ε := div_mul_cancel₀ _ hh.ne'
      calc
        _ ≤ ε / (‖h‖ + 1) * (|t| * ‖h‖) := ht'
        _ = ε / (‖h‖ + 1) * ‖h‖ * |t| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hεh (abs_nonneg _)
    simpa using hder.div_const p
  · obtain ⟨f, hf, hfx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    exact ⟨_, ((normLine hs hx h f hf hfx).rpow_const (Or.inr hp.le)).div_const p⟩

lemma derivative {p : ℝ} (hp : 1 < p) (hs : OMA.S_mo_291365.IsUniformlySmooth X)
    (x h : X) (f : X →L[ℝ] ℝ)
    (hf : ∀ y : X, ‖x‖ ^ p / p + f (y - x) ≤ ‖y‖ ^ p / p) :
    HasDerivAt (fun t : ℝ => ‖x + t • h‖ ^ p / p) (f h) 0 := by
  obtain ⟨d, hd⟩ := powerLine hp hs x h
  have hmin : IsLocalMin (fun t : ℝ => ‖x + t • h‖ ^ p / p - t * f h) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have ht := hf (x + t • h)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at ht
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    linarith
  have hz := hmin.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id (0 : ℝ)).mul_const (f h)))
  simp only [one_mul] at hz
  rwa [sub_eq_zero.mp hz] at hd

end OMA.DualityProof

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_291365.main := by
  intro X _ _ _ _ hs p hp J hJ
  have hp0 : 0 < p := by linarith
  let F : X → ℝ := fun z => ‖z‖ ^ p / p
  let W := toWeakSpace ℝ X
  have H (x y : X) : F x + J (W x) (y - x) ≤ F y :=
    (hJ x (J (W x))).mp rfl y
  have D (x h : X) : HasDerivAt (fun t : ℝ => F (x + t • h)) (J (W x) h) 0 :=
    OMA.DualityProof.derivative hp hs x h (J (W x)) (H x)
  constructor
  · intro cj h
    let g : WeakSpace ℝ X → ℝ → ℝ := fun w t => J (w + t • W h) h
    have cg : Continuous (Function.uncurry g) :=
      ((WeakDual.eval_continuous h).comp cj).comp
        (continuous_fst.add (continuous_snd.smul continuous_const))
    have ci : Continuous (fun w : WeakSpace ℝ X => ∫ t in (0 : ℝ)..1, g w t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cg 0 1
    have eqi (w : WeakSpace ℝ X) : (∫ t in (0 : ℝ)..1, g w t) =
        F (W.symm w + h) - F (W.symm w) := by
      have ct : Continuous (g w) := cg.comp (continuous_const.prodMk continuous_id)
      have dh (t : ℝ) : HasDerivAt (fun s : ℝ => F (W.symm w + s • h)) (g w t) t := by
        have hi : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
        have ht := (D (W.symm w + t • h) h).comp_of_eq t
          (h := fun s : ℝ => s - t) hi (sub_self t).symm
        rw [mul_one] at ht
        have e (s : ℝ) : W.symm w + t • h + (s - t) • h = W.symm w + s • h := by
          rw [add_assoc, ← add_smul, show t + (s - t) = s by ring]
        have eg : W (W.symm w + t • h) = w + t • W h := by simp
        rw [eg] at ht
        simpa [Function.comp_def, e, g] using ht
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => dh t) (ct.intervalIntegrable 0 1)
      simpa using hi
    have ce := ci.const_mul p
    convert ce using 1
    funext w
    rw [eqi]
    change ‖W.symm w + h‖ ^ p - ‖W.symm w‖ ^ p =
      p * (‖W.symm w + h‖ ^ p / p - ‖W.symm w‖ ^ p / p)
    field_simp [hp0.ne']
  · intro cF
    have c (h : X) : Continuous (fun w : WeakSpace ℝ X => F (W.symm w + h) - F (W.symm w)) := by
      convert (cF h).div_const p using 1
      funext w
      exact (sub_div _ _ _).symm
    apply WeakDual.continuous_of_continuous_eval
    intro h
    rw [continuous_iff_continuousAt]
    intro w
    change Tendsto (fun v : WeakSpace ℝ X => J v h) (𝓝 w) (𝓝 (J w h))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hd := (D (W.symm w) h).isLittleO.bound (show 0 < ε / 2 by positivity)
    have hj : J (W (W.symm w)) h = J w h := by simp
    rw [hj] at hd
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hd
    let t : ℝ := δ / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have hδt : t < δ := by dsimp [t]; linarith
    have bp := hb (y := t) (by simpa [Real.dist_eq, abs_of_pos ht] using hδt)
    have bm := hb (y := -t) (by simpa [Real.dist_eq, abs_of_pos ht] using hδt)
    simp only [zero_smul, add_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs,
      abs_neg, abs_of_pos ht] at bp bm
    let U : WeakSpace ℝ X → ℝ := fun v => (F (W.symm v + t • h) - F (W.symm v)) / t
    let L : WeakSpace ℝ X → ℝ := fun v => (F (W.symm v + (-t) • h) - F (W.symm v)) / (-t)
    have hu : U w < J w h + ε := by
      apply (div_lt_iff₀ ht).mpr
      have b := (abs_le.mp bp).2
      nlinarith only [b, mul_pos hε ht]
    have hl : J w h - ε < L w := by
      apply (lt_div_iff_of_neg (neg_lt_zero.mpr ht)).mpr
      have b := (abs_le.mp bm).2
      nlinarith only [b, mul_pos hε ht]
    have eu : ∀ᶠ v in 𝓝 w, U v < J w h + ε :=
      ((c (t • h)).div_const t).continuousAt.eventually_lt continuousAt_const hu
    have el : ∀ᶠ v in 𝓝 w, J w h - ε < L v :=
      continuousAt_const.eventually_lt ((c ((-t) • h)).div_const (-t)).continuousAt hl
    filter_upwards [eu, el] with v vu vl
    have bound (r : ℝ) : F (W.symm v) + r * J v h ≤ F (W.symm v + r • h) := by
      have hh := H (W.symm v) (W.symm v + r • h)
      rw [add_sub_cancel_left] at hh
      have e : W (W.symm v) = v := W.apply_symm_apply v
      rw [e] at hh
      have hm : J v (r • h) = r * J v h := map_smul (show X →L[ℝ] ℝ from J v) r h
      rwa [hm] at hh
    have bu : J v h ≤ U v := (le_div_iff₀ ht).mpr (by linarith [bound t])
    have bl : L v ≤ J v h := (div_le_iff_of_neg (neg_lt_zero.mpr ht)).mpr
      (by linarith [bound (-t)])
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
