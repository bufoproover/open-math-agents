import OMAStatements.S_mo_230285

open MeasureTheory
open scoped FourierTransform ENNReal ContDiff

namespace OMA.S_mo_230285

abbrev TD := TemperedDistribution R3 ℂ

noncomputable def ft : LTwo →L[ℂ] LTwo :=
  (Lp.fourierTransformₗᵢ R3 ℂ).toContinuousLinearEquiv.toContinuousLinearMap

noncomputable def emb (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure R3) →L[ℂ] TD := Lp.toTemperedDistributionCLM ℂ volume p

noncomputable def wt (t : ℝ) (x : R3) : ℂ := ((1 + ‖x‖ ^ 2) ^ t : ℝ)

noncomputable def graphMap : LTwo × LOne →L[ℂ] TD :=
  ((TemperedDistribution.smulLeftCLM ℂ (wt (-(3/4)))).comp ((emb 2).comp ft)).comp
    (ContinuousLinearMap.fst ℂ LTwo LOne) - (emb 1).comp (ContinuousLinearMap.snd ℂ LTwo LOne)

noncomputable def space : Submodule ℂ (LTwo × LOne) := graphMap.ker

noncomputable def incl : space →L[ℂ] LTwo :=
  (ContinuousLinearMap.fst ℂ LTwo LOne).comp space.subtypeL

theorem inj_emb (p : ℝ≥0∞) [Fact (1 ≤ p)] : Function.Injective (emb p) := by
  apply LinearMap.ker_eq_bot.mp
  exact Lp.ker_toTemperedDistributionCLM_eq_bot

theorem graph_eq (f : LTwo) (g : LOne) : (f, g) ∈ space ↔
    TemperedDistribution.smulLeftCLM ℂ (wt (-(3/4))) (emb 2 (ft f)) = emb 1 g := by
  change graphMap (f, g) = 0 ↔ _
  exact sub_eq_zero

theorem incl_inj : Function.Injective incl := by
  intro x y h
  change x.val.1 = y.val.1 at h
  apply Subtype.ext
  apply Prod.ext h
  apply inj_emb 1
  exact ((graph_eq _ _).mp x.property).symm.trans
    (h ▸ (graph_eq _ _).mp y.property)

theorem emb_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure R3)) (u : SchwartzMap R3 ℂ) :
    emb p f u = ∫ x, u x • f x := Lp.toTemperedDistribution_apply f u

theorem emb_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : Lp ℂ p (volume : Measure R3)) (g : Lp ℂ q (volume : Measure R3)) :
    emb p f = emb q g ↔ (fun x => f x) =ᵐ[volume] (fun x => g x) := by
  constructor
  · intro h
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp f).locallyIntegrable (show 1 ≤ p from Fact.out))
      ((Lp.memLp g).locallyIntegrable (show 1 ≤ q from Fact.out))
    intro u hu hc
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ u) := hc.comp_left rfl
    have hu' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ u) := by fun_prop
    let v := hc'.toSchwartzMap hu'
    have he := congrArg (fun T : TD => T v) h
    rw [emb_apply, emb_apply] at he
    simpa [v, Complex.real_smul] using he
  · intro h
    ext u
    rw [emb_apply, emb_apply]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]

theorem compat : InterpolationCompatible incl.toLinearMap := by
  have ht : ContinuousSMul ℂ TD := by
    constructor
    apply PointwiseConvergenceCLM.continuous_of_continuous_eval
    intro u
    change Continuous (fun p : ℂ × TD => p.1 • p.2 u)
    exact continuous_fst.smul ((continuous_eval_const u).comp continuous_snd)
  refine ⟨TD, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ht, (emb 2).comp incl, emb 1, (inj_emb 2).comp incl_inj, inj_emb 1, ?_⟩
  intro x g
  exact emb_eq (incl x) g

theorem wt_mem : MemLp (wt (-(3/4))) ⊤ (volume : Measure R3) := by
  have ht : (wt (-(3/4))).HasTemperateGrowth := by unfold wt; fun_prop
  apply memLp_top_of_bound ht.1.continuous.aestronglyMeasurable 1
  filter_upwards with x
  rw [wt, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num)

theorem graph_ae (x : space) :
    (fun ξ => wt (-(3/4)) ξ * ft (incl x) ξ) =ᵐ[volume] (fun ξ => x.val.2 ξ) := by
  let f := ft (incl x)
  let a : Lp ℂ ⊤ (volume : Measure R3) := wt_mem.toLp _
  have hd : emb 2 (a • f) = emb 1 x.val.2 := by
    change Lp.toTemperedDistribution (a • f : LTwo) = emb 1 x.val.2
    rw [Lp.toTemperedDistribution_smul_eq (by unfold wt; fun_prop) wt_mem f]
    exact (graph_eq _ _).mp x.property
  have he := (emb_eq _ _).mp hd
  filter_upwards [he, Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) a f, wt_mem.coeFn_toLp] with ξ h hg hw
  simpa [hg, a, hw, smul_eq_mul, f] using h

theorem weight_bound (r : ℝ) (hr : 0 ≤ r) :
    (1 + r ^ 2) ^ (3/4 : ℝ) ≤ 2 * (1 + r ^ (3/2 : ℝ)) := by
  have ht : (2 : ℝ) ^ (3/4 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  by_cases h : r ≤ 1
  · calc
      _ ≤ (2 : ℝ) ^ (3/4 : ℝ) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
      _ ≤ 2 := ht
      _ ≤ _ := by have := Real.rpow_nonneg hr (3/2); linarith
  · calc
      _ ≤ (2 * r ^ 2) ^ (3/4 : ℝ) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
      _ = (2 : ℝ) ^ (3/4 : ℝ) * r ^ (3/2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg r), ← Real.rpow_natCast_mul hr]
        norm_num
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hr (3/2))
        linarith

theorem incl_condition (x : space) : FourierCondition (incl x) := by
  change Integrable (fun ξ : R3 => ‖ft (incl x) ξ‖ / (1 + ‖ξ‖ ^ (3/2 : ℝ))) volume
  have hi : Integrable (fun ξ : R3 => (2 : ℝ) * ‖x.val.2 ξ‖) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp x.val.2)).norm.const_mul 2
  refine hi.mono' ?_ ?_
  · have hm := (Lp.memLp (ft (incl x))).aestronglyMeasurable.norm.aemeasurable
    have hd : Continuous (fun ξ : R3 => 1 + ‖ξ‖ ^ (3/2 : ℝ)) := by
      fun_prop (disch := positivity)
    exact (hm.div hd.aemeasurable).aestronglyMeasurable
  · filter_upwards [graph_ae x] with ξ hξ
    rw [← hξ, norm_mul, wt, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2),
      Real.norm_of_nonneg (by positivity)]
    have hb := weight_bound ‖ξ‖ (norm_nonneg ξ)
    have ha : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ (3/4 : ℝ) := by positivity
    have hd : (0 : ℝ) < 1 + ‖ξ‖ ^ (3/2 : ℝ) := by positivity
    apply (div_le_iff₀ hd).2
    calc
      _ = ((1 + ‖ξ‖ ^ 2) ^ (3/4 : ℝ)) *
          (((1 + ‖ξ‖ ^ 2) ^ (3/4 : ℝ))⁻¹ * ‖ft (incl x) ξ‖) := by field_simp
      _ ≤ (2 * (1 + ‖ξ‖ ^ (3/2 : ℝ))) *
          (((1 + ‖ξ‖ ^ 2) ^ (3/4 : ℝ))⁻¹ * ‖ft (incl x) ξ‖) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ac_rfl

theorem sob_incl (s : ℝ) (hs : 0 < s) (f : LTwo)
    (hf : TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution f)) :
    f ∈ Set.range incl := by
  have hm : TemperedDistribution.MemSobolev (s + 3/2) 2
      (TemperedDistribution.besselPotential R3 ℂ (-(3/2)) (emb 2 f)) := by
    rw [TemperedDistribution.memSobolev_besselPotential_iff, show -(3/2 : ℝ) + (s + 3/2) = s by ring]
    exact hf
  have hn : (Module.finrank ℝ R3 : ℝ) < 2 * (s + 3/2) := by
    simp [R3]
    linarith
  obtain ⟨g, hg⟩ := hm.fourier_memL1 hn
  change 𝓕 (TemperedDistribution.besselPotential R3 ℂ (-(3/2)) (Lp.toTemperedDistribution f)) = emb 1 g at hg
  rw [TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
    Lp.fourier_toTemperedDistribution_eq, show -(3/2 : ℝ) / 2 = -(3/4) by ring] at hg
  exact ⟨⟨(f, g), (graph_eq f g).2 hg⟩, rfl⟩

end OMA.S_mo_230285

open OMA.S_mo_230285

theorem OMA.solution : type_of% @OMA.S_mo_230285.main := by
  have hc : IsClosed (space : Set (LTwo × LOne)) := graphMap.isClosed_ker
  exact ⟨space, inferInstance, inferInstance, hc.completeSpace_coe, incl.toLinearMap,
    incl_inj, incl_condition, sob_incl, compat⟩