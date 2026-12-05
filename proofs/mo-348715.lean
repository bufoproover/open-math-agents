import OMAStatements.S_mo_348715

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal

namespace OMA.Metric348715

lemma prob_tests {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ f : ℕ → BoundedContinuousFunction E NNReal,
      (∀ n x, f n x ≤ 1) ∧
      ∀ μ ν : ProbabilityMeasure E,
        (∀ n, (∫⁻ x, ↑(f n x) ∂(μ : Measure E)) = ∫⁻ x, ↑(f n x) ∂(ν : Measure E)) → μ = ν := by
  classical
  obtain ⟨b, hb⟩ := exists_seq_basis E
  let C (s : Finset ℕ) : Set E := ⋂ i ∈ s, (b i)ᶜ
  have hc (s : Finset ℕ) : IsClosed (C s) :=
    isClosed_biInter (s := (s : Set ℕ)) fun i _ => (hb.isOpen ⟨i, rfl⟩).isClosed_compl
  have hpi : IsPiSystem (Set.range C) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    refine ⟨s ∪ t, ?_⟩
    ext x
    simp [C, Finset.mem_union, or_imp, forall_and]
  have hg : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom (Set.range C) := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := E), hb.borel_eq_generateFrom]
      apply MeasurableSpace.generateFrom_le
      rintro _ ⟨i, rfl⟩
      have hm : @MeasurableSet E (MeasurableSpace.generateFrom (Set.range C)) (C {i}) :=
        MeasurableSpace.measurableSet_generateFrom ⟨{i}, rfl⟩
      simpa [C] using hm.compl
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨s, rfl⟩
      exact (hc s).measurableSet
  obtain ⟨g, hgs⟩ := exists_surjective_nat (Finset ℕ × ℕ)
  refine ⟨fun n => (hc (g n).1).apprSeq (g n).2, fun n => HasOuterApproxClosed.apprSeq_apply_le_one _ _, ?_⟩
  intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ hg hpi ?_ (by simp)
  rintro _ ⟨s, rfl⟩
  have he (k : ℕ) : (∫⁻ x, ↑((hc s).apprSeq k x) ∂(μ : Measure E)) =
      ∫⁻ x, ↑((hc s).apprSeq k x) ∂(ν : Measure E) := by
    obtain ⟨n, hn⟩ := hgs (s,k)
    simpa [hn] using h n
  apply tendsto_nhds_unique (HasOuterApproxClosed.tendsto_lintegral_apprSeq (hc s) (μ : Measure E))
  simpa only [he] using HasOuterApproxClosed.tendsto_lintegral_apprSeq (hc s) (ν : Measure E)

abbrev H := lp (fun _ : ℕ => ℝ) 2

lemma make_embedding {X : Type*} [TopologicalSpace X] (F : ℕ → X → ℝ)
    (hF : ∀ n, Continuous (F n)) (hb : ∀ n x, ‖F n x‖ ≤ 1) :
    ∃ j : X → H, Continuous j ∧ ∀ x n, j x n = (1/2 : ℝ)^n * F n x := by
  let w (n : ℕ) := (1/2 : ℝ)^n
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hb' (n : ℕ) (x : X) : ‖w n * F n x‖ ≤ w n := by
    rw [norm_mul, Real.norm_of_nonneg (hw n)]
    simpa using mul_le_mul_of_nonneg_left (hb n x) (hw n)
  have hs : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs2 : Summable (fun n => w n ^ 2) := by
    convert (summable_geometric_of_lt_one (r := (1/2 : ℝ)^2) (by norm_num) (by norm_num)) using 1
    ext n
    dsimp [w]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  let j (x : X) : H := ⟨fun n => w n * F n x, by
    apply memℓp_gen
    have hm : Summable (fun n => ‖w n * F n x‖ ^ (2 : ℕ)) :=
      hs2.of_nonneg_of_le (fun _ => by positivity) (fun n => pow_le_pow_left₀ (norm_nonneg _) (hb' n x) 2)
    simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using hm⟩
  refine ⟨j, ?_, fun x n => rfl⟩
  have hsum (x : X) : (∑' n, lp.single 2 n (w n * F n x) : H) = j x :=
    (lp.hasSum_single (by norm_num) (j x)).tsum_eq
  have hcont : Continuous (fun x => (∑' n, lp.single 2 n (w n * F n x) : H)) :=
    continuous_tsum (fun n => (lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 2) n).continuous.comp
      (continuous_const.mul (hF n))) hs (fun n x => by simpa using hb' n x)
  exact (funext hsum) ▸ hcont

lemma hilbert_proj {K : Set H} (hne : K.Nonempty) (hk : IsCompact K) (hc : Convex ℝ K) (t : H) :
    ∃ p ∈ K, (∀ x ∈ K, dist p t ≤ dist x t) ∧ ∀ x ∈ K, dist p t ^ 2 + dist x p ^ 2 ≤ dist x t ^ 2 := by
  obtain ⟨p, hp, he⟩ := exists_norm_eq_iInf_of_complete_convex hne hk.isComplete hc t
  refine ⟨p, hp, ?_, ?_⟩
  · intro x hx
    rw [dist_comm p t, dist_comm x t, dist_eq_norm, dist_eq_norm, he]
    apply ciInf_le_of_le _ (⟨x, hx⟩ : K) le_rfl
    exact ⟨0, by rintro _ ⟨y, rfl⟩; positivity⟩
  · intro x hx
    have h := (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp he x hx
    rw [dist_comm p t, dist_comm x t, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show t - x = (t - p) - (x - p) by abel, norm_sub_sq_real (t - p) (x - p)]
    linarith

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

lemma integral_cont (f : BoundedContinuousFunction E NNReal) :
    Continuous (fun μ : ProbabilityMeasure E => ∫ x, (f x : ℝ) ∂(μ : Measure E)) := by
  let g : BoundedContinuousFunction E ℝ := f.comp NNReal.toReal NNReal.isometry_coe.lipschitz
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

lemma integral_unit (f : BoundedContinuousFunction E NNReal) (hf : ∀ x, f x ≤ 1) (μ : ProbabilityMeasure E) :
    ‖∫ x, (f x : ℝ) ∂(μ : Measure E)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (integral_nonneg fun x => (f x).coe_nonneg)]
  have h := integral_mono (f.integrable_of_nnreal (μ := (μ : Measure E)))
    (integrable_const (1 : ℝ)) (fun x => show (f x : ℝ) ≤ 1 by exact_mod_cast hf x)
  simpa [Function.comp_def] using h

lemma integral_mix (f : BoundedContinuousFunction E NNReal) (μ ν : ProbabilityMeasure E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ x, (f x : ℝ) ∂(ENNReal.ofReal a • (μ : Measure E) + ENNReal.ofReal b • (ν : Measure E))) =
    a * (∫ x, (f x : ℝ) ∂(μ : Measure E)) + b * (∫ x, (f x : ℝ) ∂(ν : Measure E)) := by
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  · exact (f.integrable_of_nnreal (μ := (μ : Measure E))).smul_measure ENNReal.ofReal_ne_top
  · exact (f.integrable_of_nnreal (μ := (ν : Measure E))).smul_measure ENNReal.ofReal_ne_top

end OMA.Metric348715

open OMA.Metric348715

theorem OMA.solution : type_of% @OMA.S_mo_348715.main := by
  intro E _ _ _ _
  dsimp only
  obtain ⟨f, hf, hsep⟩ := prob_tests (E := E)
  let F (n : ℕ) (μ : ProbabilityMeasure E) := ∫ x, (f n x : ℝ) ∂(μ : Measure E)
  obtain ⟨j, hjc, hj⟩ := make_embedding F (fun n => integral_cont (f n))
    (fun n => integral_unit (f n) (hf n))
  have hjinj : Function.Injective j := by
    intro μ ν h
    apply hsep μ ν
    intro n
    have hh := congrArg (fun v : H => v n) h
    change j μ n = j ν n at hh
    rw [hj, hj] at hh
    have hh' := mul_left_cancel₀ (show (1/2 : ℝ)^n ≠ 0 by positivity) hh
    have hr : (∫⁻ x, ↑(f n x) ∂(μ : Measure E)).toReal =
        (∫⁻ x, ↑(f n x) ∂(ν : Measure E)).toReal := by
      simpa only [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral] using hh'
    simpa only [ENNReal.ofReal_toReal
      ((f n).lintegral_lt_top_of_nnreal (μ := (μ : Measure E))).ne,
      ENNReal.ofReal_toReal ((f n).lintegral_lt_top_of_nnreal (μ := (ν : Measure E))).ne]
      using congrArg ENNReal.ofReal hr
  refine ⟨MetricSpace.induced j hjinj inferInstance, ?_⟩
  intro Q hQ hk hc θ
  have hconv : Convex ℝ (j '' Q) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    have hmix : ENNReal.ofReal a • (u : Measure E) + ENNReal.ofReal b • (v : Measure E) ∈
        (fun μ : ProbabilityMeasure E => (μ : Measure E)) '' Q := by
      exact hc ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ zero_le zero_le (by rw [← ENNReal.ofReal_add ha hb, hab]; simp)
    obtain ⟨z, hz, he⟩ := hmix
    change (z : Measure E) = _ at he
    refine ⟨z, hz, lp.ext (funext fun n => ?_)⟩
    change j z n = a * j u n + b * j v n
    rw [hj, hj, hj, show F n z = a * F n u + b * F n v by
      dsimp [F]; rw [he]; exact integral_mix (f n) u v a b ha hb]
    ring
  obtain ⟨_, ⟨p, hp, rfl⟩, hmin, hpyth⟩ := hilbert_proj (hQ.image j) (hk.image hjc) hconv (j θ)
  exact ⟨p, hp, fun μ hμ => hmin _ ⟨μ, hμ, rfl⟩, fun μ hμ => hpyth _ ⟨μ, hμ, rfl⟩⟩
