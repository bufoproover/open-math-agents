import OMAStatements.S_mo_320580

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace OMA.S_mo_320580

noncomputable def singleStep {Ω : Type*} (x : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if 1 ≤ t then x ω else 0

lemma step_left {Ω : Type*} (x : Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun s => singleStep x s ω) (𝓝[<] t) (𝓝 (if 1 < t then x ω else 0)) := by
  classical
  apply tendsto_nhds_of_eventually_eq
  by_cases ht : 1 < t
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs
    simp [singleStep, ht, le_of_lt (show 1 < s from hs)]
  · filter_upwards [self_mem_nhdsWithin (s := Iio t) (a := t)] with s hs
    have hst : s < t := hs
    simp [singleStep, ht, not_le.mpr (hst.trans_le (le_of_not_gt ht))]

lemma step_cadlag {Ω : Type*} (x : Ω → ℝ) (ω : Ω) :
    IsCadlagPath (fun t => singleStep x t ω) := by
  refine ⟨fun t => ?_, fun t _ => ⟨_, step_left x ω t⟩⟩
  apply tendsto_nhds_of_eventually_eq
  by_cases ht : 1 ≤ t
  · filter_upwards [self_mem_nhdsWithin (s := Ici t) (a := t)] with s hs
    simp [singleStep, ht, ht.trans (show t ≤ s from hs)]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge ht))] with s hs
    simp [singleStep, ht, not_le.mpr (show s < 1 from hs)]

lemma step_jump {Ω : Type*} (x : Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    jump (singleStep x) t ω = if t = 1 then x ω else 0 := by
  classical
  by_cases h : t = 0
  · subst t
    simp [jump, Function.leftLim, singleStep]
  let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, bot_lt_iff_ne_bot.mpr h⟩
  have hh := leftLim_eq_of_tendsto (step_left x ω t)
  rw [jump, hh]
  rcases lt_trichotomy t 1 with hn | rfl | hp
  · simp [singleStep, hn.ne, not_le.mpr hn, not_lt.mpr hn.le]
  · simp [singleStep]
  · simp [singleStep, hp.ne', hp.le, hp]

lemma step_largeJumpSum {Ω : Type*} (x : Ω → ℝ) (hx : ∀ ω, |x ω| = 3) :
    largeJumpSum 1 (singleStep x) = singleStep (fun _ : Ω => 3) := by
  classical
  funext t ω
  unfold largeJumpSum
  rw [tsum_eq_single (1 : ℝ≥0)]
  · by_cases ht : 1 ≤ t <;> norm_num [step_jump, hx, singleStep, ht]
  · intro s hs
    simp [step_jump, hs]

lemma step_predictable {Ω : Type*} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m)
    (c : ℝ) : IsStronglyPredictable F (singleStep (fun _ : Ω => c)) := by
  classical
  obtain ⟨u, _, hu, hulim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ≥0) < 1)
  have he : {p : ℝ≥0 × Ω | 1 ≤ p.1} = ⋂ n : ℕ, (Ioi (u n)) ×ˢ (univ : Set Ω) := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_prod, mem_Ioi, mem_univ, and_true]
    refine ⟨fun hp n => (hu n).2.trans_le hp, fun hp => le_of_not_gt fun h => ?_⟩
    obtain ⟨n, hn⟩ := (hulim.eventually (Ioi_mem_nhds h)).exists
    exact (hp n).not_ge (le_of_lt (show p.1 < u n from hn))
  have hs : MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | 1 ≤ p.1} := by
    rw [he]
    exact MeasurableSet.iInter fun n => measurableSet_predictable_Ioi_prod MeasurableSet.univ
  change StronglyMeasurable[F.predictable] (Function.uncurry (singleStep (fun _ : Ω => c)))
  exact (Measurable.ite hs measurable_const measurable_const).stronglyMeasurable

noncomputable def stepFiltration {Ω : Type*} (m : MeasurableSpace Ω) : Filtration ℝ≥0 m := by
  classical
  refine ⟨fun t => if 1 ≤ t then m else ⊥, ?_, ?_⟩
  · intro i j hij
    by_cases hi : 1 ≤ i
    · simp [hi, hi.trans hij]
    · simp [hi]
  · intro i
    split_ifs <;> simp

lemma step_on {Ω : Type*} (x : Ω → ℝ) {t : ℝ≥0} (ht : 1 ≤ t) : singleStep x t = x := by
  funext ω
  simp [singleStep, ht]

lemma step_off {Ω : Type*} (x : Ω → ℝ) {t : ℝ≥0} (ht : ¬1 ≤ t) :
    singleStep x t = fun _ => 0 := by
  funext ω
  simp [singleStep, ht]

lemma step_local {Ω : Type*} [m : MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → ℝ) (hx : ∫ ω, x ω ∂μ = 0) :
    IsLocalMartingale (stepFiltration m) μ (singleStep x) := by
  classical
  let F := stepFiltration m
  have hF_on (t : ℝ≥0) (ht : 1 ≤ t) : F t = m := by simp [F, stepFiltration, ht]
  have hF_off (t : ℝ≥0) (ht : ¬1 ≤ t) : F t = ⊥ := by simp [F, stepFiltration, ht]
  have hm : StronglyMeasurable x := (measurable_of_countable x).stronglyMeasurable
  have had : StronglyAdapted F (singleStep x) := by
    intro t
    change StronglyMeasurable[F t] (singleStep x t)
    by_cases ht : 1 ≤ t
    · rw [hF_on t ht, step_on x ht]
      exact hm
    · rw [step_off x ht]
      exact stronglyMeasurable_const
  have hmar : Martingale (singleStep x) F μ := by
    refine ⟨had, fun i j hij => ?_⟩
    change condExp (F i) μ (singleStep x j) =ᵐ[μ] singleStep x i
    by_cases hi : 1 ≤ i
    · rw [hF_on i hi, step_on x hi, step_on x (hi.trans hij),
        condExp_of_stronglyMeasurable le_rfl hm (Integrable.of_finite : Integrable x μ)]
    · rw [hF_off i hi, step_off x hi, condExp_bot]
      by_cases hj : 1 ≤ j
      · rw [step_on x hj, hx]
      · rw [step_off x hj]
        simp
  exact ⟨had, Locally.of_prop hmar⟩

end OMA.S_mo_320580

open OMA.S_mo_320580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320580.main) := by
  classical
  intro h
  let Ω := ULift.{_} Bool
  letI m : MeasurableSpace Ω := ⊤
  let _ : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let x : Ω → ℝ := fun ω => if ω.down then 3 else -3
  let μ : Measure Ω := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (⟨true⟩ : Ω) + Measure.dirac (⟨false⟩ : Ω))
  let _ : IsProbabilityMeasure μ := ⟨by
    change ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (⟨true⟩ : Ω) + Measure.dirac (⟨false⟩ : Ω))) univ = 1
    simp [Measure.smul_apply, Measure.add_apply, ← two_mul, mul_comm]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)⟩
  have hx : ∫ ω, x ω ∂μ = 0 := by
    dsimp only [μ]
    rw [integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp [x]
  have habs : ∀ ω, |x ω| = 3 := by
    rintro ⟨b⟩
    cases b <;> norm_num [x]
  let F := stepFiltration m
  let M := singleStep x
  let A : ℝ≥0 → Ω → ℝ := singleStep (fun _ => 3)
  have ha : largeJumpSum 1 M = A := step_largeJumpSum x habs
  have hc : IsCompensator F μ (largeJumpSum 1 M) A := by
    refine ⟨step_predictable F 3, ae_of_all μ fun ω => ⟨?_, ?_, step_cadlag _ ω⟩, ?_⟩
    · norm_num [A, singleStep]
    · intro i j hij
      by_cases hi : 1 ≤ i
      · simp [A, singleStep, hi, hi.trans hij]
      · by_cases hj : 1 ≤ j <;> norm_num [A, singleStep, hi, hj]
    · rw [ha, sub_self]
      have hz := martingale_zero ℝ F μ
      exact ⟨hz.stronglyAdapted, Locally.of_prop hz⟩
  have hb := h μ F M 1 zero_lt_one (step_local μ x hx)
    (ae_of_all μ (step_cadlag x)) A hc
  simp only [ha, sub_self, sub_zero] at hb
  have hf : ∀ᵐ ω ∂μ, False := hb.mono fun ω hw => by
    have ht := hw 1
    change |jump (singleStep x) 1 ω| ≤ 2 * 1 at ht
    rw [step_jump, if_pos rfl, habs] at ht
    norm_num at ht
  exact hf.exists.elim fun _ hw => hw
