import OMAStatements.S_mo_455753

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology
namespace OMA.S_mo_455753
variable {n : ℕ} {Ω : TopologicalSpace.Opens (Eucl n)}

lemma difTest {k : ℕ∞} (φ : TestFunction Ω ℝ k) (hk : 1 ≤ k) :
    Differentiable ℝ (fun x => φ x) := φ.contDiff.differentiable (by simpa using (ne_of_gt (lt_of_lt_of_le zero_lt_one hk)))

lemma gradSupport {b : Eucl n → ℝ} : Function.support (gradient b) ⊆ tsupport b := by
  intro x hx
  by_contra hn
  exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hn])

lemma gradCompact {b : Eucl n → ℝ} (hb : HasCompactSupport b) :
    HasCompactSupport (gradient b) := hb.mono' gradSupport

lemma gradCont {b : Eucl n → ℝ} (hb : ContDiff ℝ 1 b) : Continuous (gradient b) := by
  exact (toDual ℝ (Eucl n)).symm.continuous.comp (hb.continuous_fderiv one_ne_zero)

lemma testGradInt {k : ℕ∞} (b : TestFunction Ω ℝ k) (hk : 1 ≤ k) (μ : Measure (Eucl n))
    [IsFiniteMeasureOnCompacts μ] : Integrable (fun x => ‖gradient (fun y => b y) x‖ ^ 2) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (gradCont (b.contDiff.of_le (by simpa using hk))).norm.pow 2
  · apply (gradCompact b.hasCompactSupport).mono'
    intro x hx
    apply subset_closure
    exact fun hn => hx (by simp [hn])

lemma testPowInt {k : ℕ∞} (b : TestFunction Ω ℝ k) {m : ℕ} (hm : m ≠ 0)
    (μ : Measure (Eucl n)) [IsFiniteMeasureOnCompacts μ] : Integrable (fun x => (b x)^m) μ := by
  apply (b.contDiff.continuous.pow m).integrable_of_hasCompactSupport
  exact b.hasCompactSupport.mono' (fun x hx => subset_closure
    (show b x ≠ 0 from fun h => hx (by simp [h, zero_pow hm])))

lemma testPotInt {k : ℕ∞} (b : TestFunction Ω ℝ k) (a : Eucl n → ℝ)
    (ha : LocallyIntegrableOn a (Ω : Set (Eucl n)) volume) :
    Integrable (fun x => a x * (b x)^2) (volume.restrict (Ω : Set (Eucl n))) := by
  have hs : Function.support (fun x => a x * (b x)^2) ⊆ tsupport (fun x => b x) := by
    intro x hx
    apply subset_closure
    exact fun hn => hx (by simp [hn])
  have hi := (ha.mono_set b.tsupport_subset).integrableOn_isCompact b.hasCompactSupport
  have h := hi.mul_continuousOn ((b.contDiff.continuous.pow 2).continuousOn) b.hasCompactSupport
  exact ((integrableOn_iff_integrable_of_support_subset hs).mp h).restrict

lemma existsTestOne (hΩ : (Ω : Set (Eucl n)).Nonempty) :
    ∃ b : TestFunction Ω ℝ ⊤, ∃ x ∈ (Ω : Set (Eucl n)), b x = 1 := by
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  let b : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, ?_⟩, x, hx, ?_⟩
  · rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [b]; linarith)).trans hs
  · exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)

lemma testPowPos {k : ℕ∞} (b : TestFunction Ω ℝ k) {z : Eucl n} (hz : z ∈ (Ω : Set (Eucl n)))
    (hb : b z = 1) (m : ℕ) (hm : Even m) (hm₀ : m ≠ 0) :
    0 < ∫ x in (Ω : Set (Eucl n)), (b x)^m ∂volume := by
  have ho : IsOpen (Function.support (fun x => (b x)^m)) := (b.contDiff.continuous.pow m).isOpen_support
  rw [integral_pos_iff_support_of_nonneg (fun x => hm.pow_nonneg _) (testPowInt b hm₀ _)]
  rw [Measure.restrict_apply ho.measurableSet]
  exact (ho.inter Ω.isOpen).measure_pos volume ⟨z, by simp [Function.support, hb, hz]⟩

lemma gradTrig (l : Eucl n →L[ℝ] ℝ) (b : Eucl n → ℝ) (hb : Differentiable ℝ b)
    (x : Eucl n) :
    gradient (fun y => Real.sin (l y) * b y) x =
        Real.sin (l x) • gradient b x + (b x * Real.cos (l x)) • (toDual ℝ (Eucl n)).symm l ∧
    gradient (fun y => Real.cos (l y) * b y) x =
        Real.cos (l x) • gradient b x + (b x * -Real.sin (l x)) • (toDual ℝ (Eucl n)).symm l := by
  have h₁ := (((Real.hasDerivAt_sin (l x)).comp_hasFDerivAt x l.hasFDerivAt).mul (hb x).hasFDerivAt).hasGradientAt.gradient
  have h₂ := (((Real.hasDerivAt_cos (l x)).comp_hasFDerivAt x l.hasFDerivAt).mul (hb x).hasFDerivAt).hasGradientAt.gradient
  change gradient (fun y => Real.sin (l y) * b y) x = _ at h₁
  change gradient (fun y => Real.cos (l y) * b y) x = _ at h₂
  constructor
  · rw [h₁]
    simp only [gradient, map_add, map_smul, smul_smul, Function.comp_apply]
  · rw [h₂]
    simp only [gradient, map_add, map_smul, smul_smul, Function.comp_apply]

lemma gradTrigSq (l : Eucl n →L[ℝ] ℝ) (b : Eucl n → ℝ) (hb : Differentiable ℝ b)
    (x : Eucl n) :
    ‖gradient (fun y => Real.sin (l y) * b y) x‖^2 +
    ‖gradient (fun y => Real.cos (l y) * b y) x‖^2 =
    ‖gradient b x‖^2 + (b x)^2 * ‖(toDual ℝ (Eucl n)).symm l‖^2 := by
  obtain ⟨h₁,h₂⟩ := gradTrig l b hb x
  rw [h₁,h₂,norm_add_sq_real,norm_add_sq_real]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  linear_combination (‖gradient b x‖^2 + (b x)^2 * ‖(toDual ℝ (Eucl n)).symm l‖^2) * Real.sin_sq_add_cos_sq (l x)

lemma posVar (hn : 0 < n) (hΩ : (Ω : Set (Eucl n)).Nonempty) (f : ℝ → ℝ) (u : Eucl n → ℝ)
    (hc : HasCoefficient Ω f u) : ∃ φ : TestFunction Ω ℝ ⊤, 0 < secondVariation Ω f u (fun x => φ x) := by
  obtain ⟨b,z,hz,hb⟩ := existsTestOne hΩ
  let a := fun x => deriv f (u x)
  let μ := volume.restrict (Ω : Set (Eucl n))
  let B := ∫ x, (b x)^2 ∂μ
  let P := ∫ x, a x * (b x)^2 ∂μ
  have hB : 0 < B := testPowPos b hz hb 2 (by decide) (by decide)
  let e : Eucl n := EuclideanSpace.single ⟨0,hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨r,hr⟩ := exists_gt (max 1 (P / B))
  have hr₁ := (le_max_left 1 (P / B)).trans_lt hr
  have hrP : P < r * B := (div_lt_iff₀ hB).mp ((le_max_right 1 (P / B)).trans_lt hr)
  let l : Eucl n →L[ℝ] ℝ := toDual ℝ (Eucl n) (r • e)
  have hl : ‖(toDual ℝ (Eucl n)).symm l‖^2 = r^2 := by simp [l, norm_smul, he, abs_of_pos (by linarith : 0 < r)]
  have hsS : tsupport (fun x => Real.sin (l x) * b x) ⊆ tsupport (fun x => b x) :=
    tsupport_smul_subset_right (fun x => Real.sin (l x)) (fun x => b x)
  have hsC : tsupport (fun x => Real.cos (l x) * b x) ⊆ tsupport (fun x => b x) :=
    tsupport_smul_subset_right (fun x => Real.cos (l x)) (fun x => b x)
  let S : TestFunction Ω ℝ ⊤ := ⟨fun x => Real.sin (l x) * b x,
    (Real.contDiff_sin.comp l.contDiff).mul b.contDiff,
    b.hasCompactSupport.mono' (subset_closure.trans hsS), hsS.trans b.tsupport_subset⟩
  let C : TestFunction Ω ℝ ⊤ := ⟨fun x => Real.cos (l x) * b x,
    (Real.contDiff_cos.comp l.contDiff).mul b.contDiff,
    b.hasCompactSupport.mono' (subset_closure.trans hsC), hsC.trans b.tsupport_subset⟩
  have hgrad : (∫ x, ‖gradient (fun y => S y) x‖^2 ∂μ) + (∫ x, ‖gradient (fun y => C y) x‖^2 ∂μ) =
    (∫ x, ‖gradient (fun y => b y) x‖^2 ∂μ) + r^2 * B := by
    dsimp only [B]
    rw [← integral_add (testGradInt S le_top μ) (testGradInt C le_top μ), ← integral_const_mul,
      ← integral_add (testGradInt b le_top μ) ((testPowInt b (m := 2) (by decide) μ).const_mul _)]
    apply integral_congr_ae
    filter_upwards [] with x
    change ‖gradient (fun y => Real.sin (l y) * b y) x‖^2 +
      ‖gradient (fun y => Real.cos (l y) * b y) x‖^2 =
      ‖gradient (fun y => b y) x‖^2 + r^2 * (b x)^2
    rw [mul_comm (r^2), ← hl]
    exact gradTrigSq l b (difTest b le_top) x
  have hpot : (∫ x, a x * (S x)^2 ∂μ) + (∫ x, a x * (C x)^2 ∂μ) = P := by
    rw [← integral_add (testPotInt S a hc.2) (testPotInt C a hc.2)]
    apply integral_congr_ae
    filter_upwards [] with x
    change a x * (Real.sin (l x) * b x)^2 + a x * (Real.cos (l x) * b x)^2 = a x * (b x)^2
    linear_combination (a x * (b x)^2) * Real.sin_sq_add_cos_sq (l x)
  have hnon : 0 ≤ ∫ x, ‖gradient (fun y => b y) x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hr₂ : r * B ≤ r^2 * B := by
    apply mul_le_mul_of_nonneg_right _ hB.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hr₁.le) (show 0 ≤ r by linarith)]
  by_contra! h
  have hs := h S
  have ht := h C
  change (∫ x, ‖gradient (fun y => S y) x‖^2 ∂μ) - (∫ x, a x * (S x)^2 ∂μ) ≤ 0 at hs
  change (∫ x, ‖gradient (fun y => C y) x‖^2 ∂μ) - (∫ x, a x * (C x)^2 ∂μ) ≤ 0 at ht
  linarith

lemma gradTestSMul (t : ℝ) (φ : Test Ω) (x : Eucl n) :
    gradient (fun y => (t • φ) y) x = t • gradient (fun y => φ y) x := by
  change gradient (t • (fun y => φ y)) x = _
  unfold gradient
  rw [fderiv_const_smul (difTest φ le_rfl x), map_smul]

lemma gradTestNeg (φ : Test Ω) (x : Eucl n) :
    gradient (fun y => (-φ) y) x = -gradient (fun y => φ y) x := by
  change gradient (-(fun y => φ y)) x = _
  unfold gradient
  rw [fderiv_neg, map_neg]

lemma testBound (φ : Test Ω) : ∃ M : ℝ, 0 < M ∧ ∀ x, ‖φ x‖ + ‖gradient (fun y => φ y) x‖ ≤ M := by
  have hk₁ : HasCompactSupport (fun x => ‖φ x‖) := φ.hasCompactSupport.mono' (fun x hx =>
    subset_closure (show φ x ≠ 0 from fun h => hx (by simp [h])))
  have hk₂ : HasCompactSupport (fun x => ‖gradient (fun y => φ y) x‖) := (gradCompact φ.hasCompactSupport).mono'
    (fun x hx => subset_closure (show gradient (fun y => φ y) x ≠ 0 from fun h => hx (by simp [h])))
  obtain ⟨a,ha⟩ := ((hk₁.add hk₂).isCompact_range (φ.contDiff.continuous.norm.add (gradCont φ.contDiff).norm)).bddAbove
  exact ⟨max a 1, zero_lt_one.trans_le (le_max_right _ _), fun x => (ha (mem_range_self x)).trans (le_max_left _ _)⟩

lemma eventSmall {P : Test Ω → Prop} :
    (∀ᶠ φ in uniformC1Nhds Ω, P φ) ↔ ∃ ε > (0 : ℝ), ∀ φ, UniformC1Small ε φ → P φ := by
  let F := fun ε : {r : ℝ // 0 < r} => Filter.principal {φ : Test Ω | UniformC1Small ε.val φ}
  have : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, zero_lt_one⟩⟩
  have hd : Directed (· ≥ ·) F := by
    intro a b
    refine ⟨⟨min a.val b.val, lt_min a.property b.property⟩, ?_, ?_⟩
    · exact Filter.principal_mono.mpr (fun φ h x => (h x).trans_le (min_le_left _ _))
    · exact Filter.principal_mono.mpr (fun φ h x => (h x).trans_le (min_le_right _ _))
  change {φ | P φ} ∈ (⨅ ε, F ε) ↔ _
  rw [Filter.mem_iInf_of_directed hd]
  simp only [F, Filter.mem_principal, Subtype.exists]
  exact ⟨fun ⟨ε,hε,h⟩ => ⟨ε,hε,fun _ hs => h hs⟩, fun ⟨ε,hε,h⟩ => ⟨ε,hε,fun _ hs => h _ hs⟩⟩

lemma eventNeg {P : Test Ω → Prop} :
    (∀ᶠ φ in uniformC1Nhds Ω, P (-φ)) ↔ ∀ᶠ φ in uniformC1Nhds Ω, P φ := by
  have hneg (φ : Test Ω) (ε : ℝ) : UniformC1Small ε (-φ) ↔ UniformC1Small ε φ := by
    have he (x : Eucl n) : (-φ) x = -φ x := rfl
    unfold UniformC1Small
    simp only [gradTestNeg]
    simp only [he, norm_neg]
  rw [eventSmall, eventSmall]
  constructor
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun φ hf => by simpa using h (-φ) ((hneg φ ε).2 hf)⟩
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun φ hf => h (-φ) ((hneg φ ε).2 hf)⟩

lemma lineUniform (φ : Test Ω) : Tendsto (fun t : ℝ => t • φ) (𝓝 0) (uniformC1Nhds Ω) := by
  obtain ⟨M,hM,hb⟩ := testBound φ
  intro s hs
  obtain ⟨ε,hε,h⟩ := eventSmall.mp hs
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ < ε / M := by
    have hh : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Metric.ball 0 (ε / M) := Metric.ball_mem_nhds _ (div_pos hε hM)
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, Real.norm_eq_abs] using hh
  change ∀ᶠ t : ℝ in 𝓝 0, t • φ ∈ s
  filter_upwards [ht] with t ht
  apply h
  intro x
  rw [gradTestSMul]
  change ‖t • φ x‖ + ‖t • gradient (fun y => φ y) x‖ < ε
  rw [norm_smul, norm_smul, ← mul_add]
  exact (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg t)).trans_lt ((lt_div_iff₀ hM).mp ht)

lemma puncturedReal : (𝓝[{t : ℝ | t ≠ 0}] (0 : ℝ)).NeBot := by
  change (𝓝[({0} : Set ℝ)ᶜ] (0 : ℝ)).NeBot
  infer_instance

lemma negPunctured : Tendsto (fun t : ℝ => -t) (𝓝[{t : ℝ | t ≠ 0}] 0) (𝓝[{t : ℝ | t ≠ 0}] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [neg_zero] using (continuous_neg.continuousAt : ContinuousAt (fun t : ℝ => -t) 0).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_ne_zero.mpr ht

lemma energyZero (F : ℝ → ℝ) (u : Eucl n → ℝ) (p : Eucl n → Eucl n) : energyChange Ω F u p 0 = 0 := by
  simp [energyChange, energyDensityChange, gradient_fun_const]

lemma energyLineMax {I : Set ℝ} {f F : ℝ → ℝ} {u : Eucl n → ℝ} {p : Eucl n → Eucl n}
    (h : HasEnergy Ω I f F u p) (φ : Test Ω)
    (hm : IsLocalMax (fun t : ℝ => energyChange Ω F u p (t • φ)) 0) :
    secondVariation Ω f u (fun x => φ x) ≤ 0 := by
  have := puncturedReal
  apply le_of_tendsto (h.2.2.2 φ)
  have hk : ∀ᶠ t : ℝ in 𝓝 0, energyChange Ω F u p (t • φ) ≤ 0 := by
    simpa [IsLocalMax, IsMaxFilter, energyZero] using hm
  filter_upwards [hk.filter_mono nhdsWithin_le_nhds] with t ht
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht) (sq_nonneg _)

lemma energyMinStable {I : Set ℝ} {f F : ℝ → ℝ} {u : Eucl n → ℝ} {p : Eucl n → Eucl n}
    (h : HasEnergy Ω I f F u p) (hm : IsMinFilter (energyChange Ω F u p) (uniformC1Nhds Ω) 0) : Stable Ω f u := by
  intro φ
  have := puncturedReal
  apply ge_of_tendsto (h.2.2.2 φ)
  have hk : ∀ᶠ b in uniformC1Nhds Ω, 0 ≤ energyChange Ω F u p b := by
    simpa [IsMinFilter, energyZero] using hm
  filter_upwards [((lineUniform φ).eventually hk).filter_mono nhdsWithin_le_nhds] with t ht
  exact div_nonneg (mul_nonneg (by norm_num) ht) (sq_nonneg _)

lemma reflSol {f : ℝ → ℝ} {u : Eucl n → ℝ} {p : Eucl n → Eucl n}
    (h : IsSolution Ω f u p) : IsSolution Ω (fun s => -f (-s)) (fun x => -u x) (fun x => -p x) := by
  obtain ⟨hl, hf, hw⟩ := h
  refine ⟨fun K hc hs => ⟨(hl K hc hs).1.neg, (hl K hc hs).2.neg⟩, ?_, ?_⟩
  · change LocallyIntegrableOn (fun x => -f (- -u x)) _ _
    simpa only [neg_neg, Pi.neg_def] using hf.neg
  · intro ψ
    obtain ⟨h₁,h₂⟩ := hw ψ
    constructor
    · simpa only [neg_smul, smul_neg, integral_neg, neg_neg] using congrArg Neg.neg h₁
    · simpa only [inner_neg_left, neg_neg, neg_mul, integral_neg] using congrArg Neg.neg h₂

lemma reflDeriv (f : ℝ → ℝ) (s : ℝ) (h : DifferentiableAt ℝ f s) :
    HasDerivAt (fun t => -f (-t)) (deriv f s) (-s) := by
  have hd : HasDerivAt f (deriv f s) (-(-s)) := by simpa only [neg_neg] using h.hasDerivAt
  have he := (hd.comp (-s) ((hasDerivAt_id (-s)).neg)).neg
  change HasDerivAt (fun t => -f (-t)) _ _ at he
  simpa only [mul_neg, mul_one, neg_neg] using he

lemma reflCoef {f : ℝ → ℝ} {u : Eucl n → ℝ} (h : HasCoefficient Ω f u) :
    HasCoefficient Ω (fun s => -f (-s)) (fun x => -u x) := by
  refine ⟨h.1.mono (fun x hx => (reflDeriv f (u x) hx).differentiableAt), ?_⟩
  apply h.2.congr
  exact h.1.mono (fun x hx => (reflDeriv f (u x) hx).deriv.symm)

lemma reflVar {f : ℝ → ℝ} {u : Eucl n → ℝ} (h : HasCoefficient Ω f u) (φ : Eucl n → ℝ) :
    secondVariation Ω (fun s => -f (-s)) (fun x => -u x) φ = secondVariation Ω f u φ := by
  unfold secondVariation
  congr 1
  exact integral_congr_ae (h.1.mono (fun x hx => by dsimp only; rw [(reflDeriv f (u x) hx).deriv]))

lemma reflDensity (F : ℝ → ℝ) (u : Eucl n → ℝ) (p : Eucl n → Eucl n) (φ : Test Ω) :
    energyDensityChange (fun s => F (-s)) (fun x => -u x) (fun x => -p x) φ =
    energyDensityChange F u p (-φ) := by
  funext x
  unfold energyDensityChange
  rw [gradTestNeg, norm_neg]
  change (‖-p x + gradient (fun y => φ y) x‖ ^ 2 / 2 - ‖p x‖ ^ 2 / 2) -
    (F (-(-u x + φ x)) - F (- -u x)) = _
  rw [show -p x + gradient (fun y => φ y) x = -(p x + -gradient (fun y => φ y) x) by abel,
    norm_neg, neg_neg, show -(-u x + φ x) = u x + (-φ) x by change _ = u x + -φ x; ring]

lemma reflAdmissible (I : Set ℝ) (F : ℝ → ℝ) (u : Eucl n → ℝ) (p : Eucl n → Eucl n)
    (φ : Test Ω) :
    EnergyAdmissible Ω {s | -s ∈ I} (fun s => F (-s)) (fun x => -u x) (fun x => -p x) φ ↔
    EnergyAdmissible Ω I F u p (-φ) := by
  unfold EnergyAdmissible
  rw [reflDensity]
  have he (x : Eucl n) : (-φ) x = -φ x := rfl
  simp only [Set.mem_ofPred_eq, neg_neg, neg_add_rev, he, add_comm]

lemma reflEnergyChange (F : ℝ → ℝ) (u : Eucl n → ℝ) (p : Eucl n → Eucl n) (φ : Test Ω) :
    energyChange Ω (fun s => F (-s)) (fun x => -u x) (fun x => -p x) φ = energyChange Ω F u p (-φ) := by
  unfold energyChange
  rw [reflDensity]

lemma reflEnergy {I : Set ℝ} {f F : ℝ → ℝ} {u : Eucl n → ℝ} {p : Eucl n → Eucl n}
    (hc : HasCoefficient Ω f u) (h : HasEnergy Ω I f F u p) :
    HasEnergy Ω {s | -s ∈ I} (fun s => -f (-s)) (fun s => F (-s)) (fun x => -u x) (fun x => -p x) := by
  obtain ⟨ho,hd,ha,ht⟩ := h
  refine ⟨ho.preimage continuous_neg, ?_, ?_, ?_⟩
  · intro s hs
    have hh := (hd (-s) hs).comp s ((hasDerivAt_id s).neg)
    change HasDerivAt (fun t => F (-t)) _ _ at hh
    simpa only [mul_neg,mul_one] using hh
  · exact ((eventNeg (P := EnergyAdmissible Ω I F u p)).mpr ha).mono
      (fun φ hφ => (reflAdmissible I F u p φ).mpr hφ)
  · intro φ
    rw [reflVar hc]
    have hh := (ht φ).comp negPunctured
    apply hh.congr'
    filter_upwards [] with t
    dsimp only [Function.comp_apply]
    rw [reflEnergyChange, neg_smul, neg_sq]

lemma reflMin {F : ℝ → ℝ} {u : Eucl n → ℝ} {p : Eucl n → Eucl n} :
    IsMinFilter (energyChange Ω (fun s => F (-s)) (fun x => -u x) (fun x => -p x)) (uniformC1Nhds Ω) 0 ↔
      IsMinFilter (energyChange Ω F u p) (uniformC1Nhds Ω) 0 := by
  simpa only [IsMinFilter, energyZero, reflEnergyChange] using
    (eventNeg (P := fun φ => 0 ≤ energyChange Ω F u p φ))

lemma reflMax {F : ℝ → ℝ} {u : Eucl n → ℝ} {p : Eucl n → Eucl n} :
    IsMaxFilter (energyChange Ω (fun s => F (-s)) (fun x => -u x) (fun x => -p x)) (uniformC1Nhds Ω) 0 ↔
      IsMaxFilter (energyChange Ω F u p) (uniformC1Nhds Ω) 0 := by
  simpa only [IsMaxFilter, energyZero, reflEnergyChange] using
    (eventNeg (P := fun φ => energyChange Ω F u p φ ≤ 0))

abbrev full (n : ℕ) : TopologicalSpace.Opens (Eucl n) := ⊤

lemma gradDilation (b : Eucl n → ℝ) (hb : Differentiable ℝ b) (a d : ℝ) (x : Eucl n) :
    gradient (fun y => a * b (d • y)) x = (a*d) • gradient b (d • x) := by
  let L : Eucl n →L[ℝ] Eucl n := d • ContinuousLinearMap.id ℝ (Eucl n)
  have hd := (((hb (d • x)).hasFDerivAt.comp x L.hasFDerivAt)).const_smul a
  have heq : (fderiv ℝ b (d • x)).comp L = d • fderiv ℝ b (d • x) := by
    ext y
    simp [L]
  change HasFDerivAt (fun y => a * b (d • y)) (a • (fderiv ℝ b (d • x)).comp L) x at hd
  rw [heq, smul_smul] at hd
  unfold gradient
  rw [hd.fderiv, map_smul]

noncomputable def dilate (b : Test (full n)) (a d : ℝ) (hd : d ≠ 0) : Test (full n) where
  toFun x := a * b (d • x)
  contDiff' := contDiff_const.mul (b.contDiff.comp (contDiff_id.const_smul d))
  hasCompactSupport' := by
    let L := (LinearEquiv.smulOfNeZero ℝ (Eucl n) d hd).toContinuousLinearEquiv.toHomeomorph
    have h := b.hasCompactSupport.comp_homeomorph L
    apply h.mono'
    intro x hx
    apply subset_closure
    exact fun he => hx (by change a * b (d • x) = 0; change b (d • x) = 0 at he; rw [he, mul_zero])
  tsupport_subset' := subset_univ _

lemma cubeDeriv : deriv (fun s : ℝ => s^3) 0 = 0 := by
  simp

lemma quarticFormula (b : Test (full n)) :
    energyChange (full n) (fun s => s^4 / 4) (fun _ => 0) (fun _ => 0) b =
    (∫ x, ‖gradient (fun y => b y) x‖^2 ∂volume) / 2 - (∫ x, (b x)^4 ∂volume) / 4 := by
  have hi := testGradInt b le_rfl volume
  have hj := testPowInt b (m := 4) (by decide) volume
  simp only [energyChange, energyDensityChange, TopologicalSpace.Opens.coe_top, Measure.restrict_univ,
    zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
  rw [integral_sub (hi.div_const _) (hj.div_const _), integral_div, integral_div]

lemma quarticAdm (b : Test (full n)) :
    EnergyAdmissible (full n) univ (fun s => s^4 / 4) (fun _ => 0) (fun _ => 0) b := by
  refine ⟨Eventually.of_forall (by simp), ?_⟩
  unfold IntegrableOn
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  apply (((testGradInt b le_rfl volume).div_const 2).sub
    ((testPowInt b (m := 4) (by decide) volume).div_const 4)).congr
  filter_upwards [] with x
  change ‖gradient (fun y => b y) x‖^2 / 2 - (b x)^4 / 4 = _
  simp [energyDensityChange]

lemma quarticSecond (b : Test (full n)) :
    secondVariation (full n) (fun s => s^3) (fun _ => 0) (fun y => b y) =
    ∫ x, ‖gradient (fun y => b y) x‖^2 ∂volume := by
  simp [secondVariation]

lemma quarticEnergy : HasEnergy (full n) univ (fun s => s^3) (fun s => s^4 / 4) (fun _ => 0) (fun _ => 0) := by
  refine ⟨isOpen_univ, ?_, Eventually.of_forall quarticAdm, ?_⟩
  · intro s _
    have hs := ((hasDerivAt_id s).pow 4).div_const 4
    change HasDerivAt (fun t : ℝ => t^4 / 4) ((4 : ℝ)*s^3*1/4) s at hs
    rw [show (4 : ℝ)*s^3*1/4 = s^3 by ring] at hs
    exact hs
  · intro b
    let A := ∫ x, ‖gradient (fun y => b y) x‖^2 ∂volume
    let B := ∫ x, (b x)^4 ∂volume
    rw [quarticSecond]
    have hh : Continuous (fun t : ℝ => A - t^2 * B / 2) := by fun_prop
    have ht : Tendsto (fun t : ℝ => A - t^2 * B / 2) (𝓝 0) (𝓝 A) := by
      simpa using (hh.continuousAt (x := (0 : ℝ))).tendsto
    apply (ht.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    rw [quarticFormula]
    simp only [gradTestSMul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have he : (fun x => ((t • b) x)^4) = fun x => t^4 * (b x)^4 := by
      funext x
      change (t * b x)^4 = _
      rw [mul_pow]
    rw [he, integral_const_mul, integral_const_mul]
    change A - t^2 * B / 2 = 2 * (t^2 * A / 2 - t^4 * B / 4) / t^2
    field_simp
    ring

lemma quarticLower (ε : ℝ) (hε : 0 < ε) : ∃ φ : Test (full 1),
    UniformC1Small ε φ ∧ EnergyAdmissible (full 1) univ (fun s => s^4 / 4) (fun _ => 0) (fun _ => 0) φ ∧
      energyChange (full 1) (fun s => s^4 / 4) (fun _ => 0) (fun _ => 0) φ <
      energyChange (full 1) (fun s => s^4 / 4) (fun _ => 0) (fun _ => 0) 0 := by
  obtain ⟨b₀,z,hz,hz₁⟩ := existsTestOne (Ω := full 1) (by simp)
  let b : Test (full 1) := ⟨b₀, b₀.contDiff.of_le (by simp), b₀.hasCompactSupport, b₀.tsupport_subset⟩
  let A := ∫ x, ‖gradient (fun y => b y) x‖^2 ∂volume
  let B := ∫ x, (b x)^4 ∂volume
  have hA : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  have hB : 0 < B := by
    have hh := testPowPos b₀ hz hz₁ 4 (by decide) (by decide)
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hh
    exact hh
  obtain ⟨M,hM,hbound⟩ := testBound b
  let a := ε / (2*M)
  have ha : 0 < a := div_pos hε (by positivity)
  let d := min 1 (a^2 * B / (4*(A+1)))
  have hd : 0 < d := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  have hd₁ : d ≤ 1 := min_le_left ..
  have hd₂ : d * (4*(A+1)) ≤ a^2 * B := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let φ := dilate b a d hd.ne'
  have hg (x : Eucl 1) : gradient (fun y => φ y) x = (a*d) • gradient (fun y => b y) (d • x) :=
    gradDilation b (difTest b le_rfl) a d x
  refine ⟨φ, ?_, quarticAdm φ, ?_⟩
  · intro x
    rw [hg]
    change ‖a * b (d • x)‖ + ‖(a*d) • gradient (fun y => b y) (d • x)‖ < ε
    rw [norm_mul, norm_smul, norm_mul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hd.le]
    have h₁ : a * d ≤ a := mul_le_of_le_one_right ha.le hd₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (gradient (fun y => b y) (d • x)))
    have h₃ := mul_le_mul_of_nonneg_left (hbound (d • x)) ha.le
    have h₄ : a * M = ε / 2 := by dsimp [a]; field_simp
    linarith only [h₂,h₃,h₄,hε]
  · rw [energyZero, quarticFormula]
    simp only [hg, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
    have hφ : (fun x => (φ x)^4) = fun x => a^4 * (b (d • x))^4 := by
      funext x
      change (a * b (d • x))^4 = _
      rw [mul_pow]
    rw [hφ, ← mul_pow a d, integral_const_mul, integral_const_mul]
    rw [Measure.integral_comp_smul volume (fun x => ‖gradient (fun y => b y) x‖^2) d,
      Measure.integral_comp_smul volume (fun x => (b x)^4) d]
    let D := |(d ^ Module.finrank ℝ (Eucl 1))⁻¹|
    change (a*d)^2 * (D*A) / 2 - a^4 * (D*B) / 4 < 0
    have hD : 0 < D := abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hd.ne'))
    have hda : d^2 * A ≤ d * (A+1) := by
      calc
        d^2 * A ≤ d * A := by nlinarith [mul_nonneg (mul_nonneg hd.le hA) (sub_nonneg.mpr hd₁)]
        _ ≤ d * (A+1) := by linarith
    have hp : d^2 * A / 2 - a^2 * B / 4 < 0 := by linarith [mul_pos (sq_pos_of_pos ha) hB]
    have heq : (a*d)^2 * (D*A) / 2 - a^4 * (D*B) / 4 =
        (a^2 * D) * (d^2 * A / 2 - a^2 * B / 4) := by ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (by positivity) hp

end OMA.S_mo_455753
open OMA.S_mo_455753

theorem OMA.solution : type_of% @OMA.S_mo_455753.main := by
  constructor
  · intro n hn Ω hΩ f u p hs hc
    obtain ⟨ψ,hψ⟩ := posVar hn hΩ f u hc
    let φ : Test Ω := ⟨ψ, ψ.contDiff.of_le (by simp), ψ.hasCompactSupport, ψ.tsupport_subset⟩
    have hp : 0 < secondVariation Ω f u (fun x => φ x) := hψ
    have hnz : φ ≠ 0 := by
      intro he
      rw [he] at hp
      simp [secondVariation, gradient_fun_const] at hp
    refine ⟨⟨ψ,hψ⟩, fun _ h => (not_lt_of_ge hp.le) (h φ hnz), reflSol hs, reflCoef hc,
      fun b => reflVar hc _, ?_, ?_⟩
    · intro m
      simp only [IndexAtLeast, reflVar hc]
    · intro I F h
      have hm : ¬ IsLocalMax (fun t : ℝ => energyChange Ω F u p (t • φ)) 0 :=
        fun hh => (not_le_of_gt hp) (energyLineMax h φ hh)
      refine ⟨reflEnergy hc h, ⟨φ,hm⟩, ?_, energyMinStable h, reflAdmissible I F u p,
        fun b _ => reflEnergyChange F u p b, reflMin, reflMax⟩
      intro hm'
      apply hm
      simpa [IsLocalMax, IsMaxFilter] using (lineUniform φ).eventually hm'
  · refine ⟨1, full 1, univ, fun s => s^3, fun s => s^4 / 4, fun _ => 0, fun _ => 0,
      by decide, by simp, ?_, ?_, quarticEnergy, ?_, quarticLower⟩
    · simp [IsSolution, locallyIntegrableOn_zero]
    · refine ⟨Eventually.of_forall (fun _ => differentiableAt_id.pow 3), ?_⟩
      simpa only [cubeDeriv] using (locallyIntegrableOn_zero : LocallyIntegrableOn (fun _ : Eucl 1 => (0 : ℝ)) _ volume)
    · intro φ
      rw [quarticSecond]
      exact integral_nonneg (fun _ => sq_nonneg _)