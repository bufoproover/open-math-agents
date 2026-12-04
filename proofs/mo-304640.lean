import OMAStatements.S_mo_304640

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory Topology

namespace OMA.S_mo_304640

lemma oma_pair_meas {A : Type*} [MeasurableSpace A] {d : ℕ} {f g : A → Fin d → ℝ}
    (hf : Measurable f) (hg : Measurable g) (b : ℝ) :
    MeasurableSet {a | dotProduct (f a) (g a) ≤ b} := by
  apply measurableSet_le _ measurable_const
  unfold dotProduct
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hf).mul
    ((measurable_pi_apply i).comp hg)

lemma oma_half_meas {d : ℕ} (z : Fin d → ℝ) (b : ℝ) :
    MeasurableSet (closedHalfspace z b) :=
  oma_pair_meas measurable_id measurable_const b

lemma oma_approx {d : ℕ} (z : Fin d → ℝ) (b : ℝ) :
    ∃ q : ℕ → (Fin d → ℚ) × ℚ, ∀ x : Fin d → ℝ,
      ∀ᶠ n in atTop, x ∈ closedHalfspace (fun i => (q n).1 i) (q n).2 ↔
        x ∈ closedHalfspace z b := by
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ep (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have et : Tendsto e atTop (𝓝 0) := by
    have heq : e = (fun r : ℝ => r⁻¹) ∘ (fun n : ℕ => (n : ℝ) + 1) := by
      funext n
      simp [e, one_div]
    rw [heq]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have exz (n : ℕ) (i : Fin d) : ∃ r : ℚ, |(r : ℝ) - z i| < e n * e n := by
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show z i - e n * e n < z i + e n * e n by
      have := mul_pos (ep n) (ep n)
      linarith)
    exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have exb (n : ℕ) : ∃ r : ℚ, b + e n < (r : ℝ) ∧ (r : ℝ) < b + 2 * e n :=
    exists_rat_btwn (by linarith [ep n])
  choose v hv using exz
  choose w hw using exb
  refine ⟨fun n => (v n, w n), fun x => ?_⟩
  let M : ℝ := ∑ i, |x i|
  have herror (n : ℕ) :
      |dotProduct x (fun i => (v n i : ℝ)) - dotProduct x z| ≤ M * (e n * e n) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, ← mul_sub, M, Finset.sum_mul]
    calc
      _ ≤ ∑ i, |x i * ((v n i : ℝ) - z i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hv n i).le (abs_nonneg _)
  have ev : ∀ᶠ n in atTop, M * e n < 1 :=
    (show Tendsto (fun n => M * e n) atTop (𝓝 0) by
      simpa using tendsto_const_nhds.mul et).eventually (eventually_lt_nhds (by norm_num))
  have he' : ∀ᶠ n in atTop,
      |dotProduct x (fun i => (v n i : ℝ)) - dotProduct x z| ≤ e n := by
    filter_upwards [ev] with n hn
    calc
      _ ≤ M * (e n * e n) := herror n
      _ = (M * e n) * e n := by ring
      _ ≤ e n := by simpa using mul_le_mul_of_nonneg_right hn.le (ep n).le
  by_cases hx : dotProduct x z ≤ b
  · filter_upwards [he'] with n hn
    change dotProduct x (fun i => (v n i : ℝ)) ≤ (w n : ℝ) ↔ dotProduct x z ≤ b
    exact iff_of_true (by linarith [(abs_le.mp hn).2, (hw n).1]) hx
  · have hgap : 0 < dotProduct x z - b := by linarith
    have ev' : ∀ᶠ n in atTop, 3 * e n < dotProduct x z - b :=
      (show Tendsto (fun n => 3 * e n) atTop (𝓝 0) by
        simpa using tendsto_const_nhds.mul et).eventually (eventually_lt_nhds hgap)
    filter_upwards [he', ev'] with n hn hgn
    change dotProduct x (fun i => (v n i : ℝ)) ≤ (w n : ℝ) ↔ dotProduct x z ≤ b
    exact iff_of_false (by linarith [(abs_le.mp hn).1, (hw n).2]) hx

lemma oma_mass_tendsto {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    {S : Set A} {D : ℕ → Set A} (hS : MeasurableSet S) (hD : ∀ n, MeasurableSet (D n))
    (h : ∀ x, ∀ᶠ n in atTop, x ∈ D n ↔ x ∈ S) :
    Tendsto (fun n => μ.real (D n)) atTop (𝓝 (μ.real S)) := by
  exact (ENNReal.tendsto_toReal (measure_ne_top μ S)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hS hD (Eventually.of_forall h))

lemma oma_joint_meas {A : Type*} [MeasurableSpace A] {d : ℕ} {Z : A → Fin d → ℝ}
    (hZ : Measurable Z) (t : ℝ) :
    MeasurableSet {p : A × (Fin d → ℝ) | p.2 ∈ closedHalfspace (Z p.1) t} :=
  oma_pair_meas measurable_snd (hZ.comp measurable_fst) t

lemma oma_cond_event {Ω A V : Type*} [H : MeasurableSpace Ω] [mA : MeasurableSpace A]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → A} {X : Ω → V}
    (hW : Measurable W) (hX : Measurable X) {S : Set (A × V)} (hS : MeasurableSet S) :
    condExp (mA.comap W) P (((fun ω => (W ω, X ω)) ⁻¹' S).indicator (fun _ => (1 : ℝ))) =ᵐ[P]
      fun ω => (condDistrib X W P (W ω)).real {x | (W ω, x) ∈ S} := by
  let f : A × V → ℝ := S.indicator (fun _ => 1)
  have hf : StronglyMeasurable f := (measurable_const.indicator hS).stronglyMeasurable
  have hl : (fun ω => f (W ω, X ω)) =
      ((fun ω => (W ω, X ω)) ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
    ext ω
    by_cases h : (W ω, X ω) ∈ S <;> simp [f, h]
  have hi : Integrable (fun ω => f (W ω, X ω)) P := by
    rw [hl]
    exact (integrable_const (1 : ℝ)).indicator (hS.preimage (hW.prodMk hX))
  have he := condExp_prod_ae_eq_integral_condDistrib hW hX.aemeasurable hf hi
  rw [← hl]
  filter_upwards [he] with ω hω
  rw [hω]
  have hm : MeasurableSet {x | (W ω, x) ∈ S} := hS.preimage (measurable_const.prodMk measurable_id)
  have hr : (fun x => f (W ω, x)) = {x | (W ω, x) ∈ S}.indicator (fun _ => (1 : ℝ)) := by
    ext x
    by_cases h : (W ω, x) ∈ S <;> simp [f, h]
  rw [hr, integral_indicator hm]
  simp

lemma oma_kernel_random {Ω : Type*} [H : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : MeasurableSpace Ω) (hF : F ≤ H)
    {X Z : Ω → Fin d → ℝ} (hX : @Measurable Ω _ H _ X)
    (hZ : @Measurable Ω _ F _ Z) (t : ℝ) :
    condExp F P ({ω | X ω ∈ closedHalfspace (Z ω) t}.indicator (fun _ => (1 : ℝ))) =ᵐ[P]
      fun ω => (@condDistrib Ω Ω _ _ _ _ H F X id P _ ω).real (closedHalfspace (Z ω) t) := by
  have hI : @Measurable Ω Ω H F id := fun _ hs => hF _ hs
  have he := @oma_cond_event Ω Ω _ H F _ _ _ P _ id X hI hX _ (@oma_joint_meas Ω F d Z hZ t)
  rw [MeasurableSpace.comap_id] at he
  exact he

lemma oma_bound {Ω : Type*} [H : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : MeasurableSpace Ω) (hF : F ≤ H)
    (X Y : Ω → Fin d → ℝ) (hX : @Measurable Ω _ H _ X) (hY : @Measurable Ω _ H _ Y) :
    BoundsRandomHalfspaces (H := H) P F X Y (closedHalfspaces d) := by
  let K := @condDistrib Ω Ω _ _ _ _ H F X id P _
  let L := @condDistrib Ω Ω _ _ _ _ H F Y id P _
  let C : ((Fin d → ℚ) × ℚ) → Set (Fin d → ℝ) :=
    fun q => closedHalfspace (fun i => q.1 i) q.2
  let a := fun (ω : Ω) (S : Set (Fin d → ℝ)) => |(K ω).real S - (L ω).real S|
  let g := fun ω => ⨆ q, a ω (C q)
  have hbounded (ω : Ω) : BddAbove (range fun q => a ω (C q)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, rfl⟩
    change |(K ω).real (C q) - (L ω).real (C q)| ≤ 1
    have hK : (K ω).real (C q) ≤ 1 := measureReal_le_one
    have hL : (L ω).real (C q) ≤ 1 := measureReal_le_one
    have nK : 0 ≤ (K ω).real (C q) := measureReal_nonneg
    have nL : 0 ≤ (L ω).real (C q) := measureReal_nonneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg : @Measurable Ω ℝ F _ g := by
    apply Measurable.iSup
    intro q
    have hC : MeasurableSet (C q) := oma_half_meas _ _
    exact ((K.measurable_coe hC).ennreal_toReal.sub (L.measurable_coe hC).ennreal_toReal).abs
  have hp (ω : Ω) (z : Fin d → ℝ) (b : ℝ) : a ω (closedHalfspace z b) ≤ g ω := by
    obtain ⟨q, hq⟩ := oma_approx z b
    have hD : ∀ n, MeasurableSet (C (q n)) := fun n => oma_half_meas _ _
    have h₁ := oma_mass_tendsto (K ω) (oma_half_meas z b) hD hq
    have h₂ := oma_mass_tendsto (L ω) (oma_half_meas z b) hD hq
    exact le_of_tendsto (h₁.sub h₂).abs (Eventually.of_forall fun n => le_ciSup (hbounded ω) (q n))
  have hr (Z : Ω → Fin d → ℝ) (hZ : @Measurable Ω _ F _ Z) (t : ℝ) :
      conditionalGap (H := H) P F {ω | X ω ∈ closedHalfspace (Z ω) t}
        {ω | Y ω ∈ closedHalfspace (Z ω) t} =ᵐ[P] fun ω => a ω (closedHalfspace (Z ω) t) := by
    filter_upwards [@oma_kernel_random Ω H d P _ F hF X Z hX hZ t,
      @oma_kernel_random Ω H d P _ F hF Y Z hY hZ t] with ω h₁ h₂
    simp only [conditionalGap, a, K, L, h₁, h₂]
  have hc (z : Fin d → ℝ) (b : ℝ) :
      conditionalGap (H := H) P F (X ⁻¹' closedHalfspace z b) (Y ⁻¹' closedHalfspace z b) =ᵐ[P]
        fun ω => a ω (closedHalfspace z b) :=
    hr (fun _ => z) measurable_const b
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · rintro _ ⟨z, b, rfl⟩
    filter_upwards [hc z b] with ω hω
    rw [hω]
    exact hp ω z b
  · intro u hu
    have he (q : (Fin d → ℚ) × ℚ) : ∀ᵐ ω ∂P, a ω (C q) ≤ u ω := by
      filter_upwards [hu (C q) ⟨fun i => q.1 i, q.2, rfl⟩, hc (fun i => q.1 i) q.2] with ω hb hω
      exact hω ▸ hb
    filter_upwards [ae_all_iff.2 he] with ω hω
    exact ciSup_le hω
  · intro Z hZ t
    filter_upwards [hr Z hZ t] with ω hω
    rw [hω]
    exact hp ω (Z ω) t

end OMA.S_mo_304640

open OMA.S_mo_304640

theorem OMA.solution : type_of% @OMA.S_mo_304640.main := by
  intro Ω H d P hP F hF X Y hX hY
  have hb := @oma_bound Ω H d P hP F hF X Y hX hY
  refine ⟨⟨closedHalfspaces d, ?_, hb⟩, hb⟩
  rintro C ⟨z, b, rfl⟩
  exact oma_half_meas z b
