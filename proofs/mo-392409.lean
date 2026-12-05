import OMAStatements.S_mo_392409

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal

namespace OMA

lemma nonLebesgue392 : ∃ s : Set ℝ, s ⊆ Icc 0 1 ∧ ¬ NullMeasurableSet s (volume : Measure ℝ) := by
  classical
  let R : Setoid ↥unitInterval :=
    { r := fun x y => ∃ q : ℚ, (x : ℝ) - (y : ℝ) = (q : ℝ)
      iseqv := ⟨fun x => ⟨0, by simp⟩, by
        rintro x y ⟨q, hq⟩
        exact ⟨-q, by push_cast; linarith⟩, by
        rintro x y z ⟨q, hq⟩ ⟨r, hr⟩
        exact ⟨q + r, by push_cast; linarith⟩⟩ }
  let s : Set ℝ := range (fun c : Quotient R => (c.out : ℝ))
  have hs : s ⊆ Icc 0 1 := by
    rintro x ⟨c, rfl⟩
    exact c.out.property
  refine ⟨s, hs, ?_⟩
  intro hm
  let T (q : ℚ) : Set ℝ := (fun x : ℝ => x - (q : ℝ)) ⁻¹' s
  have hp (q : ℚ) : MeasurePreserving (fun x : ℝ => x - (q : ℝ)) volume volume :=
    measurePreserving_sub_right volume (q : ℝ)
  have hT (q : ℚ) : NullMeasurableSet (T q) volume := hm.preimage (hp q).quasiMeasurePreserving
  have hv (q : ℚ) : volume (T q) = volume s :=
    Measure.measure_preimage_of_map_eq_self (hp q).map_eq hm
  have hd : Pairwise (fun q r : ℚ => Disjoint (T q) (T r)) := by
    intro q r hqr
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha⟩ ⟨b, hb⟩
    have hab : R.r a.out b.out := ⟨r - q, by
      change (a.out : ℝ) = x - (q : ℝ) at ha
      change (b.out : ℝ) = x - (r : ℝ) at hb
      push_cast
      rw [ha, hb]
      ring⟩
    have he : a = b := by simpa only [Quotient.out_eq] using Quotient.sound hab
    subst b
    apply hqr
    exact_mod_cast (show (q : ℝ) = (r : ℝ) by linarith)
  let f (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)
  have hf : Function.Injective f := by
    intro n m h
    simp only [f, one_div] at h
    have he : (n : ℚ) = (m : ℚ) := add_right_cancel (inv_injective h)
    exact_mod_cast he
  have hsub : (⋃ n : ℕ, T (f n)) ⊆ Icc (0 : ℝ) 2 := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hi := hs hn
    change 0 ≤ x - (f n : ℝ) ∧ x - (f n : ℝ) ≤ 1 at hi
    have he : (f n : ℝ) = 1 / ((n : ℝ) + 1) := by dsimp [f]; push_cast; rfl
    rw [he] at hi
    have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
      have hn0 : (0 : ℝ) ≤ n := by positivity
      linarith
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hzero : volume s = 0 := by
    by_contra hne
    have hub : volume (⋃ n : ℕ, T (f n)) ≤ volume (Icc (0 : ℝ) 2) := measure_mono hsub
    rw [measure_iUnion₀ (fun i j hij => (hd (hf.ne hij)).aedisjoint) (fun n => hT (f n))] at hub
    simp only [hv] at hub
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hne, Real.volume_Icc] at hub
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hub)
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ q : ℚ, T q := by
    intro x hx
    let z : ↥unitInterval := ⟨x, hx⟩
    let c : Quotient R := Quotient.mk R z
    have hrel : R.r z c.out := Quotient.exact c.out_eq.symm
    obtain ⟨q, hq⟩ := hrel
    apply mem_iUnion.mpr
    refine ⟨q, c, ?_⟩
    change (c.out : ℝ) = x - (q : ℝ)
    change x - (c.out : ℝ) = (q : ℝ) at hq
    linarith
  have hnull : volume (⋃ q : ℚ, T q) = 0 := measure_iUnion_null fun q => (hv q).trans hzero
  simpa [hnull, Real.volume_Icc] using (measure_mono hcover : volume (Icc (0 : ℝ) 1) ≤ _)

lemma startLaw392 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hY : Measurable Y) (c : ℝ) (hX : X = fun _ => c)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ y : ℝ, ∀ᵐ x ∂(P.map X), cdf (condDistrib Y X P x) y = cdf μ y) :
    P.map Y = μ := by
  subst X
  have e : P.map (fun _ : Ω => c) = Measure.dirac c := by simp [Measure.map_const]
  have hc : condDistrib Y (fun _ : Ω => c) P c = μ := by
    apply Measure.eq_of_cdf
    ext y
    simpa [e, ae_dirac_iff] using h y
  have hm : Measurable (fun _ : Ω => c) := measurable_const
  rw [← condDistrib_comp_map hm.aemeasurable hY.aemeasurable, e,
    Measure.dirac_bind (condDistrib Y (fun _ : Ω => c) P).measurable, hc]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392409.main) := by
  classical
  intro h
  obtain ⟨s, hs, hnm⟩ := OMA.nonLebesgue392
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  let : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hin : Integrable (fun x : ℝ => x) ν := continuous_id.integrableOn_Icc
  have hsupp : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hmean : (∫ x : ℝ, x ∂ν) ≤ 1 := by
    calc
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν := integral_mono_ae hin (integrable_const _) (hsupp.mono fun x hx => hx.2)
      _ = 1 := by simp
  let f (x : ℝ) : ℝ := if x = -1 then 2 else if x ∈ s then 3 else 4
  let law (x : ℝ) : ProbabilityMeasure ℝ := if x = 2 then ⟨ν, inferInstance⟩
    else ⟨Measure.dirac (f x), inferInstance⟩
  have lzero : (law 2 : Measure ℝ) = ν := by simp [law]
  have lother (x : ℝ) (hx : x ≠ 2) : (law x : Measure ℝ) = Measure.dirac (f x) := by simp [law, hx]
  let M (x : ℝ) := ∫ y : ℝ, y ∂(law x : Measure ℝ)
  have hroot : ∃! x : ℝ, M x = 2 := by
    refine ⟨-1, ?_, ?_⟩
    · simp [M, lother (-1) (by norm_num), f]
    · intro x hx
      change (∫ y : ℝ, y ∂(law x : Measure ℝ)) = 2 at hx
      by_cases h2 : x = 2
      · subst x
        rw [lzero] at hx
        linarith
      · rw [lother x h2, integral_dirac] at hx
        by_contra hn
        by_cases hxs : x ∈ s <;> norm_num [f, hn, hxs] at hx
  have hint (x : ℝ) : Integrable (fun y : ℝ => y) (law x : Measure ℝ) ∧ M x = (∫ y : ℝ, y ∂(law x : Measure ℝ)) := by
    refine ⟨?_, rfl⟩
    by_cases hx : x = 2
    · subst x
      simpa only [lzero] using hin
    · rw [lother x hx]
      exact integrable_dirac (by simp)
  let a (n : ℕ) : ℝ := if n = 0 then -1 else 0
  have ha : Summable (fun n => (a n) ^ 2) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    simp [a, hn0]
  obtain ⟨K, X, Y, hK, hX, hY, hinit, _, hrec, hcond⟩ := h.1 M 2 law hroot hint a ha 2
  let P : Measure (ℕ → ↥unitInterval) := Measure.infinitePi (fun _ : ℕ => (volume : Measure ↥unitInterval))
  have hY0 : P.map (Y 0) = ν := by
    apply OMA.startLaw392 (hY 0) 2 (funext hinit)
    intro y
    have hconst : ∀ᵐ x ∂(P.map (X 0)), x = (2 : ℝ) := by
      rw [show X 0 = fun _ => (2 : ℝ) from funext hinit, Measure.map_const]
      simp [ae_dirac_iff, P]
    filter_upwards [hcond 0 y, hconst] with x hx he
    subst x
    simpa only [lzero] using hx.1.trans hx.2
  have hXY : X 1 = Y 0 := by
    funext u
    have e := hrec 0 u
    simp only [hinit u, a, if_pos rfl, zero_add] at e
    linarith
  have hX1 : P.map (X 1) = ν := hXY ▸ hY0
  have hcond1 := hcond 1 3
  change ∀ᵐ x ∂(P.map (X 1)), _ at hcond1
  rw [hX1] at hcond1
  let t : Set ℝ := {x | K 1 x (Iic 3) = 1}
  have ht : MeasurableSet t :=
    measurableSet_eq_fun ((K 1).measurable_coe measurableSet_Iic) measurable_const
  have eqν : ∀ᵐ x ∂ν, x ∈ t ↔ x ∈ s := by
    filter_upwards [hcond1, hsupp] with x hx hxsupp
    let : IsMarkovKernel (K 1) := hK 1
    have he := congrArg ENNReal.ofReal hx.2
    rw [ofReal_cdf, ofReal_cdf] at he
    have hx2 : x ≠ 2 := by have := hxsupp.2; linarith
    have hxn : x ≠ -1 := by have := hxsupp.1; linarith
    rw [lother x hx2] at he
    change K 1 x (Iic 3) = 1 ↔ x ∈ s
    rw [he, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases hxs : x ∈ s <;> norm_num [f, hxn, hxs]
  have heq := (ae_restrict_iff' (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))).mp eqν
  apply hnm
  apply ((ht.inter measurableSet_Icc).nullMeasurableSet).congr
  filter_upwards [heq] with x hx
  exact propext ⟨fun hxt => (hx hxt.2).mp hxt.1, fun hxs => ⟨(hx (hs hxs)).mpr hxs, hs hxs⟩⟩