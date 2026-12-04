import OMAStatements.S_mo_352704

open Filter
open OMA.S_mo_352704

namespace OMA

lemma mo352704_net {E : Type*} [PseudoMetricSpace E] {K : Set E}
    (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset K, ∀ f ∈ K, ∃ c ∈ S, dist f (c : E) < r := by
  classical
  have hh : K ⊆ ⋃ c : K, Metric.ball (c : E) r := by
    intro f hf
    exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, by simpa using hr⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun c : K => Metric.ball (c : E) r)
    (fun _ => Metric.isOpen_ball) hh
  refine ⟨S, fun f hf => ?_⟩
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hS hf)
  obtain ⟨hmem, hclose⟩ := Set.mem_iUnion.mp hc
  exact ⟨c, hmem, hclose⟩

lemma mo352704_eval {X : Type*} [TopologicalSpace X]
    (f c : ZeroAtInftyContinuousMap X ℝ) (x : X) : |f x - c x| ≤ dist f c := by
  exact BoundedContinuousFunction.abs_sub_coe_le_dist f.toBCF c.toBCF

lemma mo352704_envelope {X : Type*} [TopologicalSpace X]
    {K : Set (ZeroAtInftyContinuousMap X ℝ)} (hK : IsCompact K) :
    ∃ b : ZeroAtInftyContinuousMap X ℝ, (∀ x, 0 ≤ b x) ∧ ∀ f ∈ K, ∀ x, |f x| ≤ b x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hE : Continuous fun p : X × K => p.2.val.toBCF p.1 :=
    ((ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp continuous_subtype_val).comp
      continuous_snd).eval continuous_fst
  let v : X → C(K, ℝ) := fun x =>
    ⟨fun f => f.val x, hE.comp (continuous_const.prodMk continuous_id)⟩
  have hv : Continuous v := ContinuousMap.continuous_of_continuous_uncurry v hE
  have hz : Tendsto (fun x => ‖v x‖) (cocompact X) (nhds 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨S, hS⟩ := mo352704_net hK (show 0 < ε / 2 by positivity)
    have hh : ∀ᶠ x in cocompact X, ∀ c ∈ S, |c.val x| < ε / 2 :=
      (eventually_all_finset S).mpr fun c _ => by
        have hc : Tendsto (fun x : X => c.val x) (cocompact X) (nhds 0) := c.val.zero_at_infty'
        simpa only [Real.dist_eq, sub_zero] using
          Metric.tendsto_nhds.mp hc (ε / 2) (by positivity)
    filter_upwards [hh] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (v x))]
    refine (ContinuousMap.norm_lt_iff (v x) hε).mpr fun f => ?_
    change ‖f.val x‖ < ε
    rw [Real.norm_eq_abs]
    obtain ⟨c, hc, hfc⟩ := hS f f.property
    calc
      |f.val x| ≤ |f.val x - c.val x| + |c.val x| := by
        simpa only [sub_add_cancel] using abs_add_le (f.val x - c.val x) (c.val x)
      _ < ε := by linarith [mo352704_eval f c x, hx c hc]
  refine ⟨{ toFun := fun x => ‖v x‖, continuous_toFun := hv.norm, zero_at_infty' := hz },
    fun x => norm_nonneg (v x), fun f hf x => ?_⟩
  change |(v x) ⟨f, hf⟩| ≤ ‖v x‖
  simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (v x) ⟨f, hf⟩

lemma mo352704_positive_bound {X : Type*} [TopologicalSpace X]
    {L : StrongDual ℝ (ZeroAtInftyContinuousMap X ℝ)} (hL : IsPositive L)
    {g f : ZeroAtInftyContinuousMap X ℝ} (h : ∀ x, |f x| ≤ g x) :
    |L f| ≤ L g := by
  have h₁ := hL (g - f) (fun x => sub_nonneg.mpr ((abs_le.mp (h x)).2))
  have h₂ := hL (g + f) (fun x => by
    change 0 ≤ g x + f x
    linarith [(abs_le.mp (h x)).1])
  rw [map_sub] at h₁
  rw [map_add] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_352704.main := by
  classical
  intro X _ _ _ ι _ _ _ μs μ hpos hμpos
  constructor
  · intro h K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨b, hb₀, hb⟩ := OMA.mo352704_envelope hK
    let δ : ℝ := (ε / 4) / (‖μ‖ + 1)
    have hden : 0 < ‖μ‖ + 1 := by positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδmul : δ * (‖μ‖ + 1) = ε / 4 := div_mul_cancel₀ _ hden.ne'
    let g : ZeroAtInftyContinuousMap X ℝ :=
      { toFun := fun x => min δ (2 * b x)
        continuous_toFun := continuous_const.min (continuous_const.mul b.continuous)
        zero_at_infty' := by
          simpa [min_eq_right hδ.le] using
            (tendsto_const_nhds (x := δ)).min
              ((tendsto_const_nhds (x := (2 : ℝ))).mul b.zero_at_infty') }
    have hg : ‖g‖ ≤ δ := by
      change ‖g.toBCF‖ ≤ δ
      exact (BoundedContinuousFunction.norm_le hδ.le).2 fun x => by
        change ‖min δ (2 * b x)‖ ≤ δ
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hδ.le (by linarith [hb₀ x]))]
        exact min_le_left _ _
    have hμg : μ g ≤ ε / 4 := calc
      μ g ≤ ‖μ g‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖μ‖ * ‖g‖ := μ.le_opNorm g
      _ ≤ ‖μ‖ * δ := mul_le_mul_of_nonneg_left hg (norm_nonneg μ)
      _ ≤ ε / 4 := by nlinarith [hδmul, hδ.le]
    obtain ⟨S, hS⟩ := OMA.mo352704_net hK hδ
    have hS' : ∀ᶠ i in atTop, ∀ c ∈ S, dist (μs i c) (μ c) < ε / 4 :=
      (eventually_all_finset S).mpr fun c _ => Metric.tendsto_nhds.mp (h c) _ (by positivity)
    have hG : ∀ᶠ i in atTop, dist (μs i g) (μ g) < ε / 4 :=
      Metric.tendsto_nhds.mp (h g) _ (by positivity)
    filter_upwards [hS', hG] with i hiS hiG
    intro f hf
    obtain ⟨c, hc, hfc⟩ := hS f hf
    have hdom : ∀ x, |(f - (c : ZeroAtInftyContinuousMap X ℝ)) x| ≤ g x := by
      intro x
      change |f x - c.val x| ≤ min δ (2 * b x)
      refine le_min ((OMA.mo352704_eval f c x).trans hfc.le) ?_
      calc
        |f x - c.val x| ≤ |f x| + |c.val x| := abs_sub _ _
        _ ≤ 2 * b x := by linarith [hb f hf x, hb c c.property x]
    have h₁ := OMA.mo352704_positive_bound (hpos i) hdom
    have h₂ := OMA.mo352704_positive_bound hμpos hdom
    simp only [map_sub] at h₁ h₂
    rw [Real.dist_eq] at hiG
    have hI : μs i g < μ g + ε / 4 := by linarith [(abs_lt.mp hiG).2]
    calc
      dist (μ f) (μs i f) = dist (μs i f) (μ f) := dist_comm _ _
      _ ≤ dist (μs i f) (μs i c) + dist (μs i c) (μ c) + dist (μ c) (μ f) := by
        linarith [dist_triangle (μs i f) (μs i c) (μ f),
          dist_triangle (μs i c) (μ c) (μ f)]
      _ < ε := by
        rw [dist_comm (μ c) (μ f), Real.dist_eq (μs i f) (μs i c), Real.dist_eq (μ f) (μ c)]
        linarith [hiS c hc]
  · intro h f
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hh := Metric.tendstoUniformlyOn_iff.mp (h {f} isCompact_singleton) ε hε
    filter_upwards [hh] with i hi
    simpa [dist_comm] using hi f (Set.mem_singleton f)
