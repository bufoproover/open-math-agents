import OMAStatements.S_mo_304896

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace OMA.M304896

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace.MetrizableSpace X]

abbrev zeros (f : X → ℝ) := {μ : ProbabilityMeasure X | (∫ x, f x ∂(μ : Measure X)) = 0}

theorem pointZeros {f : X → ℝ} (h : IsClosed (zeros f)) :
    IsClosed {x : X | f x = 0} := by
  let δ (x : X) : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩
  have hδ : Continuous δ := ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr (by
    intro g
    simpa [δ] using g.continuous)
  convert h.preimage hδ using 1
  ext x
  change f x = 0 ↔ (∫ y, f y ∂Measure.dirac x) = 0
  rw [integral_dirac]

theorem closedNull {G : Set X} (hG : IsOpen G) :
    IsClosed {μ : ProbabilityMeasure X | (μ : Measure X) G = 0} := by
  let S := {μ : ProbabilityMeasure X | (μ : Measure X) G = 0}
  change IsClosed S
  apply isClosed_of_closure_subset
  intro μ hm
  have hL : NeBot (𝓝[S] μ) := mem_closure_iff_nhdsWithin_neBot.mp hm
  have ht : Tendsto id (𝓝[S] μ) (𝓝 μ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hG
  have he : (fun ν : ProbabilityMeasure X => (ν : Measure X) G) =ᶠ[𝓝[S] μ] fun _ => 0 :=
    self_mem_nhdsWithin
  change (μ : Measure X) G ≤ Filter.liminf (fun ν : ProbabilityMeasure X => (ν : Measure X) G) (𝓝[S] μ) at hh
  rw [Filter.liminf_congr he, Filter.liminf_const] at hh
  exact le_antisymm hh zero_le

theorem sameSign {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (hn : ∀ x, 0 ≤ f x) (hz : IsClosed {x : X | f x = 0}) : IsClosed (zeros f) := by
  convert closedNull hz.isOpen_compl using 1
  ext μ
  have hi : Integrable f (μ : Measure X) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)
  exact integral_eq_zero_iff_of_nonneg hn hi

theorem closedGraph {f : X → ℝ} {n p : X} (hn : f n < 0) (hp : 0 < f p)
    (hz : IsClosed (zeros f)) : IsClosed (Function.graph f) := by
  let a (t : ℝ) := max t 0 / (-f n)
  let b (t : ℝ) := max (-t) 0 / f p
  have ha (t : ℝ) : 0 ≤ a t := div_nonneg (le_max_right _ _) (by linarith)
  have hb (t : ℝ) : 0 ≤ b t := div_nonneg (le_max_right _ _) hp.le
  let d (t : ℝ) := 1 + a t + b t
  have hd (t : ℝ) : 0 < d t := by dsimp [d]; linarith [ha t, hb t]
  let m (z : X × ℝ) : Measure X :=
    ENNReal.ofReal (1 / d z.2) • Measure.dirac z.1 +
    ENNReal.ofReal (a z.2 / d z.2) • Measure.dirac n +
    ENNReal.ofReal (b z.2 / d z.2) • Measure.dirac p
  have h1 (t : ℝ) : 0 ≤ 1 / d t := div_nonneg zero_le_one (hd t).le
  have h2 (t : ℝ) : 0 ≤ a t / d t := div_nonneg (ha t) (hd t).le
  have h3 (t : ℝ) : 0 ≤ b t / d t := div_nonneg (hb t) (hd t).le
  let ν (z : X × ℝ) : ProbabilityMeasure X := ⟨m z, ⟨by
    simp only [m, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (h1 _) (h2 _), ← ENNReal.ofReal_add (add_nonneg (h1 _) (h2 _)) (h3 _),
      ← add_div, ← add_div]
    change ENNReal.ofReal (d z.2 / d z.2) = 1
    rw [div_self (hd _).ne', ENNReal.ofReal_one]⟩⟩
  have eval (g : X → ℝ) (z : X × ℝ) :
      (∫ x, g x ∂(ν z : Measure X)) =
        1 / d z.2 * g z.1 + a z.2 / d z.2 * g n + b z.2 / d z.2 * g p := by
    change (∫ x, g x ∂m z) = _
    have atom (t : ℝ) (x : X) : Integrable g (ENNReal.ofReal t • Measure.dirac x) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    simp only [m, integral_add_measure ((atom _ _).add_measure (atom _ _)) (atom _ _),
      integral_add_measure (atom _ _) (atom _ _), integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (h1 _), ENNReal.toReal_ofReal (h2 _), ENNReal.toReal_ofReal (h3 _), smul_eq_mul]
  have hc : Continuous ν := ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr (by
    intro g
    simp only [eval]
    have ca : Continuous a := by dsimp [a]; fun_prop
    have cb : Continuous b := by dsimp [b]; fun_prop
    have cd : Continuous d := by dsimp [d]; fun_prop
    have cs : Continuous (fun z : X × ℝ => d z.2) := cd.comp continuous_snd
    exact (((continuous_const.div cs (fun z => (hd z.2).ne')).mul
      (g.continuous.comp continuous_fst)).add
      (((ca.comp continuous_snd).div cs (fun z => (hd z.2).ne')).mul continuous_const)).add
      (((cb.comp continuous_snd).div cs (fun z => (hd z.2).ne')).mul continuous_const))
  convert hz.preimage hc using 1
  ext z
  change (f z.1 = z.2) ↔ (∫ x, f x ∂(ν z : Measure X)) = 0
  rw [eval]
  have ea : a z.2 * f n = -max z.2 0 := by
    dsimp [a]
    field_simp [ne_of_lt hn]
  have eb : b z.2 * f p = max (-z.2) 0 := by
    dsimp [b]
    field_simp [hp.ne']
  have hmax : -max z.2 0 + max (-z.2) 0 = -z.2 := by
    by_cases h : 0 ≤ z.2
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith), neg_zero, zero_add]
  have he : 1 / d z.2 * f z.1 + a z.2 / d z.2 * f n + b z.2 / d z.2 * f p =
      (f z.1 + (a z.2 * f n + b z.2 * f p)) / d z.2 := by ring
  rw [he, ea, eb, hmax, div_eq_zero_iff, or_iff_left (hd _).ne']
  constructor <;> intro h <;> linarith

theorem mixed [CompactSpace X] {f : X → ℝ} {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) {n p : X}
    (hn : f n < 0) (hp : 0 < f p) (hz : IsClosed (zeros f)) : Continuous f := by
  refine continuous_iff_isClosed.mpr fun s hs => ?_
  let K : Set (X × ℝ) := (univ ×ˢ Icc (-C) C) ∩ (Function.graph f ∩ Prod.snd ⁻¹' s)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).inter_right
    ((closedGraph hn hp hz).inter (hs.preimage continuous_snd))
  convert (hK.image continuous_fst).isClosed using 1
  ext x
  constructor
  · intro hx
    have hxC : f x ∈ Icc (-C) C := abs_le.mp (by simpa only [Real.norm_eq_abs] using hb x)
    exact ⟨(x, f x), ⟨⟨mem_univ _, hxC⟩, rfl, hx⟩, rfl⟩
  · rintro ⟨⟨y, t⟩, ⟨_, hyt, ht⟩, rfl⟩
    change f y = t at hyt
    change f y ∈ s
    exact hyt.symm ▸ ht

end
end OMA.M304896

open OMA.M304896

theorem OMA.solution : type_of% @OMA.S_mo_304896.main := by
  intro X _ _ _ _ _ f hf hb
  dsimp only
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have hB (x : X) : ‖f x‖ ≤ C := hC _ (mem_range_self x)
  refine ⟨fun h => ⟨?_, fun _ => pointZeros h⟩, ?_⟩
  · rintro ⟨n, p, hn, hp⟩
    exact mixed hB hn hp h
  · rintro ⟨hcont, hzero⟩
    by_cases hm : ∃ n p, f n < 0 ∧ 0 < f p
    · exact isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap
        (⟨f, hcont hm⟩ : C(X, ℝ))) continuous_const
    · by_cases hn : ∀ x, 0 ≤ f x
      · exact sameSign hf hB hn (hzero hm)
      · push Not at hn
        obtain ⟨n, hn⟩ := hn
        have hp (x : X) : 0 ≤ - f x := neg_nonneg.mpr (le_of_not_gt (fun hx => hm ⟨n, x, hn, hx⟩))
        have hh := sameSign hf.neg (fun x => by simpa only [Pi.neg_apply, norm_neg] using hB x)
          hp (by simpa only [Pi.neg_apply, neg_eq_zero] using hzero hm)
        simpa only [zeros, Pi.neg_apply, integral_neg, neg_eq_zero] using hh
