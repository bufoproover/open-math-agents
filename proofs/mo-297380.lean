import OMAStatements.S_mo_297380

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace OMA.S_mo_297380

theorem joint_mass {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → A} {E : Ω → ℝ}
    (hU : Measurable U) (hE : Measurable E) {s : Set (A × ℝ)} (hs : MeasurableSet s) :
    P ((fun ω => (U ω, E ω)) ⁻¹' s) =
      ∫⁻ ω, condDistrib E U P (U ω) (Prod.mk (U ω) ⁻¹' s) ∂P := by
  rw [← Measure.map_apply (hU.prodMk hE) hs,
    ← compProd_map_condDistrib (X := U) hE.aemeasurable, Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hU]

theorem joint_restrict {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → A} {E : Ω → ℝ}
    (hU : Measurable U) (hE : Measurable E) {s : Set A} (hs : MeasurableSet s)
    {d : Set (A × ℝ)} (hd : MeasurableSet d) :
    (P.restrict (U ⁻¹' s)) ((fun ω => (U ω, E ω)) ⁻¹' d) =
      ∫⁻ ω in U ⁻¹' s, condDistrib E U P (U ω) (Prod.mk (U ω) ⁻¹' d) ∂P := by
  rw [Measure.restrict_apply ((hU.prodMk hE) hd)]
  change P ((fun ω => (U ω, E ω)) ⁻¹' (d ∩ Prod.fst ⁻¹' s)) = _
  rw [joint_mass P hU hE (hd.inter (measurable_fst hs)), ← lintegral_indicator (hU hs)]
  apply lintegral_congr
  intro ω
  by_cases h : U ω ∈ s
  · rw [indicator_of_mem (show ω ∈ U ⁻¹' s from h)]
    congr 1
    ext r
    simp [h]
  · rw [indicator_of_notMem (show ω ∉ U ⁻¹' s from h)]
    have he : Prod.mk (U ω) ⁻¹' (d ∩ Prod.fst ⁻¹' s) = ∅ := by
      ext r
      simp [h]
    rw [he, measure_empty]

def positivePrefix {Ω : Type*} (ε : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ i < n, 0 < ε i ω}

def positiveHistory {n : ℕ} (k : ℕ) : Set (Fin n → ℝ) :=
  {z | ∀ i : Fin n, i.val < k → 0 < z i}

theorem measurable_positiveHistory {n : ℕ} (k : ℕ) :
    MeasurableSet (positiveHistory (n := n) k) := by
  rw [show positiveHistory (n := n) k = ⋂ i : Fin n, ⋂ (_ : i.val < k),
      (fun z : Fin n → ℝ => z i) ⁻¹' Ioi 0 by ext z; simp [positiveHistory]]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_pi_apply i measurableSet_Ioi

theorem prefix_preimage {Ω : Type*} (ε : ℕ → Ω → ℝ) {k n : ℕ} (h : k ≤ n) :
    innovationPast ε n ⁻¹' positiveHistory k = positivePrefix ε k := by
  ext ω
  change (∀ i : Fin n, i.val < k → 0 < ε i.val ω) ↔ ∀ i < k, 0 < ε i ω
  exact ⟨fun hp i hi => hp ⟨i, hi.trans_le h⟩ hi, fun hp i hi => hp i.val hi⟩

theorem measurable_innovationPast {Ω : Type*} [MeasurableSpace Ω] {ε : ℕ → Ω → ℝ}
    (hε : ∀ n, Measurable (ε n)) (n : ℕ) : Measurable (innovationPast ε n) :=
  measurable_pi_lambda _ fun i => hε i.val

theorem prefix_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ} (hε : ∀ n, Measurable (ε n))
    (hpos : ∀ n, ∀ᵐ ω ∂P,
      (condDistrib (ε n) (innovationPast ε n) P (innovationPast ε n ω)).IsOpenPosMeasure)
    (n : ℕ) : 0 < P (positivePrefix ε n) := by
  induction n with
  | zero => simp [positivePrefix]
  | succ n ih =>
    have hsplit : positivePrefix ε (n+1) = (ε n ⁻¹' Ioi 0) ∩ positivePrefix ε n := by
      ext ω
      change (∀ i < n+1, 0 < ε i ω) ↔ (0 < ε n ω) ∧ (∀ i < n, 0 < ε i ω)
      constructor
      · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩
      · rintro ⟨ha,hb⟩ i hi
        by_cases h : i = n
        · simpa [h] using ha
        · exact hb i (by omega)
    have heq := joint_restrict P (measurable_innovationPast hε n) (hε n)
      (measurable_positiveHistory n) (measurable_snd (measurableSet_Ioi (a := (0 : ℝ))))
    rw [prefix_preimage ε (le_refl n)] at heq
    change (P.restrict (positivePrefix ε n)) (ε n ⁻¹' Ioi 0) =
      ∫⁻ ω in positivePrefix ε n,
        condDistrib (ε n) (innovationPast ε n) P (innovationPast ε n ω) (Ioi 0) ∂P at heq
    rw [hsplit, ← Measure.restrict_apply (hε n measurableSet_Ioi), heq]
    have hm : Measurable (fun ω =>
        condDistrib (ε n) (innovationPast ε n) P (innovationPast ε n ω) (Ioi 0)) :=
      (Kernel.measurable_coe _ measurableSet_Ioi).comp (measurable_innovationPast hε n)
    refine pos_iff_ne_zero.mpr fun hz => ?_
    have hzero := (lintegral_eq_zero_iff hm).mp hz
    have hpos' := ae_restrict_of_ae (s := positivePrefix ε n) (hpos n)
    have hfalse : ∀ᵐ ω ∂P.restrict (positivePrefix ε n), False := by
      filter_upwards [hzero, hpos'] with ω h0 h1
      letI := h1
      have hp := isOpen_Ioi.measure_pos
        (μ := condDistrib (ε n) (innovationPast ε n) P (innovationPast ε n ω))
        (nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty)
      exact hp.ne' h0
    exact ih.ne' (by simpa using (ae_iff.mp hfalse))

def arEval (β x : ℝ) : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => x
  | n+1, z => β * arEval β x n (fun i => z i.castSucc) + z (Fin.last n)

theorem measurable_arEval (β x : ℝ) (n : ℕ) : Measurable (arEval β x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_const.mul (ih.comp (measurable_pi_lambda _ fun i =>
      measurable_pi_apply i.castSucc))).add (measurable_pi_apply (Fin.last n))

theorem arEval_innovationPast {Ω : Type*} {ε X : ℕ → Ω → ℝ} {β x : ℝ}
    (h0 : ∀ ω, X 0 ω = x) (hs : ∀ n ω, X (n+1) ω = β * X n ω + ε n ω)
    (n : ℕ) (ω : Ω) : arEval β x n (innovationPast ε n ω) = X n ω := by
  induction n with
  | zero => exact (h0 ω).symm
  | succ n ih =>
    change β * arEval β x n (innovationPast ε n ω) + ε n ω = X (n+1) ω
    rw [ih, hs]

theorem geometric_tail {β C : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    ∃ N : ℕ, (∑' j : ℕ, ENNReal.ofReal (C * β ^ (j + N + 1))) < 1 := by
  have hs : Summable (fun n : ℕ => C * β ^ (n+1)) := by
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      (summable_geometric_of_lt_one hβ hβ').mul_left (C*β)
  have ht := ENNReal.tendsto_sum_nat_add (fun n : ℕ => ENNReal.ofReal (C * β ^ (n+1)))
    hs.tsum_ofReal_ne_top
  exact (ht.eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists

def badInnovation (a b : ℝ) : Set ℝ := Ioc (-max a b) (-min a b)

theorem mem_badInnovation {a b r : ℝ} (h : ¬ (0 < a+r ↔ 0 < b+r)) :
    r ∈ badInnovation a b := by
  change -max a b < r ∧ r ≤ -min a b
  by_cases ha : 0 < a+r
  · have hb : b+r ≤ 0 := le_of_not_gt fun hbp => h (iff_of_true ha hbp)
    exact ⟨by linarith [le_max_left a b], by linarith [min_le_right a b]⟩
  · have hb : 0 < b+r := by
      by_contra hbn
      exact h (iff_of_false ha hbn)
    exact ⟨by linarith [le_max_right a b], by linarith [min_le_left a b, le_of_not_gt ha]⟩

theorem measure_badInnovation (ν : Measure ℝ) (M : ℝ)
    (h : ∀ a b : ℝ, a < b → ν (Ioc a b) ≤ ENNReal.ofReal (M * (b - a))) (a b : ℝ) :
    ν (badInnovation a b) ≤ ENNReal.ofReal (M * |a - b|) := by
  unfold badInnovation
  by_cases hlt : -max a b < -min a b
  · have heq : -min a b - -max a b = |a - b| := by
      rw [neg_sub_neg, max_sub_min_eq_abs']
    rw [← heq]
    exact h _ _ hlt
  · rw [Ioc_eq_empty hlt, measure_empty]
    exact zero_le

end OMA.S_mo_297380

open OMA.S_mo_297380

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_297380.main := by
  intro Ω m P hP ε X Y β x₀ y₀ hβpos hβlt hx₀ hy₀ hε hX hY hstat hX₀ hY₀ hXstep hYstep hc
  obtain ⟨M, hM, hc⟩ := hc
  let q (n : ℕ) := ENNReal.ofReal ((M * |x₀ - y₀|) * β ^ (n+1))
  obtain ⟨N, hN⟩ := geometric_tail (C := M * |x₀-y₀|) hβpos.le hβlt
  change (∑' j : ℕ, q (j + N)) < 1 at hN
  let A := positivePrefix ε N
  let R := P.restrict A
  have hA : MeasurableSet A := by
    rw [show A = positivePrefix ε N from rfl, ← prefix_preimage ε (le_refl N)]
    exact measurable_innovationPast hε N (measurable_positiveHistory N)
  have hApos : 0 < P A := prefix_pos P hε (fun n => (hc n).mono fun _ h => h.1) N
  let D (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
    {p | p.2 ∈ badInnovation (β * arEval β x₀ n p.1) (β * arEval β y₀ n p.1)}
  let B (n : ℕ) : Set Ω := (fun ω => (innovationPast ε n ω, ε n ω)) ⁻¹' D n
  have hD (n : ℕ) : MeasurableSet (D n) := by
    have ha : Measurable (fun p : (Fin n → ℝ) × ℝ => β * arEval β x₀ n p.1) :=
      measurable_const.mul ((measurable_arEval β x₀ n).comp measurable_fst)
    have hb : Measurable (fun p : (Fin n → ℝ) × ℝ => β * arEval β y₀ n p.1) :=
      measurable_const.mul ((measurable_arEval β y₀ n).comp measurable_fst)
    exact (measurableSet_lt (ha.max hb).neg measurable_snd).inter
      (measurableSet_le measurable_snd (ha.min hb).neg)
  have hdiff (n : ℕ) (ω : Ω) : X n ω - Y n ω = β ^ n * (x₀ - y₀) := by
    induction n with
    | zero => rw [hX₀, hY₀, pow_zero, one_mul]
    | succ n ih =>
      rw [hXstep, hYstep, add_sub_add_right_eq_sub, ← mul_sub, ih, pow_succ]
      ring
  have hbnd (n : ℕ) (hn : N ≤ n) : R (B n) ≤ q n * P A := by
    have hj := joint_restrict P (measurable_innovationPast hε n) (hε n)
      (measurable_positiveHistory N) (hD n)
    rw [prefix_preimage ε hn] at hj
    change R (B n) = _ at hj
    rw [hj, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (s := A) (hc n)] with ω hω
    have hsection : Prod.mk (innovationPast ε n ω) ⁻¹' D n =
        badInnovation (β * X n ω) (β * Y n ω) := by
      change badInnovation (β * arEval β x₀ n (innovationPast ε n ω))
        (β * arEval β y₀ n (innovationPast ε n ω)) = _
      rw [arEval_innovationPast hX₀ hXstep, arEval_innovationPast hY₀ hYstep]
    rw [hsection]
    calc
      _ ≤ ENNReal.ofReal (M * |β * X n ω - β * Y n ω|) :=
        measure_badInnovation _ M hω.2 _ _
      _ = q n := by
        rw [← mul_sub, hdiff, abs_mul, abs_mul, abs_of_nonneg hβpos.le,
          abs_of_nonneg (pow_nonneg hβpos.le n)]
        unfold q
        rw [pow_succ]
        ring_nf
  let bad := ⋃ j : ℕ, B (j + N)
  have hbad : R bad < P A := calc
    R bad ≤ ∑' j : ℕ, R (B (j + N)) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, q (j + N) * P A := ENNReal.tsum_le_tsum fun j => hbnd _ (by omega)
    _ = (∑' j : ℕ, q (j + N)) * P A := ENNReal.tsum_mul_right
    _ < P A := by
      simpa using ENNReal.mul_lt_mul_left hApos.ne' (measure_ne_top P A) hN
  have hgood : 0 < R badᶜ := by
    refine pos_iff_ne_zero.mpr fun hz => ?_
    have hle := measure_union_le (μ := R) bad badᶜ
    rw [union_compl_self, hz, add_zero] at hle
    exact (not_lt_of_ge hle) (by simpa [R] using hbad)
  have hAg : 0 < P (badᶜ ∩ A) := by
    simpa only [R, Measure.restrict_apply' hA] using hgood
  have early (ω : Ω) (hω : ω ∈ A) (t : ℕ) : t ≤ N → 0 < X t ω ∧ 0 < Y t ω := by
    induction t with
    | zero =>
      intro _
      rw [hX₀, hY₀]
      exact ⟨hx₀, hy₀⟩
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hεt := hω t (by omega)
      rw [hXstep, hYstep]
      exact ⟨add_pos (mul_pos hβpos hprev.1) hεt, add_pos (mul_pos hβpos hprev.2) hεt⟩
  refine hAg.trans_le (measure_mono ?_)
  rintro ω ⟨hg, ha⟩ t
  by_cases ht : t ≤ N
  · exact iff_of_true (early ω ha t ht).1 (early ω ha t ht).2
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n+1 := ⟨t-1, by omega⟩
  have hge : N ≤ n := by omega
  by_contra hdis
  apply hg
  refine mem_iUnion.mpr ⟨n-N, ?_⟩
  rw [Nat.sub_add_cancel hge]
  change ε n ω ∈ badInnovation (β * arEval β x₀ n (innovationPast ε n ω))
    (β * arEval β y₀ n (innovationPast ε n ω))
  rw [arEval_innovationPast hX₀ hXstep, arEval_innovationPast hY₀ hYstep]
  apply mem_badInnovation
  simpa only [hXstep, hYstep] using hdis
