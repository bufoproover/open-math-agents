import OMAStatements.S_mo_268729

open MeasureTheory Finset
open scoped BigOperators ENNReal Classical

namespace OMA

abbrev Perm3 := Equiv.Perm (Fin 3)
abbrev Vec3 := Perm3 → ℝ

lemma perm3_card : Fintype.card Perm3 = 6 := by simp [Perm3, Fintype.card_perm, Nat.factorial]

lemma close_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → Vec3)
    (hf : Integrable f μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (x w : Fin 7 → ℝ), (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      dist (∑ j, w j • f (x j)) (∫ a, f a ∂μ) < ε := by
  have hc : (∫ a, f a ∂μ) ∈ closure (convexHull ℝ (Set.range f)) :=
    (convex_convexHull ℝ (Set.range f)).closure.integral_mem isClosed_closure
      (Filter.Eventually.of_forall fun a => subset_closure (subset_convexHull ℝ _ (Set.mem_range_self a))) hf
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hc ε hε
  obtain ⟨I, hI, z, v, hz, hi, hv, hsum, hval⟩ := eq_pos_convex_span_of_mem_convexHull hy
  letI := hI
  have hdim : Module.finrank ℝ Vec3 = 6 := by rw [Module.finrank_pi, perm3_card]
  have hle : Fintype.card I ≤ 7 := calc
    Fintype.card I ≤ _ := hi.card_le_finrank_succ
    _ ≤ Module.finrank ℝ Vec3 + 1 := Nat.add_le_add_right (Submodule.finrank_le _) 1
    _ = 7 := by rw [hdim]
  let e : I ↪ Fin 7 := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hle)
  choose g hg using fun i => hz (Set.mem_range_self i)
  let x := Function.extend e g (fun _ => 0)
  let w := Function.extend e v (fun _ => 0)
  have hx (i : I) : x (e i) = g i := e.injective.extend_apply _ _ _
  have hw (i : I) : w (e i) = v i := e.injective.extend_apply _ _ _
  have hz0 (j : Fin 7) (hj : j ∉ univ.map e) : w j = 0 := by
    apply Function.extend_apply' _ _ _
    simpa using hj
  have htrans {E : Type} [AddCommMonoid E] (F : Fin 7 → E)
      (hF : ∀ j, j ∉ univ.map e → F j = 0) :
      ∑ j, F j = ∑ i, F (e i) := by
    rw [← sum_map]
    exact (sum_subset (subset_univ _) fun j _ hj => hF j hj).symm
  refine ⟨x, w, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ univ.map e
    · obtain ⟨i, _, rfl⟩ := mem_map.1 hj
      exact hw i ▸ (hv i).le
    · simp [hz0 j hj]
  · rw [htrans w hz0]
    simpa only [hw] using hsum
  · rw [htrans (fun j => w j • f (x j)) (fun j hj => by simp [hz0 j hj]),
      show (∑ i, w (e i) • f (x (e i))) = y by simpa only [hw, hx, hg] using hval]
    simpa only [dist_comm] using hd

def ord3 {α : Type} [LT α] (π : Perm3) (x : Fin 3 → α) : Prop :=
  x (π 0) < x (π 1) ∧ x (π 1) < x (π 2)

lemma meas_ord3 (π : Perm3) : MeasurableSet {x : Fin 3 → ℝ | ord3 π x} := by
  exact (measurableSet_lt (measurable_pi_apply (π 0)) (measurable_pi_apply (π 1))).inter
    (measurableSet_lt (measurable_pi_apply (π 1)) (measurable_pi_apply (π 2)))

noncomputable def ind3 (x : Fin 3 → ℝ) : Vec3 := fun π =>
  {y | ord3 π y}.indicator (fun _ => 1) x

lemma ind3_meas : Measurable ind3 := by
  apply measurable_pi_iff.mpr
  exact fun π => measurable_const.indicator (meas_ord3 π)

lemma ind3_bound (x : Fin 3 → ℝ) : ‖ind3 x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro π
  by_cases h : ord3 π x <;> simp [ind3, h]

lemma int_bound {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → Vec3} (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

noncomputable def score (μ : Fin 3 → ProbabilityMeasure ℝ) : Vec3 :=
  ∫ x, ind3 x ∂Measure.pi (fun i => (μ i : Measure ℝ))

lemma score_apply (μ : Fin 3 → ProbabilityMeasure ℝ) (π : Perm3) :
    score μ π = (Measure.pi (fun i => (μ i : Measure ℝ))).real {x | ord3 π x} := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Perm3 => ℝ) π
  change L (∫ x, ind3 x ∂Measure.pi (fun i => (μ i : Measure ℝ))) = _
  rw [← L.integral_comp_comm (int_bound ind3_meas ind3_bound)]
  exact integral_indicator_one (meas_ord3 π)

noncomputable def slice3 (μ : Fin 3 → ProbabilityMeasure ℝ) (i : Fin 3) (a : ℝ) : Vec3 :=
  ∫ y, ind3 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm (a,y))
      ∂Measure.pi (fun j => (μ (i.succAbove j) : Measure ℝ))

lemma slice_eq (μ : Fin 3 → ProbabilityMeasure ℝ) (i : Fin 3) :
    score μ = ∫ a, slice3 μ i a ∂(μ i : Measure ℝ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let M := fun i => (μ i : Measure ℝ)
  let N := Measure.pi (fun j => M (i.succAbove j))
  have he : MeasurePreserving e (Measure.pi M) ((M i).prod N) :=
    measurePreserving_piFinSuccAbove M i
  have hi : Integrable (ind3 ∘ e.symm) ((M i).prod N) :=
    int_bound (ind3_meas.comp e.symm.measurable) (fun x => ind3_bound _)
  calc
    score μ = ∫ x, (ind3 ∘ e.symm) x ∂((M i).prod N) := by
      rw [← he.map_eq, integral_map he.measurable.aemeasurable
        (ind3_meas.comp e.symm.measurable).aestronglyMeasurable]
      simp [score, M]
    _ = _ := integral_prod _ hi

lemma slice_int (μ : Fin 3 → ProbabilityMeasure ℝ) (i : Fin 3) :
    Integrable (slice3 μ i) (μ i : Measure ℝ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hi : Integrable (ind3 ∘ e.symm) ((μ i : Measure ℝ).prod
      (Measure.pi (fun j => (μ (i.succAbove j) : Measure ℝ)))) :=
    int_bound (ind3_meas.comp e.symm.measurable) (fun x => ind3_bound _)
  exact hi.integral_prod_left

lemma slice_update (μ : Fin 3 → ProbabilityMeasure ℝ) (i : Fin 3) (ν : ProbabilityMeasure ℝ) :
    slice3 (Function.update μ i ν) i = slice3 μ i := by
  have he : (fun j : Fin 2 => ((Function.update μ i ν) (i.succAbove j) : Measure ℝ)) =
      (fun j : Fin 2 => (μ (i.succAbove j) : Measure ℝ)) := by
    funext j
    rw [Function.update_of_ne (Fin.succAbove_ne _ _)]
  funext a
  unfold slice3
  rw [he]

noncomputable def mix {α ι : Type} [MeasurableSpace α] [Fintype ι]
    (x : ι → α) (a : ι → ℝ≥0∞) : Measure α := ∑ j, a j • Measure.dirac (x j)

lemma mix_apply {α ι : Type} [MeasurableSpace α] [Fintype ι]
    (x : ι → α) (a : ι → ℝ≥0∞) {s : Set α} (hs : MeasurableSet s) :
    mix x a s = ∑ j, if x j ∈ s then a j else 0 := by
  rw [mix, Measure.finsetSum_apply]
  apply sum_congr rfl
  intro j _
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs]
  by_cases h : x j ∈ s <;> simp [h]

noncomputable def atom {ι : Type} [Fintype ι] (x w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    ProbabilityMeasure ℝ :=
  ⟨mix x (fun j => ENNReal.ofReal (w j)), ⟨by
    rw [mix_apply _ _ MeasurableSet.univ]
    simp only [Set.mem_univ, if_true]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hs, ENNReal.ofReal_one]⟩⟩

lemma mix_int {α ι E : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : ι → α) (a : ι → ℝ≥0∞) (ha : ∀ j, a j ≠ ⊤) (f : α → E) :
    ∫ y, f y ∂mix x a = ∑ j, (a j).toReal • f (x j) := by
  rw [mix, integral_finsetSum_measure]
  · simp [integral_smul_measure]
  · intro j _
    exact (integrable_dirac (by simp : ‖f (x j)‖ₑ < ⊤)).smul_measure (ha j)

lemma pi_atom {ι : Type} [Fintype ι] (x w : Fin 3 → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i, ∑ j, w i j = 1) :
    Measure.pi (fun i => (atom (x i) (w i) (hw i) (hs i) : Measure ℝ)) =
      mix (fun t : Fin 3 → ι => fun i => x i (t i))
        (fun t => ∏ i, ENNReal.ofReal (w i (t i))) := by
  apply Measure.pi_eq
  intro s hs'
  rw [mix_apply _ _ (MeasurableSet.univ_pi hs')]
  change (∑ t : Fin 3 → ι, if (fun i => x i (t i)) ∈ Set.univ.pi s then _ else 0) =
    ∏ i, mix (x i) (fun j => ENNReal.ofReal (w i j)) (s i)
  simp_rw [mix_apply _ _ (hs' _)]
  rw [Finset.prod_univ_sum]
  apply sum_congr rfl
  intro t _
  by_cases h : ∀ i, x i (t i) ∈ s i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [if_neg (by simpa using h)]
    symm
    exact prod_eq_zero (mem_univ i) (if_neg hi)

noncomputable def poly3 {ι α : Type} [Fintype ι] [LT α]
    (x : Fin 3 → ι → α) (w : Fin 3 → ι → ℝ) : Vec3 := fun π =>
  ∑ t : Fin 3 → ι, if ord3 π (fun i => x i (t i)) then ∏ i, w i (t i) else 0

lemma atom_prob {ι : Type} [Fintype ι] (x w : Fin 3 → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i, ∑ j, w i j = 1) (π : Perm3) :
    (Measure.pi (fun i => (atom (x i) (w i) (hw i) (hs i) : Measure ℝ))).real {x | ord3 π x} = poly3 x w π := by
  rw [pi_atom, measureReal_def, mix_apply _ _ (meas_ord3 π), ENNReal.toReal_sum]
  · apply sum_congr rfl
    intro t _
    by_cases h : ord3 π (fun i => x i (t i)) <;>
      simp [h, ENNReal.toReal_prod, ENNReal.toReal_ofReal, hw]
  · intro t _
    split
    · exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)
    · exact ENNReal.zero_ne_top

lemma approximate_one (μ : Fin 3 → ProbabilityMeasure ℝ) (i : Fin 3) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (x w : Fin 7 → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1),
      dist (score (Function.update μ i (atom x w hw hs))) (score μ) < δ := by
  obtain ⟨x, w, hw, hs, hd⟩ := close_atoms (μ i : Measure ℝ) (slice3 μ i) (slice_int μ i) δ hδ
  refine ⟨x, w, hw, hs, ?_⟩
  rw [slice_eq (Function.update μ i (atom x w hw hs)) i, slice_update,
    Function.update_self, slice_eq μ i]
  change dist (∫ a, slice3 μ i a ∂mix x (fun j => ENNReal.ofReal (w j))) _ < δ
  rw [mix_int _ _ (fun _ => ENNReal.ofReal_ne_top)]
  simpa only [ENNReal.toReal_ofReal (hw _)] using hd

lemma approximate_atoms (μ : Fin 3 → ProbabilityMeasure ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (x w : Fin 3 → Fin 7 → ℝ), (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧
      dist (poly3 x w) (score μ) < ε := by
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨x0,w0,hw0,hs0,h0⟩ := approximate_one μ 0 (ε / 3) hδ
  let a0 := atom x0 w0 hw0 hs0
  let u0 := Function.update μ 0 a0
  obtain ⟨x1,w1,hw1,hs1,h1⟩ := approximate_one u0 1 (ε / 3) hδ
  let a1 := atom x1 w1 hw1 hs1
  let u1 := Function.update u0 1 a1
  obtain ⟨x2,w2,hw2,hs2,h2⟩ := approximate_one u1 2 (ε / 3) hδ
  let a2 := atom x2 w2 hw2 hs2
  let u2 := Function.update u1 2 a2
  let x : Fin 3 → Fin 7 → ℝ := ![x0,x1,x2]
  let w : Fin 3 → Fin 7 → ℝ := ![w0,w1,w2]
  have hw (i : Fin 3) : ∀ j, 0 ≤ w i j := by fin_cases i; exact hw0; exact hw1; exact hw2
  have hs (i : Fin 3) : ∑ j, w i j = 1 := by fin_cases i; exact hs0; exact hs1; exact hs2
  have hu : (fun i => atom (x i) (w i) (hw i) (hs i)) = u2 := by
    funext i
    fin_cases i
    · change a0 = Function.update (Function.update (Function.update μ 0 a0) 1 a1) 2 a2 0
      rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self]
    · change a1 = Function.update (Function.update u0 1 a1) 2 a2 1
      rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]
    · change a2 = Function.update u1 2 a2 2
      rw [Function.update_self]
  refine ⟨x,w,hw,hs,?_⟩
  have he : poly3 x w = score u2 := by
    rw [← hu]
    funext π
    exact (score_apply _ π).trans (atom_prob x w hw hs π) |>.symm
  rw [he]
  change dist (score u0) (score μ) < _ at h0
  change dist (score u1) (score u0) < _ at h1
  change dist (score u2) (score u1) < _ at h2
  linarith [dist_triangle (score u2) (score u1) (score μ),
    dist_triangle (score u1) (score u0) (score μ)]

lemma ord3_mono {α : Type} [LinearOrder α] {π : Perm3} {x : Fin 3 → α}
    (h : ord3 π x) : StrictMono (x ∘ π) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact h.1 | exact h.2 | exact h.1.trans h.2 | contradiction

lemma ord3_uniq {α : Type} [LinearOrder α] {x : Fin 3 → α} {π ρ : Perm3}
    (hπ : ord3 π x) (hρ : ord3 ρ x) : π = ρ := by
  let f : Fin 3 → Fin 3 := fun i => π.symm (ρ i)
  have hm : StrictMono f := by
    intro i j hij
    apply (ord3_mono hπ).lt_iff_lt.mp
    simpa [f, Function.comp_def] using (ord3_mono hρ) hij
  apply Equiv.ext
  intro i
  simpa [f] using congrArg π (hm.apply_eq (x := i)).symm

lemma sortAtoms (x : Fin 3 → Fin 7 → ℝ) :
    ∃ e : Fin 3 × Fin 7 ≃ Fin 21, ∀ a b, x a.1 a.2 < x b.1 b.2 → e a < e b := by
  let k : Fin 3 × Fin 7 → ℝ ×ₗ (Fin 3 ×ₗ Fin 7) := fun a => toLex (x a.1 a.2, toLex a)
  have hk : Function.Injective k := by
    intro a b h
    exact congrArg (fun z => ofLex (ofLex z).2) h
  let g := Equiv.ofInjective k hk
  letI := Fintype.ofEquiv _ g
  have hc : Fintype.card (Set.range k) = 21 := (Fintype.card_congr g).symm.trans (by simp)
  let e := (monoEquivOfFin (Set.range k) hc).symm
  refine ⟨g.trans e.toEquiv, ?_⟩
  intro a b h
  change e (g a) < e (g b)
  apply e.strictMono
  change k a < k b
  exact Prod.Lex.left _ _ h

lemma poly3_le {ι α β : Type} [Fintype ι] [LT α] [LT β]
    (x : Fin 3 → ι → α) (y : Fin 3 → ι → β) (w : Fin 3 → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (h : ∀ i k j l, x i j < x k l → y i j < y k l) (π : Perm3) : poly3 x w π ≤ poly3 y w π := by
  unfold poly3
  apply sum_le_sum
  intro t _
  by_cases hx : ord3 π (fun i => x i (t i))
  · have hy : ord3 π (fun i => y i (t i)) := ⟨h _ _ _ _ hx.1, h _ _ _ _ hx.2⟩
    simp [hx, hy]
  · rw [if_neg hx]
    split
    · exact prod_nonneg (fun i _ => hw i (t i))
    · rfl

lemma poly3_total {ι α : Type} [Fintype ι] [LinearOrder α]
    (x : Fin 3 → ι → α) (w : Fin 3 → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, ∑ j, w i j = 1) : ∑ π, poly3 x w π ≤ 1 := by
  unfold poly3
  rw [sum_comm]
  calc
    _ ≤ ∑ t : Fin 3 → ι, ∏ i, w i (t i) := by
      apply sum_le_sum
      intro t _
      by_cases h : ∃ π, ord3 π (fun i => x i (t i))
      · obtain ⟨π,hπ⟩ := h
        rw [sum_eq_single π]
        · simp [hπ]
        · intro ρ _ hρ
          exact if_neg (fun hh => hρ (ord3_uniq hh hπ))
        · simp
      · have hh (π : Perm3) : ¬ ord3 π (fun i => x i (t i)) := fun hπ => h ⟨π,hπ⟩
        simp only [hh, if_false, sum_const_zero]
        exact prod_nonneg (fun i _ => hw i (t i))
    _ = 1 := by rw [← Fintype.prod_sum w]; simp [hs]

lemma poly3_cont {ι α : Type} [Fintype ι] [LT α] (x : Fin 3 → ι → α) : Continuous (poly3 x) := by
  apply continuous_pi
  intro π
  unfold poly3
  apply continuous_finsetSum _
  intro t _
  by_cases h : ord3 π (fun i => x i (t i))
  · simp only [h, if_true]
    exact continuous_finsetProd _ (fun i _ => (continuous_apply (t i)).comp (continuous_apply i))
  · simp only [h, if_false]
    exact continuous_const

noncomputable def tables : Set Vec3 :=
  ⋃ e : Fin 3 × Fin 7 ≃ Fin 21, poly3 (fun i j => e (i,j)) '' (Set.univ.pi fun _ => stdSimplex ℝ (Fin 7))

lemma tables_closed : IsClosed tables := by
  unfold tables
  apply isClosed_iUnion_of_finite
  intro e
  exact ((isCompact_univ_pi fun _ : Fin 3 => isCompact_stdSimplex ℝ (Fin 7)).image
    (poly3_cont _)).isClosed

lemma sum_close {p q r : Vec3} {ε : ℝ} (hp : ∑ π, p π = 1) (hq : ∑ π, q π ≤ 1)
    (hqr : ∀ π, r π ≤ q π) (hd : dist r p < ε / 6) (hε : 0 < ε) : dist p q < ε := by
  have hl (π : Perm3) : p π - ε / 6 ≤ q π := by
    have h := (pi_norm_le_iff_of_nonneg (norm_nonneg (r - p))).1 le_rfl π
    rw [dist_eq_norm] at hd
    change ‖r π - p π‖ ≤ ‖r - p‖ at h
    rw [Real.norm_eq_abs, abs_le] at h
    linarith [hqr π, h.1]
  have hu (π : Perm3) : q π ≤ p π + 5 * (ε / 6) := by
    have hh := sum_le_sum (s := univ.erase π) (fun i _ => hl i)
    rw [sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ π), card_univ, perm3_card] at hh
    have hq' := sum_erase_add (s := univ) q (mem_univ π)
    have hp' := sum_erase_add (s := univ) p (mem_univ π)
    norm_num at hh
    linarith
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show 0 ≤ 5 * (ε / 6) by positivity)).2 ?_) (by linarith)
  intro π
  change ‖p π - q π‖ ≤ _
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hl π, hu π]

lemma score_mem_tables (μ : Fin 3 → ProbabilityMeasure ℝ) (hs : ∑ π, score μ π = 1) : score μ ∈ tables := by
  rw [← tables_closed.closure_eq]
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨x,w,hw,hS,hd⟩ := approximate_atoms μ (ε / 6) (by positivity)
  obtain ⟨e,he⟩ := sortAtoms x
  let y := fun (i : Fin 3) (j : Fin 7) => e (i,j)
  refine ⟨poly3 y w, Set.mem_iUnion.2 ⟨e, w, ?_, rfl⟩, ?_⟩
  · exact Set.mem_pi.2 (fun i _ => ⟨hw i, hS i⟩)
  · exact sum_close hs (poly3_total y w hw hS)
      (poly3_le x y w hw (fun i k j l h => he (i,j) (k,l) h)) hd hε

lemma prod3_perm (v : Fin 3 → ℝ) (π : Perm3) : ∏ i, v i = v (π 0) * v (π 1) * v (π 2) := by
  simpa [Fin.prod_univ_three, mul_assoc, Function.comp_def] using (Equiv.prod_comp π v).symm

lemma table_criterion (e : Fin 3 × Fin 7 ≃ Fin 21) (w : Fin 3 → Fin 7 → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, ∑ j, w i j = 1) :
    S_mo_268729.FiniteCriterion (poly3 (fun i j => e (i,j)) w) := by
  let L : Fin 21 → Fin 3 := fun k => (e.symm k).1
  let W : Fin 21 → ℝ := fun k => w (L k) (e.symm k).2
  let E (i : Fin 3) : Fin 7 ↪ Fin 21 := ⟨fun j => e (i,j), fun a b h => congrArg Prod.snd (e.injective h)⟩
  have hf (i : Fin 3) : univ.filter (fun j => L j = i) = univ.map (E i) := by
    ext k
    rw [mem_filter, mem_map]
    constructor
    · intro h
      refine ⟨(e.symm k).2, mem_univ _, ?_⟩
      change e (i, (e.symm k).2) = k
      rw [← h.2]
      exact e.apply_symm_apply k
    · rintro ⟨j, _, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      change (e.symm (e (i,j))).1 = i
      simp
  refine ⟨L, W, ?_, fun j => hw _ _, ?_, ?_⟩
  · intro i
    rw [hf, card_map, card_univ, Fintype.card_fin]
  · intro i
    rw [hf, sum_map]
    change (∑ j, W (e (i,j))) = 1
    simpa [W, L] using hs i
  · intro π
    rw [poly3, ← sum_filter]
    let F (t : Fin 3 → Fin 7) (k : Fin 3) := e (π k, t (π k))
    let G (u : Fin 3 → Fin 21) (i : Fin 3) := (e.symm (u (π.symm i))).2
    refine sum_nbij' F G ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, ht.2, by simp [F, L], by simp [F, L], by simp [F, L]⟩
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      have H (k : Fin 3) : e (π k, G u (π k)) = u k := by
        have h : L (u k) = π k := by fin_cases k <;> tauto
        simp only [G, Equiv.symm_apply_apply]
        rw [← h]
        exact e.apply_symm_apply (u k)
      simpa only [ord3, H] using And.intro hu.1 hu.2.1
    · intro t _
      funext i
      simp [G,F]
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      funext k
      have h : L (u k) = π k := by fin_cases k <;> tauto
      simp only [F, G, Equiv.symm_apply_apply]
      rw [← h]
      exact e.apply_symm_apply (u k)
    · intro t _
      rw [prod3_perm _ π]
      simp [W,L,F]

lemma criterion_poly {p : Vec3} (hp : S_mo_268729.FiniteCriterion p) :
    ∃ w : Fin 3 → Fin 21 → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧
      p = poly3 (fun _ j => (j.val : ℝ)) w := by
  obtain ⟨L, W, _, hW, hS, hp⟩ := hp
  let w (i : Fin 3) (j : Fin 21) := if L j = i then W j else 0
  refine ⟨w, fun i j => by dsimp [w]; split <;> simp [hW], ?_, ?_⟩
  · intro i
    simpa only [w, ← sum_filter] using hS i
  · funext π
    rw [hp π, sum_filter, poly3]
    let r : (Fin 3 → Fin 21) ≃ (Fin 3 → Fin 21) :=
      ⟨fun t k => t (π k), fun t i => t (π.symm i),
        fun t => by funext i; simp, fun t => by funext i; simp⟩
    symm
    apply Fintype.sum_equiv r
    intro t
    rw [prod3_perm _ π]
    simp only [ord3, r, Equiv.coe_fn_mk, Nat.cast_lt, ← Fin.lt_def]
    by_cases h0 : t (π 0) < t (π 1) ∧ t (π 1) < t (π 2)
    · by_cases h1 : L (t (π 0)) = π 0 <;> by_cases h2 : L (t (π 1)) = π 1 <;> by_cases h3 : L (t (π 2)) = π 2 <;>
        simp [w, h0.1, h0.2, h1, h2, h3]
    · exact (if_neg h0).trans (if_neg (fun h => h0 ⟨h.1, h.2.1⟩)).symm

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_268729.main := by
  intro p _ hsum
  constructor
  · rintro ⟨μ,hμ⟩
    have he : p = score μ := by
      funext π
      exact (hμ π).trans (score_apply μ π).symm
    have hm := score_mem_tables μ (he ▸ hsum)
    obtain ⟨e,w,hw,hq⟩ := Set.mem_iUnion.1 hm
    have hrow (i : Fin 3) : w i ∈ stdSimplex ℝ (Fin 7) := Set.mem_pi.1 hw i (Set.mem_univ i)
    rw [he, ← hq]
    exact table_criterion e w (fun i => (hrow i).1) (fun i => (hrow i).2)
  · intro hp
    obtain ⟨w,hw,hs,rfl⟩ := criterion_poly hp
    refine ⟨fun i => atom (fun j => (j.val : ℝ)) (w i) (hw i) (hs i), ?_⟩
    intro π
    exact (atom_prob (fun _ j => (j.val : ℝ)) w hw hs π).symm