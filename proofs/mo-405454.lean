import OMAStatements.S_mo_405454

open Set Filter BoxIntegral MeasureTheory
open scoped Topology NNReal ENNReal

namespace OMA.S_mo_405454
abbrev X := Fin 1 → ℝ
abbrev B := Box (Fin 1)
noncomputable abbrev mu : Measure X := volume
abbrev P := IntegrationParams.Henstock
abbrev VI (I : B) (f : X → ℝ) := BoxIntegral.Integrable I P f mu.toBoxAdditive.toSMul
noncomputable abbrev val (J : B) (f : X → ℝ) := BoxIntegral.integral J P f mu.toBoxAdditive.toSMul
noncomputable abbrev err (f : X → ℝ) (J : B) (x : X) := mu.real (J : Set X) * f x - val J f

def seg (a b : ℝ) (h : a < b) : B := ⟨fun _ => a, fun _ => b, fun _ => h⟩
def ballBox (x : X) (r : ℝ) (hr : 0 < r) : B := seg (x 0 - r) (x 0 + r) (by linarith)

lemma seg_le {a b : ℝ} {h : a < b} {I : B} (ha : I.lower 0 ≤ a) (hb : b ≤ I.upper 0) :
    seg a b h ≤ I := by
  rw [Box.le_iff_bounds]
  exact ⟨fun i => by fin_cases i; exact ha, fun i => by fin_cases i; exact hb⟩

lemma seg_mem {x : X} {a b : ℝ} (h : a < b) : x ∈ (seg a b h : Set X) ↔ a < x 0 ∧ x 0 ≤ b := by
  constructor
  · exact fun hx => hx 0
  · intro hx i
    fin_cases i
    exact hx

lemma seg_split {a b c : ℝ} (hab : a < b) (hbc : b < c) {I : B} {f : X → ℝ}
    (h : VI I f) (hI : seg a c (hab.trans hbc) ≤ I) :
    val (seg a c (hab.trans hbc)) f = val (seg a b hab) f + val (seg b c hbc) f := by
  classical
  let A := seg a c (hab.trans hbc)
  let L := seg a b hab
  let R := seg b c hbc
  let π : Prepartition A := {
    boxes := {L, R}
    le_of_mem' := by
      intro J hJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl
      · exact seg_le le_rfl hbc.le
      · exact seg_le hab.le le_rfl
    pairwiseDisjoint := by
      intro J hJ K hK hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hJ hK
      have hd : Disjoint (L : Set X) (R : Set X) := Set.disjoint_left.2 fun x hx hy =>
        (not_lt_of_ge ((seg_mem hab).1 hx).2) ((seg_mem hbc).1 hy).1
      rcases hJ with rfl | rfl <;> rcases hK with rfl | rfl
      · exact (hne rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hne rfl).elim }
  have hπ : π.IsPartition := by
    intro x hx
    have hx' := (seg_mem (hab.trans hbc)).1 hx
    by_cases hxle : x 0 ≤ b
    · exact ⟨L, show L ∈ ({L,R} : Finset B) by simp, (seg_mem hab).2 ⟨hx'.1, hxle⟩⟩
    · exact ⟨R, show R ∈ ({L,R} : Finset B) by simp, (seg_mem hbc).2 ⟨lt_of_not_ge hxle, hx'.2⟩⟩
  have hLR : L ≠ R := fun e => hab.ne (congrArg (fun J : B => J.lower 0) e)
  have he := (h.to_subbox hI).toBoxAdditive.sum_partition_boxes (show (A : WithTop B) ≤ A from le_rfl) hπ
  change (∑ j ∈ ({L,R} : Finset B), val j f) = val A f at he
  simpa [hLR] using he.symm

lemma ballBox_eq {x : X} {r : ℝ} (hr : 0 < r) : (ballBox x r hr).Icc = Metric.closedBall x r := by
  ext y
  rw [Metric.mem_closedBall, dist_pi_le_iff hr.le, Box.Icc_eq_pi]
  simp only [mem_univ_pi, mem_Icc, ballBox, seg, Real.dist_eq, abs_le]
  constructor <;> intro h i <;> rw [Subsingleton.elim i (0 : Fin 1)] <;> have hh := h 0 <;>
    exact ⟨by linarith [hh.1, hh.2], by linarith [hh.1, hh.2]⟩

lemma ballBox_vol {x : X} {r : ℝ} (hr : 0 < r) : mu.real (ballBox x r hr : Set X) = 2 * r := by
  rw [measureReal_def, Box.coe_eq_pi, Real.volume_pi_Ioc_toReal (fun i => (ballBox x r hr).lower_lt_upper i |>.le), Fin.prod_univ_one]
  change x 0 + r - (x 0 - r) = 2 * r
  ring

lemma hs_abs {I : B} {f : X → ℝ} (h : VI I f) {ε : ℝ} (he : 0 < ε)
    {π : TaggedPrepartition I} (hπ : P.MemBaseSet I 0 (h.convergenceR ε 0) π) :
    ∑ j ∈ π.boxes, |err f j (π.tag j)| ≤ 2 * ε := by
  classical
  let p (j : B) := 0 ≤ err f j (π.tag j)
  have H (q : B → Prop) [DecidablePred q] : |∑ j ∈ π.boxes.filter q, err f j (π.tag j)| ≤ ε := by
    have H := h.dist_integralSum_sum_integral_le_of_memBaseSet he (hπ.filter q)
    have hq : (π.filter q).boxes = π.boxes.filter q := by
      ext j
      exact (π.mem_filter).trans Finset.mem_filter.symm
    simpa only [Real.dist_eq, integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul,
      Measure.toBoxAdditive_apply, ← Finset.sum_sub_distrib, hq, TaggedPrepartition.filter_tag] using H
  rw [← Finset.sum_filter_add_sum_filter_not π.boxes p (fun j => |err f j (π.tag j)|)]
  have h₁ : (∑ j ∈ π.boxes.filter p, |err f j (π.tag j)|) = ∑ j ∈ π.boxes.filter p, err f j (π.tag j) :=
    Finset.sum_congr rfl fun j hj => abs_of_nonneg (Finset.mem_filter.1 hj).2
  have h₂ : (∑ j ∈ π.boxes.filter (fun j => ¬ p j), |err f j (π.tag j)|) =
      -(∑ j ∈ π.boxes.filter (fun j => ¬ p j), err f j (π.tag j)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => abs_of_neg (lt_of_not_ge (Finset.mem_filter.1 hj).2)
  rw [h₁, h₂]
  have h₃ := (abs_le.mp (H p)).2
  have h₄ := neg_le_neg (abs_le.mp (H (fun j => ¬ p j))).1
  rw [neg_neg] at h₄
  exact (add_le_add h₃ h₄).trans_eq (by ring)

lemma finite_err_bound {I : B} {f : X → ℝ} (h : VI I f) {ε : ℝ} (he : 0 < ε)
    {ι : Type} (s : Finset ι) (x : ι → X) (J : ι → B) (hJ : ∀ i, J i ≤ I)
    (hd : Pairwise (fun i j => Disjoint (J i).Icc (J j).Icc))
    (hx : ∀ i, x i ∈ (J i).Icc) (hg : ∀ i, (J i).Icc ⊆ Metric.closedBall (x i) (h.convergenceR ε 0 (x i))) :
    (∑ i ∈ s, |err f (J i) (x i)|) ≤ 2 * ε := by
  classical
  have hinj : Function.Injective J := by
    intro i j e
    by_contra hn
    exact Set.disjoint_left.1 (hd hn) (hx i) (e ▸ hx i)
  let e : ι ↪ B := ⟨J, hinj⟩
  let tag (K : B) : X := if hK : ∃ i, J i = K then x (Classical.choose hK) else I.upper
  have htag (i : ι) : tag (J i) = x i := by
    have ex : ∃ a, J a = J i := ⟨i, rfl⟩
    simp only [tag, dif_pos ex, hinj (Classical.choose_spec ex)]
  let π : TaggedPrepartition I := {
    boxes := s.map e
    le_of_mem' := by
      intro K hK
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hK
      exact hJ i
    pairwiseDisjoint := by
      intro K hK L hL hKL
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hK
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hL
      exact (hd (fun h => hKL (congrArg J h))).mono (J i).coe_subset_Icc (J j).coe_subset_Icc
    tag := tag
    tag_mem_Icc := by
      intro K
      by_cases hK : ∃ i, J i = K
      · simp only [tag, dif_pos hK]
        exact Box.Icc.monotone (hJ _) (hx _)
      · simp only [tag, dif_neg hK]
        exact I.coe_subset_Icc I.upper_mem }
  have hπ : P.MemBaseSet I 0 (h.convergenceR ε 0) π := by
    constructor
    · intro K hK
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hK
      change (J i).Icc ⊆ Metric.closedBall (tag (J i)) (h.convergenceR ε 0 (tag (J i)))
      rw [htag]
      exact hg i
    · intro _ K hK
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hK
      change tag (J i) ∈ (J i).Icc
      rw [htag]
      exact hx i
    · simp [P, IntegrationParams.Henstock]
    · simp [P, IntegrationParams.Henstock]
  have H := hs_abs h he hπ
  change (∑ j ∈ s.map e, |err f j (tag j)|) ≤ _ at H
  rw [Finset.sum_map] at H
  change (∑ i ∈ s, |err f (J i) (tag (J i))|) ≤ _ at H
  simpa only [htag] using H

lemma bad_null {I : B} {f : X → ℝ} (h : VI I f) {E : Set X} {δ : ℝ} (hδ : 0 < δ)
    (hE : ∀ (ε : ℝ), 0 < ε → ∀ x ∈ E, ∃ r : ℝ, ∃ hr : 0 < r,
      r ≤ 1 ∧ r ≤ (h.convergenceR ε 0 x).val ∧ ballBox x r hr ≤ I ∧
        δ * r ≤ |err f (ballBox x r hr) x|) : mu E = 0 := by
  classical
  apply le_antisymm _ (zero_le : 0 ≤ mu E)
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  have hη' : 0 < (η : ℝ) := hη
  let ε : ℝ := (η : ℝ) * δ / 20
  have he : 0 < ε := div_pos (mul_pos hη' hδ) (by norm_num)
  choose r hr hr1 hrg hJ hErr using fun x : E => hE ε he x x.property
  obtain ⟨u, _, hd, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (univ : Set E) Subtype.val r 1 (fun a _ => hr1 a) 5 (by norm_num)
  let x (i : u) : X := i.val.val
  let ρ (i : u) : ℝ := r i.val
  let J (i : u) : B := ballBox (x i) (ρ i) (hr i.val)
  have hU : u.Countable := hd.countable_of_nonempty_interior fun i _ =>
    ⟨i.val, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self (hr i))⟩
  let : Countable u := hU.to_subtype
  have hcover : E ⊆ ⋃ i : u, Metric.closedBall (x i) (5 * ρ i) := by
    intro a ha
    obtain ⟨b,hb,hab⟩ := hcov ⟨a,ha⟩ (mem_univ _)
    exact mem_iUnion.2 ⟨⟨b,hb⟩, hab (Metric.mem_closedBall_self (hr ⟨a,ha⟩).le)⟩
  have hJe (i : u) : (J i).Icc = Metric.closedBall (x i) (ρ i) := ballBox_eq (hr i.val)
  refine (measure_mono hcover).trans ((measure_iUnion_le _).trans ?_)
  rw [ENNReal.tsum_eq_iSup_sum, zero_add]
  refine iSup_le fun s => ?_
  have hbd := finite_err_bound h he s x J (fun i => hJ i.val)
    (fun i j hij => by
      change Disjoint (J i).Icc (J j).Icc
      rw [hJe, hJe]
      exact hd i.property j.property (fun hh => hij (Subtype.ext hh)))
    (fun i => by rw [hJe]; exact Metric.mem_closedBall_self (hr i.val).le)
    (fun i => by rw [hJe]; exact Metric.closedBall_subset_closedBall (hrg i.val))
  have hbd' := (Finset.sum_le_sum (fun i (_ : i ∈ s) => hErr i.val)).trans hbd
  change (∑ i ∈ s, δ * ρ i) ≤ 2 * ε at hbd'
  rw [← Finset.mul_sum] at hbd'
  have hfinal : (∑ i ∈ s, 2 * (5 * ρ i)) ≤ (η : ℝ) := by
    simp_rw [show ∀ i : u, 2 * (5 * ρ i) = 10 * ρ i from fun i => by ring, ← Finset.mul_sum]
    apply le_of_mul_le_mul_left _ hδ
    dsimp [ε] at hbd'
    linarith only [hbd']
  have hρ (i : u) : 0 ≤ ρ i := (hr i.val).le
  have hv (i : u) : mu (Metric.closedBall (x i) (5 * ρ i)) = ENNReal.ofReal (2 * (5 * ρ i)) := by
    simpa only [Fintype.card_fin, pow_one] using
      Real.volume_pi_closedBall (x i) (show 0 ≤ 5 * ρ i from mul_nonneg (by norm_num) (hρ i))
  simp_rw [hv]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hρ i)))]
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hfinal

noncomputable def prim (I : B) (f : X → ℝ) (t : ℝ) : ℝ :=
  if h : I.lower 0 < min t (I.upper 0) then val (seg (I.lower 0) (min t (I.upper 0)) h) f else 0

lemma seg_congr_right {a b c : ℝ} {hb : a < b} {hc : a < c} (e : b = c) :
    seg a b hb = seg a c hc := by subst c; rfl

lemma prim_mono {I : B} {f : X → ℝ} (h : VI I f) (hp : ∀ x ∈ I.Icc, 0 ≤ f x) :
    Monotone (prim I f) := by
  intro s t hst
  have hst' := min_le_min_right (I.upper 0) hst
  have hn (J : B) (hJ : J ≤ I) : 0 ≤ val J f :=
    integral_nonneg (fun x hx => hp x (Box.Icc.monotone hJ hx)) mu
  unfold prim
  split_ifs with hs ht ht
  · rcases hst'.eq_or_lt with he | he
    · rw [seg_congr_right he (hc := ht)]
    · rw [seg_split hs he h (seg_le le_rfl (min_le_right _ _))]
      exact le_add_of_nonneg_right (hn _ (seg_le hs.le (min_le_right _ _)))
  · exact (ht (hs.trans_le hst')).elim
  · exact hn _ (seg_le le_rfl (min_le_right _ _))
  · rfl

lemma prim_eq {I : B} {f : X → ℝ} {a : ℝ} (ha : I.lower 0 < a) (ha' : a ≤ I.upper 0) :
    prim I f a = val (seg (I.lower 0) a ha) f := by
  unfold prim
  split_ifs with hh
  · rw [seg_congr_right (min_eq_left ha') (hc := ha)]
  · exact (hh ((min_eq_left ha').symm ▸ ha)).elim

noncomputable def rad (n : ℕ) : ℝ := 1 / (↑n + 1)

lemma vi_meas {I : B} {f : X → ℝ} (h : VI I f) (hp : ∀ x ∈ I.Icc, 0 ≤ f x) :
    AEMeasurable f (mu.restrict (I : Set X)) := by
  let v (n : ℕ) (x : X) := (prim I f (x 0 + rad n) - prim I f (x 0 - rad n)) / (2 * rad n)
  have hv (n : ℕ) : Measurable (v n) := by
    have hm := (prim_mono h hp).measurable
    have hx : Measurable (fun x : X => x 0) := measurable_pi_apply 0
    exact ((hm.comp (hx.add_const _)).sub (hm.comp (hx.sub_const _))).div_const _
  have hr (n : ℕ) : 0 < rad n := by unfold rad; positivity
  have hr1 (n : ℕ) : rad n ≤ 1 := by
    dsimp [rad]
    exact (div_le_iff₀ (by positivity)).2 (by simp)
  have hrt : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let E (k : ℕ) := {x : X | I.lower 0 < x 0 ∧ x 0 < I.upper 0 ∧
    ∀ N : ℕ, ∃ n ≥ N, rad k ≤ dist (v n x) (f x)}
  have hEn (k : ℕ) : mu (E k) = 0 := by
    apply bad_null h (hr k)
    intro ε hε x hx
    obtain ⟨hxL, hxU, hbad⟩ := hx
    have hevent : ∀ᶠ n in atTop, rad n < min (x 0 - I.lower 0)
        (min (I.upper 0 - x 0) (h.convergenceR ε 0 x).val) :=
      hrt.eventually_lt_const (lt_min (sub_pos.mpr hxL) (lt_min (sub_pos.mpr hxU) (h.convergenceR ε 0 x).property))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
    obtain ⟨n,hn,hnk⟩ := hbad N
    have hh := lt_min_iff.mp (hN n hn)
    have hh' := lt_min_iff.mp hh.2
    have h₁ : I.lower 0 < x 0 - rad n := by linarith [hh.1]
    have h₂ : x 0 + rad n ≤ I.upper 0 := by linarith [hh'.1]
    have h₃ : x 0 - rad n < x 0 + rad n := by linarith [hr n]
    refine ⟨rad n, hr n, hr1 n, hh'.2.le, seg_le h₁.le h₂, ?_⟩
    have heq : v n x = val (ballBox x (rad n) (hr n)) f / (2 * rad n) := by
      dsimp only [v]
      rw [prim_eq (h₁.trans h₃) h₂, prim_eq h₁ (h₃.le.trans h₂), seg_split h₁ h₃ h (seg_le le_rfl h₂)]
      rw [add_sub_cancel_left]
      rfl
    let z : ℝ := -(val (ballBox x (rad n) (hr n)) f / (2 * rad n) - f x)
    have hzk : rad k ≤ |z| := by
      rw [heq, Real.dist_eq, ← abs_neg] at hnk
      exact hnk
    have hpos : 0 < 2 * rad n := mul_pos (by norm_num) (hr n)
    have he : z * (2 * rad n) = err f (ballBox x (rad n) (hr n)) x := by
      dsimp only [z, err]
      rw [ballBox_vol (hr n)]
      field_simp [(hr n).ne']
      <;> ring
    calc
      rad k * rad n ≤ rad k * (2 * rad n) := by nlinarith only [mul_pos (hr k) (hr n)]
      _ ≤ |z| * (2 * rad n) := mul_le_mul_of_nonneg_right hzk hpos.le
      _ = |z| * |2 * rad n| := by rw [abs_of_pos hpos]
      _ = _ := by rw [← abs_mul, he]
  have hgood : ∀ᵐ x ∂mu, x ∉ ⋃ k, E k := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using measure_iUnion_null hEn
  have hupper : ∀ᵐ x ∂mu, x ≠ I.upper := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton I.upper : mu {I.upper} = 0)
  apply AEStronglyMeasurable.aemeasurable
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hv n).aestronglyMeasurable)
  filter_upwards [hgood.filter_mono ae_restrict_le, hupper.filter_mono ae_restrict_le,
    ae_restrict_mem (μ := mu) I.measurableSet_coe] with x hx hxu hxI
  have hl : I.lower 0 < x 0 := (hxI 0).1
  have hu : x 0 < I.upper 0 := lt_of_le_of_ne (hxI 0).2 (fun hh => hxu (funext fun i => by rw [Subsingleton.elim i 0]; exact hh))
  refine Metric.tendsto_atTop.2 fun δ hδ => ?_
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hrt.eventually_lt_const hδ)
  have hn : ¬ ∀ N : ℕ, ∃ n ≥ N, rad k ≤ dist (v n x) (f x) :=
    fun hb => hx (mem_iUnion.2 ⟨k,hl,hu,hb⟩)
  push Not at hn
  obtain ⟨N,hN⟩ := hn
  exact ⟨N, fun n hn => (hN n hn).trans (hk k le_rfl)⟩

lemma positive_vi {I : B} {f : X → ℝ} (h : VI I f) (hp : ∀ x ∈ I.Icc, 0 ≤ f x) :
    IntegrableOn f (I : Set X) mu := by
  have hm := vi_meas h hp
  let μ := mu.restrict (I : Set X)
  have : IsFiniteMeasure μ := ⟨by
    rw [show μ univ = mu (I : Set X) from Measure.restrict_apply_univ _]
    exact lt_of_le_of_lt (measure_mono I.coe_subset_Icc) I.isCompact_Icc.measure_lt_top⟩
  have hp' : ∀ᵐ x ∂μ, 0 ≤ f x := (ae_restrict_mem I.measurableSet_coe).mono fun x hx => hp x (I.coe_subset_Icc hx)
  let u (n : ℕ) (x : X) := min (f x) (n : ℝ)
  have hu (n : ℕ) : MeasureTheory.Integrable (u n) μ := by
    refine (MeasureTheory.integrable_const (n : ℝ)).mono (hm.min aemeasurable_const).aestronglyMeasurable ?_
    filter_upwards [hp'] with x hx
    change ‖u n x‖ ≤ ‖(n : ℝ)‖
    rw [Real.norm_of_nonneg (show 0 ≤ u n x from le_min hx (Nat.cast_nonneg _)), Real.norm_natCast]
    exact min_le_right _ _
  have hle (n : ℕ) : (∫ x, u n x ∂μ) ≤ val I f := by
    have hU : IntegrableOn (u n) (I : Set X) mu := hu n
    have hb := hU.hasBoxIntegral P rfl
    refine le_of_tendsto_of_tendsto' hb.tendsto h.hasIntegral.tendsto fun π => ?_
    simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul, Measure.toBoxAdditive_apply]
    exact Finset.sum_le_sum (fun J _ => mul_le_mul_of_nonneg_left (min_le_left _ _) measureReal_nonneg)
  have hbnd (n : ℕ) : (∫⁻ x, ENNReal.ofReal (u n x) ∂μ) ≤ ENNReal.ofReal (val I f) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hu n) (hp'.mono fun x hx => le_min hx (Nat.cast_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have he : (fun x => ‖f x‖ₑ) =ᵐ[μ] fun x => ⨆ n : ℕ, ENNReal.ofReal (u n x) := hp'.mono fun x hx => by
    obtain ⟨n,hn⟩ := exists_nat_ge (f x)
    change ‖f x‖ₑ = ⨆ n : ℕ, ENNReal.ofReal (u n x)
    rw [Real.enorm_eq_ofReal hx]
    exact le_antisymm (le_iSup_of_le n (by simp [u, min_eq_left hn]))
      (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  rw [lintegral_congr_ae he, lintegral_iSup' (fun n => (hu n).aemeasurable.ennreal_ofReal)]
  · exact (iSup_le hbnd).trans_lt ENNReal.ofReal_lt_top
  · exact Eventually.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij))

lemma vi_congr {I : B} {f g : X → ℝ} (h : VI I f) (he : EqOn f g I.Icc) : VI I g := by
  refine ⟨val I f, h.hasIntegral.tendsto.congr (fun π => ?_)⟩
  exact integralSum_congr he (fun _ _ => rfl)

lemma hk_upper (I : B) (S : Set (I.Icc → ℝ)) (hc : S.Countable) (hn : S.Nonempty)
    (hi : ∀ g ∈ S, HKIntegrable I g) (f : I.Icc → ℝ) (hf : f ∈ upperBounds S)
    (hfi : HKIntegrable I f) : ∃ g, HKIntegrable I g ∧ IsLUB S g := by
  classical
  let : Countable S := hc.to_subtype
  let : Nonempty S := hn.to_subtype
  obtain ⟨F, hF, hFI⟩ := hfi
  have hExt (a : S) : ∃ D : X → ℝ, (∀ x : I.Icc, D x = f x - a.val x) ∧
      (∀ x, 0 ≤ D x) ∧ IntegrableOn D (I : Set X) mu := by
    obtain ⟨A, hA, hAI⟩ := hi a.val a.property
    let D : X → ℝ := fun x => max 0 (F x - A x)
    have he (x : X) (hx : x ∈ I.Icc) : F x - A x = f ⟨x,hx⟩ - a.val ⟨x,hx⟩ :=
      congrArg₂ (· - ·) (hF ⟨x,hx⟩) (hA ⟨x,hx⟩)
    have he' (x : X) (hx : x ∈ I.Icc) : D x = F x - A x := by
      exact max_eq_right (by rw [he x hx]; exact sub_nonneg.mpr (hf a.property ⟨x,hx⟩))
    exact ⟨D, fun x => (he' x x.property).trans (he x x.property), fun x => le_max_left _ _,
      positive_vi (vi_congr (hFI.sub hAI) (fun x hx => (he' x hx).symm)) (fun x _ => le_max_left _ _)⟩
  choose D hD hDp hDi using hExt
  let d : X → ℝ := fun x => ⨅ a : S, D a x
  have hd0 (x : X) : 0 ≤ d x := le_ciInf (fun a => hDp a x)
  have hdle (x : X) (a : S) : d x ≤ D a x := ciInf_le ⟨0, by rintro _ ⟨i,rfl⟩; exact hDp i x⟩ a
  have hdm : AEStronglyMeasurable d (mu.restrict (I : Set X)) := by
    exact (AEMeasurable.iInf (fun a => (hDi a).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  let a₀ : S := Classical.choice inferInstance
  have hdI : IntegrableOn d (I : Set X) mu :=
    MeasureTheory.Integrable.mono (hDi a₀) hdm (Eventually.of_forall fun x => by
      simpa [Real.norm_of_nonneg (hd0 x), Real.norm_of_nonneg (hDp a₀ x)] using hdle x a₀)
  have hdVI : VI I d := (hdI.hasBoxIntegral P rfl).integrable
  refine ⟨fun x => f x - d x, ⟨F - d, fun x => congrArg (· - d x) (hF x), hFI.sub hdVI⟩, ?_, ?_⟩
  · intro a ha x
    have h := hdle x ⟨a,ha⟩
    rw [hD ⟨a,ha⟩ x] at h
    dsimp
    linarith
  · intro g hg x
    dsimp
    have h : f x - g x ≤ d x := le_ciInf fun a => by
      rw [hD a x]
      exact sub_le_sub_left (hg a.property x) _
    linarith

end OMA.S_mo_405454

open OMA.S_mo_405454 in
theorem OMA.solution : type_of% @OMA.S_mo_405454.main := by
  intro I S hc hn hi
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, hfi⟩
    exact hk_upper I S hc hn hi f hf hfi
  · let T := (fun g : I.Icc → ℝ => -g) '' S
    have hneg {g : I.Icc → ℝ} (h : HKIntegrable I g) : HKIntegrable I (-g) := by
      obtain ⟨G,hG,hGI⟩ := h
      exact ⟨-G, fun x => congrArg Neg.neg (hG x), hGI.neg⟩
    rintro ⟨f,hf,hfi⟩
    obtain ⟨g,hgi,hg⟩ := hk_upper I T (hc.image _) (hn.image _) (by
      rintro _ ⟨a,ha,rfl⟩
      exact hneg (hi a ha)) (-f) (by
      rintro _ ⟨a,ha,rfl⟩ x
      exact neg_le_neg (hf ha x)) (hneg hfi)
    refine ⟨-g, hneg hgi, ?_, ?_⟩
    · intro a ha x
      have hh := hg.1 (mem_image_of_mem _ ha) x
      change -a x ≤ g x at hh
      change -g x ≤ a x
      linarith
    · intro a ha x
      have hh := hg.2 (show -a ∈ upperBounds T from by
        rintro _ ⟨b,hb,rfl⟩ y
        exact neg_le_neg (ha hb y)) x
      change g x ≤ -a x at hh
      change a x ≤ -g x
      linarith
