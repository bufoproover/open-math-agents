import OMAStatements.S_mo_325496

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators
namespace OMA.S_mo_325496

abbrev Edge := ArrayIndex (2 : ℕ+)
def e2 (i j : ℕ) (h : i ≠ j) : Edge := ⟨{i,j}, by simp [Set.powersetCard, h]⟩

theorem edge_cases (e : Edge) : ∃ i j, ∃ h : i ≠ j, e = e2 i j h := by
  obtain ⟨i,j,h,he⟩ := Finset.card_eq_two.mp (show e.val.card = 2 from e.property)
  exact ⟨i,j,h,Subtype.ext he⟩

noncomputable def iid (ι : Type*) {A : Type*} [MeasurableSpace A] (μ : Measure A) :
    Measure (ι → A) := Measure.infinitePi fun _ => μ

instance {ι A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iid ι μ) := by unfold iid; infer_instance

theorem iid_ind {ι A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] :
    iIndepFun (fun i (x : ι → A) => x i) (iid ι μ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
  simp only [iid, Measure.infinitePi_map_eval]
  exact Measure.map_id

theorem iid_proj {ι κ A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (f : κ → ι) (hf : Function.Injective f) :
    MeasurePreserving (fun (x : ι → A) i => x (f i)) (iid ι μ) (iid κ μ) := by
  have hm (i : ι) : Measurable (fun (x : ι → A) => x i) := measurable_pi_apply i
  refine ⟨measurable_pi_lambda _ (fun i => hm (f i)), ?_⟩
  rw [((iid_ind μ).precomp hf).map_fun_eq_infinitePi_map (fun i => hm (f i))]
  simp [iid, Measure.infinitePi_map_eval]

theorem iid_pair {ι A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {i j : ι} (h : i ≠ j) :
    MeasurePreserving (fun x : ι → A => (x i, x j)) (iid ι μ) (μ.prod μ) := by
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  rw [((iid_ind μ).indepFun h).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable]
  simp [iid, Measure.infinitePi_map_eval]

theorem int_mp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (h : MeasurePreserving f μ ν)
    {g : B → ℝ} (hg : Measurable g) : (∫ a, g (f a) ∂μ) = ∫ b, g b ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

noncomputable def coin : Measure ℝ := (1/2 : ℝ≥0∞) • Measure.dirac 0 + (1/2 : ℝ≥0∞) • Measure.dirac 1

instance : IsProbabilityMeasure coin := ⟨by
  simp [coin]
  rw [← two_mul, ENNReal.mul_inv_cancel] <;> norm_num⟩

noncomputable def vert : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure vert := ⟨by simp [vert, Real.volume_Icc]⟩

theorem vert_inj : ∀ᵐ a ∂iid ℕ vert, Function.Injective a := by
  change ∀ᵐ a ∂iid ℕ vert, ∀ i j : ℕ, a i = a j → i = j
  simp only [ae_all_iff]
  intro i j
  by_cases h : i = j
  · simp [h]
  have he : ∀ᵐ p ∂vert.prod vert, (p : ℝ × ℝ).1 ≠ p.2 := by
    rw [ae_iff]
    have hm : MeasurableSet {p : ℝ × ℝ | ¬p.1 ≠ p.2} := by
      simpa only [not_not] using measurableSet_eq_fun (β := ℝ) measurable_fst measurable_snd
    rw [Measure.prod_apply hm]
    simp [vert]
  filter_upwards [(iid_pair vert h).quasiMeasurePreserving.ae he] with a ha using fun hh => (ha hh).elim

noncomputable def ratEnum : ℕ → ℚ := fun i => (Encodable.decode (α := ℚ) i).getD 0

theorem ratEnum_surj : Function.Surjective ratEnum := by
  intro q
  exact ⟨Encodable.encode q, by simp [ratEnum, Encodable.encodek]⟩

abbrev Color (n : ℕ+) := Fin (n : ℕ) → Bool

noncomputable def color (n : ℕ+) (x : ℝ) : Color n := fun j => decide (x < (ratEnum j : ℝ))

theorem measurable_color (n : ℕ+) : Measurable (color n) := by
  apply measurable_pi_lambda
  intro j
  change Measurable (fun x : ℝ => if x < (ratEnum j : ℝ) then true else false)
  exact measurable_const.ite measurableSet_Iio measurable_const

theorem color_sep {x y : ℝ} (h : x ≠ y) : ∀ᶠ n : ℕ+ in atTop, color n x ≠ color n y := by
  wlog hxy : x < y generalizing x y
  · exact (this h.symm (lt_of_le_of_ne (le_of_not_gt hxy) h.symm)).mono fun _ hn => Ne.symm hn
  obtain ⟨q,hx,hy⟩ := exists_rat_btwn hxy
  obtain ⟨j,rfl⟩ := ratEnum_surj q
  let m : ℕ+ := ⟨j+1, Nat.succ_pos _⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  let i : Fin (n : ℕ) := ⟨j, (Nat.lt_succ_self _).trans_le (show j+1 ≤ (n : ℕ) from hn)⟩
  intro he
  have hi := congrFun he i
  change decide (x < (ratEnum j : ℝ)) = decide (y < (ratEnum j : ℝ)) at hi
  simp [hx, not_lt_of_ge hy.le] at hi

abbrev Table (n : ℕ+) := Finset (Color n)
abbrev Samples (n : ℕ+) := (ℕ → ℝ) × (Table n → ℝ)

noncomputable def Qn (n : ℕ+) : Measure (Samples n) := (iid ℕ vert).prod (iid (Table n) coin)

instance (n : ℕ+) : IsProbabilityMeasure (Qn n) := by unfold Qn; infer_instance

noncomputable def ind (n : ℕ+) (a : ℕ → ℝ) (e : Edge) : Table n :=
  e.val.image (fun i => color n (a i))

noncomputable def xn (n : ℕ+) (w : Samples n) (e : Edge) : ℝ := w.2 (ind n w.1 e)

theorem meas_xn (n : ℕ+) : Measurable (xn n) := by
  classical
  apply measurable_pi_lambda
  intro e
  obtain ⟨i,j,h,rfl⟩ := edge_cases e
  let g : Samples n → Color n × Color n := fun w => (color n (w.1 i),color n (w.1 j))
  have hg : Measurable g := ((measurable_color n).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    ((measurable_color n).comp ((measurable_pi_apply j).comp measurable_fst))
  let : MeasurableSpace (Table n) := ⊤
  have hi : Measurable (fun w : Samples n => ind n w.1 (e2 i j h)) := by
    have hm : Measurable (fun c : Color n × Color n => ({c.1,c.2} : Table n)) := measurable_of_finite _
    simpa [g, Function.comp_def, ind, e2] using hm.comp hg
  intro s hs
  have heq : (fun w => xn n w (e2 i j h)) ⁻¹' s =
      ⋃ t : Table n, ((fun w : Samples n => ind n w.1 (e2 i j h)) ⁻¹' {t}) ∩
          ((fun w : Samples n => w.2 t) ⁻¹' s) := by
    ext w
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, xn]
    constructor
    · exact fun hw => ⟨_,rfl,hw⟩
    · rintro ⟨t,ht,hw⟩
      rwa [ht]
  rw [heq]
  exact MeasurableSet.iUnion fun t => (hi (measurableSet_singleton t)).inter
    (((measurable_pi_apply t).comp measurable_snd) hs)

abbrev permEdge (σ : Equiv.Perm ℕ) : Edge → Edge := Set.powersetCard.map 2 σ.toEmbedding

theorem permEdge_inj (σ : Equiv.Perm ℕ) : Function.Injective (permEdge σ) := by
  intro a b h
  apply Subtype.ext
  exact Finset.map_injective σ.toEmbedding (congrArg Subtype.val h)

theorem exch_x : Exchangeable (iid Edge coin) id := by
  intro σ _
  have hp := iid_proj coin (permEdge σ) (permEdge_inj σ)
  exact ⟨hp.measurable.aemeasurable, measurable_id.aemeasurable, hp.map_eq.trans Measure.map_id.symm⟩

theorem exch_xn (n : ℕ+) : Exchangeable (Qn n) (xn n) := by
  intro σ _
  have hp := (iid_proj vert σ σ.injective).prod (MeasurePreserving.id (iid (Table n) coin))
  have he : (fun w e => xn n w (permEdge σ e)) = xn n ∘ Prod.map (fun a i => a (σ i)) id := by
    funext w e
    unfold xn ind
    change w.2 ((Finset.map σ.toEmbedding e.val).image _) = w.2 (e.val.image _)
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  change IdentDistrib (fun w e => xn n w (permEdge σ e)) (xn n) (Qn n) (Qn n)
  rw [he]
  refine ⟨((meas_xn n).comp hp.measurable).aemeasurable, (meas_xn n).aemeasurable, ?_⟩
  unfold Qn
  rw [← Measure.map_map (meas_xn n) hp.measurable, hp.map_eq]

theorem eventually_index_inj (s : Finset Edge) (a : ℕ → ℝ) (ha : Function.Injective a) :
    ∀ᶠ n in atTop, Function.Injective (fun e : s => ind n a e.val) := by
  classical
  let v : Finset ℕ := s.biUnion (fun e => e.val)
  have h (i j : v) : ∀ᶠ n : ℕ+ in atTop,
      color n (a i.val) = color n (a j.val) → i = j := by
    by_cases hij : i = j
    · simp [hij]
    have h' : a i.val ≠ a j.val := fun h => hij (Subtype.ext (ha h))
    exact (color_sep h').mono fun _ hn hh => False.elim (hn hh)
  have hh : ∀ᶠ n : ℕ+ in atTop, ∀ i j : v, color n (a i.val) = color n (a j.val) → i = j := by
    simpa only [eventually_all] using h
  filter_upwards [hh] with n hn
  intro e f hef
  apply Subtype.ext
  apply Subtype.ext
  have hmem (g : s) {i : ℕ} (hi : i ∈ g.val.val) : i ∈ v := Finset.mem_biUnion.mpr ⟨g.val,g.property,hi⟩
  have hle (g l : s) (heq : ind n a g.val = ind n a l.val) : g.val.val ⊆ l.val.val := by
    intro i hi
    have hm : color n (a i) ∈ ind n a g.val := Finset.mem_image_of_mem _ hi
    rw [heq] at hm
    obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp hm
    have hh' : j = i := congrArg Subtype.val (hn ⟨j,hmem l hj⟩ ⟨i,hmem g hi⟩ hij)
    rwa [← hh']
  exact Finset.Subset.antisymm (hle e f hef) (hle f e hef.symm)

set_option maxHeartbeats 400000 in
theorem fdd (s : Finset Edge) : TendstoInDistribution
    (fun n w => Set.domRestrict (s : Set Edge) (xn n w)) atTop
    (fun a => Set.domRestrict (s : Set Edge) a) Qn (iid Edge coin) := by
  let r : (Edge → ℝ) → (s → ℝ) := fun a e => a e.val
  have hr : Measurable r := measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  have hnr (n : ℕ+) : Measurable (r ∘ xn n) := hr.comp (meas_xn n)
  change TendstoInDistribution (fun n => r ∘ xn n) atTop r Qn (iid Edge coin)
  refine ⟨fun n => (hnr n).aemeasurable, hr.aemeasurable, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [ProbabilityMeasure.coe_mk, integral_map (hnr _).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map hr.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  let F (n : ℕ+) (a : ℕ → ℝ) : ℝ := ∫ b, f (r (xn n (a,b))) ∂iid (Table n) coin
  let c : ℝ := ∫ b : (s → ℝ), f b ∂iid s coin
  have hF (n : ℕ+) : AEStronglyMeasurable (F n) (iid ℕ vert) :=
    (f.continuous.measurable.comp (hnr n)).aestronglyMeasurable.integral_prod_right'
  have hb (n : ℕ+) (a : ℕ → ℝ) : ‖F n a‖ ≤ ‖f‖ := by
    simpa [F] using (norm_integral_le_of_norm_le_const (μ := iid (Table n) coin)
      (Eventually.of_forall fun b => f.norm_coe_le_norm (r (xn n (a,b)))))
  have hlim : ∀ᵐ a ∂iid ℕ vert, Tendsto (fun n => F n a) atTop (𝓝 c) := by
    filter_upwards [vert_inj] with a ha
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_index_inj s a ha] with n hn
    have hp := iid_proj coin (fun e : s => ind n a e.val) hn
    exact ((int_mp hp f.continuous.measurable) : F n a = c).symm
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := iid ℕ vert)
    (f := fun _ => c) (fun _ => ‖f‖) (Eventually.of_forall hF)
    (Eventually.of_forall fun n => Eventually.of_forall (hb n)) (integrable_const _) hlim
  have he (n : ℕ+) : (∫ w, f ((r ∘ xn n) w) ∂Qn n) = ∫ a, F n a ∂iid ℕ vert := by
    apply integral_prod
    apply Integrable.of_bound (f.continuous.measurable.comp (hnr n)).aestronglyMeasurable ‖f‖
    exact Eventually.of_forall fun w => f.norm_coe_le_norm _
  have hc : (∫ a, f (r a) ∂iid Edge coin) = c :=
    int_mp (iid_proj coin (fun e : s => e.val) Subtype.val_injective) f.continuous.measurable
  simp only [he, hc]
  simpa using hd

noncomputable def gap (a b : ℝ) : ℝ := min |a-b| 1

theorem gap_cont : Continuous (fun p : ℝ × ℝ => gap p.1 p.2) :=
  (continuous_fst.sub continuous_snd).abs.min continuous_const

theorem meas_gap {Ω : Type*} [MeasurableSpace Ω] {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun x => gap (a x) (b x)) :=
  gap_cont.measurable.comp (ha.prodMk hb)

theorem gap_bounds (a b : ℝ) : 0 ≤ gap a b ∧ gap a b ≤ 1 :=
  ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩

theorem gap_sym (a b : ℝ) : gap a b = gap b a := by simp only [gap, abs_sub_comm a b]

theorem gap_tri (a b c : ℝ) : gap a c ≤ gap a b + gap c b := by
  have h1 := gap_bounds a b
  have h2 := gap_bounds c b
  unfold gap at *
  rcases le_total |a-b| 1 with h | h
  · rcases le_total |c-b| 1 with h' | h'
    · rw [min_eq_left h, min_eq_left h']
      apply (min_le_left _ _).trans
      calc
        |a - c| = |(a - b) + (-(c - b))| := by congr 1; ring
        _ ≤ _ := by simpa only [abs_neg] using abs_add_le (a-b) (-(c-b))
    · rw [min_eq_right h']
      linarith [min_le_right |a-c| (1 : ℝ)]
  · rw [min_eq_right h]
    linarith [min_le_right |a-c| (1 : ℝ)]

theorem coin_mean (f : ℝ → ℝ) : (∫ x, f x ∂coin) = (f 0 + f 1) / 2 := by
  have hi (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  rw [coin, integral_add_measure ((hi 0).smul_measure (by norm_num)) ((hi 1).smul_measure (by norm_num))]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  norm_num
  ring

theorem gap_norm (a b : ℝ) : ‖gap a b‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (gap_bounds a b).1]
  exact (gap_bounds a b).2

theorem pair_mean : (∫ p : ℝ × ℝ, gap p.1 p.2 ∂coin.prod coin) = 1/2 := by
  have hi : Integrable (fun p : ℝ × ℝ => gap p.1 p.2) (coin.prod coin) :=
    Integrable.of_bound gap_cont.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun p => gap_norm p.1 p.2)
  rw [integral_prod _ hi]
  simp_rw [coin_mean]
  norm_num [gap]

abbrev grid {m : ℕ} (i : Fin m) (j : ℕ) : Edge := e2 i (m+j) (by omega)

theorem grid_inj {m : ℕ} {i i' : Fin m} {j j' : ℕ} (h : grid i j = grid i' j') : i = i' ∧ j = j' := by
  have he : ({(i : ℕ), m+j} : Finset ℕ) = {(i' : ℕ), m+j'} := congrArg Subtype.val h
  have hl : (i : ℕ) ∈ ({(i' : ℕ), m+j'} : Finset ℕ) := by rw [← he]; simp
  have hr : m+j ∈ ({(i' : ℕ), m+j'} : Finset ℕ) := by rw [← he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hr
  exact ⟨Fin.ext (by omega), by omega⟩

noncomputable def avg (l : ℕ) (f : ℕ → ℝ) : ℝ := (l : ℝ)⁻¹ * ∑ j ∈ Finset.range l, f j

theorem avg_nonneg {f : ℕ → ℝ} (h : ∀ j, 0 ≤ f j) (l : ℕ) : 0 ≤ avg l f := by
  unfold avg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => h j)

theorem avg_le {f g : ℕ → ℝ} (h : ∀ j, f j ≤ g j) (l : ℕ) : avg l f ≤ avg l g := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j) (by positivity)

theorem avg_add (l : ℕ) (f g : ℕ → ℝ) : avg l (fun j => f j + g j) = avg l f + avg l g := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

theorem row_limit {m : ℕ} {i i' : Fin m} (h : i ≠ i') :
    ∀ᵐ a ∂iid Edge coin, Tendsto (fun l => avg l (fun j => gap (a (grid i j)) (a (grid i' j))))
      atTop (𝓝 (1/2 : ℝ)) := by
  let Z (j : ℕ) (a : Edge → ℝ) := gap (a (grid i j)) (a (grid i' j))
  have hg (j : ℕ) : grid i j ≠ grid i' j := fun e => h (grid_inj e).1
  have hz (j : ℕ) : Measurable (Z j) := meas_gap (measurable_pi_apply (grid i j)) (measurable_pi_apply (grid i' j))
  have hi : Integrable (Z 0) (iid Edge coin) := Integrable.of_bound (hz 0).aestronglyMeasurable 1
    (Eventually.of_forall fun a => gap_norm (a (grid i 0)) (a (grid i' 0)))
  have hident (j : ℕ) : IdentDistrib (Z j) (Z 0) (iid Edge coin) (iid Edge coin) := by
    refine ⟨(hz j).aemeasurable, (hz 0).aemeasurable, ?_⟩
    change Measure.map ((fun p : ℝ × ℝ => gap p.1 p.2) ∘ (fun a : Edge → ℝ => (a (grid i j), a (grid i' j)))) _ =
      Measure.map ((fun p : ℝ × ℝ => gap p.1 p.2) ∘ (fun a : Edge → ℝ => (a (grid i 0), a (grid i' 0)))) _
    rw [← Measure.map_map gap_cont.measurable (iid_pair coin (hg j)).measurable,
      ← Measure.map_map gap_cont.measurable (iid_pair coin (hg 0)).measurable,
      (iid_pair coin (hg j)).map_eq, (iid_pair coin (hg 0)).map_eq]
  have hind : Pairwise (fun j k => IndepFun (Z j) (Z k) (iid Edge coin)) := by
    intro j k hjk
    have hd (r t : Fin m) : grid r j ≠ grid t k := fun e => hjk (grid_inj e).2
    exact ((iid_ind coin).indepFun_prodMk_prodMk (fun a => measurable_pi_apply a)
      (grid i j) (grid i' j) (grid i k) (grid i' k) (hd _ _) (hd _ _) (hd _ _) (hd _ _)).comp
      gap_cont.measurable gap_cont.measurable
  have hmean : (∫ a, Z 0 a ∂iid Edge coin) = 1/2 :=
    (int_mp (iid_pair coin (hg 0)) gap_cont.measurable).trans pair_mean
  have hh := strong_law_ae_of_measurable Z hi (hz 0).stronglyMeasurable hind hident
  rw [hmean] at hh
  simpa only [Z, avg, smul_eq_mul] using hh

theorem rows_far {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Edge → ℝ}
    (hY : IdentDistrib Y id P (iid Edge coin)) (m : ℕ) :
    ∀ᵐ a ∂P, ∀ᶠ l : ℕ in atTop, ∀ i i' : Fin m, i ≠ i' →
      (1/3 : ℝ) < avg l (fun j => gap (Y a (grid i j)) (Y a (grid i' j))) := by
  have hf (i i' : Fin m) : ∀ᵐ a ∂P, ∀ᶠ l : ℕ in atTop, i ≠ i' →
      (1/3 : ℝ) < avg l (fun j => gap (Y a (grid i j)) (Y a (grid i' j))) := by
    apply hY.symm.ae_snd (p := fun a => ∀ᶠ l : ℕ in atTop, i ≠ i' →
      (1/3 : ℝ) < avg l (fun j => gap (a (grid i j)) (a (grid i' j))))
    · simp only [eventually_atTop]
      apply Measurable.setOf
      apply Measurable.exists
      intro N
      apply Measurable.forall
      intro l
      apply measurable_const.imp
      apply measurable_const.imp
      apply measurable_const.lt
      unfold avg
      exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        meas_gap (measurable_pi_apply (grid i j)) (measurable_pi_apply (grid i' j)))
    · by_cases h : i = i'
      · simp [h]
      filter_upwards [row_limit h] with a ha
      exact (ha.eventually (eventually_gt_nhds (by norm_num : (1/3 : ℝ) < 1/2))).mono fun _ hc _ => hc
  filter_upwards [(ae_all_iff.mpr (fun i => ae_all_iff.mpr (hf i)))] with a ha
  simpa only [eventually_all] using ha

abbrev base : Edge := e2 0 1 (by omega)

theorem edge_perm (e : Edge) : ∃ σ : Equiv.Perm ℕ, {i : ℕ | σ i ≠ i}.Finite ∧ permEdge σ e = base := by
  obtain ⟨i,j,h,rfl⟩ := edge_cases e
  let τ := Equiv.swap i 0
  have ht : τ i = 0 := Equiv.swap_apply_left _ _
  have hj : τ j ≠ 0 := fun he => h (τ.injective (ht.trans he.symm))
  let σ := τ.trans (Equiv.swap (τ j) 1)
  refine ⟨σ, (Set.toFinite ({i,0,τ j,1} : Set ℕ)).subset ?_, ?_⟩
  · intro k hk
    by_contra hn
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
    have ht' : τ k = k := Equiv.swap_apply_of_ne_of_ne hn.1 hn.2.1
    have hs : σ k = k := by
      change Equiv.swap (τ j) 1 (τ k) = k
      rw [ht', Equiv.swap_apply_of_ne_of_ne hn.2.2.1 hn.2.2.2]
    exact hk hs
  · apply Subtype.ext
    have hi' : σ i = 0 := by
      change Equiv.swap (τ j) 1 (τ i) = 0
      rw [ht, Equiv.swap_apply_of_ne_of_ne hj.symm (by omega)]
    have hj' : σ j = 1 := Equiv.swap_apply_left _ _
    change Finset.map σ.toEmbedding {i,j} = {0,1}
    simp [hi', hj']

theorem sum_lower {C : Type*} [Fintype C] {m : ℕ} (hm : m = 2 * Fintype.card C)
    (c : Fin m → C) (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i i', i ≠ i' → c i = c i' → (1/3 : ℝ) < r i + r i') :
    (Fintype.card C : ℝ) / 6 ≤ ∑ i, r i := by
  classical
  let g := Finset.univ.filter (fun i : Fin m => r i < 1/6)
  let b := Finset.univ.filter (fun i : Fin m => ¬r i < 1/6)
  have hi : Function.Injective (fun i : g => c i.val) := by
    intro i j hij
    by_contra hn
    have hne : i.val ≠ j.val := fun he => hn (Subtype.ext he)
    have hi' := (Finset.mem_filter.mp i.property).2
    have hj' := (Finset.mem_filter.mp j.property).2
    linarith [h i.val j.val hne hij]
  have hg := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe] at hg
  have hb : Fintype.card C ≤ b.card := by
    have hs : g.card + b.card = m := by
      simpa [g,b] using (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun i => r i < 1/6))
    omega
  calc
    (Fintype.card C : ℝ) / 6 ≤ (b.card : ℝ) / 6 := by gcongr
    _ = ∑ i ∈ b, (1/6 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ i ∈ b, r i := Finset.sum_le_sum fun i hi' => le_of_not_gt (Finset.mem_filter.mp hi').2
    _ ≤ ∑ i, r i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hr i)

abbrev StepRows (C : Type*) (m : ℕ) (a : Edge → ℝ) : Prop :=
  ∃ c : Fin m → C, ∀ i i' : Fin m, c i = c i' → ∀ j, a (grid i j) = a (grid i' j)

theorem stepRows_meas (C : Type*) [Fintype C] (m : ℕ) :
    MeasurableSet {a : Edge → ℝ | StepRows C m a} := by
  apply Measurable.setOf
  apply Measurable.exists
  intro c
  apply Measurable.forall
  intro i
  apply Measurable.forall
  intro i'
  by_cases h : c i = c i'
  · simp only [h, true_implies]
    exact Measurable.forall fun j => (measurable_pi_apply (grid i j)).eq (measurable_pi_apply (grid i' j))
  · simp [h]

theorem xn_step (n : ℕ+) (m : ℕ) (a : Samples n) : StepRows (Color n) m (xn n a) := by
  refine ⟨fun i => color n (a.1 i), ?_⟩
  intro i i' he j
  simp only [xn, ind, grid, e2, Finset.image_insert, Finset.image_singleton, he]

set_option maxHeartbeats 400000 in
theorem coupling_lower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A Y : Ω → Edge → ℝ) (hA : Measurable A) (hY : Measurable Y)
    (hEx : Exchangeable P (fun a e => (A a e, Y a e)))
    (C : Type*) [Fintype C] [Nonempty C]
    (hS : ∀ᵐ a ∂P, StepRows C (2 * Fintype.card C) (A a))
    (hF : ∀ᵐ a ∂P, ∀ᶠ l : ℕ in atTop, ∀ i i' : Fin (2 * Fintype.card C), i ≠ i' →
      (1/3 : ℝ) < avg l (fun j => gap (Y a (grid i j)) (Y a (grid i' j)))) :
    (1/12 : ℝ) ≤ ∫ a, gap (A a base) (Y a base) ∂P := by
  let m := 2 * Fintype.card C
  let f (e : Edge) (a : Ω) := gap (A a e) (Y a e)
  let p := ∫ a, f base a ∂P
  have hf (e : Edge) : Measurable (f e) := meas_gap (hA.eval (a := e)) (hY.eval (a := e))
  have hfi (e : Edge) : Integrable (f e) P := Integrable.of_bound (hf e).aestronglyMeasurable 1
    (Eventually.of_forall fun a => gap_norm (A a e) (Y a e))
  have hp (e : Edge) : (∫ a, f e a ∂P) = p := by
    obtain ⟨σ,hs,he⟩ := edge_perm e
    have hm : Measurable (fun b : Edge → ℝ × ℝ => gap (b e).1 (b e).2) :=
      gap_cont.measurable.comp (measurable_pi_apply e)
    have heq := ((hEx σ hs).comp hm).integral_eq
    exact (show (∫ a, f (permEdge σ e) a ∂P) = ∫ a, f e a ∂P from heq).symm.trans
      (by rw [he])
  let R (l : ℕ) (i : Fin m) (a : Ω) := avg l (fun j => f (grid i j) a)
  let S (l : ℕ) (a : Ω) := ∑ i, R l i a
  have hRn (l : ℕ) (i : Fin m) (a : Ω) : 0 ≤ R l i a := avg_nonneg (fun j => (gap_bounds _ _).1) l
  have hRi (l : ℕ) (i : Fin m) : Integrable (R l i) P := by
    exact (integrable_finsetSum _ fun j _ => hfi (grid i j)).const_mul _
  have hSi (l : ℕ) : Integrable (S l) P := integrable_finsetSum _ fun i _ => hRi l i
  have hInt (l : ℕ) (hl : 0 < l) : (∫ a, S l a ∂P) = (m : ℝ) * p := by
    have hRint (i : Fin m) : (∫ a, R l i a ∂P) = p := by
      simp only [R, avg, integral_const_mul, integral_finsetSum _ (fun j _ => hfi (grid i j)), hp,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
      rw [← mul_assoc, inv_mul_cancel₀ hl', one_mul]
    simp only [S, integral_finsetSum _ (fun i _ => hRi l i), hRint, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let d : ℝ := (Fintype.card C : ℝ) / 6
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hLow : ∀ᵐ a ∂P, ∀ᶠ l : ℕ in atTop, d ≤ S l a := by
    filter_upwards [hS,hF] with a ha hf'
    obtain ⟨c,hc⟩ := ha
    filter_upwards [hf'] with l hl
    apply sum_lower (C := C) (m := m) rfl c (fun i => R l i a) (fun i => hRn l i a)
    intro i i' hne heq
    apply (hl i i' hne).trans_le
    rw [← avg_add]
    apply avg_le
    intro j
    change gap (Y a (grid i j)) (Y a (grid i' j)) ≤ gap (A a (grid i j)) (Y a (grid i j)) +
      gap (A a (grid i' j)) (Y a (grid i' j))
    rw [hc i i' heq j, gap_sym (A a (grid i' j)) (Y a (grid i j)),
      gap_sym (A a (grid i' j)) (Y a (grid i' j))]
    exact gap_tri _ _ _
  have hlim : ∀ᵐ a ∂P, Tendsto (fun l => min d (S l a)) atTop (𝓝 d) := by
    filter_upwards [hLow] with a ha
    exact tendsto_const_nhds.congr' (ha.mono fun _ hh => (min_eq_left hh).symm)
  have hbm (l : ℕ) : ∀ᵐ a ∂P, ‖min d (S l a)‖ ≤ d := Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hd (Finset.sum_nonneg fun i _ => hRn l i a))]
    exact min_le_left _ _
  have hDm (l : ℕ) : AEStronglyMeasurable (fun a => min d (S l a)) P :=
    (aemeasurable_const.min (hSi l).aemeasurable).aestronglyMeasurable
  have hlim' := tendsto_integral_of_dominated_convergence (fun _ => d) hDm (integrable_const d) hbm hlim
  have hlim'' : Tendsto (fun l => ∫ a, min d (S l a) ∂P) atTop (𝓝 d) := by simpa using hlim'
  have hh : d ≤ (m : ℝ) * p := by
    apply le_of_tendsto hlim''
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
    rw [← hInt l hl]
    exact integral_mono (Integrable.of_bound (hDm l) d (hbm l)) (hSi l) (fun _ => min_le_right _ _)
  have hcard : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  change (1/12 : ℝ) ≤ p
  apply le_of_mul_le_mul_left _ hcard
  dsimp [d,m] at hh
  push_cast at hh
  linarith

universe u v

noncomputable def liftProb {A : Type*} [MeasurableSpace A] (P : Measure A) : Measure (ULift.{u} A) :=
  P.map ULift.up

instance {A : Type*} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (liftProb P : Measure (ULift.{u} A)) := ⟨by
  rw [liftProb, Measure.map_apply measurable_up MeasurableSet.univ]
  simp⟩

theorem liftLaw {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (P : Measure A)
    {f : A → B} (hf : Measurable f) :
    IdentDistrib (f ∘ (ULift.down : ULift.{u} A → A)) f (liftProb P) P := by
  refine ⟨(hf.comp measurable_down).aemeasurable,hf.aemeasurable,?_⟩
  unfold liftProb
  rw [Measure.map_map (hf.comp measurable_down) measurable_up]
  rfl

theorem liftEx {A : Type*} [MeasurableSpace A] (P : Measure A) {k : ℕ+}
    {X : A → ArrayIndex k → ℝ} (hf : Measurable X) (he : Exchangeable P X) :
    Exchangeable (liftProb P) (X ∘ (ULift.down : ULift.{u} A → A)) := by
  intro σ hs
  have hm : Measurable (fun a e => X a (Set.powersetCard.map (k : ℕ) σ.toEmbedding e)) :=
    measurable_pi_lambda _ fun _ => hf.eval
  exact (liftLaw P hm).trans ((he σ hs).trans (liftLaw P hf).symm)

theorem liftFdd {A : Type*} [MeasurableSpace A] {B : ℕ+ → Type*} [∀ n, MeasurableSpace (B n)]
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    (P : Measure A) [IsProbabilityMeasure P] (Q : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (Q n)]
    {X : A → E} {Xn : ∀ n, B n → E} (hm : Measurable X) (hmn : ∀ n, Measurable (Xn n))
    (ht : TendstoInDistribution Xn atTop X Q P) :
    TendstoInDistribution (fun n => Xn n ∘ (ULift.down : ULift.{v} (B n) → B n)) atTop
      (X ∘ (ULift.down : ULift.{u} A → A)) (fun n => liftProb (Q n)) (liftProb P) := by
  have hN (n : ℕ+) : IdentDistrib (Xn n ∘ (ULift.down : ULift.{v} (B n) → B n)) (Xn n) (liftProb (Q n)) (Q n) :=
    liftLaw (Q n) (hmn n)
  have hX : IdentDistrib (X ∘ (ULift.down : ULift.{u} A → A)) X (liftProb P) P := liftLaw P hm
  refine ⟨fun n => (hN n).aemeasurable_fst, hX.aemeasurable_fst, ?_⟩
  have hne (n : ℕ+) := (hN n).map_eq
  simpa only [hne, hX.map_eq] using (show Tendsto _ atTop _ from ht.tendsto)

end OMA.S_mo_325496

open OMA.S_mo_325496

set_option maxHeartbeats 400000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325496.main) := by
  intro h
  obtain ⟨Ω,ms,P,Y,Yn,hm,hmn,hl₀,hln₀,ha,he⟩ := h 2 (Ω := ULift (Edge → ℝ))
    (Ωn := fun n => ULift (Samples n)) (liftProb (iid Edge coin)) (fun n => liftProb (Qn n))
    ULift.down (fun n => xn n ∘ ULift.down) measurable_down
    (fun n => (meas_xn n).comp measurable_down) (liftEx _ measurable_id exch_x)
    (fun n => liftEx _ (meas_xn n) (exch_xn n)) (fun s => by
      have hr : Measurable (fun (a : Edge → ℝ) (i : s) => a i.val) :=
        measurable_pi_lambda _ fun i => measurable_pi_apply i.val
      exact liftFdd (iid Edge coin) Qn hr (fun n => hr.comp (meas_xn n)) (fdd s))
  let : MeasurableSpace Ω := ms
  let μ : Measure Ω := P
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hl : IdentDistrib Y id μ (iid Edge coin) := hl₀.trans (liftLaw _ measurable_id)
  have hln (n : ℕ+) : IdentDistrib (Yn n) (xn n) μ (Qn n) :=
    (hln₀ n).trans (liftLaw _ (meas_xn n))
  have hlow (n : ℕ+) : (1/12 : ℝ) ≤ ∫ a, gap (Yn n a base) (Y a base) ∂μ := by
    let C := Color n
    have hS : ∀ᵐ a ∂μ, StepRows C (2 * Fintype.card C) (Yn n a) :=
      (hln n).symm.ae_snd (stepRows_meas C _) (Eventually.of_forall (xn_step n _))
    exact coupling_lower μ (Yn n) Y (hmn n) hm (he n) C hS (rows_far hl _)
  have hm' (n : ℕ+) : Measurable (fun a => gap (Yn n a base) (Y a base)) :=
    meas_gap ((hmn n).eval (a := base)) (hm.eval (a := base))
  have ht : ∀ᵐ a ∂μ, Tendsto (fun n => gap (Yn n a base) (Y a base)) atTop (𝓝 ((fun _ => (0 : ℝ)) a)) := by
    filter_upwards [ha] with a hh
    have hv := (continuous_apply base).continuousAt.tendsto.comp hh
    have hpair : Tendsto (fun n => (Yn n a base, Y a base)) atTop (𝓝 (Y a base, Y a base)) :=
      hv.prodMk_nhds tendsto_const_nhds
    simpa [gap, Function.comp_def] using gap_cont.continuousAt.tendsto.comp hpair
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun _ => (1 : ℝ)) (Eventually.of_forall fun n => (hm' n).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun a => gap_norm (Yn n a base) (Y a base))
    (integrable_const _) ht
  have hlim' : Tendsto (fun n => ∫ a, gap (Yn n a base) (Y a base) ∂μ) atTop (𝓝 0) := by
    simpa using hlim
  have hz : (1/12 : ℝ) ≤ 0 := ge_of_tendsto hlim' (Eventually.of_forall hlow)
  norm_num at hz
