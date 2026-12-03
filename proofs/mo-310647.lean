import OMAStatements.S_mo_310647

open Set Filter Topology BigOperators TopologicalSpace
universe u
namespace OMA.M310647

abbrev D := Σ n : ℕ, Fin (n + 1)
inductive X : Type u where
  | pt : D → X
  | root : X

noncomputable def avg (v : D → ℝ) (n : ℕ) : ℝ :=
  (∑ i : Fin (n + 1), v ⟨n,i⟩) / ((n : ℝ) + 1)

noncomputable def ind (A : Set D) (x : D) : ℝ := by
  classical
  exact if x ∈ A then 1 else 0

def thin (A : Set D) : Prop := Tendsto (avg (ind A)) atTop (𝓝 0)

lemma avg_nonneg {v : D → ℝ} (hv : ∀ x, 0 ≤ v x) (n : ℕ) : 0 ≤ avg v n :=
  div_nonneg (Finset.sum_nonneg fun i _ => hv ⟨n,i⟩) (by positivity)

lemma avg_mono {v w : D → ℝ} (h : ∀ x, v x ≤ w x) (n : ℕ) : avg v n ≤ avg w n :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h ⟨n,i⟩) (by positivity)

lemma avg_add (v w : D → ℝ) (n : ℕ) : avg (fun x => v x + w x) n = avg v n + avg w n := by
  simp [avg, Finset.sum_add_distrib, add_div]

lemma avg_const (r : ℝ) (n : ℕ) : avg (fun _ => r) n = r := by
  unfold avg
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ r (by positivity : (n : ℝ) + 1 ≠ 0)

lemma avg_smul (a : ℝ) (v : D → ℝ) (n : ℕ) : avg (fun x => a * v x) n = a * avg v n := by
  simp only [avg, ← Finset.mul_sum]
  ring

lemma ind_nonneg (A : Set D) (x : D) : 0 ≤ ind A x := by
  classical
  unfold ind
  split <;> norm_num

lemma thin_empty : thin ∅ := by
  refine tendsto_const_nhds.congr (fun n => ?_)
  have h : ind ∅ = fun _ => 0 := by funext x; simp [ind]
  rw [h, avg_const]

lemma thin_mono {A B : Set D} (h : A ⊆ B) (hB : thin B) : thin A := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
  · exact avg_nonneg (ind_nonneg A)
  · intro n
    apply avg_mono
    intro x
    classical
    by_cases hx : x ∈ A
    · simp [ind, hx, h hx]
    · simpa only [ind, if_neg hx] using ind_nonneg B x

lemma thin_union {A B : Set D} (hA : thin A) (hB : thin B) : thin (A ∪ B) := by
  have hsum : Tendsto (fun n => avg (ind A) n + avg (ind B) n) atTop (𝓝 0) := by
    simpa only [add_zero] using hA.add hB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
  · exact avg_nonneg (ind_nonneg _)
  · intro n
    change _ ≤ avg (ind A) n + avg (ind B) n
    rw [← avg_add]
    apply avg_mono
    intro x
    classical
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ind, ha, hb]

lemma thin_row {N : ℕ} {A : Set D} (h : ∀ x ∈ A, x.1 ≤ N) : thin A := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop N] with n hn
  classical
  have he (i : Fin (n+1)) : (⟨n,i⟩ : D) ∉ A := fun ha => (not_le_of_gt hn) (h _ ha)
  simp [avg, ind, he]

lemma thin_sparse {A : Set D} (h : ∀ x ∈ A, ∀ y ∈ A, x.1 = y.1 → x = y) : thin A := by
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (avg_nonneg (ind_nonneg A))
  intro n
  classical
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases he : ∃ i : Fin (n+1), (⟨n,i⟩ : D) ∈ A
  · obtain ⟨i,hi⟩ := he
    rw [Finset.sum_eq_single i]
    · simp [ind,hi]
    · intro j _ hj
      have hj' : (⟨n,j⟩ : D) ∉ A := by
        intro hja
        have eq := h _ hja _ hi rfl
        exact hj (by simpa using eq)
      simp [ind,hj']
    · simp
  · push Not at he
    simp [ind, he]

def bad (s : Set X.{u}) : Set D := {x | X.pt x ∉ s}

instance : TopologicalSpace X.{u} where
  IsOpen s := X.root ∈ s → thin (bad s)
  isOpen_univ := by simp [bad,thin_empty]
  isOpen_inter s t hs ht h := by
    have he : bad (s ∩ t) = bad s ∪ bad t := by
      classical
      ext x
      change (¬ (X.pt x ∈ s ∧ X.pt x ∈ t)) ↔ (X.pt x ∉ s ∨ X.pt x ∉ t)
      tauto
    rw [he]
    exact thin_union (hs h.1) (ht h.2)
  isOpen_sUnion S hs h := by
    rcases Set.mem_sUnion.mp h with ⟨s,hs',hx⟩
    exact thin_mono (fun x hbad hmem => hbad (Set.mem_sUnion_of_mem hmem hs')) (hs s hs' hx)

lemma open_test (s : Set X.{u}) : IsOpen s ↔ (X.root ∈ s → thin (bad s)) := Iff.rfl

lemma open_pt (x : D) : IsOpen ({X.pt x} : Set X.{u}) := by simp [open_test]

lemma open_compl_pt (x : D) : IsOpen ({X.pt x}ᶜ : Set X.{u}) := by
  rw [open_test]
  intro _
  apply thin_row (N := x.1)
  intro y hy
  have he : y = x := by simpa [bad] using hy
  rw [he]

lemma closed_pt (x : D) : IsClosed ({X.pt x} : Set X.{u}) := ⟨open_compl_pt x⟩

instance : T2Space X.{u} := by
  constructor
  intro a b hab
  have hs (i : D) (y : X.{u}) (h : X.pt i ≠ y) : ∃ U V : Set X.{u}, IsOpen U ∧ IsOpen V ∧ X.pt i ∈ U ∧ y ∈ V ∧ Disjoint U V :=
    ⟨{X.pt i}, {X.pt i}ᶜ, open_pt _, open_compl_pt _, by simp, by simpa [eq_comm] using h, disjoint_compl_right⟩
  cases a with
  | pt i => exact hs i b hab
  | root =>
    cases b with
    | root => exact (hab rfl).elim
    | pt i =>
      obtain ⟨U,V,ho,hv,hi,hr,hd⟩ := hs i X.root hab.symm
      exact ⟨V,U,hv,ho,hr,hi,hd.symm⟩

instance : CompletelyRegularSpace X.{u} := by
  constructor
  intro x K hK hx
  have hc : ∃ U : Set X.{u}, IsClopen U ∧ x ∈ U ∧ Disjoint U K := by
    cases x with
    | pt i => exact ⟨{X.pt i}, ⟨closed_pt i, open_pt i⟩, by simp, disjoint_singleton_left.mpr hx⟩
    | root =>
      have ho : IsOpen K := (open_test K).2 (fun hr => (hx hr).elim)
      exact ⟨Kᶜ, ⟨ho.isClosed_compl, hK.isOpen_compl⟩, hx, disjoint_compl_left⟩
  obtain ⟨U,hU,hu,hd⟩ := hc
  refine ⟨Uᶜ.indicator (1 : X.{u} → unitInterval), hU.compl.continuous_indicator continuous_const, ?_, ?_⟩
  · simp [hu]
  · intro y hy
    have hy' : y ∉ U := fun hm => (Set.disjoint_left.mp hd hm hy).elim
    simp [hy']

lemma compact_finite {K : Set X.{u}} (hK : IsCompact K) : K.Finite := by
  classical
  have hfin (A : Set D) (hA : thin A) (hAK : X.pt '' A ⊆ K) : (X.pt '' A : Set X.{u}).Finite := by
    have ho : IsOpen ((X.pt '' A : Set X.{u})ᶜ) := by
      apply (open_test _).2
      intro _
      convert hA using 1
      ext x
      simp [bad]
    have hcl : IsClosed (X.pt '' A : Set X.{u}) := by simpa using ho.isClosed_compl
    have hca := hK.of_isClosed_subset hcl hAK
    have hcover : (X.pt '' A : Set X.{u}) ⊆ ⋃ i : D, {X.pt i} := by
      rintro _ ⟨i,_,rfl⟩
      exact mem_iUnion.mpr ⟨i, by simp⟩
    obtain ⟨s,hs⟩ := hca.elim_finite_subcover (fun i : D => ({X.pt i} : Set X.{u})) open_pt hcover
    apply (s.finite_toSet.image X.pt).subset
    intro x hx
    simpa [eq_comm] using hs hx
  let B : Set D := X.pt ⁻¹' K
  let R : Set ℕ := Sigma.fst '' B
  have hchoose (n : R) : ∃ x : D, x ∈ B ∧ x.1 = n.val := n.property
  choose g hg using hchoose
  have hg_inj : Function.Injective g := by
    intro n m he
    apply Subtype.ext
    rw [← (hg n).2, ← (hg m).2, he]
  have hA : thin (range g) := by
    apply thin_sparse
    rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ he
    congr 1
    apply Subtype.ext
    rwa [(hg n).2, (hg m).2] at he
  have hsub : X.pt '' range g ⊆ K := by
    rintro _ ⟨_, ⟨n,rfl⟩, rfl⟩
    exact (hg n).1
  have hinj : Function.Injective (X.pt ∘ g : R → X.{u}) := fun _ _ h => hg_inj (X.pt.inj h)
  have hR : R.Finite := by
    have hh : (range (X.pt ∘ g) : Set X.{u}).Finite := by simpa [range_comp] using hfin (range g) hA hsub
    let : Finite R := (Set.finite_range_iff hinj).mp hh
    exact Set.toFinite R
  have hB : B.Finite := by
    refine (hR.biUnion (t := fun n => (fun i : Fin (n+1) => (⟨n,i⟩ : D)) '' univ) fun n _ => (finite_univ.image _)).subset ?_
    intro x hx
    exact mem_iUnion₂.mpr ⟨x.1, ⟨x,hx,rfl⟩, ⟨x.2,mem_univ _,by cases x; rfl⟩⟩
  apply ((hB.image X.pt).insert X.root).subset
  intro x hx
  cases x with
  | root => exact mem_insert _ _
  | pt i => exact mem_insert_of_mem _ ⟨i,hx,rfl⟩

noncomputable def cap (r : ℝ) := min 1 |r|
lemma cap_nonneg (r : ℝ) : 0 ≤ cap r := le_min (by norm_num) (abs_nonneg _)
lemma cap_le_one (r : ℝ) : cap r ≤ 1 := min_le_left ..
lemma cap_zero : cap 0 = 0 := by simp [cap]
lemma cap_neg (r : ℝ) : cap (-r) = cap r := by simp [cap]
lemma cap_eq_zero {r : ℝ} (h : cap r = 0) : r = 0 := by
  unfold cap at h
  rcases min_cases (1 : ℝ) |r| with h' | h' <;> linarith [abs_nonneg r, le_abs_self r, neg_le_abs r, h'.1]
lemma cap_add (a b : ℝ) : cap (a + b) ≤ cap a + cap b := by
  rcases le_total (1 : ℝ) |a| with ha | ha
  · have he : cap a = 1 := min_eq_left ha
    linarith [cap_le_one (a+b), cap_nonneg b]
  rcases le_total (1 : ℝ) |b| with hb | hb
  · have he : cap b = 1 := min_eq_left hb
    linarith [cap_le_one (a+b), cap_nonneg a]
  unfold cap
  rw [min_eq_right ha, min_eq_right hb]
  exact (min_le_right _ _).trans (abs_add_le ..)

noncomputable def row (v w : D → ℝ) (n : ℕ) : ℝ := avg (fun x => cap (v x - w x)) n
noncomputable def gap (v w : D → ℝ) : ℝ := ⨆ n, row v w n

def vanish (v : D → ℝ) : Prop := Tendsto (row v 0) atTop (𝓝 0)

lemma row_nonneg (v w : D → ℝ) (n : ℕ) : 0 ≤ row v w n := avg_nonneg (fun _ => cap_nonneg _) _
lemma row_le_one (v w : D → ℝ) (n : ℕ) : row v w n ≤ 1 := by
  rw [← avg_const 1 n]
  exact avg_mono (fun _ => cap_le_one _) n
lemma row_self (v : D → ℝ) (n : ℕ) : row v v n = 0 := by
  simp [row, avg, cap_zero]
lemma row_comm (v w : D → ℝ) (n : ℕ) : row v w n = row w v n := by
  unfold row
  congr 1
  funext x
  rw [← cap_neg (w x - v x), neg_sub]
lemma row_triangle (v w z : D → ℝ) (n : ℕ) : row v z n ≤ row v w n + row w z n := by
  unfold row
  rw [← avg_add]
  apply avg_mono
  intro x
  simpa only [sub_add_sub_cancel] using cap_add (v x - w x) (w x - z x)
lemma coord_le_row (v w : D → ℝ) (x : D) : cap (v x - w x) ≤ ((x.1 : ℝ) + 1) * row v w x.1 := by
  unfold row avg
  rw [mul_div_cancel₀ _ (by positivity : (x.1 : ℝ) + 1 ≠ 0)]
  exact Finset.single_le_sum (f := fun i : Fin (x.1 + 1) => cap (v ⟨x.1,i⟩ - w ⟨x.1,i⟩))
    (fun i _ => cap_nonneg _) (Finset.mem_univ x.2)
lemma row_le_gap (v w : D → ℝ) (n : ℕ) : row v w n ≤ gap v w :=
  le_ciSup ⟨1, by rintro _ ⟨i,rfl⟩; exact row_le_one _ _ _⟩ n
lemma gap_le {v w : D → ℝ} {A : ℝ} (h : ∀ n, row v w n ≤ A) : gap v w ≤ A := ciSup_le h
lemma gap_self (v : D → ℝ) : gap v v = 0 := by simp [gap, row_self]
lemma gap_comm (v w : D → ℝ) : gap v w = gap w v := by simp only [gap, row_comm v w]
lemma gap_triangle (v w z : D → ℝ) : gap v z ≤ gap v w + gap w z :=
  gap_le fun n => (row_triangle _ _ _ n).trans (add_le_add (row_le_gap _ _ n) (row_le_gap _ _ n))
lemma gap_eq_zero {v w : D → ℝ} (h : gap v w = 0) : v = w := by
  funext x
  apply sub_eq_zero.mp
  apply cap_eq_zero
  have h' := (coord_le_row v w x).trans (mul_le_mul_of_nonneg_left (row_le_gap _ _ _) (by positivity))
  rw [h, mul_zero] at h'
  exact le_antisymm h' (cap_nonneg _)

structure V where
  val : D → ℝ
  hv : vanish val

lemma V.val_injective : Function.Injective V.val := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ h
  change a = b at h
  subst b
  rfl

noncomputable instance : MetricSpace V where
  dist a b := gap a.val b.val
  dist_self a := gap_self a.val
  dist_comm a b := gap_comm a.val b.val
  dist_triangle a b c := gap_triangle a.val b.val c.val
  eq_of_dist_eq_zero h := V.val_injective (gap_eq_zero h)

lemma dist_eq (a b : V) : dist a b = gap a.val b.val := rfl

lemma point_close {a b : D → ℝ} {x : D} {ε : ℝ}
    (h : gap a b < min 1 ε / ((x.1 : ℝ) + 1)) : dist (a x) (b x) < ε := by
  have hp : 0 < (x.1 : ℝ) + 1 := by positivity
  have h' := (coord_le_row a b x).trans (mul_le_mul_of_nonneg_left (row_le_gap _ _ _) hp.le)
  have h'' : cap (a x - b x) < min 1 ε := h'.trans_lt (by simpa [mul_comm] using (lt_div_iff₀ hp).mp h)
  rw [cap] at h''
  rw [Real.dist_eq]
  by_contra! hn
  exact (not_lt_of_ge (min_le_min_left 1 hn)) h''

lemma continuous_val (x : D) : Continuous (fun v : V => v.val x) := by
  apply Metric.continuous_iff.mpr
  intro a ε he
  refine ⟨min 1 ε / ((x.1 : ℝ) + 1), div_pos (lt_min (by norm_num) he) (by positivity), ?_⟩
  intro b hb
  exact point_close hb

lemma row_tendsto {v : ℕ → D → ℝ} {a b : D → ℝ} (hv : ∀ x, Tendsto (fun k => v k x) atTop (𝓝 (a x))) (n : ℕ) :
    Tendsto (fun k => row (v k) b n) atTop (𝓝 (row a b n)) := by
  unfold row avg cap
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.min (((hv ⟨n,i⟩).sub_const _).abs)

instance : CompleteSpace V := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro v hv
  have hc := Metric.cauchySeq_iff.mp hv
  have hp (x : D) : CauchySeq (fun n => (v n).val x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := hc (min 1 ε / ((x.1 : ℝ) + 1)) (div_pos (lt_min (by norm_num) he) (by positivity))
    exact ⟨N, fun n hn m hm => point_close (hN n hn m hm)⟩
  choose a ha using fun x => cauchySeq_tendsto_of_complete (hp x)
  have hu (ε : ℝ) (he : 0 < ε) : ∃ N, ∀ k ≥ N, gap a (v k).val ≤ ε := by
    obtain ⟨N,hN⟩ := hc ε he
    refine ⟨N, fun k hk => gap_le fun n => ?_⟩
    apply le_of_tendsto (row_tendsto ha n)
    filter_upwards [eventually_ge_atTop N] with j hj
    exact (row_le_gap _ _ _).trans (hN j hj k hk).le
  have haz : vanish a := by
    apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨N,hN⟩ := hu (ε/2) (by positivity)
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp (v N).hv (ε/2) (by positivity)
    refine ⟨M, fun n hn => ?_⟩
    have h1 := row_triangle a (v N).val 0 n
    have h2 := (row_le_gap a (v N).val n).trans (hN N le_rfl)
    have h3 := hM n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (row_nonneg _ _ _)] at h3 ⊢
    linarith
  refine ⟨⟨a,haz⟩, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := hu (ε/2) (by positivity)
  exact ⟨N, fun n hn => (by simpa [dist_eq, gap_comm (v n).val a] using (hN n hn).trans_lt (half_lt_self he))⟩

abbrev Prefix (N : ℕ) := Σ n : Fin N, Fin (n.val + 1)
noncomputable def trunc (N : ℕ) (v : Prefix N → ℝ) (x : D) : ℝ :=
  if h : x.1 < N then v ⟨⟨x.1,h⟩,x.2⟩ else 0
lemma trunc_vanish (N : ℕ) (v : Prefix N → ℝ) : vanish (trunc N v) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [row,avg,trunc,not_lt.mpr hn,cap_zero]

instance : SeparableSpace V := by
  let c (p : Σ N : ℕ, Prefix N → ℚ) : V := ⟨trunc p.1 (fun i => p.2 i), trunc_vanish _ _⟩
  refine ⟨⟨range c, countable_range c, ?_⟩⟩
  intro a
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp a.hv (ε/2) (by positivity)
  have hr (i : Prefix N) : ∃ q : ℚ, dist (a.val ⟨i.1,i.2⟩) (q : ℝ) < ε / 2 := by
    obtain ⟨q,⟨q',rfl⟩,hq⟩ := Metric.mem_closure_iff.mp (Rat.denseRange_cast (𝕜 := ℝ) (a.val ⟨i.1,i.2⟩)) (ε/2) (by positivity)
    exact ⟨q',hq⟩
  choose q hq using hr
  refine ⟨c ⟨N,q⟩, mem_range_self _, ?_⟩
  apply lt_of_le_of_lt (gap_le (A := ε/2) fun n => ?_) (half_lt_self he)
  by_cases hn : n < N
  · rw [row, ← avg_const (ε/2) n]
    unfold avg
    apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    simp only [trunc, dif_pos hn, c]
    exact (min_le_right _ _).trans (by simpa only [Real.dist_eq] using (hq ⟨⟨n,hn⟩,i⟩).le)
  · have h' := (hN n (not_lt.mp hn)).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (row_nonneg _ _ _)] at h'
    simpa only [row, avg, c, trunc, dif_neg hn, Pi.zero_apply] using h'

lemma vanish_iff (v : D → ℝ) : vanish v ↔ ∀ ε > 0, thin {x | ε ≤ |v x|} := by
  classical
  constructor
  · intro hv ε he
    let d := min (1 : ℝ) ε
    have hd : 0 < d := lt_min (by norm_num) he
    have hlim : Tendsto (fun n => d⁻¹ * row v 0 n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · exact avg_nonneg (ind_nonneg _)
    · intro n
      change _ ≤ d⁻¹ * row v 0 n
      rw [row, ← avg_smul]
      apply avg_mono
      intro x
      change ind _ x ≤ d⁻¹ * cap (v x - 0)
      rw [sub_zero]
      by_cases hx : ε ≤ |v x|
      · simp only [ind, Set.mem_ofPred_eq, hx, if_pos]
        have h1 : d ≤ cap (v x) := min_le_min_left _ hx
        exact (inv_mul_cancel₀ hd.ne').symm.le.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      · simp only [ind, Set.mem_ofPred_eq, hx]
        exact mul_nonneg (by positivity) (cap_nonneg _)
  · intro hv
    apply Metric.tendsto_atTop.mpr
    intro ε he
    let A : Set D := {x | ε/2 ≤ |v x|}
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hv (ε/2) (by positivity)) (ε/2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : row v 0 n ≤ ε/2 + avg (ind A) n := by
      rw [row, ← avg_const (ε/2) n, ← avg_add]
      apply avg_mono
      intro x
      change cap (v x - 0) ≤ ε/2 + ind A x
      rw [sub_zero]
      by_cases hx : ε/2 ≤ |v x|
      · have hi : ind A x = 1 := if_pos hx
        linarith [cap_le_one (v x)]
      · have hi := ind_nonneg A x
        have hc : cap (v x) ≤ |v x| := min_le_right _ _
        linarith
    have h2 := hN n hn
    change dist (avg (ind A) n) 0 < _ at h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (avg_nonneg (ind_nonneg _ ) _)] at h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (row_nonneg _ _ _)]
    linarith

noncomputable def vec (f : X.{u} → ℝ) (x : D) : ℝ := f (X.pt x) - f X.root

lemma continuous_iff_vanish (f : X.{u} → ℝ) : Continuous f ↔ vanish (vec f) := by
  rw [vanish_iff]
  constructor
  · intro hf ε he
    have ho := (Metric.isOpen_ball (x := f X.root) (ε := ε)).preimage hf
    have hh := (open_test _).mp ho (show f X.root ∈ Metric.ball (f X.root) ε from Metric.mem_ball_self he)
    convert hh using 1
    ext i
    simp [bad, vec, Metric.mem_ball, Real.dist_eq]
  · intro hf
    apply continuous_def.mpr
    intro U hU
    apply (open_test _).2
    intro hroot
    obtain ⟨ε,he,hε⟩ := Metric.isOpen_iff.mp hU (f X.root) hroot
    apply thin_mono (B := {x | ε ≤ |vec f x|}) _ (hf ε he)
    intro i hi
    change ε ≤ |f (X.pt i) - f X.root|
    by_contra! ht
    exact hi (hε (by simpa only [Metric.mem_ball, Real.dist_eq] using ht))

lemma via_eval {Y : Type*} [TopologicalSpace Y] {F : Y → C(X.{u}, ℝ)}
    (hF : ∀ x, Continuous (fun y => F y x)) : Continuous F := by
  rw [ContinuousMap.compactOpen_eq]
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨K,hK,U,hU,rfl⟩
  have he : F ⁻¹' {f : C(X.{u},ℝ) | MapsTo (⇑f) K U} = ⋂ x ∈ K, (fun y => F y x) ⁻¹' U := by
    ext y
    simp [MapsTo]
  rw [he]
  exact (compact_finite hK).isOpen_biInter fun x _ => hU.preimage (hF x)

lemma tendsto_eventual_eval {F : ℕ → C(X.{u},ℝ)} {g : C(X.{u},ℝ)}
    (h : ∀ x, ∀ᶠ n in atTop, F n x = g x) : Tendsto F atTop (𝓝 g) := by
  apply (ContinuousMap.tendsto_compactOpen_iff_forall F g).mpr
  intro K hK
  have h' := (compact_finite hK).eventually_all.mpr (fun x _ => h x)
  apply tendsto_const_nhds.congr'
  filter_upwards [h'] with n hn
  ext x
  exact (hn x x.property).symm

noncomputable def assemble (r : ℝ) (v : V) : C(X.{u},ℝ) := by
  let f : X.{u} → ℝ := fun x => match x with
    | X.root => r
    | X.pt i => v.val i + r
  refine ⟨f,(continuous_iff_vanish f).mpr ?_⟩
  have he : vec f = v.val := by funext i; simp [f, vec]
  rw [he]
  exact v.hv

@[simp] lemma assemble_root (r : ℝ) (v : V) : assemble r v X.root = r := rfl
@[simp] lemma assemble_pt (r : ℝ) (v : V) (i : D) : assemble r v (X.pt i) = v.val i + r := rfl
@[simp] lemma vec_assemble (r : ℝ) (v : V) : vec (assemble.{u} r v) = v.val := by funext i; simp [vec]

def G := C(X.{u}, ℝ)
noncomputable instance : AddCommGroup G.{u} := inferInstanceAs (AddCommGroup C(X.{u},ℝ))
def unwrap (a : G.{u}) : C(X.{u},ℝ) := a
@[simp] lemma unwrap_add (a b : G.{u}) : unwrap (a+b) = unwrap a + unwrap b := rfl
@[simp] lemma unwrap_neg (a : G.{u}) : unwrap (-a) = -unwrap a := rfl

noncomputable def model : G.{u} ≃ ℝ × V where
  toFun f := (unwrap f X.root, ⟨vec (unwrap f), (continuous_iff_vanish _).mp (unwrap f).continuous⟩)
  invFun p := assemble p.1 p.2
  left_inv f := by
    change assemble (unwrap f X.root) _ = unwrap f
    apply ContinuousMap.ext
    intro x
    cases x <;> simp [vec]
  right_inv p := by
    rcases p with ⟨r,v⟩
    apply Prod.ext
    · rfl
    · apply V.val_injective
      exact vec_assemble.{u} r v

noncomputable instance : MetricSpace G.{u} := MetricSpace.induced model model.injective inferInstance
lemma model_iso : Isometry (model : G.{u} → ℝ × V) := isometry_iff_dist_eq.mpr fun _ _ => rfl
noncomputable def model_isoEquiv : G.{u} ≃ᵢ ℝ × V := ⟨model,model_iso⟩
instance : CompleteSpace G.{u} := model_isoEquiv.completeSpace
instance : SeparableSpace G.{u} := model_isoEquiv.toHomeomorph.symm.surjective.denseRange.separableSpace model_isoEquiv.toHomeomorph.symm.continuous

lemma dist_G (a b : G.{u}) : dist a b = max (dist (unwrap a X.root) (unwrap b X.root))
    (gap (vec (unwrap a)) (vec (unwrap b))) := rfl

lemma gap_add_le (a b c d : D → ℝ) : gap (a+b) (c+d) ≤ gap a c + gap b d := by
  apply gap_le
  intro n
  have h : row (a+b) (c+d) n ≤ row a c n + row b d n := by
    unfold row
    rw [← avg_add]
    apply avg_mono
    intro x
    change cap (a x + b x - (c x + d x)) ≤ cap (a x - c x) + cap (b x - d x)
    rw [show a x + b x - (c x + d x) = a x - c x + (b x - d x) by ring]
    exact cap_add _ _
  exact h.trans (add_le_add (row_le_gap _ _ _) (row_le_gap _ _ _))

lemma vec_add (a b : C(X.{u},ℝ)) : vec (⇑(a+b : C(X.{u},ℝ))) = vec a + vec b := by
  funext x
  simp [vec]
  ring
lemma vec_neg (a : C(X.{u},ℝ)) : vec (⇑(-a : C(X.{u},ℝ))) = -vec a := by
  funext x
  simp [vec]
  ring
lemma gap_neg (a b : D → ℝ) : gap (-a) (-b) = gap a b := by
  unfold gap row
  congr 1
  funext n
  congr 1
  funext x
  change cap (-a x - -b x) = cap (a x - b x)
  rw [show -a x - -b x = -(a x - b x) by ring, cap_neg]

instance : IsTopologicalAddGroup G.{u} where
  continuous_add := by
    apply Metric.continuous_iff.mpr
    intro a ε he
    refine ⟨ε/2, by positivity, fun b hb => ?_⟩
    change max (dist b.1 a.1) (dist b.2 a.2) < ε/2 at hb
    have hb1 := (le_max_left (dist b.1 a.1) (dist b.2 a.2)).trans_lt hb
    have hb2 := (le_max_right (dist b.1 a.1) (dist b.2 a.2)).trans_lt hb
    rw [dist_G] at hb1 hb2 ⊢
    simp only [unwrap_add, ContinuousMap.add_apply, vec_add]
    apply max_lt_iff.mpr
    constructor
    · apply lt_of_le_of_lt (dist_add_add_le _ _ _ _)
      have h1 := (max_lt_iff.mp hb1).1
      have h2 := (max_lt_iff.mp hb2).1
      linarith
    · apply lt_of_le_of_lt (gap_add_le _ _ _ _)
      have h1 := (max_lt_iff.mp hb1).2
      have h2 := (max_lt_iff.mp hb2).2
      linarith
  continuous_neg := by
    apply (isometry_iff_dist_eq.mpr fun a b : G.{u} => ?_).continuous
    rw [dist_G, dist_G]
    simp only [unwrap_neg, ContinuousMap.neg_apply, vec_neg, gap_neg, dist_neg_neg]

lemma stronger : S_mo_310647.IsPolishable C(X.{u},ℝ) := by
  let t : AddGroupTopology G.{u} := ⟨inferInstance,inferInstance⟩
  refine ⟨t, (inferInstance : PolishSpace G.{u}), ?_⟩
  change @Continuous G.{u} C(X.{u},ℝ) (inferInstance : TopologicalSpace G.{u}) ContinuousMap.compactOpen unwrap
  apply via_eval
  intro x
  cases x with
  | root => exact continuous_fst.comp model_iso.continuous
  | pt i =>
    have hc := ((continuous_val i).comp continuous_snd).comp model_iso.continuous
    have hr := continuous_fst.comp model_iso.continuous
    convert hc.add hr using 1
    funext f
    change unwrap f (X.pt i) = vec (unwrap f) i + unwrap f X.root
    simp [vec]

lemma continuous_row_zero (n : ℕ) : Continuous (fun f : C(X.{u},ℝ) => row (vec f) 0 n) := by
  unfold row avg cap vec
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  simp only [Pi.zero_apply, sub_zero]
  exact continuous_const.min ((continuous_eval_const (X.pt ⟨n,i⟩)).sub (continuous_eval_const X.root)).abs

noncomputable def modify (f : C(X.{u},ℝ)) (k : ℕ) : C(X.{u},ℝ) := by
  let w : D → ℝ := fun i => if i.1 = k then 1 else vec f i
  have hw : vanish w := by
    refine ((continuous_iff_vanish _).mp f.continuous).congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    have he : n ≠ k := ne_of_gt hn
    simp [row,avg,w,he]
  exact assemble (f X.root) ⟨w,hw⟩

lemma modify_tendsto (f : C(X.{u},ℝ)) : Tendsto (modify f) atTop (𝓝 f) := by
  apply tendsto_eventual_eval
  intro x
  cases x with
  | root => exact Eventually.of_forall (fun _ => rfl)
  | pt i =>
    filter_upwards [eventually_gt_atTop i.1] with n hn
    change (if i.1 = n then (1 : ℝ) else vec f i) + f X.root = f (X.pt i)
    simp [ne_of_lt hn, vec]

lemma modify_row (f : C(X.{u},ℝ)) (k : ℕ) : row (vec (modify f k)) 0 k = 1 := by
  change row (vec (assemble _ _)) 0 k = 1
  rw [vec_assemble]
  unfold row
  refine Eq.trans ?_ (avg_const 1 k)
  unfold avg
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change cap ((if k = k then (1 : ℝ) else vec f ⟨k,i⟩) - 0) = 1
  norm_num [cap]

lemma not_polish : ¬ PolishSpace C(X.{u},ℝ) := by
  intro hp
  let A (N : ℕ) : Set C(X.{u},ℝ) := {f | ∀ n ≥ N, row (vec f) 0 n ≤ 1/2}
  have hcl (N : ℕ) : IsClosed (A N) := by
    have he : A N = ⋂ n ≥ N, (fun f : C(X.{u},ℝ) => row (vec f) 0 n) ⁻¹' Iic (1/2) := by
      ext f
      simp [A]
    rw [he]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_Iic.preimage (continuous_row_zero n)
  have hd (N : ℕ) : Dense (A N)ᶜ := by
    intro f
    apply mem_closure_of_tendsto (modify_tendsto f)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro h
    have h' := (show ∀ k ≥ N, row (vec (modify f n)) 0 k ≤ 1/2 from h) n hn
    rw [modify_row] at h'
    norm_num at h'
  obtain ⟨f,hf⟩ := (dense_iInter_of_isOpen_nat (fun N => (hcl N).isOpen_compl) hd).nonempty
  have hv := (continuous_iff_vanish _).mp f.continuous
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hv (1/2) (by norm_num)
  apply (mem_iInter.mp hf N)
  intro n hn
  have h := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (row_nonneg _ _ _)] at h
  exact h.le

end OMA.M310647

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310647.main) := by
  intro h
  exact OMA.M310647.not_polish (h OMA.M310647.X OMA.M310647.stronger)
