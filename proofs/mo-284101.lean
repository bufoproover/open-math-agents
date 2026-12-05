import OMAStatements.S_mo_284101

open Filter Set

namespace Spread

abbrev X := Finset ℕ

def count (s : X) (n : ℕ) : ℕ := (s.filter (· < n)).card

noncomputable def profile (N : ℕ) (s : X) (n : ℕ) : ℝ := (count s n : ℝ) / N

lemma count_insert_of_fresh {s : X} {k n : ℕ} (hk : k ∉ s) :
    count (insert k s) n = count s n + if k < n then 1 else 0 := by
  by_cases h : k < n
  · simp [count, Finset.filter_insert, h, Finset.card_insert_of_notMem, hk]
  · simp [count, Finset.filter_insert, h]

lemma count_full {s : X} {k : ℕ} (h : ∀ a ∈ s, a < k) : count s k = s.card := by
  simp [count, Finset.filter_true_of_mem h]

lemma count_none {s : X} {k : ℕ} (h : ∀ a ∈ s, k ≤ a) : count s k = 0 := by
  have he : s.filter (· < k) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun ha => (not_lt_of_ge (h a ha.1)) ha.2
  simp [count, he]

lemma profile_bounds (s : X) (n : ℕ) : 0 ≤ profile s.card s n ∧ profile s.card s n ≤ 1 := by
  constructor
  · unfold profile
    positivity
  · by_cases hz : s.card = 0
    · simp [profile, hz]
    · have h : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hz
      apply (div_le_iff₀ h).2
      rw [one_mul]
      exact_mod_cast Finset.card_filter_le _ _

lemma count_step (s : X) (n : ℕ) : count s (n+1) = count s n + if n ∈ s then 1 else 0 := by
  by_cases hn : n ∈ s
  · have he : s.filter (· < n+1) = insert n (s.filter (· < n)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ha, hlt⟩
        by_cases eq : a = n
        · exact Or.inl eq
        · exact Or.inr ⟨ha, by omega⟩
      · rintro (rfl | ⟨ha, hlt⟩)
        · exact ⟨hn, by omega⟩
        · exact ⟨ha, by omega⟩
    unfold count
    rw [he, Finset.card_insert_of_notMem (by simp), if_pos hn]
  · have he : s.filter (· < n+1) = s.filter (· < n) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha, hlt⟩
        have : a ≠ n := by rintro rfl; exact hn ha
        exact ⟨ha, by omega⟩
      · rintro ⟨ha, hlt⟩
        exact ⟨ha, by omega⟩
    unfold count
    rw [he, if_neg hn, add_zero]

noncomputable def emb (s : X) : BoundedContinuousFunction ℕ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨profile s.card s, continuous_of_discreteTopology⟩ 1 (by
    intro a b
    change dist (profile s.card s a) (profile s.card s b) ≤ 1
    rw [Real.dist_eq, abs_le]
    have ha := profile_bounds s a
    have hb := profile_bounds s b
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2])

lemma emb_inj : Function.Injective emb := by
  intro s t he
  have h (n : ℕ) : profile s.card s n = profile t.card t n :=
    congrArg (fun f : BoundedContinuousFunction ℕ ℝ => f n) he
  have hm (x : X) (n : ℕ) : n ∈ x ↔ profile x.card x n < profile x.card x (n+1) := by
    unfold profile
    rw [count_step]
    by_cases hn : n ∈ x
    · have hp : (0 : ℝ) < x.card := by exact_mod_cast Finset.card_pos.mpr ⟨n, hn⟩
      simp only [hn, if_true, Nat.cast_add, Nat.cast_one, true_iff]
      exact div_lt_div_of_pos_right (by linarith) hp
    · simp [hn]
  ext n
  rw [hm s, hm t, h, h]

noncomputable instance : MetricSpace X := MetricSpace.induced emb emb_inj inferInstance

lemma dist_lower (s t : X) (n : ℕ) : dist (profile s.card s n) (profile t.card t n) ≤ dist s t :=
  BoundedContinuousFunction.dist_coe_le_dist (f := emb s) (g := emb t) n

lemma dist_upper (s t : X) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n, dist (profile s.card s n) (profile t.card t n) ≤ c) : dist s t ≤ c :=
  (BoundedContinuousFunction.dist_le (f := emb s) (g := emb t) hc).2 h

def tower : ℕ → X → Filter X
  | 0, s => pure s
  | n+1, s => atTop.bind (fun k : ℕ => tower n (insert k s))

def F : Filter X := atTop.bind (fun n : ℕ => tower n ∅)

lemma tower_neBot (n : ℕ) (s : X) : (tower n s).NeBot := by
  induction n generalizing s with
  | zero => unfold tower; infer_instance
  | succ n ih =>
    constructor
    intro h
    have he : ∀ᶠ k : ℕ in atTop, (∅ : Set X) ∈ tower n (insert k s) :=
      Filter.mem_bind'.mp (show (∅ : Set X) ∈ tower (n+1) s by rw [h]; simp)
    obtain ⟨k, hk⟩ := he.exists
    let := ih (insert k s)
    exact Filter.empty_notMem _ hk

instance : F.NeBot := by
  constructor
  intro h
  have he : ∀ᶠ n : ℕ in atTop, (∅ : Set X) ∈ tower n ∅ :=
    Filter.mem_bind'.mp (show (∅ : Set X) ∈ F by rw [h]; simp)
  obtain ⟨n, hn⟩ := he.exists
  let := tower_neBot n ∅
  exact Filter.empty_notMem _ hn

lemma frequently_tower_step {A : Set X} {n : ℕ} {s : X}
    (h : ∃ᶠ t in tower (n+1) s, t ∈ A) (K : ℕ) :
    ∃ k ≥ K, ∃ᶠ t in tower n (insert k s), t ∈ A := by
  exact (frequently_atTop.mp (frequently_bind.mp h)) K

lemma measurable_tower [MeasurableSpace (X → Bool)]
    (hm : ∀ y : X, MeasurableSet {f : X → Bool | f y = true})
    (n : ℕ) (s : X) : MeasurableSet {f : X → Bool | {t | f t = true} ∈ tower n s} := by
  induction n generalizing s with
  | zero => exact hm s
  | succ n ih =>
    simp only [tower, mem_bind', mem_atTop_sets, Set.mem_ofPred_eq]
    simpa only [Set.ofPred_exists, Set.ofPred_forall] using
      (MeasurableSet.iUnion fun K : ℕ => MeasurableSet.iInter fun k : ℕ =>
        MeasurableSet.iInter fun _ : K ≤ k => ih (insert k s))

lemma polish_bool_product {Y : Type*} [Countable Y] :
    letI : TopologicalSpace Bool := ⊥
    PolishSpace (Y → Bool) := by
  let bt : TopologicalSpace Bool := ⊥
  let : TopologicalSpace Bool := bt
  let : DiscreteTopology Bool := ⟨rfl⟩
  have ht : TopologicalSpace.IsCompletelyMetrizableSpace Bool :=
    TopologicalSpace.IsCompletelyMetrizableSpace.discrete
  have hs : SecondCountableTopology Bool :=
    DiscreteTopology.secondCountableTopology_of_countable
  have ht' : @TopologicalSpace.IsCompletelyMetrizableSpace (Y → Bool)
      (@Pi.topologicalSpace Y (fun _ => Bool) (fun _ => bt)) :=
    @TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable Y _ (fun _ => Bool)
      (fun _ => bt) (fun _ => ht)
  have hs' : @SecondCountableTopology (Y → Bool)
      (@Pi.topologicalSpace Y (fun _ => Bool) (fun _ => bt)) := by
    let : ∀ _ : Y, @SecondCountableTopology Bool bt := fun _ => hs
    infer_instance
  exact @PolishSpace.mk (Y → Bool) _ hs' ht'

lemma analytic : OMA.S_mo_284101.IsAnalyticFilter F := by
  let bt : TopologicalSpace Bool := ⊥
  let : TopologicalSpace Bool := bt
  let : DiscreteTopology Bool := ⟨rfl⟩
  let : MeasurableSpace (X → Bool) := borel _
  let : BorelSpace (X → Bool) := ⟨rfl⟩
  let : PolishSpace (X → Bool) := polish_bool_product
  have hm (y : X) : MeasurableSet {f : X → Bool | f y = true} := by
    change MeasurableSet ((fun f : X → Bool => f y) ⁻¹' {true})
    exact ((isOpen_discrete ({true} : Set Bool)).preimage
      (@continuous_apply X (fun _ => Bool) (fun _ => bt) y)).measurableSet
  change MeasureTheory.AnalyticSet {f : X → Bool | {t | f t = true} ∈ F}
  apply MeasurableSet.analyticSet
  simp only [F, mem_bind', mem_atTop_sets, Set.mem_ofPred_eq]
  simpa only [Set.ofPred_exists, Set.ofPred_forall] using
    (MeasurableSet.iUnion fun K : ℕ => MeasurableSet.iInter fun n : ℕ =>
      MeasurableSet.iInter fun _ : K ≤ n => measurable_tower hm n ∅)

lemma tower_shape (n : ℕ) (s : X) (K : ℕ) :
    ∀ᶠ t in tower n s, t.card = s.card + n ∧ ∀ a ∈ t, a ∈ s ∨ K ≤ a := by
  induction n generalizing s with
  | zero => exact ⟨by simp, fun a ha => Or.inl ha⟩
  | succ n ih =>
    apply eventually_bind.mpr
    filter_upwards [eventually_ge_atTop (max K (s.sup id + 1))] with k hk
    have hks : ∀ a ∈ s, a < k := fun a ha =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (le_max_right _ _ |>.trans hk)
    have hf : k ∉ s := fun h => (lt_irrefl _) (hks k h)
    filter_upwards [ih (insert k s)] with t ht
    refine ⟨by rw [ht.1, Finset.card_insert_of_notMem hf]; omega, ?_⟩
    intro a ha
    rcases ht.2 a ha with hs | hk'
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · exact Or.inr ((le_max_left _ _).trans hk)
      · exact Or.inl hs
    · exact Or.inr hk'

lemma F_far (K : ℕ) : ∀ᶠ t in F, 0 < t.card ∧ ∀ a ∈ t, K ≤ a := by
  apply eventually_bind.mpr
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  filter_upwards [tower_shape n ∅ K] with t ht
  exact ⟨by have hc := ht.1; simp at hc; omega,
    fun a ha => (ht.2 a ha).resolve_left (Finset.notMem_empty a)⟩

lemma F_not_cauchy : ¬ Cauchy F := by
  intro hc
  obtain ⟨S, hS, hdiam⟩ := (Metric.cauchy_iff.mp hc).2 1 zero_lt_one
  obtain ⟨s, hs, hsp, _⟩ := ((show ∀ᶠ x in F, x ∈ S from hS).and (F_far 0)).exists
  let K := s.sup id + 1
  obtain ⟨t, ht, _, htK⟩ := ((show ∀ᶠ x in F, x ∈ S from hS).and (F_far K)).exists
  have hsc : count s K = s.card := count_full (fun a ha => Nat.lt_succ_of_le (Finset.le_sup (f := id) ha))
  have htc : count t K = 0 := count_none htK
  have hl := dist_lower s t K
  have hp : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hsp)
  simp [profile, hsc, htc, hp] at hl
  exact (not_lt_of_ge hl) (hdiam s hs t ht)

noncomputable def mass (N : ℕ) (s : X) : ℝ := (s.card : ℝ) / N

lemma good_insert {N M k : ℕ} {s t : X} {ε : ℝ}
    (hs : ∀ a ∈ s, a < k) (ht : ∀ a ∈ t, a < k)
    (hle : mass N s ≤ mass M t) (hstep : (1 : ℝ) / N ≤ ε)
    (h : ∀ i, dist (profile N s i) (profile M t i) ≤ ε) :
    ∀ i, dist (profile N (insert k s) i) (profile M t i) ≤ ε := by
  intro i
  have hf : k ∉ s := fun hm => (lt_irrefl _) (hs k hm)
  by_cases hi : k < i
  · have hu : profile N (insert k s) i = mass N s + 1 / N := by
      unfold profile mass
      rw [count_insert_of_fresh hf, if_pos hi, count_full (fun a ha => (hs a ha).trans hi),
        Nat.cast_add, Nat.cast_one, add_div]
    have hv : profile M t i = mass M t := by
      unfold profile mass
      rw [count_full (fun a ha => (ht a ha).trans hi)]
    have h₀ : dist (mass N s) (mass M t) ≤ ε := by
      simpa [profile, mass, count_full hs, count_full ht] using h k
    rw [hu, hv, Real.dist_eq, abs_le]
    rw [Real.dist_eq, abs_le] at h₀
    have hpos : (0 : ℝ) ≤ 1 / N := by positivity
    constructor <;> linarith [h₀.1]
  · have he : profile N (insert k s) i = profile N s i := by
      simp [profile, count_insert_of_fresh hf, hi]
    rw [he]
    exact h i

lemma close_towers {A B : Set X} {ε : ℝ} (hε : 0 ≤ ε)
    (n m : ℕ) (s t : X) (N M : ℕ)
    (hN : N = s.card + n) (hM : M = t.card + m)
    (hNp : 0 < N) (hMp : 0 < M)
    (dN : (1 : ℝ) / N ≤ ε) (dM : (1 : ℝ) / M ≤ ε)
    (h : ∀ i, dist (profile N s i) (profile M t i) ≤ ε)
    (ha : ∃ᶠ x in tower n s, x ∈ A) (hb : ∃ᶠ y in tower m t, y ∈ B) :
    ∃ x ∈ A, ∃ y ∈ B, dist x y ≤ ε := by
  by_cases hz : n = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := hz
    have hsa : s ∈ A := by simpa [tower] using ha
    have htb : t ∈ B := by simpa [tower] using hb
    exact ⟨s, hsa, t, htb, dist_upper s t hε (by simpa [hN, hM] using h)⟩
  have room {u v c d : ℕ} (hc : 0 < c) (hd : 0 < d) (hu : u ≤ c) (hv : v < d) :
      (v : ℝ) / d < 1 ∧ (u : ℝ) / c ≤ 1 := by
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    constructor
    · apply (div_lt_iff₀ hd').2
      simpa using (show (v : ℝ) < (d : ℝ) by exact_mod_cast hv)
    · apply (div_le_iff₀ hc').2
      simpa using (show (u : ℝ) ≤ (c : ℝ) by exact_mod_cast hu)
  let K := max (s.sup id) (t.sup id) + 1
  have bounds (k : ℕ) (hk : K ≤ k) : (∀ a ∈ s, a < k) ∧ (∀ a ∈ t, a < k) := by
    constructor
    · intro a ha'
      have hl : a ≤ s.sup id := Finset.le_sup (f := id) ha'
      have hm' := le_max_left (s.sup id) (t.sup id)
      dsimp [K] at hk
      omega
    · intro a ha'
      have hl : a ≤ t.sup id := Finset.le_sup (f := id) ha'
      have hm' := le_max_right (s.sup id) (t.sup id)
      dsimp [K] at hk
      omega
  by_cases hst : mass N s ≤ mass M t
  · have hn : n ≠ 0 := by
      intro hh
      have hm : 0 < m := by omega
      have hlt := (room hNp hMp (show s.card ≤ N by omega) (show t.card < M by omega)).1
      have hc : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hNp)
      have he : s.card = N := by omega
      simp [mass, he, hc] at hst
      exact (not_lt_of_ge hst) hlt
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨k, hk, ha'⟩ := frequently_tower_step ha K
    obtain ⟨hs, ht⟩ := bounds k hk
    have hf : k ∉ s := fun hz' => (lt_irrefl _) (hs k hz')
    have hc : N = (insert k s).card + n' := by rw [Finset.card_insert_of_notMem hf]; omega
    exact close_towers hε n' m (insert k s) t N M hc hM hNp hMp dN dM
      (good_insert hs ht hst dN h) ha' hb
  · have hm : m ≠ 0 := by
      intro hh
      have hc : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hMp)
      have he : t.card = M := by omega
      have hle := (room hNp hMp (show s.card ≤ N by omega) (v := 0) hMp).2
      apply hst
      simpa [mass, he, hc] using hle
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    obtain ⟨k, hk, hb'⟩ := frequently_tower_step hb K
    obtain ⟨hs, ht⟩ := bounds k hk
    have hf : k ∉ t := fun hz' => (lt_irrefl _) (ht k hz')
    have hc : M = (insert k t).card + m' := by rw [Finset.card_insert_of_notMem hf]; omega
    have hh := good_insert ht hs (le_of_not_ge hst) dM (fun i => by simpa [dist_comm] using h i)
    exact close_towers hε n m' s (insert k t) N M hN hc hNp hMp dN dM
      (fun i => by simpa [dist_comm] using hh i) ha hb'
termination_by n + m

lemma close_positive {A B : Set X} (ha : ∃ᶠ x in F, x ∈ A) (hb : ∃ᶠ y in F, y ∈ B)
    {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ A, ∃ y ∈ B, dist x y ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hstep (n : ℕ) (hn : K ≤ n) : 0 < n ∧ (1 : ℝ) / n ≤ ε := by
    have hkn : (K : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le ((by positivity : 0 < (1 : ℝ) / ε).trans hK) hkn
    refine ⟨by exact_mod_cast hp, (div_le_iff₀ hp).2 ?_⟩
    have hlt := (div_lt_iff₀ hε).1 (hK.trans_le hkn)
    linarith
  obtain ⟨n, hn, ha'⟩ := frequently_atTop.mp (frequently_bind.mp ha) K
  obtain ⟨m, hm, hb'⟩ := frequently_atTop.mp (frequently_bind.mp hb) K
  obtain ⟨hnp, dn⟩ := hstep n hn
  obtain ⟨hmp, dm⟩ := hstep m hm
  exact close_towers hε.le n m ∅ ∅ n m (by simp) (by simp) hnp hmp dn dm
    (fun i => by simpa [profile, count] using hε.le) ha' hb'

lemma frequently_of_positive {A : Set X} (ha : OMA.S_mo_284101.IsPositive F A) :
    ∃ᶠ x in F, x ∈ A := by
  intro hn
  obtain ⟨x, hx, hnx⟩ := ha Aᶜ hn
  exact hnx hx

end Spread

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284101.main) := by
  intro h
  obtain ⟨A, B, ha, hb, ε, hε, hsep⟩ :=
    (h Spread.X Spread.F inferInstance Spread.analytic).mp Spread.F_not_cauchy
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Spread.close_positive (Spread.frequently_of_positive ha) (Spread.frequently_of_positive hb) (half_pos hε)
  linarith [hsep x hx y hy]
