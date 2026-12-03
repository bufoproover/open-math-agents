import OMAStatements.S_mo_311680

open Set Filter Metric MeasureTheory PiNat
open scoped Topology ENNReal NNReal

namespace OMA.StarProduct
universe u
abbrev Alpha (n : ℕ) := ULift.{u} (Fin (2 ^ (n + 2)))
abbrev X := (n : ℕ) → Alpha.{u} n

instance (n : ℕ) : Zero (Alpha.{u} n) := ⟨ULift.up 0⟩
instance (n : ℕ) : TopologicalSpace (Alpha.{u} n) := ⊥
instance (n : ℕ) : DiscreteTopology (Alpha.{u} n) := ⟨rfl⟩
instance (n : ℕ) : MeasurableSpace (Alpha.{u} n) := ⊤
instance (n : ℕ) : BorelSpace (Alpha.{u} n) := by
  constructor
  exact (borel_eq_top_of_discrete (α := Alpha n)).symm

noncomputable abbrev w (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ n
lemma w_pos (n : ℕ) : 0 < w n := by positivity
lemma w_succ (n : ℕ) : w (n + 1) = w n / 4 := by unfold w; rw [pow_succ]; ring
lemma w_anti : Antitone w := fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h
lemma w_small {e : ℝ} (he : 0 < e) : ∃ n, w n < e :=
  exists_pow_lt_of_lt_one he (by norm_num)

-- The first unequal coordinate gives a star metric: zero is the hub.
noncomputable def d (x y : X.{u}) : ℝ := by
  classical
  exact if x = y then 0 else
    if x (firstDiff x y) = 0 ∨ y (firstDiff x y) = 0 then w (firstDiff x y) / 2
    else w (firstDiff x y)

@[simp] lemma d_self (x : X.{u}) : d x x = 0 := by simp [d]
lemma d_at {x y : X.{u}} {n : ℕ} (h : x ≠ y) (hn : firstDiff x y = n) :
    d x y = (if x n = 0 ∨ y n = 0 then w n / 2 else w n) := by
  subst n
  rw [d, if_neg h]
lemma d_symm (x y : X.{u}) : d x y = d y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  rw [d_at h rfl, d_at h.symm (firstDiff_comm y x)]
  simp only [or_comm]

lemma d_bounds {x y : X.{u}} (h : x ≠ y) : w (firstDiff x y) / 2 ≤ d x y ∧ d x y ≤ w (firstDiff x y) := by
  have := w_pos (firstDiff x y)
  rw [d_at h rfl]
  split <;> constructor <;> linarith

lemma d_nonneg (x y : X.{u}) : 0 ≤ d x y := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · exact (by positivity : 0 ≤ w (firstDiff x y) / 2).trans (d_bounds h).1

lemma fd_at {x y : X.{u}} {n : ℕ} (hn : y ∈ cylinder x n) (hd : x n ≠ y n) : firstDiff x y = n := by
  have h : x ≠ y := fun e => hd (congrFun e n)
  have h₁ := (mem_cylinder_iff_le_firstDiff h n).mp ((mem_cylinder_comm _ _ _).mp hn)
  exact le_antisymm (le_of_not_gt fun H => hd (apply_eq_of_lt_firstDiff H)) h₁

lemma d_le_prefix {x y : X.{u}} {n : ℕ} (hn : x ∈ cylinder y n) : d x y ≤ w n := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · exact (d_bounds h).2.trans (w_anti ((mem_cylinder_iff_le_firstDiff h n).mp hn))

lemma d_ge_early {x y : X.{u}} {n : ℕ} (h : x ≠ y) (hn : firstDiff x y < n) : 2 * w n ≤ d x y := by
  have hw := w_anti (Nat.succ_le_of_lt hn)
  rw [w_succ] at hw
  linarith [(d_bounds h).1]

lemma d_triangle (x y z : X.{u}) : d x z ≤ d x y + d y z := by
  rcases eq_or_ne x z with rfl | hxz
  · simpa only [d_self] using add_nonneg (d_nonneg x y) (d_nonneg y x)
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rcases eq_or_ne y z with rfl | hyz
  · simp
  let n := firstDiff x z
  have hz : d x z ≤ w n := (d_bounds hxz).2
  by_cases h₁ : firstDiff x y < n
  · linarith [d_ge_early hxy h₁, d_nonneg y z, w_pos n]
  by_cases h₂ : firstDiff y z < n
  · linarith [d_ge_early hyz h₂, d_nonneg x y, w_pos n]
  have hn₁ := (mem_cylinder_iff_le_firstDiff hxy n).2 (le_of_not_gt h₁)
  have hn₂ := (mem_cylinder_iff_le_firstDiff hyz n).2 (le_of_not_gt h₂)
  have hxzn : x n ≠ z n := apply_firstDiff_ne hxz
  by_cases he₁ : x n = y n
  · have he₂ : y n ≠ z n := he₁ ▸ hxzn
    have hf := fd_at ((mem_cylinder_comm _ _ _).mp hn₂) he₂
    have he : d x z = d y z := by rw [d_at hxz (rfl : firstDiff x z = n), d_at hyz hf, he₁]
    linarith [d_nonneg x y]
  by_cases he₂ : y n = z n
  · have hf := fd_at ((mem_cylinder_comm _ _ _).mp hn₁) he₁
    have he : d x z = d x y := by rw [d_at hxz (rfl : firstDiff x z = n), d_at hxy hf, he₂]
    linarith [d_nonneg y z]
  have hf₁ := fd_at ((mem_cylinder_comm _ _ _).mp hn₁) he₁
  have hf₂ := fd_at ((mem_cylinder_comm _ _ _).mp hn₂) he₂
  have hb₁ := (d_bounds hxy).1
  have hb₂ := (d_bounds hyz).1
  rw [hf₁] at hb₁
  rw [hf₂] at hb₂
  linarith

lemma d_open (s : Set X.{u}) : IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
  have hb := PiNat.isTopologicalBasis_cylinders Alpha
  constructor
  · intro hs x hx
    obtain ⟨_, ⟨p, n, rfl⟩, hp, hs'⟩ := hb.exists_subset_of_mem_open hx hs
    rw [← mem_cylinder_iff_eq.mp hp] at hs'
    refine ⟨w n, w_pos n, fun y hy => hs' ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · exact self_mem_cylinder _ _
    apply (mem_cylinder_iff_le_firstDiff hxy.symm n).2
    by_contra! hn
    rw [← d_symm] at hy
    linarith [d_ge_early hxy.symm hn, w_pos n]
  · intro hs
    refine hb.isOpen_iff.2 fun x hx => ?_
    obtain ⟨e, he, H⟩ := hs x hx
    obtain ⟨n, hn⟩ := w_small he
    refine ⟨cylinder x n, ⟨x, n, rfl⟩, self_mem_cylinder _ _, fun y hy => H y ?_⟩
    rw [d_symm]
    exact (d_le_prefix hy).trans_lt hn

noncomputable instance : MetricSpace X.{u} := MetricSpace.ofDistTopology d d_self d_symm d_triangle d_open (by
  intro x y h
  by_contra hn
  linarith [(d_bounds hn).1, w_pos (firstDiff x y)])

noncomputable def radius (x : X.{u}) (n : ℕ) : ℝ := by
  classical
  exact if x n = 0 then 3 * w n / 8 else 3 * w n / 4

lemma radius_bounds (x : X.{u}) (n : ℕ) : 3 * w n / 8 ≤ radius x n ∧ radius x n ≤ 3 * w n / 4 := by
  unfold radius
  have := w_pos n
  split <;> constructor <;> linarith

lemma radius_pos (x : X.{u}) (n : ℕ) : 0 < radius x n := by
  linarith [(radius_bounds x n).1, w_pos n]

lemma mem_ball_radius (x y : X.{u}) (n : ℕ) : y ∈ ball x (radius x n) ↔
    y ∈ cylinder x n ∧ (y n = x n ∨ (x n ≠ 0 ∧ y n = 0)) := by
  change d y x < radius x n ↔ _
  rcases eq_or_ne y x with rfl | h
  · simp [radius_pos]
  rw [mem_cylinder_iff_le_firstDiff h]
  have hw := w_pos n
  rcases lt_trichotomy (firstDiff y x) n with hn | hn | hn
  · have hd := d_ge_early h hn
    have hr := (radius_bounds x n).2
    simp [not_le_of_gt hn, show ¬ d y x < radius x n by linarith]
  · have hd : y n ≠ x n := hn ▸ apply_firstDiff_ne h
    rw [d_at h hn, hn]
    by_cases hx : x n = 0 <;> by_cases hy : y n = 0
    · exact (hd (hy.trans hx.symm)).elim
    · have h' : ¬ w n / 2 < 3 * w n / 8 := by linarith
      simp [radius, hx, hy, h']
    · have h' : w n / 2 < 3 * w n / 4 := by linarith
      simp [radius, hx, hy, h']
    · have h' : ¬ w n < 3 * w n / 4 := by linarith
      simp [radius, hx, hy, hd, h']
  · have hd := (d_bounds h).2.trans (w_anti (Nat.succ_le_of_lt hn))
    rw [w_succ] at hd
    have hr := (radius_bounds x n).1
    simp [hn.le, apply_eq_of_lt_firstDiff hn, show d y x < radius x n by linarith]

lemma mem_cyl_succ {x y : X.{u}} {n : ℕ} : y ∈ cylinder x (n+1) ↔ y ∈ cylinder x n ∧ y n = x n := by
  simp only [PiNat.mem_cylinder_iff]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h _ (by omega)⟩
  · rintro ⟨h, he⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with ht | rfl
    · exact h _ ht
    · exact he

noncomputable abbrev hub (x : X.{u}) (n : ℕ) := cylinder (Function.update x n 0) (n+1)

lemma mem_hub {x y : X.{u}} {n : ℕ} : y ∈ hub x n ↔ y ∈ cylinder x n ∧ y n = 0 := by
  rw [mem_cyl_succ, Function.update_self, ← mem_cylinder_iff_eq.mp (update_mem_cylinder x n 0)]

lemma ball_star (x : X.{u}) (n : ℕ) (h : x n ≠ 0) :
    ball x (radius x n) = cylinder x (n+1) ∪ hub x n := by
  ext y
  rw [mem_ball_radius, mem_union, mem_hub, mem_cyl_succ]
  tauto

noncomputable def weights (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (n + 2)
noncomputable def mu (n : ℕ) : Measure (Alpha.{u} n) := weights n • Measure.count

lemma inv_two_mul_two : (2⁻¹ : ℝ≥0∞) * 2 = 1 :=
  ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

instance (n : ℕ) : IsProbabilityMeasure (mu.{u} n) := by
  constructor
  rw [mu, Measure.smul_apply]
  change weights n * Measure.count univ = 1
  rw [← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ]
  simp only [Alpha, Fintype.card_ulift, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, weights]
  rw [← mul_pow, inv_two_mul_two, one_pow]

noncomputable def m : Measure X.{u} := Measure.infinitePi mu
instance : IsProbabilityMeasure m.{u} := by unfold m; infer_instance

lemma mu_singleton (n : ℕ) (a : Alpha.{u} n) : mu n {a} = weights n := by
  simp [mu, Measure.smul_apply]

noncomputable def mass (n : ℕ) : ℝ≥0∞ := ∏ i ∈ Finset.range n, weights i

lemma cyl_mass (x : X.{u}) (n : ℕ) : m (cylinder x n) = mass n := by
  rw [m, PiNat.cylinder_eq_pi, Measure.infinitePi_pi mu (fun _ _ => measurableSet_singleton _)]
  simp [mu_singleton, mass]

lemma cyl_meas (x : X.{u}) (n : ℕ) : MeasurableSet (cylinder x n) :=
  (PiNat.isOpen_cylinder Alpha x n).measurableSet

lemma mass_pos (n : ℕ) : 0 < mass n := by
  unfold mass weights
  rw [pos_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by simp)

abbrev Bad (n : ℕ) : Set X.{u} := {x | x n = 0}
def S : Set X.{u} := {x | ∀ n, x n ≠ 0}

lemma bad_meas (n : ℕ) : MeasurableSet (Bad.{u} n) := (measurable_pi_apply n) (measurableSet_singleton _)
lemma S_eq : S.{u} = (⋃ n, Bad n)ᶜ := by ext x; simp [S]
lemma S_meas : MeasurableSet S.{u} := by rw [S_eq]; exact (MeasurableSet.iUnion bad_meas).compl

lemma bad_mass (n : ℕ) : m.{u} (Bad n) = weights n := by
  have h := (measurePreserving_eval_infinitePi mu n).measure_preimage (measurableSet_singleton (0 : Alpha.{u} n)).nullMeasurableSet
  exact h.trans (mu_singleton _ _)

lemma S_nonzero : m.{u} S ≠ 0 := by
  have h := measure_iUnion_le (μ := m.{u}) Bad
  simp only [bad_mass] at h
  have hs : ∑' n : ℕ, weights n = (2⁻¹ : ℝ≥0∞) := by
    simp only [weights, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
      inv_two_mul_two, mul_one]
  rw [hs] at h
  intro hzero
  have heq := measure_add_measure_compl (μ := m.{u}) S_meas
  rw [hzero, zero_add, measure_univ, S_eq, compl_compl] at heq
  rw [heq] at h
  norm_num at h

lemma ball_large (x : X.{u}) {r : ℝ} (hr : 1 < r) : ball x r = univ := by
  apply eq_univ_of_forall
  intro y
  change d y x < r
  apply lt_of_le_of_lt _ hr
  exact d_le_prefix (n := 0) (by simp)

lemma ball_sub (x : X.{u}) (n : ℕ) : ball x (radius x n) ⊆ cylinder x n :=
  fun y hy => ((mem_ball_radius x y n).mp hy).1

lemma cyl_sub (x : X.{u}) (n : ℕ) : cylinder x (n+1) ⊆ ball x (radius x n) := by
  intro y hy
  rw [mem_cyl_succ] at hy
  exact (mem_ball_radius x y n).mpr ⟨hy.1, Or.inl hy.2⟩

noncomputable def fam : Set (X.{u} × ℝ) := {p | 1 < p.2 ∨ ∃ n, p.2 = radius p.1 n}

lemma mem_fam {x : X.{u}} {r : ℝ} : (x,r) ∈ fam ↔ 1 < r ∨ ∃ n, r = radius x n := Iff.rfl

lemma fam_pos (p : X.{u} × ℝ) (h : p ∈ fam) : 0 < p.2 := by
  rcases h with h | ⟨n, hn⟩
  · linarith
  · rw [hn]; exact radius_pos _ _

lemma fam_cmp (x y : X.{u}) (r s : ℝ) (hx : (x,r) ∈ fam) (hy : (y,s) ∈ fam)
    (hrs : r / (1/2) < s) : ENNReal.ofReal 1 * m (ball x r) ≤ m (ball y s) := by
  simp only [ENNReal.ofReal_one, one_mul]
  rcases mem_fam.mp hy with hs | ⟨j, rfl⟩
  · rw [ball_large y hs]; exact measure_mono (subset_univ _)
  have hyb := (radius_bounds y j).2
  rcases mem_fam.mp hx with hr | ⟨i, rfl⟩
  · have hj := w_anti (Nat.zero_le j)
    have h0 : w 0 = 1 := pow_zero _
    linarith
  have hj : j < i := by
    by_contra! h
    have hij := w_anti h
    linarith [(radius_bounds x i).1]
  calc
    m (ball x (radius x i)) ≤ m (cylinder x (j+1)) :=
      measure_mono ((ball_sub x i).trans (cylinder_anti x (Nat.succ_le_of_lt hj)))
    _ = m (cylinder y (j+1)) := by rw [cyl_mass, cyl_mass]
    _ ≤ m (ball y (radius y j)) := measure_mono (cyl_sub y j)

lemma fam_cover (r : ℝ) (hr : 0 < r) (z : X.{u}) :
    ∃ (x : X.{u}) (s : ℝ), (x,s) ∈ fam ∧ (1/16 : ℝ) * r ≤ s ∧ s ≤ (1/16 : ℝ)⁻¹ * r ∧ z ∈ ball x s := by
  by_cases h : 1 < r
  · exact ⟨z, r, Or.inl h, by linarith, by norm_num; linarith, mem_ball_self hr⟩
  have hex : ∃ n, w n ≤ r := let ⟨n, hn⟩ := w_small hr; ⟨n, hn.le⟩
  let n := Nat.find hex
  have hn : w n ≤ r := Nat.find_spec hex
  have hlow : r ≤ 4 * w n := by
    cases hn' : n with
    | zero => simp only [w, pow_zero, mul_one]; linarith
    | succ k =>
      have hk : ¬ w k ≤ r := Nat.find_min hex (show k < n by omega)
      rw [w_succ]
      linarith
  refine ⟨z, radius z n, Or.inr ⟨n, rfl⟩, ?_, ?_, mem_ball_self (radius_pos _ _)⟩
  · linarith [(radius_bounds z n).1, w_pos n]
  · norm_num
    linarith [(radius_bounds z n).2]

lemma fam_small (x : X.{u}) (e : ℝ) (he : 0 < e) : ∃ r, 0 < r ∧ r < e ∧ (x,r) ∈ fam := by
  obtain ⟨n, hn⟩ := w_small he
  exact ⟨radius x n, radius_pos _ _, by linarith [(radius_bounds x n).2, w_pos n], Or.inr ⟨n, rfl⟩⟩

-- Every selected small ball centered in S contains an equally large cylinder disjoint from S.
lemma ratio_le (x : X.{u}) (hx : x ∈ S) (n : ℕ) :
    (m (ball x (radius x n) ∩ S)).toReal / (m (ball x (radius x n))).toReal ≤ 1/2 := by
  have hxn : x n ≠ 0 := hx n
  rw [ball_star x n hxn]
  have hd : Disjoint (cylinder x (n+1)) (hub x n) := by
    refine Set.disjoint_left.mpr fun y hy hz => hxn ?_
    exact ((mem_cyl_succ.mp hy).2).symm.trans ((mem_hub.mp hz).2)
  have hsub : (cylinder x (n+1) ∪ hub x n) ∩ S ⊆ cylinder x (n+1) := by
    rintro y ⟨hy | hy, hs⟩
    · exact hy
    · exact (hs n ((mem_hub.mp hy).2)).elim
  have hm := ENNReal.toReal_mono (measure_ne_top m _) (measure_mono (μ := m) hsub)
  have hfin : mass (n+1) ≠ ⊤ := by rw [← cyl_mass x]; exact measure_ne_top m _
  rw [measure_union hd (cyl_meas _ _), cyl_mass, cyl_mass, ENNReal.toReal_add hfin hfin]
  have hpos : 0 < (mass (n+1)).toReal := ENNReal.toReal_pos (mass_pos _).ne' hfin
  rw [div_le_iff₀ (by positivity)]
  rw [cyl_mass] at hm
  linarith

lemma limit_bad (x : X.{u}) (hx : x ∈ S) :
    Filter.limsup (fun r : ℝ => (m (ball x r ∩ S)).toReal / (m (ball x r)).toReal)
        (nhdsWithin (0 : ℝ) {r : ℝ | 0 < r ∧ (x,r) ∈ fam}) ≠ 1 := by
  let T : Set ℝ := {r | 0 < r ∧ (x,r) ∈ fam}
  have : (nhdsWithin (0 : ℝ) T).NeBot := by
    apply nhdsWithin_neBot.mpr
    intro t ht
    obtain ⟨e, he, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp ht
    obtain ⟨r, hp, hl, hm⟩ := fam_small x e he
    refine ⟨r, hsub ?_, hp, hm⟩
    simpa [Real.dist_eq, abs_of_pos hp] using hl
  let f := fun r : ℝ => (m (ball x r ∩ S)).toReal / (m (ball x r)).toReal
  have hb : ∀ᶠ r in nhdsWithin (0 : ℝ) T, f r ≤ 1/2 := by
    have he : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), r < 1 := Iio_mem_nhds zero_lt_one
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hmem
    have hm : 0 < r ∧ (x,r) ∈ fam := hmem
    rcases mem_fam.mp hm.2 with h | ⟨n, rfl⟩
    · linarith
    · exact ratio_le x hx n
  have hco : IsCoboundedUnder (· ≤ ·) (nhdsWithin (0 : ℝ) T) f :=
    isCoboundedUnder_le_of_le _ (x := 0) fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hl := Filter.limsup_le_of_le hco hb
  change Filter.limsup f (nhdsWithin (0 : ℝ) T) ≠ 1
  intro h
  rw [h] at hl
  norm_num at hl

end OMA.StarProduct

open OMA.StarProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311680.main) := by
  intro h
  have hh := h X m fam fam_pos
    ⟨1/2, 1, 1/16, by norm_num, by norm_num, by norm_num, fam_cmp, fam_cover, fam_small⟩ S S_meas
  have hf : ∀ᵐ x ∂m.restrict S, False := by
    filter_upwards [hh, ae_restrict_mem S_meas] with x hx hs
    exact limit_bad x hs hx
  have h0 : m.restrict S univ = 0 := by simpa [ae_iff] using hf
  exact S_nonzero (by simpa [Measure.restrict_apply MeasurableSet.univ] using h0)