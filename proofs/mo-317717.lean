import OMAStatements.S_mo_317717

open OMA.S_mo_317717 MeasureTheory Set Filter WithLp
open scoped BigOperators ENNReal Topology

namespace MatchingGrid

abbrev Lbl (n : ℕ) := Fin n ⊕ Fin n
abbrev Grid (n m : ℕ) := Lbl n → Fin m × Fin m
abbrev Cfg (n : ℕ) := Lbl n → Plane

lemma pu (n : ℕ) : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
  ⟨Equiv.refl _, Finset.mem_univ _⟩

def gc {n m : ℕ} (x : Grid n m) (p : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, gridDist (x (Sum.inl (p i))) (x (Sum.inr i))

def gm {n m : ℕ} (x : Grid n m) : ℕ := Finset.univ.inf' (pu n) (gc x)

lemma gmin {n m : ℕ} (x : Grid n m) (k : ℕ) :
    (∑ p : Equiv.Perm (Fin n), if gc x p < k then (1 : ℕ) else 0) = 0 ↔ k ≤ gm x := by
  classical
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), gm, Finset.le_inf'_iff]
  simp

lemma gd_bound {m : ℕ} (a b : Fin m × Fin m) : gridDist a b ≤ 2*m := by
  have d1 : Nat.dist a.1.val b.1.val < m := by
    unfold Nat.dist
    have := a.1.isLt
    have := b.1.isLt
    omega
  have d2 : Nat.dist a.2.val b.2.val < m := by
    unfold Nat.dist
    have := a.2.isLt
    have := b.2.isLt
    omega
  apply le_of_lt
  rw [gridDist, Nat.sqrt_lt']
  nlinarith

lemma gm_bound {n m : ℕ} (x : Grid n m) : gm x ≤ 2*n*m := by
  calc
    gm x ≤ gc x (Equiv.refl _) := Finset.inf'_le _ (Finset.mem_univ _)
    _ ≤ ∑ _ : Fin n, 2*m := Finset.sum_le_sum (fun _ _ => gd_bound _ _)
    _ = _ := by simp; ring

lemma ga_form (n m : ℕ) : gridAverage n m = (∑ x : Grid n m, (gm x : ℝ)) / (m : ℝ)^(4*n+1) := by
  classical
  have h (k : ℕ) : gridCount n m k = ∑ x : Grid n m, if k ≤ gm x then (1 : ℕ) else 0 := by
    unfold gridCount
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    change (if (∑ p : Equiv.Perm (Fin n), if gc x p < k then (1 : ℕ) else 0) = 0 then 1 else 0) = _
    simp only [gmin]
  unfold gridAverage
  simp only [h]
  rw [Finset.sum_comm]
  have hh (x : Grid n m) : (∑ k ∈ Finset.Icc 1 (2*n*m), if k ≤ gm x then (1 : ℕ) else 0) = gm x := by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have he : (Finset.Icc 1 (2*n*m)).filter (fun k => k ≤ gm x) = Finset.Icc 1 (gm x) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := gm_bound x
      omega
    rw [he, Nat.card_Icc]
    omega
  simp only [hh, Nat.cast_sum]

lemma ga_one (n : ℕ) : gridAverage n 1 = 0 := by
  rw [ga_form]
  have h (x : Grid n 1) : gm x = 0 := by
    have hg : gc x (Equiv.refl _) = 0 := by
      unfold gc
      apply Finset.sum_eq_zero
      intro i _
      rw [Subsingleton.elim (x (Sum.inl ((Equiv.refl (Fin n)) i))) (x (Sum.inr i))]
      simp [gridDist, Nat.dist]
    exact Nat.eq_zero_of_le_zero (hg ▸ Finset.inf'_le (gc x) (Finset.mem_univ (Equiv.refl _)))
  simp [h]

def ix {m : ℕ} (a : Fin m × Fin m) : Fin 2 → Fin m := ![a.1, a.2]

noncomputable def box {m : ℕ} (a : Fin m × Fin m) : Set Plane :=
  {p | ∀ j, p j ∈ Ico ((ix a j : ℝ) / m) (((ix a j : ℝ) + 1) / m)}

def cells {n m : ℕ} (a : Grid n m) : Set (Cfg n) := Set.univ.pi (fun i => box (a i))

lemma plane_rect (s : Fin 2 → Set ℝ) (hs : ∀ j, MeasurableSet (s j)) :
    (volume : Measure Plane) {p | ∀ j : Fin 2, p j ∈ s j} = ∏ j, volume (s j) := by
  have he : {p : Plane | ∀ j : Fin 2, p j ∈ s j} = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹' (Set.univ.pi s) := by
    ext p
    simp
  rw [he, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage (MeasurableSet.univ_pi hs).nullMeasurableSet,
    volume_pi_pi]

instance sq_prob : IsProbabilityMeasure ((volume : Measure Plane).restrict unitSquare) := by
  constructor
  rw [Measure.restrict_apply_univ, unitSquare, plane_rect _ (fun _ => measurableSet_Icc)]
  simp

instance law_prob (n : ℕ) : IsProbabilityMeasure (jointLaw n) := by
  unfold jointLaw
  infer_instance

lemma box_meas {m : ℕ} (a : Fin m × Fin m) : MeasurableSet (box a) := by
  have he : box a = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
    (Set.univ.pi (fun j => Ico ((ix a j : ℝ) / m) (((ix a j : ℝ) + 1) / m))) := by
    ext p
    simp [box]
  rw [he]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable

lemma cells_meas {n m : ℕ} (a : Grid n m) : MeasurableSet (cells a) :=
  MeasurableSet.univ_pi fun _ => box_meas _

lemma box_sub {m : ℕ} (hm : 0 < m) (a : Fin m × Fin m) : box a ⊆ unitSquare := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  intro p hp j
  have h := hp j
  have hle : ((ix a j : ℝ) + 1) ≤ m := by
    exact_mod_cast (ix a j).isLt
  exact ⟨(by positivity : 0 ≤ (ix a j : ℝ) / m).trans h.1,
    h.2.le.trans ((div_le_iff₀ hm').mpr (by simpa using hle))⟩

lemma vol_box {m : ℕ} (hm : 0 < m) (a : Fin m × Fin m) :
    ((volume : Measure Plane).restrict unitSquare) (box a) = (ENNReal.ofReal (1 / (m : ℝ)))^2 := by
  rw [Measure.restrict_apply (box_meas a), inter_eq_left.mpr (box_sub hm a), box,
    plane_rect _ (fun _ => measurableSet_Ico)]
  simp only [Real.volume_Ico, ← sub_div, add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma vol_cells {n m : ℕ} (hm : 0 < m) (a : Grid n m) :
    jointLaw n (cells a) = (ENNReal.ofReal (1 / (m : ℝ)))^(4*n) := by
  rw [jointLaw, cells, Measure.pi_pi]
  simp only [vol_box hm, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, ← pow_mul]
  congr 1
  omega

lemma cells_unique {n m : ℕ} (hm : 0 < m) {a b : Grid n m} {x : Cfg n}
    (ha : x ∈ cells a) (hb : x ∈ cells b) : a = b := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  funext i
  have he (j : Fin 2) : ix (a i) j = ix (b i) j := by
    have ha' := ha i (Set.mem_univ i) j
    have hb' := hb i (Set.mem_univ i) j
    apply Fin.ext
    have h₁ := (div_lt_div_iff_of_pos_right hm').mp (ha'.1.trans_lt hb'.2)
    have h₂ := (div_lt_div_iff_of_pos_right hm').mp (hb'.1.trans_lt ha'.2)
    exact_mod_cast (le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h₁)) (Nat.le_of_lt_succ (by exact_mod_cast h₂)))
  exact Prod.ext (he 0) (he 1)

lemma grid_card (n m : ℕ) : Fintype.card (Grid n m) = m^(4*n) := by
  simp only [Grid, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
  rw [← sq, ← pow_mul]
  congr 1
  omega

lemma cells_ae {n m : ℕ} (hm : 0 < m) : ∀ᵐ x ∂jointLaw n, ∃ a : Grid n m, x ∈ cells a := by
  classical
  have hd : Pairwise (fun a b : Grid n m => Disjoint (cells a) (cells b)) := by
    intro a b hab
    exact Set.disjoint_left.mpr (fun _ ha hb => hab (cells_unique hm ha hb))
  have hu : jointLaw n (⋃ a : Grid n m, cells a) = 1 := by
    rw [measure_iUnion hd (fun _ => cells_meas _)]
    simp only [vol_cells hm, tsum_fintype, Finset.sum_const, Finset.card_univ, grid_card, nsmul_eq_mul, Nat.cast_pow]
    rw [← mul_pow, ENNReal.ofReal_div_of_pos (by exact_mod_cast hm), ENNReal.ofReal_one, ENNReal.ofReal_natCast,
      div_eq_mul_inv, one_mul, ENNReal.mul_inv_cancel (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top m), one_pow]
  have hc : (⋃ a : Grid n m, cells a) ∈ ae (jointLaw n) := by
    rw [mem_ae_iff, measure_compl (MeasurableSet.iUnion fun _ => cells_meas _) (by rw [hu]; exact ENNReal.one_ne_top), hu, measure_univ, tsub_self]
  filter_upwards [hc] with x hx
  exact Set.mem_iUnion.mp hx

noncomputable def corner {m : ℕ} (a : Fin m × Fin m) : Plane :=
  toLp 2 fun j => (ix a j : ℝ) / m

lemma dist_two (x y : Plane) : (dist x y)^2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma corner_near {m : ℕ} (hm : 0 < m) {a : Fin m × Fin m} {x : Plane}
    (hx : x ∈ box a) : dist x (corner a) ≤ 2 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h (j : Fin 2) : 0 ≤ x j - corner a j ∧ x j - corner a j ≤ 1 / (m : ℝ) := by
    have hh := hx j
    change (ix a j : ℝ) / m ≤ x j ∧ x j < ((ix a j : ℝ) + 1) / m at hh
    change 0 ≤ x j - (ix a j : ℝ) / m ∧ x j - (ix a j : ℝ) / m ≤ 1 / (m : ℝ)
    rw [add_div] at hh
    constructor <;> linarith [hh.1, hh.2]
  have hsq (j : Fin 2) : (x j - corner a j)^2 ≤ (1 / (m : ℝ))^2 := by
    exact pow_le_pow_left₀ (h j).1 (h j).2 2
  have hd := dist_two x (corner a)
  have hle : (dist x (corner a))^2 ≤ (2 / (m : ℝ))^2 := by
    rw [hd]
    have hdiv : (2 / (m : ℝ)) = 2 * (1 / (m : ℝ)) := by ring
    rw [hdiv]
    nlinarith [hsq 0, hsq 1, sq_nonneg (1 / (m : ℝ))]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hle

lemma nd_sq (a b : ℕ) : (Nat.dist a b : ℝ)^2 = ((a : ℝ) - b)^2 := by
  rcases le_total a b with h | h
  · have he : Nat.dist a b = b - a := by unfold Nat.dist; omega
    rw [he, Nat.cast_sub h]
    ring
  · have he : Nat.dist a b = a - b := by unfold Nat.dist; omega
    rw [he, Nat.cast_sub h]

lemma gd_near {m : ℕ} (hm : 0 < m) (a b : Fin m × Fin m) :
    |dist (corner a) (corner b) - (gridDist a b : ℝ) / m| ≤ 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let d := dist (corner a) (corner b)
  let k := gridDist a b
  let s := Nat.dist a.1.val b.1.val ^ 2 + Nat.dist a.2.val b.2.val ^ 2
  have eqs : (d * m)^2 = (s : ℝ) := by
    rw [mul_pow, dist_two, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, nd_sq, nd_sq]
    change (((a.1 : ℝ) / m - (b.1 : ℝ) / m)^2 + ((a.2 : ℝ) / m - (b.2 : ℝ) / m)^2) * (m : ℝ)^2 = _
    field_simp
  have hk : (k : ℝ)^2 ≤ (d * m)^2 := by
    rw [eqs]
    exact_mod_cast Nat.sqrt_le' s
  have hk' : (d * m)^2 ≤ ((k : ℝ) + 1)^2 := by
    rw [eqs]
    exact_mod_cast (Nat.lt_succ_sqrt' s).le
  have h₁ : (k : ℝ) / m ≤ d := (div_le_iff₀ hm').mpr
    (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hk)
  have h₂ : d ≤ ((k : ℝ) + 1) / m := (le_div_iff₀ hm').mpr
    (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hk')
  change |d - (k : ℝ) / m| ≤ _
  rw [add_div] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma edge_near {m : ℕ} (hm : 0 < m) {a b : Fin m × Fin m} {x y : Plane}
    (hx : x ∈ box a) (hy : y ∈ box b) : |dist x y - (gridDist a b : ℝ) / m| ≤ 5 / (m : ℝ) := by
  have h₁ := corner_near hm hx
  have h₂ := corner_near hm hy
  have h₃ := abs_le.mp (gd_near hm a b)
  have h₄ := dist_triangle4 x (corner a) (corner b) y
  have h₅ := dist_triangle4 (corner a) x y (corner b)
  rw [dist_comm (corner b) y] at h₄
  rw [dist_comm (corner a) x] at h₅
  rw [show (5 / (m : ℝ)) = 2 / (m : ℝ) + 2 / (m : ℝ) + 1 / (m : ℝ) by ring]
  exact abs_le.mpr ⟨by linarith [h₃.1], by linarith [h₃.2]⟩

lemma match_cont (n : ℕ) : Continuous (matchingCost : Cfg n → ℝ) := by
  let f (p : Equiv.Perm (Fin n)) (x : Cfg n) := ∑ i : Fin n, dist (x (Sum.inl (p i))) (x (Sum.inr i))
  have he : (matchingCost : Cfg n → ℝ) = Finset.univ.inf' (pu n) f := by
    funext x
    rw [Finset.inf'_apply]
    rfl
  rw [he]
  exact Continuous.finset_inf' _ fun p _ =>
    continuous_finset_sum _ fun i _ => (continuous_apply _).dist (continuous_apply _)

lemma match_near {n m : ℕ} (hm : 0 < m) {a : Grid n m} {x : Cfg n} (hx : x ∈ cells a) :
    |matchingCost x - (gm a : ℝ) / m| ≤ (5 * n : ℝ) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let f := fun p : Equiv.Perm (Fin n) => ∑ i : Fin n, dist (x (Sum.inl (p i))) (x (Sum.inr i))
  have hp (p : Equiv.Perm (Fin n)) : |f p - (gc a p : ℝ) / m| ≤ (5*n : ℝ)/m := by
    simp only [f, gc, Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin n, |dist (x (Sum.inl (p i))) (x (Sum.inr i)) - (gridDist (a (Sum.inl (p i))) (a (Sum.inr i)) : ℝ) / m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (5 : ℝ) / m := Finset.sum_le_sum fun i _ => edge_near hm (hx _ (mem_univ _)) (hx _ (mem_univ _))
      _ = _ := by simp; ring
  obtain ⟨p, -, hpmin⟩ := Finset.exists_mem_eq_inf' (pu n) f
  obtain ⟨q, -, hqmin⟩ := Finset.exists_mem_eq_inf' (pu n) (gc a)
  have he : matchingCost x = f p := hpmin
  have he' : gm a = gc a q := hqmin
  have hl : matchingCost x ≤ f q := Finset.inf'_le f (Finset.mem_univ _)
  have hr : (gm a : ℝ) / m ≤ (gc a p : ℝ) / m := by
    apply div_le_div_of_nonneg_right _ hm'.le
    exact_mod_cast Finset.inf'_le (gc a) (Finset.mem_univ p)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hp p)).1], by rw [he']; linarith [(abs_le.mp (hp q)).2]⟩

lemma grid_error {n m : ℕ} (hm : 0 < m) :
    |gridAverage n m - ∫ x, matchingCost x ∂jointLaw n| ≤ (5*n : ℝ)/m := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let h (a : Grid n m) : Cfg n → ℝ := (cells a).indicator (fun _ => (gm a : ℝ) / m)
  let A (x : Cfg n) := ∑ a : Grid n m, h a x
  have h_in (a : Grid n m) : Integrable (h a) (jointLaw n) :=
    (integrable_const _).indicator (cells_meas a)
  have hA : Integrable A (jointLaw n) := integrable_finsetSum _ (fun a _ => h_in a)
  have h_eval {a : Grid n m} {x : Cfg n} (hx : x ∈ cells a) : A x = (gm a : ℝ) / m := by
    unfold A
    rw [Finset.sum_eq_single a]
    · exact indicator_of_mem hx _
    · intro b _ hne
      exact indicator_of_notMem (fun hy => hne (cells_unique hm hy hx)) _
    · simp
  have hi : (∫ x, A x ∂jointLaw n) = gridAverage n m := by
    rw [ga_form, integral_finsetSum _ (fun a _ => h_in a)]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    unfold h
    rw [integral_indicator_const _ (cells_meas a), MeasureTheory.measureReal_def, vol_cells hm,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_div_pow, pow_succ]
    field_simp
  have hg (a : Grid n m) : 0 ≤ (gm a : ℝ)/m ∧ (gm a : ℝ)/m ≤ (2*n : ℝ) := by
    refine ⟨by positivity, (div_le_iff₀ hm').mpr ?_⟩
    exact_mod_cast gm_bound a
  have hf : Integrable (matchingCost : Cfg n → ℝ) (jointLaw n) := by
    apply Integrable.of_bound (match_cont n).aestronglyMeasurable ((5*n : ℝ)/m + 2*n)
    filter_upwards [cells_ae hm] with x hx
    obtain ⟨a, ha⟩ := hx
    have hh := abs_le.mp (match_near hm ha)
    have hb := hg a
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hh : ∀ᵐ x ∂jointLaw n, ‖A x - matchingCost x‖ ≤ (5*n : ℝ)/m := by
    filter_upwards [cells_ae hm] with x hx
    obtain ⟨a, ha⟩ := hx
    rw [h_eval ha, Real.norm_eq_abs, abs_sub_comm]
    exact match_near hm ha
  have hh' := norm_integral_le_of_norm_le_const hh
  rw [integral_sub hA hf, hi, Real.norm_eq_abs] at hh'
  simpa [MeasureTheory.measureReal_def] using hh'

lemma series_aux (n : ℕ) (L : ℝ) (hz : gridAverage n 1 = 0)
    (h : ∀ m : ℕ, 0 < m → |gridAverage n m - L| ≤ (5*n : ℝ)/m) :
    HasSum (fun j : ℕ => gridAverage n (2 ^ (j + 1)) - gridAverage n (2 ^ j)) L := by
  let a : ℕ → ℝ := fun j => gridAverage n (2^j)
  let b : ℕ → ℝ := fun j => (5*n : ℝ) * (1/2 : ℝ)^j
  have hb : Summable b := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left _
  have hab (j : ℕ) : |a j - L| ≤ b j := by
    have hh := h (2^j) (by positivity)
    convert hh using 1
    simp [b, div_eq_mul_inv]
  have hbound (j : ℕ) : ‖a (j+1) - a j‖ ≤ b (j+1) + b j := by
    rw [Real.norm_eq_abs, show a (j+1) - a j = (a (j+1) - L) + -(a j - L) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hab _) (by rw [abs_neg]; exact hab j))
  have hs : Summable (fun j => ‖a (j+1) - a j‖) := by
    apply ((summable_nat_add_iff 1).2 hb |>.add hb).of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  change HasSum (fun j => a (j+1) - a j) L
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  simp_rw [Finset.sum_range_sub]
  have ha0 : a 0 = 0 := by simpa [a] using hz
  simp only [ha0, sub_zero]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb.tendsto_atTop_zero ε hε
  exact ⟨N, fun j hj => (by simpa [Real.dist_eq] using hab j : dist (a j) L ≤ b j).trans_lt
    ((le_abs_self (b j)).trans_lt (by simpa [Real.dist_eq] using hN j hj))⟩

end MatchingGrid

theorem OMA.solution : type_of% @OMA.S_mo_317717.main := by
  intro n
  exact MatchingGrid.series_aux n _ (MatchingGrid.ga_one n) (fun _ hm => MatchingGrid.grid_error hm)
