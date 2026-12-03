import OMAStatements.S_mo_366424

open Set MeasureTheory Filter
open scoped BigOperators Topology
namespace OMA.S_mo_366424

abbrev Draw (n d : ℕ) := Fin n → Fin d → ℝ
abbrev Label (n d m : ℕ) := Fin n → Fin d → Fin (m + 1)

noncomputable def score {d : ℕ} (c x : Fin d → ℝ) : ℝ := ∑ k, c k * x k

lemma score_sub {d : ℕ} (c x y : Fin d → ℝ) :
    score c (x - y) = score c x - score c y := by
  simp [score, mul_sub, Finset.sum_sub_distrib]

lemma score_smul_add {d : ℕ} (c x y : Fin d → ℝ) (a b : ℝ) :
    score c (a • x + b • y) = a * score c x + b * score c y := by
  simp only [score, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k hk <;> ring

lemma extreme_of_score {n d : ℕ} (s : Draw n d) (i : Fin n) (c : Fin d → ℝ)
    (hc : ∀ j, j ≠ i → 0 < score c (s i - s j)) :
    s i ∈ (convexHull ℝ (range s)).extremePoints ℝ := by
  let V : Set (Fin d → ℝ) := {y | score c y < score c (s i)}
  let W := insert (s i) V
  have hv : Convex ℝ V := by
    intro x hx y hy a b ha hb hab
    change score c x < score c (s i) at hx
    change score c y < score c (s i) at hy
    change score c (a • x + b • y) < score c (s i)
    rw [score_smul_add]
    rcases lt_or_eq_of_le ha with h | h
    · nlinarith [mul_pos h (sub_pos.mpr hx), mul_nonneg hb (sub_nonneg.mpr hy.le),
        congrArg (· * score c (s i)) hab]
    · simp [← h] at hab ⊢
      simpa [hab] using hy
  have hw : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    change x = s i ∨ x ∈ V at hx
    change y = s i ∨ y ∈ V at hy
    change a • x + b • y = s i ∨ a • x + b • y ∈ V
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · left
      rw [← add_smul, hab, one_smul]
    · rcases lt_or_eq_of_le hb with h | h
      · right
        change score c y < score c (s i) at hy
        change score c (a • s i + b • y) < score c (s i)
        rw [score_smul_add]
        nlinarith [mul_pos h (sub_pos.mpr hy), congrArg (· * score c (s i)) hab]
      · left
        have : a = 1 := by linarith
        simp [this, ← h]
    · rcases lt_or_eq_of_le ha with h | h
      · right
        change score c x < score c (s i) at hx
        change score c (a • x + b • s i) < score c (s i)
        rw [score_smul_add]
        nlinarith [mul_pos h (sub_pos.mpr hx), congrArg (· * score c (s i)) hab]
      · left
        have : b = 1 := by linarith
        simp [this, ← h]
    · exact Or.inr (hv hx hy ha hb hab)
  have hw' : convexHull ℝ (range s) ⊆ W := by
    apply convexHull_min _ hw
    rintro _ ⟨j, rfl⟩
    by_cases h : j = i
    · simp [W, h]
    · apply mem_insert_of_mem
      change score c (s j) < score c (s i)
      simpa [score_sub] using hc j h
  apply (convex_convexHull ℝ (range s)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mpr
  refine ⟨subset_convexHull ℝ _ (mem_range_self i), ?_⟩
  intro h
  have hsub : convexHull ℝ (convexHull ℝ (range s) \ {s i}) ⊆ V := by
    apply convexHull_min _ hv
    intro y hy
    rcases (show y = s i ∨ y ∈ V from hw' hy.1) with h | h
    · exact (hy.2 h).elim
    · exact h
  exact lt_irrefl (score c (s i)) (hsub h)

lemma real_separates {n d : ℕ} (s : Draw n d) (hs : Function.Injective s) (i : Fin n)
    (hi : s i ∈ (convexHull ℝ (range s)).extremePoints ℝ) :
    ∃ c : Fin d → ℝ, ∀ j, j ≠ i → 0 < score c (s i - s j) := by
  let U : Set (Fin d → ℝ) := s '' ({i}ᶜ : Set (Fin n))
  have hf : U.Finite := (Set.toFinite _).image _
  have hh : s i ∉ convexHull ℝ U := by
    have hh' := ((convex_convexHull ℝ (range s)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hi).2
    have hsub : U ⊆ convexHull ℝ (range s) \ {s i} := by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨subset_convexHull ℝ _ (mem_range_self j), fun e => hj (hs e)⟩
    exact fun h => hh' (convexHull_mono hsub h)
  obtain ⟨f, u, hu, hi'⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ U)
    (hf.isClosed_convexHull ℝ) hh
  let c : Fin d → ℝ := fun k => f (Pi.single k 1)
  have he (x : Fin d → ℝ) : score c x = f x := by
    have hsum : (∑ k : Fin d, x k • Pi.single k (1 : ℝ)) = x := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      score c x = ∑ k : Fin d, f (x k • Pi.single k 1) := by
        simp [score, c, map_smul, smul_eq_mul, mul_comm]
      _ = f x := by rw [← map_sum, hsum]
  refine ⟨c, fun j hj => ?_⟩
  rw [he, map_sub, sub_pos]
  exact (hu _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)).trans hi'

lemma int_separates {n d : ℕ} (s : Draw n d) (i : Fin n)
    (c : Fin d → ℝ) (hc : ∀ j, j ≠ i → 0 < score c (s i - s j)) :
    ∃ a : Fin d → ℤ, ∀ j, j ≠ i → 0 < score (fun k => (a k : ℝ)) (s i - s j) := by
  classical
  let V : Set (Fin d → ℝ) := ⋂ j : {j : Fin n // j ≠ i}, {b | 0 < score b (s i - s j.val)}
  have ho : IsOpen V := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_lt continuous_const
    unfold score
    exact continuous_finsetSum _ (fun k _ => (continuous_apply k).mul continuous_const)
  have hD : DenseRange (fun q : Fin d → ℚ => fun k => (q k : ℝ)) := by
    exact DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hD.exists_mem_open ho ⟨c, mem_iInter.mpr (fun j => hc j j.prop)⟩
  let D : ℕ := ∏ k, (q k).den
  have hDpos : 0 < D := Finset.prod_pos (fun k _ => Nat.pos_of_ne_zero (q k).den_nz)
  have hl (k : Fin d) : (q k).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  choose b hb using hl
  let a : Fin d → ℤ := fun k => (q k).num * (b k : ℤ)
  have ha (k : Fin d) : (a k : ℝ) = (D : ℝ) * (q k : ℝ) := by
    have hmul : (q k : ℝ) * ((q k).den : ℝ) = ((q k).num : ℝ) := by
      exact_mod_cast (q k).mul_den_eq_num
    simp only [a, Int.cast_mul, Int.cast_natCast, hb k, Nat.cast_mul]
    rw [← hmul]
    ring
  refine ⟨a, fun j hj => ?_⟩
  have hqj : 0 < score (fun k => (q k : ℝ)) (s i - s j) := mem_iInter.mp hq ⟨j, hj⟩
  have he : score (fun k => (a k : ℝ)) (s i - s j) = (D : ℝ) * score (fun k => (q k : ℝ)) (s i - s j) := by
    simp [score, ha, Finset.mul_sum, mul_assoc]
  rw [he]
  exact mul_pos (by exact_mod_cast hDpos) hqj

lemma prefixes_injective {n d : ℕ} (hd : 0 < d) {p : Draw n d}
    (hp : ∀ i k, p i k ∈ Ioo (0 : ℝ) 1) : Function.Injective (prefixSums p) := by
  let k : Fin d := ⟨0, hd⟩
  have hm : StrictMono (fun i => prefixSums p i k) := by
    intro i j hij
    simp only [prefixSums, Finset.sum_apply]
    apply Finset.sum_lt_sum_of_subset (i := j)
    · intro a ha
      exact Finset.mem_Iic.mpr ((Finset.mem_Iic.mp ha).trans hij.le)
    · exact Finset.mem_Iic.mpr le_rfl
    · exact fun h => hij.not_ge (Finset.mem_Iic.mp h)
    · exact (hp j k).1
    · exact fun a _ _ => (hp a k).1.le
  intro i j hij
  exact hm.injective (congrFun hij k)

noncomputable def cell {n d m : ℕ} (g : Label n d m) : Set (Draw n d) :=
  univ.pi fun i => univ.pi fun k => Ico ((g i k : ℕ) / ((m : ℝ) + 1))
    (((g i k : ℕ) + 1 : ℝ) / ((m : ℝ) + 1))

abbrev Cert (n d m : ℕ) := {g : Label n d m // certifiedCell g}
def good (n d m : ℕ) : Set (Draw n d) := ⋃ g : Cert n d m, cell g.val

lemma cube_cond : ProbabilityTheory.cond volume (Icc (0 : ℝ) 1) = volume.restrict (Icc 0 1) := by
  simp [ProbabilityTheory.cond, Real.volume_Icc]

lemma cube_prob (n d : ℕ) : IsProbabilityMeasure (cubeLaw n d) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (Icc (0 : ℝ) 1)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Icc])
      (by simp [Real.volume_Icc])
  unfold cubeLaw
  infer_instance

lemma cube_full (n d : ℕ) : ∀ᵐ p ∂cubeLaw n d, ∀ i k, p i k ∈ Ioo (0 : ℝ) 1 := by
  have := cube_prob n d
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (Icc (0 : ℝ) 1)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Icc])
      (by simp [Real.volume_Icc])
  let S : Set (Draw n d) := univ.pi fun _ => univ.pi fun _ => Ioo (0 : ℝ) 1
  have h : cubeLaw n d S = 1 := by
    simp only [S, cubeLaw, Measure.pi_pi, cube_cond]
    have hs : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := fun _ h => ⟨h.1.le, h.2.le⟩
    rw [show volume.restrict (Icc (0 : ℝ) 1) (Ioo 0 1) = 1 by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hs]
      simp [Real.volume_Ioo]]
    simp
  have hS : MeasurableSet S :=
    MeasurableSet.pi countable_univ (fun _ _ => MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo))
  have h' : ∀ᵐ p ∂cubeLaw n d, p ∈ S := (mem_ae_iff_prob_eq_one hS).2 h
  simpa only [S, mem_univ_pi] using h'

lemma cell_meas {n d m : ℕ} (g : Label n d m) : MeasurableSet (cell g) :=
  MeasurableSet.pi countable_univ (fun _ _ => MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico))

lemma interval_disj {m : ℕ} {x : ℝ} {a b : Fin (m + 1)}
    (ha : x ∈ Ico ((a : ℕ) / ((m : ℝ) + 1)) (((a : ℕ) + 1 : ℝ) / ((m : ℝ) + 1)))
    (hb : x ∈ Ico ((b : ℕ) / ((m : ℝ) + 1)) (((b : ℕ) + 1 : ℝ) / ((m : ℝ) + 1))) : a = b := by
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have h₁ : (a.val : ℝ) < (b.val : ℝ) + 1 := lt_of_le_of_lt
    ((div_le_iff₀ hp).mp ha.1) ((lt_div_iff₀ hp).mp hb.2)
  have h₂ : (b.val : ℝ) < (a.val : ℝ) + 1 := lt_of_le_of_lt
    ((div_le_iff₀ hp).mp hb.1) ((lt_div_iff₀ hp).mp ha.2)
  have h₁' : a.val < b.val + 1 := by exact_mod_cast h₁
  have h₂' : b.val < a.val + 1 := by exact_mod_cast h₂
  apply Fin.ext
  omega

lemma cell_disj {n d m : ℕ} : Pairwise (fun g h : Cert n d m => Disjoint (cell g.val) (cell h.val)) := by
  intro g h hne
  apply Set.disjoint_left.mpr
  intro p hp hq
  apply hne
  apply Subtype.ext
  funext i k
  exact interval_disj (hp i (mem_univ i) k (mem_univ k)) (hq i (mem_univ i) k (mem_univ k))

lemma cell_mass {n d m : ℕ} (g : Label n d m) :
    cubeLaw n d (cell g) = ENNReal.ofReal (1 / ((m : ℝ) + 1)) ^ (n*d) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (Icc (0 : ℝ) 1)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Icc])
      (by simp [Real.volume_Icc])
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have hh (a : Fin (m+1)) : ((ProbabilityTheory.cond volume (Icc (0 : ℝ) 1))
      (Ico ((a : ℕ) / ((m : ℝ) + 1)) (((a : ℕ) + 1 : ℝ) / ((m : ℝ) + 1)))) =
      ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    rw [cube_cond, Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr, Real.volume_Ico]
    · congr 1
      ring
    · intro x hx
      refine ⟨(by positivity : 0 ≤ (a : ℕ) / ((m : ℝ) + 1)).trans hx.1, hx.2.le.trans ?_⟩
      rw [div_le_iff₀ hp, one_mul]
      have ha : (a : ℕ) ≤ m := by have := a.isLt; omega
      exact_mod_cast Nat.succ_le_succ ha
  simp only [cubeLaw, cell, Measure.pi_pi, hh, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, Nat.mul_comm]

set_option maxHeartbeats 1000000 in
lemma good_mass (n d m : ℕ) : (cubeLaw n d).real (good n d m) = gridFraction n d m := by
  classical
  have := cube_prob n d
  have hm := measure_iUnion (μ := cubeLaw n d) (f := fun g : Cert n d m => cell g.val)
    cell_disj (fun g => cell_meas g.val)
  change (cubeLaw n d (good n d m)).toReal = _
  rw [good, hm]
  simp only [cell_mass, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / ((m : ℝ) + 1))]
  unfold gridFraction
  simp only [div_eq_mul_inv, one_mul, inv_pow]
  congr 2
  exact Fintype.card_subtype _

lemma exists_cell {n d : ℕ} (p : Draw n d) (hp : ∀ i k, p i k ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    ∃ g : Label n d m, p ∈ cell g := by
  let T : ℝ := (m : ℝ) + 1
  have ht : 0 < T := by dsimp [T]; positivity
  have hz (i k) : 0 ≤ p i k * T := mul_nonneg (hp i k).1.le ht.le
  have hl (i k) : ⌊p i k * T⌋₊ < m + 1 := by
    apply (Nat.floor_lt (hz i k)).2
    push_cast
    exact mul_lt_of_lt_one_left ht (hp i k).2
  let g : Label n d m := fun i k => ⟨_, hl i k⟩
  refine ⟨g, ?_⟩
  simp only [cell, mem_univ_pi]
  intro i k
  exact ⟨(div_le_iff₀ ht).2 (Nat.floor_le (hz i k)),
    (lt_div_iff₀ ht).2 (Nat.lt_floor_add_one _)⟩

lemma cell_error {n d m : ℕ} {g : Label n d m} {p : Draw n d} (h : p ∈ cell g)
    (i j : Fin n) (c : Fin d → ℝ) :
    |((m : ℝ) + 1) * score c (prefixSums p i - prefixSums p j) -
      score c (prefixSums (fun i k => ((g i k : ℕ) : ℝ)) i -
        prefixSums (fun i k => ((g i k : ℕ) : ℝ)) j)| ≤
      (n : ℝ) * ∑ k, |c k| := by
  let T : ℝ := (m : ℝ) + 1
  let q : Draw n d := fun i k => (g i k : ℕ)
  have ht : 0 < T := by dsimp [T]; positivity
  have he (a k) : 0 ≤ T * p a k - q a k ∧ T * p a k - q a k ≤ 1 := by
    have hh := h a (mem_univ a) k (mem_univ k)
    have h₁ := (div_le_iff₀ ht).mp hh.1
    have h₂ := (lt_div_iff₀ ht).mp hh.2
    dsimp [q]
    rw [mul_comm T]
    exact ⟨by linarith, by linarith⟩
  have hh (a k) : 0 ≤ T * prefixSums p a k - prefixSums q a k ∧
      T * prefixSums p a k - prefixSums q a k ≤ n := by
    simp only [prefixSums, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine ⟨Finset.sum_nonneg (fun b _ => (he b k).1), ?_⟩
    calc
      _ ≤ ∑ _b ∈ Finset.Iic a, (1 : ℝ) := Finset.sum_le_sum (fun b _ => (he b k).2)
      _ ≤ n := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_le_univ (Finset.Iic a)).trans (Fintype.card_fin n).le
  let E : Fin d → ℝ := fun k => (T * prefixSums p i k - prefixSums q i k) -
    (T * prefixSums p j k - prefixSums q j k)
  have hE (k) : |E k| ≤ (n : ℝ) := by
    apply abs_le.mpr
    dsimp [E]
    constructor <;> linarith only [(hh i k).1, (hh i k).2, (hh j k).1, (hh j k).2]
  have hs : T * score c (prefixSums p i - prefixSums p j) -
      score c (prefixSums q i - prefixSums q j) = ∑ k, c k * E k := by
    simp only [score, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [E]
    ring
  change |T * score c (prefixSums p i - prefixSums p j) -
      score c (prefixSums q i - prefixSums q j)| ≤ _
  rw [hs, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (hE k) (abs_nonneg _)

lemma cast_cert {n d m : ℕ} (g : Label n d m) (c : Fin d → ℤ) (i j : Fin n) :
  ((n : ℤ) * (∑ k, |c k|) < ∑ k, c k *
    (prefixSums (fun a k => ((g a k : ℕ) : ℤ)) i k - prefixSums (fun a k => ((g a k : ℕ) : ℤ)) j k)) ↔
  (n : ℝ) * (∑ k, |(c k : ℝ)|) < score (fun k => (c k : ℝ))
    (prefixSums (fun a k => ((g a k : ℕ) : ℝ)) i - prefixSums (fun a k => ((g a k : ℕ) : ℝ)) j) := by
  simp only [score, prefixSums, Pi.sub_apply, Finset.sum_apply]
  exact_mod_cast Iff.rfl

lemma growth {n d : ℕ} (s : Draw n d) (a : Fin n → Fin d → ℤ)
    (ha : ∀ i j, j ≠ i → 0 < score (fun k => (a i k : ℝ)) (s i - s j)) :
    ∀ᶠ m : ℕ in atTop,
      (∀ i k, -(m : ℤ) ≤ a i k ∧ a i k ≤ (m : ℤ)) ∧
      (∀ i j, j ≠ i → 2 * ((n : ℝ) * ∑ k, |(a i k : ℝ)|) <
        ((m : ℝ) + 1) * score (fun k => (a i k : ℝ)) (s i - s j)) := by
  apply Eventually.and
  · apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro k
    apply eventually_atTop.mpr
    refine ⟨(a i k).natAbs, fun m hm => ?_⟩
    have hm' : ((a i k).natAbs : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    rw [Int.natCast_natAbs] at hm'
    exact abs_le.mp hm'
  · apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · simp [hj]
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ((n : ℝ) * ∑ k, |(a i k : ℝ)|)) /
      score (fun k => (a i k : ℝ)) (s i - s j))
    apply eventually_atTop.mpr
    refine ⟨N, fun m hm _ => ?_⟩
    have ht := (div_lt_iff₀ (ha i j hj)).mp hN
    have hnm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact ht.trans_le (mul_le_mul_of_nonneg_right (by linarith) (ha i j hj).le)

lemma encode {d m : ℕ} (a : Fin d → ℤ)
    (ha : ∀ k, -(m : ℤ) ≤ a k ∧ a k ≤ (m : ℤ)) :
    ∃ b : Fin d → Fin (2*m+1), ∀ k, ((b k).val : ℤ) - (m : ℤ) = a k := by
  have h₀ (k) : 0 ≤ a k + (m : ℤ) := by have := (ha k).1; omega
  have h₁ (k) : (a k + (m : ℤ)).toNat < 2 * m + 1 := by have := (ha k).2; omega
  refine ⟨fun k => ⟨(a k + (m : ℤ)).toNat, h₁ k⟩, fun k => ?_⟩
  change ((a k + (m : ℤ)).toNat : ℤ) - (m : ℤ) = a k
  rw [Int.toNat_of_nonneg (h₀ k)]
  omega

lemma good_subset (n d m : ℕ) : good n d m ⊆ allExtremeEvent n d := by
  intro p hp
  obtain ⟨g, hg⟩ := mem_iUnion.mp hp
  intro i
  obtain ⟨b, hb⟩ := g.prop i
  let c : Fin d → ℤ := fun k => ((b k).val : ℤ) - (m : ℤ)
  apply extreme_of_score _ i (fun k => (c k : ℝ))
  intro j hj
  have hcert := (cast_cert g.val c i j).mp (hb j hj)
  have he := (abs_le.mp (cell_error hg i j (fun k => (c k : ℝ)))).1
  have hpos : 0 < ((m : ℝ) + 1) * score (fun k => (c k : ℝ))
      (prefixSums p i - prefixSums p j) := by linarith only [hcert, he]
  exact pos_of_mul_pos_right hpos (by positivity)

lemma eventually_good {n d : ℕ} (hd : 0 < d) {p : Draw n d}
    (hp : ∀ i k, p i k ∈ Ioo (0 : ℝ) 1) (he : p ∈ allExtremeEvent n d) :
    ∀ᶠ m in atTop, p ∈ good n d m := by
  have ha (i : Fin n) : ∃ c : Fin d → ℤ, ∀ j, j ≠ i →
      0 < score (fun k => (c k : ℝ)) (prefixSums p i - prefixSums p j) := by
    obtain ⟨c, hc⟩ := real_separates (prefixSums p) (prefixes_injective hd hp) i (he i)
    exact int_separates (prefixSums p) i c hc
  choose a ha using ha
  filter_upwards [growth (prefixSums p) a ha] with m hm
  obtain ⟨g, hg⟩ := exists_cell p hp m
  have hc : certifiedCell g := by
    intro i
    obtain ⟨b, hb⟩ := encode (a i) (hm.1 i)
    refine ⟨b, fun j hj => ?_⟩
    simp only [hb]
    apply (cast_cert g (a i) i j).mpr
    have herr := (abs_le.mp (cell_error hg i j (fun k => (a i k : ℝ)))).2
    linarith only [herr, hm.2 i j hj]
  exact mem_iUnion.mpr ⟨⟨g, hc⟩, hg⟩

end OMA.S_mo_366424

open OMA.S_mo_366424

theorem OMA.solution : type_of% @OMA.S_mo_366424.main := by
  intro n d hn hd
  have := cube_prob n d
  let B : ℕ → Set (Draw n d) := fun N => ⋂ m ≥ N, good n d m
  have hmono : Monotone B := by
    intro N M hNM p hp
    simp only [B, mem_iInter] at hp ⊢
    exact fun m hm => hp m (hNM.trans hm)
  have hae : allExtremeEvent n d =ᵐ[cubeLaw n d] ⋃ N, B N := by
    filter_upwards [cube_full n d] with p hp
    change (p ∈ allExtremeEvent n d) = (p ∈ ⋃ N, B N)
    apply propext
    simp only [B, mem_iUnion, mem_iInter]
    exact ⟨fun he => eventually_atTop.mp (eventually_good hd hp he),
      fun ⟨N, hN⟩ => good_subset n d N (hN N le_rfl)⟩
  have hupper (m : ℕ) : gridFraction n d m ≤ (cubeLaw n d).real (allExtremeEvent n d) := by
    rw [← good_mass]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (good_subset n d m))
  have hbdd : BddAbove (range (gridFraction n d)) := ⟨_, by rintro _ ⟨m, rfl⟩; exact hupper m⟩
  apply le_antisymm _ (csSup_le (range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact hupper m))
  change (cubeLaw n d (allExtremeEvent n d)).toReal ≤ _
  have hr (m : ℕ) : (cubeLaw n d (good n d m)).toReal ≤ sSup (range (gridFraction n d)) := by
    rw [← Measure.real, good_mass]
    exact le_csSup hbdd (mem_range_self m)
  have hnn : 0 ≤ sSup (range (gridFraction n d)) := ENNReal.toReal_nonneg.trans (hr 0)
  rw [measure_congr hae, hmono.measure_iUnion]
  apply (ENNReal.toReal_le_of_le_ofReal hnn)
  apply iSup_le
  intro N
  have hsub : B N ⊆ good n d N := by
    intro p hp
    exact mem_iInter.mp (mem_iInter.mp hp N) le_rfl
  refine (measure_mono hsub).trans ?_
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (hr N)
