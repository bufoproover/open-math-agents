import OMAStatements.S_mo_332062

namespace OMA.S_mo_332062
open scoped BigOperators ENNReal
open Finset

lemma oma_mem {f : ℕ → ℝ} (h : Summable f) (hn : ∀ i, 0 ≤ f i) : Memℓp f 1 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hn _)] using h

lemma oma_sum (p : Seq 1) (hn : ∀ i, 0 ≤ p i) : HasSum (fun i => p i) ‖p‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hn _)] using
    lp.hasSum_norm (by norm_num : 0 < (1 : ℝ≥0∞).toReal) p

lemma oma_sq (p : Seq 2) : HasSum (fun i => (p i)^2) (‖p‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) p

lemma oma_tail (p : Seq 1) (hn : ∀ i, 0 ≤ p i) (hp : ‖p‖ = 1) (ε : ℝ) (he : 0 < ε) :
    let m : ℕ := sInf {j : ℕ | (∑' i : ℕ, p (j + i)) ≤ ε}
    1 - ε ≤ ∑ i ∈ range m, p i ∧ ∀ n < m, (∑ i ∈ range n, p i) < 1 - ε := by
  have hs := oma_sum p hn
  have ht (j : ℕ) : (∑ i ∈ range j, p i) + (∑' i : ℕ, p (j + i)) = 1 := by
    simpa only [Nat.add_comm, hs.tsum_eq, hp] using hs.summable.sum_add_tsum_nat_add j
  have hall : {j : ℕ | (∑' i : ℕ, p (j + i)) ≤ ε}.Nonempty := by
    have h := hs.tendsto_sum_nat
    rw [hp] at h
    obtain ⟨j, hj⟩ := (h.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))).exists
    exact ⟨j, by dsimp at hj ⊢; linarith [ht j]⟩
  dsimp only
  constructor
  · have hm := Nat.sInf_mem hall
    change (∑' i : ℕ, p (sInf {j : ℕ | (∑' i : ℕ, p (j + i)) ≤ ε} + i)) ≤ ε at hm
    linarith [ht (sInf {j : ℕ | (∑' i : ℕ, p (j + i)) ≤ ε})]
  · intro n hn'
    by_contra! hh
    have hh' : n ∈ {j : ℕ | (∑' i : ℕ, p (j + i)) ≤ ε} := by
      dsimp
      linarith [ht n]
    exact (Nat.sInf_le hh').not_gt hn'

lemma oma_k_le (p : Seq 1) {t : ℝ} (ht : 0 ≤ t) (a : Seq 1) (b : Seq 2)
    (hab : ∀ i, a i + b i = p i) : kappa p t ≤ ‖a‖ + t * ‖b‖ := by
  unfold kappa
  refine csInf_le ?_ ?_
  · refine ⟨0, ?_⟩
    rintro r ⟨a', b', _, rfl⟩
    exact add_nonneg (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))
  · exact ⟨a, b, hab, rfl⟩

lemma oma_rank (p : Seq 1) (hn : ∀ i, 0 ≤ p i) (ha : Antitone (fun i : ℕ => p i))
    (hp : ‖p‖ = 1) {ε t : ℝ} (ht : 0 ≤ t) (hk : 1 - ε ≤ kappa p t)
    (i : ℕ) (hi : (∑ j ∈ range i, p j) ≤ 1 - ε) : (i : ℝ)^2 * p i ≤ t^2 := by
  let B : ℕ → ℝ := fun j => min (p j) (p i)
  let A : ℕ → ℝ := fun j => p j - B j
  have hb (j : ℕ) : 0 ≤ B j := le_min (hn j) (hn i)
  have hb' (j : ℕ) : B j ≤ p j := min_le_left ..
  have hb'' (j : ℕ) : B j ≤ p i := min_le_right ..
  have hA (j : ℕ) : 0 ≤ A j := sub_nonneg.mpr (hb' j)
  have hs := oma_sum p hn
  have hsb : Summable B := Summable.of_nonneg_of_le hb hb' hs.summable
  let a : Seq 1 := ⟨A, oma_mem (hs.summable.sub hsb) hA⟩
  let b : Seq 1 := ⟨B, oma_mem hsb hb⟩
  have hab (j : ℕ) : a j + asL2 b j = p j := by
    change p j - B j + B j = p j
    ring
  have hna : ‖a‖ = (∑ j ∈ range i, p j) - (i : ℝ) * p i := by
    rw [← (oma_sum a hA).tsum_eq, tsum_eq_sum (s := range i)]
    · change (∑ j ∈ range i, (p j - B j)) = _
      rw [sum_sub_distrib]
      have hB : (∑ j ∈ range i, B j) = (i : ℝ) * p i := by
        calc
          _ = ∑ _j ∈ range i, p i := sum_congr rfl fun j hj => min_eq_right (ha (mem_range.mp hj).le)
          _ = _ := by simp
      rw [hB]
    · intro j hj
      have hj' : i ≤ j := by simpa [mem_range, not_lt] using hj
      change p j - B j = 0
      rw [show B j = p j from min_eq_left (ha hj'), sub_self]
  have hnb : ‖asL2 b‖^2 ≤ p i := by
    have hss := hs.mul_left (p i)
    rw [hp, mul_one] at hss
    refine hasSum_mono (oma_sq (asL2 b)) hss fun j => ?_
    change B j ^ 2 ≤ p i * p j
    calc
      _ ≤ p i * B j := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hb'' j) (hb j)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb' j) (hn i)
  have h := hk.trans (oma_k_le p ht a (asL2 b) hab)
  rw [hna] at h
  have hprod : (i : ℝ) * p i ≤ t * ‖asL2 b‖ := by linarith
  have hi0 : 0 ≤ (i : ℝ) := by positivity
  have hh := pow_le_pow_left₀ (mul_nonneg hi0 (hn i)) hprod 2
  rw [mul_pow, mul_pow] at hh
  rcases (hn i).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]; positivity
  · apply le_of_mul_le_mul_right _ hz
    calc
      ((i : ℝ)^2 * p i) * p i = (i : ℝ)^2 * (p i)^2 := by ring
      _ ≤ t^2 * ‖asL2 b‖^2 := hh
      _ ≤ t^2 * p i := mul_le_mul_of_nonneg_left hnb (sq_nonneg _)

lemma oma_test (p : Seq 1) (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j ∧ w j ≤ 1) {t : ℝ} (ht : (∑ j ∈ s, w j ^ 2) ≤ t^2)
    (ht0 : 0 ≤ t) : (∑ j ∈ s, w j * p j) ≤ kappa p t := by
  unfold kappa
  refine le_csInf ⟨‖p‖ + t * ‖(0 : Seq 2)‖, p, 0, fun i => ?_, rfl⟩ ?_
  · simp
  rintro r ⟨a, b, hab, rfl⟩
  have ha0 (j : ℕ) : 0 ≤ ‖a j‖ := norm_nonneg _
  have ha : (∑ j ∈ s, ‖a j‖) ≤ ‖a‖ := by
    have hh : HasSum (fun j => ‖a j‖) ‖a‖ := by
      simpa only [ENNReal.toReal_one, Real.rpow_one] using lp.hasSum_norm (by norm_num : 0 < (1 : ℝ≥0∞).toReal) a
    rw [← hh.tsum_eq]
    exact hh.summable.sum_le_tsum s (fun j _ => ha0 j)
  have hb : (∑ j ∈ s, (b j)^2) ≤ ‖b‖^2 := by
    rw [← (oma_sq b).tsum_eq]
    exact (oma_sq b).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
  have hwA : (∑ j ∈ s, w j * a j) ≤ ‖a‖ := by
    refine (sum_le_sum fun j hj => ?_).trans ha
    calc
      w j * a j ≤ w j * ‖a j‖ := mul_le_mul_of_nonneg_left (le_abs_self _) (hw j hj).1
      _ ≤ ‖a j‖ := mul_le_of_le_one_left (ha0 j) (hw j hj).2
  have hwB : (∑ j ∈ s, w j * b j) ≤ t * ‖b‖ := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt s w b).trans ?_
    have h₁ := Real.sqrt_le_sqrt ht
    have h₂ := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_sq ht0] at h₁
    rw [Real.sqrt_sq (norm_nonneg b)] at h₂
    exact mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) ht0
  simp_rw [← hab, mul_add, sum_add_distrib]
  exact add_le_add hwA hwB

lemma oma_five : (5 : ℝ) ^ (3 / 2 : ℝ) ≤ 25 := by
  calc
    _ ≤ (5 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 25 := by rw [Real.rpow_two]; norm_num

lemma oma_powers (p : ℕ → ℝ) (hn : ∀ i, 0 ≤ p i) (m : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hMass : ∀ s : Finset ℕ, (∑ i ∈ s, p i) ≤ 1)
    (hr : ∀ i ∈ Ico 1 m, (i : ℝ)^2 * p i ≤ t^2) :
    (∑ i ∈ Ico 1 m, p i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ 25 * t := by
  let n := max 1 ⌈t^2⌉₊
  have hn1 : 1 ≤ n := le_max_left ..
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hce : ⌈(t^2 : ℝ)⌉₊ ≤ n := le_max_right ..
  have htn : t^2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hce)
  let T := t ^ (2 / 3 : ℝ)
  have hT : 0 ≤ T := Real.rpow_nonneg ht _
  have hTn : T ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hh := Real.rpow_le_rpow (sq_nonneg t) htn (by norm_num : 0 ≤ (1 / 3 : ℝ))
    rw [← Real.rpow_natCast_mul ht] at hh
    norm_num at hh
    exact hh
  let s := Ico 1 m
  let f (i : ℕ) := p i ^ (2 / 3 : ℝ)
  have hf (i : ℕ) : 0 ≤ f i := Real.rpow_nonneg (hn i) _
  have hpt (i : ℕ) (hi : i ∈ s) : f i ≤ T^2 * (i : ℝ) ^ (-4 / 3 : ℝ) := by
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i from (mem_Ico.mp hi).1)
    have h := (le_div_iff₀ (sq_pos_of_pos hi0)).2 (by simpa [mul_comm] using hr i hi)
    have hh := Real.rpow_le_rpow (hn i) h (by norm_num : 0 ≤ (2 / 3 : ℝ))
    have hc (x : ℝ) (hx : 0 ≤ x) : (x^2)^ (2/3 : ℝ) = x ^ (4/3 : ℝ) := by
      rw [← Real.rpow_natCast_mul hx]
      norm_num
    rw [Real.div_rpow (sq_nonneg _) (sq_nonneg _), hc t ht, hc _ hi0.le, div_eq_mul_inv] at hh
    change _ ≤ (t ^ (2 / 3 : ℝ))^2 * _
    rw [← Real.rpow_mul_natCast ht,
      show (2 / 3 : ℝ) * ((2 : ℕ) : ℝ) = 4 / 3 by norm_num,
      show (-4 / 3 : ℝ) = -(4/3) by ring, Real.rpow_neg hi0.le]
    exact hh
  let a := s.filter (fun j => j ≤ n)
  have hcard : a.card ≤ n := by
    have hh : a ⊆ Ico 1 (n + 1) := by
      intro j hj
      have h' := mem_filter.mp hj
      exact mem_Ico.mpr ⟨(mem_Ico.mp h'.1).1, Nat.lt_succ_of_le h'.2⟩
    simpa using card_le_card hh
  have ha : (∑ i ∈ a, f i) ≤ 2 * T := by
    by_cases h : t ≤ 1
    · have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
      have hn' : n = 1 := max_eq_left (Nat.ceil_le.mpr (by simpa only [Nat.cast_one] using ht2))
      have hT1 : T ≤ 1 := Real.rpow_le_one ht h (by norm_num)
      calc
        _ ≤ ∑ _i ∈ a, T := sum_le_sum fun i hi => by
          have hh := mem_filter.mp hi
          have hlow := (mem_Ico.mp hh.1).1
          have hupp := hh.2
          rw [hn'] at hupp
          have heq : i = 1 := by omega
          subst i
          have hh' : f 1 ≤ T^2 := by simpa using hpt 1 hh.1
          exact hh'.trans (by nlinarith [mul_nonneg hT (sub_nonneg.mpr hT1)])
        _ ≤ 2 * T := by
          simp only [sum_const, nsmul_eq_mul]
          have hc : (a.card : ℝ) ≤ 1 := by exact_mod_cast (hcard.trans_eq hn')
          exact mul_le_mul_of_nonneg_right (by linarith) hT
    · have ht1 : 1 < t := lt_of_not_ge h
      have hn' : (n : ℝ) ≤ 2 * t^2 := by
        have hh := Nat.ceil_lt_add_one (sq_nonneg t)
        dsimp [n]
        rw [Nat.cast_max]
        norm_num only [Nat.cast_one]
        apply max_le <;> nlinarith
      have hmean := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg a (p := (3 / 2 : ℝ)) (by norm_num) (fun i _ => hf i)
      have hmean' : (∑ i ∈ a, f i) ^ (3 / 2 : ℝ) ≤ (a.card : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hmean
        have hf' (i : ℕ) : f i ^ (3 / 2 : ℝ) = p i := by
          dsimp [f]
          rw [← Real.rpow_mul (hn i)]
          norm_num
        simp_rw [hf'] at hmean
        exact hmean.trans (mul_le_of_le_one_right (by positivity) (hMass a))
      have hc : (a.card : ℝ) ≤ n := by exact_mod_cast hcard
      have hc2 : (a.card : ℝ) ≤ (2*t)^2 := by nlinarith [hc.trans hn', sq_nonneg t]
      have hc3 := Real.sqrt_le_sqrt hc2
      rw [Real.sqrt_sq (show 0 ≤ 2*t by positivity), Real.sqrt_eq_rpow] at hc3
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg (fun i _ => hf i)) _) (hmean'.trans hc3) (by norm_num : 0 ≤ (2 / 3 : ℝ))
      rw [← Real.rpow_mul (sum_nonneg (fun i _ => hf i)), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one,
        Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) ht] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) hT)
  let b := s.filter (fun j => ¬j ≤ n)
  have hb : (∑ i ∈ b, f i) ≤ 3 * T := by
    have hsub : b ⊆ Ico (n + 1) (m + 1) := by
      intro i hi
      have h := mem_filter.mp hi
      exact mem_Ico.mpr ⟨by omega, (mem_Ico.mp h.1).2.le.trans_lt (Nat.lt_succ_self m)⟩
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-4 / 3 : ℝ)) (Set.Icc (n : ℝ) (m : ℝ)) :=
      fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (hn0.trans_le hx.1) hxy (by norm_num)
    have hint := hanti.sum_Ico_le_integral (integrableOn_Ioi_rpow_of_lt (by norm_num) hn0)
      (fun x hx => Real.rpow_nonneg (hn0.trans hx).le _)
    rw [integral_Ioi_rpow_of_lt (by norm_num) hn0] at hint
    have heq : (∑ i ∈ Ico (n + 1) (m + 1), (i : ℝ) ^ (-4 / 3 : ℝ)) =
        ∑ i ∈ Ico n m, ((i + 1 : ℕ) : ℝ) ^ (-4 / 3 : ℝ) :=
      (sum_Ico_add' (fun i : ℕ => (i : ℝ) ^ (-4 / 3 : ℝ)) n m 1).symm
    have hs : (∑ i ∈ b, (i : ℝ) ^ (-4 / 3 : ℝ)) ≤ 3 * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Real.rpow_nonneg (by positivity) _)).trans ?_
      rw [heq]
      rw [show (-4 / 3 : ℝ) + 1 = -(1 / 3) by norm_num, Real.rpow_neg hn0.le] at hint
      linarith
    calc
      _ ≤ ∑ i ∈ b, T^2 * (i : ℝ) ^ (-4 / 3 : ℝ) := sum_le_sum fun i hi => hpt i (mem_filter.mp hi).1
      _ ≤ T^2 * (3 * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ ≤ 3 * T := by
        have hpos := Real.rpow_pos_of_pos hn0 (1 / 3 : ℝ)
        have hh : T * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hpos).2 hTn
        nlinarith [mul_le_mul_of_nonneg_left hh hT]
  have hs : (∑ i ∈ s, f i) ≤ 5 * T := by
    have hh : (∑ i ∈ a, f i) + (∑ i ∈ b, f i) = ∑ i ∈ s, f i := sum_filter_add_sum_filter_not s (fun j => j ≤ n) f
    linarith
  calc
    _ ≤ (5 * T) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (sum_nonneg (fun i _ => hf i)) hs (by norm_num)
    _ = (5 : ℝ) ^ (3 / 2 : ℝ) * t := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (5 : ℝ)) hT]
      dsimp [T]
      rw [← Real.rpow_mul ht]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right oma_five ht

lemma oma_weight (p : ℕ → ℝ) (hn : ∀ i, 0 ≤ p i) (s : Finset ℕ) {d : ℝ} (hd : 0 < d)
    (hS : 0 < ∑ j ∈ s, (p j) ^ (2 / 3 : ℝ)) :
    ∃ (w : ℕ → ℝ) (t : ℝ), (∀ j ∈ s, 0 ≤ w j ∧ w j ≤ 1) ∧ 0 ≤ t ∧
      (∑ j ∈ s, w j ^ 2) ≤ t^2 ∧
      (∑ j ∈ s, p j) - d ≤ ∑ j ∈ s, w j * p j ∧
      t = (∑ j ∈ s, (p j) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) / d := by
  let S : ℝ := ∑ j ∈ s, (p j) ^ (2 / 3 : ℝ)
  let K := S / d
  let f (j : ℕ) := (p j) ^ (1 / 3 : ℝ)
  let w (j : ℕ) := min 1 (K * f j)
  have hK : 0 < K := div_pos hS hd
  have hf (j : ℕ) : 0 ≤ f j := Real.rpow_nonneg (hn j) _
  have hf2 (j : ℕ) : f j ^ 2 = (p j) ^ (2 / 3 : ℝ) := by
    dsimp [f]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hn j)]
    congr 1
    norm_num
  have hf3 (j : ℕ) : f j * (p j) ^ (2 / 3 : ℝ) = p j := by
    dsimp [f]
    rw [← Real.rpow_add_of_nonneg (hn j) (by norm_num : 0 ≤ (1 / 3 : ℝ)) (by norm_num : 0 ≤ (2 / 3 : ℝ))]
    norm_num
  have hw (j : ℕ) : 0 ≤ w j ∧ w j ≤ 1 := ⟨le_min zero_le_one (mul_nonneg hK.le (hf j)), min_le_left ..⟩
  refine ⟨w, K * Real.sqrt S, fun j _ => hw j, mul_nonneg hK.le (Real.sqrt_nonneg _), ?_, ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt hS.le, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← hf2 j, ← mul_pow]
    exact pow_le_pow_left₀ (hw j).1 (min_le_right ..) 2
  · have hl (j : ℕ) : p j - (d / S) * (p j) ^ (2 / 3 : ℝ) ≤ w j * p j := by
      rcases le_total 1 (K * f j) with h | h
      · dsimp [w]
        rw [min_eq_left h, one_mul]
        exact sub_le_self _ (mul_nonneg (div_nonneg hd.le hS.le) (Real.rpow_nonneg (hn j) _))
      · have h' : f j ≤ d / S := by
          apply (le_div_iff₀ hS).2
          have hh := (div_le_iff₀ hd).1 (show S * f j / d ≤ 1 by simpa [K, div_mul_eq_mul_div] using h)
          linarith
        have hh := mul_le_mul_of_nonneg_right h' (Real.rpow_nonneg (hn j) (2 / 3 : ℝ))
        rw [hf3] at hh
        exact (sub_nonpos.mpr hh).trans (mul_nonneg (hw j).1 (hn j))
    have hh := sum_le_sum (s := s) (fun j _ => hl j)
    rw [sum_sub_distrib, ← mul_sum] at hh
    change (∑ j ∈ s, p j) - d / S * S ≤ _ at hh
    rw [div_mul_cancel₀ d (show S ≠ 0 from hS.ne')] at hh
    exact hh
  · change (S / d) * Real.sqrt S = S ^ (3 / 2 : ℝ) / d
    rw [Real.sqrt_eq_rpow, div_mul_eq_mul_div, mul_comm S (S ^ (1 / 2 : ℝ))]
    have hh := Real.rpow_add_one (show S ≠ 0 from hS.ne') (1/2 : ℝ)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hh
    rw [← hh]

lemma oma_upper_sums (p : Seq 1) (hn : ∀ i, 0 ≤ p i) (ha : Antitone fun i : ℕ => p i)
    (hsmall : ‖asL2 p‖ < 1/4) {d : ℝ} (hd1 : d ≤ 1/2) (m : ℕ)
    (hm : 1 - d ≤ ∑ i ∈ range m, p i) :
    0 < (∑ i ∈ range m, (p i) ^ (2 / 3 : ℝ)) ∧
      (∑ i ∈ range m, (p i) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤
        25 * (∑ i ∈ Ico 1 m, (p i) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  have hp0 : p 0 < 1/4 := by
    have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (asL2 p) 0
    change ‖p 0‖ ≤ _ at h
    rw [Real.norm_eq_abs, abs_of_nonneg (hn 0)] at h
    exact h.trans_lt hsmall
  have hp1 (j : ℕ) : p j ≤ 1 := (ha (Nat.zero_le j)).trans (hp0.le.trans (by norm_num))
  have hf (j : ℕ) : p j ≤ (p j) ^ (2 / 3 : ℝ) :=
    Real.self_le_rpow_of_le_one (hn j) (hp1 j) (by norm_num)
  have hm0 : 1 ≤ m := by
    by_contra! h
    interval_cases m
    simp at hm
    linarith
  have hsplit (f : ℕ → ℝ) : (∑ i ∈ range m, f i) = f 0 + ∑ i ∈ Ico 1 m, f i := by
    simpa using (sum_range_eq_add_Ico f hm0)
  have hS := sum_le_sum (s := range m) (fun j _ => hf j)
  constructor
  · linarith
  · let S := ∑ i ∈ Ico 1 m, (p i) ^ (2 / 3 : ℝ)
    have hS1 : (1/4 : ℝ) ≤ S := by
      have h' := (sum_le_sum (s := Ico 1 m) (fun j _ => hf j))
      rw [hsplit] at hm
      dsimp [S]
      linarith
    have hs0 : (p 0) ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one (hn 0) (hp1 0) (by norm_num)
    have hS' : (∑ i ∈ range m, (p i) ^ (2 / 3 : ℝ)) ≤ 5 * S := by
      rw [hsplit]
      change (p 0) ^ (2 / 3 : ℝ) + S ≤ 5 * S
      linarith
    have hSn : 0 ≤ S := by linarith
    have hh := Real.rpow_le_rpow (sum_nonneg (fun j _ => Real.rpow_nonneg (hn j) _)) hS' (by norm_num : 0 ≤ (3 / 2 : ℝ))
    rw [Real.mul_rpow (by norm_num : 0 ≤ (5 : ℝ)) hSn] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right oma_five (Real.rpow_nonneg hSn _))

lemma oma_upper (p : Seq 1) (hn : ∀ i, 0 ≤ p i) (ha : Antitone fun i : ℕ => p i) (hp : ‖p‖ = 1)
    (hsmall : ‖asL2 p‖ < 1/4) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ t : ℝ, (0 ≤ t ∧ 1 - ε ≤ kappa p t) ∧ t ≤ (50 / ε) * Phi (ε / 2) p := by
  let d := ε / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/2 := by dsimp [d]; linarith
  let m := sInf {j : ℕ | (∑' i : ℕ, p (j + i)) ≤ d}
  have hm : 1 - d ≤ ∑ i ∈ range m, p i := (oma_tail p hn hp d hd).1
  obtain ⟨hpos, hpow⟩ := oma_upper_sums p hn ha hsmall hd1 m hm
  obtain ⟨w, t, hw, ht, hw2, hl, hteq⟩ := oma_weight (fun j => p j) hn (range m) hd hpos
  refine ⟨t, ⟨ht, ?_⟩, ?_⟩
  · have hh := oma_test p (range m) w hw hw2 ht
    have heq : d + d = ε := by dsimp [d]; ring
    linarith
  · rw [hteq]
    change _ ≤ (50 / ε) * (∑ i ∈ Ico 1 m, (p i) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
    calc
      _ ≤ (25 * (∑ i ∈ Ico 1 m, (p i) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) / d := div_le_div_of_nonneg_right hpow hd.le
      _ = _ := by dsimp [d]; ring

lemma oma_lower (p : Seq 1) (hn : ∀ i, 0 ≤ p i) (ha : Antitone fun i : ℕ => p i) (hp : ‖p‖ = 1)
    {ε : ℝ} (he : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (hk : 1 - ε ≤ kappa p t) : Phi ε p ≤ 25 * t := by
  let m := sInf {j : ℕ | (∑' i : ℕ, p (j + i)) ≤ ε}
  change (∑ i ∈ Ico 1 m, (p i) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ _
  have hm : ∀ n < m, (∑ i ∈ range n, p i) < 1 - ε := (oma_tail p hn hp ε he).2
  refine oma_powers (fun j => p j) hn m t ht ?_ ?_
  · intro s
    have h := oma_sum p hn
    rw [← hp, ← h.tsum_eq]
    exact h.summable.sum_le_tsum s (fun j _ => hn j)
  · intro i hi
    exact oma_rank p hn ha hp ht hk i (hm i (mem_Ico.mp hi).2).le

end OMA.S_mo_332062

open OMA.S_mo_332062

theorem OMA.solution : type_of% @OMA.S_mo_332062.main := by
  refine ⟨1/4, 50, 25, 1, -1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro p hn ha hp hsmall x hcx hCx
  let ε : ℝ := 50 * x
  have he : 0 < ε := hcx.1
  have he1 : ε ≤ 1 := hcx.2
  have hx : 0 < x := by dsimp [ε] at he; linarith
  have hx25 : x ≤ 1/25 := by dsimp [ε] at he1; linarith
  have heq : ε / 2 = 25 * x := by dsimp [ε]; ring
  obtain ⟨u, hu, hule⟩ := oma_upper p hn ha hp hsmall he he1
  let s : Set ℝ := {t : ℝ | 0 ≤ t ∧ 1 - ε ≤ kappa p t}
  have hu' : u ∈ s := hu
  have hbb : BddBelow s := ⟨0, fun t ht => ht.1⟩
  have hlow : Phi ε p / 25 ≤ Psi ε p := by
    change _ ≤ sInf s
    refine le_csInf ⟨u, hu'⟩ ?_
    intro t ht
    apply (div_le_iff₀ (by norm_num : 0 < (25 : ℝ))).2
    simpa [mul_comm] using oma_lower p hn ha hp he ht.1 ht.2
  have hup : Psi ε p ≤ u := csInf_le hbb hu'
  have hPhi : 0 ≤ Phi ε p := by
    unfold Phi
    exact Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hn i) _)) _
  change x ^ (1 : ℝ) * Phi ε p ≤ Psi ε p ∧ Psi ε p ≤ x ^ (-1 : ℝ) * Phi (25*x) p
  rw [Real.rpow_one, Real.rpow_neg_one]
  constructor
  · have hh : x * Phi ε p ≤ Phi ε p / 25 := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hx25) hPhi
    exact hh.trans hlow
  · have hh : 50 / ε = x⁻¹ := by dsimp [ε]; field_simp
    rw [hh, heq] at hule
    exact hup.trans hule