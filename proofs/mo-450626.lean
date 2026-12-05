import OMAStatements.S_mo_450626

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators

namespace OMA.Path450626

noncomputable abbrev scaledPartialCount {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ)
    (n k : ℕ) (ω : Ω) : ℝ := OMA.S_mo_450626.score X s n ω k

noncomputable def hit (t x : ℝ) : ℝ := (Iic t).indicator (fun _ => 1) x
noncomputable def drift (t : ℝ) : ℝ := 1 - Real.exp (-t)
noncomputable def pref (x : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, hit t (x i)

lemma hit_eq (t x : ℝ) : hit t x = if x ≤ t then 1 else 0 := by
  classical
  simp [hit, Set.indicator_apply]

lemma hit_mono (x : ℝ) {a b : ℝ} (h : a ≤ b) : hit a x ≤ hit b x := by
  rw [hit_eq, hit_eq]
  split_ifs <;> linarith

lemma law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hid : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (ht : ∀ (k : ℕ) (x : ℝ), 0 ≤ x →
      (μ {ω | x < X k ω}).toReal = Real.exp (-x))
    (t : ℝ) (ht0 : 0 ≤ t) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => pref (fun k => X k ω) t n / (n : ℝ))
      atTop (nhds (drift t)) := by
  classical
  let A : Set Ω := {ω | t < X 0 ω}
  let Y (k : ℕ) : Ω → ℝ := hit t ∘ X k
  have hA : MeasurableSet A := measurableSet_lt measurable_const (hm 0)
  have hφ : Measurable (hit t) := measurable_const.indicator measurableSet_Iic
  have hform : Y 0 = Aᶜ.indicator (1 : Ω → ℝ) := by
    funext ω
    rw [Set.indicator_apply]
    simp [Y, hit_eq, A, not_lt]
  have hint : Integrable (Y 0) μ := by
    rw [hform]
    exact (integrable_const (1 : ℝ)).indicator hA.compl
  have hI : (∫ ω, Y 0 ω ∂μ) = drift t := by
    rw [hform, integral_indicator_one hA.compl, probReal_compl_eq_one_sub hA]
    exact congrArg (fun x : ℝ => 1 - x) (ht 0 t ht0)
  rw [← hI]
  apply strong_law_ae_real Y hint
  · intro i j hij
    exact (hi.indepFun hij).comp hφ hφ
  · intro i
    exact (hid i).comp hφ

lemma count_step {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n k : ℕ) (ω : Ω) :
    scaledPartialCount X s n (k+1) ω = scaledPartialCount X s n k ω +
      hit (s + scaledPartialCount X s n k ω) (X k ω) / (n : ℝ) := by
  rw [hit_eq]
  let a := OMA.S_mo_450626.score X s n ω k
  change a + (if X k ω ≤ s + a then (1 : ℝ) / n else 0) =
    a + (if X k ω ≤ s + a then (1 : ℝ) else 0) / n
  by_cases h : X k ω ≤ s + a
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, zero_div]

lemma count_bounds {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    0 ≤ scaledPartialCount X s n b ω - scaledPartialCount X s n a ω ∧
      scaledPartialCount X s n b ω - scaledPartialCount X s n a ω ≤ ((b : ℝ) - a) / n := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    have h := ih (by omega)
    rw [count_step X s n k ω]
    have hinc : 0 ≤ hit (s + scaledPartialCount X s n k ω) (X k ω) ∧
        hit (s + scaledPartialCount X s n k ω) (X k ω) ≤ 1 := by
      rw [hit_eq]
      split <;> norm_num
    have h₀ := div_nonneg hinc.1 (Nat.cast_nonneg n)
    have h₁ := div_le_div_of_nonneg_right hinc.2 (Nat.cast_nonneg (α := ℝ) n)
    constructor
    · linarith [h.1]
    · rw [Nat.cast_succ, show (↑k + 1 - ↑a : ℝ) = (↑k - ↑a) + 1 by ring, add_div]
      linarith [h.2]

lemma count_block {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) (l u : ℝ)
    (hl : l ≤ scaledPartialCount X s n a ω) (hu : scaledPartialCount X s n b ω ≤ u) :
    (pref (fun i => X i ω) (s+l) b - pref (fun i => X i ω) (s+l) a) / n ≤
      scaledPartialCount X s n b ω - scaledPartialCount X s n a ω ∧
    scaledPartialCount X s n b ω - scaledPartialCount X s n a ω ≤
    (pref (fun i => X i ω) (s+u) b - pref (fun i => X i ω) (s+u) a) / n := by
  unfold pref
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    have huk : scaledPartialCount X s n k ω ≤ u := by
      have h := (count_bounds X s n ω (Nat.le_succ k) hb).1
      linarith
    have hlk : l ≤ scaledPartialCount X s n k ω := by
      have h := (count_bounds X s n ω hak (by omega)).1
      linarith
    have h := ih (by omega) huk
    have h₁ := div_le_div_of_nonneg_right (hit_mono (X k ω) (add_le_add_right (a := s) hlk))
      (Nat.cast_nonneg (α := ℝ) n)
    have h₂ := div_le_div_of_nonneg_right (hit_mono (X k ω) (add_le_add_right (a := s) huk))
      (Nat.cast_nonneg (α := ℝ) n)
    rw [count_step X s n k ω]
    simp only [Finset.sum_range_succ, add_sub_right_comm _ _ (∑ i ∈ Finset.range a, _), add_div]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

noncomputable def ratio (m n : ℕ) : ℝ := (↑(n / m : ℕ) : ℝ) / n

lemma ratio_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ratio m n ≤ 1 / (m : ℝ) ∧ 1 / (m : ℝ) - 1 / (n : ℝ) ≤ ratio m n := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (↑(n / m) : ℝ) * m + (↑(n % m) : ℝ) = n := by
    rw [mul_comm]
    exact_mod_cast (Nat.div_add_mod n m)
  have hmod : (↑(n % m) : ℝ) < m := by exact_mod_cast Nat.mod_lt n hm
  have hnon : (0 : ℝ) ≤ ↑(n % m) := by positivity
  unfold ratio
  constructor
  · apply (div_le_div_iff₀ hnR hmR).2
    linarith
  · apply (le_div_iff₀ hnR).2
    have h₁ : (1 / (m : ℝ) * n) * m = n := by field_simp
    have h₂ : (1 / (n : ℝ)) * n = 1 := by field_simp
    rw [sub_mul, h₂]
    apply le_of_mul_le_mul_right _ hmR
    rw [sub_mul, h₁, one_mul]
    linarith

lemma inv_lim : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h

lemma ratio_lim {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => ratio m (n + 1)) atTop (nhds (1 / (m : ℝ))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using ((tendsto_const_nhds (x := (1 / (m : ℝ)))).sub inv_lim)) tendsto_const_nhds
    (fun n => (ratio_bound hm (Nat.succ_pos n)).2)
    (fun n => (ratio_bound hm (Nat.succ_pos n)).1)

lemma index_lim {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    Tendsto (fun n : ℕ => (n + 1) / m * j) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b * m)] with n hn
  calc
    b ≤ (n + 1) / m := (Nat.le_div_iff_mul_le hm).2 (by omega)
    _ ≤ (n + 1) / m * j := Nat.le_mul_of_pos_right _ hj

noncomputable def block (x : ℕ → ℝ) (t : ℝ) (m j n : ℕ) : ℝ :=
  (pref x t (n / m * (j + 1)) - pref x t (n / m * j)) / n

lemma block_lim (x : ℕ → ℝ) (t : ℝ) {m : ℕ} (hm : 0 < m) (j : ℕ)
    (h : Tendsto (fun k : ℕ => pref x t k / (k : ℝ)) atTop (nhds (drift t))) :
    Tendsto (fun n : ℕ => block x t m j (n+1)) atTop (nhds (drift t / m)) := by
  have hp (i : ℕ) : Tendsto (fun n : ℕ => pref x t ((n + 1) / m * i) / ((n+1 : ℕ) : ℝ))
      atTop (nhds ((i : ℝ) * (1 / (m : ℝ)) * drift t)) := by
    by_cases hi : i = 0
    · subst i
      simp [pref]
    have hi' : 0 < i := Nat.pos_of_ne_zero hi
    have hl := (tendsto_const_nhds (x := (i : ℝ))).mul (ratio_lim hm)
    have hlim := hl.mul (h.comp (index_lim hm hi'))
    refine hlim.congr' ?_
    filter_upwards [(tendsto_atTop.1 (index_lim hm hi')) 1] with n hn
    have hne : (↑((n + 1) / m * i) : ℝ) ≠ 0 := by
      exact_mod_cast (show (n+1)/m*i ≠ 0 by omega)
    simp only [Function.comp_apply, ratio]
    rw [show (↑i : ℝ) * (↑((n+1)/m : ℕ) / ↑(n+1 : ℕ)) =
      ↑((n+1)/m*i : ℕ) / ↑(n+1 : ℕ) by push_cast; ring, mul_comm]
    exact div_mul_div_cancel₀ hne
  have hd := (hp (j + 1)).sub (hp j)
  convert hd using 1
  · ext n
    exact sub_div _ _ _
  · congr 1
    push_cast
    ring

lemma drift_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ drift a := by
  unfold drift
  have h : Real.exp (-a) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
  simpa using (sub_nonneg.mpr (by simpa using h) : 0 ≤ 1 - Real.exp (-a))

lemma drift_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    drift b - drift a ≤ b - a := by
  have hd : 0 ≤ 1 - Real.exp (-(b-a)) := drift_nonneg (sub_nonneg.mpr hab)
  have he : Real.exp (-a) ≤ 1 := sub_nonneg.mp (drift_nonneg ha)
  have hh : 1 - Real.exp (-(b-a)) ≤ b-a := by linarith [Real.add_one_le_exp (-(b-a))]
  calc
    drift b - drift a = Real.exp (-a) * (1 - Real.exp (-(b-a))) := by
      rw [drift, drift, mul_sub, mul_one, ← Real.exp_add, show -a + -(b-a) = -b by ring]
      ring
    _ ≤ 1 * (1 - Real.exp (-(b-a))) := mul_le_mul_of_nonneg_right he hd
    _ ≤ b-a := by simpa using hh

noncomputable def euler (s : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => euler s m j + drift (s + euler s m j) / m

lemma euler_nonneg {s : ℝ} (hs : 0 ≤ s) (m j : ℕ) : 0 ≤ euler s m j := by
  induction j with
  | zero => rfl
  | succ j ih => exact add_nonneg ih (div_nonneg (drift_nonneg (add_nonneg hs ih)) (Nat.cast_nonneg _))

noncomputable def err (m j : ℕ) : ℝ := (2 / (m : ℝ)) * ((1 + 1 / (m : ℝ)) ^ j - 1)

lemma err_nonneg (m j : ℕ) : 0 ≤ err m j := by
  unfold err
  apply mul_nonneg (by positivity)
  exact sub_nonneg.mpr (one_le_pow₀ (by simp) (n := j))

lemma err_succ (m j : ℕ) :
    err m (j+1) = err m j + err m j / m + 2 / (m : ℝ) / m := by
  simp only [err, pow_succ, div_eq_mul_inv]
  ring

lemma err_bound {m : ℕ} (hm : 0 < m) : err m m ≤ (2 * Real.exp 1) / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hh : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
    calc
      (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (1 / (m : ℝ))) m
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  unfold err
  calc
    _ ≤ (2 / (m : ℝ)) * Real.exp 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

noncomputable def lower (s : ℝ) (m j : ℕ) : ℝ := max 0 (euler s m j - err m j)
noncomputable def upper (s : ℝ) (m j : ℕ) : ℝ := euler s m j + err m j + 1 / (m : ℝ)

lemma approx {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) {s : ℝ} (hs : 0 ≤ s)
    {m : ℕ} (hm : 0 < m)
    (hL : ∀ j, Tendsto (fun n : ℕ => block (fun i => X i ω) (s + lower s m j) m j (n+1))
      atTop (nhds (drift (s + lower s m j) / m)))
    (hU : ∀ j, Tendsto (fun n : ℕ => block (fun i => X i ω) (s + upper s m j) m j (n+1))
      atTop (nhds (drift (s + upper s m j) / m)))
    (j : ℕ) (hj : j ≤ m) :
    ∀ᶠ n : ℕ in atTop,
      |scaledPartialCount X s (n+1) ((n+1)/m*j) ω - euler s m j| ≤ err m j := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let δ : ℝ := 1 / (m : ℝ) / m
  have hd : 0 < δ := by positivity
  induction j with
  | zero => simp [scaledPartialCount, OMA.S_mo_450626.score, euler, err]
  | succ j ih =>
    have hlow := (hL j).eventually (eventually_gt_nhds
      (show drift (s + lower s m j) / m - δ < drift (s + lower s m j) / m by linarith))
    have hupp := (hU j).eventually (eventually_lt_nhds
      (show drift (s + upper s m j) / m < drift (s + upper s m j) / m + δ by linarith))
    filter_upwards [ih (by omega), hlow, hupp] with n hn hl hu
    let N := n + 1
    let a := N / m * j
    let b := N / m * (j + 1)
    let C := fun k => scaledPartialCount X s N k ω
    have hab : a ≤ b := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hb : b ≤ N := (Nat.mul_le_mul_left _ hj).trans (Nat.div_mul_le_self _ _)
    change |C a - euler s m j| ≤ err m j at hn
    change |C b - euler s m (j+1)| ≤ err m (j+1)
    have hca : 0 ≤ C a := by
      simpa [C, scaledPartialCount, OMA.S_mo_450626.score] using
        (count_bounds X s N ω (Nat.zero_le a) (hab.trans hb)).1
    have hn' := abs_le.mp hn
    have hla : lower s m j ≤ C a := max_le hca (by linarith [hn'.1])
    have hbu : C b ≤ upper s m j := by
      have hh := (count_bounds X s N ω hab hb).2
      have hlen : ((b : ℝ) - a) / N = ratio m N := by
        simp only [a, b, ratio, Nat.cast_mul, Nat.cast_succ]
        congr 1
        ring
      rw [hlen] at hh
      unfold upper
      have hr := (ratio_bound hm (Nat.succ_pos n)).1
      change C b - C a ≤ ratio m N at hh
      linarith [hn'.2]
    have hblock := count_block X s N ω hab hb _ _ hla hbu
    have hbl : block (fun i => X i ω) (s + lower s m j) m j N ≤ C b - C a := hblock.1
    have hbu' : C b - C a ≤ block (fun i => X i ω) (s + upper s m j) m j N := hblock.2
    have hE := euler_nonneg hs m j
    have hErr := err_nonneg m j
    have hle : lower s m j ≤ euler s m j := max_le hE (by linarith)
    have hdiff := le_max_right (0 : ℝ) (euler s m j - err m j)
    have hdl := drift_step (show 0 ≤ s + lower s m j from add_nonneg hs (le_max_left _ _))
      (show s + lower s m j ≤ s + euler s m j by linarith)
    have hstep : 0 ≤ 1 / (m : ℝ) := by positivity
    have hdu := drift_step (add_nonneg hs hE)
      (show s + euler s m j ≤ s + upper s m j by unfold upper; linarith)
    have hdl' : drift (s + euler s m j) / m - drift (s + lower s m j) / m ≤ err m j / m := by
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hmR.le
      change euler s m j - err m j ≤ lower s m j at hdiff
      linarith
    have hdu' : drift (s + upper s m j) / m - drift (s + euler s m j) / m ≤ err m j / m + δ := by
      rw [← sub_div, show err m j / (m : ℝ) + δ = (err m j + 1 / (m : ℝ)) / m by simp [δ, add_div]]
      apply div_le_div_of_nonneg_right _ hmR.le
      unfold upper at hdu ⊢
      linarith
    have hδ : (2 / (m : ℝ)) / m = δ + δ := by dsimp [δ]; ring
    change drift (s + lower s m j) / m - δ < block (fun i => X i ω) (s + lower s m j) m j N at hl
    change block (fun i => X i ω) (s + upper s m j) m j N < drift (s + upper s m j) / m + δ at hu
    rw [euler, err_succ, hδ, abs_le]
    constructor <;> linarith [hn'.1, hn'.2]

lemma finish {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) (s : ℝ)
    (h : ∀ m : ℕ, 0 < m → ∀ᶠ n : ℕ in atTop,
        |scaledPartialCount X s (n+1) ((n+1)/m*m) ω - euler s m m| ≤ err m m) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => scaledPartialCount X s (n+1) (n+1) ω) atTop (nhds L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((8 * Real.exp 1) / ε)
  have hmR : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm0 : 0 < m := by exact_mod_cast hmR
  have herr : err m m < ε / 4 := by
    apply (err_bound hm0).trans_lt
    apply (div_lt_iff₀ hmR).2
    have hh := (div_lt_iff₀ hε).1 hm
    linarith
  have hsmall : ∀ᶠ n : ℕ in atTop, (m : ℝ) / ((n+1 : ℕ) : ℝ) < ε / 4 := by
    have hlim : Tendsto (fun n : ℕ => (m : ℝ) / ((n+1 : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x := (m : ℝ))).mul inv_lim)
    exact hlim.eventually (eventually_lt_nhds (by linarith))
  have hev : ∀ᶠ n : ℕ in atTop, |scaledPartialCount X s (n+1) (n+1) ω - euler s m m| < ε / 2 := by
    filter_upwards [h m hm0, hsmall] with n hn hsn
    let N := n+1
    let a := N / m * m
    have ha : a ≤ N := Nat.div_mul_le_self _ _
    have hc := count_bounds X s N ω ha (le_refl N)
    have hlen : (↑N : ℝ) - ↑a < m := by
      have he : a + N % m = N := by dsimp [a]; rw [mul_comm]; exact Nat.div_add_mod _ _
      have he' : (↑a : ℝ) + ↑(N % m) = ↑N := by exact_mod_cast he
      have hr : (↑(N % m) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm0
      linarith
    have hbd := (div_lt_div_iff_of_pos_right (show (0 : ℝ) < N by exact_mod_cast Nat.succ_pos n)).2 hlen
    change |scaledPartialCount X s N a ω - euler s m m| ≤ err m m at hn
    have hh := abs_le.mp hn
    rw [abs_lt]
    constructor <;> linarith [hc.1, hc.2, hh.1, hh.2]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, ?_⟩
  intro i hi j hj
  rw [Real.dist_eq, abs_lt]
  have hi' := abs_lt.mp (hN i hi)
  have hj' := abs_lt.mp (hN j hj)
  exact ⟨by linarith [hi'.1, hj'.2], by linarith [hi'.2, hj'.1]⟩

end OMA.Path450626

open OMA.Path450626

theorem OMA.solution : type_of% @OMA.S_mo_450626.main := by
  intro Ω mΩ μ p X hm hi hid ht s hs
  have hL : ∀ᵐ ω ∂μ, ∀ m j : ℕ,
      Tendsto (fun n : ℕ => pref (fun i => X i ω) (s + lower s m j) n / (n : ℝ))
        atTop (nhds (drift (s + lower s m j))) := by
    simp only [ae_all_iff]
    intro m j
    exact law μ X hm hi hid ht _ (add_nonneg hs (le_max_left _ _))
  have hU : ∀ᵐ ω ∂μ, ∀ m j : ℕ,
      Tendsto (fun n : ℕ => pref (fun i => X i ω) (s + upper s m j) n / (n : ℝ))
        atTop (nhds (drift (s + upper s m j))) := by
    simp only [ae_all_iff]
    intro m j
    exact law μ X hm hi hid ht _ (add_nonneg hs (add_nonneg
      (add_nonneg (euler_nonneg hs m j) (err_nonneg m j)) (by positivity)))
  filter_upwards [hL, hU] with ω hωL hωU
  obtain ⟨L, hlim⟩ := finish X ω s (fun m hm0 => approx X ω hs hm0
    (fun j => block_lim _ _ hm0 j (hωL m j)) (fun j => block_lim _ _ hm0 j (hωU m j)) m le_rfl)
  exact ⟨L, (tendsto_add_atTop_iff_nat 1).1 hlim⟩
