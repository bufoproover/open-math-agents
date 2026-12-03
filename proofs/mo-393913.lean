import OMAStatements.S_mo_393913

open OMA.S_mo_393913 Filter MeasureTheory Set
open scoped Topology ContDiff BigOperators SchwartzMap InnerProductSpace FourierTransform
namespace Para
abbrev E := Space 1
abbrev BC := BoundedContinuousFunction E ℝ
abbrev TD := TemperedDistribution E ℂ
@[local simp] lemma td_smul_zero (c : ℂ) : c • (0:TD) = 0 := by ext1 f; change c * 0 = (0:ℂ); simp
@[local simp] lemma td_zero_smul (g : TD) : (0:ℂ) • g = 0 := by ext1 f; change 0 * g f = (0:ℂ); simp
@[local simp] lemma td_one_smul (g : TD) : (1:ℂ) • g = g := by ext1 f; change 1 * g f = g f; simp
@[local simp] lemma td_zero_add (G : TD) : (0:TD) + G = G := by ext1 f; change 0 + G f = G f; simp
lemma smoothSq : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq]
  exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
noncomputable def low (x : E) : ℝ := Real.smoothTransition ((25 - 16 * ‖x‖ ^ 2) / 16)
lemma low_one {x : E} (h : ‖x‖ ≤ 3/4) : low x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg x]
lemma low_zero {x : E} (h : 5/4 ≤ ‖x‖) : low x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [norm_nonneg x]
lemma low_smooth : ContDiff ℝ ∞ low := by
  unfold low
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_const.mul smoothSq)).div_const _)
lemma low_supp : tsupport low ⊆ Metric.closedBall 0 (5/4) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hx (low_zero h.le)
noncomputable def chi : SchwartzMap E ℝ := HasCompactSupport.toSchwartzMap (isCompact_closedBall 0 _ |>.of_isClosed_subset isClosed_closure low_supp) low_smooth
noncomputable def high (x : E) := low ((1/2 : ℝ) • x) - low x
set_option maxHeartbeats 1000000 in
lemma high_smooth : ContDiff ℝ ∞ high := by
  have h : ContDiff ℝ ∞ (fun x : E => (1/2 : ℝ) • x) := contDiff_id.const_smul _
  exact (low_smooth.comp h).sub low_smooth
lemma norm_half (x : E) : ‖(1/2 : ℝ) • x‖ = ‖x‖ / 2 := by rw [norm_smul]; norm_num; ring
lemma high_supp : tsupport high ⊆ {x : E | (3/4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5/2} := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  intro x hx
  change (3/4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5/2
  constructor
  · by_contra! h
    exact hx (sub_eq_zero.mpr ((low_one (by rw [norm_half]; linarith)).trans (low_one h.le).symm))
  · by_contra! h
    exact hx (sub_eq_zero.mpr ((low_zero (by rw [norm_half]; linarith)).trans (low_zero (by linarith)).symm))
noncomputable def phi : SchwartzMap E ℝ := HasCompactSupport.toSchwartzMap (isCompact_closedBall 0 (5/2) |>.of_isClosed_subset isClosed_closure (fun x hx => by simpa using (high_supp hx).2)) high_smooth
lemma LP_step (j : ℤ) (x : E) : scaledSymbol phi j x = scaledSymbol chi (j+1) x - scaledSymbol chi j x := by
  change low ((1/2 : ℝ) • ((2 : ℝ)^(-j) • x)) - low ((2 : ℝ)^(-j) • x) = low ((2 : ℝ) ^ (-(j+1)) • x) - low ((2 : ℝ)^(-j) • x)
  rw [smul_smul, show -(j+1) = -1 + -j by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [zpow_neg_one]
lemma LP_tend (x : E) : ∀ᶠ j : ℤ in atTop, scaledSymbol chi j x = 1 := by
  have hp : Tendsto (fun n : ℕ => (1/2 : ℝ)^n * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const ‖x‖
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 3/4)))
  apply eventually_atTop.2 ⟨(n : ℤ), fun j hj => low_one ?_⟩
  have hj0 : 0 ≤ j := le_trans (by positivity) hj
  have he := hn j.toNat (by omega)
  rw [← Int.toNat_of_nonneg hj0, norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast, ← inv_pow]
  simpa using he.le
lemma LP_bot (x : E) (hx : x ≠ 0) : ∀ᶠ j : ℤ in atBot, scaledSymbol chi j x = 0 := by
  have hp : Tendsto (fun n : ℕ => (2 : ℝ)^n * ‖x‖) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const (norm_pos_iff.mpr hx)
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hp.eventually_ge_atTop (5/4))
  apply eventually_atBot.2 ⟨-(n : ℤ), fun j hj => low_zero ?_⟩
  have hj0 : 0 ≤ -j := by omega
  have he := hn (-j).toNat (by omega)
  rwa [norm_smul, Real.norm_of_nonneg (by positivity), ← Int.toNat_of_nonneg hj0, zpow_natCast]
lemma int_tel (a b : ℤ) (hab : a ≤ b) (f : ℤ → ℝ) : ∑ j ∈ Finset.Icc a b, (f (j+1) - f j) = f (b+1) - f a := by
  have eq₁ : insert (b+1) (Finset.Icc a b) = insert a (Finset.Icc (a+1) (b+1)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have eq₂ : (Finset.Icc a b).map ((Equiv.addRight (1 : ℤ)).toEmbedding) = Finset.Icc (a+1) (b+1) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_Icc, Equiv.toEmbedding_apply]
    change (∃ i : ℤ, (a ≤ i ∧ i ≤ b) ∧ i+1 = j) ↔ _
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · exact fun h => ⟨j-1, by omega, by omega⟩
  have h := congrArg (fun s : Finset ℤ => ∑ j ∈ s, f j) eq₁
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), ← eq₂, Finset.sum_map] at h
  rw [Finset.sum_sub_distrib]
  change f (b+1) + (∑ j ∈ Finset.Icc a b, f j) = f a + (∑ j ∈ Finset.Icc a b, f (j+1)) at h
  linarith
lemma LP : IsLittlewoodPaley chi phi := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hh := low_supp hx
    simp only [Metric.mem_closedBall, dist_zero_right] at hh
    simpa [Metric.mem_ball, dist_zero_right] using (show ‖x‖ < (4/3 : ℝ) by linarith)
  · intro x hx
    have hh := high_supp hx
    exact ⟨hh.1, by linarith [hh.2]⟩
  · intro x y h
    change low x = low y ∧ high x = high y
    simp only [high, low, norm_half, h, and_self]
  · intro x
    change low x ∈ Icc (0 : ℝ) 1 ∧ (low ((1/2 : ℝ) • x) - low x) ∈ Icc (0 : ℝ) 1
    have h₁ (y : E) : low y ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    refine ⟨h₁ x, sub_nonneg.mpr ?_, by linarith [(h₁ x).1, (h₁ ((1/2 : ℝ) • x)).2]⟩
    apply Real.smoothTransition.monotone
    rw [norm_half]
    nlinarith
  · intro x
    obtain ⟨N, hN⟩ := eventually_atTop.1 (LP_tend x)
    let f := fun n : ℕ => scaledSymbol chi (n : ℤ) x
    let K : ℕ := N.toNat
    have hh (n : ℕ) (hn : K ≤ n) : f n = 1 := hN n (by dsimp [K] at hn; omega)
    have hz (n : ℕ) (hn : n ∉ Finset.range K) : scaledSymbol phi (n : ℤ) x = 0 := by
      rw [LP_step, ← Int.natCast_succ]
      change f (n+1) - f n = 0
      rw [hh _ (by simp at hn; omega), hh _ (by simpa using hn), sub_self]
    have hs : Summable (fun n : ℕ => scaledSymbol phi (n : ℤ) x) := summable_of_ne_finset_zero hz
    convert hs.hasSum using 1
    symm
    rw [tsum_eq_sum hz]
    simp_rw [LP_step, ← Int.natCast_succ]
    change (∑ n ∈ Finset.range K, (f (n+1) - f n)) = 1 - chi x
    have ht := Finset.sum_range_sub' (fun n => -f n) K
    simp only [neg_sub_neg] at ht
    rw [ht, hh K le_rfl]
    simp [f, scaledSymbol]
  · intro x hx
    obtain ⟨A, hA⟩ := eventually_atBot.1 (LP_bot x hx)
    obtain ⟨B, hB⟩ := eventually_atTop.1 (LP_tend x)
    let b := max A B
    have hz (j : ℤ) (hj : j ∉ Finset.Icc A b) : scaledSymbol phi j x = 0 := by
      rw [LP_step]
      simp only [Finset.mem_Icc, not_and_or, not_le] at hj
      have hBb : B ≤ b := le_max_right ..
      rcases hj with h | h
      · rw [hA _ (by omega), hA _ (by omega), sub_self]
      · rw [hB _ (by omega), hB _ (by omega), sub_self]
    have hs : Summable (fun j : ℤ => scaledSymbol phi j x) := summable_of_ne_finset_zero hz
    convert hs.hasSum using 1
    rw [tsum_eq_sum hz]
    simp_rw [LP_step]
    rw [int_tel A b (le_max_left ..) (fun j => scaledSymbol chi j x), hA A le_rfl, hB _ (by have := le_max_right A B; omega), sub_zero]

noncomputable def embed (g : BC) : TD := by
  let h : MemLp (fun x => (g x : ℂ)) ⊤ volume := memLp_top_of_bound (Complex.continuous_ofReal.comp g.continuous).aestronglyMeasurable ‖g‖ (Eventually.of_forall (fun x => by simpa using g.norm_coe_le_norm x))
  exact Lp.toTemperedDistribution (h.toLp _)
lemma embed_apply (g : BC) (f : SchwartzMap E ℂ) : embed g f = ∫ x, (g x : ℂ) * f x := by
  unfold embed
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (f := fun x => (g x : ℂ)) _] with x hx
  rw [hx, smul_eq_mul, mul_comm]
lemma embed_repr (g : BC) : Represents (embed g) g := by
  refine ⟨g.continuous, fun f => ⟨?_, embed_apply g f⟩⟩
  apply (f.integrable.norm.const_mul ‖g‖).mono' ((Complex.continuous_ofReal.comp g.continuous).mul f.continuous).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by simpa [norm_mul] using mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg (f x)))
lemma repr_unique {u : TD} {g h : E → ℝ} (hg : Represents u g) (hh : Represents u h) : g = h := by
  apply (Continuous.ae_eq_iff_eq volume hg.1 hh.1).mp
  apply ae_eq_of_integral_contDiff_smul_eq hg.1.locallyIntegrable hh.1.locallyIntegrable
  intro f hf hs
  let F : SchwartzMap E ℂ := (hs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  have he := (hg.2 F).2.symm.trans (hh.2 F).2
  have he' : RCLike.re (∫ x, (g x : ℂ) * F x) = RCLike.re (∫ x, (h x : ℂ) * F x) := congrArg (RCLike.re (K := ℂ)) he
  rw [← integral_re (hg.2 F).1, ← integral_re (hh.2 F).1] at he'
  simpa [show ∀ x, F x = (f x : ℂ) from fun _ => rfl, Complex.mul_re, mul_comm, smul_eq_mul] using he'
noncomputable def symbol (m : SchwartzMap E ℝ) (j : ℤ) (x : E) : ℂ := (scaledSymbol m j ((2*Real.pi) • x) : ℂ)
noncomputable def mult (m : SchwartzMap E ℝ) (j : ℤ) : TD →L[ℂ] TD := TemperedDistribution.fourierMultiplierCLM ℂ (symbol m j)
lemma cutoff_eq (m : SchwartzMap E ℝ) (j : ℤ) (u : TD) (g : BC)
    (h : mult m j u = embed g) : dyadicCutoff m j u = g := by
  classical
  have hg : Represents (mult m j u) g := h.symm ▸ embed_repr g
  unfold dyadicCutoff
  dsimp only
  rw [dif_pos ⟨(g : E → ℝ), hg⟩]
  exact repr_unique (Classical.choose_spec ⟨(g : E → ℝ), hg⟩) hg
lemma embed_real (g : BC) : IsRealDistribution (embed g) := by
  intro f hf
  change RCLike.im (embed g f) = 0
  rw [embed_apply, ← integral_im ((embed_repr g).2 f).1]
  simp [hf]
lemma eval_lim {g : ℕ → BC} {G : BC} (h : Tendsto g atTop (𝓝 G)) (x : E) : Tendsto (fun n => g n x) atTop (𝓝 (G x)) :=
  ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto G).comp h
lemma embed_limit {g : ℕ → BC} {G : BC} (C : ℝ) (hb : ∀ n, ‖g n‖ ≤ C) (h : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun n => embed (g n)) atTop (𝓝 (embed G)) := by
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
  intro f
  simp only [embed_apply]
  apply tendsto_integral_of_dominated_convergence (fun x => C * ‖f x‖)
  · intro n
    exact ((Complex.continuous_ofReal.comp (g n).continuous).mul f.continuous).aestronglyMeasurable
  · exact f.integrable.norm.const_mul C
  · intro n
    exact Eventually.of_forall (fun x => by simpa [norm_mul] using mul_le_mul_of_nonneg_right (((g n).norm_coe_le_norm x).trans (hb n)) (norm_nonneg (f x)))
  · exact Eventually.of_forall fun x => ((Complex.continuous_ofReal.tendsto (G x)).comp (eval_lim h x)).mul_const (f x)
lemma embed_add (g h : BC) : embed (g+h) = embed g + embed h := by
  ext1 f
  change embed (g+h) f = embed g f + embed h f
  simp only [embed_apply, BoundedContinuousFunction.add_apply, Complex.ofReal_add, add_mul]
  exact integral_add ((embed_repr g).2 f).1 ((embed_repr h).2 f).1
lemma embed_smul (a : ℝ) (g : BC) : embed (a • g) = (a : ℂ) • embed g := by
  ext1 f
  change embed (a • g) f = (a : ℂ) * embed g f
  simp only [embed_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  exact integral_const_mul _ _
lemma embed_zero : embed 0 = 0 := by simpa using embed_smul 0 0

noncomputable def r (n : ℕ) : ℝ := (1/2) ^ n
lemma r_pos (n : ℕ) : 0 < r n := by unfold r; positivity
lemma r_le (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma r_succ (n : ℕ) : r (n+1) = (1/2 : ℝ) * r n := by simp [r, pow_succ, mul_comm]
lemma r_zpow (n : ℕ) : r n = (2:ℝ)^(-(n:ℤ)) := by simp [r, zpow_neg, ← inv_pow]
noncomputable def p (P : SchwartzMap E ℝ) (n : ℕ) : BC := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => P (r n • x)) (P.continuous.comp (continuous_id.const_smul (r n)))
    (SchwartzMap.seminorm ℝ 0 0 P) (fun x => SchwartzMap.norm_le_seminorm ℝ P (r n • x))
lemma p_apply (P : SchwartzMap E ℝ) (n : ℕ) (x : E) : p P n x = P (r n • x) := rfl
lemma profile_bounds (P : SchwartzMap E ℝ) : ∃ M : ℝ, 0 < M ∧
    (∀ x, (1+‖x‖)*‖P x‖ ≤ M) ∧ (∀ x y, ‖P y - P x‖ ≤ M * ‖y-x‖) := by
  let D := SchwartzMap.seminorm ℝ 0 1 P
  let M := 1 + D + SchwartzMap.seminorm ℝ 0 0 P + SchwartzMap.seminorm ℝ 1 0 P
  have hD : 0 ≤ D := apply_nonneg _ _
  have h0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 P := apply_nonneg _ _
  have h1 : 0 ≤ SchwartzMap.seminorm ℝ 1 0 P := apply_nonneg _ _
  refine ⟨M, by dsimp [M]; linarith, fun x => ?_, fun x y => ?_⟩
  · rw [add_mul, one_mul]
    have hx := SchwartzMap.norm_le_seminorm ℝ P x
    have hy := SchwartzMap.le_seminorm ℝ 1 0 P x
    simp only [pow_one, norm_iteratedFDeriv_zero] at hy
    exact (add_le_add hx hy).trans (by dsimp [M]; linarith)
  · apply (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => P.differentiable z) (fun z _ => ?_) (mem_univ x) (mem_univ y))
    have hh := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ P 1 z
    rw [norm_iteratedFDeriv_one] at hh
    exact hh.trans (by dsimp [M, D]; linarith)
noncomputable def w (x : E) : ℝ := 1 / (1 + ‖x‖)
lemma w_nonneg (x : E) : 0 ≤ w x := by unfold w; positivity
lemma w_le (x : E) : w x ≤ 1 := by unfold w; rw [div_le_iff₀ (by positivity)]; linarith [norm_nonneg x]
lemma w_error (x : E) : 1 - w x ≤ ‖x‖ := by
  have h : 1 - ‖x‖ ≤ w x := (le_div_iff₀ (by positivity : 0 < 1 + ‖x‖)).2 (by nlinarith [sq_nonneg ‖x‖])
  linarith
lemma variation {P : SchwartzMap E ℝ} {M : ℝ} (hM : 0 < M)
    (hd : ∀ x, (1+‖x‖)*‖P x‖ ≤ M) (hl : ∀ x y, ‖P y - P x‖ ≤ M * ‖y-x‖) (x : E) :
    ‖P ((1/2 : ℝ) • x) - P x‖ ≤ 7*M*(w ((1/2 : ℝ) • x) - w x) := by
  let s := ‖x‖
  let y := (1/2 : ℝ) • x
  have hs : 0 ≤ s := norm_nonneg x
  have h₁ : 0 < 1+s := by linarith
  have h₂ : 0 < 1+s/2 := by linarith
  have hy : ‖y‖ = s/2 := norm_half x
  have hyx : ‖y-x‖ = s/2 := by
    have he : y-x = ((1/2 : ℝ) - 1) • x := by rw [sub_smul, one_smul]
    rw [he, norm_smul]
    change |(1/2 : ℝ)-1| * s = s/2
    norm_num <;> ring
  change ‖P y - P x‖ ≤ 7*M*(w y - w x)
  unfold w
  rw [hy]
  change _ ≤ 7*M*(1/(1+s/2) - 1/(1+s))
  have frac : 1/(1+s/2) - 1/(1+s) = (s/2)/((1+s/2)*(1+s)) := by field_simp <;> ring
  rw [frac, ← mul_div_assoc, le_div_iff₀ (mul_pos h₂ h₁)]
  by_cases h : s ≤ 1
  · have a := hl x y
    rw [hyx] at a
    have H : (1+s/2)*(1+s) ≤ 3 := calc
      _ ≤ ((1:ℝ)+1/2)*(1+1) := by gcongr
      _ = _ := by norm_num
    calc
      _ ≤ (M*(s/2))*3 := mul_le_mul a H (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hM.le hs]
  · have a := hd x
    have b := hd y
    rw [hy] at b
    calc
      _ ≤ (‖P y‖ + ‖P x‖)*((1+s/2)*(1+s)) := mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
      _ = ((1+s/2)*‖P y‖)*(1+s) + ((1+s)*‖P x‖)*(1+s/2) := by ring
      _ ≤ M*(1+s) + M*(1+s/2) := by gcongr
      _ ≤ _ := by have hmul := mul_nonneg hM.le (show 0 ≤ s - 1 by linarith); nlinarith
noncomputable def part (P : SchwartzMap E ℝ) (a : ℕ → ℝ) (k N : ℕ) : BC :=
  ∑ i ∈ Finset.range N, (a (k+i) - a (k+i+1)) • p P (k+i)
lemma part_add (P : SchwartzMap E ℝ) (a : ℕ → ℝ) (k N M : ℕ) :
    part P a k (N+M) = part P a k N + part P a (k+N) M := by
  simp only [part, Finset.sum_range_add, Nat.add_assoc]
noncomputable def err (P : SchwartzMap E ℝ) (a : ℕ → ℝ) (k N : ℕ) (x : E) : ℝ :=
  ∑ i ∈ Finset.range N, a (k+i+1) * (p P (k+i+1) x - p P (k+i) x)
lemma part_by (P : SchwartzMap E ℝ) (a : ℕ → ℝ) (k N : ℕ) (x : E) :
    part P a k N x = a k * p P k x - a (k+N) * p P (k+N) x + err P a k N x := by
  induction N with
  | zero => simp [part, err]
  | succ N ih =>
    have H : part P a k (N+1) x = part P a k N x + (a (k+N) - a (k+N+1))*p P (k+N) x := by
      simp [part, Finset.sum_range_succ, smul_eq_mul]
    rw [H, ih]
    simp only [err, Finset.sum_range_succ, ← Nat.add_assoc]
    ring
lemma p_bound {P : SchwartzMap E ℝ} {M : ℝ} (hd : ∀ x, (1+‖x‖)*‖P x‖ ≤ M) (n : ℕ) (x : E) : ‖p P n x‖ ≤ M := by
  rw [p_apply]
  exact (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg (r n • x)))).trans (hd _)
lemma err_bound {P : SchwartzMap E ℝ} {a : ℕ → ℝ} {M : ℝ} (hM : 0 < M)
    (hd : ∀ x, (1+‖x‖)*‖P x‖ ≤ M) (hl : ∀ x y, ‖P y - P x‖ ≤ M * ‖y-x‖)
    (ha : Antitone fun n => |a n|) (k N : ℕ) (x : E) : ‖err P a k N x‖ ≤ (|a k| * (7*M))*(1 - w (r k • x)) := by
  have bb (n : ℕ) : ‖p P (n+1) x - p P n x‖ ≤ 7*M*(w (r (n+1) • x) - w (r n • x)) := by
    simpa only [p_apply, r_succ, mul_smul] using variation hM hd hl (r n • x)
  unfold err
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range N, (|a k| * (7*M))*(w (r (k+i+1) • x) - w (r (k+i) • x)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Real.norm_eq_abs (a (k+i+1)), mul_assoc]
      exact mul_le_mul (ha (by omega)) (bb _) (norm_nonneg _) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have ht := Finset.sum_range_sub' (fun i => -w (r (k+i) • x)) N
      simp only [neg_sub_neg, ← Nat.add_assoc, Nat.add_zero] at ht
      rw [ht]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (w_le _) _) (mul_nonneg (abs_nonneg _) (by positivity))
lemma part_bound {P : SchwartzMap E ℝ} {a : ℕ → ℝ} {M : ℝ} (hM : 0 < M)
    (hd : ∀ x, (1+‖x‖)*‖P x‖ ≤ M) (hl : ∀ x y, ‖P y - P x‖ ≤ M * ‖y-x‖)
    (ha : Antitone fun n => |a n|) (k N : ℕ) : ‖part P a k N‖ ≤ 9*M*|a k| := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg (by norm_num) hM.le) (abs_nonneg _) : 0 ≤ 9*M*|a k|)).2
  intro x
  have hh (n : ℕ) (hn : k ≤ n) : ‖a n * p P n x‖ ≤ |a k| * M := by
    rw [norm_mul, Real.norm_eq_abs (a n)]
    exact mul_le_mul (ha hn) (p_bound hd n x) (norm_nonneg _) (abs_nonneg _)
  have he := (err_bound hM hd hl ha k N x).trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (by positivity)) (sub_le_self _ (w_nonneg _)))
  rw [part_by]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (hh k le_rfl) (hh _ (by omega)))) he).trans ?_)
  ring_nf
  rfl
lemma part_cauchy {P : SchwartzMap E ℝ} {a : ℕ → ℝ} {M : ℝ} (hM : 0 < M)
    (hd : ∀ x, (1+‖x‖)*‖P x‖ ≤ M) (hl : ∀ x y, ‖P y - P x‖ ≤ M * ‖y-x‖)
    (ha : Antitone fun n => |a n|) (hlim : Tendsto (fun n => |a n|) atTop (𝓝 0)) (k : ℕ) : CauchySeq (part P a k) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((by simpa using hlim.const_mul (9*M) : Tendsto (fun n => 9*M*|a n|) atTop (𝓝 0)).eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [part_add, dist_eq_norm, add_sub_cancel_left]
  exact (part_bound hM hd hl ha _ _).trans_lt (hN _ (by omega))
lemma scale_contract (k : ℕ) (x : E) : ‖r k • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (r_pos k).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (r_le k)
lemma p_close {P : SchwartzMap E ℝ} {M : ℝ} (hM : 0 ≤ M) (hl : ∀ x y, ‖P y - P x‖ ≤ M * ‖y-x‖) (k : ℕ) (x : E) : ‖p P k x - P 0‖ ≤ M*‖x‖ := by
  rw [p_apply]
  have h := hl 0 (r k • x)
  rw [sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (scale_contract k x) hM)
lemma tails {P : SchwartzMap E ℝ} {a : ℕ → ℝ} {M : ℝ} (hM : 0 < M)
    (hd : ∀ x, (1+‖x‖)*‖P x‖ ≤ M) (hl : ∀ x y, ‖P y - P x‖ ≤ M * ‖y-x‖)
    (ha : Antitone fun n => |a n|) (hlim : Tendsto (fun n => |a n|) atTop (𝓝 0)) :
    ∃ T : ℕ → BC, ∀ k, Tendsto (fun N => embed (part P a k N)) atTop (𝓝 (embed (T k))) ∧
      ‖T k‖ ≤ 9*M*|a k| ∧ ∀ x, ‖T k x - a k * P 0‖ ≤ |a k| * (8*M)*‖x‖ := by
  have H k := cauchySeq_tendsto_of_complete (part_cauchy hM hd hl ha hlim k)
  choose T hT using H
  refine ⟨T, fun k => ⟨embed_limit _ (part_bound hM hd hl ha k) (hT k), le_of_tendsto (hT k).norm (Eventually.of_forall (part_bound hM hd hl ha k)), fun x => ?_⟩⟩
  have hz : Tendsto (fun N => a (k+N)*p P (k+N) x) atTop (𝓝 0) := by
    have ht : Tendsto (fun N => |a (k+N)| * M) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.add_comm] using ((hlim.comp (tendsto_add_atTop_nat k)).mul_const M)
    apply squeeze_zero_norm _ ht
    intro N
    rw [norm_mul, Real.norm_eq_abs (a (k+N))]
    exact mul_le_mul_of_nonneg_left (p_bound hd _ _) (abs_nonneg _)
  have hh := ((eval_lim (hT k) x).add hz).sub_const (a k*p P k x)
  have he' : ‖T k x - a k * p P k x‖ ≤ |a k| * (7*M)*‖x‖ := by
    have hh' : Tendsto (fun N => ‖part P a k N x + a (k+N)*p P (k+N) x - a k*p P k x‖) atTop (𝓝 ‖T k x - a k*p P k x‖) := by simpa only [add_zero] using hh.norm
    apply le_of_tendsto hh'
    refine Eventually.of_forall fun N => ?_
    rw [part_by, show a k * p P k x - a (k+N) * p P (k+N) x + err P a k N x + a (k+N) * p P (k+N) x - a k * p P k x = err P a k N x by ring]
    exact (err_bound hM hd hl ha k N x).trans (mul_le_mul_of_nonneg_left ((w_error _).trans (scale_contract k x)) (mul_nonneg (abs_nonneg _) (by positivity)))
  have hf : ‖a k * p P k x - a k * P 0‖ ≤ |a k| * (M*‖x‖) := by
    rw [← mul_sub, norm_mul, Real.norm_eq_abs (a k)]
    exact mul_le_mul_of_nonneg_left (p_close hM.le hl k x) (abs_nonneg _)
  rw [show T k x - a k * P 0 = (T k x - a k * p P k x) + (a k * p P k x - a k * P 0) by ring]
  exact (norm_add_le _ _).trans ((add_le_add he' hf).trans_eq (by ring))

lemma dimE : Module.finrank ℝ E = 1 := by simp [E, Space]
noncomputable def base (x : E) : ℝ := expNegInvGlue ((2*Real.pi)^2 * ‖x‖^2 - (5/4)^2) * expNegInvGlue ((3/2)^2 - (2*Real.pi)^2 * ‖x‖^2)
lemma pospi : 0 < 2 * Real.pi := by positivity
lemma base_supp {x : E} (h : base x ≠ 0) : (5/4 : ℝ) < (2*Real.pi)*‖x‖ ∧ (2*Real.pi)*‖x‖ < 3/2 := by
  unfold base at h
  have hh := mul_ne_zero_iff.mp h
  have h₁ : 0 < (2*Real.pi)^2 * ‖x‖^2 - (5/4)^2 := lt_of_not_ge (fun hn => hh.1 (expNegInvGlue.zero_of_nonpos hn))
  have h₂ : 0 < (3/2)^2 - (2*Real.pi)^2 * ‖x‖^2 := lt_of_not_ge (fun hn => hh.2 (expNegInvGlue.zero_of_nonpos hn))
  rw [← mul_pow] at h₁ h₂
  constructor <;> nlinarith [mul_nonneg pospi.le (norm_nonneg x)]
lemma base_ct : ContDiff ℝ ∞ base := by
  unfold base
  exact (expNegInvGlue.contDiff.comp ((contDiff_const.mul smoothSq).sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_const.mul smoothSq)))
noncomputable def freq : SchwartzMap E ℂ := HasCompactSupport.toSchwartzMap
    ((isCompact_closedBall 0 ((3/2) / (2*Real.pi))).of_isClosed_subset isClosed_closure (closure_minimal (by
      intro x hx
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (le_div_iff₀ pospi).2 (by have h := (base_supp (by simpa [Function.mem_support] using hx : base x ≠ 0)).2; linarith)) Metric.isClosed_closedBall))
    (Complex.ofRealCLM.contDiff.comp base_ct)
lemma freq_apply (x : E) : freq x = (base x : ℂ) := rfl
lemma base_pos : ∃ x : E, 0 < base x := by
  obtain ⟨x, hx⟩ := exists_norm_eq (E := E) (div_nonneg (by norm_num : (0:ℝ) ≤ 11/8) pospi.le)
  refine ⟨x, mul_pos (expNegInvGlue.pos_of_pos ?_) (expNegInvGlue.pos_of_pos ?_)⟩ <;> rw [← mul_pow, hx, mul_div_cancel₀ _ pospi.ne'] <;> norm_num
noncomputable def profileC : SchwartzMap E ℂ := 𝓕⁻ freq
noncomputable def profile : SchwartzMap E ℝ := profileC.postcompCLM Complex.reCLM
lemma profile_apply (x : E) : profile x = (profileC x).re := rfl
lemma real_profile (x : E) : (profile x : ℂ) = profileC x := by
  rw [profile_apply]
  suffices h : (profileC x).im = 0 by exact Complex.ext (by simp) (by simp [h])
  unfold profileC
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  let F := fun y : E => Complex.exp ((↑(2*Real.pi*⟪y,x⟫_ℝ)) * Complex.I) • freq y
  change (∫ y, F y).im = 0
  have hh : (∫ y : E, F (-y)) = ∫ y, F y := by simpa using Measure.integral_comp_smul volume F (-1)
  have hconj (y : E) : F (-y) = starRingEnd ℂ (F y) := by
    dsimp only [F]
    rw [freq_apply, freq_apply, show base (-y) = base y by simp [base], smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    congr 2
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    simp
  simp_rw [hconj] at hh
  rw [integral_conj] at hh
  have h := congrArg Complex.im hh
  simp at h
  linarith
lemma integral_pos_ct {f : E → ℝ} (hc : Continuous f) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) {x : E} (h : 0 < f x) : 0 < ∫ x, f x := by
  apply (integral_pos_iff_support_of_nonneg hn hi).2
  refine (IsOpen.measure_pos volume ?_ ⟨x, ne_of_gt h⟩)
  exact hc.isOpen_preimage _ isOpen_ne
lemma profile_pos : 0 < profile 0 := by
  rw [profile_apply]
  unfold profileC
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, freq_apply, integral_complex_ofReal, Complex.ofReal_re]
  have hb : Integrable base := by
    simpa [freq_apply, Function.comp_def] using Complex.reCLM.integrable_comp freq.integrable
  have hne (x : E) : 0 ≤ base x := mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  obtain ⟨x, hx⟩ := base_pos
  exact integral_pos_ct base_ct.continuous hb hne hx
noncomputable def scaleEquiv (r : ℝ) (hr : r ≠ 0) : E ≃L[ℝ] E where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := by simp [smul_smul, hr]
  right_inv x := by simp [smul_smul, hr]
  map_add' x y := smul_add _ _ _
  map_smul' c x := by simp [smul_smul, mul_comm]
  continuous_toFun := continuous_id.const_smul r
  continuous_invFun := continuous_id.const_smul r⁻¹
noncomputable def scaleC (r : ℝ) (hr : r ≠ 0) (g : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleEquiv r hr) g
lemma scaleC_apply (r : ℝ) (hr : r ≠ 0) (g : SchwartzMap E ℂ) (x : E) : scaleC r hr g x = g (r • x) := rfl
lemma Fourier_scale (r : ℝ) (hr : 0 < r) (g : SchwartzMap E ℂ) (x : E) :
    (𝓕 (scaleC r hr.ne' g)) x = r⁻¹ • (𝓕 g) (r⁻¹ • x) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  let F := fun y : E => Complex.exp ((↑(-2*Real.pi*⟪y,r⁻¹ • x⟫_ℝ)) * Complex.I) • g y
  have hh := Measure.integral_comp_smul_of_nonneg volume F r (hR := hr.le)
  rw [dimE, pow_one] at hh
  rw [← hh]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hh' : ⟪r • y, r⁻¹ • x⟫_ℝ = ⟪y,x⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  simp [F, hh', scaleC_apply]
lemma symbol_temp (m : SchwartzMap E ℝ) (j : ℤ) : Function.HasTemperateGrowth (symbol m j) := by
  have h : (fun x : E => ((2:ℝ)^(-j)*(2*Real.pi)) • x).HasTemperateGrowth := by fun_prop
  unfold symbol scaledSymbol
  simpa only [← mul_smul, Function.comp_def, Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasTemperateGrowth.comp (m.hasTemperateGrowth.comp h)
lemma scale_norm (j : ℤ) (n : ℕ) (x : E) :
    ‖(2:ℝ)^(-j) • ((2*Real.pi) • x)‖ = (2:ℝ)^(- (j+(n:ℤ))) * ((2*Real.pi)*‖(r n)⁻¹ • x‖) := by
  simp only [norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^(-j)), Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.pi), Real.norm_of_nonneg (inv_nonneg.mpr (r_pos n).le)]
  rw [r_zpow, ← zpow_neg, neg_neg, neg_add, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  have h : (2:ℝ)^(-(n:ℤ)) * (2:ℝ)^(n:ℤ) = 1 := by rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; simp
  calc
    _ = (2:ℝ)^(-j) * (2*Real.pi*‖x‖) * 1 := by ring
    _ = _ := by rw [← h]; ring
lemma low_spec (j : ℤ) (n : ℕ) (x : E) (hx : (5/4 : ℝ) < (2*Real.pi)*‖(r n)⁻¹ • x‖ ∧ (2*Real.pi)*‖(r n)⁻¹ • x‖ < 3/2) :
    scaledSymbol chi j ((2*Real.pi) • x) = if 0 < j+(n:ℤ) then 1 else 0 := by
  change low ((2:ℝ)^(-j) • ((2*Real.pi) • x)) = _
  split_ifs with hj
  · apply low_one
    rw [scale_norm j n x]
    have h : (2:ℝ)^(-(j+(n:ℤ))) ≤ 1/2 := by
      have hh := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show -(j+(n:ℤ)) ≤ -1 by omega)
      norm_num at hh ⊢
      exact hh
    exact (mul_le_mul h hx.2.le (by linarith [hx.1]) (by norm_num)).trans (by norm_num)
  · apply low_zero
    rw [scale_norm j n x]
    have h := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show (0:ℤ) ≤ -(j+(n:ℤ)) by omega)
    rw [zpow_zero] at h
    calc
      _ ≤ 1 * ((2*Real.pi)*‖(r n)⁻¹ • x‖) := by linarith [hx.1]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
lemma high_spec (j : ℤ) (n : ℕ) (x : E) (hx : (5/4 : ℝ) < (2*Real.pi)*‖(r n)⁻¹ • x‖ ∧ (2*Real.pi)*‖(r n)⁻¹ • x‖ < 3/2) :
    scaledSymbol phi j ((2*Real.pi) • x) = if j+(n:ℤ) = 0 then 1 else 0 := by
  rw [LP_step, low_spec _ _ _ hx, low_spec _ _ _ hx]
  split_ifs <;> norm_num <;> omega
lemma op_block (n : ℕ) (m : SchwartzMap E ℝ) (j : ℤ) (b : ℝ)
    (he : ∀ x, ((5/4 : ℝ) < (2*Real.pi)*‖(r n)⁻¹ • x‖ ∧ (2*Real.pi)*‖(r n)⁻¹ • x‖ < 3/2) → scaledSymbol m j ((2*Real.pi) • x) = b) :
    mult m j (embed (p profile n)) = (b:ℂ) • embed (p profile n) := by
  let S := scaleC (r n) (r_pos n).ne' profileC
  have hS : embed (p profile n) = SchwartzMap.toTemperedDistributionCLM E ℂ volume S := by
    ext1 f
    rw [embed_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply (volume : Measure E) S f]
    congr 1
    funext x
    rw [p_apply, real_profile, smul_eq_mul, mul_comm]
    rfl
  unfold mult
  rw [hS, TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq (symbol_temp _ _), ← map_smul]
  congr 1
  rw [SchwartzMap.fourierMultiplierCLM_apply]
  have eq : SchwartzMap.smulLeftCLM ℂ (symbol m j) (𝓕 S) = (b:ℂ) • (𝓕 S) := by
    ext1 x
    rw [SchwartzMap.smulLeftCLM_apply_apply (symbol_temp _ _), smul_apply]
    have hF : (𝓕 S) x = (r n)⁻¹ • freq ((r n)⁻¹ • x) := by
      unfold S
      rw [Fourier_scale _ (r_pos n)]
      simp [profileC]
    rw [hF]
    by_cases hx : base ((r n)⁻¹ • x) = 0
    · simp [freq_apply, hx]
    · rw [show symbol m j x = (b:ℂ) by unfold symbol; rw [he _ (base_supp hx)]]
  rw [eq]
  change FourierTransform.fourierInvCLM ℂ (SchwartzMap E ℂ) ((b:ℂ) • (𝓕 S)) = _
  rw [map_smul]
  simp
lemma embed_part (P : SchwartzMap E ℝ) (a : ℕ → ℝ) (k N : ℕ) : embed (part P a k N) = ∑ i ∈ Finset.range N, ((a (k+i)-a (k+i+1):ℝ):ℂ) • embed (p P (k+i)) := by
  induction N with
  | zero => simp [part, embed_zero]
  | succ N ih => simp only [part, Finset.sum_range_succ] at ih ⊢; rw [embed_add, ih, embed_smul]
lemma mult_tail {P : SchwartzMap E ℝ} {a : ℕ → ℝ} {T : ℕ → BC}
    (hlim : ∀ k, Tendsto (fun N => embed (part P a k N)) atTop (𝓝 (embed (T k))))
    (L : TD →L[ℂ] TD) (k : ℕ) (hm : ∀ n, L (embed (p P n)) = if k ≤ n then embed (p P n) else 0) :
    L (embed (T 0)) = embed (T k) := by
  have h := (L.continuous.tendsto _).comp ((hlim 0).comp (tendsto_add_atTop_nat k))
  apply tendsto_nhds_unique h
  apply (hlim k).congr'
  apply Eventually.of_forall
  intro N
  change embed (part P a k N) = L (embed (part P a 0 (N+k)))
  simp only [embed_part, Nat.zero_add, map_sum, map_smul, hm]
  rw [Nat.add_comm N k, Finset.sum_range_add]
  have hz : (∑ x ∈ Finset.range k, ((a x-a (x+1):ℝ):ℂ) • (if k ≤ x then embed (p P x) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by simpa using hi), td_smul_zero]
  rw [hz, td_zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (by omega)]
lemma mult_single {P : SchwartzMap E ℝ} {a : ℕ → ℝ} {T : ℕ → BC}
    (hlim : ∀ k, Tendsto (fun N => embed (part P a k N)) atTop (𝓝 (embed (T k))))
    (L : TD →L[ℂ] TD) (k : ℕ) (hm : ∀ n, L (embed (p P n)) = if n = k then embed (p P n) else 0) :
    L (embed (T 0)) = ((a k-a (k+1):ℝ):ℂ) • embed (p P k) := by
  have h := (L.continuous.tendsto _).comp (hlim 0)
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  apply eventually_atTop.2
  refine ⟨k+1, fun N hN => ?_⟩
  change _ = L (embed (part P a 0 N))
  simp only [embed_part, Nat.zero_add, map_sum, map_smul, hm]
  rw [Finset.sum_eq_single k, if_pos rfl]
  · intro i _ hi; rw [if_neg hi, td_smul_zero]
  · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
lemma mult_zero {P : SchwartzMap E ℝ} {a : ℕ → ℝ} {T : ℕ → BC}
    (hlim : ∀ k, Tendsto (fun N => embed (part P a k N)) atTop (𝓝 (embed (T k))))
    (L : TD →L[ℂ] TD) (hm : ∀ n, L (embed (p P n)) = 0) : L (embed (T 0)) = 0 := by
  have h := (L.continuous.tendsto _).comp (hlim 0)
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  apply Eventually.of_forall
  intro N
  change 0 = L (embed (part P a 0 N))
  simp [embed_part, hm]
lemma low_cut {a : ℕ → ℝ} {T : ℕ → BC}
    (hlim : ∀ k, Tendsto (fun N => embed (part profile a k N)) atTop (𝓝 (embed (T k)))) (j : ℤ) :
    dyadicCutoff chi j (embed (T 0)) = T (1-j).toNat := by
  apply cutoff_eq
  apply mult_tail hlim
  intro n
  rw [op_block n chi j _ (low_spec j n)]
  have H : 0 < j+(n:ℤ) ↔ (1-j).toNat ≤ n := by omega
  by_cases h : 0 < j+(n:ℤ)
  · simp only [if_pos h, if_pos (H.mp h), Complex.ofReal_one, td_one_smul]
  · simp only [if_neg h, if_neg (mt H.mpr h), Complex.ofReal_zero, td_zero_smul]
lemma high_cut {a : ℕ → ℝ} {T : ℕ → BC}
    (hlim : ∀ k, Tendsto (fun N => embed (part profile a k N)) atTop (𝓝 (embed (T k)))) (n : ℕ) :
    dyadicCutoff phi (-(n:ℤ)) (embed (T 0)) = ((a n-a (n+1)) • p profile n : BC) := by
  apply cutoff_eq
  rw [embed_smul]
  apply mult_single hlim
  intro k
  rw [op_block k phi _ _ (high_spec _ k)]
  have H : -(n:ℤ)+(k:ℤ) = 0 ↔ k = n := by omega
  by_cases h : -(n:ℤ)+(k:ℤ) = 0
  · simp only [if_pos h, if_pos (H.mp h), Complex.ofReal_one, td_one_smul]
  · simp only [if_neg h, if_neg (mt H.mpr h), Complex.ofReal_zero, td_zero_smul]
lemma high_cut_zero {a : ℕ → ℝ} {T : ℕ → BC}
    (hlim : ∀ k, Tendsto (fun N => embed (part profile a k N)) atTop (𝓝 (embed (T k)))) {j : ℤ} (hj : 0 < j) :
    dyadicCutoff phi j (embed (T 0)) = (0 : BC) := by
  apply cutoff_eq
  rw [embed_zero]
  apply mult_zero hlim
  intro n
  rw [op_block n phi _ _ (high_spec _ n)]
  simp [show j+(n:ℤ) ≠ 0 by omega]
lemma inSh {a : ℕ → ℝ} {T : ℕ → BC} {M : ℝ}
    (hlim : ∀ k, Tendsto (fun N => embed (part profile a k N)) atTop (𝓝 (embed (T k))))
    (hB : ∀ k, ‖T k‖ ≤ 9*M*|a k|) (ha : Tendsto (fun n => |a n|) atTop (𝓝 0)) : InSh chi (embed (T 0)) := by
  unfold InSh
  have ht : Tendsto (fun j : ℤ => (1-j).toNat) atBot atTop := by
    refine tendsto_atTop.2 fun n => eventually_atBot.2 ⟨1-(n:ℤ), fun j hj => ?_⟩
    omega
  have H : Tendsto (fun j : ℤ => ENNReal.ofReal (9*M*|a (1-j).toNat|)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ((by simpa using ha.const_mul (9*M) : Tendsto (fun n => 9*M*|a n|) atTop (𝓝 0)).comp ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => bot_le)
  intro j
  change eLpNorm (dyadicCutoff chi j (embed (T 0))) ⊤ volume ≤ ENNReal.ofReal (9*M*|a (1-j).toNat|)
  rw [low_cut hlim, eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ((T _).norm_coe_le_norm x).trans (hB _))

noncomputable def A (n : ℕ) : ℝ := (Real.sqrt ((n:ℝ)+1))⁻¹
noncomputable def sgn (n : ℕ) : ℝ := (-1)^n
noncomputable def a (n : ℕ) : ℝ := sgn n * A n
lemma A_pos (n : ℕ) : 0 < A n := by unfold A; positivity
lemma A_anti : Antitone A := by
  intro n m h
  exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ h))
lemma A_limit : Tendsto A atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  unfold A
  simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hh)
lemma sgn_sq (n : ℕ) : sgn n * sgn n = 1 := by simp [sgn, ← mul_pow]
lemma sgn_abs (n : ℕ) : |sgn n| = 1 := by simp [sgn, abs_pow]
lemma sgn_add (n : ℕ) : sgn (n+1) = -sgn n := by simp [sgn, pow_succ]
lemma sgn_add2 (n : ℕ) : sgn (n+2) = sgn n := by rw [show n+2 = (n+1)+1 by omega, sgn_add, sgn_add, neg_neg]
lemma a_abs (n : ℕ) : |a n| = A n := by simp [a, sgn, abs_mul, abs_pow, abs_of_pos (A_pos n)]
lemma A_sq (n : ℕ) : A n * A n = 1 / ((n:ℝ)+1) := by
  rw [A, ← mul_inv, ← pow_two, Real.sq_sqrt (by positivity), one_div]
lemma divergence (b : ℤ → ℝ) (C : ℝ) (hC : 0 < C) (hb : ∀ j, 0 ≤ b j)
    (hb' : ∀ n : ℕ, C * (1 / ((n:ℝ)+3)) ≤ b (-(n:ℤ))) (L : ℝ)
    (hl : Tendsto (fun p : ℤ × ℤ => ∑ j ∈ Finset.Icc p.1 p.2, b j) (atBot ×ˢ atTop) (𝓝 L)) : False := by
  have ht : Tendsto (fun n : ℕ => (n:ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (-(n:ℤ), (n:ℤ))) atTop (atBot ×ˢ atTop) := (tendsto_neg_atTop_atBot.comp ht).prodMk ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hl.comp hu).eventually (gt_mem_nhds (show L < L+1 by linarith)))
  have bound (k : ℕ) : (∑ i ∈ Finset.range k, 1 / ((i:ℝ)+3)) ≤ (L+1)/C := by
    rw [le_div_iff₀ hC, mul_comm, Finset.mul_sum]
    apply (Finset.sum_le_sum fun i _ => hb' i).trans
    let e : ℕ ↪ ℤ := ⟨fun n => -(n:ℤ), fun a b h => by change -(a:ℤ) = -(b:ℤ) at h; omega⟩
    have hs : (Finset.range k).map e ⊆ Finset.Icc (-(max k N:ℕ):ℤ) (max k N:ℕ) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
      simp only [Finset.mem_Icc]
      change (-(↑(max k N):ℤ) ≤ -(i:ℤ)) ∧ (-(i:ℤ) ≤ ↑(max k N))
      simp only [Finset.mem_range] at hi
      omega
    change (∑ i ∈ Finset.range k, b (e i)) ≤ _
    rw [← Finset.sum_map]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hb j)).trans (hN (max k N) (le_max_right ..)).le
  have hh := summable_of_sum_range_le (fun n : ℕ => show 0 ≤ 1 / ((n:ℝ)+3) by positivity) bound
  have H : Summable (fun n : ℕ => 1 / (n:ℝ)) := (summable_nat_add_iff 3).1 (by simpa [Nat.cast_add] using hh)
  have pp := Real.summable_nat_rpow.mp (by simpa [Real.rpow_neg_one, one_div] using H : Summable fun n : ℕ => (n:ℝ) ^ (-1:ℝ))
  norm_num at pp
lemma test_exists (δ : ℝ) (hδ : 0 < δ) : ∃ f : SchwartzMap E ℝ, 0 < (∫ x, f x) ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≠ 0 → ‖x‖ < δ) := by
  let b : ContDiffBump (0:E) := ⟨δ/2, δ, by positivity, by linarith⟩
  let f := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hb : ∀ x, 0 ≤ f x := fun x => b.nonneg
  have hh : f 0 = 1 := b.one_of_mem_closedBall (by simp [b, show 0 ≤ δ/2 by positivity])
  refine ⟨f, integral_pos_ct f.continuous f.integrable hb (by rw [hh]; norm_num), hb, ?_⟩
  intro x hx
  have hx' : x ∈ Function.support b := hx
  rw [b.support_eq] at hx'
  simpa [b, Metric.mem_ball] using hx'
lemma product_integrable (g h : BC) (f : SchwartzMap E ℝ) : Integrable (fun x => g x*h x*f x) := by
  apply (f.integrable.norm.const_mul (‖g‖ * ‖h‖)).mono' ((g.continuous.mul h.continuous).mul f.continuous).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change |g x*h x*f x| ≤ (‖g‖ * ‖h‖) * |f x|
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (g.norm_coe_le_norm x) (h.norm_coe_le_norm x) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
lemma point_bound {T : ℕ → BC} {M : ℝ} (hM : 0 < M)
    (hl : ∀ x y, ‖profile y - profile x‖ ≤ M * ‖y-x‖)
    (hE : ∀ k x, ‖T k x - a k * profile 0‖ ≤ |a k| * (8*M)*‖x‖)
    (n : ℕ) (x : E) (hx : ‖x‖ < profile 0 / (16*M)) :
    (profile 0 ^ 2 / 4) * (1 / ((n:ℝ)+3)) ≤ T (n+2) x * (((a n-a (n+1)) • p profile n : BC) x) := by
  have hm : (8*M)*‖x‖ ≤ profile 0 / 2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 16*M)).1 hx
    linarith
  have hp' := p_close hM.le hl n x
  have hp : profile 0 / 2 ≤ p profile n x := by
    rw [Real.norm_eq_abs, abs_le] at hp'
    nlinarith [mul_nonneg hM.le (norm_nonneg x)]
  have e := hE (n+2) x
  rw [a_abs] at e
  have ee : ‖sgn n * (T (n+2) x - a (n+2)*profile 0)‖ ≤ A (n+2)*(profile 0/2) := by
    rw [norm_mul, Real.norm_eq_abs (sgn n), sgn_abs, one_mul]
    exact e.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm (A_pos _).le)
  have ea : sgn n * (T (n+2) x - a (n+2)*profile 0) = sgn n * T (n+2) x - A (n+2)*profile 0 := by
    rw [a, sgn_add2, mul_sub]
    congr 1
    calc
      _ = (sgn n * sgn n) * (A (n+2)*profile 0) := by ring
      _ = _ := by rw [sgn_sq, one_mul]
  rw [ea, Real.norm_eq_abs, abs_le] at ee
  have hT : A (n+2)*(profile 0/2) ≤ sgn n * T (n+2) x := by linarith [ee.1]
  have hc : a n-a (n+1) = sgn n * (A n+A (n+1)) := by simp only [a, sgn_add]; ring
  have hh : 1 / ((n:ℝ)+3) = A (n+2)*A (n+2) := by rw [A_sq]; push_cast; ring_nf
  rw [hh, BoundedContinuousFunction.smul_apply, smul_eq_mul, hc]
  calc
    _ = (A (n+2)*(profile 0/2)) * (A (n+2)*(profile 0/2)) := by ring
    _ ≤ (sgn n * T (n+2) x) * ((A n+A (n+1)) * p profile n x) := by
      refine mul_le_mul hT ?_ (by have := A_pos (n+2); have := profile_pos; positivity) (le_trans (by have := A_pos (n+2); have := profile_pos; positivity) hT)
      apply mul_le_mul _ hp (by have := profile_pos; positivity) (by have := A_pos n; have := A_pos (n+1); positivity)
      have := A_anti (show n ≤ n+2 by omega)
      linarith [A_pos (n+1)]
    _ = _ := by ring
end Para

open Para
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393913.main) := by
  intro h
  obtain ⟨M, hM, hd, hl⟩ := profile_bounds profile
  have ha : Tendsto (fun n => |a n|) atTop (𝓝 0) := by simpa only [a_abs] using A_limit
  obtain ⟨T, hT⟩ := tails hM hd hl (by simpa only [a_abs] using A_anti) ha
  have hlim k := (hT k).1
  have hu := inSh hlim (fun k => (hT k).2.1) ha
  obtain ⟨f, hf, hn, hs⟩ := test_exists (profile 0/(16*M)) (by have := profile_pos; positivity)
  obtain ⟨L, hL⟩ := h 1 (by omega) chi phi LP (embed (T 0)) (embed (T 0)) (embed_real _) (embed_real _) hu hu f
  let b (j : ℤ) := ∫ x, dyadicCutoff chi (j-1) (embed (T 0)) x * dyadicCutoff phi j (embed (T 0)) x * f x
  have hneg (n : ℕ) : b (-(n:ℤ)) = ∫ x, T (n+2) x * (((a n-a (n+1)) • p profile n : BC) x) * f x := by
    unfold b
    rw [low_cut hlim, high_cut hlim, show (1-(-(n:ℤ)-1)).toNat = n+2 by omega]
  have hB (n : ℕ) : ((profile 0 ^ 2 / 4) * (∫ x, f x)) * (1 / ((n:ℝ)+3)) ≤ b (-(n:ℤ)) := by
    rw [hneg, show (profile 0 ^ 2 / 4 * (∫ x, f x)) * (1 / ((n:ℝ)+3)) = ((profile 0 ^ 2 / 4) * (1 / ((n:ℝ)+3))) * (∫ x, f x) by ring, ← integral_const_mul]
    apply integral_mono (f.integrable.const_mul _) (product_integrable _ _ f)
    intro x
    by_cases hx : f x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_right (point_bound hM hl (fun k => (hT k).2.2) n x (hs x hx)) (hn x)
  have hb (j : ℤ) : 0 ≤ b j := by
    by_cases hj : 0 < j
    · unfold b
      rw [high_cut_zero hlim hj]
      simp
    · have he : j = -(Int.toNat (-j):ℤ) := by omega
      rw [he]
      exact le_trans (by positivity) (hB _)
  exact divergence b _ (by have := profile_pos; positivity) hb hB L hL
