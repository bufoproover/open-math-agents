import OMAStatements.S_mo_379467

namespace OMA.BorelAux
open Filter Polynomial Finset
open scoped Topology BigOperators ContDiff

noncomputable def cutoff (x : ℝ) : ℝ := Real.smoothTransition ((4 - x ^ 2) / 3)
lemma cutoff_cd : ContDiff ℝ ∞ cutoff := by unfold cutoff; fun_prop
lemma cutoff_small {x : ℝ} (h : |x| ≤ 1) : cutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have := (abs_le.mp h).1
  have := (abs_le.mp h).2
  nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ 1 + x by linarith)]
lemma cutoff_large {x : ℝ} (h : 2 ≤ |x|) : cutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs x]

noncomputable def weight (x : ℝ) := cutoff (x / 2) - cutoff x
lemma weight_cd : ContDiff ℝ ∞ weight := by
  unfold weight
  exact (cutoff_cd.comp (by fun_prop)).sub cutoff_cd
lemma weight_zero {x : ℝ} (h : |x| < 1 ∨ 4 < |x|) : weight x = 0 := by
  unfold weight
  rcases h with h | h
  · rw [cutoff_small (by rw [abs_div]; norm_num; linarith), cutoff_small h.le, sub_self]
  · rw [cutoff_large (by rw [abs_div]; norm_num; linarith), cutoff_large (by linarith), sub_self]

noncomputable def node (i : ℕ) := ((i : ℝ) + 1)⁻¹
lemma node_pos (i : ℕ) : 0 < node i := by unfold node; positivity
lemma node_le (i : ℕ) : node i ≤ 1 := by
  unfold node
  apply inv_le_one_of_one_le₀
  linarith [Nat.cast_nonneg (α := ℝ) i]
lemma node_inj : Function.Injective node := by
  intro i k h
  exact_mod_cast add_right_cancel (inv_injective h)
lemma poly_cd (p : ℝ[X]) : ContDiff ℝ ∞ (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a => simp only [eval_monomial]; fun_prop
noncomputable def kern (m i : ℕ) (x : ℝ) :=
  weight x * (Lagrange.basis (range (m+1)) node i).eval x
lemma kern_cd (m i : ℕ) : ContDiff ℝ ∞ (kern m i) :=
  weight_cd.mul (poly_cd _)
lemma kern_zero {m i j : ℕ} {x : ℝ} (h : |x| < 1 ∨ 4 < |x|) :
    iteratedDeriv j (kern m i) x = 0 := by
  have ho : IsOpen {x : ℝ | |x| < 1 ∨ 4 < |x|} :=
    (isOpen_lt continuous_abs continuous_const).union (isOpen_lt continuous_const continuous_abs)
  have he : kern m i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [ho.mem_nhds h] with y hy
    simp [kern, weight_zero hy]
  simpa using he.iteratedDeriv_eq j

lemma kern_pow {m k : ℕ} (hk : k ≤ m) (x : ℝ) :
    ∑ i ∈ range (m+1), kern m i x * node i ^ k = weight x * x ^ k := by
  have he : (X : ℝ[X]) ^ k = Lagrange.interpolate (range (m+1)) node (fun i => node i ^ k) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ node_inj.injOn
    · simpa only [degree_X_pow, card_range, Nat.cast_withBot, WithBot.coe_lt_coe] using (show k < m+1 by omega)
    · intro i hi
      simp
  have hv := congrArg (Polynomial.eval x) he
  simp only [eval_pow, eval_X, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at hv
  rw [hv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold kern
  ring

lemma order_lt (j : ℕ) : (j : ℕ∞ω) < ∞ := by exact_mod_cast (ENat.natCast_lt_top j)
lemma kern_bdd (m : ℕ) : ∃ C : ℝ, ∀ j ≤ m, ∀ x : ℝ,
    ∑ i ∈ range (m+1), |iteratedDeriv j (kern m i) x| ≤ C := by
  have hb : ∀ j, ∃ C : ℝ, ∀ x : ℝ, ∑ i ∈ range (m+1), |iteratedDeriv j (kern m i) x| ≤ C := by
    intro j
    let g := fun x : ℝ => ∑ i ∈ range (m+1), |iteratedDeriv j (kern m i) x|
    have hg : Continuous g := continuous_finsetSum _ fun i _ =>
      ((kern_cd m i).continuous_iteratedDeriv j (order_lt j).le).abs
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hg : IsCompact (g '' Set.Icc (-4) 4)).bddAbove
    use max C 0
    intro x
    by_cases hx : x ∈ Set.Icc (-4 : ℝ) 4
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · have hlt : 4 < |x| := lt_of_not_ge (by simpa [abs_le] using hx)
      simp only [kern_zero (Or.inr hlt), abs_zero, sum_const_zero]
      exact le_max_right _ _
  choose C hC using hb
  refine ⟨(range (m+1)).sup' ⟨0, by simp⟩ C, fun j hj x => (hC j x).trans ?_⟩
  exact Finset.le_sup' C (mem_range.mpr (by omega))

noncomputable def scale (n : ℕ) : ℝ := 2 ^ n
noncomputable def rad (n : ℕ) : ℝ := (1/2) ^ n
lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
lemma rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity
lemma scale_rad (n : ℕ) : scale n * rad n = 1 := by
  rw [scale, rad, ← mul_pow]; norm_num
lemma rad_mono : Antitone rad := by
  intro n m h
  rw [rad, rad, show (1/2 : ℝ) = (2:ℝ)⁻¹ by norm_num, inv_pow, inv_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_right₀ (by norm_num) h)
lemma rad_lim : Tendsto rad atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma scale_lim : Tendsto scale atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
lemma schedule : ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧ ∀ᶠ n in atTop,
    ∀ j ≤ d n, ∀ x : ℝ, ∑ i ∈ range (d n+1), |iteratedDeriv j (kern (d n) i) x| ≤ scale n := by
  classical
  choose C hC using kern_bdd
  let d (n : ℕ) := Nat.findGreatest (fun m => C m ≤ scale n) n
  have ev (m : ℕ) : ∀ᶠ n in atTop, m ≤ n ∧ C m ≤ scale n :=
    (eventually_ge_atTop m).and (scale_lim.eventually_ge_atTop (C m))
  refine ⟨d, tendsto_atTop.2 (fun m => (ev m).mono (fun n hn => Nat.le_findGreatest hn.1 hn.2)), ?_⟩
  filter_upwards [ev 0] with n hn j hj x
  exact (hC _ j hj x).trans (Nat.findGreatest_spec (P := fun m => C m ≤ scale n) hn.1 hn.2)

noncomputable def sample (n i : ℕ) : ℝ := rad n * node i
noncomputable def kernel (d : ℕ → ℕ) (n i : ℕ) (x : ℝ) := kern (d n) i (scale n * x)
lemma kernel_cd (d : ℕ → ℕ) (n i : ℕ) : ContDiff ℝ ∞ (kernel d n i) :=
  (kern_cd _ _).comp (by fun_prop)
lemma kernel_deriv (d : ℕ → ℕ) (n i j : ℕ) (x : ℝ) :
    iteratedDeriv j (kernel d n i) x = scale n ^ j * iteratedDeriv j (kern (d n) i) (scale n * x) :=
  congrFun (iteratedDeriv_comp_const_mul ((kern_cd _ _).of_le (order_lt j).le) (scale n)) x
lemma scale_abs (n : ℕ) (x : ℝ) : |scale n * x| = scale n * |x| := by
  rw [abs_mul, abs_of_pos (scale_pos n)]
lemma small_scale {n K : ℕ} {x : ℝ} (hn : n ≤ K) (hx : |x| < rad K) : |scale n * x| < 1 := by
  rw [scale_abs, ← scale_rad n]
  exact mul_lt_mul_of_pos_left (hx.trans_le (rad_mono hn)) (scale_pos n)
lemma large_scale {n M : ℕ} {x : ℝ} (hn : M ≤ n) (hx : 4 * rad M < |x|) : 4 < |scale n * x| := by
  have h := mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left (rad_mono hn) (by norm_num : (0:ℝ) ≤ 4)).trans_lt hx) (scale_pos n)
  rwa [mul_left_comm, scale_rad, mul_one, ← scale_abs] at h
lemma kernel_zero (d : ℕ → ℕ) (n i j : ℕ) {x : ℝ} (h : |scale n * x| < 1 ∨ 4 < |scale n * x|) :
    iteratedDeriv j (kernel d n i) x = 0 := by rw [kernel_deriv, kern_zero h, mul_zero]
lemma large_radius {x : ℝ} (hx : x ≠ 0) : ∃ M : ℕ, 4 * rad M < |x| := by
  obtain ⟨M,hM⟩ := (rad_lim.eventually_lt_const (show 0 < |x|/4 by positivity)).exists
  exact ⟨M, by linarith⟩

lemma telescoping (M : ℕ) (x : ℝ) :
    ∑ n ∈ range M, weight (scale n * x) = cutoff (x/2) - cutoff (scale M * x / 2) := by
  induction M with
  | zero => simp [scale]
  | succ M ih =>
    rw [sum_range_succ, ih, weight, show scale (M+1) * x / 2 = scale M * x by unfold scale; rw [pow_succ]; ring]
    ring
lemma scalar_reproduce (d : ℕ → ℕ) {K M k : ℕ} (hd : ∀ n ≥ K, k ≤ d n)
    {x : ℝ} (hx : |x| < rad K) (hM : 4 * rad M < |x|) :
    (∑ n ∈ range M, ∑ i ∈ range (d n+1), kernel d n i x * sample n i ^ k) = x^k := by
  have hw : ∀ n : ℕ, (∑ i ∈ range (d n+1), kernel d n i x * sample n i ^ k) =
      weight (scale n * x) * x^k := by
    intro n
    by_cases hn : K ≤ n
    · calc
        _ = rad n ^ k * (∑ i ∈ range (d n+1), kern (d n) i (scale n * x) * node i ^ k) := by
          rw [mul_sum]; apply sum_congr rfl; intro i hi; simp only [kernel, sample, mul_pow]; ring
        _ = _ := by
          rw [kern_pow (hd n hn), mul_pow]
          calc
            _ = (scale n * rad n)^k * (weight (scale n * x) * x^k) := by rw [mul_pow]; ring
            _ = _ := by simp [scale_rad]
    · have hz := weight_zero (Or.inl (small_scale (not_le.mp hn).le hx))
      simp [kernel, kern, hz]
  simp_rw [hw, ← sum_mul, telescoping]
  rw [cutoff_small, cutoff_large, sub_zero, one_mul]
  · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := large_scale le_rfl hM
    linarith
  · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hr : rad K ≤ 1 := by simpa [rad] using rad_mono (Nat.zero_le K)
    linarith

lemma iter_sum (f : ℕ → ℝ → ℝ) (s : Finset ℕ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, iteratedDeriv j (f i) x :=
  iteratedDeriv_fun_sum (fun i _ => (hf i).contDiffAt.of_le (order_lt j).le)
lemma scalar_deriv_reproduce (d : ℕ → ℕ) {K M k : ℕ} (hd : ∀ n ≥ K, k ≤ d n)
    {x : ℝ} (hx : |x| < rad K) (hM : 4 * rad M < |x|) (j : ℕ) :
    (∑ n ∈ range M, ∑ i ∈ range (d n+1), iteratedDeriv j (kernel d n i) x * sample n i ^ k) =
      iteratedDeriv j (fun y : ℝ => y^k) x := by
  have he : (fun y => ∑ n ∈ range M, ∑ i ∈ range (d n+1), kernel d n i y * sample n i ^ k) =ᶠ[𝓝 x]
      (fun y : ℝ => y^k) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx,
      (isOpen_lt continuous_const continuous_abs).mem_nhds hM] with y hy hy'
    exact scalar_reproduce d hd hy hy'
  have hr := he.iteratedDeriv_eq j
  rw [iter_sum] at hr
  · have hi : ∀ n : ℕ, iteratedDeriv j (fun y => ∑ i ∈ range (d n+1), kernel d n i y * sample n i ^ k) x =
        ∑ i ∈ range (d n+1), iteratedDeriv j (kernel d n i) x * sample n i ^ k := by
      intro n
      rw [iter_sum]
      · simp only [iteratedDeriv_mul_const_field]
      · intro i
        exact (kernel_cd d n i).mul contDiff_const
    simpa only [hi] using hr
  · intro n
    apply ContDiff.sum
    intro i hi
    exact (kernel_cd d n i).mul contDiff_const

lemma rad_sum (M : ℕ) : (∑ n ∈ range M, rad n) = 2 - 2 * rad M := by
  induction M with
  | zero => norm_num [rad]
  | succ M ih =>
    rw [sum_range_succ, ih, show rad (M+1) = rad M * (1/2) by simp only [rad, pow_succ]]
    ring
lemma cancel_scale (n j : ℕ) : scale n ^ j * scale n * rad n ^ (j+4) = rad n ^ 3 := by
  calc
    _ = (scale n ^ (j+1) * rad n ^ (j+1)) * rad n ^ 3 := by
      rw [show j+4 = (j+1)+3 by omega, pow_add (rad n), pow_succ (scale n)]
      ring
    _ = _ := by rw [← mul_pow, scale_rad, one_pow, one_mul]
lemma small_ne (r : ℝ) (h : 0 < r) : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < r ∧ t ≠ 0 := by
  have hh : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < r := by
    apply IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const)
    simpa using h
  exact (hh.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 from self_mem_nhdsWithin)
lemma near_bound {P : ℝ → Prop} (h : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), P t) :
    ∃ r > 0, ∀ t : ℝ, 0 < |t| → |t| < r → P t := by
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨r, hr, fun t ht htr => hh ⟨?_, ?_⟩⟩
  · simpa [Real.dist_eq] using htr
  · simpa using (abs_pos.mp ht)
lemma real_run (f : ℝ → ℝ) (h : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ) :
    Tendsto (slope (iteratedDeriv j f) x) (𝓝[≠] x) (𝓝 (iteratedDeriv (j+1) f x)) := by
  rw [iteratedDeriv_succ]
  exact ((h.differentiable_iteratedDeriv j (order_lt j)) x).hasDerivAt.tendsto_slope

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma seminorm_sum (p : Seminorm ℝ V) (s : Finset ℕ) (a : ℕ → V) :
    p (∑ i ∈ s, a i) ≤ ∑ i ∈ s, p (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)
lemma slope_congr {f g : ℝ → V} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    slope f x =ᶠ[𝓝[≠] x] slope g x := by
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
  simp only [slope_def_module, h.eq_of_nhds, hy]

noncomputable def block (d : ℕ → ℕ) (f : ℝ → V) (j n : ℕ) (x : ℝ) : V :=
  ∑ i ∈ range (d n+1), iteratedDeriv j (kernel d n i) x • f (sample n i)
noncomputable def trunc (d : ℕ → ℕ) (f : ℝ → V) (j M : ℕ) (x : ℝ) : V :=
  ∑ n ∈ range M, block d f j n x
noncomputable def assemble (d : ℕ → ℕ) (f : ℝ → V) (v : ℕ → V) (j : ℕ) (x : ℝ) : V :=
  if x = 0 then v j else ∑ᶠ n, block d f j n x
lemma assemble_eq (d : ℕ → ℕ) (f : ℝ → V) (v : ℕ → V) (j M : ℕ) {x : ℝ}
    (hx : 4 * rad M < |x|) : assemble d f v j x = trunc d f j M x := by
  have hn : x ≠ 0 := by
    intro h; simp [h] at hx; linarith [rad_pos M]
  rw [assemble, if_neg hn, trunc, finsum_eq_sum_of_support_subset]
  intro n hn'
  refine mem_range.mpr (lt_of_not_ge fun h => hn' ?_)
  simp [block, kernel_zero d n _ j (Or.inr (large_scale h hx))]

noncomputable def jet (w : ℕ → V) (N j : ℕ) (x : ℝ) : V :=
  ∑ k ∈ range (N+1), iteratedDeriv j (fun y : ℝ => y^k) x • w k
lemma jet_at_zero (w : ℕ → V) {N j : ℕ} (hj : j ≤ N) : jet w N j 0 = (j.factorial : ℝ) • w j := by
  unfold jet
  rw [sum_eq_single j]
  · rw [iteratedDeriv_fun_pow_zero, if_pos rfl]
  · intro k hk he
    rw [iteratedDeriv_fun_pow_zero, if_neg he.symm]
    simp
  · intro he
    exact (he (mem_range.mpr (by omega))).elim

lemma trunc_reproduce (d : ℕ → ℕ) (w : ℕ → V) (N j : ℕ) {K M : ℕ} (hd : ∀ n ≥ K, N ≤ d n)
    {x : ℝ} (hx : |x| < rad K) (hM : 4 * rad M < |x|) :
    trunc d (jet w N 0) j M x = jet w N j x := by
  unfold trunc block jet
  simp only [iteratedDeriv_zero, smul_sum, smul_smul]
  calc
    _ = ∑ n ∈ range M, ∑ k ∈ range (N+1), ∑ i ∈ range (d n+1),
          (iteratedDeriv j (kernel d n i) x * sample n i ^ k) • w k := by
      apply sum_congr rfl
      intro n hn
      rw [Finset.sum_comm]
    _ = ∑ k ∈ range (N+1), ∑ n ∈ range M, ∑ i ∈ range (d n+1),
          (iteratedDeriv j (kernel d n i) x * sample n i ^ k) • w k := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      simp_rw [← Finset.sum_smul]
      rw [scalar_deriv_reproduce d (fun n hn => (show k ≤ N by simpa using hk).trans (hd n hn)) hx hM j]

lemma block_estimate (p : Seminorm ℝ V) (d : ℕ → ℕ) (r : ℝ → V) (j n : ℕ) (x : ℝ)
    (hb : ∀ y, ∑ i ∈ range (d n+1), |iteratedDeriv j (kern (d n) i) y| ≤ scale n)
    (hr : ∀ i, p (r (sample n i)) ≤ rad n ^ (j+4)) :
    p (block d r j n x) ≤ |x|^2 * rad n := by
  by_cases hx : |x| < rad n
  · simp only [block, kernel_zero d n _ j (Or.inl (small_scale le_rfl hx)), zero_smul, sum_const_zero, map_zero]
    exact mul_nonneg (sq_nonneg _) (rad_pos n).le
  have hp : 0 ≤ scale n ^ j := pow_nonneg (scale_pos n).le _
  calc
    p (block d r j n x) ≤ ∑ i ∈ range (d n+1), p (iteratedDeriv j (kernel d n i) x • r (sample n i)) :=
      seminorm_sum p _ _
    _ ≤ ∑ i ∈ range (d n+1), (scale n ^ j * |iteratedDeriv j (kern (d n) i) (scale n*x)|) * rad n ^ (j+4) := by
      apply sum_le_sum
      intro i hi
      rw [map_smul_eq_mul, Real.norm_eq_abs, kernel_deriv, abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (hr i) (mul_nonneg hp (abs_nonneg _))
    _ = scale n ^ j * (∑ i ∈ range (d n+1), |iteratedDeriv j (kern (d n) i) (scale n*x)|) * rad n ^ (j+4) := by
      rw [← sum_mul, ← mul_sum]
    _ ≤ scale n ^ j * scale n * rad n ^ (j+4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _) hp) (pow_nonneg (rad_pos n).le _)
    _ = rad n^3 := cancel_scale n j
    _ ≤ |x|^2 * rad n := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rad_pos n).le (le_of_not_gt hx) 2) (rad_pos n).le

lemma trunc_estimate (p : Seminorm ℝ V) (d : ℕ → ℕ) (r : ℝ → V) (j : ℕ) {K M : ℕ} {x : ℝ}
    (hx : |x| < rad K)
    (hb : ∀ n ≥ K, ∀ y, ∑ i ∈ range (d n+1), |iteratedDeriv j (kern (d n) i) y| ≤ scale n)
    (hr : ∀ n ≥ K, ∀ i, p (r (sample n i)) ≤ rad n ^ (j+4)) :
    p (trunc d r j M x) ≤ 2 * |x|^2 := by
  calc
    _ ≤ ∑ n ∈ range M, p (block d r j n x) := seminorm_sum p _ _
    _ ≤ ∑ n ∈ range M, |x|^2 * rad n := by
      apply sum_le_sum
      intro n hn
      by_cases hn' : K ≤ n
      · exact block_estimate p d r j n x (hb n hn') (hr n hn')
      · simp only [block, kernel_zero d n _ j (Or.inl (small_scale (not_le.mp hn').le hx)), zero_smul, sum_const_zero, map_zero]
        exact mul_nonneg (sq_nonneg _) (rad_pos n).le
    _ ≤ |x|^2 * 2 := by
      rw [← mul_sum, rad_sum]
      exact mul_le_mul_of_nonneg_left (by linarith [rad_pos M]) (sq_nonneg _)
    _ = _ := mul_comm _ _

lemma trunc_sub (d : ℕ → ℕ) (f g : ℝ → V) (j M : ℕ) (x : ℝ) :
    trunc d f j M x - trunc d g j M x = trunc d (fun t => f t - g t) j M x := by
  simp only [trunc, block, smul_sub, Finset.sum_sub_distrib]

variable [TopologicalSpace V] [ContinuousSMul ℝ V]
lemma tail_bound {r : ℝ → V} {N : ℕ} (h : Asymptotics.IsLittleOTVS ℝ (𝓝[≠] (0 : ℝ)) r (fun t => |t^N|))
    (p : Seminorm ℝ V) (hp : Continuous p) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), p (r t) ≤ |t|^N := by
  have ht := hp.continuousAt.tendsto.comp h.tendsto_inv_smul
  rw [map_zero] at ht
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [ht.eventually_lt_const (show (0:ℝ)<1 by norm_num), hn] with t ht hn
  have ha : 0 < |t|^N := pow_pos (abs_pos.mpr hn) _
  simp only [Function.comp_apply, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_abs, abs_pow] at ht
  apply le_of_lt
  calc
    p (r t) = |t|^N * ((|t|^N)⁻¹ * p (r t)) := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    _ < |t|^N := by simpa using mul_lt_mul_of_pos_left ht ha
lemma slope_smul {f : ℝ → ℝ} {v : ℝ} (a : V) {x : ℝ}
    (h : Tendsto (slope f x) (𝓝[≠] x) (𝓝 v)) :
    Tendsto (slope (fun t => f t • a) x) (𝓝[≠] x) (𝓝 (v • a)) := by
  refine (h.smul tendsto_const_nhds).congr fun y => ?_
  simp [slope_def_module, smul_eq_mul, sub_smul, mul_smul]

variable [IsTopologicalAddGroup V]
lemma slope_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → V) (v : ι → V) (x : ℝ)
    (h : ∀ i ∈ s, Tendsto (slope (f i) x) (𝓝[≠] x) (𝓝 (v i))) :
    Tendsto (slope (fun t => ∑ i ∈ s, f i t) x) (𝓝[≠] x) (𝓝 (∑ i ∈ s, v i)) := by
  refine (tendsto_finsetSum s h).congr fun y => ?_
  simp only [slope_def_module, ← Finset.smul_sum, ← Finset.sum_sub_distrib]
lemma trunc_run (d : ℕ → ℕ) (f : ℝ → V) (j M : ℕ) (x : ℝ) :
    Tendsto (slope (trunc d f j M) x) (𝓝[≠] x) (𝓝 (trunc d f (j+1) M x)) := by
  apply slope_sum
  intro n hn
  apply slope_sum
  intro i hi
  exact slope_smul _ (real_run _ (kernel_cd d n i) j x)
lemma assemble_run (d : ℕ → ℕ) (f : ℝ → V) (v : ℕ → V) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (slope (assemble d f v j) x) (𝓝[≠] x) (𝓝 (assemble d f v (j+1) x)) := by
  obtain ⟨M,hM⟩ := large_radius hx
  have he : assemble d f v j =ᶠ[𝓝 x] trunc d f j M := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hM] with y hy
    exact assemble_eq d f v j M hy
  rw [assemble_eq d f v (j+1) M hM]
  exact (trunc_run d f j M x).congr' (slope_congr he).symm
lemma jet_run (w : ℕ → V) (N j : ℕ) (x : ℝ) :
    Tendsto (slope (jet w N j) x) (𝓝[≠] x) (𝓝 (jet w N (j+1) x)) := by
  apply slope_sum
  intro k hk
  exact slope_smul _ (real_run _ (by fun_prop) j x)

variable [LocallyConvexSpace ℝ V]
set_option maxHeartbeats 800000 in
lemma assemble_zero_run (d : ℕ → ℕ) (f : ℝ → V) (v w : ℕ → V) (j : ℕ)
    (hv : ∀ k, (k.factorial : ℝ) • w k = v k)
    (hd : Tendsto d atTop atTop)
    (hb : ∀ᶠ n in atTop, ∀ k ≤ d n, ∀ x : ℝ,
      ∑ i ∈ range (d n+1), |iteratedDeriv k (kern (d n) i) x| ≤ scale n)
    (hf : ∀ N : ℕ, Asymptotics.IsLittleOTVS ℝ (𝓝[≠] (0 : ℝ))
      (fun t => f t - jet w N 0 t) (fun t => |t^N|)) :
    Tendsto (slope (assemble d f v j) 0) (𝓝[≠] (0 : ℝ)) (𝓝 (v (j+1))) := by
  let N := j+4
  let r := fun t => f t - jet w N 0 t
  have hp : Tendsto (slope (jet w N j) 0) (𝓝[≠] (0 : ℝ)) (𝓝 (v (j+1))) := by
    rw [← hv (j+1), ← jet_at_zero w (show j+1 ≤ N by dsimp [N]; omega)]
    exact jet_run w N j 0
  have herr : Tendsto (fun t => t⁻¹ • (assemble d f v j t - jet w N j t)) (𝓝[≠] (0 : ℝ)) (𝓝 (0:V)) := by
    rw [(PolynormableSpace.withSeminorms ℝ V).tendsto_nhds]
    intro p ε hε
    obtain ⟨δ, hδ, hfδ⟩ := near_bound (tail_bound (hf N) p.val p.property)
    obtain ⟨K,hK⟩ := eventually_atTop.mp ((hd.eventually_ge_atTop N).and (hb.and (rad_lim.eventually_lt_const hδ)))
    filter_upwards [small_ne (rad K) (rad_pos K), small_ne (ε/2) (by positivity)] with t ht hu
    obtain ⟨M,hM⟩ := large_radius ht.2
    have hrep := trunc_reproduce d w N j (fun n hn => (hK n hn).1) ht.1 hM
    have he := trunc_estimate p.val d r j (M := M) ht.1
      (fun n hn => (hK n hn).2.1 j ((show j ≤ N by dsimp [N]; omega).trans (hK n hn).1))
      (fun n hn i => by
        have hs : 0 < sample n i := mul_pos (rad_pos n) (node_pos i)
        have hsn : sample n i ≤ rad n := by
          simpa [sample] using mul_le_mul_of_nonneg_left (node_le i) (rad_pos n).le
        have ha := hfδ (sample n i) (abs_pos.mpr hs.ne') (by rw [abs_of_pos hs]; exact hsn.trans_lt (hK n hn).2.2)
        exact ha.trans (by rw [abs_of_pos hs]; gcongr))
    change p.val (t⁻¹ • (assemble d f v j t - jet w N j t) - 0) < ε
    rw [sub_zero, assemble_eq d f v j M hM, ← hrep, trunc_sub, map_smul_eq_mul, Real.norm_eq_abs, abs_inv]
    calc
      _ ≤ |t|⁻¹ * (2 * |t|^2) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 2 * |t| := by field_simp [(abs_pos.mpr ht.2).ne']
      _ < ε := by linarith [hu.1]
  have h0 : jet w N j 0 = v j := (jet_at_zero w (show j ≤ N by dsimp [N]; omega)).trans (hv j)
  have h0' : assemble d f v j 0 = v j := by simp [assemble]
  simpa only [zero_add] using (herr.add hp).congr (f₂ := slope (assemble d f v j) 0) (fun t => by
    simp only [slope_def_module, sub_zero, h0, h0', ← smul_add]
    abel_nf)
end
end OMA.BorelAux

open OMA.BorelAux Filter
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_379467.main := by
  intro V _ _ _ _ _ _ _ h v
  obtain ⟨f,hf⟩ := h v
  obtain ⟨d,hd,hb⟩ := schedule
  let w : ℕ → V := fun k => (k.factorial : ℝ)⁻¹ • v k
  have hv (k : ℕ) : (k.factorial : ℝ) • w k = v k := by
    simp [w, smul_smul, Nat.factorial_ne_zero]
  have hl (N : ℕ) : Asymptotics.IsLittleOTVS ℝ (𝓝[≠] (0 : ℝ))
      (fun t => f t - jet w N 0 t) (fun t => |t^N|) := by
    simpa only [jet, iteratedDeriv_zero, w, smul_smul, div_eq_mul_inv] using hf N
  refine ⟨assemble d f v 0, assemble d f v, rfl, ?_, ?_⟩
  · intro j x
    by_cases hx : x = 0
    · subst x
      rw [show assemble d f v (j+1) 0 = v (j+1) by simp [assemble]]
      exact assemble_zero_run d f v w j hv hd hb hl
    · exact assemble_run d f v j hx
  · intro j
    simp [assemble]
