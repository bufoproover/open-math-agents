import OMAStatements.S_mo_290501

open Filter Set Metric Complex
open scoped Topology
namespace OMA

noncomputable def omTol (n : ℕ) : ℝ := (1/4)^n

lemma omTolSum (n : ℕ) : Summable (fun m => omTol (n+m)) := by
  simpa [omTol, pow_add] using
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) < 1)).mul_left (omTol n)

lemma omTolTail (n : ℕ) : (∑' m, omTol (n+m)) ≤ 2 * omTol n := by
  rw [show (fun m => omTol (n+m)) = (fun m => omTol n * (1/4:ℝ)^m) by ext; simp [omTol, pow_add]]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) < 1)]
  have : 0 ≤ omTol n := by unfold omTol; positivity
  norm_num
  linarith

lemma omLimit (D : ℕ → Set ℂ) (hmono : Monotone D)
    (hcover : ∀ z, ∃ n, D n ∈ 𝓝 z) (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, Differentiable ℂ (F n))
    (hstep : ∀ n z, z ∈ D n → dist (F n z) (F (n+1) z) ≤ omTol n) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
      (∀ z, Tendsto (fun n => F n z) atTop (𝓝 (P z))) ∧
      ∀ n z, z ∈ D n → dist (F n z) (P z) ≤ 2 * omTol n := by
  have hpt (n : ℕ) (z : ℂ) (hz : z ∈ D n) :
      ∀ m, dist (F (n+m) z) (F (n+(m+1)) z) ≤ omTol (n+m) := by
    intro m
    exact hstep _ _ (hmono (by omega) hz)
  have hex (z : ℂ) : ∃ p, Tendsto (fun n => F n z) atTop (𝓝 p) := by
    obtain ⟨n, hn⟩ := hcover z
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable _ (hpt n z (mem_of_mem_nhds hn)) (omTolSum n))
    exact ⟨p, (tendsto_add_atTop_iff_nat n).mp (by simpa [Nat.add_comm] using hp)⟩
  choose P hP using hex
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ D n) : dist (F n z) (P z) ≤ 2 * omTol n := by
    have ht : Tendsto (fun m => F (n+m) z) atTop (𝓝 (P z)) := by
      simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat n).mpr (hP z)
    have h := dist_le_tsum_of_dist_le_of_tendsto _ (hpt n z hz) (omTolSum n) ht 0
    simp only [Nat.zero_add, Nat.add_zero] at h
    exact h.trans (omTolTail n)
  refine ⟨P, differentiableOn_univ.mp ?_, hP, hbound⟩
  have hu : TendstoLocallyUniformlyOn F P atTop univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z _
    obtain ⟨n, hn⟩ := hcover z
    refine ⟨D n, by simpa using hn, ?_⟩
    have he : Tendsto (fun m => 2 * omTol m) atTop (𝓝 (0 : ℝ)) := by
      simpa [omTol] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (1/4:ℝ) < 1)).const_mul 2
    filter_upwards [eventually_ge_atTop n, he.eventually (gt_mem_nhds hε)] with m hm he'
    intro w hw
    rw [dist_comm]
    exact (hbound m w (hmono hm hw)).trans_lt he'
  exact hu.differentiableOn (.of_forall fun n => (hF n).differentiableOn) isOpen_univ

lemma omPowSmall {r c : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, r^n*c < ε := by
  have ht : Tendsto (fun n => r^n*c) atTop (𝓝 (0:ℝ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const c
  exact (ht.eventually (gt_mem_nhds hε)).exists

lemma cardKernel (k : ℤ) : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    ∀ j : ℤ, f (j : ℂ) = if j = k then 1 else 0 := by
  let q : ℂ → ℂ := fun z => Complex.sin (z * Real.pi)
  have hq : Differentiable ℂ q := by dsimp [q]; fun_prop
  have hk : deriv q 0 = (Real.pi : ℂ) := by
    have h := ((hasDerivAt_id (0 : ℂ)).mul_const (Real.pi : ℂ)).csin
    simpa [q] using h.deriv
  let f : ℂ → ℂ := fun z => dslope q 0 (z - (k : ℂ)) / (Real.pi : ℂ)
  have hd : Differentiable ℂ (dslope q 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (univ_mem)).mpr hq.differentiableOn)
  refine ⟨f, ?_, ?_⟩
  · dsimp [f]; fun_prop
  · intro j
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    by_cases h : j = k
    · subst j
      simp [f, dslope_same, hk, hpi]
    · have hne : (j : ℂ) - (k : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr h)
      change dslope q 0 ((j : ℂ) - (k : ℂ)) / (Real.pi : ℂ) = _
      rw [dslope_of_ne q hne]
      simp [if_neg h, slope, q, ← Int.cast_sub, Complex.sin_int_mul_pi]

lemma omInterp (v : ℤ → ℂ) (hv : ∀ k < 0, v k = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ k : ℤ, f (k : ℂ) = v k := by
  classical
  choose L hL hLi using cardKernel
  let D := fun n : ℕ => closedBall (0:ℂ) (((n:ℝ)+1)/2)
  have hdmono : Monotone D := by
    intro n m h
    apply closedBall_subset_closedBall
    gcongr
  have hdcover (z : ℂ) : ∃ n, D n ∈ 𝓝 z := by
    obtain ⟨n, hn⟩ := exists_nat_gt (2*‖z‖)
    refine ⟨n, mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall⟩
    simp only [mem_ball, dist_zero_right]
    linarith
  have hterm (n : ℕ) : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ k : ℤ, f (k : ℂ) = if k = (n:ℤ)+1 then v k else 0) ∧
      ∀ z ∈ D n, ‖f z‖ ≤ omTol n := by
    let g := fun z => v ((n:ℤ)+1) * L ((n:ℤ)+1) z
    have hg : Differentiable ℂ g := (hL _).const_mul _
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) (((n:ℝ)+1)/2)).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    obtain ⟨m, hm⟩ := omPowSmall (c := C) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1) (show 0 < omTol n by unfold omTol; positivity)
    let a : ℂ := (((n:ℝ)+1 : ℝ) : ℂ)
    have ha : 0 < (n:ℝ)+1 := by positivity
    have hae : a ≠ 0 := by dsimp [a]; exact_mod_cast ha.ne'
    refine ⟨fun z => (z/a)^m * g z, by fun_prop, ?_, ?_⟩
    · intro k
      by_cases hk : k = (n:ℤ)+1
      · subst k
        have heq : (((n:ℤ)+1 : ℤ):ℂ) = a := by simp [a]
        have hl : L ((n:ℤ)+1) a = 1 := by rw [← heq, hLi, if_pos rfl]
        simp only [g, if_pos rfl, heq, hl, div_self hae, one_pow, one_mul, mul_one, if_true]
      · simp [g, hLi, hk]
    · intro z hz
      have hz' : ‖z‖ ≤ ((n:ℝ)+1)/2 := by simpa [D, mem_closedBall] using hz
      have hq : ‖z/a‖ ≤ 1/2 := by
        have hna : ‖a‖ = (n:ℝ)+1 := by
          change ‖(((n:ℝ)+1 : ℝ) : ℂ)‖ = (n:ℝ)+1
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
        rw [norm_div, hna, div_le_iff₀ ha]
        linarith
      rw [norm_mul, norm_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq _) (hC z hz) (norm_nonneg _)
        (by positivity)).trans hm.le
  choose T hT hTi hTb using hterm
  let F := fun n : ℕ => fun z : ℂ => v 0 * L 0 z + ∑ j ∈ Finset.range n, T j z
  have hF (n : ℕ) : Differentiable ℂ (F n) := by
    dsimp [F]
    apply ((hL 0).const_mul _).add
    exact Differentiable.fun_sum (fun j _ => hT j)
  have hstep (n : ℕ) (z : ℂ) (hz : z ∈ D n) : dist (F n z) (F (n+1) z) ≤ omTol n := by
    simpa [F, Finset.sum_range_succ, ← add_assoc, dist_eq_norm] using hTb n z hz
  obtain ⟨P,hP,ht,_⟩ := omLimit D hdmono hdcover F hF hstep
  refine ⟨P,hP,?_⟩
  intro k
  have he : ∀ᶠ n in atTop, F n (k : ℂ) = v k := by
    by_cases hk : k ≤ 0
    · apply Eventually.of_forall
      intro n
      have hs : ∑ j ∈ Finset.range n, T j (k : ℂ) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hTi, if_neg (by omega)]
      dsimp [F]; rw [hs, hLi]
      by_cases h : k = 0
      · simp [h]
      · simp [h, hv k (lt_of_le_of_ne hk h)]
    · let j : ℕ := (k-1).toNat
      have hj : k = (j:ℤ)+1 := by dsimp [j]; omega
      filter_upwards [eventually_ge_atTop (j+1)] with n hn
      have hs : ∑ m ∈ Finset.range n, T m (k : ℂ) = v k := by
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)), hTi, if_pos hj]
        intro m _ hm
        rw [hTi, if_neg (by omega)]
      simp [F, hs, hLi, show k ≠ 0 by omega]
  exact tendsto_nhds_unique (ht _) (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))

noncomputable def squash (w : ℂ) : ℂ := w ^ 2 * (3 - 2 * w)

lemma squash_norm {w : ℂ} (h : ‖w‖ ≤ 1/8) : ‖squash w‖ ≤ ‖w‖ / 2 := by
  have hb : ‖(3 : ℂ) - 2 * w‖ ≤ 3 + 2 * ‖w‖ := by
    calc
      _ ≤ ‖(3 : ℂ)‖ + ‖2 * w‖ := norm_sub_le ..
      _ = _ := by simp
  rw [squash, norm_mul, norm_pow]
  calc
    _ ≤ ‖w‖ ^ 2 * (3 + 2 * ‖w‖) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ ≤ ‖w‖ ^ 2 * 4 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ ‖w‖ / 2 := by nlinarith [mul_nonneg (norm_nonneg w) (show 0 ≤ 1/8 - ‖w‖ by linarith)]

lemma squash_symm (w : ℂ) : 1 - squash w = squash (1 - w) := by unfold squash; ring

noncomputable def patchSeq (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | n+1 => fun w => squash (patchSeq f n w)

lemma patchSeq_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) :
    Differentiable ℂ (patchSeq f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    change Differentiable ℂ (fun w => (patchSeq f n w)^2 * (3 - 2 * patchSeq f n w))
    fun_prop

lemma patchSeq_est {f : ℂ → ℂ} {w : ℂ} (n : ℕ) :
    (‖f w‖ ≤ 1/8 → ‖patchSeq f n w‖ ≤ (1/8)*(1/2)^n) ∧
    (‖1 - f w‖ ≤ 1/8 → ‖1 - patchSeq f n w‖ ≤ (1/8)*(1/2)^n) := by
  induction n with
  | zero => simp [patchSeq]
  | succ n ih =>
    have hb : (1/8 : ℝ) * (1/2)^n ≤ 1/8 := by
      have : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    constructor
    · intro h
      have hh := ih.1 h
      calc
        _ ≤ ‖patchSeq f n w‖ / 2 := squash_norm (hh.trans hb)
        _ ≤ _ := by rw [pow_succ]; linarith
    · intro h
      have hh := ih.2 h
      change ‖1 - squash (patchSeq f n w)‖ ≤ _
      rw [squash_symm]
      calc
        _ ≤ ‖1 - patchSeq f n w‖ / 2 := squash_norm (hh.trans hb)
        _ ≤ _ := by rw [pow_succ]; linarith

lemma small_sigmoid {z : ℂ} (hx : 20 ≤ z.re) (hy : |z.im| ≤ 1) :
    ‖Complex.exp (-Complex.exp z)‖ ≤ 1/8 := by
  have hh : |Real.sin (z.im / 2)| ≤ 1/2 := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_div]; norm_num; linarith
  have hcos : (1/2 : ℝ) ≤ Real.cos z.im := by
    have h := Real.cos_two_mul (z.im / 2)
    rw [show 2 * (z.im / 2) = z.im by ring] at h
    obtain ⟨hlo, hhi⟩ := abs_le.mp hh
    nlinarith [Real.sin_sq_add_cos_sq (z.im / 2),
      mul_nonneg (show 0 ≤ 1/2 + Real.sin (z.im/2) by linarith)
        (show 0 ≤ 1/2 - Real.sin (z.im/2) by linarith)]
  have he : 21 ≤ Real.exp z.re := by linarith [Real.add_one_le_exp z.re]
  have hh : 10 ≤ (Complex.exp z).re := by
    rw [Complex.exp_re]
    nlinarith [mul_nonneg (show 0 ≤ Real.exp z.re - 21 by linarith)
      (show 0 ≤ Real.cos z.im - 1/2 by linarith)]
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_neg]
  have : 11 ≤ Real.exp (Complex.exp z).re := by linarith [Real.add_one_le_exp (Complex.exp z).re]
  simpa [one_div] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8) (show 8 ≤ Real.exp (Complex.exp z).re by linarith))

lemma large_sigmoid {z : ℂ} (hx : z.re ≤ -20) :
    ‖1 - Complex.exp (-Complex.exp z)‖ ≤ 1/8 := by
  have hp : ‖Complex.exp z‖ ≤ 1/21 := by
    rw [Complex.norm_exp, show z.re = -(-z.re) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (-z.re)])
  have hp' : ‖-Complex.exp z‖ ≤ 1 := by rw [norm_neg]; linarith
  rw [norm_sub_rev]
  have h := Complex.norm_exp_sub_one_le hp'
  rw [norm_neg] at h
  linarith

lemma omPatch {D W : Set ℂ} (hD : IsCompact D) (hW : IsCompact W)
    (s G : ℂ → ℂ) (hs : Differentiable ℂ s) (hG : Differentiable ℂ G)
    (hsD : ∀ z ∈ D, ‖s z‖ ≤ 1/8) (hsW : ∀ z ∈ W, ‖1 - s z‖ ≤ 1/8)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hWδ : ∀ z ∈ W, δ ≤ z.im) :
    ∃ d : ℂ → ℂ, Differentiable ℂ d ∧ (∀ k : ℤ, d (k : ℂ) = 0) ∧
        (∀ z ∈ D, ‖d z‖ ≤ ε) ∧ ∀ z ∈ W, ‖d z - G z‖ ≤ ε := by
  obtain ⟨C, hC⟩ := hW.exists_bound_of_continuousOn hG.continuous.continuousOn
  let r := Real.exp (-(2*Real.pi)*δ)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hδ)
  obtain ⟨N, hN⟩ := omPowSmall (c := C) hr hr' (show 0 < ε/2 by positivity)
  let q := fun z : ℂ => Complex.exp (z * (2 * (Real.pi : ℂ) * Complex.I))
  let B := fun z : ℂ => (1 - q z ^ N) * G z
  have hB : Differentiable ℂ B := by dsimp [B,q]; fun_prop
  have hBW (z : ℂ) (hz : z ∈ W) : ‖B z - G z‖ ≤ ε/2 := by
    have hq : ‖q z‖ ≤ r := by
      dsimp [q,r]
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      simp [Complex.mul_re, Complex.mul_im]
      have hp := Real.pi_pos
      nlinarith [mul_nonneg (show 0 ≤ z.im - δ by linarith [hWδ z hz]) hp.le]
    rw [show B z - G z = -(q z ^ N * G z) by dsimp [B]; ring, norm_neg, norm_mul, norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq _) (hC z hz) (norm_nonneg _)
      (pow_nonneg hr _)).trans hN.le
  obtain ⟨M, hM⟩ := (hD.union hW).exists_bound_of_continuousOn hB.continuous.continuousOn
  obtain ⟨n, hn⟩ := omPowSmall (c := (1/8)*M) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1) (show 0 < ε/2 by positivity)
  have hb : ((1/8)*(1/2)^n)*M ≤ ε/2 := by
    calc
      _ = (1/2:ℝ)^n * ((1/8)*M) := by ring
      _ ≤ _ := hn.le
  refine ⟨fun z => patchSeq s n z * B z, (patchSeq_diff hs n).mul hB, ?_, ?_, ?_⟩
  · intro k
    have hq : q (k : ℂ) = 1 := Complex.exp_int_mul_two_pi_mul_I k
    simp [B, hq]
  · intro z hz
    rw [norm_mul]
    exact (mul_le_mul ((patchSeq_est n).1 (hsD z hz)) (hM z (Or.inl hz)) (norm_nonneg _)
      (by positivity)).trans (hb.trans (by linarith))
  · intro z hz
    rw [show patchSeq s n z * B z - G z = (patchSeq s n z - 1)*B z + (B z - G z) by ring]
    have h := (patchSeq_est n).2 (hsW z hz)
    have hh : ‖(patchSeq s n z - 1)*B z‖ ≤ ε/2 := by
      rw [norm_mul, norm_sub_rev]
      exact (mul_le_mul h (hM z (Or.inr hz)) (norm_nonneg _) (by positivity)).trans hb
    linarith [norm_add_le ((patchSeq s n z - 1)*B z) (B z - G z), hBW z hz]

lemma growPent (n : ℕ) : pentagonal ((n : ℤ)+1) = pentagonal (n : ℤ) + (3*n+1) := by
  simp only [pentagonal_def]
  have h₁ : 0 ≤ (n : ℤ) * (3 * (n : ℤ) - 1) := by
    by_cases hn : n = 0
    · simp [hn]
    · exact mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ ((n : ℤ)+1) * (3 * ((n : ℤ)+1) - 1) :=
    mul_nonneg (by omega) (by omega)
  have h := show ((n : ℤ)+1) * (3 * ((n : ℤ)+1) - 1) = (n : ℤ) * (3 * (n : ℤ) - 1) + 2*(3*n+1) by ring
  omega

noncomputable def omG (n : ℕ) : ℝ := (pentagonal (n : ℤ) : ℝ)
noncomputable def omR (n : ℕ) : ℝ := ((n : ℝ)+1)/100
noncomputable def omH (n : ℕ) : ℝ := 1/((n : ℝ)+1)
noncomputable def omD (n : ℕ) : Set ℂ := {z | |z.re| ≤ omG n + omR n ∧ |z.im| ≤ omR n}
noncomputable def omK (n : ℕ) : Set ℂ := {z | |z.re| ≤ omR n ∧ |z.im| ≤ omR n ∧ omH n ≤ z.im}

lemma omG_succ (n : ℕ) : omG (n+1) = omG n + (3*(n : ℝ)+1) := by
  unfold omG
  rw [Nat.cast_add, Nat.cast_one, growPent]
  push_cast
  rfl

lemma omG_mono : Monotone omG := by
  apply monotone_nat_of_le_succ
  intro n
  rw [omG_succ]
  have : (0:ℝ) ≤ n := by positivity
  linarith

lemma omG_nonneg (n : ℕ) : 0 ≤ omG n := by unfold omG; positivity
lemma omR_pos (n : ℕ) : 0 < omR n := by unfold omR; positivity

lemma omD_mono : Monotone omD := by
  intro n m h z hz
  have hr : omR n ≤ omR m := by unfold omR; gcongr
  exact ⟨hz.1.trans (add_le_add (omG_mono h) hr), hz.2.trans hr⟩

lemma omBallSub (n : ℕ) : closedBall (0:ℂ) (omR n) ⊆ omD n := by
  intro z hz
  have hb : ‖z‖ ≤ omR n := by simpa [mem_closedBall, dist_zero_right] using hz
  exact ⟨(Complex.abs_re_le_norm z).trans (hb.trans (by linarith [omG_nonneg n])),
    (Complex.abs_im_le_norm z).trans hb⟩

lemma omD_cover (z : ℂ) : ∃ n, omD n ∈ 𝓝 z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (100*‖z‖)
  refine ⟨n, mem_of_superset (isOpen_ball.mem_nhds ?_) (ball_subset_closedBall.trans (omBallSub n))⟩
  simp only [mem_ball, dist_zero_right]
  unfold omR
  linarith

lemma omD_compact (n : ℕ) : IsCompact (omD n) := by
  apply (isCompact_closedBall (0 : ℂ) (omG n + 2*omR n)).of_isClosed_subset
  · exact (isClosed_le (Complex.continuous_re.abs) continuous_const).inter
      (isClosed_le (Complex.continuous_im.abs) continuous_const)
  · intro z hz
    rw [mem_closedBall, dist_zero_right]
    have h := Complex.norm_le_abs_re_add_abs_im z
    have ⟨h₁,h₂⟩ := hz
    linarith

lemma omK_compact (n : ℕ) : IsCompact (omK n) := by
  apply (omD_compact n).of_isClosed_subset
  · exact (isClosed_le (Complex.continuous_re.abs) continuous_const).inter
      ((isClosed_le (Complex.continuous_im.abs) continuous_const).inter
       (isClosed_le continuous_const Complex.continuous_im))
  · intro z hz
    exact ⟨hz.1.trans (by linarith [omG_nonneg n]), hz.2.1⟩

lemma omK_eventually {z : ℂ} (hz : 0 < z.im) : ∀ᶠ n in atTop, z ∈ omK n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (100*‖z‖+1/z.im)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := hN.trans_le (show (N : ℝ) ≤ n by exact_mod_cast hn)
  have hpos : 0 < 1/z.im := by positivity
  have hnR : ‖z‖ ≤ omR n := by unfold omR; linarith
  refine ⟨(Complex.abs_re_le_norm z).trans hnR, (Complex.abs_im_le_norm z).trans hnR, ?_⟩
  unfold omH
  rw [div_le_iff₀ (by positivity)]
  have h' : 1/z.im ≤ (n : ℝ)+1 := by linarith [norm_nonneg z]
  have h'' := (div_le_iff₀ hz).mp h'
  simpa [mul_comm] using h''

lemma omShift (n : ℕ) {z : ℂ} (hz : z ∈ omK n) : z ∈ omD n ∧
    ∀ j < n, z - (omG (j+1) : ℂ) ∈ omD n := by
  refine ⟨⟨hz.1.trans (by linarith [omG_nonneg n]), hz.2.1⟩, ?_⟩
  intro j hj
  constructor
  · simp only [Complex.sub_re, Complex.ofReal_re]
    have hh : |z.re - omG (j+1)| ≤ |z.re| + omG (j+1) := by
      simpa [abs_of_nonneg (omG_nonneg _)] using abs_sub z.re (omG (j+1))
    exact hh.trans (by linarith [hz.1, omG_mono (show j+1 ≤ n by omega)])
  · simpa using hz.2.1

lemma omSig (n : ℕ) : ∃ s : ℂ → ℂ, Differentiable ℂ s ∧
    (∀ z ∈ omD n, ‖s z‖ ≤ 1/8) ∧
    ∀ z ∈ omK n, ‖1 - s (z - (omG (n+1) : ℂ))‖ ≤ 1/8 := by
  let c := -(omG (n+1) + omG n)/2
  let t := fun z : ℂ => ((c : ℂ) - z) / (omR n : ℂ)
  let s := fun z => 1 - Complex.exp (- Complex.exp (t z))
  have hR := omR_pos n
  have hne : (omR n : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hgap : omG (n+1) - omG n ≥ 42*omR n := by
    rw [omG_succ]; unfold omR
    have : (0:ℝ) ≤ n := by positivity
    linarith
  refine ⟨s, ?_, ?_, ?_⟩
  · dsimp [s,t]; fun_prop
  · intro z hz
    apply large_sigmoid
    simp only [t, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    rw [div_le_iff₀ hR]
    have h := (abs_le.mp hz.1).1
    dsimp [c]
    linarith
  · intro z hz
    simp only [s, sub_sub_cancel]
    apply small_sigmoid
    · simp only [t, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
      rw [le_div_iff₀ hR]
      have h := (abs_le.mp hz.1).2
      dsimp [c]
      linarith
    · simp only [t, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, zero_sub, sub_zero,
        abs_div, abs_neg, abs_of_pos hR]
      exact (div_le_iff₀ hR).mpr (by simpa using hz.2.1)

noncomputable def omS (n : ℕ) : ℂ := (-1 : ℂ)^(n+2)
noncomputable def omRes (n : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  F z - ∑ j ∈ Finset.range n, omS j * F (z - (omG (j+1) : ℂ))

lemma omS_norm (n : ℕ) : ‖omS n‖ = 1 := by simp [omS, norm_pow]
lemma omS_sq (n : ℕ) : omS n * omS n = 1 := by
  unfold omS
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

lemma omRes_diff (n : ℕ) {F G : ℂ → ℂ} {z : ℂ} {e : ℝ}
    (h0 : ‖F z - G z‖ ≤ e)
    (hj : ∀ j < n, ‖F (z - (omG (j+1):ℂ)) - G (z - (omG (j+1):ℂ))‖ ≤ e) :
    ‖omRes n F z - omRes n G z‖ ≤ ((n:ℝ)+1)*e := by
  let A := fun j => omS j * F (z - (omG (j+1):ℂ))
  let B := fun j => omS j * G (z - (omG (j+1):ℂ))
  have hs : ‖(∑ j ∈ Finset.range n, A j) - ∑ j ∈ Finset.range n, B j‖ ≤ (n:ℝ)*e := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range n, ‖A j - B j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, e := by
        apply Finset.sum_le_sum
        intro j hj'
        simpa [A,B, ← mul_sub, norm_mul, omS_norm] using hj j (Finset.mem_range.mp hj')
      _ = _ := by simp
  change ‖(F z - ∑ j ∈ Finset.range n, A j) - (G z - ∑ j ∈ Finset.range n, B j)‖ ≤ _
  rw [show (F z - ∑ j ∈ Finset.range n, A j) - (G z - ∑ j ∈ Finset.range n, B j) =
    (F z - G z) - ((∑ j ∈ Finset.range n, A j) - ∑ j ∈ Finset.range n, B j) by ring]
  exact (norm_sub_le _ _).trans (by linarith)

lemma omRes_succ (n : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    omRes (n+1) F z = omRes n F z - omS n * F (z - (omG (n+1):ℂ)) := by
  simp [omRes, Finset.sum_range_succ, sub_sub]

lemma omStep (n : ℕ) (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    ∃ F' : ℂ → ℂ, Differentiable ℂ F' ∧ (∀ k : ℤ, F' (k:ℂ) = F (k:ℂ)) ∧
      (∀ z ∈ omD n, dist (F z) (F' z) ≤ omTol n) ∧
      ∀ z ∈ omK n, ‖omRes (n+1) F' z‖ ≤ ((n:ℝ)+2)*omTol n := by
  let a : ℂ := (omG (n+1):ℂ)
  let W := (fun z : ℂ => z - a) '' omK n
  have hW : IsCompact W := (omK_compact n).image (by fun_prop)
  obtain ⟨s, hs, hsD, hsW⟩ := omSig n
  let G := fun w => omS n * omRes n F (w+a) - F w
  have hres : Differentiable ℂ (omRes n F) := by
    unfold omRes
    apply hF.sub
    apply Differentiable.fun_sum
    intro j _
    fun_prop
  have hG : Differentiable ℂ G := by dsimp [G]; fun_prop
  obtain ⟨d, hd, hdi, hdD, hdW⟩ := omPatch (omD_compact n) hW s G hs hG hsD
    (by rintro _ ⟨z,hz,rfl⟩; exact hsW z hz) (δ := omH n) (ε := omTol n)
    (by unfold omH; positivity) (by unfold omTol; positivity)
    (by rintro _ ⟨z,hz,rfl⟩; simpa [a] using hz.2.2)
  let F' := fun z => F z + d z
  have hFD (z : ℂ) (hz : z ∈ omD n) : ‖F' z - F z‖ ≤ omTol n := by simpa [F'] using hdD z hz
  refine ⟨F', hF.add hd, by intro k; simp [F', hdi], ?_, ?_⟩
  · intro z hz
    rw [dist_comm, dist_eq_norm]
    exact hFD z hz
  · intro z hz
    have hsh := omShift n hz
    have hdiff := omRes_diff n (hFD z hsh.1) (fun j hj => hFD _ (hsh.2 j hj))
    have hw : z - a ∈ W := ⟨z,hz,rfl⟩
    have hlast : ‖omS n * (G (z-a) - d (z-a))‖ ≤ omTol n := by
      simpa [norm_mul, omS_norm, norm_sub_rev] using hdW _ hw
    have hid : omRes (n+1) F' z = (omRes n F' z - omRes n F z) + omS n * (G (z-a) - d (z-a)) := by
      rw [omRes_succ]
      change omRes n F' z - omS n * F' (z-a) = _
      dsimp only [G, F']
      simp only [sub_add_cancel, mul_sub, ← mul_assoc, omS_sq, one_mul]
      ring
    rw [hid]
    exact (norm_add_le _ _).trans (by linarith)

lemma omConditional {f : ℕ → ℂ} {a : ℂ}
    (h : Tendsto (fun n => ∑ j ∈ Finset.range (n+1), f j) atTop (𝓝 a)) :
    HasSum f a (SummationFilter.conditional ℕ) := by
  change Tendsto (fun s : Finset ℕ => ∑ j ∈ s, f j) (SummationFilter.conditional ℕ).filter (𝓝 a)
  rw [SummationFilter.conditional_filter, tendsto_map'_iff]
  have h₂ : Tendsto (fun p : ℕ × ℕ => ∑ j ∈ Finset.range (p.2+1), f j)
      (atBot ×ˢ atTop) (𝓝 a) := h.comp tendsto_snd
  refine h₂.congr' ?_
  have ha : ∀ᶠ p : ℕ × ℕ in atBot ×ˢ atTop, p.1 ≤ 0 :=
    tendsto_fst.eventually (eventually_le_atBot 0)
  filter_upwards [ha] with p hp
  have hp' : p.1 = 0 := by omega
  change (∑ j ∈ Finset.range (p.2+1), f j) = ∑ j ∈ Finset.Icc p.1 p.2, f j
  congr 1
  ext j
  simp [hp', Finset.mem_Icc]

lemma omRate (n : ℕ) : 2*((n:ℝ)+2)*omTol n ≤ 4*(1/2:ℝ)^n := by
  have h : (n:ℝ)+2 ≤ 2*2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have : (0:ℝ) ≤ n := by positivity
      linarith
  unfold omTol
  calc
    _ ≤ 2*(2*2^n)*(1/4:ℝ)^n := by gcongr
    _ = _ := by rw [show (1/2:ℝ) = 2*(1/4) by norm_num, mul_pow]; ring

lemma omExtend (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ (∀ k : ℤ, P (k:ℂ) = f (k:ℂ)) ∧
      ∀ z : ℂ, 0 < z.im → HasSum (fun j => omS j * P (z - (omG (j+1) : ℂ)))
        (P z) (SummationFilter.conditional ℕ) := by
  let E := {F : ℂ → ℂ // Differentiable ℂ F}
  have hext (n : ℕ) (F : E) : ∃ G : E, (∀ k : ℤ, G.val (k:ℂ) = F.val (k:ℂ)) ∧
      (∀ z ∈ omD n, dist (F.val z) (G.val z) ≤ omTol n) ∧
      ∀ z ∈ omK n, ‖omRes (n+1) G.val z‖ ≤ ((n:ℝ)+2)*omTol n := by
    obtain ⟨G,hG,hi,hd,hr⟩ := omStep n F.val F.property
    exact ⟨⟨G,hG⟩, hi, hd, hr⟩
  choose next hnexti hnextd hnextr using hext
  let U : ℕ → E := Nat.rec ⟨f,hf⟩ next
  let F : ℕ → ℂ → ℂ := fun n => (U n).val
  have hstep (n : ℕ) (z : ℂ) (hz : z ∈ omD n) : dist (F n z) (F (n+1) z) ≤ omTol n :=
    hnextd n (U n) z hz
  have hres (n : ℕ) (z : ℂ) (hz : z ∈ omK n) : ‖omRes (n+1) (F (n+1)) z‖ ≤ ((n:ℝ)+2)*omTol n :=
    hnextr n (U n) z hz
  have hi (k : ℤ) (n : ℕ) : F n (k:ℂ) = f (k:ℂ) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hnexti n (U n) k).trans ih
  obtain ⟨P,hP,hpt,hbd⟩ := omLimit omD omD_mono omD_cover F (fun n => (U n).property) hstep
  refine ⟨P,hP,fun k => tendsto_nhds_unique (hpt _) (tendsto_const_nhds.congr' (.of_forall fun n => (hi k n).symm)), ?_⟩
  intro z hz
  apply omConditional
  have hzero : Tendsto (fun n => omRes (n+1) P z) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hrate : Tendsto (fun n => 4*(1/2:ℝ)^n) atTop (𝓝 (0:ℝ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul 4
    obtain ⟨N,hN⟩ := eventually_atTop.mp (omK_eventually hz)
    filter_upwards [eventually_ge_atTop N, hrate.eventually (gt_mem_nhds hε)] with n hn hεn
    have hz₀ := hN n hn
    have hz₁ := hN (n+1) (by omega)
    have hsh := omShift (n+1) hz₁
    have hb (w : ℂ) (hw : w ∈ omD (n+1)) : ‖P w - F (n+1) w‖ ≤ 2*omTol (n+1) := by
      rw [← dist_eq_norm, dist_comm]
      exact hbd _ _ hw
    have hd := omRes_diff (n+1) (hb z hsh.1) (fun j hj => hb _ (hsh.2 j hj))
    have ht : omTol (n+1) = omTol n/4 := by unfold omTol; rw [pow_succ]; ring
    have hpos : 0 ≤ ((n:ℝ)+2)*omTol n := by unfold omTol; positivity
    rw [dist_zero_right]
    calc
      _ ≤ ‖omRes (n+1) P z - omRes (n+1) (F (n+1)) z‖ + ‖omRes (n+1) (F (n+1)) z‖ := by
        simpa using norm_add_le (omRes (n+1) P z - omRes (n+1) (F (n+1)) z) (omRes (n+1) (F (n+1)) z)
      _ ≤ 2*((n:ℝ)+2)*omTol n := by
        rw [ht, Nat.cast_add, Nat.cast_one] at hd
        nlinarith [hres n z hz₀]
      _ ≤ 4*(1/2:ℝ)^n := omRate n
      _ < ε := hεn
  have hconst : Tendsto (fun _ : ℕ => P z) atTop (𝓝 (P z)) := tendsto_const_nhds
  simpa [omRes, sub_sub_cancel] using hconst.sub hzero

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_290501.main := by
  let v : ℤ → ℂ := fun k => (OMA.S_mo_290501.partitionCount k : ℂ)
  obtain ⟨f,hf,hfi⟩ := OMA.omInterp v (by intro k hk; simp [v, OMA.S_mo_290501.partitionCount, hk])
  obtain ⟨P,hP,hPi,hSum⟩ := OMA.omExtend f hf
  refine ⟨P, hP.differentiableOn, hP.continuous.continuousOn, fun k => (hPi k).trans (hfi k), ?_⟩
  intro z hz
  change 0 < z.im at hz
  simpa [OMA.omS, OMA.omG, Nat.cast_add] using hSum z hz