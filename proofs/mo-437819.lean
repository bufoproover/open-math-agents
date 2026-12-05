import OMAStatements.S_mo_437819

open Finset Filter Asymptotics
open scoped Topology ENNReal NNReal
namespace Division437819
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def diagonal (p : FormalMultilinearSeries ℝ E ℝ) (n : ℕ) (x : E) : ℝ := p n (fun _ => x)

lemma diag_cont {n : ℕ} (p : E [×n]→L[ℝ] ℝ) : Continuous (fun x => p (fun _ => x)) :=
  p.cont.comp (continuous_pi fun _ => continuous_id)

lemma diag_smul {n : ℕ} (p : E [×n]→L[ℝ] ℝ) (t : ℝ) (x : E) :
    p (fun _ => t • x) = t^n * p (fun _ => x) := by
  simpa [smul_eq_mul] using p.map_smul_univ (fun _ : Fin n => t) (fun _ => x)

lemma diag_dense {n : ℕ} (p : E [×n]→L[ℝ] ℝ) {a : E} (ha : p (fun _ => a) ≠ 0) :
    Dense {x : E | p (fun _ => x) ≠ 0} := by
  have hp : AnalyticOnNhd ℝ (fun x => p (fun _ => x)) Set.univ := by
    intro x hx
    let L : E →L[ℝ] (Fin n → E) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)
    exact p.analyticAt.comp (L.analyticAt x)
  intro x
  by_contra h
  have he : (fun y : E => p (fun _ => y)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    by_contra hn
    exact hy (subset_closure hn)
  exact ha (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hp isPreconnected_univ (Set.mem_univ x) he (Set.mem_univ a))

lemma jets_vanish {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ}
    (hf : HasFPowerSeriesAt f p 0) {N : ℕ}
    (hf0 : f =O[𝓝 0] (fun x : E => ‖x‖ ^ (N + 1))) :
    ∀ k ≤ N, ∀ x, diagonal p k x = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hs : p.partialSum (k+1) = diagonal p k := by
      funext x
      apply sum_eq_single k
      · intro b hb hbk
        have hb' := (mem_range_succ_iff.mp hb).lt_of_ne hbk
        exact ih b hb' (by omega) x
      · simp
    have hf1 : f =O[𝓝 0] (fun x : E => ‖x‖ ^ (k + 1)) := by
      refine hf0.trans (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : E) (show (0 : ℝ) < 1 by norm_num)] with x hx
      rw [mem_ball_zero_iff] at hx
      simp only [norm_pow, norm_norm, one_mul]
      exact pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega)
    have hrem := hf.isBigO_sub_partialSum_pow (k + 1)
    simp only [zero_add, hs] at hrem
    have hh := hf1.sub hrem
    have heq : (fun x => f x - (f x - diagonal p k x)) = diagonal p k := by
      funext x; ring
    rw [heq] at hh
    exact hh.continuousMultilinearMap_apply_eq_zero

noncomputable def mj {i j n : ℕ} (h : i + j = n) (p : E [×i]→L[ℝ] ℝ) (q : E [×j]→L[ℝ] ℝ) : E [×n]→L[ℝ] ℝ :=
  ContinuousMultilinearMap.domDomCongr (finSumFinEquiv.trans (finCongr h)) ((p.smulRight q).uncurrySum)

lemma mj_apply {i j n : ℕ} (h : i + j = n) (p : E [×i]→L[ℝ] ℝ) (q : E [×j]→L[ℝ] ℝ) (v : Fin n → E) :
    mj h p q v = p (fun k => v ((finSumFinEquiv.trans (finCongr h)) (Sum.inl k))) *
      q (fun k => v ((finSumFinEquiv.trans (finCongr h)) (Sum.inr k))) := by
  simp [mj, ContinuousMultilinearMap.smulRight_apply, smul_eq_mul, Function.comp_def]

noncomputable def pj (p q : FormalMultilinearSeries ℝ E ℝ) : FormalMultilinearSeries ℝ E ℝ :=
  fun n => ∑ k ∈ range (n+1), if h : k ≤ n then mj (Nat.add_sub_of_le h) (p k) (q (n-k)) else 0

lemma pj_apply (p q : FormalMultilinearSeries ℝ E ℝ) (n : ℕ) (x : E) :
    diagonal (pj p q) n x = ∑ k ∈ range (n+1), diagonal p k x * diagonal q (n-k) x := by
  simp only [diagonal, pj, _root_.sum_apply]
  apply sum_congr rfl
  intro k hk
  rw [dif_pos (mem_range_succ_iff.mp hk), mj_apply]

lemma mj_norm {i j n : ℕ} (h : i + j = n) (p : E [×i]→L[ℝ] ℝ) (q : E [×j]→L[ℝ] ℝ) :
    ‖mj h p q‖ ≤ ‖p‖ * ‖q‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro v
  rw [mj_apply, norm_mul]
  let e : Fin i ⊕ Fin j ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  calc
    _ ≤ (‖p‖ * ∏ k : Fin i, ‖v (e (.inl k))‖) * (‖q‖ * ∏ k : Fin j, ‖v (e (.inr k))‖) :=
      mul_le_mul (p.le_opNorm _) (q.le_opNorm _) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← Fintype.prod_sum_type (fun k => ‖v (e k)‖)]
      congr 1
      exact e.prod_comp (fun k => ‖v k‖)

lemma pj_has {p q : FormalMultilinearSeries ℝ E ℝ} {f g : E → ℝ}
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0) :
    HasFPowerSeriesAt (fun x => f x * g x) (pj p q) 0 := by
  obtain ⟨rp, hp⟩ := hp
  obtain ⟨rq, hq⟩ := hq
  obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hp.r_pos hq.r_pos)
  have hrp := (lt_min_iff.mp hr').1
  have hrq := (lt_min_iff.mp hr').2
  have sa := p.summable_norm_mul_pow (hrp.trans_le hp.r_le)
  have sb := q.summable_norm_mul_pow (hrq.trans_le hq.r_le)
  have hn (v : FormalMultilinearSeries ℝ E ℝ) (n : ℕ) : 0 ≤ ‖v n‖ * (r:ℝ)^n := by positivity
  have sa' : Summable (fun n => ‖‖p n‖ * (r : ℝ)^n‖) := by simpa only [Real.norm_of_nonneg (hn p _)] using sa
  have sb' : Summable (fun n => ‖‖q n‖ * (r : ℝ)^n‖) := by simpa only [Real.norm_of_nonneg (hn q _)] using sb
  have hs := summable_sum_mul_range_of_summable_norm' sa' sa sb' sb
  refine ⟨(r : ℝ≥0∞), (pj p q).le_radius_of_summable_norm (hs.of_nonneg_of_le (fun _ => by positivity) ?_), hr, ?_⟩
  · intro n
    calc
      _ ≤ (∑ k ∈ range (n+1), ‖if h : k ≤ n then mj (Nat.add_sub_of_le h) (p k) (q (n-k)) else 0‖) * (r : ℝ)^n := by
        gcongr
        exact norm_sum_le _ _
      _ = ∑ k ∈ range (n+1), ‖if h : k ≤ n then mj (Nat.add_sub_of_le h) (p k) (q (n-k)) else 0‖ * (r : ℝ)^n := sum_mul ..
      _ ≤ _ := by
        apply sum_le_sum
        intro k hk
        have hkn := mem_range_succ_iff.mp hk
        have he : (r:ℝ)^n = (r:ℝ)^k * (r:ℝ)^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
        rw [dif_pos hkn, he]
        calc
          _ ≤ (‖p k‖ * ‖q (n-k)‖) * ((r : ℝ)^k * (r : ℝ)^(n-k)) := by gcongr; exact mj_norm _ _ _
          _ = _ := by ring
  · intro x hx
    have hxp : x ∈ Metric.eball (0 : E) rp := Metric.eball_subset_eball hrp.le hx
    have hxq : x ∈ Metric.eball (0 : E) rq := Metric.eball_subset_eball hrq.le hx
    have s1 := p.summable_norm_apply (Metric.eball_subset_eball hp.r_le hxp)
    have s2 := q.summable_norm_apply (Metric.eball_subset_eball hq.r_le hxq)
    have hh := (summable_sum_mul_range_of_summable_norm' s1 (hp.hasSum hxp).summable s2 (hq.hasSum hxq).summable).hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm s1 s2, (hp.hasSum hxp).tsum_eq, (hq.hasSum hxq).tsum_eq] at hh
    have he : (fun n => pj p q n (fun _ => x)) =
        (fun n => ∑ k ∈ range (n+1), (p k) (fun _ => x) * (q (n-k)) (fun _ => x)) :=
      funext (fun n => pj_apply p q n x)
    rw [he]
    exact hh

lemma conv_shift (G Q : ℕ → ℝ) (d n : ℕ) (hG : ∀ i < d, G i = 0) :
    ∑ i ∈ range (d+n+1), G i * Q (d+n-i) = ∑ i ∈ range (n+1), G (d+i) * Q (n-i) := by
  rw [show d+n+1 = d+(n+1) by omega, sum_range_add]
  rw [sum_eq_zero (fun i hi => by rw [hG i (mem_range.mp hi), zero_mul]), zero_add]
  apply sum_congr rfl
  intro i hi
  congr 2 <;> omega

lemma conv_cancel (G Q P : ℕ → ℝ) (hG : G 0 ≠ 0) (N : ℕ)
    (h : ∀ n ≤ N, ∑ i ∈ range (n+1), G i * Q (n-i) = ∑ i ∈ range (n+1), G i * P (n-i)) :
    ∀ n ≤ N, Q n = P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have e := h n hn
    rw [sum_range_succ', sum_range_succ'] at e
    simp only [Nat.sub_zero] at e
    have he : ∑ i ∈ range n, G (i+1) * Q (n-(i+1)) = ∑ i ∈ range n, G (i+1) * P (n-(i+1)) := by
      apply sum_congr rfl
      intro i hi
      have hin := mem_range.mp hi
      rw [ih _ (by omega) (by omega)]
    rw [he] at e
    exact mul_left_cancel₀ hG (by linarith)

lemma glue_jets {pf pg : FormalMultilinearSeries ℝ E ℝ}
    (P : ℕ → FormalMultilinearSeries ℝ E ℝ)
    (hj : ∀ N k, k ≤ N → ∀ x, diagonal pf k x = ∑ i ∈ range (k+1), diagonal pg i x * diagonal (P N) (k-i) x)
    {d : ℕ} {a : E} (ha : diagonal pg d a ≠ 0) (hz : ∀ i < d, ∀ x, diagonal pg i x = 0) :
    ∃ q : FormalMultilinearSeries ℝ E ℝ,
      ∀ n x, diagonal pf n x = ∑ i ∈ range (n+1), diagonal pg i x * diagonal q (n-i) x := by
  let q : FormalMultilinearSeries ℝ E ℝ := fun n => P (d+n) n
  have hshift (N n : ℕ) (hn : d+n ≤ N) (x : E) : diagonal pf (d+n) x =
      ∑ i ∈ range (n+1), diagonal pg (d+i) x * diagonal (P N) (n-i) x :=
    (hj N (d+n) hn x).trans (conv_shift (fun i => diagonal pg i x) (fun i => diagonal (P N) i x) d n (fun i hi => hz i hi x))
  have hd := diag_dense (pg d) ha
  have hcompat (N n : ℕ) (hn : d+n ≤ N) : Set.EqOn (diagonal q n) (diagonal (P N) n) Set.univ := by
    have hr : Set.EqOn (diagonal q n) (diagonal (P N) n) {x : E | diagonal pg d x ≠ 0} := by
      intro x hx
      exact conv_cancel (fun i => diagonal pg (d+i) x) (fun i => diagonal (P (d+n)) i x) (fun i => diagonal (P N) i x)
        (by simpa using hx) n (fun j hj => (hshift (d+n) j (by omega) x).symm.trans (hshift N j (by omega) x)) n le_rfl
    have he : closure {x : E | diagonal pg d x ≠ 0} = Set.univ := hd.closure_eq
    simpa only [he] using hr.closure (diag_cont (q n)) (diag_cont (P N n))
  refine ⟨q, ?_⟩
  intro n x
  rw [hj n n le_rfl x]
  apply sum_congr rfl
  intro i hi
  by_cases hid : i < d
  · simp [hz i hid x]
  · rw [hcompat n (n-i) (by have := mem_range_succ_iff.mp hi; omega) (Set.mem_univ x)]

lemma fd_diag {n : ℕ} (p : E [×n]→L[ℝ] ℝ) (a x : E) :
    (fwdDiff (1 : ℝ))^[n] (fun t => p (fun _ => a + t • x)) 0 = (n.factorial : ℝ) * p (fun _ => x) := by
  classical
  let F : Finset (Finset (Fin n)) := univ.erase ∅
  have h : (fun t : ℝ => p (fun _ => a + t • x)) = (fun t => t^n * p (fun _ => x)) +
      ∑ s ∈ F, (fun t => t^(n-s.card) * p (s.piecewise (fun _ => a) (fun _ => x))) := by
    funext t
    rw [show (fun _ : Fin n => a+t • x) = (fun _ => a) + (fun _ => t • x) from rfl, p.map_add_univ]
    rw [← add_sum_erase univ _ (mem_univ (∅ : Finset (Fin n)))]
    simp only [Pi.add_apply, Finset.sum_apply]
    congr 1
    · exact diag_smul p t x
    · apply sum_congr rfl
      intro s hs
      rw [show s.piecewise (fun _ : Fin n => a) (fun _ => t • x) =
            fun i => (if i ∈ s then (1 : ℝ) else t) • s.piecewise (fun _ => a) (fun _ => x) i by
          funext i; by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]]
      rw [p.map_smul_univ, smul_eq_mul, prod_ite, prod_const, prod_const, one_pow, one_mul]
      have he : ({i : Fin n | i ∉ s} : Finset (Fin n)) = univ \ s := by ext i; simp
      rw [he, card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]
  rw [h, fwdDiff_iter_add, fwdDiff_iter_finsetSum]
  have hm (k : ℕ) (v : ℝ) : (fwdDiff (1 : ℝ))^[n] (fun t : ℝ => t^k * v) =
      v • (fwdDiff (1 : ℝ))^[n] (fun t : ℝ => t^k) := by
    rw [← fwdDiff_iter_const_smul]
    congr 1
    funext t
    exact mul_comm _ _
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [hm, fwdDiff_iter_eq_factorial]
  have hz : ∀ s ∈ F, (fwdDiff (1 : ℝ))^[n] (fun t => t^(n-s.card) * p (s.piecewise (fun _ => a) (fun _ => x))) 0 = 0 := by
    intro s hs
    have hpos : 0 < s.card := Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hs))
    have hn : s.card ≤ n := by simpa using card_le_card (subset_univ s)
    rw [hm, fwdDiff_iter_pow_eq_zero_of_lt (by omega : n-s.card < n)]
    simp
  rw [sum_eq_zero hz]
  simp [mul_comm, smul_eq_mul]

lemma diag_transfer {n : ℕ} (p : E [×n]→L[ℝ] ℝ) {a : E} {d C : ℝ}
    (hd : 0 < d) (hC : 0 ≤ C) (hp : ∀ y ∈ Metric.closedBall a d, ‖p (fun _ => y)‖ ≤ C)
    (x : E) (hx : ‖x‖ ≤ 1) : ‖p (fun _ => x)‖ ≤ C * (2 * Real.exp 1 / d)^n := by
  by_cases hn0 : n = 0
  · subst n
    simpa [show (fun _ : Fin 0 => a) = (fun _ : Fin 0 => x) from Subsingleton.elim _ _] using hp a (Metric.mem_closedBall_self hd.le)
  have hnR : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  let b : ℝ := d / (n : ℝ)
  have hb : 0 < b := div_pos hd hnR
  have he := fd_diag p a (b • x)
  rw [fwdDiff_iter_eq_sum_shift] at he
  have hmain : (n.factorial : ℝ) * b^n * ‖p (fun _ => x)‖ ≤ 2^n * C := by
    calc
      (n.factorial : ℝ) * b^n * ‖p (fun _ => x)‖ = ‖(n.factorial : ℝ) * p (fun _ => b • x)‖ := by
        rw [diag_smul, norm_mul, norm_mul, norm_natCast, norm_pow, Real.norm_of_nonneg hb.le, mul_assoc]
      _ ≤ ∑ k ∈ range (n+1), (n.choose k : ℝ) * C := by
        rw [← he]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        simp only [zsmul_eq_mul, norm_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_natCast]
        gcongr
        apply hp
        rw [Metric.mem_closedBall, dist_eq_norm, zero_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        simp only [smul_eq_mul, mul_one]
        calc
          _ ≤ (k : ℝ) * b * 1 := by gcongr
          _ ≤ d := by
            have hkn : (k : ℝ) ≤ n := by exact_mod_cast mem_range_succ_iff.mp hk
            dsimp [b]
            rw [mul_one, ← mul_div_assoc, div_le_iff₀ hnR]
            nlinarith
      _ = 2^n * C := by rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]; norm_num
  have hn : (0 : ℝ) < n.factorial := by positivity
  have hdiv : ‖p (fun _ => x)‖ ≤ (2:ℝ)^n*C/((n.factorial : ℝ)*b^n) :=
    (le_div_iff₀ (mul_pos hn (pow_pos hb n))).2 (by rwa [mul_comm])
  refine hdiv.trans ?_
  have hex : ((n : ℝ)^n / n.factorial) ≤ Real.exp 1 ^ n := by
    simpa [Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (n : ℝ) hnR.le n
  calc
    _ = C * (2 / d)^n * ((n : ℝ)^n / n.factorial) := by dsimp [b]; rw [div_pow, div_pow]; field_simp
    _ ≤ C * (2 / d)^n * Real.exp 1 ^ n := by gcongr
    _ = _ := by rw [mul_assoc, ← mul_pow]; congr 2; ring

lemma quotient_growth (A B Q : ℕ → ℝ) {C R m : ℝ} (hC : 0 < C) (hR : 0 < R) (hm : 0 < m)
    (hB0 : m ≤ ‖B 0‖) (hA : ∀ i, ‖A i‖ ≤ C * R^i) (hB : ∀ i, ‖B i‖ ≤ C * R^i)
    (h : ∀ n, A n = ∑ i ∈ range (n+1), B i * Q (n-i)) :
    ∀ n, ‖Q n‖ ≤ (2*C/m) * ((2+4*C/m)*R)^n := by
  let D := 2*C/m
  let S := (2+4*C/m)*R
  let t := R/S
  have hD : 0 < D := by dsimp [D]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have ht : 0 ≤ t := div_nonneg hR.le hS.le
  have htt : t ≤ 1/2 := by
    apply (div_le_iff₀ hS).2
    dsimp [S]
    have hs : 0 ≤ (4*C/m)*R := by positivity
    linarith
  have htC : 2*t*C ≤ m/2 := by
    apply le_of_mul_le_mul_right _ hS
    change (2*(R/S)*C)*S ≤ _
    have hp : (2*(R/S)*C)*S = 2*R*C := by field_simp
    rw [hp]
    dsimp [S]
    have e : (m/2)*((4*C/m)*R) = 2*R*C := by field_simp; ring
    nlinarith
  have htSum : ∀ n, ∑ i ∈ range n, t^i ≤ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ', pow_zero]
      simp only [pow_succ', ← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left ih ht]
  change ∀ n, ‖Q n‖ ≤ D*S^n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hh := h n
    rw [sum_range_succ', Nat.sub_zero] at hh
    have ha : ‖A n‖ ≤ C*S^n := by
      apply (hA n).trans
      gcongr
      dsimp [S]
      have e : 0 ≤ (4*C/m)*R := by positivity
      linarith
    have htail : ‖∑ i ∈ range n, B (i+1)*Q (n-(i+1))‖ ≤ (2*t*C)*D*S^n := by
      calc
        _ ≤ ∑ i ∈ range n, ((C*D*S^n)*t^(i+1)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
          have hin : i+1 ≤ n := mem_range.mp hi
          rw [norm_mul]
          calc
            _ ≤ (C*R^(i+1))*(D*S^(n-(i+1))) :=
              mul_le_mul (hB _) (ih _ (by omega)) (norm_nonneg _) (by positivity)
            _ = _ := by
              have e : S^n = S^(n-(i+1))*S^(i+1) := by rw [← pow_add, Nat.sub_add_cancel hin]
              rw [e]
              dsimp [t]
              rw [div_pow]
              field_simp
        _ = (C*D*S^n)*t*(∑ i ∈ range n, t^i) := by simp only [pow_succ', ← mul_assoc, ← mul_sum]
        _ ≤ _ := by
          calc
            _ ≤ (C*D*S^n)*t*2 := mul_le_mul_of_nonneg_left (htSum n) (by positivity)
            _ = _ := by ring
    have he : B 0 * Q n = A n - ∑ i ∈ range n, B (i+1)*Q (n-(i+1)) := by linarith
    have hDn : m*D = 2*C := by dsimp [D]; field_simp
    apply le_of_mul_le_mul_left _ hm
    calc
      m * ‖Q n‖ ≤ ‖B 0 * Q n‖ := by rw [norm_mul]; gcongr
      _ ≤ C*S^n + (2*t*C)*D*S^n := by rw [he]; exact (norm_sub_le _ _).trans (add_le_add ha htail)
      _ ≤ m*(D*S^n) := by
        have hterm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htC hD.le) (pow_nonneg hS.le n)
        nlinarith [congrArg (fun z : ℝ => z*S^n) hDn]

lemma diag_growth (p : FormalMultilinearSeries ℝ E ℝ) (hp : 0 < p.radius) (a : E) {r : ℝ} (hr : 0 < r) (d : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x ∈ Metric.closedBall a r, ∀ n, ‖diagonal p (d+n) x‖ ≤ C*R^n := by
  obtain ⟨C, R, hC, hR, hp⟩ := p.le_mul_pow_of_radius_pos hp
  have hpos : 0 < R*(r+‖a‖) := by positivity
  refine ⟨C*(R*(r+‖a‖))^d, R*(r+‖a‖), by positivity, hpos, ?_⟩
  intro x hx n
  have hn : ‖x‖ ≤ r+‖a‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    calc
      ‖x‖ = ‖(x-a)+a‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ _ := by gcongr
  calc
    ‖diagonal p (d+n) x‖ ≤ ‖p (d+n)‖ * ‖x‖^(d+n) := by simpa [diagonal] using (p (d+n)).le_opNorm (fun _ => x)
    _ ≤ (C*R^(d+n))*(r+‖a‖)^(d+n) := by gcongr; exact hp _
    _ = _ := by rw [mul_assoc, ← mul_pow, pow_add, mul_assoc]

lemma on_unit_to_all (q : FormalMultilinearSeries ℝ E ℝ)
    (h : ∀ n x, ‖x‖ ≤ 1 → ‖diagonal q n x‖ ≤ C*R^n) : ∀ n x, ‖diagonal q n x‖ ≤ C*R^n*‖x‖^n := by
  intro n x
  by_cases hx : x = 0
  · subst x
    cases n with
    | zero => simpa using h 0 0 (by simp)
    | succ n =>
      have hz := diag_smul (q (n+1)) 0 (0:E)
      have hz' : diagonal q (n+1) 0 = 0 := by simpa [diagonal] using hz
      simp [hz']
  let y := ‖x‖⁻¹ • x
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖y‖ ≤ 1 := by simp [y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), hp.ne']
  have he : x = ‖x‖ • y := by simp [y, hp.ne']
  have hm : diagonal q n x = ‖x‖^n * diagonal q n y := by
    calc
      diagonal q n x = diagonal q n (‖x‖ • y) := congrArg (diagonal q n) he
      _ = _ := diag_smul _ _ _
  rw [hm, norm_mul, Real.norm_of_nonneg (by positivity), mul_comm (C*R^n)]
  gcongr
  exact h n y hy

lemma glued_growth {pf pg q : FormalMultilinearSeries ℝ E ℝ} (hf : 0 < pf.radius) (hg : 0 < pg.radius)
    {d : ℕ} {a : E} (ha : diagonal pg d a ≠ 0) (hz : ∀ i < d, ∀ x, diagonal pg i x = 0)
    (hj : ∀ n x, diagonal pf n x = ∑ i ∈ range (n+1), diagonal pg i x * diagonal q (n-i) x) :
    ∃ D S : ℝ, 0 < D ∧ 0 < S ∧ ∀ n x, ‖diagonal q n x‖ ≤ D*S^n*‖x‖^n := by
  let m := ‖diagonal pg d a‖ / 2
  have hma : 0 < ‖diagonal pg d a‖ := norm_pos_iff.mpr ha
  have hm : 0 < m := by dsimp [m]; positivity
  have hmem : {x : E | m < ‖diagonal pg d x‖} ∈ 𝓝 a :=
    (isOpen_lt continuous_const (diag_cont (pg d)).norm).mem_nhds (half_lt_self hma)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hmem
  have hr2 : 0 < r/2 := by positivity
  obtain ⟨Cf, Rf, hCf, hRf, hF⟩ := diag_growth pf hf a hr2 d
  obtain ⟨Cg, Rg, hCg, hRg, hG⟩ := diag_growth pg hg a hr2 d
  let C := max Cf Cg
  let R := max Rf Rg
  have hC : 0 < C := hCf.trans_le (le_max_left ..)
  have hR : 0 < R := hRf.trans_le (le_max_left ..)
  let D := 2*C/m
  let S := (2+4*C/m)*R
  have hD : 0 < D := by dsimp [D]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hK : 0 < 2 * Real.exp 1 / (r/2) := by positivity
  refine ⟨D, S * (2 * Real.exp 1 / (r/2)), hD, mul_pos hS hK, on_unit_to_all q ?_⟩
  intro n x hx
  have hlocal (y : E) (hy : y ∈ Metric.closedBall a (r/2)) : ‖diagonal q n y‖ ≤ D * S^n := by
    have hby : y ∈ Metric.ball a r := Metric.closedBall_subset_ball (by linarith) hy
    have hmy : m ≤ ‖diagonal pg d y‖ := le_of_lt (hr' hby)
    have hfy (i : ℕ) : ‖diagonal pf (d+i) y‖ ≤ C*R^i := by
      refine (hF y hy i).trans ?_
      gcongr <;> exact le_max_left ..
    have hgy (i : ℕ) : ‖diagonal pg (d+i) y‖ ≤ C*R^i := by
      refine (hG y hy i).trans ?_
      gcongr <;> exact le_max_right ..
    exact quotient_growth (fun i => diagonal pf (d+i) y) (fun i => diagonal pg (d+i) y) (fun i => diagonal q i y)
      hC hR hm (by simpa using hmy) hfy hgy
      (fun i => (hj (d+i) y).trans (conv_shift (fun j => diagonal pg j y) (fun j => diagonal q j y) d i (fun j hj => hz j hj y))) n
  simpa only [diagonal, mul_pow, ← mul_assoc] using diag_transfer (q n) hr2 (show 0 ≤ D*S^n by positivity) hlocal x hx

lemma recover {f g : E → ℝ} {pf pg q : FormalMultilinearSeries ℝ E ℝ} {r : ℝ≥0}
    (hr : 0 < r) (hf : HasFPowerSeriesOnBall f pf 0 r) (hg : HasFPowerSeriesOnBall g pg 0 r)
    (hj : ∀ n x, diagonal pf n x = ∑ i ∈ range (n+1), diagonal pg i x * diagonal q (n-i) x)
    {D S : ℝ} (hD : 0 ≤ D) (hS : 0 < S) (hSr : S*(r:ℝ) < 1)
    (hq : ∀ n x, ‖diagonal q n x‖ ≤ D*S^n*‖x‖^n) :
    ∃ h : E → ℝ, Continuous h ∧ Set.EqOn f (fun x => h x * g x) (Metric.ball 0 (r:ℝ)) := by
  let c : E → E := fun x => ((r:ℝ) / max (r:ℝ) ‖x‖) • x
  have hrR : 0 < (r:ℝ) := by exact_mod_cast hr
  have hm (x : E) : 0 < max (r:ℝ) ‖x‖ := hrR.trans_le (le_max_left ..)
  have hc : Continuous c := (continuous_const.div (continuous_const.max continuous_norm) (fun x => (hm x).ne')).smul continuous_id
  have hcb (x : E) : ‖c x‖ ≤ r := by
    dsimp [c]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (hm x)]
    gcongr
    exact le_max_right ..
  have hcId (x : E) (hx : ‖x‖ ≤ r) : c x = x := by
    simp [c, max_eq_left hx, hrR.ne']
  have hs : Summable (fun n => D * (S*(r:ℝ))^n) := (summable_geometric_of_lt_one (by positivity) hSr).mul_left D
  have hb (n : ℕ) (x : E) : ‖diagonal q n (c x)‖ ≤ D*(S*(r:ℝ))^n := by
    refine (hq n (c x)).trans ?_
    rw [mul_pow, ← mul_assoc]
    gcongr
    exact hcb x
  refine ⟨fun x => ∑' n, diagonal q n (c x), continuous_tsum (fun n => (diag_cont (q n)).comp hc) hs hb, ?_⟩
  intro x hx
  have hxb : ‖x‖ < r := mem_ball_zero_iff.mp hx
  have hx' : x ∈ Metric.eball (0:E) r := by simpa using hx
  have Hf := hf.hasSum hx'
  have Hg := hg.hasSum hx'
  have Hgn := pg.summable_norm_apply (Metric.eball_subset_eball hg.r_le hx')
  have Hqn := hs.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hb n x)
  rw [hcId x hxb.le] at Hqn
  have hh := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm Hgn Hqn
  change (∑' n, diagonal pg n x) * (∑' n, diagonal q n x) =
    ∑' n, ∑ i ∈ range (n+1), diagonal pg i x * diagonal q (n-i) x at hh
  simp only [← hj] at hh
  rw [show (∑' n, diagonal pf n x) = f x by simpa only [diagonal, zero_add] using Hf.tsum_eq,
      show (∑' n, diagonal pg n x) = g x by simpa only [diagonal, zero_add] using Hg.tsum_eq] at hh
  simpa [hcId x hxb.le, mul_comm] using hh.symm
end Division437819

open Division437819

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_437819.main := by
  intro X _ _ _ f g hf hg H
  classical
  suffices h : ∃ h : X → ℝ, Continuous h ∧ ∃ r : ℝ, 0 < r ∧
      Set.EqOn f (fun x => h x * g x) (Metric.ball 0 r) by
    obtain ⟨h, hc, r, hr, he⟩ := h
    refine ⟨h, hc, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : X) hr] with x hx
    exact he hx
  obtain ⟨pf, rf, hpf⟩ := hf 0 (Set.mem_univ _)
  obtain ⟨pg, rg, hpg⟩ := hg 0 (Set.mem_univ _)
  choose C h hC hAnal hErr using H
  have hp (n : ℕ) : AnalyticAt ℝ (h n) (0:X) := hAnal n 0 (Set.mem_univ _)
  choose P hP using hp
  have hj (N k : ℕ) (hk : k ≤ N) (x : X) : diagonal pf k x =
      ∑ i ∈ range (k+1), diagonal pg i x * diagonal (P N) (k-i) x := by
    have hps := hpf.hasFPowerSeriesAt.sub (pj_has hpg.hasFPowerSeriesAt (hP N))
    have hb : (f - fun x => g x * h N x) =O[𝓝 0] (fun x : X => ‖x‖^(N+1)) := by
      refine IsBigO.of_bound (C N) (Eventually.of_forall fun x => ?_)
      simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) _), mul_comm (g x)] using hErr N x
    have hz := jets_vanish hps hb k hk x
    have he : diagonal (pf - pj pg (P N)) k x = diagonal pf k x - diagonal (pj pg (P N)) k x := rfl
    rw [he, pj_apply] at hz
    exact sub_eq_zero.mp hz
  by_cases Hnz : ∃ n, ∃ x, diagonal pg n x ≠ 0
  · let d := Nat.find Hnz
    obtain ⟨a, ha⟩ := Nat.find_spec Hnz
    have hz (i : ℕ) (hi : i < d) (x : X) : diagonal pg i x = 0 := by
      by_contra hx
      exact (not_lt_of_ge (Nat.find_min' Hnz ⟨x, hx⟩)) hi
    obtain ⟨q, hq⟩ := glue_jets P hj ha hz
    obtain ⟨D, S, hD, hS, hbound⟩ := glued_growth (hpf.r_pos.trans_le hpf.r_le) (hpg.r_pos.trans_le hpg.r_le) ha hz hq
    have hpmin : 0 < min (min rf rg) (ENNReal.ofReal (1/S)) := lt_min (lt_min hpf.r_pos hpg.r_pos) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpmin
    obtain ⟨hfrg, hrS⟩ := lt_min_iff.mp hr'
    have hr0 : 0 < r := by exact_mod_cast hr
    have hrlt : (r:ℝ) < 1/S := by rwa [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at hrS
    have hsr : S * (r:ℝ) < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hS).mp hrlt
    obtain ⟨hh, hhc, hhe⟩ := recover hr0 (hpf.mono hr (lt_min_iff.mp hfrg).1.le) (hpg.mono hr (lt_min_iff.mp hfrg).2.le) hq hD.le hS hsr hbound
    exact ⟨hh, hhc, r, by exact_mod_cast hr0, hhe⟩
  · push Not at Hnz
    obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpf.r_pos
    have hrf : ∀ n x, diagonal pf n x = 0 := by
      intro n x
      rw [hj n n le_rfl x]
      simp [Hnz]
    refine ⟨fun _ => 0, continuous_const, (r:ℝ), by exact_mod_cast hr, ?_⟩
    intro x hx
    have hx' : x ∈ Metric.eball (0:X) r := by simpa using hx
    have hf0 := (hpf.hasSum (Metric.eball_subset_eball hr'.le hx')).tsum_eq
    change (∑' n, diagonal pf n x) = f (0+x) at hf0
    simpa [hrf] using hf0.symm