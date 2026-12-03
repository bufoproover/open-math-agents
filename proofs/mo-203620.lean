import OMAStatements.S_mo_203620

open Set Filter OMA.S_mo_203620
open scoped Topology ContDiff RealInnerProductSpace

namespace OMA.Billiard
noncomputable def pt (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]

@[simp] lemma pt_zero (a b : ℝ) : pt a b 0 = a := rfl
@[simp] lemma pt_one (a b : ℝ) : pt a b 1 = b := rfl

lemma coord (p : Plane) : pt (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

lemma inner_coord (p q : Plane) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

lemma pt_cont : Continuous (fun p : ℝ × ℝ => pt p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  exact continuous_pi (fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)

lemma ccoord (i : Fin 2) : Continuous (fun p : Plane => p i) := by
  fun_prop

noncomputable def epi (f : ℝ → ℝ) : Set Plane := {p | f (p 0) < p 1}

lemma epi_open {f : ℝ → ℝ} (hf : Continuous f) : IsOpen (epi f) :=
  isOpen_lt (hf.comp (ccoord 0)) (ccoord 1)

lemma epi_conn {f : ℝ → ℝ} (hf : Continuous f) : IsConnected (epi f) := by
  let F : ℝ × ℝ → Plane := fun p => pt p.1 (f p.1 + p.2)
  have hF : Continuous F := pt_cont.comp (continuous_fst.prodMk ((hf.comp continuous_fst).add continuous_snd))
  have he : F '' (univ ×ˢ Ioi 0) = epi f := by
    ext p
    constructor
    · rintro ⟨⟨x,y⟩, ⟨_, hy⟩, rfl⟩
      change 0 < y at hy
      change f (pt x (f x + y) 0) < pt x (f x + y) 1
      simp [hy]
    · intro hp
      change f (p 0) < p 1 at hp
      refine ⟨(p 0, p 1 - f (p 0)), ⟨mem_univ _, sub_pos.mpr hp⟩, ?_⟩
      dsimp [F]
      rw [add_sub_cancel]
      exact coord p
  rw [← he]
  exact (isConnected_univ.prod (isConnected_Ioi : IsConnected (Ioi (0 : ℝ)))).image F hF.continuousOn

lemma epi_closure {f : ℝ → ℝ} (hf : Continuous f) : closure (epi f) = {p | f (p 0) ≤ p 1} := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (isClosed_le (hf.comp (ccoord 0)) (ccoord 1))
    intro p hp
    exact show f (p 0) ≤ p 1 from le_of_lt hp
  · intro p hp
    change f (p 0) ≤ p 1 at hp
    have h : Tendsto (fun s : ℝ => pt (p 0) (p 1 + s)) (𝓝[>] 0) (𝓝 p) := by
      have hc : Continuous (fun s : ℝ => pt (p 0) (p 1 + s)) :=
        pt_cont.comp (continuous_const.prodMk (continuous_const.add continuous_id))
      simpa [ContinuousWithinAt, coord] using (hc.continuousAt (x := 0)).continuousWithinAt (s := Ioi (0 : ℝ))
    apply mem_closure_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    change f (pt (p 0) (p 1 + s) 0) < pt (p 0) (p 1 + s) 1
    simp only [pt_zero, pt_one]
    linarith

lemma epi_front {f : ℝ → ℝ} (hf : Continuous f) (p : Plane) :
    p ∈ frontier (epi f) ↔ p 1 = f (p 0) := by
  rw [frontier, (epi_open hf).interior_eq, epi_closure hf]
  change (f (p 0) ≤ p 1 ∧ ¬ f (p 0) < p 1) ↔ _
  constructor
  · rintro ⟨h,h'⟩
    exact le_antisymm (le_of_not_gt h') h
  · intro h
    rw [h]
    exact ⟨le_rfl, lt_irrefl _⟩

noncomputable def sc (b : ℝ) := Real.sqrt (1 + b^2)
lemma sc_pos (b : ℝ) : 0 < sc b := Real.sqrt_pos.2 (by positivity)
lemma sc_sq (b : ℝ) : sc b ^ 2 = 1 + b^2 := Real.sq_sqrt (by positivity)

lemma unit_pt (a b : ℝ) (h : a^2+b^2=1) : ‖pt a b‖ = 1 := by
  have he := real_inner_self_eq_norm_sq (pt a b)
  rw [inner_coord] at he
  simp only [pt_zero, pt_one] at he
  nlinarith [norm_nonneg (pt a b)]

noncomputable def normal (b : ℝ) := pt (-b / sc b) (1 / sc b)
noncomputable def tangent (b : ℝ) := pt (1 / sc b) (b / sc b)

set_option maxHeartbeats 400000 in
lemma normal_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (hb : HasDerivAt f b a) : SmoothInwardNormal (epi f) (pt a (f a)) (normal b) := by
  let d := sc b
  have hd : 0 < d := sc_pos b
  have hd' : d ^ 2 = 1 + b ^ 2 := sc_sq b
  let u : ℝ → ℝ := fun z => ((z-a) + b * (f z-f a)) / d
  let v : ℝ → ℝ := fun z => (f z-f a - b * (z-a)) / d
  have hu0 : u a = 0 := by simp [u]
  have hv0 : v a = 0 := by simp [v]
  have hU (z : ℝ) : HasDerivAt u ((1 + b * deriv f z)/d) z := by
    apply HasDerivAt.div_const
    exact ((hasDerivAt_id z).sub_const a).add (((hf.differentiable (by simp) z).hasDerivAt.sub_const (f a)).const_mul b)
  have hu' : HasDerivAt u d a := by
    convert hU a using 1
    rw [hb.deriv]
    apply (eq_div_iff hd.ne').2
    nlinarith
  have hv' : HasDerivAt v 0 a := by
    have h : HasDerivAt v ((b - b * 1)/d) a :=
      ((hb.sub_const (f a)).sub (((hasDerivAt_id a).sub_const a).const_mul b)).div_const d
    simpa only [mul_one, sub_self, zero_div] using h
  have hu : ContDiff ℝ ∞ u := by
    unfold u
    fun_prop
  have hv : ContDiff ℝ ∞ v := by
    unfold v
    fun_prop
  let E := hu.contDiffAt.toOpenPartialHomeomorph u (hu'.hasFDerivAt_equiv hd.ne') (by simp)
  have hEs : a ∈ E.source := hu.contDiffAt.mem_toOpenPartialHomeomorph_source (hu'.hasFDerivAt_equiv hd.ne') (by simp)
  have hEt : 0 ∈ E.target := hu0 ▸ E.map_source hEs
  have hEa : E.symm 0 = a := hu0 ▸ E.left_inv hEs
  have hEi : ContDiffAt ℝ ∞ E.symm 0 := by
    apply E.contDiffAt_symm_deriv hd.ne' hEt
    · rw [hEa]
      exact hu'
    · exact hu.contDiffAt
  let g : ℝ → ℝ := v ∘ E.symm
  have hg0 : g 0 = 0 := by simp [g,hEa,hv0]
  have hg' : HasDerivAt g 0 0 := by
    have hh : HasDerivAt v 0 (E.symm 0) := hEa.symm ▸ hv'
    simpa [g, Function.comp_def] using hh.comp 0 (hEi.differentiableAt (by simp)).hasDerivAt
  let J : Set ℝ := {z | 0 < (1+b*deriv f z)/d}
  have hJ : IsOpen J := isOpen_lt continuous_const (by
    have := hf.continuous_deriv (by simp)
    fun_prop)
  have hJa : a ∈ J := by
    change 0 < (1 + b * deriv f a) / d
    rw [hb.deriv]
    exact div_pos (by nlinarith [sq_nonneg b]) hd
  obtain ⟨k, hk, hks⟩ := Metric.mem_nhds_iff.1 (hJ.mem_nhds hJa)
  have hmono : StrictMonoOn u (Metric.ball a k) := by
    apply strictMonoOn_of_deriv_pos (convex_ball _ _) hu.continuous.continuousOn
    intro z hz
    rw [(hU z).deriv]
    exact hks (interior_subset hz)
  let U : Plane → ℝ := fun p => inner ℝ (p - pt a (f a)) (tangent b)
  have hUc : Continuous U := by unfold U; fun_prop
  have hU0 : U (pt a (f a)) = 0 := by simp [U]
  have hG : ∀ᶠ y in 𝓝 0, y ∈ E.target ∧ E.symm y ∈ Metric.ball a k := by
    have h1 : ∀ᶠ y in 𝓝 0, y ∈ E.target := E.open_target.mem_nhds hEt
    exact h1.and (hEi.continuousAt (hEa.symm ▸ Metric.ball_mem_nhds a hk))
  have hnb : ∀ᶠ p in 𝓝 (pt a (f a)), p 0 ∈ Metric.ball a k ∧ U p ∈ E.target ∧ E.symm (U p) ∈ Metric.ball a k := by
    have h1 : ∀ᶠ p in 𝓝 (pt a (f a)), p 0 ∈ Metric.ball a k :=
      (ccoord 0).continuousAt (x := pt a (f a)) (Metric.ball_mem_nhds a hk)
    have hc : Tendsto U (𝓝 (pt a (f a))) (𝓝 0) := by
      rw [← hU0]
      exact hUc.continuousAt
    exact h1.and (hc.eventually hG)
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.mem_nhds_iff.1 hnb
  obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.mem_nhds_iff.1 hG
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hunit : (1/d)^2 + (b/d)^2 = 1 := by
    field_simp [hd.ne']
    nlinarith
  refine ⟨unit_pt _ _ ?_, tangent b, r, g, unit_pt _ _ hunit, ?_, hr, ?_, hg0, hg', ?_⟩
  · change (-b/d)^2 + (1/d)^2 = 1
    rw [neg_div, neg_sq, add_comm]
    exact hunit
  · rw [inner_coord]
    change (1/d)*(-b/d) + (b/d)*(1/d) = 0
    ring
  · intro y hy
    have hy' : y ∈ Metric.ball 0 r₂ := by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hy.1, hy.2.trans_le (min_le_right _ _)⟩
    obtain ⟨hyE, hyJ⟩ := hr₂s hy'
    have hd₀ : 0 < (1 + b * deriv f (E.symm y)) / d := hks hyJ
    exact (hv.contDiffAt.comp y (E.contDiffAt_symm_deriv hd₀.ne' hyE (hU _) hu.contDiffAt)).contDiffWithinAt
  · intro p hp
    have hp₁ : p ∈ Metric.ball (pt a (f a)) r₁ := Metric.ball_subset_ball (min_le_left _ _) hp
    obtain ⟨hp₀, hpE, hz⟩ := hr₁s hp₁
    let z := E.symm (U p)
    have heq : u z = U p := E.right_inv hpE
    have hdiff : p 0 - z + b * (p 1-f z) = 0 := by
      rw [show U p = (p 0 - a) * (1/d) + (p 1-f a)*(b/d) by
        change inner ℝ (p - pt a (f a)) (tangent b) = _
        rw [inner_coord]; rfl] at heq
      dsimp [u] at heq
      field_simp [hd.ne'] at heq
      linarith
    have hvdiff : inner ℝ (p - pt a (f a)) (normal b) - g (U p) = d * (p 1-f z) := by
      rw [inner_coord]
      change (p 0-a)*(-b/d) + (p 1-f a)*(1/d) - v z = _
      dsimp [v]
      field_simp [hd.ne']
      linear_combination -b * hdiff - (p 1-f z) * hd'
    have hudiff : (u (p 0) - u z) * d = -b*(p 1-f (p 0)) := by
      dsimp [u]
      field_simp [hd.ne']
      linear_combination hdiff
    change f (p 0) < p 1 ↔ g (U p) < inner ℝ (p - pt a (f a)) (normal b)
    rw [← sub_pos, ← sub_pos (b := g (U p)), hvdiff, mul_pos_iff_of_pos_left hd]
    have hdif : p 0 - z = -b*(p 1-f z) := by linarith
    rcases lt_trichotomy 0 (-b) with h|h|h
    · rw [← mul_pos_iff_of_pos_left h, ← hudiff, mul_pos_iff_of_pos_right hd, sub_pos,
        ← mul_pos_iff_of_pos_left h, ← hdif, sub_pos]
      exact hmono.lt_iff_lt hz hp₀
    · have hh : p 0 = z := by rw [← h, zero_mul] at hdif; linarith
      rw [hh]
    · have hm (s : ℝ) : 0 < s ↔ (-b)*s < 0 := by
        simpa only [mul_zero] using (mul_lt_mul_left_of_neg h (a := s) (b := 0)).symm
      have hm' (s : ℝ) : s*d < 0 ↔ s < 0 := by
        have hh : 0 < (-s)*d ↔ 0 < -s := mul_pos_iff_of_pos_right hd
        simpa only [neg_mul, neg_pos] using hh
      rw [hm (p 1-f (p 0)), ← hudiff, hm', sub_neg, hm (p 1-f z), ← hdif, sub_neg]
      exact hmono.lt_iff_lt hp₀ hz

lemma cap {f : ℝ → ℝ} (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have key (i : ℕ) : ∃ C, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C :=
    (hfs.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support (hf.iteratedFDeriv i)
  choose C hC using key
  refine ⟨∑ i ∈ Finset.range (m+1), max 0 (C i), Finset.sum_nonneg (fun i _ => le_max_left _ _), ?_⟩
  intro i hi x
  exact (hC i x).trans ((le_max_right _ _).trans (Finset.single_le_sum (fun j _ => le_max_left _ _) (Finset.mem_range.2 (by omega))))

noncomputable def a (n : ℕ) : ℝ := (1/2)^n
lemma a_pos (n : ℕ) : 0 < a n := by unfold a; positivity
lemma a_succ (n : ℕ) : a (n+1) = a n / 2 := by simp [a, pow_succ, div_eq_mul_inv]
lemma a_anti : StrictAnti a := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [a_succ]
  linarith [a_pos n]
lemma a_lim : Tendsto a atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

noncomputable def bfun (n : ℕ) : ContDiffBump ((a (n+1) + a n)/2) :=
  ⟨(a n-a (n+1))/4, (a n-a (n+1))/2,
   by linarith [a_anti (Nat.lt_succ_self n)], by linarith [a_anti (Nat.lt_succ_self n)]⟩

lemma bmem (n : ℕ) (x : ℝ) : x ∈ Metric.ball ((a (n+1) + a n)/2) (bfun n).rOut ↔
    x ∈ Ioo (a (n+1)) (a n) := by
  rw [Real.ball_eq_Ioo]
  change (_ - (a n-a (n+1))/2 < x ∧ x < _ + (a n-a (n+1))/2) ↔ _
  rw [mem_Ioo]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

lemma smooth_base : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ≤ 0) ∧ f 0 = 0 ∧
    (∀ n, f (a n) = 0) ∧ (∀ n x, x ∈ Ioo (a (n+1)) (a n) → f x < 0) := by
  have H (n : ℕ) := cap (bfun n).hasCompactSupport (bfun n).contDiff n
  choose C hC hbound using H
  let w : ℕ → ℝ := fun n => a n / (C n + 1)
  have hw (n : ℕ) : 0 < w n := div_pos (a_pos n) (by linarith [hC n])
  let g : ℕ → ℝ → ℝ := fun n => w n • (bfun n : ℝ → ℝ)
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := (bfun n).contDiff.const_smul (w n)
  have hga (n k : ℕ) (hk : k ≤ n) (x : ℝ) : ‖iteratedFDeriv ℝ k (g n) x‖ ≤ a n := by
    dsimp [g]
    rw [iteratedFDeriv_const_smul_apply (ContDiff.contDiffAt ((bfun n).contDiff (n := k))),
      norm_smul, Real.norm_eq_abs, abs_of_pos (hw n)]
    calc
      _ ≤ w n * C n := mul_le_mul_of_nonneg_left (hbound n k hk x) (hw n).le
      _ ≤ a n := by
        dsimp [w]
        have hC' : 0 < C n + 1 := by linarith [hC n]
        rw [div_mul_eq_mul_div, div_le_iff₀ hC']
        nlinarith [a_pos n]
  have hsum : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgs (x : ℝ) : Summable (fun n => g n x) := Summable.of_norm_bounded hsum fun n => by
    simpa only [norm_iteratedFDeriv_zero] using hga n 0 (Nat.zero_le n) x
  have hnon (x : ℝ) (n : ℕ) : 0 ≤ g n x := mul_nonneg (hw n).le (bfun n).nonneg
  refine ⟨fun x => - ∑' n, g n x, ?_, ?_, ?_, ?_, ?_⟩
  · apply ContDiff.neg
    have HH (N : ℕ∞) : ContDiff ℝ N (fun x => ∑' n, g n x) := by
      apply contDiff_tsum_of_eventually (v := fun _ => a) (fun n => (hg n).of_le (by exact_mod_cast le_top))
        (fun _ _ => hsum)
      intro k _
      rw [Nat.cofinite_eq_atTop]
      exact eventually_atTop.2 ⟨k, fun n hn x => hga n k hn x⟩
    exact HH ⊤
  · exact fun x => neg_nonpos.mpr (tsum_nonneg (hnon x))
  · have hz (n : ℕ) : bfun n 0 = 0 := by
      rw [← Function.notMem_support, (bfun n).support_eq, bmem]
      exact fun h => (not_lt_of_ge (a_pos (n+1)).le) h.1
    simp [g, hz]
  · intro n
    have hz (m : ℕ) : bfun m (a n) = 0 := by
      rw [← Function.notMem_support, (bfun m).support_eq, bmem]
      intro h
      rcases le_or_gt n m with hn|hn
      · exact (not_lt_of_ge (a_anti.antitone hn)) h.2
      · exact (not_lt_of_ge (a_anti.antitone (Nat.succ_le_of_lt hn))) h.1
    simp [g, hz]
  · intro n x hx
    apply neg_neg_of_pos
    apply lt_of_lt_of_le (b := g n x)
    · exact mul_pos (hw n) ((bfun n).pos_of_mem_ball ((bmem n x).2 hx))
    · exact (hgs x).le_tsum n (fun j _ => hnon x j)

lemma a_iso : IsDiscrete (range (fun n => -a n)) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro _ ⟨n, rfl⟩
  refine ⟨Ioo (-a n - a n/4) (-a n+a n/4), isOpen_Ioo, ?_⟩
  ext t
  constructor
  · rintro ⟨ht, ⟨m, rfl⟩⟩
    rcases lt_trichotomy m n with h|rfl|h
    · have hle := a_anti.antitone (Nat.succ_le_of_lt h)
      rw [a_succ] at hle
      change -a n - a n/4 < -a m ∧ _ at ht
      exfalso
      linarith [ht.1, a_pos n]
    · exact mem_singleton _
    · have hle := a_anti.antitone (Nat.succ_le_of_lt h)
      rw [a_succ] at hle
      change _ ∧ -a m < -a n+a n/4 at ht
      exfalso
      linarith [ht.2, a_pos n]
  · intro ht
    rw [mem_singleton_iff] at ht
    subst t
    exact ⟨⟨by linarith [a_pos n], by linarith [a_pos n]⟩, ⟨n, rfl⟩⟩

lemma zero_in_range {f : ℝ → ℝ} (hgap : ∀ n x, x ∈ Ioo (a (n+1)) (a n) → f x < 0)
    {x : ℝ} (hx : 0 < x) (hx' : x < 1) (h : f x = 0) : x ∈ range a := by
  have hex : ∃ N : ℕ, a N < x := ((tendsto_order.1 a_lim).2 x hx).exists
  have hN := Nat.find_spec hex
  rcases e : Nat.find hex with _|n
  · rw [e] at hN
    norm_num [a] at hN
    linarith
  · rw [e] at hN
    have hp : ¬ a n < x := Nat.find_min hex (by rw [e]; omega)
    rcases eq_or_lt_of_le (le_of_not_gt hp) with he|hlt
    · exact ⟨n, he.symm⟩
    · exfalso
      exact (hgap n x ⟨hN,hlt⟩).ne h

lemma not_conv {f : ℝ → ℝ} (hz : ∀ n, f (a n) = 0)
    (hg : ∀ n x, x ∈ Ioo (a (n+1)) (a n) → f x < 0) : ¬ Convex ℝ (epi f) := by
  intro hc
  have h1 : pt (3/8) 0 ∈ epi f := hg 1 _ (by norm_num [a])
  have h2 : pt (5/8) 0 ∈ epi f := hg 0 _ (by norm_num [a])
  have he := hc h1 h2 (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  change f ((1/2)*(3/8)+(1/2)*(5/8)) < (1/2)*0+(1/2)*0 at he
  norm_num at he
  have hzero := hz 1
  norm_num [a] at hzero
  linarith

noncomputable def path (t : ℝ) : Plane := (-t) • pt 1 0
lemma path_eq (t : ℝ) : path t = pt (-t) 0 := by
  ext i
  fin_cases i
  · change (-t)*1 = -t
    simp
  · change (-t)*0 = 0
    simp

lemma path_deriv (t : ℝ) : HasDerivAt path (-pt 1 0) t := by
  have hi : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
  have hh : HasDerivAt path ((-1:ℝ) • pt 1 0) t := hi.smul_const _
  rwa [neg_one_smul] at hh

end OMA.Billiard

open OMA.Billiard

-- The path is horizontal at unit speed. At each isolated point of contact
-- with the graph of f its velocity is tangent, so the reflection fixes it.
theorem OMA.solution : type_of% @OMA.S_mo_203620.main := by
  obtain ⟨f, hf, hneg, hf0, hz, hg⟩ := smooth_base
  refine ⟨epi f, epi_open hf.continuous, epi_conn hf.continuous, not_conv hz hg, ?_, ?_⟩
  · intro p hp
    have hp' := (epi_front hf.continuous p).1 hp
    have he : pt (p 0) (f (p 0)) = p := hp' ▸ coord p
    rw [← he]
    exact ⟨_, normal_smooth hf ((hf.differentiable (by simp) (p 0)).hasDerivAt)⟩
  let I : Set ℝ := Ioo (-1) 0
  have hI : IsOpen I := isOpen_Ioo
  have hc : Continuous path := continuous_neg.smul continuous_const
  have hhit (t : ℝ) : path t ∈ frontier (epi f) ↔ f (-t) = 0 := by
    rw [epi_front hf.continuous, path_eq]
    simp [eq_comm]
  have hτ : Tendsto (fun n => -a (n+1)) atTop (𝓝 0) := by
    have h := (a_lim.comp (tendsto_add_atTop_nat 1)).neg
    simpa only [Function.comp_apply, neg_zero] using h
  refine ⟨I, path, fun n => -a (n+1), 0, pt 0 0, ?_, ?_, ?_, hτ, ?_, ?_⟩
  · refine ⟨ordConnected_Ioo, hc.continuousOn, ?_, ?_, ?_, ?_⟩
    · intro t _
      rw [epi_closure hf.continuous, path_eq]
      exact hneg _
    · apply a_iso.mono
      rintro t ⟨ht, ht'⟩
      change -1 < t ∧ t < 0 at ht
      obtain ⟨n, hn⟩ := zero_in_range hg (by linarith [ht.2]) (by linarith [ht.1]) ((hhit t).1 ht')
      exact ⟨n, by linarith⟩
    · intro t ht _
      change -1 < t ∧ t < 0 at ht
      let ε := min ((t+1)/2) (-t/2)
      have he : 0 < ε := by
        dsimp [ε]
        apply lt_min <;> linarith [ht.1, ht.2]
      refine ⟨ε, -pt 1 0, he, ?_, ?_⟩
      · intro s hs
        exact ⟨by linarith [hs.1, min_le_left ((t+1)/2) (-t/2), ht.1],
          by linarith [hs.2, min_le_right ((t+1)/2) (-t/2), ht.2]⟩
      · intro s _
        simp only [path, smul_neg, ← neg_smul, ← add_smul]
        congr 1
        ring
    · intro t ht ht'
      have ht0 := (hhit t).1 ht'
      have hmax : IsLocalMax f (-t) := by
        apply Filter.Eventually.of_forall
        intro x
        simpa only [ht0] using hneg x
      have hdz := hmax.deriv_eq_zero
      have hder : HasDerivAt f 0 (-t) := by
        simpa only [hdz] using ((hf.differentiable (by simp)) (-t)).hasDerivAt
      refine ⟨hI.interior_eq.symm ▸ ht, normal 0, -pt 1 0, -pt 1 0, ?_,
        (path_deriv t).hasDerivWithinAt, (path_deriv t).hasDerivWithinAt, ?_⟩
      · simpa only [ht0, path_eq] using normal_smooth hf hder
      · rw [inner_coord]
        change -pt 1 0 = -pt 1 0 - (2*((-1)*(-0/sc 0) + (-0)*(1/sc 0))) • normal 0
        simp
  · intro m n h
    exact neg_lt_neg (a_anti (Nat.succ_lt_succ h))
  · intro n
    refine ⟨⟨?_, neg_lt_zero.mpr (a_pos (n+1))⟩, (hhit _).2 (by rw [neg_neg, hz])⟩
    exact neg_lt_neg (show a (n+1) < 1 from (a_anti (Nat.succ_pos n)).trans_le (by norm_num [a]))
  · exact (epi_front hf.continuous _).2 hf0.symm
  · have he : path 0 = pt 0 0 := by rw [path_eq, neg_zero]
    rw [← he]
    exact hc.continuousAt.tendsto.comp hτ
