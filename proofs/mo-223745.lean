import OMAStatements.S_mo_223745

open OMA.S_mo_223745 MeasureTheory Filter Set
open scoped Topology ContDiff

namespace OMAHeat

noncomputable def K (t r : ℝ) : ℝ := (4 * Real.pi * t)⁻¹ * Real.exp (-(r / (4 * t)))
noncomputable def D (t r : ℝ) : ℝ := (4 * Real.pi * t ^ 2)⁻¹ * ((r / (4 * t) - 1) * Real.exp (-(r / (4 * t))))
abbrev J := Ioo (1/2 : ℝ) 3

lemma K_deriv (r t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => K s r) (D t r) t := by
  have h1 := ((hasDerivAt_id t).const_mul (4 * Real.pi)).inv (by positivity)
  have h2 := ((hasDerivAt_const t r).div ((hasDerivAt_id t).const_mul 4) (by positivity)).neg.exp
  have h := h1.mul h2
  convert h using 1 <;> try rfl
  change D t r = -(4*Real.pi*1)/(4*Real.pi*t)^2 * Real.exp (-(r/(4*t))) +
    (4*Real.pi*t)⁻¹ * (Real.exp (-(r/(4*t))) * -((0*(4*t)-r*(4*1))/(4*t)^2))
  unfold D
  field_simp [ht.ne', Real.pi_ne_zero]
  ring

lemma kernel_bound {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ J) :
    ‖K t r‖ ≤ 4 * Real.exp (-r / 24) ∧ ‖D t r‖ ≤ 4 * Real.exp (-r / 24) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hp := Real.pi_gt_three
  let q := r / (4*t)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqe : r / 24 ≤ q/2 := by
    dsimp [q]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    apply (le_div_iff₀ (by positivity : 0 < 4*t)).2
    nlinarith [mul_nonneg hr (sub_nonneg.mpr ht.2.le)]
  have ha : (4 * Real.pi * t)⁻¹ ≤ 1 := by
    apply (inv_le_one₀ (by positivity)).2
    nlinarith [mul_nonneg (show 0 ≤ Real.pi-1 by linarith) (show 0 ≤ t-1/2 by linarith [ht.1]), ht.1]
  have hb : (4 * Real.pi * t^2)⁻¹ ≤ 1 := by
    apply (inv_le_one₀ (by positivity)).2
    have hsq : (1/2 : ℝ)^2 ≤ t^2 := by gcongr; exact ht.1.le
    nlinarith [mul_nonneg (show 0 ≤ Real.pi-1 by linarith) (show 0 ≤ t^2-1/4 by linarith)]
  have hc : |q-1| ≤ 2 * Real.exp (q/2) := by
    rw [abs_le]
    constructor <;> linarith [Real.add_one_le_exp (q/2)]
  constructor
  · unfold K
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ 1 * Real.exp (-q) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ ≤ 4 * Real.exp (-r/24) := by
        have he := Real.exp_le_exp.mpr (show -q ≤ -r/24 by linarith)
        linarith [Real.exp_pos (-r/24)]
  · unfold D
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (4 * Real.pi * t^2)⁻¹),
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    change (4 * Real.pi * t^2)⁻¹ * (|q-1| * Real.exp (-q)) ≤ _
    calc
      _ ≤ 1 * ((2 * Real.exp (q/2)) * Real.exp (-q)) :=
        mul_le_mul hb (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) (by positivity) (by norm_num)
      _ = 2 * Real.exp (-(q/2)) := by rw [one_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 4 * Real.exp (-r/24) := by
        have he := Real.exp_le_exp.mpr (show -(q/2) ≤ -r/24 by linarith)
        linarith [Real.exp_pos (-r/24)]

lemma small_exp {r : ℝ} (hr : 0 ≤ r) : 4 * Real.exp (-r/24) ≤ 4 := by
  have h := Real.exp_le_exp.mpr (show -r/24 ≤ 0 by linarith)
  rw [Real.exp_zero] at h
  linarith

noncomputable def G (x : Plane) : ℝ := (4 * Real.exp (1/24)) * Real.exp (-(1/48) * ‖x‖ ^ 2)

lemma G_int : Integrable G := by
  let c : ℝ := 1/48
  let g : ℝ → ℝ := fun x => Real.exp (-c * x^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (by norm_num [c])
  have h1 : Integrable (fun z : (Fin 2 → ℝ) => g (z 0) * g (z 1)) := by
    have h := (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))).integrable_comp (hg.mul_prod hg).aestronglyMeasurable
    exact h.mpr (hg.mul_prod hg)
  have hi : Integrable (fun x : Plane => Real.exp (-c * ‖x‖ ^ 2)) := by
    refine ((PiLp.volume_preserving_toLp (Fin 2)).integrable_comp
      (g := fun x : Plane => Real.exp (-c * ‖x‖ ^ 2)) (by fun_prop)).mp (h1.congr (Eventually.of_forall ?_))
    intro x
    change g (x 0) * g (x 1) = Real.exp (-c * ‖WithLp.toLp 2 x‖ ^ 2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    dsimp [g]
    rw [← Real.exp_add]
    simp only [sq_abs]
    congr 1
    ring
  exact hi.const_mul _

lemma norm_center (x c : Plane) : ‖c‖ ≤ ‖x-c‖ + ‖x‖ := by
  rw [norm_sub_rev x c]
  simpa only [sub_add_cancel] using norm_add_le (c-x) x

lemma tail {x y : Plane} (hy : ‖y‖ ≤ 1) : 4 * Real.exp (- ‖x-y‖ ^ 2 / 24) ≤ G x := by
  have h := norm_center y x
  rw [norm_sub_rev y x] at h
  have h' : ‖x‖ ^ 2 ≤ (‖x-y‖ + 1)^2 := by gcongr; linarith
  have he : -‖x-y‖^2/24 ≤ 1/24 + -(1/48)*‖x‖^2 := by
    nlinarith [sq_nonneg (‖x-y‖-1)]
  unfold G
  rw [mul_assoc, ← Real.exp_add]
  gcongr

lemma kernel_cts : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (J ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (J ×ˢ univ) := by
  have ht (p : ℝ × ℝ) (hp : p ∈ J ×ˢ univ) : 0 < p.1 := by linarith [hp.1.1]
  have hq : ContinuousOn (fun p : ℝ × ℝ => p.2 / (4*p.1)) (J ×ˢ univ) :=
    continuous_snd.continuousOn.div (by fun_prop) (fun p hp => by have := ht p hp; positivity)
  have h1 : ContinuousOn (fun p : ℝ × ℝ => (4*Real.pi*p.1)⁻¹) (J ×ˢ univ) :=
    ContinuousOn.inv₀ (by fun_prop) (fun p hp => by have := ht p hp; positivity)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => (4*Real.pi*p.1^2)⁻¹) (J ×ˢ univ) :=
    ContinuousOn.inv₀ (by fun_prop) (fun p hp => by have := ht p hp; positivity)
  have he := Real.continuous_exp.comp_continuousOn hq.neg
  exact ⟨h1.mul he, h2.mul ((hq.sub continuousOn_const).mul he)⟩

noncomputable def conv (F : ℝ → ℝ → ℝ) (u : Plane → ℝ) (t : ℝ) (x : Plane) : ℝ := ∫ y, F t (‖x-y‖^2) * u y
noncomputable def H (u : Plane → ℝ) (t : ℝ) : ℝ := ∫ x, conv K u t x * conv D u t x
noncomputable def corr (u v : Plane → ℝ) (t : ℝ) : ℝ := ∫ x, conv D u t x * v x

lemma mul_int {f u : Plane → ℝ} (hf : Continuous f) (hu : Continuous u) (hs : HasCompactSupport u) :
    Integrable (fun x => f x * u x) := (hf.mul hu).integrable_of_hasCompactSupport hs.mul_left

lemma conv_bound {F : ℝ → ℝ → ℝ} {u : Plane → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    (hn : ∀ x, 0 ≤ u x) (hm : ∫ x, u x = 1) {t : ℝ} {x : Plane} {B : ℝ}
    (hb : ∀ y, u y ≠ 0 → ‖F t (‖x-y‖^2)‖ ≤ B) : ‖conv F u t x‖ ≤ B := by
  have hj := (hu.integrable_of_hasCompactSupport (μ := volume) hs).const_mul B
  have hh := norm_integral_le_of_norm_le hj (Eventually.of_forall (fun y => show ‖F t (‖x-y‖^2)*u y‖ ≤ B*u y from by
    by_cases hy : u y = 0
    · simp [hy]
    · rw [norm_mul, Real.norm_of_nonneg (hn y)]
      exact mul_le_mul_of_nonneg_right (hb y hy) (hn y)))
  simpa only [integral_const_mul, hm, mul_one, conv] using hh

lemma proj {X : Type} [TopologicalSpace X] (F : ℝ → X → ℝ)
    (hc : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (J ×ˢ univ)) :
    (∀ t ∈ J, Continuous (F t)) ∧ (∀ x, ContinuousOn (fun t => F t x) J) := by
  constructor
  · intro t ht
    rw [← continuousOn_univ]
    exact hc.comp (by fun_prop : ContinuousOn (fun x : X => (t,x)) univ) (fun x _ => ⟨ht, mem_univ _⟩)
  · intro x
    exact hc.comp (by fun_prop : ContinuousOn (fun t : ℝ => (t,x)) J) (fun t ht => ⟨ht, mem_univ _⟩)

lemma conv_cts {F : ℝ → ℝ → ℝ} {u : Plane → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (J ×ˢ univ))
    (hb : ∀ t ∈ J, ∀ r ≥ 0, ‖F t r‖ ≤ 4) :
    ContinuousOn (fun p : ℝ × Plane => conv F u p.1 p.2) (J ×ˢ univ) := by
  have hc := (proj F hF).1
  refine continuousOn_of_dominated (bound := fun y => 4 * ‖u y‖) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((hc p.1 hp.1).comp (by fun_prop) |>.mul hu).aestronglyMeasurable
  · intro p hp
    exact Eventually.of_forall (fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb p.1 hp.1 _ (sq_nonneg _)) (norm_nonneg _))
  · exact (hu.integrable_of_hasCompactSupport hs).norm.const_mul 4
  · apply Eventually.of_forall
    intro y
    exact (hF.comp (by fun_prop : ContinuousOn (fun p : ℝ × Plane => (p.1,‖p.2-y‖^2)) (J ×ˢ univ))
      (fun p hp => ⟨hp.1, mem_univ _⟩)).mul continuousOn_const

lemma heat_eq (u : Plane → ℝ) (t : ℝ) (ht : 0 < t) (x : Plane) :
    heatSolution u x t = conv K u t x := by
  simp only [heatSolution, ht, if_true, conv, K, one_div, mul_assoc, integral_const_mul]

lemma heat_d (u : Plane → ℝ) (hu : Continuous u) (hs : HasCompactSupport u) (t : ℝ) (ht : t ∈ J) (x : Plane) :
    deriv (heatSolution u x) t = conv D u t x := by
  have hkI (s : ℝ) (ht' : s ∈ J) : Integrable (fun y => K s (‖x-y‖^2) * u y) :=
    mul_int (((proj K kernel_cts.1).1 s ht').comp (by fun_prop)) hu hs
  have hdI : Integrable (fun y => D t (‖x-y‖^2) * u y) :=
    mul_int (((proj D kernel_cts.2).1 t ht).comp (by fun_prop)) hu hs
  have hJ : J ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s y => D s (‖x-y‖^2) * u y)
    (bound := fun y => 4 * ‖u y‖) hJ
    (mem_of_superset hJ (fun s h => (hkI s h).aestronglyMeasurable)) (hkI t ht) hdI.aestronglyMeasurable
    (Eventually.of_forall (fun y s ht' => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((kernel_bound (sq_nonneg _) ht').2.trans (small_exp (sq_nonneg _))) (norm_nonneg _)))
    ((hu.integrable_of_hasCompactSupport hs).norm.const_mul 4)
    (Eventually.of_forall (fun y s ht' => by
      have hpos : 0 < s := by linarith [ht'.1]
      exact (K_deriv _ _ hpos).mul_const (u y)))).2
  exact (h.congr_of_eventuallyEq (mem_of_superset hJ (fun s h => heat_eq u s (by linarith [h.1]) x))).deriv

lemma corr_cts {u v : Plane → ℝ} (hv : Continuous v) (hvs : HasCompactSupport v)
    (hDc : ContinuousOn (fun p : ℝ × Plane => conv D u p.1 p.2) (J ×ˢ univ))
    (hD : ∀ t ∈ J, ∀ x, ‖conv D u t x‖ ≤ 4) : ContinuousOn (corr u v) J := by
  obtain ⟨h1,h2⟩ := proj _ hDc
  have hi : Integrable v := hv.integrable_of_hasCompactSupport hvs
  refine continuousOn_of_dominated (bound := fun x => 4*‖v x‖) ?_ ?_ (hi.norm.const_mul 4) ?_
  · exact fun t ht => ((h1 t ht).mul hv).aestronglyMeasurable
  · exact fun t ht => Eventually.of_forall (fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hD t ht x) (norm_nonneg _))
  · exact Eventually.of_forall (fun x => (h2 x).mul continuousOn_const)

lemma corr_bound {u v : Plane → ℝ} {t : ℝ} (hv : Continuous v) (hvs : HasCompactSupport v)
    (hvn : ∀ x, 0 ≤ v x) (hvm : ∫ x, v x = 1) (hd : ∀ x, ‖conv D u t x‖ ≤ 4) : |corr u v t| ≤ 4 := by
  have h := norm_integral_le_of_norm_le ((hv.integrable_of_hasCompactSupport (μ := volume) hvs).const_mul 4)
    (Eventually.of_forall (fun x => show ‖conv D u t x * v x‖ ≤ 4*v x from by
      rw [norm_mul, Real.norm_of_nonneg (hvn x)]
      exact mul_le_mul_of_nonneg_right (hd x) (hvn x)))
  simpa only [Real.norm_eq_abs, integral_const_mul, hvm, mul_one, corr] using h

lemma split_heat {u a : Plane → ℝ} {t : ℝ} (ht : t ∈ J)
    (hi : Integrable (fun x => conv K u t x * conv D u t x))
    (hd : Continuous (conv D u t)) (hu : Continuous u) (hus : HasCompactSupport u) :
    heatFunctional u a t = H u t - corr u u t - corr u a t := by
  have ht0 : 0 < t := by linarith [ht.1]
  unfold heatFunctional H corr
  simp only [heat_eq u t ht0, heat_d u hu hus t ht, sub_mul]
  have hc := mul_int hd hu hus
  have hc' : Integrable (fun x => u x * conv D u t x) := by simpa only [mul_comm] using hc
  rw [integral_sub hi hc']
  congr 2
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => mul_comm _ _)

lemma avg {g v : Plane → ℝ} (hg : Continuous g) (hv : Continuous v) (hvs : HasCompactSupport v)
    (hvn : ∀ x, 0 ≤ v x) (hvm : ∫ x, v x = 1) {c η : ℝ}
    (hb : ∀ x, v x ≠ 0 → |g x - c| ≤ η) : |(∫ x, g x * v x) - c| ≤ η := by
  have hi : Integrable v := hv.integrable_of_hasCompactSupport hvs
  have hh : ‖∫ x, (g x - c) * v x‖ ≤ ∫ x, η * v x := by
    apply norm_integral_le_of_norm_le (hi.const_mul η)
    exact Eventually.of_forall (fun x => by
      by_cases hx : v x = 0
      · simp [hx]
      rw [norm_mul, Real.norm_of_nonneg (hvn x), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb x hx) (hvn x))
  simp_rw [sub_mul] at hh
  rwa [integral_sub (mul_int hg hv hvs) (hi.const_mul c), integral_const_mul, integral_const_mul,
    hvm, mul_one, mul_one, Real.norm_eq_abs] at hh

lemma ivt {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 1 2)) (h1 : 0 < f 1) (h2 : f 2 < 0) :
    ∃ t ∈ Ioo (1:ℝ) 2, f t = 0 := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2) hc (show 0 ∈ Icc (f 2) (f 1) from ⟨h2.le,h1.le⟩)
  have hne1 : t ≠ 1 := fun h => h1.ne' (by simpa [h] using he)
  have hne2 : t ≠ 2 := fun h => h2.ne (by simpa [h] using he)
  exact ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm hne1),lt_of_le_of_ne ht.2 hne2⟩,he⟩

noncomputable def Bump (x : Plane) (r : ℝ) (hr : 0 < r) : ContDiffBump x := ⟨r/2, r, by positivity, by linarith⟩
noncomputable def e : Plane := EuclideanSpace.single 0 1
lemma e_norm : ‖e‖ = 1 := by simp [e]

lemma bump_support {c : Plane} {r : ℝ} (hr : 0 < r) {x : Plane} (hx : (Bump c r hr).normed volume x ≠ 0) : ‖x-c‖ < r := by
  change x ∈ Function.support ((Bump c r hr).normed volume) at hx
  rw [ContDiffBump.support_normed_eq] at hx
  simpa only [Metric.mem_ball, dist_eq_norm, Bump] using hx

lemma bump_ne {c : Plane} {r : ℝ} (hr : 0 < r) : (Bump c r hr).normed volume c ≠ 0 := by
  change c ∈ Function.support ((Bump c r hr).normed volume)
  rw [ContDiffBump.support_normed_eq]
  simpa [Bump] using hr

lemma sq_pos (p : Plane → ℝ) (hc : Continuous p) (hs : HasCompactSupport p)
    (hn : ∃ x, p x ≠ 0) : 0 < ∫ x, p x ^ 2 := by
  have hi : Integrable (fun x => p x ^ 2) := by simpa only [pow_two] using mul_int hc hc hs
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (p x)) hi]
  apply IsOpen.measure_pos
  · exact (hc.pow 2).isOpen_support
  · obtain ⟨x,hx⟩ := hn
    exact ⟨x, pow_ne_zero 2 hx⟩

lemma dilation (p : Plane → ℝ) (j : ℝ) (hj : 0 < j) : (∫ x, j^2 * p (j • x)) = ∫ x, p x := by
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume p j (hR := hj.le)]
  simp [hj.ne']

lemma dilation_sq (p : Plane → ℝ) (j : ℝ) (hj : 0 < j) :
    (∫ x, (j^2 * p (j • x))^2) = j^2 * ∫ x, p x ^ 2 := by
  simp_rw [mul_pow]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun x => p x ^ 2) j (hR := hj.le)]
  simp
  field_simp [hj.ne']

lemma spike (r : ℝ) (hr : 0 < r) (L : ℝ) :
    ∃ u : Plane → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (∀ x, 0 ≤ u x) ∧
      (∫ x, u x) = 1 ∧ (∀ x, u x ≠ 0 → ‖x‖ < r) ∧ L < ∫ x, u x ^ 2 := by
  let P := Bump (0 : Plane) 1 (by norm_num)
  let p := P.normed volume
  let S := ∫ x, p x ^ 2
  have hS : 0 < S := sq_pos _ P.continuous_normed P.hasCompactSupport_normed ⟨0, bump_ne (by norm_num)⟩
  obtain ⟨j,hj⟩ := exists_gt (max 1 (max (1/r) (L/S)))
  have hj1 : 1 < j := lt_of_le_of_lt (le_max_left ..) hj
  have hjr : 1/r < j := lt_of_le_of_lt ((le_max_left ..).trans (le_max_right ..)) hj
  have hjL : L/S < j := lt_of_le_of_lt ((le_max_right ..).trans (le_max_right ..)) hj
  have hj0 : 0 < j := by linarith
  let u : Plane → ℝ := fun x => j^2 * p (j • x)
  have hus (x : Plane) (hx : u x ≠ 0) : ‖x‖ < r := by
    have hn : p (j • x) ≠ 0 := fun he => hx (by simp [u, he])
    have h : ‖j • x - (0:Plane)‖ < 1 := bump_support (by norm_num : (0:ℝ) < 1) hn
    rw [sub_zero, norm_smul, Real.norm_of_nonneg hj0.le] at h
    have ha : ‖x‖ < 1/j := (lt_div_iff₀ hj0).2 (by simpa only [mul_comm] using h)
    have hb : 1/j < r := (div_lt_iff₀ hj0).2 (by simpa only [mul_comm] using (div_lt_iff₀ hr).1 hjr)
    exact ha.trans hb
  refine ⟨u, ?_, ?_, fun x => mul_nonneg (sq_nonneg j) (P.nonneg_normed (j • x)), ?_, hus, ?_⟩
  · have hjc : ContDiff ℝ ∞ (fun x : Plane => j • x) := by fun_prop
    exact contDiff_const.mul (P.contDiff_normed.comp hjc)
  · apply HasCompactSupport.intro (K := Metric.closedBall 0 r) (isCompact_closedBall _ _)
    exact fun x hx => not_ne_iff.mp (fun hn => hx (Metric.ball_subset_closedBall (by simpa using hus x hn)))
  · exact (dilation p j hj0).trans P.integral_normed
  · rw [dilation_sq p j hj0]
    have hL := (div_lt_iff₀ hS).1 hjL
    have hJ : j ≤ j^2 := by nlinarith [mul_nonneg hj0.le (sub_nonneg.mpr hj1.le)]
    exact hL.trans_le (mul_le_mul_of_nonneg_right hJ hS.le)

lemma order_D : D 1 ((7/2)^2) < D 1 (3^2) ∧ D 2 (3^2) < D 2 ((7/2)^2) := by
  let g := fun q : ℝ => (q-1)*Real.exp (-q)
  have hg (q : ℝ) : HasDerivAt g ((2-q)*Real.exp (-q)) q := by
    convert ((hasDerivAt_id q).sub_const 1).mul (hasDerivAt_id q).neg.exp using 1 <;> try rfl
    change (2-q)*Real.exp (-q) = 1 * Real.exp (-q) + (q-1)*(Real.exp (-q)*(-1))
    ring
  have hm : StrictMonoOn g (Iio 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Iio _) (by fun_prop)
    intro q hq
    rw [(hg q).deriv]
    have : q ∈ Iio (2:ℝ) := interior_subset hq
    exact mul_pos (sub_pos.mpr this) (Real.exp_pos _)
  have ha : StrictAntiOn g (Ioi 2) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _) (by fun_prop)
    intro q hq
    rw [(hg q).deriv]
    have : q ∈ Ioi (2:ℝ) := interior_subset hq
    exact mul_neg_of_neg_of_pos (sub_neg.mpr this) (Real.exp_pos _)
  unfold D
  constructor
  · exact mul_lt_mul_of_pos_left (ha (by norm_num) (by norm_num) (by norm_num)) (by positivity)
  · exact mul_lt_mul_of_pos_left (hm (by norm_num) (by norm_num) (by norm_num)) (by positivity)

set_option maxHeartbeats 750000 in
lemma near : ∃ (r η : ℝ), 0 < r ∧ r < 1/8 ∧ 0 < η ∧
      4*η ≤ D 1 (3^2) - D 1 ((7/2)^2) ∧ 4*η ≤ D 2 ((7/2)^2) - D 2 (3^2) ∧
      ∀ (s : ℝ), s = 3 ∨ s = 7/2 → ∀ x y : Plane, ‖x-s • e‖ < r → ‖y‖ < r →
        (∀ t : ℝ, t = 1 ∨ t = 2 → |D t (‖x-y‖^2) - D t (s^2)| ≤ η) := by
  let η := min (D 1 (3^2) - D 1 ((7/2)^2)) (D 2 ((7/2)^2) - D 2 (3^2)) / 4
  have hη : 0 < η := div_pos (lt_min (sub_pos.mpr order_D.1) (sub_pos.mpr order_D.2)) (by norm_num)
  let g : Plane → ℝ × ℝ := fun x => (D 1 (‖x‖^2), D 2 (‖x‖^2))
  have hg : Continuous g := by unfold g D; fun_prop
  obtain ⟨r1,hr1,h1⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := (3:ℝ) • e)) η hη
  obtain ⟨r2,hr2,h2⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := (7/2 : ℝ) • e)) η hη
  let r := min (1/16 : ℝ) (min r1 r2 / 2)
  have hR : 0 < r := lt_min (by norm_num) (div_pos (lt_min hr1 hr2) (by norm_num))
  have hR0 : r ≤ 1/16 := min_le_left ..
  have hR1 : r ≤ r1/2 := (min_le_right ..).trans (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num))
  have hR2 : r ≤ r2/2 := (min_le_right ..).trans (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num))
  refine ⟨r,η,hR,by linarith only [hR0], hη, ?_, ?_, ?_⟩
  · have h := min_le_left (D 1 (3^2) - D 1 ((7/2)^2)) (D 2 ((7/2)^2) - D 2 (3^2))
    dsimp [η]; linarith only [h]
  · have h := min_le_right (D 1 (3^2) - D 1 ((7/2)^2)) (D 2 ((7/2)^2) - D 2 (3^2))
    dsimp [η]; linarith only [h]
  intro s hs x y hx hy t ht
  have hd : dist (x-y) (s • e) < 2*r := by
    rw [dist_eq_norm, sub_right_comm]
    exact (norm_sub_le _ _).trans_lt (by linarith only [hx,hy])
  have h : dist (g (x-y)) (g (s • e)) < η := by
    rcases hs with rfl | rfl
    · exact h1 (hd.trans_le (show 2*r ≤ r1 by linarith only [hR1]))
    · exact h2 (hd.trans_le (show 2*r ≤ r2 by linarith only [hR2]))
  have hsn : ‖s • e‖ = s := by
    rw [norm_smul, e_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg]
    rcases hs with rfl | rfl <;> norm_num
  rw [Prod.dist_eq] at h
  change max (dist (D 1 (‖x-y‖^2)) (D 1 (‖s • e‖^2)))
    (dist (D 2 (‖x-y‖^2)) (D 2 (‖s • e‖^2))) < η at h
  rw [hsn, Real.dist_eq, Real.dist_eq] at h
  rcases ht with rfl | rfl
  · exact (le_max_left ..).trans h.le
  · exact (le_max_right ..).trans h.le

lemma gap (a b p q η : ℝ) (hη : 0 < η) (h1 : -η ≤ p-a) (h2 : q-b ≤ η) (hg : 4*η ≤ a-b) : q-p ≤ -η := by
  linarith only [hη,h1,h2,hg]

noncomputable def A (u q b : Plane → ℝ) (k : ℝ) (x : Plane) : ℝ := (u x - q x) / 2 + k * b x

lemma Areg {u q b : Plane → ℝ} {k : ℝ} (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q) (hb : ContDiff ℝ ∞ b)
    (hus : HasCompactSupport u) (hqs : HasCompactSupport q) (hbs : HasCompactSupport b) :
    ContDiff ℝ ∞ (A u q b k) ∧ HasCompactSupport (A u q b k) := by
  refine ⟨(hu.sub hq |>.div_const 2).add (contDiff_const.mul hb), ?_⟩
  have h : HasCompactSupport (fun x => (u x-q x) / 2) := by
    simp only [div_eq_mul_inv]
    exact (hus.sub hqs).mul_right (f' := fun _ => (2:ℝ)⁻¹)
  exact h.add hbs.mul_left

lemma Amass {u q b f : Plane → ℝ} {k : ℝ}
    (hu : Continuous u) (hq : Continuous q) (hb : Continuous b) (hf : Continuous f)
    (hus : HasCompactSupport u) (hqs : HasCompactSupport q) (hbs : HasCompactSupport b) :
    (∫ x, f x * A u q b k x) = ((∫ x, f x * u x) - (∫ x, f x * q x)) / 2 + k * (∫ x, f x * b x) := by
  have iU := mul_int hf hu hus
  have iQ := mul_int hf hq hqs
  have iB := mul_int hf hb hbs
  have h := integral_add ((iU.sub iQ).div_const 2) (iB.const_mul k)
  simp only [Pi.sub_apply] at h
  calc
    _ = ∫ x, ((f x*u x-f x*q x)/2 + k*(f x*b x)) := by
      apply integral_congr_ae (Eventually.of_forall (fun x => ?_))
      unfold A
      ring
    _ = _ := by rw [h, integral_div, integral_sub iU iQ, integral_const_mul]

lemma Anorm {u q b : Plane → ℝ} {k : ℝ}
    (hu : Continuous u) (hq : Continuous q) (hb : Continuous b)
    (hus : HasCompactSupport u) (hqs : HasCompactSupport q) (hbs : HasCompactSupport b)
    (hqu : ∀ x, q x * u x = 0) (hbu : ∀ x, b x * u x = 0) (hbq : ∀ x, b x * q x = 0)
    (he : (∫ x, u x^2) = (∫ x, q x^2) + 4*k^2*(∫ x, b x^2)) :
    (∫ x, A u q b k x * u x) = (∫ x, u x^2)/2 ∧ (∫ x, A u q b k x ^ 2) = (∫ x, u x^2)/2 := by
  have iU : Integrable (fun x => u x^2) := by simpa only [pow_two] using mul_int hu hu hus
  have iQ : Integrable (fun x => q x^2) := by simpa only [pow_two] using mul_int hq hq hqs
  have iB : Integrable (fun x => b x^2) := by simpa only [pow_two] using mul_int hb hb hbs
  constructor
  · calc
      _ = ∫ x, u x^2/2 := by
        apply integral_congr_ae (Eventually.of_forall (fun x => ?_))
        unfold A
        linear_combination -(1/2)*hqu x + k*hbu x
      _ = _ := integral_div _ _
  · have h := integral_add ((iU.div_const 4).add (iQ.div_const 4)) (iB.const_mul (k^2))
    simp only [Pi.add_apply] at h
    calc
      _ = ∫ x, u x^2/4 + q x^2/4 + k^2 * b x^2 := by
        apply integral_congr_ae (Eventually.of_forall (fun x => ?_))
        unfold A
        linear_combination -(1/2)*hqu x + k*hbu x - k*hbq x
      _ = _ := by
        rw [h, integral_add (iU.div_const 4) (iQ.div_const 4), integral_div, integral_div, integral_const_mul]
        linarith only [he]

lemma sq_choice (S Q B L : ℝ) (hB : 0 < B) (h : Q+4*L^2*B < S) : ∃ k : ℝ, L < k ∧ S = Q+4*k^2*B := by
  let k := Real.sqrt ((S-Q)/(4*B))
  have h' : L^2 < (S-Q)/(4*B) := (lt_div_iff₀ (by positivity : 0 < 4*B)).2 (by linarith only [h])
  have hk : k^2 = (S-Q)/(4*B) := Real.sq_sqrt ((sq_nonneg L).trans h'.le)
  refine ⟨k, ?_, ?_⟩
  · by_contra! hn
    have hkn : 0 ≤ k := Real.sqrt_nonneg _
    have hle : k^2 ≤ L^2 := by gcongr
    linarith only [hle,hk,h']
  · have hpos : 0 < 4*B := by positivity
    have h'' := (eq_div_iff hpos.ne').mp hk
    linarith only [h'']

end OMAHeat

open OMAHeat

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223745.main) := by
  intro hmain
  obtain ⟨r,η,hr,hr8,hη,hgap1,hgap2,hnear⟩ := near
  let P := Bump ((3:ℝ) • e) r hr
  let R := Bump ((7/2:ℝ) • e) r hr
  let Q := Bump e (1/4) (by norm_num)
  let q := Q.normed volume
  let b : Plane → ℝ := fun x => R.normed volume x - P.normed volume x
  have hq : ContDiff ℝ ∞ q := Q.contDiff_normed
  have hqs : HasCompactSupport q := Q.hasCompactSupport_normed
  have hqm : ∫ x, q x = 1 := Q.integral_normed
  have hb : ContDiff ℝ ∞ b := R.contDiff_normed.sub P.contDiff_normed
  have hbs : HasCompactSupport b := R.hasCompactSupport_normed.sub P.hasCompactSupport_normed
  have hbm : ∫ x, b x = 0 := by
    change (∫ x, R.normed volume x - P.normed volume x) = 0
    rw [integral_sub R.integrable_normed P.integrable_normed, R.integral_normed, P.integral_normed, sub_self]
  have hbne : ∃ x, b x ≠ 0 := by
    let x : Plane := (7/2:ℝ) • e
    have hR : R.normed volume x ≠ 0 := bump_ne hr
    have hP : P.normed volume x = 0 := by
      by_contra hn
      have hh : ‖x-(3:ℝ) • e‖ < r := bump_support hr hn
      have heq : ‖x-(3:ℝ) • e‖ = 1/2 := by
        dsimp [x]
        rw [← sub_smul, norm_smul, e_norm, Real.norm_eq_abs]
        norm_num
      linarith only [hh,heq,hr8]
    exact ⟨x, by simpa only [b,hP,sub_zero] using hR⟩
  let B := ∫ x, b x^2
  have hB : 0 < B := sq_pos b hb.continuous hbs hbne
  let M := (∫ x, 4 * G x) + 8
  have hM : 0 ≤ M := by
    have hh : 0 ≤ ∫ x, 4 * G x := integral_nonneg (fun x => by unfold G; positivity)
    dsimp [M]; linarith only [hh]
  let L := (M+1)/η
  have hL : 0 < L := by dsimp [L]; positivity
  let V := ∫ x, q x^2
  have hV : 0 ≤ V := integral_nonneg (fun x => sq_nonneg (q x))
  obtain ⟨u,hu,hus,hun,hum,husmall,hlarge⟩ := spike r hr (V+4*L^2*B)
  let S := ∫ x, u x^2
  obtain ⟨k,hk,hS⟩ := sq_choice S V B L hB hlarge
  have hk0 := hL.trans hk
  have hbig : M < k*η := by
    have hh := (div_lt_iff₀ hη).1 hk
    linarith only [hh]
  have hQrad (x : Plane) (hx : q x ≠ 0) : 3/4 < ‖x‖ ∧ ‖x‖ < 5/4 := by
    have h1 : ‖x-e‖ < 1/4 := bump_support (by norm_num) hx
    have h2 := norm_center x e
    rw [e_norm] at h2
    have h3 := norm_add_le (x-e) e
    rw [sub_add_cancel,e_norm] at h3
    constructor <;> linarith only [h1,h2,h3]
  have hBrad (x : Plane) (hx : b x ≠ 0) : 2 < ‖x‖ := by
    have aux (s : ℝ) (hs : 3 ≤ s) (hn : ‖x-s • e‖ < r) : 2 < ‖x‖ := by
      have h := norm_center x (s • e)
      rw [norm_smul,e_norm,mul_one,Real.norm_of_nonneg (by linarith only [hs])] at h
      linarith only [h,hs,hn,hr8]
    by_cases hh : R.normed volume x = 0
    · have hp : P.normed volume x ≠ 0 := fun hp => hx (by simp only [b,hh,hp,sub_self])
      exact aux 3 (by norm_num) (bump_support hr hp)
    · exact aux (7/2) (by norm_num) (bump_support hr hh)
  have hqu (x : Plane) : q x * u x = 0 := by
    by_contra h
    have hh := (hQrad x (left_ne_zero_of_mul h)).1
    have hs := husmall x (right_ne_zero_of_mul h)
    linarith only [hh,hs,hr8]
  have hbu (x : Plane) : b x * u x = 0 := by
    by_contra h
    have hh := hBrad x (left_ne_zero_of_mul h)
    have hs := husmall x (right_ne_zero_of_mul h)
    linarith only [hh,hs,hr8]
  have hbq (x : Plane) : b x * q x = 0 := by
    by_contra h
    have hh := hBrad x (left_ne_zero_of_mul h)
    have hs := (hQrad x (right_ne_zero_of_mul h)).2
    linarith only [hh,hs]
  let a := A u q b k
  obtain ⟨ha,has⟩ := Areg (k := k) hu hq hb hus hqs hbs
  have ham : ∫ x, a x = 0 := by
    simpa only [one_mul,hum,hqm,hbm,sub_self,zero_div,mul_zero,add_zero] using
      (Amass (k := k) hu.continuous hq.continuous hb.continuous
        (continuous_const : Continuous (fun _ : Plane => (1:ℝ))) hus hqs hbs)
  obtain ⟨hau,ha2⟩ := Anorm hu.continuous hq.continuous hb.continuous hus hqs hbs hqu hbu hbq hS
  have Spos : 0 < S := by
    have hh : 0 ≤ 4*L^2*B := by positivity
    linarith only [hV,hh,hlarge]
  have hm := (hmain u a (S/2) hu hus hun ha has (by positivity) ham hau ha2.symm).1
  have hKc := conv_cts hu.continuous hus kernel_cts.1 (fun t ht z hz => (kernel_bound hz ht).1.trans (small_exp hz))
  have hDc := conv_cts hu.continuous hus kernel_cts.2 (fun t ht z hz => (kernel_bound hz ht).2.trans (small_exp hz))
  have hcD := (proj _ hDc).1
  have hK (t : ℝ) (ht : t ∈ J) (x : Plane) : ‖conv K u t x‖ ≤ 4 :=
    conv_bound hu.continuous hus hun hum (fun y _ => (kernel_bound (sq_nonneg _) ht).1.trans (small_exp (sq_nonneg _)))
  have hD (t : ℝ) (ht : t ∈ J) (x : Plane) : ‖conv D u t x‖ ≤ 4 :=
    conv_bound hu.continuous hus hun hum (fun y _ => (kernel_bound (sq_nonneg _) ht).2.trans (small_exp (sq_nonneg _)))
  have hT (t : ℝ) (ht : t ∈ J) (x : Plane) : ‖conv D u t x‖ ≤ G x :=
    conv_bound hu.continuous hus hun hum (fun y hy => (kernel_bound (sq_nonneg _) ht).2.trans
      (tail (by linarith only [husmall y hy,hr8])))
  have hprod (t : ℝ) (ht : t ∈ J) : ∀ᵐ x ∂(volume : Measure Plane), ‖conv K u t x * conv D u t x‖ ≤ 4 * G x :=
    Eventually.of_forall (fun x => by rw [norm_mul]; exact mul_le_mul (hK t ht x) (hT t ht x) (norm_nonneg _) (by norm_num))
  have hHcts : ContinuousOn (H u) J := by
    obtain ⟨h1,h2⟩ := proj _ hKc
    obtain ⟨h3,h4⟩ := proj _ hDc
    exact continuousOn_of_dominated (fun t ht => ((h1 t ht).mul (h3 t ht)).aestronglyMeasurable)
      hprod (G_int.const_mul 4) (Eventually.of_forall (fun x => (h2 x).mul (h4 x)))
  have hf (t : ℝ) (ht : t ∈ J) : heatFunctional u a t = H u t - corr u u t - corr u a t :=
    split_heat ht ((G_int.const_mul 4).mono' (((proj _ hKc).1 t ht).mul (hcD t ht)).aestronglyMeasurable (hprod t ht))
      (hcD t ht) hu.continuous hus
  have hfcts : ContinuousOn (heatFunctional u a) J :=
    ((hHcts.sub (corr_cts hu.continuous hus hDc hD)).sub (corr_cts ha.continuous has hDc hD)).congr hf
  have hfa (t : ℝ) (ht : t ∈ J) : corr u a t = (corr u u t - corr u q t)/2 + k*corr u b t :=
    Amass hu.continuous hq.continuous hb.continuous (hcD t ht) hus hqs hbs
  have hbase (t : ℝ) (ht : t ∈ J) : |H u t - corr u u t - (corr u u t - corr u q t)/2| ≤ M := by
    have h1 := norm_integral_le_of_norm_le (G_int.const_mul 4) (hprod t ht)
    change ‖H u t‖ ≤ _ at h1
    rw [Real.norm_eq_abs] at h1
    have h2 := corr_bound hu.continuous hus hun hum (hD t ht)
    have h3 := corr_bound hq.continuous hqs Q.nonneg_normed hqm (hD t ht)
    rw [abs_le] at h1 h2 h3 ⊢
    dsimp [M]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
  have hJ (t : ℝ) (ht : t = 1 ∨ t = 2) : t ∈ J := by rcases ht with rfl | rfl <;> norm_num [J]
  have havg (s : ℝ) (hs : s = 3 ∨ s = 7/2) (t : ℝ) (ht : t = 1 ∨ t = 2) :
      |corr u ((Bump (s • e) r hr).normed volume) t - D t (s^2)| ≤ η := by
    let N := Bump (s • e) r hr
    apply avg (hcD t (hJ t ht)) N.continuous_normed N.hasCompactSupport_normed N.nonneg_normed N.integral_normed
    intro x hx
    apply avg (((proj D kernel_cts.2).1 t (hJ t ht)).comp (by fun_prop)) hu.continuous hus hun hum
    intro y hy
    exact hnear s hs x y (bump_support hr hx) (husmall y hy) t ht
  have hbc (t : ℝ) (ht : t ∈ J) : corr u b t = corr u (R.normed volume) t - corr u (P.normed volume) t := by
    unfold corr
    simp only [b,mul_sub]
    exact integral_sub (mul_int (hcD t ht) R.continuous_normed R.hasCompactSupport_normed)
      (mul_int (hcD t ht) P.continuous_normed P.hasCompactSupport_normed)
  have hf1 : 0 < heatFunctional u a 1 := by
    have hj := hJ 1 (Or.inl rfl)
    have h1 := abs_le.mp (havg 3 (Or.inl rfl) 1 (Or.inl rfl))
    have h2 := abs_le.mp (havg (7/2) (Or.inr rfl) 1 (Or.inl rfl))
    have h3 : corr u b 1 ≤ -η := by
      rw [hbc 1 hj]
      exact gap _ _ _ _ η hη h1.1 h2.2 hgap1
    have h4 := mul_le_mul_of_nonneg_left h3 hk0.le
    have h5 := (abs_le.mp (hbase 1 hj)).1
    rw [hf 1 hj,hfa 1 hj]
    linarith only [h4,h5,hbig]
  have hf2 : heatFunctional u a 2 < 0 := by
    have hj := hJ 2 (Or.inr rfl)
    have h1 := abs_le.mp (havg 3 (Or.inl rfl) 2 (Or.inr rfl))
    have h2 := abs_le.mp (havg (7/2) (Or.inr rfl) 2 (Or.inr rfl))
    have h3 : η ≤ corr u b 2 := by
      rw [hbc 2 hj]
      have hg := gap _ _ _ _ η hη h2.1 h1.2 hgap2
      change corr u (P.normed volume) 2 - corr u (R.normed volume) 2 ≤ -η at hg
      linarith only [hg]
    have h4 := mul_le_mul_of_nonneg_left h3 hk0.le
    have h5 := (abs_le.mp (hbase 2 hj)).2
    rw [hf 2 hj,hfa 2 hj]
    linarith only [h4,h5,hbig]
  obtain ⟨t,ht,hzero⟩ := ivt (hfcts.mono (fun t ht => ⟨by linarith only [ht.1],by linarith only [ht.2]⟩)) hf1 hf2
  have ht0 : 0 < t := by linarith only [ht.1]
  exact (not_lt_of_ge hf1.le) ((hm t ht0 hzero).1 1 (by norm_num) ht.1)