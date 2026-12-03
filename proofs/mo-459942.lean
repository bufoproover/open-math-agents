import OMAStatements.S_mo_459942

open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace Decay459942

abbrev Test := TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤

lemma two_le_smooth : (2 : ℕ∞ω) ≤ ∞ :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl 2

noncomputable def p (x : ℝ) : ℝ := 1 + x ^ 2

noncomputable def q (x : ℝ) : ℝ := Real.log (p x)

lemma pp (x : ℝ) : 0 < p x := by unfold p; positivity

lemma dp (y : ℝ) : HasDerivAt p (2 * y) y := by
  change HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * y) y
  simpa using (((hasDerivAt_id y).pow 2).const_add (1 : ℝ))

lemma qp (x : ℝ) : 0 ≤ q x := Real.log_nonneg (by unfold p; linarith [sq_nonneg x])

lemma psmooth {n : ℕ∞ω} : ContDiff ℝ n p := contDiff_const.add (contDiff_id.pow 2)

lemma qsmooth : ContDiff ℝ ∞ q := psmooth.log (fun x => (pp x).ne')

noncomputable def adj (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 (fun y => p y * f y) x - deriv (fun y => 3 * y * f y) x + f x

def distSup (u : ℝ → ℝ) : Prop :=
  ∀ ψ : Test, (∀ x, 0 ≤ ψ x) → (∫ x, u x * adj ψ x) ≤ 0

lemma second (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]

lemma adj_formula {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    adj f x = p x * deriv (deriv f) x + x * deriv f x := by
  have df (y : ℝ) := ((hf.differentiable (by norm_num)) y).hasDerivAt
  have ddf (y : ℝ) := (hf.differentiable_deriv_two y).hasDerivAt
  have db (y : ℝ) : HasDerivAt (fun z : ℝ => 2 * z) 2 y := by
    simpa using (hasDerivAt_id y).const_mul 2
  have dc (y : ℝ) : HasDerivAt (fun z : ℝ => 3 * z) 3 y := by
    simpa using (hasDerivAt_id y).const_mul 3
  have hd : deriv (fun y : ℝ => p y * f y) =
      fun y => 2 * y * f y + p y * deriv f y := by
    funext y
    exact ((dp y).mul (df y)).deriv
  have e : deriv (fun y => 2 * y * f y + p y * deriv f y) x = _ :=
    (((db x).mul (df x)).add ((dp x).mul (ddf x))).deriv
  have e3 : deriv (fun y => 3 * y * f y) x = _ := ((dc x).mul (df x)).deriv
  unfold adj
  rw [second, hd, e, e3]
  ring

lemma cs_integrable {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hc : HasCompactSupport g) : Integrable (fun x => f x * g x) volume :=
  (hf.mul hg).integrable_of_hasCompactSupport hc.mul_left

lemma ibp {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    (∫ x, f x * deriv g x) = -(∫ x, deriv f x * g x) := by
  apply MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
  · exact fun x _ => (hf.differentiable (by simp) x).hasDerivAt
  · exact fun x _ => (hg.differentiable (by simp) x).hasDerivAt
  · exact cs_integrable hf.continuous hg.continuous_deriv_one hc.deriv
  · exact cs_integrable hf.continuous_deriv_one hg.continuous hc
  · exact cs_integrable hf.continuous hg.continuous hc

lemma classical_dist {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hh : ∀ x, p x * iteratedDeriv 2 u x + 3 * x * deriv u x + u x ≤ 0) :
    distSup u := by
  intro ψ hψ
  let a : ℝ → ℝ := fun x => p x * ψ x
  let b : ℝ → ℝ := fun x => 3 * x * ψ x
  have ha : ContDiff ℝ 2 a := psmooth.mul (ψ.contDiff.of_le two_le_smooth)
  have hb : ContDiff ℝ 1 b := (contDiff_const.mul contDiff_id).mul (ψ.contDiff.of_le (by norm_num))
  have hca : HasCompactSupport a := ψ.hasCompactSupport.mul_left
  have hcb : HasCompactSupport b := ψ.hasCompactSupport.mul_left
  have u1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have a1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have du1 : ContDiff ℝ 1 (deriv u) := ContDiff.deriv' (hu.of_le (by norm_num))
  have da1 : ContDiff ℝ 1 (deriv a) := ContDiff.deriv' (ha.of_le (by norm_num))
  have i1 := ibp u1 da1 hca.deriv
  have i2 := ibp du1 a1 hca
  have i3 := ibp u1 hb hcb
  have j1 := cs_integrable hu.continuous da1.continuous_deriv_one hca.deriv.deriv
  have j2 := cs_integrable hu.continuous hb.continuous_deriv_one hcb.deriv
  have j3 := cs_integrable du1.continuous_deriv_one ha.continuous hca
  have j4 := cs_integrable du1.continuous hb.continuous hcb
  have j5 := cs_integrable hu.continuous ψ.continuous ψ.hasCompactSupport
  have eql : (fun x => u x * adj ψ x) =
      (fun x => (u x * deriv (deriv a) x - u x * deriv b x) + u x * ψ x) := by
    funext x
    rw [adj, second]
    dsimp [a, b]
    ring
  have e12 := integral_add (j1.sub j2) j5
  have e13 := integral_sub j1 j2
  have e34 := integral_add (j3.add j4) j5
  have e35 := integral_add j3 j4
  simp only [Pi.add_apply, Pi.sub_apply] at e12 e13 e34 e35
  rw [eql, e12, e13, i1, i2, i3]
  rw [e35] at e34
  have hle : (∫ x, ((deriv (deriv u) x * a x + deriv u x * b x) + u x * ψ x)) ≤ 0 := by
    apply integral_nonpos
    intro x
    have h := mul_nonpos_of_nonpos_of_nonneg (hh x) (hψ x)
    rw [second] at h
    dsimp [a, b]
    convert h using 1 <;> ring
  linarith

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def g (x : ℝ) : ℝ := (1 + x) * bump x

lemma gsmooth : ContDiff ℝ ∞ g := (contDiff_const.add contDiff_id).mul bump.contDiff

lemma gcs : HasCompactSupport g := bump.hasCompactSupport.mul_left

lemma gzero : deriv g 0 = 1 := by
  have he : g =ᶠ[𝓝 (0 : ℝ)] (fun x : ℝ => 1 + x) := by
    filter_upwards [bump.eventuallyEq_one] with x hx
    unfold g
    rw [show bump x = 1 from hx, mul_one]
  rw [he.deriv_eq]
  simp

noncomputable def t (r : ℝ) (x : ℝ) : ℝ := g (r * q x) / r

lemma tsmooth (r : ℝ) : ContDiff ℝ ∞ (t r) :=
  (gsmooth.comp (contDiff_const.mul qsmooth)).div_const r

lemma tcs {r : ℝ} (hr : 0 < r) : HasCompactSupport (t r) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -Real.exp (2 / r)) (b := Real.exp (2 / r)))
  intro x hx
  have hex : 1 ≤ Real.exp (2 / r) := Real.one_le_exp (by positivity)
  have hlarge : Real.exp (2 / r) < |x| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · exact (show Real.exp (2 / r) < -x by linarith).trans_le (neg_le_abs x)
    · exact h.trans_le (le_abs_self x)
  have hp : Real.exp (2 / r) ≤ p x := by
    have hh : 0 ≤ |x| * (|x| - 1) := mul_nonneg (abs_nonneg _) (by linarith)
    rw [mul_sub, ← pow_two, sq_abs, mul_one] at hh
    unfold p
    linarith
  have hl : 2 / r ≤ q x := (Real.le_log_iff_exp_le (pp x)).2 hp
  have hrt : 2 ≤ r * q x := by linarith [(div_le_iff₀ hr).1 hl]
  have hb : bump (r * q x) = 0 := by
    apply bump.zero_of_le_dist
    change 2 ≤ dist (r * q x) 0
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr.le (qp x))]
  simp [t, g, hb]

noncomputable def test (r : ℝ) (hr : 0 < r) : Test :=
  ⟨t r, tsmooth r, tcs hr, by simp⟩

lemma test_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ test r hr x := by
  change 0 ≤ (1 + r * q x) * bump (r * q x) / r
  exact div_nonneg (mul_nonneg (by have := qp x; positivity) bump.nonneg) hr.le

lemma test_deriv {r : ℝ} (hr : 0 < r) :
    deriv (t r) = fun x => deriv g (r * q x) * (2 * x / p x) := by
  funext x
  have hq := ((dp x).log (pp x).ne').const_mul r
  have hg := (gsmooth.differentiable (by simp) (r * q x)).hasDerivAt
  have h := ((hg.comp x hq).div_const r).deriv
  change deriv (t r) x = _ at h ⊢
  rw [h]
  field_simp [hr.ne', (pp x).ne']

lemma test_formula {r : ℝ} (hr : 0 < r) (x : ℝ) :
    adj (test r hr) x =
    deriv g (r * q x) * (2 / p x) + deriv (deriv g) (r * q x) * r * (4 * x ^ 2 / p x) := by
  change adj (t r) x = _
  have ht : ContDiff ℝ 2 (t r) := (tsmooth r).of_le two_le_smooth
  rw [adj_formula ht]
  have d1 : ContDiff ℝ 2 g := gsmooth.of_le two_le_smooth
  have hg := (d1.differentiable_deriv_two (r * q x)).hasDerivAt
  have hq : HasDerivAt (fun y => r * q y) (r * (2 * x / p x)) x :=
    ((dp x).log (pp x).ne').const_mul r
  have hx : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have h₀ := ((hg.comp x hq).mul (hx.div (dp x) (pp x).ne')).deriv
  have h : deriv (fun y => deriv g (r * q y) * (2 * y / p y)) x =
      deriv (deriv g) (r * q x) * (r * (2 * x / p x)) * (2 * x / p x) +
        deriv g (r * q x) * ((2 * p x - 2 * x * (2 * x)) / p x ^ 2) := h₀
  rw [test_deriv hr, h]
  field_simp [(pp x).ne']
  generalize deriv g (r * q x) = a
  generalize deriv (deriv g) (r * q x) = b
  unfold p
  ring

noncomputable def rseq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma rpos (n : ℕ) : 0 < rseq n := by unfold rseq; positivity

lemma rle (n : ℕ) : rseq n ≤ 1 := by
  unfold rseq
  apply (div_le_iff₀ (by positivity)).2
  norm_num

lemma gle : ∃ K : ℝ, ∀ (n : ℕ) (x : ℝ), ‖adj (test (rseq n) (rpos n)) x‖ ≤ K := by
  have h2 : ContDiff ℝ 2 g := gsmooth.of_le two_le_smooth
  have h1 : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (h2.of_le (by norm_num))
  obtain ⟨A, hA⟩ := h1.continuous.bounded_above_of_compact_support gcs.deriv
  obtain ⟨B, hB⟩ := h1.continuous_deriv_one.bounded_above_of_compact_support gcs.deriv.deriv
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hB0 := (norm_nonneg _).trans (hB 0)
  refine ⟨A * 2 + B * 1 * 4, fun n x => ?_⟩
  rw [test_formula]
  apply (norm_add_le _ _).trans
  simp only [norm_mul]
  have hL : ‖2 / p x‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (div_nonneg (by norm_num) (pp x).le)]
    apply (div_le_iff₀ (pp x)).2
    unfold p
    nlinarith [sq_nonneg x]
  have hR : ‖4 * x ^ 2 / p x‖ ≤ 4 := by
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (pp x).le)]
    apply (div_le_iff₀ (pp x)).2
    unfold p
    linarith
  have hr : ‖rseq n‖ ≤ 1 := by rw [Real.norm_of_nonneg (rpos n).le]; exact rle n
  exact add_le_add (mul_le_mul (hA _) hL (norm_nonneg _) hA0)
    (mul_le_mul (mul_le_mul (hB _) hr (norm_nonneg _) hB0) hR (norm_nonneg _) (by positivity))

lemma test_limit (x : ℝ) :
    Tendsto (fun n : ℕ => adj (test (rseq n) (rpos n)) x) atTop (𝓝 (2 / p x)) := by
  have h2 : ContDiff ℝ 2 g := gsmooth.of_le two_le_smooth
  have h1 : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (h2.of_le (by norm_num))
  have h0 : Tendsto rseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx : Tendsto (fun n => rseq n * q x) atTop (𝓝 0) := by
    simpa using h0.mul tendsto_const_nhds
  have hL := h1.continuous.continuousAt.tendsto.comp hx
  have hR := h1.continuous_deriv_one.continuousAt.tendsto.comp hx
  simp_rw [test_formula]
  simpa [Function.comp_def, gzero] using (hL.mul_const (2 / p x)).add ((hR.mul h0).mul_const (4 * x ^ 2 / p x))

lemma adj_cont {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (adj f) := by
  have h1 : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (hf.of_le (by norm_num))
  have h : Continuous (fun x => p x * deriv (deriv f) x + x * deriv f x) :=
    ((psmooth (n := 0)).continuous.mul h1.continuous_deriv_one).add (continuous_id.mul h1.continuous)
  convert h using 1
  funext x
  exact adj_formula hf x

lemma no_dist {u : ℝ → ℝ} (hu : LocallyIntegrable u volume) (hh : distSup u)
    (hc : OMA.S_mo_459942.HasDecayComparison u) : False := by
  obtain ⟨C, hC, hC'⟩ := hc
  have upos (x : ℝ) : 0 < u x := by
    have h := (hC' x).2
    have hp : 0 < 1 / (x ^ 2 + 1) := by positivity
    exact pos_of_mul_pos_right (hp.trans_le h) hC.le
  have hi : Integrable u volume := by
    have hb : Integrable (fun x => C * (p x)⁻¹) volume := integrable_inv_one_add_sq.const_mul C
    apply hb.mono' hu.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (upos x).le]
    have h := (hC' x).1
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hC] at h
    simpa [p, add_comm, div_eq_mul_inv, mul_comm] using h
  obtain ⟨K, hK⟩ := gle
  let F : ℕ → ℝ → ℝ := fun n x => u x * adj (test (rseq n) (rpos n)) x
  let U : ℝ → ℝ := fun x => u x * (2 / p x)
  have hlim : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, U x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖u x‖ * K)
    · intro n
      exact hi.aestronglyMeasurable.mul
        (adj_cont ((test (rseq n) (rpos n)).contDiff.of_le two_le_smooth)).aestronglyMeasurable
    · exact hi.norm.mul_const K
    · intro n
      exact ae_of_all _ (fun x => by
        change ‖u x * adj (test (rseq n) (rpos n)) x‖ ≤ ‖u x‖ * K
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hK n x) (norm_nonneg _))
    · exact ae_of_all _ (fun x => (test_limit x).const_mul (u x))
  have hn : (∫ x, U x) ≤ 0 := le_of_tendsto hlim (Eventually.of_forall (fun n =>
    hh _ (test_nonneg (rpos n))))
  have hU (x : ℝ) : 0 < U x := mul_pos (upos x) (div_pos (by norm_num) (pp x))
  have hUi : Integrable U volume := by
    apply (hi.norm.mul_const 2).mono'
    · exact hi.aestronglyMeasurable.mul ((continuous_const.div (psmooth (n := 0)).continuous
        (fun x => (pp x).ne')) : Continuous (fun x => 2 / p x)).aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw [Real.norm_of_nonneg (hU x).le, Real.norm_of_nonneg (upos x).le]
      apply mul_le_mul_of_nonneg_left _ (upos x).le
      apply (div_le_iff₀ (pp x)).2
      unfold p
      nlinarith [sq_nonneg x]
  have hpos : 0 < ∫ x, U x := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hU x).le) hUi]
    have hs : Function.support U = univ := by
      ext x
      simp [(hU x).ne']
    rw [hs]
    simp
  exact (not_lt_of_ge hn) hpos

end Decay459942

theorem OMA.solution : type_of% @OMA.S_mo_459942.main := by
  constructor
  · rintro ⟨u, hu, h, hc⟩
    exact Decay459942.no_dist hu.continuous.locallyIntegrable (Decay459942.classical_dist hu h) hc
  · rintro ⟨u, hu, h, hc⟩
    exact Decay459942.no_dist hu h hc
