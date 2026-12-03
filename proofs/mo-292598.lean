import OMAStatements.S_mo_292598

open scoped ContDiff

namespace OMA

noncomputable section

def wave (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

def mixed (n : ℕ) (t : ℝ) : ℂ :=
  Complex.I ^ n * (((3 / 7 : ℝ) : ℂ) * wave t +
    (((4 / 7 : ℝ) * 3 ^ n : ℝ) : ℂ) * wave t ^ 3)

lemma wave_hasDeriv (t : ℝ) : HasDerivAt wave (Complex.I * wave t) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using ((hasDerivAt_id t).ofReal_comp)
  unfold wave
  simpa [mul_comm] using (h.mul_const Complex.I).cexp

lemma mixed_derivs (n : ℕ) : iteratedDeriv n (mixed 0) = mixed n := by
  induction n with
  | zero => rw [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h := (wave_hasDeriv t).const_mul ((3 / 7 : ℝ) : ℂ)
    have k := ((wave_hasDeriv t).pow 3).const_mul (((4 / 7 : ℝ) * 3 ^ n : ℝ) : ℂ)
    have e := ((h.add k).const_mul (Complex.I ^ n)).deriv
    change deriv (mixed n) t = _ at e
    rw [e]
    simp only [mixed, pow_succ, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    norm_num
    ring

lemma mixed_smooth : ContDiff ℝ ∞ (mixed 0) := by
  have h : ContDiff ℝ ∞ wave :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  exact contDiff_const.mul ((contDiff_const.mul h).add (contDiff_const.mul (h.pow 3)))

lemma mixed_zero : mixed 0 0 = 1 := by
  simp [mixed, wave]
  norm_num

lemma mixed_anti : Function.Antiperiodic (mixed 0) Real.pi := by
  intro t
  have h : wave (t + Real.pi) = - wave t := by
    simp [wave, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  rw [mixed, mixed, h]
  ring

lemma wave_sq (t : ℝ) : Complex.normSq (wave t) = 1 := by
  simp [wave, Complex.normSq_apply, ← sq, Real.cos_sq_add_sin_sq]

lemma mixed_pos (n : ℕ) (t : ℝ) :
    0 < (star (mixed n t) * mixed (n + 1) t).im := by
  let a : ℝ := 3 / 7
  let b : ℝ := (4 / 7) * 3 ^ n
  let v : ℂ := Complex.I ^ n * wave t
  let z : ℂ := wave t ^ 2
  have hb : 1 ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hv : star v * v = 1 := by
    rw [mul_comm, show star v = (starRingEnd ℂ) v from rfl, Complex.mul_conj]
    simp [v, Complex.normSq_mul, map_pow, wave_sq]
  have hz : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, ← sq] using
      (show Complex.normSq z = 1 by simp [z, map_pow, wave_sq])
  have hr : -1 ≤ z.re := by
    by_contra! hh
    nlinarith [sq_nonneg z.im, mul_pos (show 0 < -1 - z.re by linarith) (show 0 < 1 - z.re by linarith)]
  have h₁ : mixed n t = v * ((a : ℂ) + (b : ℂ) * z) := by
    dsimp [mixed, v, a, b, z]
    ring
  have h₂ : mixed (n + 1) t = v * (Complex.I * ((a : ℂ) + (3 : ℂ) * (b : ℂ) * z)) := by
    dsimp [mixed, v, a, b, z]
    simp only [pow_succ, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [h₁, h₂, star_mul]
  have he : star ((a : ℂ) + (b : ℂ) * z) * star v *
      (v * (Complex.I * ((a : ℂ) + 3 * (b : ℂ) * z))) =
      star ((a : ℂ) + (b : ℂ) * z) * (Complex.I * ((a : ℂ) + 3 * (b : ℂ) * z)) := by
    rw [mul_assoc, ← mul_assoc (star v), hv, one_mul]
  rw [he]
  have hcalc : (star ((a : ℂ) + (b : ℂ) * z) *
      (Complex.I * ((a : ℂ) + 3 * (b : ℂ) * z))).im =
      a^2 + 3*b^2*(z.re^2 + z.im^2) + 4*a*b*z.re := by
    change ((starRingEnd ℂ) ((a : ℂ) + (b : ℂ) * z) * _).im = _
    simp [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im]
    ring
  rw [hcalc, hz, mul_one]
  have hab : a < b := by dsimp [a, b]; linarith
  have ha : 0 < a := by norm_num [a]
  have hb' : 0 < b := ha.trans hab
  nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < 3*b-a by linarith),
    mul_nonneg (show 0 ≤ 4*a*b by positivity) (show 0 ≤ z.re + 1 by linarith)]

lemma mixed_third : mixed 0 (Real.arccos (1/4)) = ((-2/7 : ℝ) : ℂ) := by
  let t := Real.arccos (1/4)
  have hc : (wave t).re = 1/4 := by
    simpa [wave, t] using Real.cos_arccos (x := 1/4) (by norm_num) (by norm_num)
  have hs : (wave t).im ^ 2 = 15/16 := by
    have h := wave_sq t
    rw [Complex.normSq_apply, ← sq, ← sq, hc] at h
    linarith
  change mixed 0 t = _
  apply Complex.ext <;>
    simp [mixed, pow_succ, Complex.mul_re, Complex.mul_im, hc] <;>
    nlinarith [hs, congrArg (fun r : ℝ => r * (wave t).im) hs]

lemma mixed_not_ellipse (A : AffineEquiv ℝ ℂ ℂ) :
    Set.image (mixed 0) (Set.Icc 0 (2 * Real.pi)) ≠
      Set.image (fun z : ℂ => A z) (Metric.sphere (0 : ℂ) 1) := by
  intro h
  have hm (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
      mixed 0 t ∈ Set.image (fun z : ℂ => A z) (Metric.sphere (0 : ℂ) 1) := by
    rw [← h]
    exact ⟨t, ht, rfl⟩
  have hx := hm Real.pi ⟨Real.pi_nonneg, by linarith [Real.pi_pos]⟩
  have hy := hm 0 ⟨le_rfl, by positivity⟩
  have hw := hm (Real.arccos (1/4)) ⟨Real.arccos_nonneg _, by
    linarith [Real.arccos_le_pi (1/4), Real.pi_pos]⟩
  rw [show mixed 0 Real.pi = -1 by simpa [mixed_zero] using mixed_anti 0] at hx
  rw [mixed_zero] at hy
  rw [mixed_third] at hw
  obtain ⟨x, hx, hx'⟩ := hx
  obtain ⟨y, hy, hy'⟩ := hy
  obtain ⟨w, hw, hw'⟩ := hw
  change A x = -1 at hx'
  change A y = 1 at hy'
  change A w = _ at hw'
  have hxy : x ≠ y := by
    intro e
    rw [e, hy'] at hx'
    norm_num at hx'
  have hline : (AffineMap.lineMap x y (5/14 : ℝ)) = w := by
    apply A.injective
    change A.toAffineMap (AffineMap.lineMap x y (5/14 : ℝ)) = A w
    rw [AffineMap.apply_lineMap]
    change AffineMap.lineMap (A x) (A y) (5/14 : ℝ) = A w
    rw [hx', hy', hw', AffineMap.lineMap_apply_module]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [AffineMap.lineMap_apply_module] at hline
  have hb := combo_mem_ball_of_ne (Metric.sphere_subset_closedBall hx)
    (Metric.sphere_subset_closedBall hy) hxy
    (show 0 < (1 - 5/14 : ℝ) by norm_num) (show 0 < (5/14 : ℝ) by norm_num)
    (by ring)
  rw [hline, Metric.mem_ball] at hb
  rw [Metric.mem_sphere] at hw
  linarith

end
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292598.main) := by
  intro h
  have hp : Function.Periodic (OMA.mixed 0) (2 * Real.pi) := by
    simpa [two_mul] using OMA.mixed_anti.periodic
  obtain ⟨A, hA⟩ := h (OMA.mixed 0) OMA.mixed_smooth hp OMA.mixed_zero OMA.mixed_anti (by
    intro n t
    rw [OMA.mixed_derivs, OMA.mixed_derivs]
    exact OMA.mixed_pos n t)
  exact OMA.mixed_not_ellipse A hA
