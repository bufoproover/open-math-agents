import OMAStatements.S_mo_460424

open OMA.S_mo_460424 Complex UpperHalfPlane Function Filter SlashInvariantForm ModularForm
open scoped Topology MatrixGroups
namespace WeberProof

noncomputable def P (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
noncomputable def R (z : ℂ) : ℂ := exp ((Real.pi : ℂ) * Complex.I * z / 24)
lemma Rne (z : ℂ) : R z ≠ 0 := exp_ne_zero _
lemma phne : weberPhase ≠ 0 := exp_ne_zero _
lemma Radd (z w : ℂ) : R (z + w) = R z * R w := by
  unfold R
  rw [← exp_add]
  congr 1
  ring
lemma Rpow (z : ℂ) (n : ℕ) : R z ^ n = R (n * z) := by
  rw [R, R, ← exp_nsmul, nsmul_eq_mul]
  congr 1
  ring
lemma ph24 : weberPhase ^ (24 : ℕ) = -1 := by
  have h1 : weberPhase = R 1 := by simp [R, weberPhase]
  rw [h1, Rpow, mul_one, R]
  rw [show (Real.pi : ℂ) * Complex.I * (↑(24 : ℕ) : ℂ) / 24 = (Real.pi : ℂ) * Complex.I by push_cast; ring, exp_pi_mul_I]
lemma ph48 : weberPhase ^ (48 : ℕ) = 1 := by
  rw [show (48 : ℕ) = 24 * 2 by norm_num, pow_mul, ph24]
  norm_num
lemma qp (z : ℂ) : Periodic.qParam 1 z = R z ^ 48 := by
  rw [Rpow, R, Periodic.qParam]
  congr 1
  push_cast
  ring
lemma etaR (z : ℂ) : ModularForm.eta z = R z ^ 2 * P (R z ^ 48) := by
  change Periodic.qParam 24 z * P (Periodic.qParam 1 z) = _
  have h : Periodic.qParam 24 z = R z ^ 2 := by
    rw [Rpow, R, Periodic.qParam]
    congr 1
    push_cast
    ring
  rw [h, qp]
lemma Rhalf (z : ℂ) : R (z / 2) ^ 2 = R z := by rw [Rpow]; congr 1; push_cast; ring
lemma etaPlus (z : ℂ) : weberPhase⁻¹ * ModularForm.eta ((z + 1) / 2) = R z * P (-(R z ^ 24)) := by
  rw [etaR, show (48 : ℕ) = 2 * 24 by norm_num, pow_mul, Rhalf, Radd, mul_pow, show R 1 = weberPhase by simp [R, weberPhase], ph24, mul_neg_one]
  field_simp [phne]
lemma etaHalf (z : ℂ) : ModularForm.eta (z / 2) = R z * P (R z ^ 24) := by
  rw [etaR, show (48 : ℕ) = 2 * 24 by norm_num, pow_mul, Rhalf]
lemma etaDouble (z : ℂ) : ModularForm.eta (2 * z) = R z ^ 4 * P (R z ^ 96) := by
  have h : R (2 * z) = R z ^ 2 := by rw [Rpow]; norm_num
  rw [etaR, h, ← pow_mul, ← pow_mul]

lemma combine {f₁ f₂ g₁ g₂ : ℕ → ℂ} {a b c d : ℂ}
    (ha : HasProd f₁ a) (hb : HasProd f₂ b) (hc : HasProd g₁ c) (hd : HasProd g₂ d)
    (hv : Multipliable (fun n : ℕ => g₁ (2*n)))
    (he : ∀ n : ℕ, f₁ (2*n)*f₂ (2*n) = g₁ (2*n))
    (ho : ∀ n : ℕ, f₁ (2*n+1)*f₂ (2*n+1) = g₁ n*g₁ n)
    (hg : ∀ n : ℕ, g₁ (2*n+1) = g₂ n) : a*b*d=c^3 := by
  let x := ∏' n : ℕ, g₁ (2*n)
  have hx : HasProd (fun n : ℕ => g₁ (2*n)) x := hv.hasProd
  have hgo : HasProd (fun n : ℕ => g₁ (2*n+1)) d := by simpa only [hg] using hd
  have hc' : x*d = c := (hx.even_mul_odd hgo).unique hc
  have hfe : HasProd (fun n : ℕ => f₁ (2*n)*f₂ (2*n)) x := by simpa only [he] using hx
  have hfo : HasProd (fun n : ℕ => f₁ (2*n+1)*f₂ (2*n+1)) (c*c) := by
    simpa only [ho] using hc.mul hc
  have h : a*b = x*(c*c) := (ha.mul hb).unique (hfe.even_mul_odd hfo)
  calc
    a*b*d = (x*(c*c))*d := congrArg (· * d) h
    _ = (x*d)*(c*c) := by ring
    _ = _ := by rw [hc', pow_succ, pow_two]; ring

lemma prodP {t : ℂ} (ht : ‖t‖ < 1) : P (-t) * P t * P (t ^ 4) = P (t ^ 2) ^ 3 := by
  have hneg : ‖-t‖ < 1 := by rwa [norm_neg]
  have h2 : ‖t ^ 2‖ < 1 := by simpa only [norm_pow] using pow_lt_one₀ (norm_nonneg t) ht (by decide : 2 ≠ 0)
  have h4 : ‖t ^ 4‖ < 1 := by simpa only [norm_pow] using pow_lt_one₀ (norm_nonneg t) ht (by decide : 4 ≠ 0)
  refine combine (multipliable_one_sub_pow hneg).hasProd (multipliable_one_sub_pow ht).hasProd (multipliable_one_sub_pow h2).hasProd (multipliable_one_sub_pow h4).hasProd ?_ ?_ ?_ ?_
  · have hs : Summable (fun n : ℕ => ‖-(t^2) * (t^4)^n‖) := by
      simp only [norm_mul, norm_neg, norm_pow]
      apply Summable.mul_left
      exact summable_geometric_of_lt_one (by positivity) (by simpa only [norm_pow] using h4)
    have h := multipliable_one_add_of_summable hs
    apply h.congr
    intro n
    rw [show 2*n+1 = 1+2*n by omega, pow_add, pow_one, pow_mul, ← pow_mul]
    ring
  · intro n
    rw [neg_pow, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul, ← pow_mul]
    rw [show 2 * (2*n+1) = (2*n+1) + (2*n+1) by omega, pow_add]
    ring
  · intro n
    rw [show 2*n+1+1 = 2*(n+1) by omega, pow_mul, pow_mul, neg_sq]
  · intro n
    rw [← pow_mul, ← pow_mul]
    congr 2
    omega

lemma normt (z : UpperHalfPlane) : ‖R (z : ℂ) ^ 24‖ < 1 := by
  have h := z.norm_qParam_lt_one 1
  rw [Nat.cast_one, qp, show (48 : ℕ) = 24 * 2 by norm_num, pow_mul, norm_pow] at h
  nlinarith [norm_nonneg (R (z : ℂ) ^ 24)]
lemma prodEta (z : UpperHalfPlane) : (weberPhase⁻¹ * ModularForm.eta (((z : ℂ) + 1) / 2)) * ModularForm.eta ((z : ℂ) / 2) * ModularForm.eta (2 * (z : ℂ)) = ModularForm.eta z ^ 3 := by
  rw [etaPlus, etaHalf, etaDouble, etaR, show (96 : ℕ) = 24 * 4 by norm_num, pow_mul, show (48 : ℕ) = 24 * 2 by norm_num, pow_mul]
  have h := prodP (normt z)
  generalize R (z : ℂ) = r at h ⊢
  generalize P (-(r^24)) = a at h ⊢
  generalize P (r^24) = b at h ⊢
  generalize P ((r^24)^4) = c at h ⊢
  generalize P ((r^24)^2) = d at h ⊢
  linear_combination r^6 * h

lemma imScale (a : ℝ) (z : ℂ) : ((a : ℂ) * z).im = a * z.im := by simp [Complex.mul_im]
lemma reScale (a : ℝ) (z : ℂ) : ((a : ℂ) * z).re = a * z.re := by simp [Complex.mul_re]
lemma hhalf {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : z / 2 ∈ upperHalfPlaneSet := by
  change 0 < (z / 2 : ℂ).im
  rw [show z / 2 = (↑(1/2 : ℝ) : ℂ) * z by push_cast; ring, imScale]
  exact mul_pos (by norm_num) hz
lemma hdouble {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : 2 * z ∈ upperHalfPlaneSet := by
  change 0 < (2 * z).im
  rw [show (2 : ℂ) = ↑(2 : ℝ) by norm_num, imScale]
  exact mul_pos two_pos hz
lemma hplus {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : z + 1 ∈ upperHalfPlaneSet := by
  change 0 < (z + 1).im
  simpa using hz
lemma sqScale {z : ℂ} {a : ℝ} (ha : 0 < a) : Complex.sqrt ((a : ℂ) * z) = (Real.sqrt a : ℂ) * Complex.sqrt z := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite (a := z), norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha, reScale, imScale]
  simp only [mul_nonneg_iff_of_pos_left ha]
  rw [show (a * ‖z‖ + a * z.re) / 2 = a * ((‖z‖ + z.re) / 2) by ring,
      show (a * ‖z‖ - a * z.re) / 2 = a * ((‖z‖ - z.re) / 2) by ring,
      Real.sqrt_mul ha.le, Real.sqrt_mul ha.le]
  push_cast
  ring
lemma sqne {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by rw [sqrt_eq_exp hz]; exact exp_ne_zero _
lemma sq2ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
lemma etaS {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : ModularForm.eta (-1 / z) = (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * ModularForm.eta z) := by
  exact eta_comp_eq_csqrt_I_inv hz
lemma S_coe (z : UpperHalfPlane) : ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = -1 / (z : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]
  simp [neg_div]
lemma sswaps (z : UpperHalfPlane) : (weber (ModularGroup.S • z)).2 = ((weber z).2.2, (weber z).2.1) := by
  have hh := etaS (hhalf z.coe_im_pos)
  have hd := etaS (hdouble z.coe_im_pos)
  rw [show ((-1 : ℂ) / ((z : ℂ)/2)) = 2 * (-1 / (z : ℂ)) by ring] at hh
  rw [show ((-1 : ℂ) / (2 * (z : ℂ))) = (-1 / (z : ℂ)) / 2 by ring] at hd
  have hs2 : (2 * (z : ℂ)).sqrt = (Real.sqrt 2 : ℂ) * (z : ℂ).sqrt := by
    simpa only [ofReal_ofNat] using sqScale (z := (z : ℂ)) (a := 2) (by norm_num)
  have hsHalf := sqScale (z := (z : ℂ) / 2) (a := 2) (by norm_num)
  rw [show ((↑(2 : ℝ) : ℂ) * ((z : ℂ) / 2)) = z by push_cast; ring] at hsHalf
  have h := etaS z.coe_im_pos
  simp only [weber, S_coe]
  rw [h, hh, hd, hs2]
  have hn := eta_ne_zero z.coe_im_pos
  have hi := sqne Complex.I_ne_zero
  have hsz := sqne z.ne_zero
  have hsHalfne : ((z : ℂ) / 2).sqrt ≠ 0 := sqne (div_ne_zero z.ne_zero two_ne_zero)
  have hr := sq2ne
  apply Prod.ext
  · dsimp only; field_simp
  · dsimp only; rw [hsHalf]; field_simp
lemma s_inv (z : UpperHalfPlane) : ModularGroup.S⁻¹ • z = ModularGroup.S • z := by
  apply (MulAction.injective ModularGroup.S)
  change ModularGroup.S • (ModularGroup.S⁻¹ • z) = _
  rw [← mul_smul, mul_inv_cancel, one_smul]
  apply UpperHalfPlane.ext
  simp only [S_coe, neg_div, one_div, inv_neg, inv_inv, neg_neg]
lemma weberProd (z : UpperHalfPlane) : (weber z).1 * (weber z).2.1 * (weber z).2.2 = (Real.sqrt 2 : ℂ) := by
  let w : ℂ := z
  let a := weberPhase⁻¹ * ModularForm.eta ((w+1)/2)
  let b := ModularForm.eta (w/2)
  let d := ModularForm.eta (2*w)
  let e := ModularForm.eta w
  let s : ℂ := Real.sqrt 2
  have hn : e ≠ 0 := eta_ne_zero z.coe_im_pos
  have h : a*b*d = e^3 := prodEta z
  change (a/e)*(b/e)*(s*d/e) = s
  rw [div_mul_div_comm, div_mul_div_comm, show e*e*e = e^3 by ring, div_eq_iff (pow_ne_zero _ hn)]
  calc
    _ = s*(a*b*d) := by ring
    _ = _ := by rw [h]
lemma sForm (z : UpperHalfPlane) : weber (ModularGroup.S • z) = ((weber z).1, (weber z).2.2, (weber z).2.1) := by
  have h := sswaps z
  apply Prod.ext _ h
  dsimp only
  have h₁ := weberProd (ModularGroup.S • z)
  have h₂ := weberProd z
  have h3 : (weber z).2.1 * (weber z).2.2 ≠ 0 := by
    intro hn
    apply sq2ne
    rw [← h₂, mul_assoc, hn, mul_zero]
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  dsimp only at ha hb
  rw [ha, hb] at h₁
  apply (mul_left_cancel₀ h3)
  linear_combination h₁ - h₂

lemma tForm (z : UpperHalfPlane) : weber (ModularGroup.T • z) =
      (weberPhase⁻¹ * (weber z).2.1, weberPhase⁻¹ * (weber z).1, weberPhase^2 * (weber z).2.2) := by
  have h : ((ModularGroup.T • z : UpperHalfPlane) : ℂ) = (z : ℂ) + 1 := by
    simpa only [zpow_one, Int.cast_one] using ModularGroup.coe_T_zpow_smul_eq z (n := 1)
  have hp : R 1 = weberPhase := by simp [R, weberPhase]
  have pn := phne
  have p96 : weberPhase ^ (96 : ℕ) = 1 := by rw [show (96 : ℕ) = 48*2 by norm_num, pow_mul, ph48, one_pow]
  simp only [weber, h]
  simp only [etaHalf, etaDouble]
  simp only [etaR, Radd, hp, mul_pow, ph24, ph48, p96, mul_one, mul_neg_one, neg_neg]
  apply Prod.ext
  · dsimp only; field_simp
  · apply Prod.ext <;> dsimp only <;> field_simp

lemma step_pos (z : UpperHalfPlane) : undoWeberMove (some 1) (weber (move z (some 1))) = weber z := by
  rw [show move z (some 1) = ModularGroup.T • z by simp only [move, zpow_one], tForm]
  simp [undoWeberMove, phne]
lemma step_neg (z : UpperHalfPlane) : undoWeberMove (some (-1)) (weber (move z (some (-1)))) = weber z := by
  have h := (tForm (ModularGroup.T⁻¹ • z)).symm
  rw [← mul_smul, mul_inv_cancel, one_smul] at h
  simpa [move, undoWeberMove, zpow_neg, div_inv_eq_mul, mul_comm] using h
lemma step_s (z : UpperHalfPlane) : undoWeberMove none (weber (move z none)) = weber z := by
  rw [show move z none = ModularGroup.S • z by rfl, sForm]
  rfl

lemma zero_mod (f : UpperHalfPlane → ℂ)
    (hs : ∀ z : UpperHalfPlane, f (ModularGroup.S • z) = f z)
    (ht : ∀ z : UpperHalfPlane, f (ModularGroup.T • z) = f z)
    (hd : DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet)
    (hz : Tendsto f atImInfty (𝓝 0)) : f = 0 := by
  have hS : SlashAction.map (0 : ℤ) ModularGroup.S f = f := by
    ext z
    simpa only [ModularForm.SL_slash_def, neg_zero, zpow_zero, mul_one] using hs z
  have hT : SlashAction.map (0 : ℤ) ModularGroup.T f = f := by
    ext z
    simpa only [ModularForm.SL_slash_def, neg_zero, zpow_zero, mul_one] using ht z
  let F : ModularForm 𝒮ℒ 0 := {
    toFun := f
    slash_action_eq' := by
      rintro _ ⟨g, rfl⟩
      exact slash_action_generators_SL2Z hS hT g
    holo' := UpperHalfPlane.mdifferentiable_iff.mpr hd
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro γ _
      rw [slash_action_generators_SL2Z hS hT γ]
      exact IsZeroAtImInfty.isBoundedAtImInfty hz
  }
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const F
  change f = Function.const _ c at hc
  rw [hc] at hz ⊢
  have : c = 0 := tendsto_nhds_unique tendsto_const_nhds hz
  subst c
  rfl
noncomputable def D (z : UpperHalfPlane) : ℂ := (weber z).1^8 - (weber z).2.1^8 - (weber z).2.2^8
lemma holoD : DifferentiableOn ℂ (D ∘ ofComplex) upperHalfPlaneSet := by
  intro z hz
  let f : ℂ → ℂ := fun w =>
    (weberPhase⁻¹ * ModularForm.eta ((w+1)/2) / ModularForm.eta w)^8 -
    (ModularForm.eta (w/2) / ModularForm.eta w)^8 -
    ((Real.sqrt 2 : ℂ) * ModularForm.eta (2*w) / ModularForm.eta w)^8
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta ((w+1)/2)) z := by
    have d : DifferentiableAt ℂ ModularForm.eta ((z+1)/2) := differentiableAt_eta_of_mem_upperHalfPlaneSet (hhalf (hplus hz))
    change DifferentiableAt ℂ (ModularForm.eta ∘ (fun w : ℂ => (w+1)/2)) z
    exact d.comp z (by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta (w/2)) z := by
    have d : DifferentiableAt ℂ ModularForm.eta (z/2) := differentiableAt_eta_of_mem_upperHalfPlaneSet (hhalf hz)
    change DifferentiableAt ℂ (ModularForm.eta ∘ (fun w : ℂ => w/2)) z
    exact d.comp z (by fun_prop)
  have h₃ : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta (2*w)) z := by
    have d : DifferentiableAt ℂ ModularForm.eta (2*z) := differentiableAt_eta_of_mem_upperHalfPlaneSet (hdouble hz)
    change DifferentiableAt ℂ (ModularForm.eta ∘ (fun w : ℂ => 2*w)) z
    exact d.comp z (by fun_prop)
  have h₄ := differentiableAt_eta_of_mem_upperHalfPlaneSet hz
  have hn := eta_ne_zero hz
  have hh : DifferentiableAt ℂ f z :=
    ((((h₁.const_mul _).div h₄ hn).pow 8).sub ((h₂.div h₄ hn).pow 8)).sub (((h₃.const_mul _).div h₄ hn).pow 8)
  apply hh.differentiableWithinAt.congr
  · intro w hw
    change D (ofComplex w) = f w
    simp [D, weber, f, ofComplex_apply_of_im_pos hw]
  · change D (ofComplex z) = f z
    simp [D, weber, f, ofComplex_apply_of_im_pos hz]
lemma Plim : Tendsto P (𝓝 0) (𝓝 1) := by
  have hd : DifferentiableAt ℂ P 0 := (differentiableOn_tprod_one_sub_pow _ (Metric.mem_ball_self zero_lt_one)).differentiableAt (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
  have h : P 0 = 1 := by simp [P]
  rw [← h]
  exact hd.continuousAt
lemma Rlim (n : ℕ) (hn : 0 < n) : Tendsto (fun z : UpperHalfPlane => R (z : ℂ) ^ n) atImInfty (𝓝 0) := by
  have h (z : UpperHalfPlane) : R (z : ℂ) ^ n = Periodic.qParam (48 / n) (z : ℂ) := by
    rw [R, ← exp_nsmul, nsmul_eq_mul, Periodic.qParam]
    congr 1
    push_cast
    field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne']
    ring
  simpa only [h] using (qParam_tendsto_atImInfty (show 0 < (48 / (n : ℝ)) by positivity))
lemma slopeLim : ∃ c : ℂ, Tendsto (fun q : ℂ => (P (-q)^8 - P q^8)/q) (𝓝[≠] 0) (𝓝 c) := by
  have hd : DifferentiableAt ℂ P 0 := (differentiableOn_tprod_one_sub_pow _ (Metric.mem_ball_self zero_lt_one)).differentiableAt (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
  have hn : DifferentiableAt ℂ (fun q : ℂ => P (-q)) 0 := by
    have ht : DifferentiableAt ℂ P ((fun q : ℂ => -q) 0) := by simpa only [neg_zero] using hd
    exact ht.comp 0 (by fun_prop)
  have hs : DifferentiableAt ℂ (fun q : ℂ => P (-q)^8 - P q^8) 0 := (hn.pow 8).sub (hd.pow 8)
  refine ⟨deriv (fun q : ℂ => P (-q)^8 - P q^8) 0, ?_⟩
  apply (hasDerivAt_iff_tendsto_slope.mp hs.hasDerivAt).congr
  intro q
  simp [slope_def_field]
lemma decay : Tendsto D atImInfty (𝓝 0) := by
  let k : ℂ := (Real.sqrt 2 : ℂ)^8
  have hD (z : UpperHalfPlane) : D z =
      (R (z : ℂ) ^ 16 * (((P (-(R (z : ℂ) ^ 24)))^8 - (P (R (z : ℂ) ^ 24))^8) / (R (z : ℂ) ^ 24)) -
        k * R (z : ℂ) ^ 16 * P (R (z : ℂ) ^ 96)^8) / P (R (z : ℂ) ^ 48)^8 := by
    have hh := eta_ne_zero z.coe_im_pos
    rw [etaR] at hh
    have hp := (mul_ne_zero_iff.mp hh).2
    have hr := Rne (z : ℂ)
    let w : ℂ := z
    change (weberPhase⁻¹ * ModularForm.eta ((w+1)/2) / ModularForm.eta w)^8 - (ModularForm.eta (w/2) / ModularForm.eta w)^8 - ((Real.sqrt 2 : ℂ)*ModularForm.eta (2*w)/ModularForm.eta w)^8 = _
    rw [etaPlus w, etaHalf w, etaDouble w, etaR w]
    generalize R (z : ℂ) = r at hp hr ⊢
    generalize P (r^48) = p at hp ⊢
    generalize P (r^96) = c
    generalize P (-(r^24)) = a
    generalize P (r^24) = b
    dsimp only [k]
    simp only [div_pow, mul_pow, ← pow_mul]
    field_simp [hp, hr]
    ring
  obtain ⟨c, hc⟩ := slopeLim
  have h24 : Tendsto (fun z : UpperHalfPlane => R (z : ℂ)^24) atImInfty (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Rlim 24 (by decide), ?_⟩
    exact Eventually.of_forall fun z => pow_ne_zero _ (Rne _)
  have hh := (Rlim 16 (by decide)).mul (hc.comp h24)
  have hj := (tendsto_const_nhds (x := k)).mul (Rlim 16 (by decide)) |>.mul ((Plim.comp (Rlim 96 (by decide))).pow 8)
  have hz := (hh.sub hj).div ((Plim.comp (Rlim 48 (by decide))).pow 8) (by norm_num)
  have hz' := hz.congr (fun z => (hD z).symm)
  simpa only [zero_mul, mul_zero, sub_zero, zero_div] using hz'
lemma Dzero (z : UpperHalfPlane) : D z = 0 := by
  let f : UpperHalfPlane → ℂ := fun z => D z ^ 3
  have hs (z : UpperHalfPlane) : f (ModularGroup.S • z) = f z := by
    simp only [f, D, sForm]; congr 1; ring
  have ht (z : UpperHalfPlane) : f (ModularGroup.T • z) = f z := by
    have he : (weberPhase ^ (2 : ℕ)) ^ (8 : ℕ) = -(weberPhase⁻¹ ^ (8 : ℕ)) := by
      rw [← pow_mul, inv_pow]
      apply (mul_left_cancel₀ (pow_ne_zero (8 : ℕ) phne) (b := _) (c := _))
      rw [← pow_add, show (8 + 2*8 : ℕ) = 24 by norm_num, ph24, mul_neg, mul_inv_cancel₀ (pow_ne_zero _ phne)]
    have hcube : (-(weberPhase⁻¹ ^ (8 : ℕ))) ^ (3 : ℕ) = 1 := by
      rw [neg_pow, ← pow_mul, inv_pow, show (8*3 : ℕ) = 24 by norm_num, ph24]
      norm_num
    have hf : D (ModularGroup.T • z) = -(weberPhase⁻¹ ^ (8 : ℕ)) * D z := by
      simp only [D, tForm, mul_pow, he]
      ring
    simp only [f, hf, mul_pow, hcube, one_mul]
  have hf : f = 0 := zero_mod f hs ht (holoD.pow 3) (by simpa using decay.pow 3)
  have hz : D z ^ 3 = 0 := congrFun hf z
  by_contra hh
  exact pow_ne_zero _ hh hz

lemma branch {q : ℂ} (hq : ‖q‖ ≤ 1/16) : exp (log (P q ^ 24) / 24) = P q := by
  let L : ℕ → ℂ := fun n => log (1 - q ^ (n+1))
  have hpow (n : ℕ) : ‖q ^ (n+1)‖ ≤ (1/16 : ℝ) ^ (n+1) := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hq _
  have hb (n : ℕ) : ‖q ^ (n+1)‖ ≤ 1/2 := by
    apply (hpow n).trans
    rw [pow_succ]
    have := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num : (1:ℝ)/16 ≤ 1) (n := n)
    linarith
  have hL (n : ℕ) : ‖L n‖ ≤ (3/2) * (1/16 : ℝ) ^ (n+1) := by
    refine (by simpa [L, sub_eq_add_neg] using norm_log_one_add_half_le_self (z := -q^(n+1)) (by simpa using hb n) : ‖L n‖ ≤ (3/2) * ‖q^(n+1)‖).trans ?_
    exact mul_le_mul_of_nonneg_left (hpow n) (by norm_num)
  have hs0 : HasSum (fun n : ℕ => (1/16 : ℝ) ^ n) (1 - 1/16)⁻¹ := hasSum_geometric_of_norm_lt_one (by norm_num)
  have hs : HasSum (fun n : ℕ => (3/2) * (1/16 : ℝ) ^ (n+1)) (1/10) := by
    have h : (3/2 : ℝ) * (1/16) * (1 - 1/16)⁻¹ = 1/10 := by norm_num
    rw [← h]
    simpa only [pow_succ', ← mul_assoc] using hs0.mul_left ((3/2 : ℝ) * (1/16))
  have hLs : Summable L := Summable.of_norm_bounded hs.summable hL
  have hn : ‖∑' n, L n‖ ≤ (1/10 : ℝ) := by
    rw [← hs.tsum_eq]
    exact (norm_tsum_le_tsum_norm hLs.norm).trans (hLs.norm.tsum_le_tsum hL hs.summable)
  have he (n : ℕ) : exp (L n) = 1 - q^(n+1) := by
    apply exp_log
    intro h
    have h' : (1 : ℂ) = q^(n+1) := sub_eq_zero.mp h
    have := hb n
    rw [← h', norm_one] at this
    norm_num at this
  have hp : P q = exp (∑' n, L n) := by
    have hh := hLs.hasSum.cexp
    simpa only [P, Function.comp_apply, he] using hh.tprod_eq
  have hi : |(∑' n, L n).im| ≤ (1/10 : ℝ) := (abs_im_le_norm _).trans hn
  have hi' : (24 * (∑' n, L n)).im = 24 * (∑' n, L n).im := by simp [mul_im]
  rw [hp, ← exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, log_exp]
  · congr 1; ring
  · rw [hi']; linarith [Real.pi_gt_three, (abs_le.mp hi).1]
  · rw [hi']; linarith [Real.pi_gt_three, (abs_le.mp hi).2]
lemma qsmall (z : UpperHalfPlane) (hz : z ∈ ModularGroup.fd) : ‖Periodic.qParam 1 (z : ℂ)‖ ≤ 1/16 := by
  have him := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  have hhalf : (1/2 : ℝ) ≤ z.im := by nlinarith [z.im_pos]
  refine (Periodic.norm_qParam_le_of_one_half_le_im hhalf).trans ?_
  have h := Real.exp_one_gt_d9
  have h3 : 16 < Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    nlinarith [pow_lt_pow_left₀ (show (8/3:ℝ) < Real.exp 1 by linarith) (by norm_num) (by decide : (3:ℕ) ≠ 0)]
  rw [Real.exp_neg]
  exact inv_le_comm₀ (Real.exp_pos _) (by norm_num) |>.2 (by simpa using h3.le.trans (Real.exp_le_exp.mpr Real.pi_gt_three.le))
lemma recovery (z : UpperHalfPlane) (hz : z ∈ ModularGroup.fd) :
    recoverWeber z (ModularForm.eta (((z : ℂ) + 1) / 2)) (ModularForm.eta ((z : ℂ) / 2)) = weber z := by
  let a := weberPhase⁻¹ * ModularForm.eta (((z : ℂ) + 1) / 2)
  let b := ModularForm.eta ((z : ℂ) / 2)
  let d := ModularForm.eta (2 * (z : ℂ))
  let e := ModularForm.eta (z : ℂ)
  let q := Periodic.qParam 1 (z : ℂ)
  have hn : e ≠ 0 := eta_ne_zero z.coe_im_pos
  have hp : a*b*d = e^3 := prodEta z
  have hr : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr8 : (Real.sqrt 2 : ℂ)^8 = 16 := by rw [show (8 : ℕ) = 2*4 by norm_num, pow_mul, hr]; norm_num
  have hq := Dzero z
  change (a/e)^8 - (b/e)^8 - ((Real.sqrt 2 : ℂ)*d/e)^8 = 0 at hq
  simp only [div_pow, mul_pow, hr8] at hq
  have hd : a^8 - b^8 = 16*d^8 := by
    apply sub_eq_zero.mp
    exact (div_eq_zero_iff.mp (by simpa only [sub_div] using hq)).resolve_right (pow_ne_zero _ hn)
  have nq : q ≠ 0 := exp_ne_zero _
  have hp24 : (a*b*d)^8 = e^24 := by rw [hp, ← pow_mul]
  have hQ : q = R (z : ℂ) ^ 48 := qp _
  have hE : e = R (z : ℂ)^2 * P q := by rw [hQ]; exact etaR _
  have hu : a^8*b^8*(a^8-b^8)/(16*q) = P q^24 := by
    rw [hd]
    calc
      _ = (a*b*d)^8 / q := by simp only [mul_pow]; ring
      _ = e^24 / q := by rw [hp24]
      _ = _ := by rw [hE, mul_pow, ← pow_mul, ← hQ]; field_simp
  have hpref : exp ((Real.pi : ℂ) * Complex.I * (z : ℂ) / 12) = R (z : ℂ)^2 := by
    rw [R, ← exp_nsmul, nsmul_eq_mul]
    congr 1; push_cast; ring
  have hev : exp ((Real.pi : ℂ) * Complex.I * (z : ℂ) / 12) * exp (log (a^8*b^8*(a^8-b^8)/(16*q)) / 24) = e := by
    rw [hu, branch (qsmall z hz), hpref, hE]
  unfold recoverWeber
  change (a / _, b / _, (Real.sqrt 2 : ℂ) / ((a / _) * (b / _))) = (a/e, b/e, (Real.sqrt 2 : ℂ)*d/e)
  rw [hev]
  have hab : a*b ≠ 0 := by
    intro hab
    exact (pow_ne_zero 3 hn) (by rw [← hp, hab, zero_mul])
  have hh : (Real.sqrt 2 : ℂ) / ((a / e) * (b / e)) = (Real.sqrt 2 : ℂ)*d/e := by
    rw [div_mul_div_comm, div_div_eq_mul_div, ← pow_two, div_eq_div_iff hab hn]
    linear_combination -(Real.sqrt 2 : ℂ) * hp
  rw [hh]

lemma word (g : SL(2, ℤ)) : ∃ w : List (Option ℤ),
    (∀ z, w.foldl move z = g • z) ∧ (∀ z, w.foldr undoWeberMove (weber (w.foldl move z)) = weber z) := by
  have hg : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  have extend (a b : SL(2, ℤ)) (s : Option ℤ) (w : List (Option ℤ))
      (hw : ∀ z, w.foldl move z = b • z)
      (hwe : ∀ z, w.foldr undoWeberMove (weber (w.foldl move z)) = weber z)
      (ha : ∀ z, move z s = a • z)
      (hs : ∀ z, undoWeberMove s (weber (move z s)) = weber z) :
      ∃ v : List (Option ℤ), (∀ z, v.foldl move z = (a*b) • z) ∧
        (∀ z, v.foldr undoWeberMove (weber (v.foldl move z)) = weber z) := by
    refine ⟨w ++ [s], ?_, ?_⟩
    · intro z
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ha, hw, mul_smul]
    · intro z
      simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, hs, hwe]
  refine Subgroup.closure_induction_left ?_ ?_ ?_ hg
  · exact ⟨[], fun z => (one_smul _ _).symm, fun _ => rfl⟩
  · intro a ha b _ ih
    rcases ih with ⟨w, hw, hwe⟩
    rcases (show a = ModularGroup.S ∨ a = ModularGroup.T by simpa using ha) with rfl | rfl
    · exact extend _ _ none w hw hwe (fun _ => rfl) step_s
    · exact extend _ _ (some 1) w hw hwe (by simp only [move, zpow_one, implies_true]) step_pos
  · intro a ha b _ ih
    rcases ih with ⟨w, hw, hwe⟩
    rcases (show a = ModularGroup.S ∨ a = ModularGroup.T by simpa using ha) with rfl | rfl
    · exact extend _ _ none w hw hwe (fun z => (s_inv z).symm) step_s
    · exact extend _ _ (some (-1)) w hw hwe (by simp only [move, zpow_neg, zpow_one, implies_true]) step_neg

end WeberProof

theorem OMA.solution : type_of% @OMA.S_mo_460424.main := by
  intro τ
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  obtain ⟨w, hw, hwe⟩ := WeberProof.word g
  have hz : w.foldl move τ ∈ ModularGroup.fd := hw τ ▸ hg
  refine ⟨w, hz, ?_⟩
  rw [WeberProof.recovery _ hz, hwe]
