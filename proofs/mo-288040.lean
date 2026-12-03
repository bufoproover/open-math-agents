import OMAStatements.S_mo_288040

open OMA.S_mo_288040 MeasureTheory Set
open scoped ContDiff BigOperators ENNReal

namespace OMA.Cheb

variable {n : ℕ} (hn : 3 ≤ n)

abbrev iz : Fin n := ⟨0, by omega⟩
abbrev ix : Fin n := ⟨1, by omega⟩

noncomputable def b (i : Fin n) : Euc n := EuclideanSpace.single i 1

noncomputable def ev (i : Fin n) : Euc n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i

noncomputable def total : Euc n →L[ℝ] ℝ := ∑ i : Fin n, ev i

noncomputable def v : Euc n := b (iz hn) + b (ix hn)

noncomputable def P : Euc n →L[ℝ] Euc n :=
  ContinuousLinearMap.id ℝ _ - (ev (iz hn)).smulRight (v hn)

noncomputable def R : Euc n →L[ℝ] Euc n :=
  ContinuousLinearMap.id ℝ _ - (ev (iz hn)).smulRight (b (iz hn))

noncomputable def forward (x : Euc n) : Euc n :=
  P hn x + Real.cosh (total x) • b (iz hn)

noncomputable def backward (y : Euc n) : Euc n :=
  R hn y + ((Real.arcosh (ev (iz hn) y) - total (R hn y)) / 2) • v hn

@[simp] lemma ev_b (i j : Fin n) : ev i (b j) = if i = j then 1 else 0 := by
  simp [ev, b]

@[simp] lemma total_b (i : Fin n) : total (b i) = 1 := by
  simp [total, ev_b]

lemma iz_ne_ix : iz hn ≠ ix hn := by
  intro h
  have := congrArg Fin.val h
  simp at this

@[simp] lemma ev_v : ev (iz hn) (v hn) = 1 := by
  simp [v]

@[simp] lemma total_v : total (v hn) = 2 := by
  simp [v]
  norm_num

lemma P_apply (x : Euc n) : P hn x = x - ev (iz hn) x • v hn := by simp [P]

lemma R_apply (x : Euc n) : R hn x = x - ev (iz hn) x • b (iz hn) := by simp [R]

@[simp] lemma ev_P (x : Euc n) : ev (iz hn) (P hn x) = 0 := by
  simp [P]

@[simp] lemma ev_R (x : Euc n) : ev (iz hn) (R hn x) = 0 := by
  simp [R]

@[simp] lemma P_v : P hn (v hn) = 0 := by simp [P_apply]

@[simp] lemma R_b : R hn (b (iz hn)) = 0 := by simp [R_apply]

@[simp] lemma ev_forward (x : Euc n) : ev (iz hn) (forward hn x) = Real.cosh (total x) := by
  simp [forward]

@[simp] lemma total_backward (y : Euc n) : total (backward hn y) = Real.arcosh (ev (iz hn) y) := by
  simp [backward]

lemma backward_forward (x : Euc n) (hx : 0 < total x) : backward hn (forward hn x) = x := by
  have h : R hn (forward hn x) = P hn x := by
    simp [forward, R_apply hn (P hn x)]
  have h' : (total x - total (P hn x)) / 2 = ev (iz hn) x := by
    simp [P_apply]
  rw [backward, ev_forward, Real.arcosh_cosh hx.le, h, h', P_apply]
  abel

lemma forward_backward (y : Euc n) (hy : 1 < ev (iz hn) y) : forward hn (backward hn y) = y := by
  have h : P hn (backward hn y) = R hn y := by
    simp [backward, P_apply hn (R hn y)]
  rw [forward, h, total_backward, Real.cosh_arcosh hy.le, R_apply]
  abel

def D (n : ℕ) : Set (Euc n) := total ⁻¹' Ioi 0
def U : Set (Euc n) := ev (iz hn) ⁻¹' Ioi 1

lemma open_D : IsOpen (D n) := isOpen_Ioi.preimage total.continuous

lemma open_U : IsOpen (U hn) := isOpen_Ioi.preimage (ev (iz hn)).continuous

lemma smooth_forward : ContDiff ℝ ∞ (forward hn) :=
  (P hn).contDiff.add ((Real.contDiff_cosh.comp total.contDiff).smul contDiff_const)

lemma smooth_backward : ContDiffOn ℝ ∞ (backward hn) (U hn) := by
  have h : ContDiffOn ℝ ∞ (fun y : Euc n => Real.arcosh (ev (iz hn) y)) (U hn) :=
    Real.contDiffOn_arcosh.comp (ev (iz hn)).contDiff.contDiffOn (fun _ hy => hy)
  exact (R hn).contDiff.contDiffOn.add
    (((h.sub (total.contDiff.comp (R hn).contDiff).contDiffOn).div contDiffOn_const
      (fun _ _ => two_ne_zero)).smul contDiffOn_const)

noncomputable def chart : OpenPartialHomeomorph (Euc n) (Euc n) where
  toFun := forward hn
  invFun := backward hn
  source := D n
  target := U hn
  map_source' := by
    intro x hx
    change 0 < total x at hx
    change 1 < ev (iz hn) (forward hn x)
    rw [ev_forward, Real.one_lt_cosh]
    exact hx.ne'
  map_target' := by
    intro y hy
    change 0 < total (backward hn y)
    simpa only [total_backward] using Real.arcosh_pos hy
  left_inv' := fun x hx => backward_forward hn x hx
  right_inv' := fun y hy => forward_backward hn y hy
  open_source := open_D
  open_target := open_U hn
  continuousOn_toFun := (smooth_forward hn).continuous.continuousOn
  continuousOn_invFun := (smooth_backward hn).continuousOn

lemma fwd_deriv (x : Euc n) :
    HasFDerivAt (forward hn)
      (P hn + (Real.sinh (total x) • total).smulRight (b (iz hn))) x := by
  exact (P hn).hasFDerivAt.add
    (((Real.hasDerivAt_cosh (total x)).comp_hasFDerivAt x total.hasFDerivAt).smul_const _)

lemma norm_P_b (i : Fin n) : ‖P hn (b i)‖ = 1 := by
  by_cases h : iz hn = i
  · subst i
    rw [P_apply]
    have he : b (iz hn) - (1 : ℝ) • v hn = - b (ix hn) := by simp [v]
    rw [ev_b, if_pos rfl, he, norm_neg]
    simp [b]
  · rw [P_apply, ev_b, if_neg h, zero_smul, sub_zero]
    simp [b]

lemma chart_len (x : Euc n) (hx : x ∈ D n) (i : Fin n) :
    ‖(fderivWithin ℝ (forward hn) (D n) x) (b i)‖ ^ 2 /
      (height hn (forward hn x)) ^ 2 = 1 := by
  rw [(fwd_deriv hn x).hasFDerivWithinAt.fderivWithin
    (open_D.uniqueDiffWithinAt hx)]
  have he : height hn (forward hn x) = Real.cosh (total x) := ev_forward hn x
  have hz : inner ℝ (P hn (b i)) (Real.sinh (total x) • b (iz hn)) = 0 := by
    rw [real_inner_comm, real_inner_smul_left]
    have hv : inner ℝ (b (iz hn)) (P hn (b i)) = 0 := by
      rw [b, EuclideanSpace.inner_single_left]
      change (starRingEnd ℝ) 1 * ev (iz hn) (P hn (b i)) = 0
      rw [ev_P, mul_zero]
    rw [hv, mul_zero]
  have hp : ‖P hn (b i) + Real.sinh (total x) • b (iz hn)‖ ^ 2 =
      ‖P hn (b i)‖ ^ 2 + ‖Real.sinh (total x) • b (iz hn)‖ ^ 2 := by
    simpa only [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero _ _).2 hz
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, total_b, smul_eq_mul, mul_one, he]
  rw [hp, norm_P_b, norm_smul]
  have hb : ‖b (iz hn)‖ = 1 := by simp [b]
  rw [hb, mul_one, Real.norm_eq_abs, sq_abs, one_pow, Real.cosh_sq']
  exact div_self (by positivity)

lemma U_subset : U hn ⊆ upperHalfSpace hn := by
  intro x hx
  exact lt_trans zero_lt_one (show 1 < height hn x from hx)

lemma vol_U : hyperbolicVolume hn (U hn) = ⊤ := by
  let s : Fin n → Set ℝ := fun i => if i = iz hn then Ioo 1 2 else univ
  let B : Set (Fin n → ℝ) := univ.pi s
  let S : Set (Euc n) := WithLp.ofLp ⁻¹' B
  have hmB : MeasurableSet B := by
    apply MeasurableSet.pi countable_univ
    intro i hi
    by_cases h : i = iz hn <;> simp [s, h]
  have hp := PiLp.volume_preserving_ofLp (Fin n)
  have hmS : MeasurableSet S := hp.measurable hmB
  have hs0 (x : Euc n) (hx : x ∈ S) : height hn x ∈ Ioo (1 : ℝ) 2 := by
    have hh := hx (iz hn) (mem_univ _)
    simpa [s, height] using hh
  have hsub : S ⊆ U hn := fun x hx => (hs0 x hx).1
  have hv : (volume : Measure (Euc n)) S = ⊤ := by
    rw [show (volume : Measure (Euc n)) S = volume B from hp.measure_preimage hmB.nullMeasurableSet]
    change volume (univ.pi s) = ⊤
    rw [volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (ix hn))]
    have ht : volume (s (ix hn)) = ⊤ := by simp [s, (iz_ne_ix hn).symm]
    rw [ht, ENNReal.top_mul]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    by_cases h : i = iz hn
    · norm_num [s, h, Real.volume_Ioo]
    · simp [s, h]
  have hvol : hyperbolicVolume hn S = ⊤ := by
    rw [hyperbolicVolume, withDensity_apply _ hmS,
      Measure.restrict_restrict_of_subset (hsub.trans (U_subset hn))]
    apply top_le_iff.mp
    let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹
    have hc : c ≠ 0 := by dsimp [c]; positivity
    have hb : ∀ᵐ x ∂(volume : Measure (Euc n)).restrict S,
        c ≤ ENNReal.ofReal ((height hn x ^ n)⁻¹) := by
      filter_upwards [ae_restrict_mem hmS] with x hx
      have h := hs0 x hx
      apply ENNReal.ofReal_le_ofReal
      simp only [← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (pow_pos (lt_trans zero_lt_one h.1) _)
        (pow_le_pow_left₀ (le_trans zero_le_one h.1.le) h.2.le _)
    calc
      ⊤ = ∫⁻ _ in S, c ∂(volume : Measure (Euc n)) := by
        rw [lintegral_const, Measure.restrict_apply_univ, hv, ENNReal.mul_top hc]
      _ ≤ _ := lintegral_mono_ae hb
  exact top_unique (hvol ▸ measure_mono hsub)

end OMA.Cheb

open OMA.Cheb

theorem OMA.solution : type_of% @OMA.S_mo_288040.main := by
  intro n hn
  exact ⟨U hn, open_U hn, U_subset hn, vol_U hn, chart hn, rfl,
    (smooth_forward hn).contDiffOn, smooth_backward hn, chart_len hn⟩
