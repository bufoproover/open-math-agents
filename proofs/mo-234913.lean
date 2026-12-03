import OMAStatements.S_mo_234913

open MeasureTheory Filter Set Complex
open scoped Topology

namespace OMA.Mo234913

lemma sin_sub_pos {v : ℝ} (hv : v ∈ Ioo 0 Real.pi) : 0 < Real.sin v - v * Real.cos v := by
  have hd (u : ℝ) : HasDerivAt (fun z => Real.sin z - z * Real.cos z) (u * Real.sin u) u := by
    have h := (Real.hasDerivAt_sin u).fun_sub ((hasDerivAt_id u).fun_mul (Real.hasDerivAt_cos u))
    have he : Real.cos u - (1 * Real.cos u + id u * -Real.sin u) = u * Real.sin u := by simp [id]
    simpa [id] using! h.congr_deriv he
  have hm : StrictMonoOn (fun z => Real.sin z - z * Real.cos z) (Icc 0 Real.pi) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by fun_prop)
    intro u hu
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    exact mul_pos hu.1 (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2)
  simpa using hm ⟨le_rfl, Real.pi_pos.le⟩ ⟨hv.1.le, hv.2.le⟩ hv.1

lemma angle_deriv {v : ℝ} (hv : v ∈ Ioo 0 Real.pi) : ∃ d < 0, HasDerivAt Real.sinc d v := by
  have hv0 : v ≠ 0 := ne_of_gt hv.1
  refine ⟨(Real.cos v * v - Real.sin v) / v^2, div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero hv0), ?_⟩
  · have := sin_sub_pos hv
    linarith [mul_comm v (Real.cos v)]
  · have hd : HasDerivAt (fun z => Real.sin z / z) ((Real.cos v * v - Real.sin v) / v^2) v := by
      simpa using (Real.hasDerivAt_sin v).fun_div (hasDerivAt_id v) hv0
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hv.1] with z hz using Real.sinc_of_ne_zero (ne_of_gt hz)

lemma sincanti : StrictAntiOn Real.sinc (Icc 0 Real.pi) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) Real.continuous_sinc.continuousOn
  intro u hu
  rw [interior_Icc] at hu
  obtain ⟨d, hd, h⟩ := angle_deriv hu
  simpa [h.deriv] using hd

lemma sinc_pi : Real.sinc Real.pi = 0 := by rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]

lemma sincinv : ∃ g : ℝ → ℝ, Continuous g ∧
    (∀ v, g v ∈ Icc 0 Real.pi) ∧ (∀ v ∈ Icc (0 : ℝ) 1, Real.sinc (g v) = v) ∧ (∀ v ≥ 1, g v = 0) := by
  classical
  have hm := sincanti
  have hr : Real.sinc '' Icc 0 Real.pi = Icc 0 1 := by
    rw [Real.continuous_sinc.continuousOn.image_Icc_of_antitoneOn Real.pi_pos.le hm.antitoneOn, sinc_pi, Real.sinc_zero]
  let f : Icc (0 : ℝ) Real.pi → Icc (0 : ℝ) 1 := fun z => ⟨Real.sinc z, hr ▸ mem_image_of_mem _ z.property⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (hm.injOn a.property b.property (congrArg Subtype.val h))
    · intro v
      obtain ⟨a, ha, hav⟩ := (show (v : ℝ) ∈ Real.sinc '' Icc 0 Real.pi from hr.symm ▸ v.property)
      exact ⟨⟨a, ha⟩, Subtype.ext hav⟩
  let e := Equiv.ofBijective f hbij
  let : CompactSpace (Icc (0 : ℝ) Real.pi) := isCompact_iff_compactSpace.mp isCompact_Icc
  have he : Continuous e := (Real.continuous_sinc.comp continuous_subtype_val).subtype_mk _
  let p : ℝ → Icc (0 : ℝ) 1 := fun u => ⟨max 0 (min u 1), le_max_left .., max_le zero_le_one (min_le_right ..)⟩
  have hp : Continuous p := (show Continuous (fun u : ℝ => max 0 (min u 1)) by fun_prop).subtype_mk _
  let g : ℝ → ℝ := fun u => (e.symm (p u) : ℝ)
  have hg (u : ℝ) : Real.sinc (g u) = max 0 (min u 1) := congrArg Subtype.val (e.apply_symm_apply (p u))
  have hmem (u : ℝ) : g u ∈ Icc 0 Real.pi := (e.symm (p u)).property
  refine ⟨g, continuous_subtype_val.comp (he.continuous_symm_of_equiv_compact_to_t2.comp hp), hmem, ?_, ?_⟩
  · intro u hu
    rw [hg, min_eq_left hu.2, max_eq_right hu.1]
  · intro u hu
    apply hm.injOn (hmem u) ⟨le_rfl, Real.pi_pos.le⟩
    rw [hg, min_eq_right hu, max_eq_right zero_le_one, Real.sinc_zero]

lemma inv_deriv {g : ℝ → ℝ} (hgc : Continuous g)
    (hgr : ∀ v, g v ∈ Icc 0 Real.pi) (hgiv : ∀ v ∈ Icc (0 : ℝ) 1, Real.sinc (g v) = v)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : ∃ d < 0, g v ∈ Ioo 0 Real.pi ∧ HasDerivAt g d v := by
  have he := hgiv v ⟨hv.1.le, hv.2.le⟩
  have hmem : g v ∈ Ioo 0 Real.pi := by
    constructor
    · by_contra! h
      have h0 : g v = 0 := le_antisymm h (hgr v).1
      rw [h0, Real.sinc_zero] at he
      exact hv.2.ne he.symm
    · by_contra! h
      have hp : g v = Real.pi := le_antisymm (hgr v).2 h
      rw [hp, sinc_pi] at he
      exact hv.1.ne he
  obtain ⟨d, hd, hds⟩ := angle_deriv hmem
  refine ⟨d⁻¹, inv_lt_zero.mpr hd, hmem, HasDerivAt.of_local_left_inverse hgc.continuousAt hds hd.ne ?_⟩
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu using hgiv u ⟨hu.1.le, hu.2.le⟩

noncomputable def sr (s : ℝ) := dslope Real.sinh 0 s

lemma sr_eq {s : ℝ} (h : s ≠ 0) : sr s = Real.sinh s / s := by
  simp [sr, dslope_of_ne _ h, slope, div_eq_mul_inv, mul_comm]

lemma sr_zero : sr 0 = 1 := by simp [sr]

lemma sr_cont : Continuous sr := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    exact continuousAt_dslope_same.mpr (Real.differentiable_sinh 0)
  · exact (continuousAt_dslope_of_ne hs).mpr Real.continuous_sinh.continuousAt

lemma sr_pos {s : ℝ} (hs : 0 ≤ s) : 0 < sr s := by
  rcases hs.eq_or_lt with (h|h)
  · rw [← h, sr_zero]; norm_num
  · rw [sr_eq h.ne']; exact div_pos (Real.sinh_pos_iff.mpr h) h

lemma sr_deriv {s : ℝ} (hs : 0 < s) : ∃ d > 0, HasDerivAt sr d s := by
  have hm : StrictMonoOn (fun v => Real.cosh v * v - Real.sinh v) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
    intro v hv
    rw [interior_Ici] at hv
    have hd : HasDerivAt (fun u => Real.cosh u * u - Real.sinh u) (Real.sinh v * v) v := by
      simpa [id] using! ((Real.hasDerivAt_cosh v).fun_mul (hasDerivAt_id v)).fun_sub (Real.hasDerivAt_sinh v)
    rw [hd.deriv]
    exact mul_pos (Real.sinh_pos_iff.mpr hv) hv
  refine ⟨(Real.cosh s * s - Real.sinh s) / s^2,
    div_pos (by simpa using hm (mem_Ici.mpr (le_refl (0 : ℝ))) hs.le hs) (sq_pos_of_pos hs), ?_⟩
  have h : HasDerivAt (fun u => Real.sinh u / u) ((Real.cosh s * s - Real.sinh s) / s^2) s := by
    simpa using (Real.hasDerivAt_sinh s).fun_div (hasDerivAt_id s) hs.ne'
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with u hu using sr_eq (ne_of_gt hu)

lemma sr_mono : StrictMonoOn sr (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) sr_cont.continuousOn
  intro s hs
  rw [interior_Ici] at hs
  obtain ⟨d, hd, h⟩ := sr_deriv hs
  rwa [h.deriv]

lemma sr_large {s : ℝ} (hs : 0 < s) : s/2 ≤ sr s := by
  have hm : MonotoneOn (fun v : ℝ => Real.sinh v - v^2/2) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (by fun_prop)
    · fun_prop
    intro v hv
    rw [interior_Ici] at hv
    have hv0 : 0 < v := hv
    have hd : HasDerivAt (fun u : ℝ => Real.sinh u - u^2/2) (Real.cosh v - v) v := by
      have h := (Real.hasDerivAt_sinh v).fun_sub (((hasDerivAt_id v).pow 2).div_const 2)
      have he : Real.cosh v - (2 : ℝ) * id v ^ (2 - 1 : ℕ) * 1 / 2 = Real.cosh v - v := by simp [id]
      simpa [id] using! h.congr_deriv he
    rw [hd.deriv]
    have hcs : Real.sinh v ≤ Real.cosh v := by
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-v)]
    linarith [Real.self_le_sinh_iff.mpr hv0.le]
  rw [sr_eq hs.ne', le_div_iff₀ hs]
  have h := hm (mem_Ici.mpr (le_refl (0 : ℝ))) hs.le hs.le
  simp at h
  nlinarith

noncomputable def ratio (x t a : ℝ) := (x / t) / sr (2*a)

lemma ratio_pos {x t a : ℝ} (hx : 0 < x) (ht : 0 < t) (ha : 0 ≤ a) : 0 < ratio x t a :=
  div_pos (div_pos hx ht) (sr_pos (by positivity))

lemma ratio_cont (x t : ℝ) : ContinuousOn (ratio x t) (Ici 0) := by
  refine continuousOn_const.div (sr_cont.comp (by fun_prop)).continuousOn ?_
  intro a ha
  exact (sr_pos (mul_nonneg zero_le_two ha)).ne'

lemma ratio_deriv {x t : ℝ} (hx : 0 < x) (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    ∃ d < 0, HasDerivAt (ratio x t) d a := by
  obtain ⟨d, hd, h⟩ := sr_deriv (show 0 < 2*a by positivity)
  have hp := sr_pos (show 0 ≤ 2*a by positivity)
  have hh : HasDerivAt (fun u : ℝ => sr (2*u)) (d*2) a := by
    simpa [id, Function.comp_def] using! h.comp a ((hasDerivAt_id a).const_mul 2)
  refine ⟨(x/t) * (-(d*2)/(sr (2*a))^2), mul_neg_of_pos_of_neg (div_pos hx ht) ?_, ?_⟩
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (sq_pos_of_pos hp)
  · simpa [ratio, div_eq_mul_inv] using! (hh.fun_inv hp.ne').const_mul (x/t)

lemma ratio_anti {x t : ℝ} (hx : 0 < x) (ht : 0 < t) : StrictAntiOn (ratio x t) (Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  exact div_lt_div_of_pos_left (div_pos hx ht) (sr_pos (by positivity))
    (sr_mono (mem_Ici.mpr (by positivity : 0 ≤ 2*a)) (mem_Ici.mpr (by positivity : 0 ≤ 2*b)) (by linarith))

lemma ratio_small {x t : ℝ} (hx : 0 < x) (ht : 0 < t) {e : ℝ} (he : 0 < e) :
    ∀ᶠ a in atTop, ratio x t a < e := by
  filter_upwards [eventually_gt_atTop ((x/t)/e)] with a ha
  have ha0 : 0 < a := (div_pos (div_pos hx ht) he).trans ha
  apply (div_lt_iff₀ (sr_pos (show 0 ≤ 2*a by positivity))).mpr
  have hlarge := sr_large (show 0 < 2*a by positivity)
  have hh := (div_lt_iff₀ he).mp ha
  nlinarith [mul_le_mul_of_nonneg_left hlarge he.le]

lemma cutoff {x t : ℝ} (hx : 0 < x) (ht : 0 < t) : ∃ r : ℝ, 0 ≤ r ∧
    (0 < r → ∀ a ∈ Icc 0 r, 1 ≤ ratio x t a) ∧ ∀ a > r, ratio x t a < 1 := by
  have hm := ratio_anti hx ht
  by_cases h : ratio x t 0 ≤ 1
  · refine ⟨0, le_rfl, by simp, fun a ha => ?_⟩
    exact (hm (mem_Ici.mpr (le_refl (0 : ℝ))) ha.le ha).trans_le h
  · obtain ⟨b, hb, hbr⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ratio_small hx ht zero_lt_one)).exists
    have hs : 1 ∈ ratio x t '' Icc 0 b :=
      intermediate_value_Icc' hb.le ((ratio_cont x t).mono Icc_subset_Ici_self) ⟨hbr.le, le_of_not_ge h⟩
    obtain ⟨r, hr, hre⟩ := hs
    refine ⟨r, hr.1, fun _ a ha => ?_, fun a ha => ?_⟩
    · rw [← hre]; exact hm.antitoneOn ha.1 hr.1 ha.2
    · rw [← hre]; exact hm hr.1 (hr.1.trans ha.le) ha

noncomputable def zc (a y : ℝ) : ℂ := (a : ℂ) + (y : ℂ) * I

noncomputable def phase (x t : ℝ) (z : ℂ) : ℂ :=
  -(Complex.cosh z)^2 / (2 * (x : ℂ)) - (z - ((Real.pi / 2 : ℝ) : ℂ) * I)^2 / (2 * (t : ℂ))

noncomputable def kernel (x t : ℝ) (z : ℂ) : ℂ := Complex.exp (phase x t z) * Complex.cosh z

lemma primitive (x t : ℝ) : ∃ F : ℂ → ℂ, ∀ z, HasDerivAt F (kernel x t z) z := by
  have hd : Differentiable ℂ (kernel x t) := by unfold kernel phase; fun_prop
  obtain ⟨F, hF⟩ := hd.isExactOn_univ
  exact ⟨F, fun z => hF z (mem_univ z)⟩

lemma cosh_zc (a y : ℝ) : Complex.cosh (zc a y) = zc (Real.cosh a * Real.cos y) (Real.sinh a * Real.sin y) := by
  rw [zc, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  unfold zc
  push_cast
  rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

lemma zc_re (a y : ℝ) : (zc a y).re = a := by simp [zc, Complex.mul_re]
lemma zc_im (a y : ℝ) : (zc a y).im = y := by simp [zc, Complex.mul_im]

lemma phase_zc (x t a y : ℝ) :
    (phase x t (zc a y)).re =
      -((Real.cosh a * Real.cos y)^2 - (Real.sinh a * Real.sin y)^2) / (2*x) -
        (a^2 - (y - Real.pi/2)^2) / (2*t) ∧
    (phase x t (zc a y)).im =
      -(Real.cosh a * Real.cos y * (Real.sinh a * Real.sin y)) / x - a*(y - Real.pi/2)/t := by
  unfold phase
  rw [show zc a y - ((Real.pi / 2 : ℝ) : ℂ) * I = zc a (y - Real.pi/2) by push_cast [zc]; ring, cosh_zc]
  rw [show (2 * (x : ℂ)) = ((2*x : ℝ) : ℂ) by push_cast; rfl, show (2 * (t : ℂ)) = ((2*t : ℝ) : ℂ) by push_cast; rfl]
  constructor <;> simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.neg_re, Complex.neg_im, pow_two, Complex.mul_re, Complex.mul_im, zc_re, zc_im] <;> ring

lemma kernel_coords (x t a y : ℝ) (hy : (phase x t (zc a y)).im = 0) :
    (kernel x t (zc a y)).re = Real.exp (phase x t (zc a y)).re * (Real.cosh a * Real.cos y) ∧
    (kernel x t (zc a y)).im = Real.exp (phase x t (zc a y)).re * (Real.sinh a * Real.sin y) := by
  simp [kernel, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im, hy, cosh_zc, zc_re, zc_im]

lemma phase_zero {x t a v : ℝ} (hx : 0 < x) (ht : 0 < t) (ha : 0 < a) (hv : 0 < v)
    (hs : Real.sinc v = ratio x t a) : (phase x t (zc a (Real.pi/2-v/2))).im = 0 := by
  rw [Real.sinc_of_ne_zero hv.ne'] at hs
  have h := (div_eq_iff hv.ne').mp hs
  have ha2 : 0 < 2*a := by positivity
  have hsn := (Real.sinh_pos_iff.mpr ha2).ne'
  have hp : Real.sin v * Real.sinh (2*a) * t = v * (2*a) * x := by
    rw [h, ratio, sr_eq ha2.ne']
    field_simp
  have hp' : Real.sin (2*(v/2)) * Real.sinh (2*a) * t = (2*(v/2)) * (2*a) * x := by
    simpa [show 2*(v/2) = v by ring] using hp
  rw [Real.sin_two_mul, Real.sinh_two_mul] at hp'
  rw [(phase_zc x t a _).2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  field_simp
  nlinarith only [hp']

lemma along_deriv {F : ℂ → ℂ} {k : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (k z) z)
    {a d : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f d a) :
    HasDerivAt (fun u : ℝ => (F (zc u (f u))).re) ((k (zc a (f a)) * (1 + (d : ℂ) * I)).re) a := by
  have hzc : HasDerivAt (fun u => zc u (f u)) (1 + (d : ℂ) * I) a := by
    unfold zc
    simpa using! (hasDerivAt_id a).ofReal_comp.fun_add (hf.ofReal_comp.mul_const I)
  have hd := (hF (zc a (f a))).complexToReal_fderiv.comp_hasDerivAt a hzc
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hd

lemma vert_deriv {F : ℂ → ℂ} {k : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (k z) z) (a y : ℝ) :
    HasDerivAt (fun u : ℝ => (F (zc a u)).re) (-(k (zc a y)).im) y := by
  have hzc : HasDerivAt (fun u => zc a u) I y := by
    unfold zc
    simpa using! ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (a : ℂ)
  have hd := (hF (zc a y)).complexToReal_fderiv.comp_hasDerivAt y hzc
  simpa [Function.comp_def, smul_eq_mul, Complex.mul_re] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd

-- Follow the curve where the phase is real, including its horizontal initial segment if needed.
lemma pos_graph {x t : ℝ} (hx : 0 < x) (ht : 0 < t) {F : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (kernel x t z) z) :
    ∃ y : ℝ → ℝ, (∀ᶠ a in atTop, y a ∈ Icc 0 (Real.pi/4)) ∧
      ∃ δ > 0, ∀ᶠ a in atTop, δ ≤ (F (zc a (y a))).re - (F (zc 0 0)).re := by
  obtain ⟨g, hgc, hgr, hgi, hg0⟩ := sincinv
  obtain ⟨r, hr, hr₁, hr₂⟩ := cutoff hx ht
  let y : ℝ → ℝ := fun a => Real.pi/2 - g (ratio x t a)/2
  let P : ℝ → ℝ := fun a => (F (zc a (y a))).re
  have hcF : Continuous F := continuous_iff_continuousAt.mpr (fun z => (hF z).continuousAt)
  have hcy : ContinuousOn y (Ici 0) := continuousOn_const.sub ((hgc.comp_continuousOn (ratio_cont x t)).div_const 2)
  have hcP : ContinuousOn P (Ici 0) := by unfold P zc; fun_prop
  have hmono : StrictMonoOn P (Ici r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (hcP.mono (Ici_subset_Ici.mpr hr))
    intro a ha
    rw [interior_Ici] at ha
    have ha0 : 0 < a := hr.trans_lt ha
    have hratio : ratio x t a ∈ Ioo 0 1 := ⟨ratio_pos hx ht ha0.le, hr₂ a ha⟩
    obtain ⟨d, hd, hangle, hg⟩ := inv_deriv hgc hgr hgi hratio
    obtain ⟨e, he, hratio'⟩ := ratio_deriv hx ht ha0
    have hdy : HasDerivAt y (-(d*e/2)) a := by
      simpa [y, Function.comp_def] using! ((hg.comp a hratio').div_const 2).const_sub (Real.pi/2)
    have hphase := phase_zero hx ht ha0 hangle.1 (hgi _ ⟨hratio.1.le, hratio.2.le⟩)
    change (phase x t (zc a (y a))).im = 0 at hphase
    have hsign : y a ∈ Ioo 0 (Real.pi/2) := ⟨by have := hangle.2; dsimp [y]; linarith, by have := hangle.1; dsimp [y]; linarith⟩
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hsign.1.le (hsign.2.le.trans (by linarith [Real.pi_pos]))
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hsign.1, Real.pi_pos], hsign.2⟩
    have hk := kernel_coords x t a (y a) hphase
    have hsinh := Real.sinh_pos_iff.mpr ha0
    have hcosh : 0 < Real.cosh a := lt_of_lt_of_le zero_lt_one (Real.one_le_cosh a)
    have hdpos : 0 ≤ d*e/2 := div_nonneg (mul_pos_of_neg_of_neg hd he).le (by norm_num)
    dsimp only [P]
    rw [(along_deriv hF hdy).deriv]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, zero_add, add_zero, hk.1, hk.2]
    rw [mul_neg, sub_neg_eq_add]
    positivity
  have hbase : P r = (F (zc 0 0)).re := by
    have hv (u : ℝ) : HasDerivAt (fun b => (F (zc 0 b)).re) 0 u := by
      have hz : (phase x t (zc 0 u)).im = 0 := by simp [(phase_zc x t 0 u).2]
      simpa [(kernel_coords x t 0 u hz).2] using! vert_deriv hF 0 u
    have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y 0)
      (fun u _ => hv u) (continuous_const.intervalIntegrable 0 (y 0))
    have hP0 : P 0 = (F (zc 0 0)).re := sub_eq_zero.mp (by simpa [P] using hzero.symm)
    rcases hr.eq_or_lt with h | h
    · rwa [← h]
    · have hflat (a : ℝ) (ha : a ∈ Icc 0 r) : y a = Real.pi/2 := by
        simp [y, hg0 _ (hr₁ h a ha)]
      have hh (a : ℝ) : HasDerivAt (fun u => (F (zc u (Real.pi/2))).re) 0 a := by
        have hz : (phase x t (zc a (Real.pi/2))).im = 0 := by simp [(phase_zc x t a _).2]
        simpa [(kernel_coords x t a _ hz).1] using! along_deriv hF (hasDerivAt_const a (Real.pi/2))
      have hsame := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
        (fun u _ => hh u) (continuous_const.intervalIntegrable 0 r)
      have hPr : P r = P 0 := by
        apply sub_eq_zero.mp
        simpa [P, hflat r ⟨hr, le_rfl⟩, hflat 0 ⟨le_rfl, hr⟩] using hsame.symm
      exact hPr.trans hP0
  have hr' : r+1 ∈ Ici r := mem_Ici.mpr (by linarith)
  have hlt : P r < P (r+1) := hmono (mem_Ici.mpr (le_refl r)) hr' (by linarith)
  refine ⟨y, ?_, P (r+1) - P r, sub_pos.mpr hlt, ?_⟩
  · have hp : 0 < Real.sinc (Real.pi/2) := by rw [Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]; positivity
    have hple : Real.sinc (Real.pi/2) ≤ 1 := Real.sinc_le_one _
    filter_upwards [eventually_gt_atTop (0 : ℝ), ratio_small hx ht hp] with a ha hsmall
    have hga := hgr (ratio x t a)
    have hlow : Real.pi/2 ≤ g (ratio x t a) := by
      by_contra! h
      have hs := sincanti hga ⟨by positivity, by linarith [Real.pi_pos]⟩ h
      rw [hgi _ ⟨(ratio_pos hx ht ha.le).le, hsmall.le.trans hple⟩] at hs
      exact (not_lt_of_ge hsmall.le) hs
    exact ⟨by have := hga.2; dsimp [y]; linarith, by dsimp [y]; linarith⟩
  · filter_upwards [eventually_ge_atTop (r+1)] with a ha
    rw [← hbase]
    exact sub_le_sub_right (hmono.monotoneOn hr' (mem_Ici.mpr (by linarith)) ha) _

lemma strip_bound {x t a y : ℝ} (hx : 0 < x) (ht : 0 < t) (hy : y ∈ Icc 0 (Real.pi/4)) :
    ‖kernel x t (zc a y)‖ ≤ Real.exp ((Real.pi/2)^2/(2*t) + t) * Real.exp (-a^2/(4*t)) := by
  have hc := cosh_zc a y
  have hsq := Real.cosh_sq_sub_sinh_sq a
  have htrig := Real.sin_sq_add_cos_sq y
  have hle : (Real.sinh a * Real.sin y)^2 ≤ (Real.cosh a * Real.cos y)^2 := by
    have hcos : 0 ≤ Real.cos (2*y) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2]⟩
    rw [Real.cos_two_mul] at hcos
    rw [mul_pow, mul_pow]
    exact mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (sq_nonneg _)
  have hnorm : ‖Complex.cosh (zc a y)‖ ≤ Real.exp |a| := by
    have hn : ‖Complex.cosh (zc a y)‖ ^ 2 ≤ Real.cosh a ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hc, zc_re, zc_im, ← sq, ← sq, mul_pow, mul_pow]
      nlinarith [mul_nonneg (sq_nonneg (Real.sin y)) (show 0 ≤ Real.cosh a ^ 2 - Real.sinh a ^ 2 by linarith)]
    have hn' : ‖Complex.cosh (zc a y)‖ ≤ Real.cosh a := by nlinarith [norm_nonneg (Complex.cosh (zc a y)), Real.one_le_cosh a]
    refine hn'.trans ?_
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -|a| ≤ |a| by linarith [abs_nonneg a])]
  have hy2 : (y - Real.pi/2)^2 ≤ (Real.pi/2)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonpos (by linarith [hy.2, Real.pi_pos]), abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
    linarith [hy.1]
  have hphase : (phase x t (zc a y)).re ≤ ((Real.pi/2)^2-a^2)/(2*t) := by
    rw [(phase_zc x t a y).1]
    have h₁ : -((Real.cosh a * Real.cos y)^2 - (Real.sinh a * Real.sin y)^2)/(2*x) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h₂ := div_le_div_of_nonneg_right (show -(a^2-(y-Real.pi/2)^2) ≤ (Real.pi/2)^2-a^2 by linarith) (show 0 ≤ 2*t by positivity)
    rw [neg_div] at h₂
    linarith
  rw [kernel, norm_mul, Complex.norm_exp, ← Real.exp_add]
  calc
    Real.exp (phase x t (zc a y)).re * ‖Complex.cosh (zc a y)‖ ≤
        Real.exp (phase x t (zc a y)).re * Real.exp |a| := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have haux : |a| ≤ a^2/(4*t)+t := by
        rw [show a^2/(4*t)+t = (a^2+4*t^2)/(4*t) by field_simp, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|a|-2*t), sq_abs a]
      calc
        (phase x t (zc a y)).re + |a| ≤ ((Real.pi/2)^2-a^2)/(2*t) + (a^2/(4*t)+t) := add_le_add hphase haux
        _ = _ := by ring

lemma tail {F k : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (k z) z) (hk : Continuous k)
    {C t : ℝ} (ht : 0 < t) (hbound : ∀ a y : ℝ, y ∈ Icc 0 (Real.pi/4) →
      ‖k (zc a y)‖ ≤ C * Real.exp (-a^2/(4*t)))
    {y : ℝ → ℝ} (hy : ∀ᶠ a in atTop, y a ∈ Icc 0 (Real.pi/4)) :
    Tendsto (fun a => (F (zc a (y a))).re - (F (zc a 0)).re) atTop (𝓝 0) := by
  have hdec : Tendsto (fun a : ℝ => Real.exp (-a^2/(4*t))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have hp : Tendsto (fun a : ℝ => a^2) atTop atTop := tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    have hm := (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr (show 0 < 1/(4*t) by positivity))).mpr hp
    simpa [div_eq_mul_inv, mul_comm, neg_mul] using hm
  have hlim : Tendsto (fun a => (Real.pi/4*C) * Real.exp (-a^2/(4*t))) atTop (𝓝 0) := by
    simpa using hdec.const_mul (Real.pi/4*C)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hy] with a ha
  have hcont : Continuous (fun u : ℝ => -(k (zc a u)).im) := by unfold zc; fun_prop
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => vert_deriv hF a u)
      (hcont.intervalIntegrable 0 (y a))
  rw [← hf]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := y a) (f := fun u => -(k (zc a u)).im) (C := C * Real.exp (-a^2/(4*t)))
  calc
    _ ≤ C * Real.exp (-a^2/(4*t)) * |y a - 0| := hle (fun u hu => by
      rw [uIoc_of_le ha.1] at hu
      simpa using (Complex.abs_im_le_norm (k (zc a u))).trans (hbound a u ⟨hu.1.le, hu.2.trans ha.2⟩))
    _ ≤ (Real.pi/4*C) * Real.exp (-a^2/(4*t)) := by
      simp only [sub_zero, abs_of_nonneg ha.1]
      have hn : 0 ≤ C * Real.exp (-a^2/(4*t)) := (norm_nonneg _).trans (hbound a 0 ⟨le_rfl, by positivity⟩)
      calc
        _ ≤ (C * Real.exp (-a^2/(4*t))) * (Real.pi/4) := mul_le_mul_of_nonneg_left ha.2 hn
        _ = _ := by ring

lemma symm_lim {f : ℝ → ℝ} (hf : Integrable f) (he : Function.Even f)
    (hp : Tendsto (fun a : ℝ => ∫ u in 0..a, f u) atTop (𝓝 (∫ u in Ioi (0 : ℝ), f u))) :
    (∫ u, f u) = 2 * (∫ u in Ioi (0 : ℝ), f u) := by
  have hsym := intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id
  have hsym' : Tendsto (fun a : ℝ => ∫ u in -a..a, f u) atTop (𝓝 (2 * (∫ u in Ioi (0 : ℝ), f u))) := by
    refine (hp.const_mul 2).congr' ?_
    refine Eventually.of_forall (fun a => ?_)
    have hchange := intervalIntegral.integral_comp_neg (a := 0) (b := a) f
    have hfe (u : ℝ) : f (-u) = f u := he u
    simp only [hfe, neg_zero] at hchange
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (a := -a) (b := 0))
      (hf.intervalIntegrable (a := 0) (b := a)), ← hchange, two_mul]
  exact tendsto_nhds_unique hsym hsym'

noncomputable def orig (x t a : ℝ) := Real.exp (-(Real.cosh a)^2/(2*x)) * Real.exp (-a^2/(2*t)) *
  Real.cos (Real.pi*a/(2*t)) * Real.cosh a

lemma axis_eq (x t a : ℝ) : (kernel x t (zc a 0)).re = Real.exp ((Real.pi/2)^2/(2*t)) * orig x t a := by
  have hi : (phase x t (zc a 0)).im = Real.pi*a/(2*t) := by rw [(phase_zc x t a 0).2]; simp; ring
  have hr : (phase x t (zc a 0)).re = (Real.pi/2)^2/(2*t) + (-(Real.cosh a)^2/(2*x)) + (-a^2/(2*t)) := by
    rw [(phase_zc x t a 0).1]; simp; ring
  simp [kernel, Complex.mul_re, Complex.exp_re, cosh_zc, zc_im, zc_re, hi, hr, Real.exp_add, orig]
  ring

lemma result {x t : ℝ} (hx : 0 < x) (ht : 0 < t) : 0 < ∫ u, orig x t u := by
  obtain ⟨F, hF⟩ := primitive x t
  obtain ⟨y, hy, δ, hδ, hpos⟩ := pos_graph hx ht hF
  let f : ℝ → ℝ := fun a => (kernel x t (zc a 0)).re
  have hk : Continuous (kernel x t) := by unfold kernel phase; fun_prop
  have hc : Continuous f := by
    have hz : Continuous (fun a : ℝ => zc a 0) := by unfold zc; fun_prop
    exact Complex.continuous_re.comp (hk.comp hz)
  have hf : Integrable f := by
    have hb : 0 < 1/(4*t) := by positivity
    have hi := (integrable_exp_neg_mul_sq hb).const_mul (Real.exp ((Real.pi/2)^2/(2*t) + t))
    apply hi.mono' hc.aestronglyMeasurable
    apply Eventually.of_forall
    intro a
    change ‖(kernel x t (zc a 0)).re‖ ≤ _
    simpa [div_eq_mul_inv, mul_comm, neg_mul] using
      (Complex.abs_re_le_norm (kernel x t (zc a 0))).trans (strip_bound hx ht ⟨le_rfl, by positivity⟩)
  have hlim : Tendsto (fun a : ℝ => ∫ u in 0..a, f u) atTop (𝓝 (∫ u in Ioi (0 : ℝ), f u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hf.integrableOn tendsto_id
  have hline (a : ℝ) : (∫ u in 0..a, f u) = (F (zc a 0)).re - (F (zc 0 0)).re := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable 0 a)
    intro u hu
    simpa [f] using! along_deriv hF (hasDerivAt_const u (0 : ℝ))
  have hter := tail hF hk ht (fun a b h => strip_bound hx ht h) hy
  have hsum : Tendsto (fun a => (F (zc a (y a))).re - (F (zc 0 0)).re) atTop (𝓝 (∫ u in Ioi (0 : ℝ), f u)) := by
    have hlim' := hlim.congr' (Eventually.of_forall hline)
    have h := (hter.add hlim').congr' (Eventually.of_forall (fun a => show
      (F (zc a (y a))).re - (F (zc a 0)).re + ((F (zc a 0)).re - (F (zc 0 0)).re) =
      (F (zc a (y a))).re - (F (zc 0 0)).re by ring))
    simpa only [zero_add] using h
  have hI := hδ.trans_le (ge_of_tendsto hsum hpos)
  have he : Function.Even f := by
    intro a
    simp only [f, axis_eq, orig, Real.cosh_neg, neg_sq, mul_neg, neg_div, Real.cos_neg]
  have hfull := symm_lim hf he hlim
  have hfactor : (∫ u, f u) = Real.exp ((Real.pi/2)^2/(2*t)) * (∫ u, orig x t u) := by
    simp only [f, axis_eq, integral_const_mul]
  have hp : 0 < (∫ u, f u) := by rw [hfull]; positivity
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hfactor ▸ hp)

end OMA.Mo234913

theorem OMA.solution : type_of% @OMA.S_mo_234913.main := by
  intro x t hx ht
  exact OMA.Mo234913.result hx ht
