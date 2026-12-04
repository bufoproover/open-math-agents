import OMAStatements.S_mo_414554
import Mathlib.Analysis.Complex.SqrtDeriv

open OMA.S_mo_414554 Complex Set Filter
open scoped Topology

namespace Construction
noncomputable def V (z : Plane) : Plane := ((z.1 ^ 2 + 1)^2, (z.1 ^ 2 + 1) * (z.1 * z.2 + (z.1 ^ 2 + 1)))
lemma Vpoly : ∃ P Q : MvPolynomial (Fin 2) ℝ, complexify P Q = V := by
  let X : Fin 2 → MvPolynomial (Fin 2) ℝ := MvPolynomial.X
  refine ⟨(X 0 ^ 2 + 1)^2, (X 0 ^ 2 + 1) * (X 0 * X 1 + (X 0 ^ 2 + 1)), ?_⟩
  funext z
  simp [V, complexify, X, coordinates]
lemma sqr (z : ℂ) : Complex.sqrt z ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2
lemma sqrt_ana {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ Complex.sqrt z :=
  (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane) z hz
lemma sqrt_re (z : ℂ) : 0 ≤ (Complex.sqrt z).re := (Complex.cpow_inv_two_re z).symm ▸ Real.sqrt_nonneg _
lemma sq_slit (z : ℂ) (hz : 0 < z.re) : z ^ 2 ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff, pow_two, Complex.mul_re, Complex.mul_im]
  by_cases hi : z.im = 0
  · left; rw [hi]; nlinarith
  · right; rw [show z.re * z.im + z.im * z.re = 2*z.re*z.im by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hz.ne') hi
lemma sqrt_pick {z : ℂ} (hz : 0 < z.re) : Complex.sqrt (z ^ 2) = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sqr (z ^ 2)) with h | h
  · exact h
  · have hh := sqrt_re (z ^ 2)
    rw [h, Complex.neg_re] at hh
    linarith
lemma sqrt_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < (Complex.sqrt z).re := by
  refine lt_of_le_of_ne (sqrt_re z) ?_
  intro he
  have hh := sqr z
  rw [pow_two] at hh
  rw [← hh, Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, ← he] at hz
  rcases hz with hz | hz
  · nlinarith
  · simp at hz
lemma re_div_pos {h c : ℂ} (hc : c ≠ 0) (hd : ‖h-c‖ < ‖c‖) : 0 < (h/c).re := by
  have he : ‖h/c-1‖ < 1 := by
    rw [show h/c-1 = (h-c)/c by field_simp, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hc)]
    simpa using hd
  have hf := Complex.re_le_norm (-(h/c-1))
  rw [norm_neg, Complex.neg_re, Complex.sub_re, Complex.one_re] at hf
  linarith

noncomputable def H (c x : ℂ) : ℂ := c * Complex.sqrt ((x ^ 2 + 1)/c^2)
noncomputable def B (h : ℂ) : ℂ := I * Complex.sqrt (1-h^2)
noncomputable def A (x h : ℂ) : ℂ := -I * (x+h)
noncomputable def T (h : ℂ → ℂ) (z : Plane) : ℂ := z.2 / h z.1
noncomputable def AA (h : ℂ → ℂ) (z : Plane) : ℂ := A z.1 (h z.1)
noncomputable def psi (c : ℂ) (z : Plane) : Plane := (H c z.1, T (H c) z - log (AA (H c) z))
noncomputable def phi (q : Plane) : Plane := (B q.1, q.1 * (log (A (B q.1) q.1) + q.2))
def CD (c : ℂ) : Set Plane := {z | (z.1 ^ 2 + 1)/c^2 ∈ slitPlane ∧ 0 < z.1.im ∧ AA (H c) z ∈ slitPlane}
def BD : Set ℂ := {h | 1-h^2 ∈ slitPlane ∧ A (B h) h ∈ slitPlane}
lemma ana_fst (z : Plane) : AnalyticAt ℂ (fun w : Plane => w.1) z := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z
lemma ana_snd (z : Plane) : AnalyticAt ℂ (fun w : Plane => w.2) z := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z
lemma H_sq {c : ℂ} (hc : c ≠ 0) (x : ℂ) : H c x ^ 2 = x ^ 2 + 1 := by
  rw [H, mul_pow, sqr]; field_simp
lemma H_ne {c x : ℂ} (hc : c ≠ 0) (hx : x^2+1 ≠ 0) : H c x ≠ 0 := by
  intro h; apply hx; rw [← H_sq hc, h]; simp
lemma B_sq (h : ℂ) : B h ^ 2 = h ^ 2 - 1 := by rw [B, mul_pow, I_sq, sqr]; ring
lemma B_im {h : ℂ} (hh : 1-h^2 ∈ slitPlane) : 0 < (B h).im := by
  simpa [B, Complex.mul_im] using sqrt_pos hh
lemma B_eq {h x : ℂ} (hs : h^2 = x^2+1) (hi : 0 < x.im) : B h = x := by
  have hh : 1-h^2 = (x/I)^2 := by rw [hs, div_pow, I_sq]; ring
  have hi' : 0 < (x/I).re := by simpa [Complex.div_I, Complex.mul_re] using hi
  rw [B, hh, sqrt_pick hi']; field_simp [I_ne_zero]
lemma ana_H {c x : ℂ} (hs : (x ^ 2 + 1)/c^2 ∈ slitPlane) : AnalyticAt ℂ (H c) x := by
  have hg : AnalyticAt ℂ (fun a : ℂ => (a^2+1)/c^2) x := by simp only [div_eq_mul_inv]; fun_prop
  exact analyticAt_const.mul ((sqrt_ana hs).fun_comp (f := fun a : ℂ => (a^2+1)/c^2) hg)
lemma ana_B {h : ℂ} (hs : 1-h^2 ∈ slitPlane) : AnalyticAt ℂ B h := by
  have hg : AnalyticAt ℂ (fun a : ℂ => 1-a^2) h := by fun_prop
  exact analyticAt_const.mul ((sqrt_ana hs).fun_comp (f := fun a : ℂ => 1-a^2) hg)
lemma ana_AA {h : ℂ → ℂ} {z : Plane} (ha : AnalyticAt ℂ h z.1) : AnalyticAt ℂ (AA h) z :=
  analyticAt_const.mul ((ana_fst z).add (ha.fun_comp (ana_fst z)))
lemma ana_T {h : ℂ → ℂ} {z : Plane} (ha : AnalyticAt ℂ h z.1) (hn : h z.1 ≠ 0) : AnalyticAt ℂ (T h) z :=
  (ana_snd z).div (ha.fun_comp (ana_fst z)) hn
lemma BD_near : ∀ᶠ h in 𝓝 (0 : ℂ), h ∈ BD := by
  have ha : (1 - (0 : ℂ)^2) ∈ slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hb : A (B 0) 0 ∈ slitPlane := by simp [B, A, neg_mul, Complex.mem_slitPlane_iff]
  have h1 : ContinuousAt (fun h : ℂ => 1-h^2) 0 := by fun_prop
  have h2 : ContinuousAt (fun h => A (B h) h) 0 := continuousAt_const.mul ((ana_B ha).continuousAt.add continuousAt_id)
  have e1 : ∀ᶠ h : ℂ in 𝓝 0, 1-h^2 ∈ slitPlane := h1 (isOpen_slitPlane.mem_nhds ha)
  have e2 : ∀ᶠ h : ℂ in 𝓝 0, A (B h) h ∈ slitPlane := h2 (isOpen_slitPlane.mem_nhds hb)
  exact e1.and e2
lemma cd_ne {c : ℂ} {z : Plane} (hz : z ∈ CD c) : z.1^2+1 ≠ 0 := by
  intro hh
  have h := hz.1
  rw [hh, zero_div, Complex.mem_slitPlane_iff] at h
  simp at h
lemma ana_psi {c : ℂ} (hc : c ≠ 0) : AnalyticOnNhd ℂ (psi c) (CD c) := by
  intro z hz
  have ha := ana_H hz.1
  have hj := (analyticAt_clog hz.2.2).fun_comp (f := AA (H c)) (ana_AA ha)
  exact (ha.fun_comp (ana_fst z)).prod ((ana_T ha (H_ne hc (cd_ne hz))).sub hj)
lemma ana_phi : AnalyticOnNhd ℂ phi {q | q.1 ∈ BD} := by
  intro z hz
  have hz' : z.1 ∈ BD := hz
  have h1 := (ana_B hz'.1).fun_comp (ana_fst z)
  have hA : AnalyticAt ℂ (fun w : Plane => A (B w.1) w.1) z := analyticAt_const.mul (h1.add (ana_fst z))
  have h2 := (analyticAt_clog hz'.2).fun_comp (f := fun w : Plane => A (B w.1) w.1) hA
  exact h1.prod ((ana_fst z).mul (h2.add (ana_snd z)))
lemma CD_open (c : ℂ) : IsOpen (CD c) := by
  let s : Set Plane := {z | (z.1 ^ 2 + 1)/c^2 ∈ slitPlane}
  have hs : IsOpen s := isOpen_slitPlane.preimage (by fun_prop : Continuous (fun z : Plane => (z.1 ^ 2 + 1)/c^2))
  have hh : ContinuousOn (AA (H c)) s := fun z hz => (ana_AA (ana_H hz)).continuousAt.continuousWithinAt
  have hi : IsOpen {z : Plane | 0 < z.1.im} := isOpen_lt continuous_const (continuous_im.comp continuous_fst)
  convert (hh.isOpen_inter_preimage hs isOpen_slitPlane).inter hi using 1
  ext z
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
  tauto
lemma phi_psi {c : ℂ} (hc : c ≠ 0) {z : Plane} (hz : z ∈ CD c) : phi (psi c z) = z := by
  have hb := B_eq (H_sq hc z.1) hz.2.1
  have hn := H_ne hc (cd_ne hz)
  apply Prod.ext hb
  change H c z.1 * (log (A (B (H c z.1)) (H c z.1)) + (z.2 / H c z.1 - log (A z.1 (H c z.1)))) = z.2
  rw [hb]; field_simp; ring
lemma psi_phi {c : ℂ} (hc : c ≠ 0) {q : Plane} (hd : 0 < (q.1 / c).re) (hb : q.1 ∈ BD) : phi q ∈ CD c ∧ psi c (phi q) = q := by
  have hs : (B q.1 ^ 2 + 1)/c^2 = (q.1/c)^2 := by rw [B_sq, div_pow]; ring
  have hh : H c (B q.1) = q.1 := by rw [H, hs, sqrt_pick hd]; field_simp
  have hn : q.1 ≠ 0 := fun he => (ne_of_gt hd) (by simp [he])
  refine ⟨⟨?_, B_im hb.1, ?_⟩, ?_⟩
  · change (B q.1 ^ 2 + 1) / c ^ 2 ∈ slitPlane
    rw [hs]; exact sq_slit _ hd
  · change A (B q.1) (H c (B q.1)) ∈ slitPlane
    rw [hh]; exact hb.2
  · apply Prod.ext hh
    change q.1 * (log (A (B q.1) q.1) + q.2) / H c (B q.1) - log (A (B q.1) (H c (B q.1))) = q.2
    rw [hh]; field_simp; ring

lemma H_deriv {c : ℂ} (hc : c ≠ 0) {x : ℂ} (ha : AnalyticAt ℂ (H c) x) (hn : H c x ≠ 0) : HasDerivAt (H c) (x / H c x) x := by
  have h1 : (fun a => H c a ^ 2) = (fun a => a ^ 2 + 1) := funext (H_sq hc)
  have hh := ha.differentiableAt.hasDerivAt.pow 2
  rw [show (H c)^2 = (fun a => a ^ 2 + 1) from h1] at hh
  have hi := ((hasDerivAt_id x).pow 2).add_const (1 : ℂ)
  simp only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat, mul_one, id_eq] at hi
  change HasDerivAt (fun a : ℂ => a ^ 2 + 1) (2*x) x at hi
  have he := hh.unique hi
  have he' : deriv (H c) x = x / H c x := by
    apply (eq_div_iff hn).2
    simp only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat] at he
    linear_combination he / 2
  rw [← he']; exact ha.differentiableAt.hasDerivAt
lemma fderiv_line {z v : Plane} {f : Plane → ℂ} {k : ℂ} (hf : DifferentiableAt ℂ f z)
    (hh : HasDerivAt (fun t : ℂ => f (z + t • v)) k 0) : fderiv ℂ f z v = k := by
  have ha := (hasDerivAt_id (0 : ℂ)).smul_const v
  have hb : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by simpa using ha.const_add z
  have hf' : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hb).unique hh
lemma V_lines {z : Plane} :
    HasDerivAt (fun t : ℂ => (z + t • V z).1) (V z).1 0 ∧ HasDerivAt (fun t : ℂ => (z + t • V z).2) (V z).2 0 := by
  constructor
  · change HasDerivAt (fun t : ℂ => z.1 + t * (V z).1) (V z).1 0
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (V z).1).const_add z.1
  · change HasDerivAt (fun t : ℂ => z.2 + t * (V z).2) (V z).2 0
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (V z).2).const_add z.2
lemma V_T {h : ℂ → ℂ} {z : Plane} (hd : HasDerivAt h (z.1 / h z.1) z.1)
    (hn : h z.1 ≠ 0) (hs : h z.1 ^ 2 = z.1 ^ 2 + 1) : HasDerivAt (fun t : ℂ => T h (z+t • V z)) (h z.1 ^ 3) 0 := by
  obtain ⟨ha,hb⟩ := V_lines (z := z)
  have hd' : HasDerivAt h (z.1 / h z.1) (z + (0 : ℂ) • V z).1 := by simpa using hd
  have hh := hb.div (hd'.comp 0 ha) (by simpa using hn)
  simp only [Function.comp_apply, zero_smul, add_zero] at hh
  have he : ((V z).2 * h z.1 - z.2 * (z.1 / h z.1 * (V z).1)) / (h z.1)^2 = h z.1 ^ 3 := by
    simp only [V]; rw [← hs]; field_simp; ring
  rw [he] at hh; exact hh
lemma A_pair {x h : ℂ} (hs : h ^ 2 = x ^ 2 + 1) : A x h * A x (-h) = 1 := by
  unfold A; linear_combination (I ^ 2) * (-hs) - I_sq
lemma A_ne {x h : ℂ} (hs : h ^ 2 = x ^ 2 + 1) : A x h ≠ 0 := by
  intro hh; simpa [hh] using A_pair hs
lemma V_AA {h : ℂ → ℂ} {z : Plane} (hd : HasDerivAt h (z.1 / h z.1) z.1)
    (hn : h z.1 ≠ 0) (hs : h z.1 ^ 2 = z.1 ^ 2 + 1) : HasDerivAt (fun t : ℂ => AA h (z+t • V z)) (AA h z * h z.1 ^ 3) 0 := by
  have ha := (V_lines (z := z)).1
  have hd' : HasDerivAt h (z.1 / h z.1) (z + (0 : ℂ) • V z).1 := by simpa using hd
  have hh := (ha.add (hd'.comp 0 ha)).const_mul (-I)
  have he : -I * ((V z).1 + z.1 / h z.1 * (V z).1) = AA h z * h z.1 ^ 3 := by
    simp only [V, AA, A]; rw [← hs]; field_simp; ring
  rw [he] at hh; exact hh
lemma trans {h : ℂ → ℂ} {z : Plane} (ha : AnalyticAt ℂ h z.1) (hd : HasDerivAt h (z.1 / h z.1) z.1)
    (hn : h z.1 ≠ 0) (hs : h z.1 ^ 2 = z.1 ^ 2 + 1) (hl : AA h z ∈ slitPlane) :
    fderiv ℂ (fun w => T h w - log (AA h w)) z (V z) = 0 := by
  have hj := (analyticAt_clog hl).fun_comp (f := AA h) (ana_AA ha)
  apply fderiv_line ((ana_T ha hn).sub hj).differentiableAt
  have hh : HasDerivAt log (AA h z)⁻¹ (AA h (z + (0 : ℂ) • V z)) := by simpa using (Complex.hasDerivAt_log hl)
  have he := hh.comp 0 (V_AA hd hn hs)
  rw [show (AA h z)⁻¹ * (AA h z * h z.1 ^ 3) = h z.1 ^ 3 by simp [AA, A_ne hs]] at he
  have h := (V_T hd hn hs).sub he
  rwa [sub_self] at h
lemma mkbox {c : ℂ} {r : ℝ} (hc : c ≠ 0) (hr : 0 < r) (hr' : r ≤ ‖c‖) (hbd : Metric.ball c r ⊆ BD) :
    ∃ e : BoxChart, IsFlowBox V e ∧ (e.symm : Plane → Plane) = phi ∧ e.target = (Metric.ball c r).prod (Metric.ball 0 1) := by
  let S := CD c
  let U := (Metric.ball c r).prod (Metric.ball (0 : ℂ) 1)
  have hj (q : Plane) (hq : q ∈ U) : phi q ∈ S ∧ psi c (phi q) = q :=
    psi_phi hc (re_div_pos hc (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hq.1) hr')) (hbd hq.1)
  have ha : AnalyticOnNhd ℂ phi U := fun q hq => ana_phi q (hbd hq.1)
  let e : BoxChart := {
    toFun := psi c
    invFun := phi
    source := S ∩ psi c ⁻¹' U
    target := U
    map_source' := fun _ h => h.2
    map_target' := fun q h => ⟨(hj q h).1, by simpa only [mem_preimage, (hj q h).2]⟩
    left_inv' := fun _ h => phi_psi hc h.1
    right_inv' := fun q h => (hj q h).2
    open_source := (ana_psi hc).continuousOn.isOpen_inter_preimage (CD_open c) (Metric.isOpen_ball.prod Metric.isOpen_ball)
    open_target := Metric.isOpen_ball.prod Metric.isOpen_ball
    continuousOn_toFun := (ana_psi hc).continuousOn.mono inter_subset_left
    continuousOn_invFun := ha.continuousOn }
  refine ⟨e, ⟨(ana_psi hc).mono inter_subset_left, ha, ⟨c,0,r,1,hr,by norm_num,rfl⟩, ?_⟩, rfl,rfl⟩
  intro z hz
  have hz' : z ∈ CD c := hz.1
  have hn := H_ne hc (cd_ne hz')
  have hh := ana_H hz'.1
  refine ⟨fun he => (pow_ne_zero 2 (cd_ne hz')) (congrArg Prod.fst he), ?_⟩
  exact trans hh (H_deriv hc hh hn) hn (H_sq hc z.1) hz'.2.2

lemma g_tangent {W : Plane → Plane} {e : BoxChart} (he : IsFlowBox W e) {q : Plane} (hq : q ∈ e.target) :
    ∃ c : ℂ, W (e.symm q) = c • (fderiv ℂ (fun w => e.symm w) q) (1, 0) := by
  let z := e.symm q
  have hz : z ∈ e.source := e.map_target hq
  have hez : e z = q := e.right_inv hq
  have hA := (he.1 z hz).differentiableAt.hasFDerivAt
  have hB := (he.2.1 q hq).differentiableAt.hasFDerivAt
  rw [← hez] at hB
  have hcomp := hB.comp z hA
  have hloc : (fun w => e.symm (e w)) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    exact e.left_inv hw
  have hid := (hcomp.congr_of_eventuallyEq hloc.symm).unique (hasFDerivAt_id z)
  have hh := congrArg (fun D : Plane →L[ℂ] Plane => D (W z)) hid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hh
  rw [hez] at hh
  have h2 : ((fderiv ℂ (fun w => e w) z) (W z)).2 = 0 := by
    have hj := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp z hA
    have hk := congrArg (fun D : Plane →L[ℂ] ℂ => D (W z)) hj.fderiv
    exact hk.symm.trans (he.2.2.2 z hz).2
  let c := ((fderiv ℂ (fun w => e w) z) (W z)).1
  have hv : (fderiv ℂ (fun w => e w) z) (W z) = c • ((1, 0) : Plane) := by
    apply Prod.ext
    · change c = c * 1; simp
    · change ((fderiv ℂ (fun w => e w) z) (W z)).2 = c * 0
      simpa using h2
  refine ⟨c, ?_⟩
  rw [hv, map_smul] at hh; exact hh.symm
lemma const_plaque {W : Plane → Plane} {e : BoxChart} (he : IsFlowBox W e) {F : Plane → ℂ}
    (hF : ∀ z ∈ e.source, DifferentiableAt ℂ F z ∧ fderiv ℂ F z (W z) = 0) {x y : Plane} (hxy : SamePlaque e x y) : F x = F y := by
  obtain ⟨a,b,r,s,hr,hs,ht⟩ := he.2.2.1
  obtain ⟨hx,hy,hxz⟩ := hxy
  let t := (e x).2
  have hxb : e x ∈ (Metric.ball a r).prod (Metric.ball b s) := by rw [← ht]; exact e.map_source hx
  have hyb : e y ∈ (Metric.ball a r).prod (Metric.ball b s) := by rw [← ht]; exact e.map_source hy
  let f : ℂ → ℂ := fun w => F (e.symm (w,t))
  have hf : ∀ w ∈ Metric.ball a r, HasDerivAt f 0 w := by
    intro w hw
    have hq : (w,t) ∈ e.target := by rw [ht]; exact ⟨hw,hxb.2⟩
    let z := e.symm (w,t)
    have hz : z ∈ e.source := e.map_target hq
    obtain ⟨c,hc⟩ := g_tangent he hq
    have hc' : c ≠ 0 := by intro h0; exact (he.2.2.2 z hz).1 (by simpa [h0] using hc)
    have h1 : HasDerivAt (fun w : ℂ => (w,t)) (1,0) w := by
      have hh := (((hasDerivAt_id w).hasFDerivAt).prodMk ((hasDerivAt_const w t).hasFDerivAt)).hasDerivAt
      simp only [id_eq, ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] at hh
      change HasDerivAt (fun w : ℂ => (w,t)) (1,0) w at hh
      exact hh
    have h2 := (he.2.1 (w,t) hq).differentiableAt.hasFDerivAt.comp_hasDerivAt w h1
    have h3 := (hF z hz).1.hasFDerivAt.comp_hasDerivAt w h2
    have hzero : fderiv ℂ F z ((fderiv ℂ (fun w => e.symm w) (w,t)) (1,0)) = 0 := by
      have hh := (hF z hz).2
      change fderiv ℂ F z (W (e.symm (w,t))) = 0 at hh
      rw [hc, map_smul, smul_eq_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left hc'
    change HasDerivAt f _ w at h3
    rwa [hzero] at h3
  have hh := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
    (fun w hw => (hf w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hf w hw).deriv) hxb.1 hyb.1
  change F (e.symm ((e x).1,t)) = F (e.symm ((e y).1,t)) at hh
  rw [show ((e x).1,t) = e x by rfl, show ((e y).1,t) = e y by exact Prod.ext rfl hxz, e.left_inv hx, e.left_inv hy] at hh
  exact hh

noncomputable def J (x y h : ℂ) := exp (y/h) / A x h + A x h * exp (-(y/h))
noncomputable def G (z : Plane) := J z.1 z.2 (H 1 z.1)
lemma J_neg {x y h : ℂ} (hs : h^2 = x^2+1) : J x y (-h) = J x y h := by
  have he := inv_eq_of_mul_eq_one_right (A_pair hs)
  simp only [J, ← he, div_eq_mul_inv, inv_neg, mul_neg, neg_neg, inv_inv]
  ring
lemma G_eq {z : Plane} {h : ℂ} (hs : h^2 = z.1^2+1) : G z = J z.1 z.2 h := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((H_sq one_ne_zero z.1).trans hs.symm) with he | he
  · simp [G, he]
  · rw [G, he, J_neg hs]
lemma G_inv {z : Plane} (hz : z.1^2+1 ≠ 0) : DifferentiableAt ℂ G z ∧ fderiv ℂ G z (V z) = 0 := by
  let c := H 1 z.1
  have hc : c ≠ 0 := H_ne one_ne_zero hz
  have hd : c^2 = z.1^2+1 := H_sq one_ne_zero z.1
  have hl : (z.1^2+1)/c^2 ∈ slitPlane := by rw [← hd, div_self (pow_ne_zero 2 hc)]; simp [mem_slitPlane_iff]
  let h := H c
  have hs : h z.1^2 = z.1^2+1 := H_sq hc z.1
  have ha : AnalyticAt ℂ h z.1 := ana_H hl
  have hn : h z.1 ≠ 0 := H_ne hc hz
  have hd' := H_deriv hc ha hn
  have hAA : AA h z ≠ 0 := A_ne hs
  let g := fun w : Plane => J w.1 w.2 (h w.1)
  have heq : G = g := funext (fun w => G_eq (H_sq hc w.1))
  rw [heq]
  have ht := ana_T ha hn
  have haa := ana_AA ha
  have h1 : AnalyticAt ℂ (fun w => exp (T h w)) z := by fun_prop
  have h2 : AnalyticAt ℂ (fun w => exp (-(T h w))) z := by fun_prop
  have hg : DifferentiableAt ℂ g z := ((h1.div haa hAA).add (haa.mul h2)).differentiableAt
  refine ⟨hg, fderiv_line hg ?_⟩
  have d1 := (V_T hd' hn hs).cexp
  have d2 := (V_T hd' hn hs).neg.cexp
  have dq := V_AA hd' hn hs
  have he := (d1.div dq (by simpa using hAA)).add (dq.mul d2)
  simp only [zero_smul, add_zero, Pi.neg_apply] at he
  have hf : (exp (T h z) * h z.1^3 * AA h z - exp (T h z) * (AA h z * h z.1^3)) / (AA h z)^2 +
      ((AA h z * h z.1^3) * exp (-T h z) + AA h z * (exp (-T h z) * -(h z.1^3))) = 0 := by ring
  rw [hf] at he; exact he
lemma real_G {z : Plane} (hz : z ∈ realPlane) : (G z).re = 0 := by
  have hx : z.1 = (z.1.re : ℂ) := Complex.ext rfl hz.1
  have hy : z.2 = (z.2.re : ℂ) := Complex.ext rfl hz.2
  let h : ℂ := (Real.sqrt (z.1.re^2+1) : ℝ)
  have hs : h^2 = z.1^2+1 := by
    change (↑(Real.sqrt (z.1.re^2+1)) : ℂ)^2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one, ← hx]
  rw [G_eq hs]
  have he : z.2/h = (z.2.re / Real.sqrt (z.1.re^2+1) : ℝ) := by rw [hy]; simp [h]
  have he' : (z.2/h).im = 0 := by rw [he]; simp
  have hA : (A z.1 h).re = 0 := by simp [A, Complex.mul_re, hz.1,h]
  have hex : (exp (z.2/h)).im = 0 := by simp [Complex.exp_im, he']
  have hex' : (exp (-(z.2/h))).im = 0 := by simp [Complex.exp_im, he']
  simp only [J, Complex.add_re, Complex.div_re, Complex.mul_re, hA, hex, hex']
  simp
lemma G_phi {h : ℂ} (hn : h ≠ 0) : G (phi (h,0)) = 2 := by
  have hs : h^2 = B h ^ 2+1 := by rw [B_sq]; ring
  have he : h^2 = (phi (h,0)).1^2+1 := hs
  rw [G_eq he]
  change J (B h) (h * (log (A (B h) h) + 0)) h = 2
  rw [add_zero, J, mul_div_cancel_left₀ _ hn, exp_neg, exp_log (A_ne hs), div_self (A_ne hs), mul_inv_cancel₀ (A_ne hs)]
  norm_num
lemma no_real {p : Plane} (hp : G p = 2) : Disjoint (leaf V p) realPlane := by
  refine Set.disjoint_left.mpr ?_
  intro z hz hr
  have h : G p = G z := by
    have hz' := hz.2
    clear hz hr
    induction hz' with
    | refl => rfl
    | tail _ hb hi =>
      obtain ⟨e, he, hb⟩ := hb
      refine hi.trans (const_plaque he (fun w hw => G_inv ?_) hb)
      intro hw'
      exact (he.2.2.2 w hw).1 (by simp [V, hw'])
  have hh : (G z).re = (2 : ℂ).re := congrArg Complex.re (h.symm.trans hp)
  rw [real_G hr] at hh
  norm_num at hh

lemma phi_neg {h : ℂ} (hb : h ∈ BD) (t : ℂ) : phi (-h,t) = phi (h,-t) := by
  have hB : B (-h) = B h := by simp [B]
  have hs : h^2 = B h ^ 2+1 := by rw [B_sq]; ring
  have he := inv_eq_of_mul_eq_one_right (A_pair hs)
  have hlog : log (A (B h) (-h)) = -log (A (B h) h) := by rw [← he, Complex.log_inv _ (slitPlane_arg_ne_pi hb.2)]
  apply Prod.ext hB
  change (-h)*(log (A (B (-h)) (-h))+t) = h*(log (A (B h) h)+ -t)
  rw [hB, hlog]; ring
lemma inv_eval {e : BoxChart} (hinv : (e.symm : Plane → Plane) = phi) {q : Plane} (hq : q ∈ e.target) :
    phi q ∈ e.source ∧ e (phi q) = q := by rw [← hinv]; exact ⟨e.map_target hq,e.right_inv hq⟩
lemma norm_small {z : ℂ} (hz : |z.re| ≤ 1/2) (hi : |z.im| ≤ 1/2) : ‖z‖ < 3/4 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by norm_num : 0 < (3:ℝ)/4)]
  rw [abs_le] at hz hi
  nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (by linarith : 0 ≤ z.re+1/2),
    mul_nonneg (sub_nonneg.mpr hi.2) (by linarith : 0 ≤ z.im+1/2)]
lemma cycle : ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ BD ∧ IsComplexLimitCycle V (leaf V (phi ((r : ℂ),0))) ∧
    ∀ᶠ h in 𝓝 (r : ℂ), phi (h,0) ∈ leaf V (phi ((r : ℂ),0)) := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp BD_near
  let r := δ/2
  have hr : 0 < r := by dsimp [r]; positivity
  let c₀ : ℂ := r
  let c₁ : ℂ := (r : ℂ)*I
  let c₂ : ℂ := -(r : ℂ)
  have n₀ : ‖c₀‖ = r := by simp [c₀, abs_of_pos hr]
  have n₁ : ‖c₁‖ = r := by simp [c₁, abs_of_pos hr]
  have n₂ : ‖c₂‖ = r := by simp [c₂, abs_of_pos hr]
  let ρ := 3*r/4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hrρ : ρ ≤ r := by dsimp [ρ]; linarith
  have hball (c : ℂ) (hc : ‖c‖ = r) : Metric.ball c ρ ⊆ BD := by
    intro h hh
    apply hsub
    rw [Metric.mem_ball, dist_zero_right]
    have hdist : ‖h-c‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    have hle := norm_add_le (h-c) c
    rw [sub_add_cancel, hc] at hle
    dsimp [ρ,r] at *
    linarith
  have cn (c : ℂ) (hc : ‖c‖ = r) : c ≠ 0 := by intro he; simp [he] at hc; linarith
  obtain ⟨e₀,he₀,hi₀,ht₀⟩ := mkbox (cn _ n₀) hρ (n₀ ▸ hrρ) (hball _ n₀)
  obtain ⟨e₁,he₁,hi₁,ht₁⟩ := mkbox (cn _ n₁) hρ (n₁ ▸ hrρ) (hball _ n₁)
  obtain ⟨e₂,he₂,hi₂,ht₂⟩ := mkbox (cn _ n₂) hρ (n₂ ▸ hrρ) (hball _ n₂)
  let d₁ : ℂ := (r : ℂ)*((1+I)/2)
  let d₂ : ℂ := (r : ℂ)*((-1+I)/2)
  have bound (a b : ℂ) (hn : ‖a-b‖ < 3/4) : (r : ℂ)*a ∈ Metric.ball ((r : ℂ)*b) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    dsimp [ρ]; nlinarith [mul_lt_mul_of_pos_left hn hr]
  have b₁₀ : d₁ ∈ Metric.ball c₀ ρ := by
    have hh := bound ((1+I)/2) 1 (norm_small (by norm_num [Complex.div_re, Complex.normSq_apply]) (by norm_num [Complex.div_im, Complex.normSq_apply]))
    simpa [d₁,c₀] using hh
  have b₁₁ : d₁ ∈ Metric.ball c₁ ρ := by
    apply bound; apply norm_small <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have b₂₁ : d₂ ∈ Metric.ball c₁ ρ := by
    apply bound; apply norm_small <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have b₂₂ : d₂ ∈ Metric.ball c₂ ρ := by
    have hh := bound ((-1+I)/2) (-1) (norm_small (by norm_num [Complex.div_re, Complex.normSq_apply]) (by norm_num [Complex.div_im, Complex.normSq_apply]))
    simpa [d₂,c₂] using hh
  have b₀ : c₀ ∈ Metric.ball c₀ ρ := Metric.mem_ball_self hρ
  have b₂ : c₂ ∈ Metric.ball c₂ ρ := Metric.mem_ball_self hρ
  have ht (t : ℂ) (hh : t ∈ Metric.ball 0 1) : -t ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have tzero : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self (by norm_num)
  have hE₀ {a t : ℂ} (ha : a ∈ Metric.ball c₀ ρ) (ht : t ∈ Metric.ball 0 1) := inv_eval hi₀ (ht₀.symm ▸ (show (a,t) ∈ (Metric.ball c₀ ρ).prod (Metric.ball 0 1) from ⟨ha,ht⟩))
  have hE₁ {a t : ℂ} (ha : a ∈ Metric.ball c₁ ρ) (ht : t ∈ Metric.ball 0 1) := inv_eval hi₁ (ht₁.symm ▸ (show (a,t) ∈ (Metric.ball c₁ ρ).prod (Metric.ball 0 1) from ⟨ha,ht⟩))
  have hE₂ {a t : ℂ} (ha : a ∈ Metric.ball c₂ ρ) (ht : t ∈ Metric.ball 0 1) := inv_eval hi₂ (ht₂.symm ▸ (show (a,t) ∈ (Metric.ball c₂ ρ).prod (Metric.ball 0 1) from ⟨ha,ht⟩))
  let e := fun n : ℕ => if n = 1 then e₁ else if n = 2 then e₂ else e₀
  let p := fun n : ℕ => phi (if n = 1 then d₁ else if n = 2 then d₂ else c₀, 0)
  have hbd := hball _ n₀ b₀
  have hpn : phi (c₂,0) = phi (c₀,0) := by simpa [c₂,c₀] using phi_neg hbd 0
  have p₀₁ : SamePlaque e₀ (phi (c₀,0)) (phi (d₁,0)) := ⟨(hE₀ b₀ tzero).1, (hE₀ b₁₀ tzero).1, by rw [(hE₀ b₀ tzero).2,(hE₀ b₁₀ tzero).2]⟩
  refine ⟨r, hr, hbd, ⟨3,e,p,by decide,by rfl,by rfl,?_,rfl,?_⟩,?_⟩
  · intro i hi
    have hh : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hh with rfl | rfl | rfl
    · simpa [e,p] using And.intro he₀ p₀₁
    · refine ⟨he₁,(hE₁ b₁₁ tzero).1, (hE₁ b₂₁ tzero).1, ?_⟩
      change (e₁ (phi (d₁,0))).2 = (e₁ (phi (d₂,0))).2
      rw [(hE₁ b₁₁ tzero).2,(hE₁ b₂₁ tzero).2]
    · change IsFlowBox V e₂ ∧ SamePlaque e₂ (phi (d₂,0)) (phi (c₀,0))
      rw [← hpn]
      exact ⟨he₂,(hE₂ b₂₂ tzero).1,(hE₂ b₂ tzero).1,by rw [(hE₂ b₂₂ tzero).2,(hE₂ b₂ tzero).2]⟩
  · change ¬ returnMap e p 3 =ᶠ[𝓝 ((e₀ (phi (c₀,0))).2)] id
    rw [(hE₀ b₀ tzero).2]
    intro heq
    have hret : ∀ t ∈ Metric.ball (0 : ℂ) 1, returnMap e p 3 t = -t := by
      intro t htb
      change (e₀ (e₂.symm ((e₂ (phi (c₀,0))).1,
        (e₂ (e₁.symm ((e₁ (phi (d₂,0))).1, (e₁ (e₀.symm ((e₀ (phi (d₁,0))).1,t))).2))).2))).2 = -t
      rw [(hE₀ b₁₀ tzero).2, hi₀, (hE₁ b₁₁ htb).2, (hE₁ b₂₁ tzero).2, hi₁, (hE₂ b₂₂ htb).2]
      rw [← hpn, (hE₂ b₂ tzero).2, hi₂]
      change (e₀ (phi (-c₀,t))).2 = -t
      rw [phi_neg hbd t, (hE₀ b₀ (ht t htb)).2]
    have hf : ∀ᶠ t : ℂ in 𝓝 0, t = 0 := by
      filter_upwards [heq, Metric.ball_mem_nhds (0 : ℂ) (by norm_num : 0 < (1:ℝ))] with t h ht'
      have hh := (hret t ht').symm.trans h
      change -t = t at hh
      linear_combination -hh / 2
    obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp hf
    have hw : ((ε/2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by simp [Metric.mem_ball, dist_zero_right, abs_of_pos hε, half_lt_self hε]
    have hz : ((ε/2 : ℝ) : ℂ) = 0 := hh hw
    exact (ne_of_gt (half_pos hε)) (by exact_mod_cast hz)
  · filter_upwards [Metric.ball_mem_nhds c₀ hρ] with h hh
    have hh' : SamePlaque e₀ (phi (c₀,0)) (phi (h,0)) := ⟨(hE₀ b₀ tzero).1, (hE₀ hh tzero).1, by rw [(hE₀ b₀ tzero).2,(hE₀ hh tzero).2]⟩
    exact ⟨(he₀.2.2.2 _ hh'.2.1).1, Relation.ReflTransGen.single ⟨e₀,he₀,hh'⟩⟩

noncomputable def Xx (u : ℂ) := I * (exp u + exp (-u)) / 2
noncomputable def Dd (u : ℂ) := I * (exp u - exp (-u)) / 2
noncomputable def par (u : ℂ) : Plane := (Xx u, Dd u * u)
lemma XD_at {x h u : ℂ} (hs : h^2 = x^2+1) (he : exp u = A x h) : Xx u = x ∧ Dd u = h := by
  have hh : exp (-u) = A x (-h) := by rw [exp_neg, he]; exact inv_eq_of_mul_eq_one_right (A_pair hs)
  unfold Xx Dd
  rw [he, hh, A, A]
  constructor
  · linear_combination -x * I_sq
  · linear_combination -h * I_sq
lemma XD_sq (u : ℂ) : Dd u^2 = Xx u^2+1 := by
  unfold Dd Xx
  rw [exp_neg]
  have hh : Complex.I ^ 2 * (exp u * (exp u)⁻¹) = Complex.I ^ 2 := by rw [mul_inv_cancel₀ (exp_ne_zero u), mul_one]
  linear_combination -hh - I_sq
lemma XD_A (u : ℂ) : A (Xx u) (Dd u) = exp u := by
  unfold A Xx Dd; linear_combination -(exp u) * I_sq
lemma ana_X (u : ℂ) : AnalyticAt ℂ Xx u := by unfold Xx; fun_prop
lemma ana_D (u : ℂ) : AnalyticAt ℂ Dd u := by unfold Dd; fun_prop
lemma eval_ana {f g : ℂ → ℂ} (P : MvPolynomial (Fin 2) ℂ) {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun t => MvPolynomial.eval (coordinates (f t,g t)) P) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const (v := a) (x := z))
  | add p q hp hq =>
    simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    fin_cases i
    · exact hp.mul hf
    · exact hp.mul hg
lemma poly_line (P : MvPolynomial (Fin 2) ℂ) (a : ℂ) (s : Bool) (g : ℕ → ℂ)
    (hg : Function.Injective g) (hv : ∀ n, MvPolynomial.eval (coordinates (if s then (a,g n) else (g n,a))) P = 0) :
    ∀ b : ℂ, MvPolynomial.eval (coordinates (if s then (a,b) else (b,a))) P = 0 := by
  let v : Fin 2 → Polynomial ℂ := fun i => if (i = 0) = (s = true) then Polynomial.C a else Polynomial.X
  let p := MvPolynomial.eval₂ Polynomial.C v P
  have he (b : ℂ) : p.eval b = MvPolynomial.eval (coordinates (if s then (a,b) else (b,a))) P := by
    rw [MvPolynomial.polynomial_eval_eval₂]
    have hr : (Polynomial.evalRingHom b).comp Polynomial.C = RingHom.id ℂ := by ext x; simp
    rw [hr]
    congr 1
    funext i
    fin_cases i <;> cases s <;> simp [v, coordinates]
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective hg).mono (by
    rintro _ ⟨n, rfl⟩
    change p.eval (g n) = 0
    rw [he]; exact hv n))
  intro b; rw [← he, hp, Polynomial.eval_zero]
lemma par_infinite (P : MvPolynomial (Fin 2) ℂ) (hf : ∀ u : ℂ, MvPolynomial.eval (coordinates (par u)) P = 0) : P = 0 := by
  have ha (a : ℂ) (ha : a^2+1 ≠ 0) (b : ℂ) : MvPolynomial.eval (coordinates (a,b)) P = 0 := by
    let h := H 1 a
    have hs : h^2 = a^2+1 := H_sq one_ne_zero a
    have hn : h ≠ 0 := H_ne one_ne_zero ha
    let u := log (A a h)
    let k : ℂ := 2 * (Real.pi : ℂ) * I
    let g : ℕ → ℂ := fun n => h*(u+n*k)
    apply poly_line P a true g _ _ b
    · intro n m he
      have hh' : (n : ℂ)*k = m*k := add_left_cancel (mul_left_cancel₀ hn he)
      exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero hh'
    · intro n
      have hk := (Complex.exp_periodic.nsmul n) 0
      rw [zero_add, exp_zero] at hk
      have hp : exp (u+n*k) = exp u := by rw [exp_add, show (n:ℂ)*k = n • k by simp [nsmul_eq_mul], hk, mul_one]
      have hp' := XD_at hs (hp.trans (exp_log (A_ne hs)))
      change MvPolynomial.eval (coordinates (a,g n)) P = 0
      simpa only [par, hp'.1, hp'.2, g] using hf (u+n*k)
  apply MvPolynomial.funext
  intro v
  let a := v 0
  let b := v 1
  have he : v = coordinates (a,b) := by funext i; fin_cases i <;> simp [coordinates,a,b]
  rw [he, map_zero]
  apply poly_line P b false (fun n => (n : ℂ)) (by exact_mod_cast Nat.cast_injective) _ a
  intro n
  exact ha n (by exact_mod_cast (show n^2+1 ≠ 0 by omega)) b
lemma nonalg {r : ℂ} (hb : r ∈ BD) (hl : ∀ᶠ h in 𝓝 r, phi (h,0) ∈ leaf V (phi (r,0)))
    (P : MvPolynomial (Fin 2) ℂ) (hp : P ≠ 0) : ∃ z ∈ leaf V (phi (r,0)), MvPolynomial.eval (coordinates z) P ≠ 0 := by
  by_contra! he
  apply hp
  let u := log (A (B r) r)
  have hs : r^2 = B r ^ 2+1 := by rw [B_sq]; ring
  have hu := XD_at hs (exp_log (A_ne hs))
  have huD : Dd u = r := hu.2
  have huX : Xx u = B r := hu.1
  have h1 : ∀ᶠ a in 𝓝 u, phi (Dd a,0) ∈ leaf V (phi (r,0)) := by
    have ht := (ana_D u).continuousAt
    rw [ContinuousAt, huD] at ht
    exact ht hl
  have h2 : ∀ᶠ a in 𝓝 u, 0 < (Xx a).im := by
    have hc := continuous_im.continuousAt.comp (ana_X u).continuousAt
    apply hc (Ioi_mem_nhds _)
    change 0 < (Xx u).im
    rw [huX]; exact B_im hb.1
  have h3 : ∀ᶠ a in 𝓝 u, -Real.pi < a.im ∧ a.im < Real.pi := by
    apply continuous_im.continuousAt (Ioo_mem_nhds (neg_pi_lt_log_im _) _)
    exact lt_of_le_of_ne (log_im_le_pi _) (by rw [log_im]; exact slitPlane_arg_ne_pi hb.2)
  have he' : (fun t => MvPolynomial.eval (coordinates (par t)) P) =ᶠ[𝓝 u] (0 : ℂ → ℂ) := by
    filter_upwards [h1,h2,h3] with a ha hb' hc
    have hB := B_eq (XD_sq a) hb'
    have hk : phi (Dd a,0) = par a := by
      unfold phi par
      simp only [hB, XD_A, add_zero, Complex.log_exp hc.1 hc.2.le]
    rw [hk] at ha
    exact he _ ha
  have hann : AnalyticOnNhd ℂ (fun t => MvPolynomial.eval (coordinates (par t)) P) univ :=
    fun t _ => eval_ana P (ana_X t) ((ana_D t).mul analyticAt_id)
  exact par_infinite P (fun t => hann.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ u) he' (mem_univ t))
end Construction

open Construction

theorem OMA.solution : type_of% @OMA.S_mo_414554.main := by
  obtain ⟨P,Q,hP⟩ := Vpoly
  obtain ⟨r,hr,hb,hc,hl⟩ := cycle
  let p := phi ((r : ℂ),0)
  refine ⟨P,Q,leaf V p, ?_,no_real (G_phi (by exact_mod_cast hr.ne')), nonalg hb hl⟩
  rwa [hP]
