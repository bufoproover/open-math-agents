import OMAStatements.S_mo_197844

namespace OMA.S_mo_197844
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

abbrev E := Euc 2
noncomputable abbrev cx : E →L[ℝ] ℝ := EuclideanSpace.proj 0
noncomputable abbrev cy : E →L[ℝ] ℝ := EuclideanSpace.proj 1
noncomputable abbrev unitVec (i : Fin 2) : E := EuclideanSpace.single i 1
noncomputable abbrev ex : E := unitVec 0
noncomputable abbrev ey : E := unitVec 1
abbrev D : Set (Euc 1) := Metric.ball 0 1
abbrev A : D → ℝ := fun _ => 3
abbrev W : Set E := subgraph D A
abbrev H : Set E := halfSpace 1
abbrev U : Set E := W ∩ H
abbrev S : Set E := H \ W
abbrev Smooth (f : E → ℝ) := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f
abbrev Tests := TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤
noncomputable def fd (w : E) (f : E → ℝ) (z : E) := fderiv ℝ f z w

lemma win (z : E) : z ∈ W ↔ |cx z| < 1 ∧ 0 ≤ cy z ∧ cy z < 3 := by
  have hh : ‖horizontal (k := 1) z‖ = |cx z| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [horizontal, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  constructor
  · rintro ⟨hx, h0, h1⟩
    exact ⟨by simpa only [Metric.mem_ball, dist_zero_right, hh] using hx, h0, h1⟩
  · rintro ⟨hx, h0, h1⟩
    exact ⟨by simpa only [Metric.mem_ball, dist_zero_right, hh] using hx, h0, h1⟩

lemma hin (z : E) : z ∈ H ↔ 0 < cy z := Iff.rfl

lemma uin (z : E) : z ∈ U ↔ |cx z| < 1 ∧ 0 < cy z ∧ cy z < 3 := by
  rw [Set.mem_inter_iff, win, hin]
  constructor
  · rintro ⟨⟨ha, _, hb⟩, hc⟩
    exact ⟨ha, hc, hb⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨⟨ha, hb.le, hc⟩, hb⟩

lemma uopen : IsOpen U := by
  rw [show U = {z : E | |cx z| < 1} ∩ ({z : E | 0 < cy z} ∩ {z : E | cy z < 3}) from Set.ext uin]
  exact (isOpen_lt cx.continuous.abs continuous_const).inter
    ((isOpen_lt continuous_const cy.continuous).inter (isOpen_lt cy.continuous continuous_const))

lemma wmeas : MeasurableSet W := by
  rw [show W = {z : E | |cx z| < 1} ∩ ({z : E | 0 ≤ cy z} ∩ {z : E | cy z < 3}) from Set.ext win]
  exact (measurableSet_lt cx.continuous.abs.measurable measurable_const).inter
    ((measurableSet_le measurable_const cy.continuous.measurable).inter
      (measurableSet_lt cy.continuous.measurable measurable_const))

lemma xy_sq (z : E) : ‖z‖ ^ 2 = (cx z) ^ 2 + (cy z) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

lemma wbounded : Bornology.IsBounded W := by
  apply (Metric.isBounded_closedBall (x := (0 : E)) (r := 4)).subset
  intro z hz
  obtain ⟨hx, hy, hz⟩ := (win z).1 hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have ha : (cx z)^2 ≤ 1^2 := sq_le_sq' (abs_lt.mp hx).1.le (abs_lt.mp hx).2.le
  have hb : (cy z)^2 ≤ 3^2 := sq_le_sq' (by linarith) hz.le
  nlinarith [norm_nonneg z, xy_sq z]

@[simp] lemma cx_ex : cx ex = 1 := by simp [cx, ex, unitVec]
@[simp] lemma cy_ex : cy ex = 0 := by simp [cy, ex, unitVec]
@[simp] lemma cy_ey : cy ey = 1 := by simp [cy, ey, unitVec]
@[simp] lemma cx_ey : cx ey = 0 := by simp [cx, ey, unitVec]

lemma gradcoord (f : E → ℝ) (z : E) (i : Fin 2) :
    (gradient f z).ofLp i = fd (unitVec i) f z := by
  have h := (inner_gradient_left (𝕜 := ℝ) (f := f) (x := z) (y := unitVec i))
  simp only [unitVec, EuclideanSpace.inner_single_right, one_mul] at h
  exact h

lemma fd_sup {f : E → ℝ} (w : E) : tsupport (fd w f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro z hz
  apply tsupport_fderiv_subset ℝ
  apply subset_closure
  exact fun h => hz (by simp [fd, h])

lemma fd_cs {f : E → ℝ} (hc : HasCompactSupport f) (w : E) : HasCompactSupport (fd w f) :=
  hc.of_isClosed_subset isClosed_closure (fd_sup w)

lemma fd_smooth {f : E → ℝ} (hs : Smooth f) (w : E) : Smooth (fd w f) :=
  (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (hs.fderiv_right (by simp))

lemma fd_comm {f : E → ℝ} (hs : Smooth f) (w w' z : E) :
    fd w (fd w' f) z = fd w' (fd w f) z := by
  have ht : (1 : WithTop ℕ∞) + 1 ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
    change ((↑(1 : ℕ∞) : WithTop ℕ∞) + ↑(1 : ℕ∞)) ≤ _
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z := ((hs.fderiv_right ht).differentiable one_ne_zero) z
  have h (v : E) : HasFDerivAt (fd v f)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd.hasFDerivAt
  unfold fd at *
  rw [(h w').fderiv, (h w).fderiv]
  exact hs.contDiffAt.isSymmSndFDerivAt (by simpa [one_add_one_eq_two] using ht) w w'

noncomputable def bx : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
noncomputable def byy : ContDiffBump (2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
noncomputable def boxTest (z : E) : ℝ := (bx (cx z) * cx z) * byy (cy z)

lemma box_smooth : Smooth boxTest :=
  ((bx.contDiff.comp cx.contDiff).mul cx.contDiff).mul (byy.contDiff.comp cy.contDiff)

lemma box_support : tsupport boxTest ⊆ {z : E | |cx z| ≤ 2} ∩ {z : E | |cy z - 2| ≤ 1} := by
  apply closure_minimal _ ((isClosed_le cx.continuous.abs continuous_const).inter
    (isClosed_le (cy.continuous.sub continuous_const).abs continuous_const))
  intro z hz
  have h1 : cx z ∈ Function.support bx := by
    change bx (cx z) ≠ 0
    intro hh
    exact hz (by unfold boxTest; rw [hh, zero_mul, zero_mul])
  have h2 : cy z ∈ Function.support byy := by
    change byy (cy z) ≠ 0
    intro hh
    exact hz (by unfold boxTest; rw [hh, mul_zero])
  rw [bx.support_eq, Metric.mem_ball, Real.dist_eq] at h1
  rw [byy.support_eq, Metric.mem_ball, Real.dist_eq] at h2
  exact ⟨by simpa [bx] using h1.le, by simpa [byy] using h2.le⟩

lemma box_H : tsupport boxTest ⊆ H := by
  intro z hz
  have hh : |cy z - 2| ≤ 1 := (box_support hz).2
  exact (hin z).2 (by linarith [(abs_le.mp hh).1])

lemma box_compact : HasCompactSupport boxTest := by
  apply (isCompact_closedBall (0 : E) 4).of_isClosed_subset isClosed_closure
  intro z hz
  obtain ⟨hx, hy⟩ := box_support hz
  change |cx z| ≤ 2 at hx
  change |cy z - 2| ≤ 1 at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have ha := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have hb : (cy z)^2 ≤ 3^2 := sq_le_sq' (by linarith [(abs_le.mp hy).1]) (by linarith [(abs_le.mp hy).2])
  nlinarith [norm_nonneg z, xy_sq z]

lemma box_dx {z : E} (hz : z ∈ U) : fd ex boxTest z = byy (cy z) := by
  have ho : IsOpen {w : E | |cx w| < 1} := isOpen_lt cx.continuous.abs continuous_const
  have he : boxTest =ᶠ[𝓝 z] fun w => cx w * byy (cy w) := by
    filter_upwards [ho.mem_nhds ((uin z).1 hz).1] with w hw
    change |cx w| < 1 at hw
    have heq : bx (cx w) = 1 := bx.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, bx] using hw.le)
    unfold boxTest
    rw [heq, one_mul]
  unfold fd
  rw [he.fderiv_eq]
  have hb := (byy.contDiff.differentiable (by simp : ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) ≠ 0) (cy z)).hasFDerivAt
  have hh := cx.hasFDerivAt.mul (hb.comp z cy.hasFDerivAt)
  change fderiv ℝ (⇑cx * (⇑byy ∘ ⇑cy)) z ex = _
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    cx_ex, cy_ex, map_zero, smul_eq_mul, mul_zero, mul_one, zero_add, Function.comp_apply]

lemma box_pos : 0 < ∫ z in U, fd ex boxTest z := by
  have hc := (fd_smooth box_smooth ex).continuous
  have hi := hc.integrable_of_hasCompactSupport (fd_cs box_compact ex) (μ := (volume : Measure E))
  have hnn : 0 ≤ᵐ[volume.restrict U] fd ex boxTest :=
    (ae_restrict_iff' uopen.measurableSet).2 (Eventually.of_forall fun z hz => by
      change 0 ≤ fd ex boxTest z
      rw [box_dx hz]
      exact byy.nonneg)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnn hi.integrableOn).2
  let V := {z : E | 0 < fd ex boxTest z} ∩ U
  have ho : IsOpen V := (isOpen_lt continuous_const hc).inter uopen
  have hU : (2 : ℝ) • ey ∈ U := (uin _).2 (by norm_num [map_smul])
  have hn : V.Nonempty := by
    refine ⟨(2 : ℝ) • ey, ?_, hU⟩
    change 0 < fd ex boxTest ((2 : ℝ) • ey)
    rw [box_dx hU, map_smul, cy_ey, smul_eq_mul, mul_one, byy.one_of_mem_closedBall]
    · norm_num
    · simp [Metric.mem_closedBall, byy]
  exact (ho.measure_pos volume hn).trans_le (measure_mono (fun z hz => ⟨ne_of_gt hz.1, hz.2⟩))

lemma classical_ibp {φ : E → ℝ} (hs : Smooth φ) (hc : HasCompactSupport φ) (w : E) :
    (∫ z, cy z * fd w φ z) = -(∫ z, cy w * φ z) := by
  have hf : ∀ z : E, fderiv ℝ (⇑cy) z = cy := fun _ => cy.hasFDerivAt.fderiv
  have ha : Integrable (fun z : E => fderiv ℝ (⇑cy) z w * φ z) volume := by
    simp only [hf]
    exact (hs.continuous.integrable_of_hasCompactSupport hc).const_mul _
  have hb : Integrable (fun z : E => cy z * fd w φ z) volume :=
    (cy.continuous.mul (fd_smooth hs w).continuous).integrable_of_hasCompactSupport (fd_cs hc w).mul_left
  have hh : Integrable (fun z : E => cy z * φ z) volume :=
    (cy.continuous.mul hs.continuous).integrable_of_hasCompactSupport hc.mul_left
  simpa only [smul_eq_mul, hf, fd] using
    (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ha hb hh
      (fun _ _ => cy.differentiableAt) (fun z _ => hs.differentiable (by simp) z))

lemma cutIntegral {μ : Measure E} {B : Set E} {φ : E → ℝ} (hB : tsupport φ ⊆ B) (a : E → ℝ) :
    (∫ z in B, a z * φ z ∂μ) = ∫ z, a z * φ z ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hB h)), mul_zero]

lemma weak_ibp {v : E → ℝ} {g : E → E} {B : Set E}
    (hv : zeroSobolevWithGradient B 2 v g) {φ : E → ℝ}
    (hs : Smooth φ) (hc : HasCompactSupport φ) (hB : tsupport φ ⊆ B) (i : Fin 2) :
    (∫ z in B, v z * fd (unitVec i) φ z ∂volume) = -(∫ z in B, (g z).ofLp i * φ z ∂volume) := by
  let t : Tests := ⟨φ, hs, hc, fun _ _ => trivial⟩
  have hh := hv.2.2.1 t hB i
  simp only [gradcoord] at hh
  exact hh

lemma grad_inside {v : E → ℝ} {g : E → E} {B C : Set E}
    (hv : zeroSobolevWithGradient B 2 v g) (ho : IsOpen C) (hCB : C ⊆ B)
    (ha : v =ᵐ[volume.restrict C] ⇑cy) (i : Fin 2) :
    ∀ᵐ z ∂(volume.restrict C), (g z).ofLp i = cy (unitVec i) := by
  let μ : Measure E := volume.restrict B
  have hl : MemLp (fun z => (g z).ofLp i) 2 μ := by
    apply MemLp.eval_piLp
    simpa using hv.2.1
  have hi : LocallyIntegrable (fun z => (g z).ofLp i - cy (unitVec i)) μ :=
    (hl.locallyIntegrable (by norm_num)).sub continuous_const.locallyIntegrable
  have he' : ∀ᵐ z ∂μ, z ∈ C → (g z).ofLp i - cy (unitVec i) = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.locallyIntegrableOn C)
    intro φ hs hc ht
    have hfd := (fd_sup (f := φ) (unitVec i)).trans ht
    have h1 := weak_ibp hv hs hc (ht.trans hCB) i
    have cut (a : E → ℝ) {ψ : E → ℝ} (hψ : tsupport ψ ⊆ C) :
        (∫ z in C, a z * ψ z ∂μ) = ∫ z, a z * ψ z ∂μ := cutIntegral hψ a
    change (∫ z, v z * fd (unitVec i) φ z ∂μ) = -(∫ z, (g z).ofLp i * φ z ∂μ) at h1
    rw [← cut v hfd] at h1
    have hμ : μ.restrict C = volume.restrict C := by
      rw [Measure.restrict_restrict ho.measurableSet, inter_eq_left.mpr hCB]
    rw [hμ] at h1
    have eqv : (∫ z in C, v z * fd (unitVec i) φ z) = ∫ z in C, cy z * fd (unitVec i) φ z :=
      integral_congr_ae (ha.mono fun z hz => congrArg (fun a => a * fd (unitVec i) φ z) hz)
    rw [eqv, cutIntegral hfd, classical_ibp hs hc, ← cutIntegral (ht.trans hCB)] at h1
    change -(∫ z, cy (unitVec i) * φ z ∂μ) = -(∫ z, (g z).ofLp i * φ z ∂μ) at h1
    have hp : MemLp φ 2 μ := hs.continuous.memLp_of_hasCompactSupport hc
    have hm : Integrable (fun z => (g z).ofLp i * φ z) μ := hl.integrable_mul hp
    have hn : Integrable (fun z => cy (unitVec i) * φ z) μ := (hs.continuous.integrable_of_hasCompactSupport hc).const_mul _
    simp only [smul_eq_mul, mul_comm (φ _), sub_mul]
    rw [integral_sub hm hn]
    linarith
  have hr := (ae_restrict_iff' ho.measurableSet).2 he'
  rw [Measure.restrict_restrict ho.measurableSet, inter_eq_left.mpr hCB] at hr
  exact hr.mono fun _ h => sub_eq_zero.mp h

lemma integrable_pair {g : E → E} {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (hg : MemLp g 2 μ) (i : Fin 2) {φ : E → ℝ} (hs : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun z => (g z).ofLp i * φ z) μ :=
  (hg.eval_piLp i).integrable_mul (hs.memLp_of_hasCompactSupport hc : MemLp φ 2 μ)

lemma small_pair {g : E → E} {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (hg : MemLp g 2 μ) (i : Fin 2) {φ : E → ℝ} (hs : Continuous φ) (hc : HasCompactSupport φ)
    {s : ℝ} (hsp : 0 < s) :
    2*s * |∫ z, (g z).ofLp i * φ z ∂μ| ≤
      (∫ z, ‖g z‖ ^ 2 ∂μ) + s^2 * (∫ z, φ z ^ 2 ∂μ) := by
  have hg2 : Integrable (fun z => ‖g z‖ ^ 2) μ :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using hg) (by decide)
  have hφ2 : Integrable (fun z => φ z ^ 2) μ :=
    (hs.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using hc.mul_left (f := φ))
  have hp := integrable_pair hg i hs hc
  calc
    _ ≤ 2*s * (∫ z, |(g z).ofLp i * φ z| ∂μ) := mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
    _ = ∫ z, (2*s) * |(g z).ofLp i * φ z| ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ z, ‖g z‖ ^ 2 + s^2 * (φ z)^2 ∂μ := by
      apply integral_mono (hp.abs.const_mul _) (hg2.add (hφ2.const_mul _))
      intro z
      change 2*s * |(g z).ofLp i * φ z| ≤ ‖g z‖ ^ 2 + s^2 * (φ z)^2
      rw [abs_mul]
      have hbound : |(g z).ofLp i| ≤ ‖g z‖ := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (g z) i)
      have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound (abs_nonneg (φ z))) (by positivity : 0 ≤ 2*s)
      have hh : (s * |φ z|)^2 = s^2 * (φ z)^2 := by rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (‖g z‖ - s * |φ z|)]
    _ = _ := by rw [integral_add hg2 (hφ2.const_mul _), integral_const_mul]

lemma curl_constraint {v : E → ℝ} {g : E → E}
    (hv : zeroSobolevWithGradient H 2 v g) (ha : v =ᵐ[volume.restrict U] ⇑cy) :
    (∫ z in U, fd ex boxTest z) =
      (∫ z in S, (g z).ofLp 0 * fd ey boxTest z) -
      (∫ z in S, (g z).ofLp 1 * fd ex boxTest z) := by
  have hs := fd_smooth box_smooth
  have hc := fd_cs box_compact
  have hh (w : E) := (fd_sup (f := boxTest) w).trans box_H
  have hx := weak_ibp hv (hs ey) (hc ey) (hh ey) 0
  have hy := weak_ibp hv (hs ex) (hc ex) (hh ex) 1
  have heq : (fun z => v z * fd ex (fd ey boxTest) z) = fun z => v z * fd ey (fd ex boxTest) z :=
    funext fun z => congrArg (v z * ·) (fd_comm box_smooth ex ey z)
  change (∫ z in H, v z * fd ex (fd ey boxTest) z ∂volume) = _ at hx
  simp only [heq] at hx
  have hg : MemLp g 2 (volume.restrict H) := by simpa using hv.2.1
  have sp (i : Fin 2) (w : E) := integral_inter_add_sdiff wmeas (integrable_pair hg i (hs w).continuous (hc w))
  have spx := sp 0 ey
  have spy := sp 1 ex
  rw [inter_comm H W] at spx spy
  have gx := grad_inside hv uopen inter_subset_right ha 0
  have gy := grad_inside hv uopen inter_subset_right ha 1
  have ix : (∫ z in U, (g z).ofLp 0 * fd ey boxTest z) = 0 := by
    rw [integral_congr_ae (gx.mono fun z h => congrArg (fun a => a * fd ey boxTest z) h)]
    simp
  have iy : (∫ z in U, (g z).ofLp 1 * fd ex boxTest z) = ∫ z in U, fd ex boxTest z := by
    apply integral_congr_ae
    filter_upwards [gy] with z h
    change (g z).ofLp 1 * fd ex boxTest z = _
    rw [h, cy_ey, one_mul]
  rw [ix] at spx
  rw [iy] at spy
  linarith

end OMA.S_mo_197844

open OMA.S_mo_197844 MeasureTheory Set
open scoped ENNReal NNReal

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_197844.main := by
  intro h
  let c := ∫ z in U, fd ex boxTest z
  let Jx := ∫ z in S, (fd ex boxTest z)^2
  let Jy := ∫ z in S, (fd ey boxTest z)^2
  let M := 2 + Jx + Jy
  have hc : 0 < c := box_pos
  have hJx : 0 ≤ Jx := integral_nonneg (fun _ => sq_nonneg _)
  have hJy : 0 ≤ Jy := integral_nonneg (fun _ => sq_nonneg _)
  have hM : 0 < M := by dsimp [M]; linarith
  let s := c / M
  have hs : 0 < s := div_pos hc hM
  have hsM : s * M = c := div_mul_cancel₀ c hM.ne'
  have hD : Convex ℝ D := convex_ball 0 1
  obtain ⟨v, g, hv, ha, hg⟩ := h 1 D Metric.isOpen_ball
    (hD.isConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩) hD Metric.isBounded_ball
    A (fun _ => by norm_num [A]) ⟨0, LipschitzWith.const _⟩ wbounded
    cy cy.contDiff.contDiffOn (fun _ _ hz => hz) 2 (by norm_num) (s^2) (by positivity)
  have henergy : (∫ z in S, ‖g z‖ ^ (2 : ℕ)) < s^2 := by
    change (∫ z in S, Real.rpow ‖g z‖ 2 ∂volume) < s^2 at hg
    convert hg using 2
    exact funext fun z => (Real.rpow_two ‖g z‖).symm
  have hmemH : MemLp g 2 (volume.restrict H) := by simpa using hv.2.1
  have hmem : MemLp g 2 (volume.restrict S) :=
    hmemH.mono_measure (Measure.restrict_mono_set _ (show S ⊆ H from sdiff_subset))
  let Ix := ∫ z in S, (g z).ofLp 1 * fd ex boxTest z
  let Iy := ∫ z in S, (g z).ofLp 0 * fd ey boxTest z
  have hcurl : c = Iy - Ix := curl_constraint hv ha
  have hboundx : 2*s*|Ix| ≤ (∫ z in S, ‖g z‖ ^ (2 : ℕ)) + s^2 * Jx :=
    small_pair hmem 1 (fd_smooth box_smooth ex).continuous (fd_cs box_compact ex) hs
  have hboundy : 2*s*|Iy| ≤ (∫ z in S, ‖g z‖ ^ (2 : ℕ)) + s^2 * Jy :=
    small_pair hmem 0 (fd_smooth box_smooth ey).continuous (fd_cs box_compact ey) hs
  have habs : c ≤ |Ix| + |Iy| := by linarith [neg_abs_le Ix, le_abs_self Iy]
  have hp := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2*s)
  have hm' : s^2 * M = s*c := by linear_combination s * hsM
  dsimp [M] at hm'
  nlinarith [mul_pos hs hc]
