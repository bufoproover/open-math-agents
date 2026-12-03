import OMAStatements.S_mo_352950

open OMA.S_mo_352950

namespace OMA.KnotAux

abbrev Off := ↥(unitCircleᶜ)
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a,b,c]

@[simp] lemma mk3_0 (a b c : ℝ) : (mk3 a b c).ofLp 0 = a := rfl
@[simp] lemma mk3_1 (a b c : ℝ) : (mk3 a b c).ofLp 1 = b := rfl
@[simp] lemma mk3_2 (a b c : ℝ) : (mk3 a b c).ofLp 2 = c := rfl

lemma mk3_eta (x : R3) : mk3 (x.ofLp 0) (x.ofLp 1) (x.ofLp 2) = x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

lemma cont_mk3 {T : Type} [TopologicalSpace T] {a b c : T → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun t => mk3 (a t) (b t) (c t)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

def horiz (x : R3) : ℂ := ⟨x.ofLp 0, x.ofLp 1⟩
def ht (x : R3) : ℝ := x.ofLp 2

lemma cont_complex {T : Type} [TopologicalSpace T] {a b : T → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun t => (⟨a t,b t⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)

lemma cont_horiz : Continuous horiz :=
  cont_complex (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 1)

lemma cont_ht : Continuous ht := PiLp.continuous_apply 2 _ 2

def pack (z : ℂ) (t : ℝ) : R3 := mk3 z.re z.im t

@[simp] lemma horiz_pack (z : ℂ) (t : ℝ) : horiz (pack z t) = z := by
  cases z
  rfl

@[simp] lemma ht_pack (z : ℂ) (t : ℝ) : ht (pack z t) = t := rfl

lemma pack_eta (x : R3) : pack (horiz x) (ht x) = x := mk3_eta x

lemma cont_pack {T : Type} [TopologicalSpace T] {z : T → ℂ} {t : T → ℝ}
    (hz : Continuous z) (ht' : Continuous t) : Continuous (fun x => pack (z x) (t x)) :=
  cont_mk3 (Complex.continuous_re.comp hz) (Complex.continuous_im.comp hz) ht'

noncomputable def spinArg (x : R3) : ℂ :=
  ⟨‖horiz x‖ ^ 2 + ht x ^ 2 - 1, 2 * ht x⟩

lemma cont_spinArg : Continuous spinArg :=
  cont_complex ((cont_horiz.norm.pow 2 |>.add (cont_ht.pow 2)).sub continuous_const)
    (continuous_const.mul cont_ht)

lemma spinArg_zero (x : R3) : spinArg x = 0 ↔ x ∈ unitCircle := by
  have h : ‖horiz x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold horiz
    ring
  change spinArg x = 0 ↔ ht x = 0 ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1
  constructor
  · intro hz
    have hh : ht x = 0 := by
      have hi := congrArg Complex.im hz
      change 2 * ht x = 0 at hi
      linarith
    have hr := congrArg Complex.re hz
    change ‖horiz x‖ ^ 2 + ht x ^ 2 - 1 = 0 at hr
    exact ⟨hh, by rw [h, hh] at hr; linarith⟩
  · rintro ⟨hh, hc⟩
    apply Complex.ext
    · change ‖horiz x‖ ^ 2 + ht x ^ 2 - 1 = 0
      rw [h, hc, hh]
      norm_num
    · change 2 * ht x = 0
      rw [hh, mul_zero]

noncomputable def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

lemma norm_phase {z : ℂ} (hz : z ≠ 0) : ‖phase z‖ = 1 := by
  rw [phase, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]

lemma cont_phase {T : Type} [TopologicalSpace T] {g : T → ℂ}
    (hg : Continuous g) (hn : ∀ t, g t ≠ 0) : Continuous (fun t => phase (g t)) := by
  exact hg.div (Complex.continuous_ofReal.comp hg.norm) (fun t => by
    exact_mod_cast norm_ne_zero_iff.mpr (hn t))

lemma arg_ne (x : Off) : spinArg x.val ≠ 0 := fun he => x.property ((spinArg_zero x.val).mp he)

noncomputable def rotate (x : R3) (v : ℂ) : R3 := pack (horiz x * v) (ht x)

lemma arg_rotate (x : R3) (v : ℂ) (hv : ‖v‖ = 1) : spinArg (rotate x v) = spinArg x := by
  unfold spinArg rotate
  simp [hv]

noncomputable def rotateOff (u : Off → ℂ) (hu : ∀ x, ‖u x‖ = 1) (x : Off) : Off :=
  ⟨rotate x.val (u x), fun h => arg_ne x ((arg_rotate x.val (u x) (hu x)) ▸ (spinArg_zero _).mpr h)⟩

lemma cont_rotateOff {u : Off → ℂ} (hu : ∀ x, ‖u x‖ = 1) (hc : Continuous u) :
    Continuous (rotateOff u hu) := by
  apply Continuous.subtype_mk
  exact cont_pack ((cont_horiz.comp continuous_subtype_val).mul hc) (cont_ht.comp continuous_subtype_val)

noncomputable def turn (x : Off) : ℂ := phase (spinArg x.val)

lemma norm_turn (x : Off) : ‖turn x‖ = 1 := norm_phase (arg_ne x)

lemma turn_ne (x : Off) : turn x ≠ 0 := by
  intro h
  have := norm_turn x
  rw [h,norm_zero] at this
  norm_num at this

lemma cont_turn : Continuous turn := cont_phase (cont_spinArg.comp continuous_subtype_val) arg_ne

lemma norm_inv_turn (x : Off) : ‖(turn x)⁻¹‖ = 1 := by rw [norm_inv, norm_turn, inv_one]

noncomputable def twist : Off ≃ₜ Off where
  toFun := rotateOff turn norm_turn
  invFun := rotateOff (fun x => (turn x)⁻¹) norm_inv_turn
  left_inv x := by
    apply Subtype.ext
    change rotate (rotate x.val (turn x)) (turn (rotateOff turn norm_turn x))⁻¹ = x.val
    have h : turn (rotateOff turn norm_turn x) = turn x := congrArg phase (arg_rotate _ _ (norm_turn x))
    rw [h]
    unfold rotate
    rw [horiz_pack, ht_pack, mul_assoc, mul_inv_cancel₀ (turn_ne x), mul_one, pack_eta]
  right_inv x := by
    apply Subtype.ext
    change rotate (rotate x.val (turn x)⁻¹) (turn (rotateOff (fun x => (turn x)⁻¹) norm_inv_turn x)) = x.val
    have h : turn (rotateOff (fun x => (turn x)⁻¹) norm_inv_turn x) = turn x := congrArg phase (arg_rotate _ _ (norm_inv_turn x))
    rw [h]
    unfold rotate
    rw [horiz_pack, ht_pack, mul_assoc, inv_mul_cancel₀ (turn_ne x), mul_one, pack_eta]
  continuous_toFun := cont_rotateOff _ cont_turn
  continuous_invFun := cont_rotateOff _ (cont_turn.inv₀ turn_ne)

lemma no_circle_extension (f : C(ℂ, Circle)) (hf : ∀ z : Circle, f (z : ℂ) = z) : False := by
  let : SimplyConnectedSpace ℂ := SimplyConnectedSpace.ofContractible ℂ
  have h0 : Circle.exp 0 = f 1 := by simpa using (hf 1).symm
  obtain ⟨F, ⟨F0, hF⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 1 0 h0
  let l : C(↥unitInterval, ℝ) := ⟨fun t => 2 * Real.pi * t.val,
    continuous_const.mul continuous_subtype_val⟩
  let g : C(↥unitInterval, Circle) := ⟨fun t => Circle.exp (l t), Circle.exp.continuous.comp l.continuous⟩
  have lg0 : l 0 = 0 := by change 2 * Real.pi * 0 = 0; ring
  have lg1 : l 1 = 2 * Real.pi := by change 2 * Real.pi * 1 = 2 * Real.pi; ring
  have gg0 : g 0 = Circle.exp 0 := congrArg Circle.exp lg0
  have gg1 : g 1 = 1 := (congrArg Circle.exp lg1).trans Circle.exp_two_pi
  let L : C(↥unitInterval, ℝ) := ⟨fun t => F ((g t : Circle) : ℂ),
    F.continuous.comp (continuous_subtype_val.comp g.continuous)⟩
  have hL : Circle.exp ∘ L = ⇑g := by
    funext t
    exact (congrFun hF ((g t : Circle) : ℂ)).trans (hf (g t))
  have hL0 : L 0 = 0 := by
    change F ((g 0 : Circle) : ℂ) = 0
    rw [gg0, Circle.exp_zero, Circle.coe_one, F0]
  have he := ((Circle.isCoveringMap_exp.eq_liftPath_iff' gg0).2 ⟨hL,hL0⟩).trans
    (((Circle.isCoveringMap_exp.eq_liftPath_iff' gg0).2 ⟨rfl,lg0⟩).symm)
  have hL1 : L 1 = 0 := by
    change F ((g 1 : Circle) : ℂ) = 0
    rw [gg1, Circle.coe_one, F0]
  rw [he, lg1] at hL1
  linarith [Real.pi_pos]

lemma unit_nonempty : unitCircle.Nonempty := by
  refine ⟨mk3 1 0 0, ?_⟩
  change (mk3 1 0 0).ofLp 2 = 0 ∧ (mk3 1 0 0).ofLp 0 ^ 2 + (mk3 1 0 0).ofLp 1 ^ 2 = 1
  norm_num

lemma unit_closed : IsClosed unitCircle := by
  have h : unitCircle = spinArg ⁻¹' ({0} : Set ℂ) := Set.ext fun x => (spinArg_zero x).symm
  rw [h]
  exact isClosed_singleton.preimage cont_spinArg

lemma axis_dist (x : R3) (hx : horiz x = 0) : 1 ≤ Metric.infDist x unitCircle := by
  apply (Metric.le_infDist unit_nonempty).mpr
  intro y hy
  change y.ofLp 2 = 0 ∧ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 = 1 at hy
  have hx0 : x.ofLp 0 = 0 := congrArg Complex.re hx
  have hx1 : x.ofLp 1 = 0 := congrArg Complex.im hx
  have e := PiLp.dist_sq_eq_of_L2 x y
  rw [Fin.sum_univ_three, hx0, hx1, Real.dist_eq, Real.dist_eq, zero_sub, zero_sub,
    sq_abs, sq_abs, neg_sq, neg_sq] at e
  nlinarith [dist_nonneg (x := x) (y := y), sq_nonneg (dist (x.ofLp 2) (y.ofLp 2))]

lemma fixed_axis {H : R3 ≃ₜ R3} {ε : ℝ} (he : ε < 1)
    (hH : ∀ x : Off, ε < Metric.infDist x.val unitCircle → H x.val = (twist x).val)
    (x : R3) (hx : horiz x = 0) : H x = x := by
  have hx' : x ∈ unitCircleᶜ := by
    intro hy
    change x.ofLp 2 = 0 ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 at hy
    have hx0 : x.ofLp 0 = 0 := congrArg Complex.re hx
    have hx1 : x.ofLp 1 = 0 := congrArg Complex.im hx
    rw [hx0, hx1] at hy
    norm_num at hy
  rw [hH ⟨x, hx'⟩ (he.trans_le (axis_dist x hx))]
  change rotate x (turn ⟨x, hx'⟩) = x
  unfold rotate
  rw [hx, zero_mul, ← hx, pack_eta]

noncomputable def rad (z : ℂ) : ℝ := 1 + z.re / 2 - (z.im / 4) ^ 2

noncomputable def rho (z : ℂ) : ℝ := Real.sqrt (max (1 / 4) (rad z))

lemma rho_pos (z : ℂ) : 0 < rho z :=
  Real.sqrt_pos.2 ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (le_max_left _ _))

noncomputable def meridian (z : ℂ) : R3 := pack (rho z : ℂ) (z.im / 4)

lemma cont_meridian : Continuous meridian := by
  unfold meridian rho rad
  apply cont_pack
  · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_const.max ((continuous_const.add (Complex.continuous_re.div_const _)).sub
        ((Complex.continuous_im.div_const _).pow 2))))
  · exact Complex.continuous_im.div_const _

lemma arg_meridian (z : Circle) : spinArg (meridian z.val) = ((1 / 2 : ℝ) : ℂ) * z.val := by
  have hr := (abs_le.mp ((Complex.abs_re_le_norm z.val).trans_eq (Circle.norm_coe z))).1
  have hi := abs_le.mp ((Complex.abs_im_le_norm z.val).trans_eq (Circle.norm_coe z))
  have hq : 1 / 4 ≤ rad z.val := by
    unfold rad
    nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (sub_nonneg.mpr hi.1 : 0 ≤ z.val.im - (-1))]
  have hsq : rho z.val ^ 2 = rad z.val := by
    unfold rho
    rw [max_eq_right hq, Real.sq_sqrt (by linarith)]
  apply Complex.ext
  · change ‖horiz (pack (rho z.val : ℂ) (z.val.im / 4))‖ ^ 2 +
      ht (pack (rho z.val : ℂ) (z.val.im / 4)) ^ 2 - 1 = (_ : ℂ).re
    rw [horiz_pack, ht_pack, Complex.norm_real, Real.norm_of_nonneg (rho_pos _).le, hsq]
    simp [Complex.mul_re, rad]
    ring
  · change 2 * ht (pack (rho z.val : ℂ) (z.val.im / 4)) = (_ : ℂ).im
    simp [Complex.mul_im]
    ring

lemma meridian_off (z : Circle) : meridian z.val ∈ unitCircleᶜ := by
  intro hh
  have e := (spinArg_zero _).mpr hh
  rw [arg_meridian z] at e
  exact (mul_ne_zero (by norm_num) (Circle.coe_ne_zero z)) e

lemma uniform_radius : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ z : Circle, ε < Metric.infDist (meridian z.val) unitCircle := by
  let f : Circle → ℝ := fun z => Metric.infDist (meridian z.val) unitCircle
  have cf : Continuous f := (Metric.continuous_infDist_pt _).comp
    (cont_meridian.comp continuous_subtype_val)
  obtain ⟨z, _, hz⟩ := (isCompact_univ : IsCompact (Set.univ : Set Circle)).exists_isMinOn
    ⟨1, Set.mem_univ _⟩ cf.continuousOn
  have hp : 0 < f z := (unit_closed.notMem_iff_infDist_pos unit_nonempty).mp (meridian_off z)
  refine ⟨min (f z / 2) (1 / 2), lt_min (by linarith) (by norm_num), ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · intro w
    exact ((min_le_left _ _).trans_lt (by linarith : f z / 2 < f z)).trans_le (hz (Set.mem_univ w))

lemma phase_scaled (a : ℝ) (ha : 0 < a) (z : ℂ) (hz : ‖z‖ = 1) :
    phase ((a : ℂ) * z) = z := by
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [phase, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, hz, mul_one]
  field_simp

end OMA.KnotAux

open OMA.KnotAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352950.main) := by
  intro h
  obtain ⟨ε, hp, hε, hb⟩ := uniform_radius
  obtain ⟨H, hH⟩ := h twist ε hp
  let p : ℂ → ℂ := fun z => horiz (H (meridian z))
  have pn (z : ℂ) : p z ≠ 0 := by
    intro hz
    have he := fixed_axis hε hH (H (meridian z)) hz
    have hc : meridian z = H (meridian z) := H.injective he.symm
    have hzero : horiz (meridian z) = 0 := (congrArg horiz hc).trans hz
    rw [meridian, horiz_pack] at hzero
    exact (rho_pos z).ne' (by exact_mod_cast hzero)
  have cp : Continuous p := cont_horiz.comp (H.continuous.comp cont_meridian)
  have pm (z : ℂ) : phase (p z) ∈ Metric.sphere (0 : ℂ) 1 := by
    change dist (phase (p z)) 0 = 1
    rw [dist_zero_right, norm_phase (pn z)]
  let f : C(ℂ, Circle) := ⟨fun z => ⟨phase (p z), pm z⟩, (cont_phase cp pn).subtype_mk pm⟩
  apply no_circle_extension f
  intro z
  apply Circle.ext
  change phase (horiz (H (meridian z.val))) = z.val
  have he := hH ⟨meridian z.val, meridian_off z⟩ (hb z)
  change H (meridian z.val) = rotate (meridian z.val) (phase (spinArg (meridian z.val))) at he
  rw [he, rotate, horiz_pack, arg_meridian z, phase_scaled _ (by norm_num) _ (Circle.norm_coe z),
    meridian, horiz_pack, phase_scaled _ (rho_pos _) _ (Circle.norm_coe z)]
