import OMAStatements.S_mo_380483

open scoped ENNReal
universe u
namespace OMA.S_mo_380483
open InnerProductGeometry

noncomputable abbrev period (i : ℤ) : ℝ := 2 ^ i
abbrev Circles (i : ULift.{u} ℤ) := AddCircle (period i.down)
abbrev T := ↥(lp Circles.{u} 2)
abbrev H := ↥(lp (fun _ : ULift.{u} ℤ => ℝ) 2)

lemma liftCircle {p : ℝ} (x : AddCircle p) : ∃ t : ℝ, (t : AddCircle p) = x ∧ |t| = ‖x‖ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨s - (round (p⁻¹ * s) : ℤ) * p, ?_, ?_⟩
  · simp [← zsmul_eq_mul, AddCircle.coe_period]
  · exact (AddCircle.norm_eq p).symm

lemma normCircle_le (p t : ℝ) : ‖(t : AddCircle p)‖ ≤ |t| :=
  QuotientAddGroup.norm_mk_le_norm

noncomputable def proj : H.{u} →+ T.{u} where
  toFun v := ⟨fun i => (v i : Circles i), v.property.mono' (fun i => normCircle_le _ _)⟩
  map_zero' := by ext i; simp
  map_add' v w := by
    apply lp.ext
    funext i
    exact AddCircle.coe_add (period i.down) (v i) (w i)

lemma projected_norm (v : H.{u}) : ‖proj v‖ ≤ ‖v‖ :=
  lp.norm_mono (by norm_num) (fun i => normCircle_le _ _)

lemma exact_lift (x : T.{u}) : ∃ v : H.{u}, proj v = x ∧ ‖v‖ = ‖x‖ := by
  choose a ha hn using fun i => liftCircle (x i)
  let v : H.{u} := ⟨a, x.property.mono' (fun i => by rw [Real.norm_eq_abs, hn])⟩
  refine ⟨v, lp.ext (funext ha), le_antisymm ?_ ?_⟩
  · exact lp.norm_mono (by norm_num) (fun i => (hn i).le)
  · exact lp.norm_mono (by norm_num) (fun i => (hn i).ge)

lemma lengthT (x y : T.{u}) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : Path x y, eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ <
      ENNReal.ofReal (dist x y + ε) := by
  obtain ⟨v, hv, hnv⟩ := exact_lift (y - x)
  let f : ℝ → T.{u} := fun t => x + proj (t • v)
  let K : NNReal := ⟨‖v‖, norm_nonneg _⟩
  have hL : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change dist (x + proj (s • v)) (x + proj (t • v)) ≤ ‖v‖ * dist s t
    rw [dist_add_left, dist_eq_norm, ← map_sub, ← sub_smul]
    calc
      _ ≤ ‖(s - t) • v‖ := projected_norm _
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, Real.dist_eq, mul_comm]
  let γ : Path x y := {
    toFun := fun t => f t
    continuous_toFun := hL.continuous.comp continuous_subtype_val
    source' := by simp [f]
    target' := by simp [f, hv] }
  refine ⟨γ, ?_⟩
  have hvar := hL.lipschitzOnWith (s := Set.Icc (0 : ℝ) 1) |>.comp_eVariationOn_le
    (g := fun t : unitInterval => (t : ℝ)) (s := Set.univ) (fun t _ => t.property)
  have hm : MonotoneOn (fun t : unitInterval => (t : ℝ)) Set.univ := fun _ _ _ _ h => h
  have hh := hm.eVariationOn_eq (a := (0 : unitInterval)) (b := (1 : unitInterval))
    (Set.mem_univ _) (Set.mem_univ _)
  rw [Set.univ_inter, Set.eq_univ_of_forall (s := Set.Icc (0 : unitInterval) 1) (fun t => t.property)] at hh
  change eVariationOn (fun t : unitInterval => (t : ℝ)) Set.univ = ENNReal.ofReal ((1 : ℝ) - 0) at hh
  rw [hh, sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.coe_nnreal_eq] at hvar
  refine hvar.trans_lt ?_
  change ENNReal.ofReal ‖v‖ < _
  rw [hnv, ← dist_eq_norm, dist_comm y x]
  exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos dist_nonneg hε)).mpr (by linarith)

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma cosAngleUnit (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.cos (angle x y) = inner ℝ x y := by rw [cos_angle, hx, hy, one_mul, div_one]

lemma sinAngleUnit (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - inner ℝ x y • y‖ = Real.sin (angle x y) := by
  have hy' : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hx' : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have e : ‖x - inner ℝ x y • y‖ ^ 2 = 1 - (inner ℝ x y)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hy', hx', ← real_inner_comm y x]
    ring
  have hs := Real.sin_sq_add_cos_sq (angle x y)
  rw [cosAngleUnit x y hx hy] at hs
  have hs' := sin_angle_nonneg x y
  have hn := norm_nonneg (x - inner ℝ x y • y)
  nlinarith [mul_nonneg hs' hn]

lemma angleTriangleUnit (x y z : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    angle x z ≤ angle x y + angle y z := by
  by_cases h : Real.pi ≤ angle x y + angle y z
  · exact (angle_le_pi x z).trans h
  apply Real.strictAntiOn_cos.le_iff_ge (a := angle x y + angle y z) (b := angle x z)
    ⟨add_nonneg (angle_nonneg _ _) (angle_nonneg _ _), le_of_not_ge h⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩ |>.mp
  rw [Real.cos_add, cosAngleUnit x y hx hy, cosAngleUnit y z hy hz, cosAngleUnit x z hx hz,
    ← angle_comm z y, ← sinAngleUnit x y hx hy, ← sinAngleUnit z y hz hy, real_inner_comm y z]
  have hy' : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hb := real_inner_le_norm (-(x - inner ℝ x y • y)) (z - inner ℝ z y • y)
  rw [inner_neg_left, norm_neg] at hb
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hy', real_inner_comm y z] at hb
  linarith

lemma angleTriangle (x y z : V) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    angle x z ≤ angle x y + angle y z := by
  have hp (v : V) (hv : v ≠ 0) : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hn (v : V) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hp v hv), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  simpa only [angle_smul_left_of_pos _ _ (hp x hx), angle_smul_left_of_pos _ _ (hp y hy),
      angle_smul_right_of_pos _ _ (hp y hy), angle_smul_right_of_pos _ _ (hp z hz)] using
    angleTriangleUnit (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) (‖z‖⁻¹ • z) (hn x hx) (hn y hy) (hn z hz)

lemma anglePerimeter (x y z : V) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    angle x y + angle y z + angle z x ≤ 2 * Real.pi := by
  have h := angleTriangle x (-y) z hx (neg_ne_zero.mpr hy) hz
  rw [angle_neg_right, angle_neg_left, angle_comm x z] at h
  linarith
end

lemma compareLift (p x y : T.{u}) (v w : H.{u})
    (hv : proj v = x-p) (hw : proj w = y-p)
    (hnv : ‖v‖ = dist p x) (hnw : ‖w‖ = dist p y) :
    comparisonAngle 0 p x y ≤ angle v w := by
  have hq : proj (v-w) = x-y := by rw [map_sub, hv, hw]; abel
  have hc : dist x y ≤ ‖v-w‖ := by rw [dist_eq_norm, ← hq]; exact projected_norm _
  have hh : dist x y ^ 2 ≤ ‖v-w‖ ^ 2 := by gcongr
  simp only [comparisonAngle, lt_self_iff_false, if_false, angle, ← hnv, ← hnw]
  apply Real.arccos_le_arccos
  rw [show 2 * ‖v‖ * ‖w‖ = 2 * (‖v‖ * ‖w‖) by ring,
    ← div_div (‖v‖ ^ 2 + ‖w‖ ^ 2 - dist x y ^ 2) 2 (‖v‖ * ‖w‖)]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (norm_nonneg v) (norm_nonneg w))
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  nlinarith only [hh, norm_sub_sq_real v w]

lemma alexT : IsAlexandrovAtLeast T.{u} 0 := by
  refine ⟨inferInstance, lengthT, ?_⟩
  intro p x y z hx hy hz
  obtain ⟨v, hv, hnv⟩ := exact_lift (x-p)
  obtain ⟨w, hw, hnw⟩ := exact_lift (y-p)
  obtain ⟨s, hs, hns⟩ := exact_lift (z-p)
  rw [← dist_eq_norm, dist_comm x p] at hnv
  rw [← dist_eq_norm, dist_comm y p] at hnw
  rw [← dist_eq_norm, dist_comm z p] at hns
  have h (t : H.{u}) (a : T.{u}) (ha : p ≠ a) (ht : ‖t‖ = dist p a) : t ≠ 0 :=
    norm_pos_iff.mp (ht ▸ dist_pos.mpr ha)
  exact (add_le_add (add_le_add (compareLift p x y v w hv hw hnv hnw)
    (compareLift p y z w s hw hs hnw hns)) (compareLift p z x s v hs hv hns hnv)).trans
    (anglePerimeter v w s (h v x hx.1 hnv) (h w y hy.1 hnw) (h s z hz.1 hns))

lemma dyadic (r : ℝ) (hr : 0 < r) : ∃ i : ℤ, period i / 4 < r ∧ r ≤ period i / 2 := by
  let i := Int.clog 2 (2*r)
  have h₁ := Int.zpow_pred_clog_lt_self (b := 2) (by decide) (show 0 < 2*r by positivity)
  have h₂ := Int.self_le_zpow_clog (b := 2) (by decide) (2*r)
  change (2 : ℝ) ^ (i - 1) < 2*r at h₁
  change 2*r ≤ (2 : ℝ) ^ i at h₂
  rw [zpow_sub₀ (by norm_num), zpow_one] at h₁
  exact ⟨i, by dsimp [period]; linarith, by dsimp [period]; linarith⟩

lemma circleSmall {p t s : ℝ} (hp : 0 < p) (h : (t : AddCircle p) = (s : AddCircle p))
    (hd : |t-s| < p) : t = s := by
  have hz : ((t-s : ℝ) : AddCircle p) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff p).mp hz
  rw [zsmul_eq_mul] at hn
  rw [← hn, abs_mul, abs_of_pos hp] at hd
  have ha : |(n : ℝ)| < 1 := by
    by_contra! hn'
    linarith [mul_le_mul_of_nonneg_right hn' hp.le]
  have hl : (-1 : ℤ) < n := by exact_mod_cast (abs_lt.mp ha).1
  have hu : n < (1 : ℤ) := by exact_mod_cast (abs_lt.mp ha).2
  have hnz : n = 0 := by omega
  simpa [hnz, sub_eq_zero, eq_comm] using hn

lemma circleDistance {p a : ℝ} (hp : 0 < p) (h₁ : p/4 < a) (h₂ : a < p/2) :
    dist (a : AddCircle p) ((-a : ℝ) : AddCircle p) = p - 2*a := by
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
  have he : (((-a-a : ℝ) : AddCircle p)) = ((p-2*a : ℝ) : AddCircle p) := by
    rw [show p-2*a = -a-a+p by ring, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  rw [he, (AddCircle.norm_coe_eq_abs_iff p hp.ne').mpr, abs_of_pos (by linarith : 0 < p - 2*a)]
  rw [abs_of_pos (by linarith : 0 < p - 2*a), abs_of_pos hp]
  linarith

lemma circleMid {p a : ℝ} (hp : 0 < p) (h₁ : p/4 < a) (h₂ : a < p/2)
    (m : AddCircle p) (hm₁ : dist m (a : AddCircle p) ≤ (p-2*a)/2)
    (hm₂ : dist ((-a : ℝ) : AddCircle p) m ≤ (p-2*a)/2) : m = ((p/2 : ℝ) : AddCircle p) := by
  obtain ⟨v, hv, hnv⟩ := liftCircle (m - (a : AddCircle p))
  obtain ⟨w, hw, hnw⟩ := liftCircle (((-a : ℝ) : AddCircle p) - m)
  rw [dist_eq_norm, ← hnv] at hm₁
  rw [dist_eq_norm, ← hnw] at hm₂
  have hsum : ((v+w : ℝ) : AddCircle p) = ((p-2*a : ℝ) : AddCircle p) := by
    rw [AddCircle.coe_add, hv, hw, show p-2*a = -a-a+p by ring,
      AddCircle.coe_add, AddCircle.coe_period, add_zero, AddCircle.coe_sub]
    abel
  have he := circleSmall hp hsum (by
    rw [abs_lt]
    constructor <;> linarith [(abs_le.mp hm₁).1, (abs_le.mp hm₁).2, (abs_le.mp hm₂).1, (abs_le.mp hm₂).2])
  have hva : v + a = p/2 := by linarith [(abs_le.mp hm₁).2, (abs_le.mp hm₂).2]
  rw [← hva, AddCircle.coe_add, hv, sub_add_cancel]

set_option maxHeartbeats 1200000 in
lemma notConvex (r : ℝ) (hr : 0 < r) : ¬ GeodesicallyConvex (Metric.ball (0 : T.{u}) r) := by
  intro hc
  obtain ⟨j, hi, hi'⟩ := dyadic r hr
  let i : ULift.{u} ℤ := ⟨j⟩
  let p := period j
  have hp : 0 < p := by dsimp [p, period]; positivity
  let a := (p/4 + r)/2
  have ha : p/4 < a := by dsimp [a]; change p/4 < r at hi; linarith
  have ha' : a < p/2 := by dsimp [a]; change r ≤ p/2 at hi'; linarith
  have har : a < r := by dsimp [a]; change p/4 < r at hi; linarith
  have ha0 : 0 < a := by linarith
  let f : AddCircle p → T.{u} := lp.single (E := Circles.{u}) 2 i
  have hf : Isometry f := lp.isometry_single (E := Circles.{u}) (p := 2) i
  have hf0 : f 0 = 0 := lp.single_zero ..
  have hfi (v : AddCircle p) : f v i = v := lp.single_apply_self ..
  let x : T.{u} := f (a : AddCircle p)
  let y : T.{u} := f ((-a : ℝ) : AddCircle p)
  have hnx : ‖(a : AddCircle p)‖ = a := by
    rw [(AddCircle.norm_coe_eq_abs_iff p hp.ne').mpr, abs_of_pos ha0]
    simpa only [abs_of_pos ha0, abs_of_pos hp] using ha'.le
  have hny : ‖((-a : ℝ) : AddCircle p)‖ = a := by rw [AddCircle.coe_neg, norm_neg, hnx]
  have hx : x ∈ Metric.ball (0 : T.{u}) r := by
    change dist (f (a : AddCircle p)) 0 < r
    rw [← hf0, hf.dist_eq, dist_zero_right, hnx]
    exact har
  have hy : y ∈ Metric.ball (0 : T.{u}) r := by
    change dist (f ((-a : ℝ) : AddCircle p)) 0 < r
    rw [← hf0, hf.dist_eq, dist_zero_right, hny]
    exact har
  have hd : dist x y = p-2*a :=
    (hf.dist_eq _ _).trans (circleDistance hp ha ha')
  obtain ⟨γ, hg, hg₀, hg₁, hsub⟩ := hc x hx y hy
  have hd0 : 0 ≤ dist x y := dist_nonneg
  let t : Set.Icc (0 : ℝ) (dist x y) := ⟨dist x y / 2, by constructor <;> linarith⟩
  have hm₁ : dist (γ t) x = (p-2*a)/2 := by
    rw [← hg₀, hg.dist_eq]
    change |dist x y / 2 - 0| = _
    rw [sub_zero, abs_of_nonneg (by positivity), hd]
  have hm₂ : dist y (γ t) = (p-2*a)/2 := by
    rw [← hg₁, hg.dist_eq]
    change |dist x y - dist x y / 2| = _
    rw [abs_of_nonneg (by linarith), hd]
    ring
  have heval : ∀ b c : T.{u}, dist (b i) (c i) ≤ dist b c := by
    intro b c
    simpa only [NNReal.coe_one, one_mul] using
      (lp.lipschitzWith_one_eval (E := Circles.{u}) 2 i).dist_le_mul b c
  have h₁ := (heval (γ t) x).trans hm₁.le
  have h₂ := (heval y (γ t)).trans hm₂.le
  change dist ((γ t) i) (f (a : AddCircle p) i) ≤ _ at h₁
  change dist (f ((-a : ℝ) : AddCircle p) i) ((γ t) i) ≤ _ at h₂
  rw [hfi] at h₁ h₂
  have hm := circleMid hp ha ha' ((γ t) i) h₁ h₂
  have hn := lp.norm_apply_le_norm (by norm_num) (γ t) i
  rw [hm, AddCircle.norm_half_period_eq, abs_of_pos hp] at hn
  have hb : dist (γ t) 0 < r := hsub ⟨t, rfl⟩
  rw [dist_zero_right] at hb
  change r ≤ p/2 at hi'
  linarith

end OMA.S_mo_380483

open OMA.S_mo_380483 in
theorem OMA.solution : type_of% @OMA.S_mo_380483.main := by
  intro h
  obtain ⟨r, hr, hc⟩ := h T 0 alexT 0
  exact notConvex r hr hc