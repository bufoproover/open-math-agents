import OMAStatements.S_mo_225285
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

namespace SobolevPathCounter
open Set MeasureTheory OMA.S_mo_225285
open scoped ContDiff

noncomputable def coord : E 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ => r)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv r := rfl
  map_add' x y := rfl
  map_smul' r x := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

abbrev L : ℝ := 1024
abbrev J := Ioo (0 : ℝ) L
abbrev K := Icc (0 : ℝ) L
noncomputable abbrev μ := (volume : Measure ℝ).restrict J
noncomputable abbrev k : ℝ := 1/16
noncomputable abbrev c : ℝ := 256/257
noncomputable abbrev b0 : ℝ := 1/257
noncomputable abbrev B : ℝ := L * b0
noncomputable abbrev δ : ℝ := 1/1048576

instance : IsFiniteMeasure μ := by
  change IsFiniteMeasure ((volume : Measure ℝ).restrict J)
  infer_instance

lemma aeJ : ∀ᵐ x ∂μ, x ∈ J := ae_restrict_mem measurableSet_Ioo
lemma zeroK : (0 : ℝ) ∈ K := ⟨le_rfl, by norm_num⟩
lemma lastK : L ∈ K := ⟨by norm_num, le_rfl⟩

def dom : TopologicalSpace.Opens (E 1) := ⟨coord ⁻¹' J, isOpen_Ioo.preimage coord.continuous⟩

lemma dbounded : Bornology.IsBounded (dom : Set (E 1)) := by
  have hc : IsCompact K := isCompact_Icc
  refine (hc.image coord.symm.continuous).isBounded.subset ?_
  intro x hx
  exact ⟨coord x, Ioo_subset_Icc_self hx, coord.symm_apply_apply x⟩

lemma inner_coord (r : ℝ) (y : E 1) : inner ℝ (coord.symm r) y = r * coord y := by
  rw [← coord.inner_map_map, coord.apply_symm_apply]
  exact mul_comm _ _

lemma dsmooth : SmoothBoundary (dom : Set (E 1)) := by
  intro x hx
  have hx' : coord x ∈ frontier J := by
    change x ∈ frontier (coord.toHomeomorph ⁻¹' J) at hx
    rw [← coord.toHomeomorph.preimage_frontier] at hx
    exact hx
  rw [frontier_Ioo (by norm_num : (0 : ℝ) < L)] at hx'
  have hz (r : ℝ) (hr : r ≠ 0) : coord.symm r ≠ 0 := by simpa using hr
  rcases hx' with hx0 | hxL
  · let s := coord ⁻¹' Iio L
    let e := OpenPartialHomeomorph.ofSet s (isOpen_Iio.preimage coord.continuous)
    refine ⟨e, coord.symm 1, ?_, hz 1 one_ne_zero, contDiff_id.contDiffOn, contDiff_id.contDiffOn, ?_⟩
    · show coord x < L
      rw [show coord x = 0 from hx0]
      norm_num
    · change id '' (coord ⁻¹' J ∩ s) = {y ∈ s | 0 < inner ℝ (coord.symm 1) y}
      rw [image_id]
      ext y
      simp only [s, mem_inter_iff, mem_preimage, mem_Ioo, mem_Iio, mem_ofPred_eq, inner_coord, one_mul]
      tauto
  · have hxL' : coord x = L := by simpa using hxL
    let s := coord ⁻¹' Ioi (0 : ℝ)
    let t := coord ⁻¹' Ioi (-L)
    let h := Homeomorph.addRight (-coord.symm L)
    have he : h '' s = t := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        change -L < coord (z + -coord.symm L)
        simp only [map_add, map_neg, coord.apply_symm_apply]
        exact lt_add_of_pos_left _ hz
      · intro hy
        refine ⟨y + coord.symm L, ?_, ?_⟩
        · change 0 < coord (y + coord.symm L)
          simp only [map_add, coord.apply_symm_apply]
          change -L < coord y at hy
          linarith
        · change y + coord.symm L + -coord.symm L = y
          abel
    let e := h.toOpenPartialHomeomorphOfImageEq s (isOpen_Ioi.preimage coord.continuous) t he
    refine ⟨e, coord.symm (-1), ?_, hz (-1) (by norm_num), ?_, ?_, ?_⟩
    · change 0 < coord x
      rw [hxL']; norm_num
    · exact (contDiff_id.add contDiff_const).contDiffOn
    · exact (contDiff_id.sub contDiff_const).contDiffOn
    · change h '' ((coord ⁻¹' J) ∩ s) = {y ∈ t | 0 < inner ℝ (coord.symm (-1)) y}
      ext y
      constructor
      · rintro ⟨z, ⟨hz, _⟩, rfl⟩
        change 0 < coord z ∧ coord z < L at hz
        change -L < coord (z + -coord.symm L) ∧ 0 < inner ℝ (coord.symm (-1)) (z + -coord.symm L)
        rw [inner_coord, map_add, map_neg, coord.apply_symm_apply]
        constructor <;> linarith [hz.1, hz.2]
      · rintro ⟨hy, hy'⟩
        change -L < coord y at hy
        rw [inner_coord] at hy'
        refine ⟨y + coord.symm L, ⟨?_, ?_⟩, ?_⟩
        · change 0 < coord (y + coord.symm L) ∧ coord (y + coord.symm L) < L
          rw [map_add, coord.apply_symm_apply]
          constructor <;> linarith
        · change 0 < coord (y + coord.symm L)
          rw [map_add, coord.apply_symm_apply]
          linarith
        · change y + coord.symm L + -coord.symm L = y
          abel

lemma measure_coord : MeasurePreserving coord (domainMeasure dom) μ :=
  coord.measurePreserving.restrict_preimage (s := J) measurableSet_Ioo
lemma measure_inv : MeasurePreserving coord.symm μ (domainMeasure dom) :=
  MeasurePreserving.symm coord.toMeasurableEquiv measure_coord
lemma int_coord (f : E 1 → ℝ) :
    (∫ x, f x ∂(domainMeasure dom)) = ∫ s, f (coord.symm s) ∂μ := by
  rw [← measure_coord.map_eq]
  change _ = ∫ s, f (coord.toMeasurableEquiv.symm s) ∂(Measure.map coord.toMeasurableEquiv (domainMeasure dom))
  rw [integral_map_equiv]
  simp
lemma pull {P : E 1 → Prop} (h : ∀ᵐ x ∂(domainMeasure dom), P x) : ∀ᵐ x ∂μ, P (coord.symm x) :=
  measure_inv.quasiMeasurePreserving.ae h
lemma push {P : ℝ → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂(domainMeasure dom), P (coord x) :=
  measure_coord.quasiMeasurePreserving.ae h

lemma int_J {f : ℝ → ℝ} : (∫ x, f x ∂μ) = ∫ x in (0 : ℝ)..L, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ L), integral_Ioc_eq_integral_Ioo]
lemma int_const (a : ℝ) : (∫ _ : ℝ, a ∂μ) = L * a := by
  rw [show (∫ _ : ℝ, a ∂μ) = ∫ _ in J, a from rfl, setIntegral_const]
  simp [Measure.real, Real.volume_Ioo]
lemma intadd {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := integral_add hf hg
lemma intsub {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x - g x ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ := integral_sub hf hg
lemma iu {f : ℝ → ℝ} (h : Integrable f μ) : IntervalIntegrable f volume 0 L := by
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ L), integrableOn_Ioc_iff_integrableOn_Ioo]

structure Rep (f g : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval f 0 L
  diff : ∀ᵐ x ∂μ, HasDerivAt f (g x) x

lemma rep_cont {f g : ℝ → ℝ} (h : Rep f g) : ContinuousOn f K := by
  simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ L)] using h.ac.continuousOn
lemma rep_prim {g : ℝ → ℝ} (h : Integrable g μ) : Rep (fun x => ∫ t in (0 : ℝ)..x, g t) g := by
  have hz : (0 : ℝ) ∈ uIcc 0 L := left_mem_uIcc
  refine ⟨(iu h).absolutelyContinuousOnInterval_intervalIntegral hz, ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(iu h).ae_hasDerivAt_integral] with x hx hxJ
  exact hx (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ L)]; exact Ioo_subset_Icc_self hxJ) _ hz
lemma rep_parts {f g p q : ℝ → ℝ} (hf : Rep f g) (hp : Rep p q) :
    (∫ x, g x * p x + f x * q x ∂μ) = f L * p L - f 0 * p 0 := by
  rw [← hf.ac.integral_deriv_mul_eq_sub hp.ac, ← int_J]
  apply integral_congr_ae
  filter_upwards [hf.diff, hp.diff] with x hx hy
  rw [hx.deriv, hy.deriv]
lemma rep_sub {f g p q : ℝ → ℝ} (hf : Rep f g) (hp : Rep p q) : Rep (fun x => f x-p x) (fun x => g x-q x) := by
  refine ⟨hf.ac.fun_sub hp.ac, ?_⟩
  filter_upwards [hf.diff,hp.diff] with x hx hy using hx.sub hy
lemma rep_shift {f g : ℝ → ℝ} (h : Rep f g) (a : ℝ) : Rep (fun x => a + f x) g := by
  refine ⟨(contDiffOn_const (n := 1)).absolutelyContinuousOnInterval.fun_add h.ac, ?_⟩
  exact h.diff.mono fun _ hx => hx.const_add a
lemma rep_scale {f g : ℝ → ℝ} (h : Rep f g) (a : ℝ) : Rep (fun x => a * f x) (fun x => a * g x) := by
  refine ⟨h.ac.const_mul a, ?_⟩
  exact h.diff.mono fun _ hx => hx.const_mul a
lemma rep_sq {f g : ℝ → ℝ} (h : Rep f g) : Rep (fun x => f x ^ 2) (fun x => 2*f x*g x) := by
  have ha := h.ac.fun_mul h.ac
  refine ⟨by simpa only [pow_two] using ha, ?_⟩
  filter_upwards [h.diff] with x hx
  have hh := hx.mul hx
  change HasDerivAt (fun y => f y * f y) (g x*f x + f x*g x) x at hh
  rw [show g x*f x + f x*g x = 2*f x*g x by ring] at hh
  simpa only [pow_two] using hh
lemma rep_test {p : ℝ → ℝ} (h : ContDiff ℝ ∞ p) : Rep p (deriv p) :=
  ⟨(h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval,
    Filter.Eventually.of_forall fun x => (h.differentiable (by simp) x).hasDerivAt⟩
lemma rep_valueLp {f g : ℝ → ℝ} (h : Rep f g) : MemLp f 2 μ := by
  have hc := rep_cont h
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  refine MemLp.of_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  exact aeJ.mono fun x hx => hC _ ⟨x, Ioo_subset_Icc_self hx, rfl⟩
lemma rep_ftc {f g : ℝ → ℝ} (h : Rep f g) {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≤ y) :
    (∫ t in Ioo x y, g t) = f y - f x := by
  have hsub : uIcc x y ⊆ uIcc (0 : ℝ) L := by
    rw [uIcc_of_le hxy, uIcc_of_le (by norm_num : (0 : ℝ) ≤ L)]
    exact Icc_subset_Icc hx.1 hy.2
  rw [← (h.ac.mono hsub).integral_deriv_eq_sub, intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  have h' : ∀ᵐ t ∂volume.restrict (Ioo x y), HasDerivAt f (g t) t :=
    h.diff.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hx.1 hy.2) le_rfl))
  exact h'.mono fun t ht => ht.deriv.symm

lemma weak_mul_test {f p : ℝ → ℝ} (hf : Integrable f μ) (hp : Continuous p) (hc : HasCompactSupport p) :
    Integrable (fun x => f x * p x) μ := by
  obtain ⟨C,hC⟩ := (isCompact_range_of_support_subset_isCompact hp hc (subset_tsupport p)).isBounded.exists_norm_le
  simpa only [mul_comm] using hf.bdd_mul hp.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hC _ (mem_range_self x))

def WeakR (f g p : ℝ → ℝ) : Prop := (∫ x, f x * deriv p x ∂μ) = -(∫ x, p x * g x ∂μ)
lemma weakR_congr {f g f' g' p : ℝ → ℝ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') : WeakR f g p ↔ WeakR f' g' p := by
  unfold WeakR
  have A : (∫ x, f x * deriv p x ∂μ) = ∫ x, f' x * deriv p x ∂μ := integral_congr_ae (hf.mono fun x hx => by simp only [hx])
  have C : (∫ x, p x * g x ∂μ) = ∫ x, p x * g' x ∂μ := integral_congr_ae (hg.mono fun x hx => by simp only [hx])
  rw [A,C]
lemma weakR_parts {f g p : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hd : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    WeakR f g p ↔ (∫ x, g x * p x + f x * deriv p x ∂μ) = 0 := by
  unfold WeakR
  rw [intadd (weak_mul_test hg hd.continuous hc) (weak_mul_test hf (hd.continuous_deriv (by norm_num)) hc.deriv)]
  simp_rw [mul_comm (g _) (p _)]
  constructor <;> intro h <;> linarith

lemma primitive_test {q : ℝ → ℝ} (hd : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (hs : tsupport q ⊆ J) (hzero : ∫ x, q x = 0) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ tsupport p ⊆ J ∧ deriv p = q := by
  let p (x : ℝ) := ∫ t in (0 : ℝ)..x, q t
  have hd' (x : ℝ) : HasDerivAt p (q x) x := (hd.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hp : deriv p = q := funext fun x => (hd' x).deriv
  have hp' : ContDiff ℝ ∞ p := contDiff_infty_iff_deriv.2 ⟨fun x => (hd' x).differentiableAt, hp ▸ hd⟩
  by_cases he : (tsupport q).Nonempty
  · obtain ⟨a, ha, hmina⟩ := hc.exists_isMinOn he continuous_id.continuousOn
    obtain ⟨b, hb, hmaxb⟩ := hc.exists_isMaxOn he continuous_id.continuousOn
    have hsub : tsupport q ⊆ Icc a b := fun x hx => ⟨hmina hx, hmaxb hx⟩
    have ha0 := (hs ha).1
    have hbL := (hs hb).2
    have hps : tsupport p ⊆ Icc a b := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      by_contra hn
      have hpx : p x = 0 := by
        rcases not_and_or.mp (show ¬(a ≤ x ∧ x ≤ b) from hn) with hxa | hxb
        · calc
            p x = ∫ t in (0 : ℝ)..x, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro y hy
              apply image_eq_zero_of_notMem_tsupport
              intro hy'
              have hay := (hsub hy').1
              rcases mem_uIcc.mp hy with hy | hy <;> linarith [hy.2, lt_of_not_ge hxa]
            _ = 0 := intervalIntegral.integral_zero
        · have hx0 : 0 ≤ x := by linarith [(hsub hb).1, lt_of_not_ge hxb]
          rw [show p x = _ from intervalIntegral.integral_of_le hx0, setIntegral_eq_integral_of_forall_compl_eq_zero, hzero]
          intro y hy
          apply image_eq_zero_of_notMem_tsupport
          intro hy'
          exact hy ⟨ha0.trans_le (hsub hy').1, (hsub hy').2.trans (lt_of_not_ge hxb).le⟩
      exact hx hpx
    exact ⟨p, hp', isCompact_Icc.of_isClosed_subset isClosed_closure hps,
      hps.trans fun x hx => ⟨ha0.trans_le hx.1, hx.2.trans_lt hbL⟩, hp⟩
  · have hz : q = 0 := funext fun x => image_eq_zero_of_notMem_tsupport (fun hx => he ⟨x, hx⟩)
    exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simp [hz]⟩

lemma const_of_weak {f : ℝ → ℝ} (hf : Integrable f μ)
    (h : ∀ p : ℝ → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p → tsupport p ⊆ J → ∫ x, f x * deriv p x ∂μ = 0) :
    ∃ a : ℝ, f =ᵐ[μ] fun _ => a := by
  let D : ContDiffBump (2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let β := D.normed (volume : Measure ℝ)
  have hdβ : ContDiff ℝ ∞ β := D.contDiff_normed
  have hcβ : HasCompactSupport β := D.hasCompactSupport_normed
  have hsβ : tsupport β ⊆ J := by
    rw [D.tsupport_normed_eq]
    intro x hx
    have hh := Metric.mem_closedBall.mp hx
    change |x - 2| ≤ 1 at hh
    obtain ⟨h₁,h₂⟩ := abs_le.mp hh
    exact ⟨by linarith, by linarith⟩
  let a := ∫ x, f x * β x ∂μ
  refine ⟨a, ?_⟩
  have H : ∀ᵐ x ∂μ, x ∈ J → f x - a = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun x => f x - a)
    · exact (hf.sub (integrable_const a)).locallyIntegrable.locallyIntegrableOn J
    intro η hdη hcη hsη
    let A := ∫ x, η x
    let q (x : ℝ) := η x - A * β x
    have hdq : ContDiff ℝ ∞ q := hdη.sub (contDiff_const.mul hdβ)
    have hcq : HasCompactSupport q := hcη.sub (hcβ.mul_left)
    have hsA : tsupport (fun x => A * β x) ⊆ tsupport β := tsupport_mul_subset_right
    have hsq : tsupport q ⊆ J := (tsupport_sub _ _).trans (union_subset hsη (hsA.trans hsβ))
    have hηi : Integrable η volume := hdη.continuous.integrable_of_hasCompactSupport hcη
    have hβi : Integrable β volume := hdβ.continuous.integrable_of_hasCompactSupport hcβ
    have hq : ∫ x, q x = 0 := by
      rw [show q = fun x => η x - A * β x from rfl,
        integral_sub hηi (hβi.const_mul A), integral_const_mul, D.integral_normed, mul_one, sub_self]
    obtain ⟨p, hdp, hcp, hsp, hp⟩ := primitive_test hdq hcq hsq hq
    have hh := h p hdp hcp hsp
    rw [hp] at hh
    have hiη := weak_mul_test hf hdη.continuous hcη
    have hiβ := weak_mul_test hf hdβ.continuous hcβ
    have hηA : ∫ x, η x ∂μ = A := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsη h))
    have heq : ∫ x, f x * η x ∂μ = A * a := by
      rw [show (fun x => f x * q x) = (fun x => f x * η x - A * (f x * β x)) from funext (by intro; dsimp [q]; ring),
        integral_sub hiη (hiβ.const_mul A), integral_const_mul, sub_eq_zero] at hh
      exact hh
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (by simpa only [mul_comm] using hiη) (hηi.restrict.mul_const a), integral_mul_const, hηA,
      show (fun x => η x * f x) = (fun x => f x * η x) from funext (by intro; ring), heq, sub_self]
  filter_upwards [H, aeJ] with x hx hx'
  exact sub_eq_zero.mp (hx hx')

lemma real_weak_iff (f : E 1 → ℝ) (G : E 1 → E 1) (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) :
    WeakGradientTest dom f G (φ ∘ coord) ↔ WeakR (fun s => f (coord.symm s)) (fun s => coord (G (coord.symm s))) φ := by
  have hd (x d : E 1) : fderiv ℝ (φ ∘ coord) x d = deriv φ (coord x) * coord d := by
    rw [((hφ (coord x)).hasDerivAt.hasFDerivAt.comp x coord.toContinuousLinearEquiv.hasFDerivAt).fderiv]
    change coord d * deriv φ (coord x) = _
    ring
  have hi (x d : E 1) : inner ℝ (G x) d = coord (G x) * coord d := by
    rw [← coord.inner_map_map]
    exact mul_comm _ _
  unfold WeakGradientTest WeakR
  simp only [hd, hi, Function.comp_apply, ← mul_assoc, integral_mul_const, ← neg_mul]
  rw [int_coord (fun x => f x * deriv φ (coord x)), int_coord (fun x => φ (coord x) * coord (G x))]
  simp only [coord.apply_symm_apply]
  constructor
  · intro h
    simpa using h (coord.symm 1)
  · intro h d
    rw [h]

noncomputable def uf (u : H1 dom) (x : ℝ) := u.val.1 (coord.symm x)
noncomputable def ug (u : H1 dom) (x : ℝ) := coord (u.val.2 (coord.symm x))
lemma uf_lp (u : H1 dom) : MemLp (uf u) 2 μ := (Lp.memLp _).comp_measurePreserving measure_inv
lemma ug_lp (u : H1 dom) : MemLp (ug u) 2 μ :=
  ((Lp.memLp u.val.2).comp_measurePreserving measure_inv).continuousLinearMap_comp coord.toContinuousLinearEquiv.toContinuousLinearMap
lemma real_weak (u : H1 dom) (φ : ℝ → ℝ) (hd : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ J) : WeakR (uf u) (ug u) φ := by
  have hs' : tsupport (φ ∘ coord) ⊆ (dom : Set (E 1)) :=
    (tsupport_comp_subset_preimage φ coord.continuous).trans (preimage_mono hs)
  let ψ : TestFunction dom ℝ ⊤ := ⟨φ ∘ coord, hd.comp coord.toContinuousLinearEquiv.contDiff, hc.comp_homeomorph coord.toHomeomorph, hs'⟩
  exact (real_weak_iff _ _ _ (hd.differentiable (by simp))).1 (u.property ψ)
lemma φ_rewrite (φ : E 1 → ℝ) : φ = (φ ∘ coord.symm) ∘ coord := by ext x; simp
lemma real_trace (u w : H1 dom) : SameTrace u w ↔
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → WeakR (fun x => uf u x - uf w x) (fun x => ug u x - ug w x) φ := by
  constructor
  · intro h φ hd hc
    let ψ : TestFunction (⊤ : TopologicalSpace.Opens (E 1)) ℝ ⊤ :=
      ⟨φ ∘ coord, hd.comp coord.toContinuousLinearEquiv.contDiff, hc.comp_homeomorph coord.toHomeomorph, subset_univ _⟩
    simpa only [WeakR, uf, ug, map_sub] using (real_weak_iff _ _ _ (hd.differentiable (by simp))).1 (h ψ)
  · intro h φ
    have hd := φ.contDiff.comp coord.symm.toContinuousLinearEquiv.contDiff
    rw [φ_rewrite (⇑φ)]
    apply (real_weak_iff _ _ _ (hd.differentiable (by simp))).2
    simpa only [WeakR, uf, ug, map_sub] using h _ hd (φ.hasCompactSupport.comp_homeomorph coord.symm.toHomeomorph)

lemma exists_rep (u : H1 dom) : ∃ f : ℝ → ℝ, Rep f (ug u) ∧ uf u =ᵐ[μ] f := by
  let P (x : ℝ) := ∫ t in (0 : ℝ)..x, ug u t
  have hgi := (ug_lp u).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hfi := (uf_lp u).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hP : Rep P (ug u) := rep_prim hgi
  have hPi := (rep_valueLp hP).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  obtain ⟨a, ha⟩ := const_of_weak (hfi.sub hPi) (fun p hd hc hs => by
    have hz (x : ℝ) (hx : x ∉ J) : p x = 0 := image_eq_zero_of_notMem_tsupport fun H => hx (hs H)
    have h : WeakR P (ug u) p := (weakR_parts hPi hgi hd hc).2 (by
      rw [rep_parts hP (rep_test hd), hz 0 (by norm_num [J]), hz L (by norm_num [J])]; ring)
    have h' := real_weak u p hd hc hs
    unfold WeakR at h h'
    change (∫ x, (uf u x-P x)*deriv p x ∂μ) = 0
    rw [show (fun x => (uf u x-P x)*deriv p x) = (fun x => uf u x*deriv p x-P x*deriv p x) from funext (by intro; ring),
      intsub (weak_mul_test hfi (hd.continuous_deriv (by norm_num)) hc.deriv)
        (weak_mul_test hPi (hd.continuous_deriv (by norm_num)) hc.deriv), h, h', sub_self])
  refine ⟨_, rep_shift hP a, ?_⟩
  filter_upwards [ha] with x hx
  change uf u x - P x = a at hx
  linarith

lemma endpoints {u w : H1 dom} {f p g q : ℝ → ℝ} (hf : Rep f g) (hp : Rep p q)
    (huf : uf u =ᵐ[μ] f) (hwp : uf w =ᵐ[μ] p) (hug : ug u =ᵐ[μ] g) (hwq : ug w =ᵐ[μ] q) :
    SameTrace u w ↔ f 0 = p 0 ∧ f L = p L := by
  have hz := rep_sub hf hp
  have hfi : MemLp (fun x => f x-p x) 2 μ := (MemLp.ae_eq huf (uf_lp u)).sub (MemLp.ae_eq hwp (uf_lp w))
  have hgi : MemLp (fun x => g x-q x) 2 μ := (MemLp.ae_eq hug (ug_lp u)).sub (MemLp.ae_eq hwq (ug_lp w))
  have H (φ : ℝ → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      WeakR (fun x => uf u x - uf w x) (fun x => ug u x - ug w x) φ ↔
        (f L-p L)*φ L-(f 0-p 0)*φ 0 = 0 := by
    have hf' : (fun x => uf u x - uf w x) =ᵐ[μ] (fun x => f x-p x) := huf.sub hwp
    have hg' : (fun x => ug u x - ug w x) =ᵐ[μ] (fun x => g x-q x) := hug.sub hwq
    rw [weakR_congr hf' hg', weakR_parts (hfi.integrable (by norm_num)) (hgi.integrable (by norm_num)) hd hc,
      rep_parts hz (rep_test hd)]
  rw [real_trace]
  constructor
  · intro h
    let D (a : ℝ) : ContDiffBump a := ⟨1/2, 1, by norm_num, by norm_num⟩
    have one (a : ℝ) : D a a = 1 := (D a).one_of_mem_closedBall (by simp [D])
    have off₀ : D 0 L = 0 := (D 0).zero_of_le_dist (by norm_num [D, Real.dist_eq])
    have off₁ : D L 0 = 0 := (D L).zero_of_le_dist (by norm_num [D, Real.dist_eq])
    have A := (H (D 0) (D 0).contDiff (D 0).hasCompactSupport).1 (h _ (D 0).contDiff (D 0).hasCompactSupport)
    have C := (H (D L) (D L).contDiff (D L).hasCompactSupport).1 (h _ (D L).contDiff (D L).hasCompactSupport)
    rw [one, off₀] at A
    rw [one, off₁] at C
    constructor <;> linarith
  · rintro ⟨h0,h1⟩ φ hd hc
    exact (H φ hd hc).2 (by rw [h0,h1]; ring)

noncomputable def embF {f : ℝ → ℝ} (hf : MemLp f 2 μ) : Lp ℝ 2 (domainMeasure dom) :=
  (hf.comp_measurePreserving measure_coord).toLp (f ∘ coord)
noncomputable def embG {g : ℝ → ℝ} (hg : MemLp g 2 μ) : Lp (E 1) 2 (domainMeasure dom) :=
  ((hg.comp_measurePreserving measure_coord).continuousLinearMap_comp coord.symm.toContinuousLinearEquiv.toContinuousLinearMap).toLp _
lemma embF_ae {f : ℝ → ℝ} (hf : MemLp f 2 μ) : (fun x => embF hf (coord.symm x)) =ᵐ[μ] f := by
  filter_upwards [pull (hf.comp_measurePreserving measure_coord).coeFn_toLp] with x hx
  simpa [Function.comp_def, embF] using hx
lemma embG_ae {g : ℝ → ℝ} (hg : MemLp g 2 μ) : (fun x => coord (embG hg (coord.symm x))) =ᵐ[μ] g := by
  filter_upwards [pull ((hg.comp_measurePreserving measure_coord).continuousLinearMap_comp coord.symm.toContinuousLinearEquiv.toContinuousLinearMap).coeFn_toLp] with x hx
  simpa [Function.comp_def, embG] using congrArg coord hx
noncomputable def mkH {f g : ℝ → ℝ} (hg : MemLp g 2 μ) (hr : Rep f g) : H1 dom := by
  let hf := rep_valueLp hr
  refine ⟨⟨embF hf, embG hg⟩, fun φ => ?_⟩
  have hd := φ.contDiff.comp coord.symm.toContinuousLinearEquiv.contDiff
  rw [φ_rewrite (⇑φ)]
  apply (real_weak_iff _ _ _ (hd.differentiable (by simp))).2
  apply (weakR_congr (embF_ae hf) (embG_ae hg)).2
  apply (weakR_parts (hf.integrable (by norm_num)) (hg.integrable (by norm_num)) hd
    (φ.hasCompactSupport.comp_homeomorph coord.symm.toHomeomorph)).2
  have hz (x : ℝ) (hx : x ∉ J) : φ (coord.symm x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun H => hx (by simpa [dom] using φ.tsupport_subset H)
  rw [rep_parts hr (rep_test hd)]
  change f L * φ (coord.symm L) - f 0 * φ (coord.symm 0) = 0
  rw [hz 0 (by norm_num [J]), hz L (by norm_num [J])]
  ring
lemma mkF_ae {f g : ℝ → ℝ} (hg : MemLp g 2 μ) (hr : Rep f g) : uf (mkH hg hr) =ᵐ[μ] f := embF_ae (rep_valueLp hr)
lemma mkG_ae {f g : ℝ → ℝ} (hg : MemLp g 2 μ) (hr : Rep f g) : ug (mkH hg hr) =ᵐ[μ] g := embG_ae hg

lemma integrable_mul_two {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ := by
  have hh := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine hh.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]
lemma bounded_times {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ≤ 1) : Integrable (fun x => f x * g x ^ 2) μ := by
  have h : ∀ᵐ x ∂μ, ‖g x ^ 2‖ ≤ (1 : ℝ) := hb.mono fun x hx => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ hx.1 hx.2 2).trans (by norm_num)
  simpa only [mul_comm, Pi.pow_apply] using hf.bdd_mul (hg.pow 2) h
noncomputable def energy (g v q : ℝ → ℝ) : ℝ := ∫ x, g x ^ 2 * v x ^ 2 + (q x ^ 2 + (1 - v x) ^ 2) ∂μ
lemma esplit {g v q : ℝ → ℝ} (hg : MemLp g 2 μ) (hv : MemLp v 2 μ) (hq : MemLp q 2 μ)
    (hb : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ 1) : energy g v q =
    (∫ x, g x ^ 2 * v x ^ 2 ∂μ) + (∫ x, q x ^ 2 + (1-v x)^2 ∂μ) :=
  intadd (bounded_times hg.integrable_sq hv.aestronglyMeasurable hb)
    (hq.integrable_sq.add ((memLp_const (1 : ℝ)).sub hv).integrable_sq)
lemma energy_int {g v q : ℝ → ℝ} (hg : MemLp g 2 μ) (hv : MemLp v 2 μ) (hq : MemLp q 2 μ)
    (hb : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ 1) : Integrable (fun x => g x^2 * v x^2 + (q x^2 + (1-v x)^2)) μ :=
  (bounded_times hg.integrable_sq hv.aestronglyMeasurable hb).add (hq.integrable_sq.add ((memLp_const (1 : ℝ)).sub hv).integrable_sq)
lemma energy_congr {g v q g' v' q' : ℝ → ℝ} (hg : g =ᵐ[μ] g') (hv : v =ᵐ[μ] v') (hq : q =ᵐ[μ] q') : energy g v q = energy g' v' q' := by
  apply integral_congr_ae
  filter_upwards [hg,hv,hq] with x hx hy hz
  rw [hx,hy,hz]

def Adm (v : H1 dom) : Prop := ∀ᵐ x ∂μ, 0 ≤ uf v x ∧ uf v x ≤ 1
noncomputable def costs (u : H1 dom) : Set ℝ := {r | ∃ v : H1 dom, Adm v ∧ r = energy (ug u) (uf v) (ug v)}
lemma F_costs (u : H1 dom) : F u = sInf (costs u) := by
  unfold F costs
  congr 1
  ext r
  have H (v : H1 dom) : Adm v ↔ ∀ᵐ x ∂(domainMeasure dom), 0 ≤ v.val.1 x ∧ v.val.1 x ≤ 1 := by
    constructor
    · intro h
      simpa only [uf, coord.symm_apply_apply] using push h
    · exact pull
  have hsq (x : E 1) : (coord x)^2 = ‖x‖^2 := by rw [← coord.norm_map, Real.norm_eq_abs, sq_abs]
  have Eeq (v : H1 dom) (hv : Adm v) : energy (ug u) (uf v) (ug v) =
      (∫ x, ‖u.val.2 x‖ ^ 2 * (v.val.1 x) ^ 2 ∂(domainMeasure dom)) +
      (∫ x, ‖v.val.2 x‖ ^ 2 + (1-v.val.1 x)^2 ∂(domainMeasure dom)) := by
    rw [esplit (ug_lp u) (uf_lp v) (ug_lp v) hv, int_coord, int_coord]
    simp only [ug, uf, hsq]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,(H v).2 hv,(Eeq v ((H v).2 hv)).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,(H v).1 hv,Eeq v hv⟩
lemma costs_bdd (u : H1 dom) : BddBelow (costs u) := by
  refine ⟨0, ?_⟩
  rintro r ⟨v,_,rfl⟩
  apply integral_nonneg
  intro x
  positivity
lemma F_le (u v : H1 dom) (h : Adm v) : F u ≤ energy (ug u) (uf v) (ug v) := by
  rw [F_costs]
  exact csInf_le (costs_bdd u) ⟨v,h,rfl⟩

lemma quad_identity (v : ℝ) : k^2 * v^2 + (1-v)^2 = b0 + (1+k^2)*(v-c)^2 := by norm_num [k,c,b0]; ring
lemma algebra_boot (g v q z : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    b0 + (v-c)^2 + q^2/2 + 2*k*(v^2*(g-k) + z*(2*v*q)) - z^2 ≤ g^2*v^2+(q^2+(1-v)^2) := by
  have A := mul_nonneg (sq_nonneg v) (sq_nonneg (g-k))
  have D := mul_nonneg (sq_nonneg k) (sq_nonneg (v-c))
  have Z : (1/4 : ℝ) * z * v * q ≤ z^2 + q^2/2 := by
    by_cases hz : 0 ≤ z*q
    · have H := mul_nonneg (sub_nonneg.mpr hv') hz
      nlinarith [sq_nonneg (z-q), sq_nonneg z, sq_nonneg q]
    · have H := mul_nonpos_of_nonneg_of_nonpos hv (le_of_not_ge hz)
      nlinarith [sq_nonneg z, sq_nonneg q]
  have Q := quad_identity v
  norm_num [k,c,b0] at A D Q ⊢
  nlinarith only [A,D,Z,Q]
lemma algebra_strong (g v : ℝ) (hv : 1/2 ≤ v) (hv' : v ≤ 1) :
    b0 + 2*k*c^2*(g-k) + (g-k)^2/8 ≤ g^2*v^2+(1-v)^2 := by
  have Q : 0 ≤ (v^2 - 1/4)*(g-k)^2 := mul_nonneg (by nlinarith [mul_nonneg (show 0 ≤ v-1/2 by linarith) (show 0 ≤ v+1/2 by linarith)]) (sq_nonneg _)
  have D := mul_nonneg (sq_nonneg k) (sq_nonneg (v-c))
  let p := (v-c)*(g-k)
  have S : -(v-c)^2/8 - (g-k)^2/8 ≤ 2*k*(v+c)*p := by
    by_cases hp : 0 ≤ p
    · have H : 0 ≤ 2*k*(v+c)*p := by dsimp [k,c] at *; positivity
      exact le_trans (by nlinarith only [sq_nonneg (v-c), sq_nonneg (g-k)]) H
    · have H := mul_nonneg (show 0 ≤ (1/4 : ℝ) - 2*k*(v+c) by norm_num [k,c]; linarith) (neg_nonneg.mpr (le_of_not_ge hp))
      have S := sq_nonneg ((v-c)+(g-k))
      norm_num [p,k,c] at H S ⊢
      nlinarith only [H, S]
  have A := quad_identity v
  have V := sq_nonneg (v-c)
  norm_num [p,k,c,b0] at Q D S A V ⊢
  nlinarith only [Q,D,S,A,V]

lemma estimate_boot {g v q z : ℝ → ℝ} (hg : MemLp g 2 μ) (hv : MemLp v 2 μ) (hq : MemLp q 2 μ)
    (hz : MemLp z 2 μ) (hb : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ 1)
    (hparts : ∫ x, v x ^ 2 * (g x-k) + z x * (2*v x*q x) ∂μ = 0) :
    B + (∫ x, (v x-c)^2 ∂μ) + (∫ x, q x^2 ∂μ)/2 - (∫ x, z x^2 ∂μ) ≤ energy g v q := by
  have hvi : Integrable (fun x => (v x-c)^2) μ := (hv.sub (memLp_const c)).integrable_sq
  have hlin : Integrable (fun x => v x ^ 2 * (g x-k) + z x * (2*v x*q x)) μ := by
    apply Integrable.add
    · have hh : Integrable (fun x => g x-k) μ := (hg.sub (memLp_const k)).integrable (by norm_num)
      simpa only [mul_comm] using bounded_times hh hv.aestronglyMeasurable hb
    · apply integrable_mul_two hz
      refine MemLp.of_le (hq.const_mul (2 : ℝ)) ((hv.aestronglyMeasurable.const_mul (2 : ℝ)).mul hq.aestronglyMeasurable) ?_
      filter_upwards [hb] with x hx
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) hx.2
  have h1 : Integrable (fun _ : ℝ => b0) μ := integrable_const b0
  have h2 : Integrable (fun x => q x^2/2) μ := hq.integrable_sq.div_const 2
  have h3 : Integrable (fun x => 2*k*(v x^2*(g x-k)+z x*(2*v x*q x))) μ := hlin.const_mul _
  have hm := integral_mono_ae ((((h1.add hvi).add h2).add h3).sub hz.integrable_sq)
    (energy_int hg hv hq hb) (hb.mono fun x hx => algebra_boot (g x) (v x) (q x) (z x) hx.1 hx.2)
  have A := intsub (((h1.add hvi).add h2).add h3) hz.integrable_sq
  have C := intadd ((h1.add hvi).add h2) h3
  have D := intadd (h1.add hvi) h2
  simp only [Pi.add_apply, Pi.sub_apply] at hm A C D
  rw [A,C,D,intadd h1 hvi, integral_const_mul, hparts, mul_zero, add_zero,
    integral_div 2 (fun x => q x^2), int_const b0] at hm
  exact hm
lemma estimate_strong {g v q : ℝ → ℝ} (hg : MemLp g 2 μ) (hv : MemLp v 2 μ) (hq : MemLp q 2 μ)
    (hb : ∀ᵐ x ∂μ, 1/2 ≤ v x ∧ v x ≤ 1) (hgmean : ∫ x, g x-k ∂μ = 0) :
    B + (∫ x, (g x-k)^2 ∂μ)/8 ≤ energy g v q := by
  have hd := hg.sub (memLp_const k)
  have hi : Integrable (fun x => (g x-k)^2/8) μ := hd.integrable_sq.div_const _
  have hl : Integrable (fun x => 2*k*c^2*(g x-k)) μ := (hd.integrable (by norm_num)).const_mul _
  have hm := integral_mono_ae (((integrable_const b0).add hl).add hi)
    (energy_int hg hv hq (hb.mono fun x hx => ⟨by linarith [hx.1],hx.2⟩))
    (hb.mono fun x hx => by
      simp only [Pi.add_apply]
      linarith only [algebra_strong (g x) (v x) hx.1 hx.2, sq_nonneg (q x)])
  have A := intadd ((integrable_const b0).add hl) hi
  simp only [Pi.add_apply] at hm A
  rw [A, intadd (integrable_const b0) hl, integral_const_mul, hgmean, mul_zero, add_zero,
    integral_div 8 (fun x => (g x-k)^2), int_const b0] at hm
  exact hm

lemma rep_l1_bound {v q : ℝ → ℝ} (h : Rep v q) (hq : Integrable q μ) {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    |v y - v x| ≤ ∫ t, |q t| ∂μ := by
  have H (x y : ℝ) (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≤ y) : |v y - v x| ≤ ∫ t, |q t| ∂μ := by
    rw [← rep_ftc h hx hy hxy, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hq.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall (Ioo_subset_Ioo hx.1 hy.2)))
  rcases le_total x y with hxy | hyx
  · exact H x y hx hy hxy
  · rw [abs_sub_comm]
    exact H y x hy hx hyx
lemma phase_good {v q : ℝ → ℝ} (hv : Rep v q) (hq : MemLp q 2 μ)
    (hh : (∫ x, (v x-c)^2 ∂μ) + (∫ x, q x^2 ∂μ)/2 ≤ 2*δ) : ∀ x ∈ K, 1/2 ≤ v x := by
  have hq0 : 0 ≤ ∫ x, q x^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hv0 : 0 ≤ ∫ x, (v x-c)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hq' : (∫ x, q x^2 ∂μ) ≤ 4*δ := by norm_num [δ] at hh ⊢; linarith
  have hi := hq.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hq'' : (∫ x, |q x| ∂μ) ≤ 1/16 := by
    have hbound (x : ℝ) : |q x| ≤ 8192*q x^2 + 1/32768 := by
      nlinarith only [sq_nonneg (128 * |q x| - 1/128), sq_abs (q x)]
    have hint : Integrable (fun x => 8192*q x^2 + 1/32768) μ := (hq.integrable_sq.const_mul _).add (integrable_const _)
    have H := integral_mono (by simpa only [Real.norm_eq_abs] using hi.norm) hint hbound
    rw [intadd (hq.integrable_sq.const_mul 8192) (integrable_const (1/32768 : ℝ)), integral_const_mul, int_const] at H
    norm_num [δ] at hq'
    linarith [H, hq']
  intro x hx
  by_contra! hn
  have hi' : Integrable (fun x => (v x-c)^2) μ := ((rep_valueLp hv).sub (memLp_const c)).integrable_sq
  have hm : (∫ _ : ℝ, (1/16 : ℝ) ∂μ) ≤ ∫ y, (v y-c)^2 ∂μ := by
    refine integral_mono_ae (integrable_const _) hi' ?_
    filter_upwards [aeJ] with y hy
    have H := (rep_l1_bound hv hi hx (Ioo_subset_Icc_self hy)).trans hq''
    have hnc : v y - c ≤ -1/4 := by norm_num [c] at *; linarith [(abs_le.mp H).2]
    nlinarith [mul_nonneg (show 0 ≤ -(v y - c) - 1/4 by linarith) (show 0 ≤ -(v y - c) + 1/4 by linarith)]
  rw [int_const] at hm
  norm_num [δ] at hh
  linarith

noncomputable def step (a b : ℝ) : ℝ → ℝ := (Ioc a b).indicator (fun _ => 1)
noncomputable def ramp (a b x : ℝ) := ∫ t in (0 : ℝ)..x, step a b t
lemma step_lp (a b : ℝ) : MemLp (step a b) 2 μ := by
  refine MemLp.of_bound (((measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))).indicator measurableSet_Ioc).aestronglyMeasurable) 1 ?_
  apply Filter.Eventually.of_forall
  intro x
  by_cases h : x ∈ Ioc a b <;> simp [step, h]
lemma ramp_rep (a b : ℝ) : Rep (ramp a b) (step a b) := rep_prim ((step_lp a b).integrable (by norm_num))
lemma ramp_formula {a b x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : ramp a b x = max 0 (min x b-a) := by
  unfold ramp step
  rw [intervalIntegral.integral_of_le hx, setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal', max_eq_right ha, max_comm]
lemma int_step (a b : ℝ) (ha : 0 ≤ a) (hb : b < L) (hab : a ≤ b) : (∫ x, step a b x ∂μ) = b-a := by
  have hs : Ioc a b ⊆ J := fun x hx => ⟨ha.trans_lt hx.1,hx.2.trans_lt hb⟩
  change (∫ x in J, step a b x) = _
  rw [step, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hs, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

lemma affine_rep : Rep (fun x => k*x) (fun _ => k) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => k*x) := contDiff_const.mul contDiff_id
  refine ⟨(rep_test h).ac, ?_⟩
  exact Filter.Eventually.of_forall fun x => by simpa using (hasDerivAt_id x).const_mul k
lemma flat_rep : Rep (fun _ => c) (fun _ => 0) := by
  refine ⟨(rep_test (p := fun _ => c) contDiff_const).ac, Filter.Eventually.of_forall fun x => hasDerivAt_const x c⟩
noncomputable def firstU := mkH (memLp_const k) affine_rep
noncomputable def phaseC := mkH (memLp_const 0) flat_rep
noncomputable def secondU := mkH ((step_lp 0 1).const_mul 64) (rep_scale (ramp_rep 0 1) 64)
noncomputable def phaseR := mkH (step_lp 1 2) (ramp_rep 1 2)

lemma firstFa : uf firstU =ᵐ[μ] fun x => k*x := mkF_ae _ _
lemma firstGa : ug firstU =ᵐ[μ] fun _ => k := mkG_ae _ _
lemma secondFa : uf secondU =ᵐ[μ] fun x => 64*ramp 0 1 x := mkF_ae _ _
lemma secondGa : ug secondU =ᵐ[μ] fun x => 64*step 0 1 x := mkG_ae _ _
lemma phaseCFa : uf phaseC =ᵐ[μ] fun _ => c := mkF_ae _ _
lemma phaseCGa : ug phaseC =ᵐ[μ] (fun _ => 0) := mkG_ae _ _
lemma phaseRFa : uf phaseR =ᵐ[μ] ramp 1 2 := mkF_ae _ _
lemma phaseRGa : ug phaseR =ᵐ[μ] step 1 2 := mkG_ae _ _
lemma phase_adm : Adm phaseC := phaseCFa.mono fun x hx => by rw [hx]; norm_num [c]
lemma costs_ne (u : H1 dom) : (costs u).Nonempty := ⟨_,phaseC,phase_adm,rfl⟩
lemma first_energy : F firstU ≤ B := by
  refine (F_le firstU phaseC phase_adm).trans ?_
  rw [energy_congr firstGa phaseCFa phaseCGa, energy]
  change (∫ _ : ℝ, k^2*c^2 + ((0:ℝ)^2+(1-c)^2) ∂μ) ≤ B
  rw [int_const]
  norm_num [k,c,b0,B]
lemma second_trace : SameTrace secondU firstU := by
  apply (endpoints (rep_scale (ramp_rep 0 1) 64) affine_rep secondFa firstFa secondGa firstGa).2
  rw [ramp_formula (by norm_num) (by norm_num : (0 : ℝ) ≤ 0), ramp_formula (by norm_num) (by norm_num : (0 : ℝ) ≤ L)]
  norm_num [k]
lemma ramp_bounds {x : ℝ} (hx : x ∈ J) : 0 ≤ ramp 1 2 x ∧ ramp 1 2 x ≤ 1 := by
  rw [ramp_formula (by norm_num) hx.1.le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [min_le_right x (2 : ℝ)])⟩
lemma second_energy : F secondU ≤ 3 := by
  have hB : ∀ᵐ x ∂μ, 0 ≤ ramp 1 2 x ∧ ramp 1 2 x ≤ 1 := aeJ.mono fun x hx => ramp_bounds hx
  have hA : Adm phaseR := by filter_upwards [phaseRFa,hB] with x h hx; rwa [h]
  refine (F_le secondU phaseR hA).trans ?_
  rw [energy_congr secondGa phaseRFa phaseRGa]
  have hE := energy_int ((step_lp 0 1).const_mul 64) (rep_valueLp (ramp_rep 1 2)) (step_lp 1 2) hB
  have hi (a b : ℝ) := (step_lp a b).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  calc
    energy (fun x => 64*step 0 1 x) (ramp 1 2) (step 1 2) ≤ ∫ x, step 1 2 x + step 0 2 x ∂μ := by
      refine integral_mono_ae hE ((hi 1 2).add (hi 0 2)) ?_
      filter_upwards [aeJ] with x hx
      have hr := ramp_bounds hx
      by_cases h1 : x ≤ 1
      · have r0 : ramp 1 2 x = 0 := by rw [ramp_formula (by norm_num) hx.1.le, max_eq_left]; linarith [min_le_left x (2 : ℝ)]
        simp [r0, step, mem_Ioc, hx.1, h1, not_lt_of_ge h1, h1.trans (by norm_num : (1 : ℝ) ≤ 2)]
      · by_cases h2 : x ≤ 2
        · have hr' : (1-ramp 1 2 x)^2 ≤ 1 := by nlinarith [mul_nonneg hr.1 (show 0 ≤ 2-ramp 1 2 x by linarith [hr.2])]
          simpa [step, mem_Ioc, hx.1, h1, h2, lt_of_not_ge h1] using hr'
        · have r1 : ramp 1 2 x = 1 := by rw [ramp_formula (by norm_num) hx.1.le, min_eq_right (le_of_not_ge h2)]; norm_num
          simp [r1, step, mem_Ioc, h1, h2]
    _ = 3 := by rw [intadd (hi 1 2) (hi 0 2), int_step 1 2 (by norm_num) (by norm_num) (by norm_num), int_step 0 2 (by norm_num) (by norm_num) (by norm_num)]; norm_num

noncomputable def dSq (u : H1 dom) := ‖u.val.1 - firstU.val.1‖ ^ 2
lemma lpsq (a : Lp ℝ 2 (domainMeasure dom)) : (∫ x, (a x)^2 ∂(domainMeasure dom)) = ‖a‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [pow_two]
lemma dSq_real {u : H1 dom} {f : ℝ → ℝ} (hf : uf u =ᵐ[μ] f) : dSq u = ∫ x, (f x-k*x)^2 ∂μ := by
  rw [dSq, ← lpsq, int_coord]
  apply integral_congr_ae
  filter_upwards [pull (Lp.coeFn_sub u.val.1 firstU.val.1), hf, firstFa] with x hx hf' hw'
  change (u.val.1 - firstU.val.1) (coord.symm x) = uf u x - uf firstU x at hx
  rw [hx,hf',hw']
lemma second_pos : 0 < dSq secondU := by
  rw [dSq_real secondFa]
  apply lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) (Ne.symm ?_)
  intro h
  have hi : Integrable (fun x => (64*ramp 0 1 x-k*x)^2) μ :=
    ((rep_valueLp (rep_scale (ramp_rep 0 1) 64)).sub (rep_valueLp affine_rep)).integrable_sq
  have hh := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg (64*ramp 0 1 x-k*x)) hi).1 h
  have hsub : Ioo (2 : ℝ) 3 ⊆ J := Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hv : ∀ᵐ x ∂volume.restrict (Ioo (2 : ℝ) 3), False := by
    filter_upwards [hh.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)), ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 2 3) measurableSet_Ioo] with x hx hm
    have hx0 : 0 ≤ x := by linarith [hm.1]
    have h1 : 1 ≤ x := by linarith [hm.1]
    change (64*ramp 0 1 x-k*x)^2 = 0 at hx
    rw [ramp_formula (by norm_num) hx0, min_eq_right h1] at hx
    have hx' := sq_eq_zero_iff.mp hx
    norm_num [k] at hx'
    linarith [hm.2]
  rw [ae_iff] at hv
  simp [Measure.restrict_apply, Real.volume_Ioo] at hv <;> norm_num at hv

lemma no_nearby (u : H1 dom) (hu : SameTrace u firstU) (hF : F u ≤ B)
    (hd : dSq u ≤ δ) : dSq u = 0 := by
  obtain ⟨f,hf,huf⟩ := exists_rep u
  have hbd := (endpoints hf affine_rep huf firstFa Filter.EventuallyEq.rfl firstGa).1 hu
  let z (x : ℝ) := f x-k*x
  have hz : Rep z (fun x => ug u x-k) := rep_sub hf affine_rep
  have hz0 : z 0 = 0 := by dsimp [z]; exact sub_eq_zero.mpr hbd.1
  have hzL : z L = 0 := by dsimp [z]; exact sub_eq_zero.mpr hbd.2
  have hmean : ∫ x, ug u x-k ∂μ = 0 := by rw [rep_ftc hz zeroK lastK (by norm_num), hzL, hz0, sub_self]
  let S := ∫ x, (ug u x-k)^2 ∂μ
  by_contra hn
  have hS : 0 < S := by
    refine lt_of_le_of_ne (integral_nonneg (fun x => sq_nonneg _)) (Ne.symm ?_)
    intro he
    have hi := ((ug_lp u).sub (memLp_const k)).integrable_sq
    have hg := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg (ug u x-k)) hi).1 he
    have hg' : (fun x => ug u x-k) =ᵐ[μ] (fun _ => 0) := hg.mono fun x hx => sq_eq_zero_iff.mp hx
    have hall (x : ℝ) (hx : x ∈ K) : z x = 0 := by
      have hg'' := hg'.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hx.2) le_rfl))
      have hh := rep_ftc hz zeroK hx hx.1
      rw [integral_eq_zero_of_ae hg'', hz0, sub_zero] at hh
      exact hh.symm
    apply hn
    rw [dSq_real huf]
    exact integral_eq_zero_of_ae (aeJ.mono fun x hx => by change z x ^ 2 = 0; simp [hall x (Ioo_subset_Icc_self hx)])
  have hd' : (∫ x, z x ^ 2 ∂μ) ≤ δ := by simpa only [dSq_real huf, z] using hd
  have heps : 0 < min δ (S/8) := lt_min (by norm_num [δ]) (by positivity)
  rw [F_costs] at hF
  obtain ⟨r,⟨v,hv,rfl⟩,hr⟩ := exists_lt_of_csInf_lt (costs_ne u) (hF.trans_lt (lt_add_of_pos_right B heps))
  obtain ⟨p,hp,hvp⟩ := exists_rep v
  rw [energy_congr Filter.EventuallyEq.rfl hvp Filter.EventuallyEq.rfl] at hr
  have hb : ∀ᵐ x ∂μ, 0 ≤ p x ∧ p x ≤ 1 := by filter_upwards [hv,hvp] with x hx hy; simpa only [← hy] using hx
  have hparts : ∫ x, p x ^ 2 * (ug u x-k) + z x * (2*p x*ug v x) ∂μ = 0 := by
    simpa only [mul_comm (p _ ^ 2), hzL, hz0, zero_mul, sub_zero] using rep_parts hz (rep_sq hp)
  have e1 := estimate_boot (ug_lp u) (rep_valueLp hp) (ug_lp v) (rep_valueLp hz) hb hparts
  have e2 := (hr.trans_le (add_le_add_right (min_le_left δ (S/8)) B)).le
  have hsmall : (∫ x, (p x-c)^2 ∂μ) + (∫ x, ug v x^2 ∂μ)/2 ≤ 2*δ := by
    norm_num [δ] at e2 hd' ⊢
    linarith only [e1,e2,hd']
  have hlo := phase_good hp (ug_lp v) hsmall
  have hgood : ∀ᵐ x ∂μ, 1/2 ≤ p x ∧ p x ≤ 1 := by
    filter_upwards [aeJ,hb] with x hx hx' using ⟨hlo x (Ioo_subset_Icc_self hx),hx'.2⟩
  have e3 := estimate_strong (ug_lp u) (rep_valueLp hp) (ug_lp v) hgood hmean
  exact (not_lt_of_ge e3) (hr.trans_le (add_le_add_right (min_le_right δ (S/8)) B))

end SobolevPathCounter

open SobolevPathCounter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225285.main) := by
  intro h
  have htr : OMA.S_mo_225285.SameTrace firstU firstU := by
    intro φ d
    simp
  obtain ⟨a,h0,h1,ht,hc,hF⟩ := h 1 (by norm_num) dom dbounded dsmooth firstU firstU secondU htr second_trace
  let D (t : unitInterval) := dSq (a t)
  have hD : Continuous D := (hc.sub continuous_const).norm.pow 2
  have hD0 : D 0 = 0 := by simp [D,dSq,h0]
  have hD1 : D 1 = dSq secondU := by simp [D,h1]
  let e := min δ (D 1) / 2
  have ep : 0 < e := div_pos (lt_min (by norm_num [δ]) (hD1 ▸ second_pos)) (by norm_num)
  have ed : e < δ := (half_lt_self (lt_min (by norm_num [δ]) (hD1 ▸ second_pos))).trans_le (min_le_left _ _)
  have e1 : e < D 1 := (half_lt_self (lt_min (by norm_num [δ]) (hD1 ▸ second_pos))).trans_le (min_le_right _ _)
  obtain ⟨t,hDt⟩ := intermediate_value_univ (0 : unitInterval) 1 hD ⟨hD0.symm ▸ ep.le, e1.le⟩
  have ht0 : t ≠ 0 := by intro H; rw [H,hD0] at hDt; exact ep.ne' hDt.symm
  have ht1 : t ≠ 1 := by intro H; rw [H] at hDt; exact e1.ne hDt.symm
  have hti : (t : ℝ) ∈ Set.Ioo 0 1 := ⟨lt_of_le_of_ne t.property.1 (Ne.symm (unitInterval.coe_ne_zero.mpr ht0)), lt_of_le_of_ne t.property.2 (unitInterval.coe_ne_one.mpr ht1)⟩
  have hf : OMA.S_mo_225285.F (a t) ≤ B := (hF t hti).trans (max_le first_energy (second_energy.trans (by norm_num [B,b0])))
  have hd : dSq (a t) ≤ δ := by change D t ≤ δ; rw [hDt]; exact ed.le
  have hz : D t = 0 := no_nearby (a t) (ht t hti) hf hd
  exact ep.ne' (hDt.symm.trans hz)
