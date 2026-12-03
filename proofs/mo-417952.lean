import OMAStatements.S_mo_417952

open OMA.S_mo_417952 Set Filter
open scoped Topology ComplexConjugate
namespace OMA.FiberProof
abbrev D := Metric.ball (0 : ℂ) 1
abbrev A := ↥HInfinity
abbrev X := ↥(WeakDual.characterSpace ℂ A)

lemma disc_mem (w : Complex.UnitDisc) : (w : ℂ) ∈ D := by
  simpa [Metric.mem_ball, dist_zero_right] using Complex.UnitDisc.norm_lt_one w

lemma closedAlg : IsClosed (HInfinity : Set (BoundedContinuousFunction Complex.UnitDisc ℂ)) := by
  apply isClosed_of_closure_subset
  intro f hf
  obtain ⟨g, hg, ht⟩ := mem_closure_iff_seq_limit.mp hf
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht
  let q : ℂ → Complex.UnitDisc := fun w => if h : ‖w‖ < 1 then Complex.UnitDisc.mk w h else 0
  have hq (w : ℂ) (hw : w ∈ D) : ((q w : Complex.UnitDisc) : ℂ) = w := by
    have h : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    simp [q, h]
  refine ⟨fun w => f (q w), ?_, fun w => ?_⟩
  · have huni : TendstoUniformlyOn (fun n w => g n (q w)) (fun w => f (q w)) atTop D := by
      rw [Metric.tendstoUniformlyOn_iff]
      rw [Metric.tendstoUniformly_iff] at hu
      intro ε hε
      filter_upwards [hu ε hε] with n hn w hw
      exact hn (q w)
    apply huni.tendstoLocallyUniformlyOn.differentiableOn _ Metric.isOpen_ball
    filter_upwards with n
    obtain ⟨G, hG, heq⟩ := hg n
    exact hG.congr (fun w hw => by simpa only [hq w hw] using (heq (q w)).symm)
  · exact congrArg f (Complex.UnitDisc.coe_injective (hq w (disc_mem w)))

instance completeA : CompleteSpace A := closedAlg.completeSpace_coe

lemma char_cont (f : A) : Continuous (fun x : X => x f) := by
  exact (WeakDual.eval_continuous f).comp continuous_subtype_val

noncomputable def ev (w : Complex.UnitDisc) : X :=
  WeakDual.CharacterSpace.equivAlgHom.symm
    { toFun := fun f => f.val w
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }

@[simp] lemma ev_apply (w : Complex.UnitDisc) (f : A) : ev w f = f.val w := by
  rw [ev, WeakDual.CharacterSpace.equivAlgHom_symm_coe]
  rfl

noncomputable def mkA (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f D) (C : ℝ)
    (hb : ∀ w ∈ D, ‖f w‖ ≤ C) : A := by
  refine ⟨{ toFun := fun w => f w
            continuous_toFun := hd.continuousOn.comp_continuous Complex.UnitDisc.continuous_coe disc_mem
            map_bounded' := ?_ }, f, hd, fun _ => rfl⟩
  exact ⟨C+C, fun x y => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hb x (disc_mem x)) (hb y (disc_mem y)))⟩

@[simp] lemma mkA_apply (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f D) (C : ℝ)
    (hb : ∀ w ∈ D, ‖f w‖ ≤ C) (w : Complex.UnitDisc) : (mkA f hd C hb).val w = f w := rfl

@[simp] lemma coord_eval (w : Complex.UnitDisc) : coordinate.val w = (w : ℂ) := rfl

lemma char_re_le (x : X) (f : A) (C : ℝ) (hC : ∀ w : Complex.UnitDisc, (f.val w).re ≤ C) : (x f).re ≤ C := by
  by_contra! h
  let c := x f
  obtain ⟨F,hF,he⟩ := f.property
  have hh (w : ℂ) (hw : w ∈ D) : c.re - C ≤ (c - F w).re := by
    let v := Complex.UnitDisc.mk w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have hv : F w = f.val v := he v
    simpa only [Complex.sub_re, hv, sub_le_sub_iff_left] using hC v
  have hn (w : ℂ) (hw : w ∈ D) : c - F w ≠ 0 := by
    intro e
    have := hh w hw
    rw [e, Complex.zero_re] at this
    exact (not_le_of_gt h) (sub_nonpos.mp this)
  let g := mkA (fun w => (c - F w)⁻¹) ((differentiableOn_const _ |>.sub hF).inv hn)
    (c.re-C)⁻¹ (fun w hw => by
      rw [norm_inv]
      exact inv_anti₀ (sub_pos.mpr h) ((hh w hw).trans (Complex.re_le_norm _)))
  have heq : (algebraMap ℂ A c - f) * g = 1 := by
    apply Subtype.ext
    ext w
    change (c - f.val w) * (c - F w)⁻¹ = 1
    rw [← he w, mul_inv_cancel₀ (hn w (disc_mem w))]
  let χ := WeakDual.CharacterSpace.toAlgHom x
  have hc : χ f = c := rfl
  have e := congrArg χ heq
  rw [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, hc, sub_self, zero_mul, map_one] at e
  exact zero_ne_one e

noncomputable def scale (n : ℕ) : ℝ := (1/100 : ℝ)^n
lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
lemma scale_step (n : ℕ) : scale (n+1) = scale n / 100 := by unfold scale; rw [pow_succ]; ring
lemma scale_le (n : ℕ) : scale (n+1) ≤ scale n := by
  rw [scale_step]; linarith [scale_pos n]
lemma scale_le_one (n : ℕ) : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
noncomputable def u (z w : ℂ) : ℂ := 1 - conj z * w
lemma u_lower (z w : ℂ) (hz : ‖z‖ = 1) : 1 - ‖w‖ ≤ (u z w).re := by
  rw [u, Complex.sub_re, Complex.one_re, sub_le_sub_iff_left]
  have h := Complex.re_le_norm (conj z * w)
  simpa [norm_mul, hz] using h
lemma u_pos {z w : ℂ} (hz : ‖z‖ = 1) (hw : w ∈ D) : 0 < (u z w).re := by
  have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  exact (sub_pos.mpr hw').trans_le (u_lower z w hz)
lemma u_diff (z : ℂ) : Differentiable ℂ (u z) := by unfold u; fun_prop
noncomputable def G (a : ℝ) (v : ℂ) : ℂ := v / ((a : ℂ) + v)
noncomputable def bump (n : ℕ) (v : ℂ) : ℂ := G (scale (n+1)) v - G (scale n) v
lemma den_ne {a : ℝ} (ha : 0 < a) {v : ℂ} (hv : 0 ≤ v.re) : (a : ℂ) + v ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp at e
  linarith
lemma den_norm_r {a : ℝ} (ha : 0 ≤ a) {v : ℂ} (hv : 0 ≤ v.re) : ‖v‖ ≤ ‖(a : ℂ) + v‖ := by
  have h : ‖v‖ ^ 2 ≤ ‖(a : ℂ) + v‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add]
    nlinarith [mul_nonneg ha hv]
  by_contra! hh
  nlinarith [mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg (hh.trans_le' (norm_nonneg _)) (norm_nonneg ((a : ℂ) + v)))]
lemma den_norm_a {a : ℝ} {v : ℂ} (hv : 0 ≤ v.re) : a ≤ ‖(a : ℂ) + v‖ := by
  have := Complex.re_le_norm ((a : ℂ) + v)
  simp at this
  linarith
lemma bump_formula (n : ℕ) (v : ℂ) (hv : 0 ≤ v.re) :
    bump n v = (↑(scale n - scale (n+1)) : ℂ) * v /
      (((scale (n+1) : ℂ) + v) * ((scale n : ℂ) + v)) := by
  unfold bump G
  push_cast
  field_simp [den_ne (scale_pos n) hv, den_ne (scale_pos (n+1)) hv]
  ring
lemma bump_re_nonneg (n : ℕ) (v : ℂ) (hv : 0 ≤ v.re) : 0 ≤ (bump n v).re := by
  rw [bump_formula n v hv, Complex.div_re, ← add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  have hh : 0 ≤ scale n - scale (n+1) := sub_nonneg.mpr (scale_le n)
  have h1 := (scale_pos n).le
  have h2 := (scale_pos (n+1)).le
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, zero_mul, zero_add, sub_zero]
  calc
    _ = (scale n - scale (n+1)) *
      ((v.re + scale n + scale (n+1)) * (v.re^2 + v.im^2) +
       (scale n * scale (n+1)) * v.re) := by ring
    _ ≥ 0 := by positivity
lemma G_re_bounds {a : ℝ} (ha : 0 < a) {v : ℂ} (hv : 0 ≤ v.re) :
    0 ≤ (G a v).re ∧ (G a v).re ≤ 1 := by
  unfold G
  rw [Complex.div_re, ← add_div]
  have hd := Complex.normSq_pos.mpr (den_ne ha hv)
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_add]
  constructor
  · apply div_nonneg _ hd.le
    nlinarith [mul_nonneg ha.le hv, sq_nonneg v.re, sq_nonneg v.im]
  · apply (div_le_iff₀ hd).2
    simp only [one_mul, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add]
    nlinarith [mul_nonneg ha.le hv]
lemma bump_local (n : ℕ) (v : ℂ) (hv : 0 < v.re) : ‖bump n v‖ ≤ scale n / ‖v‖ := by
  have hvl : 0 < ‖v‖ := hv.trans_le (Complex.re_le_norm v)
  rw [bump_formula n v hv.le, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (scale_le n))]
  have hd := mul_le_mul (den_norm_r (scale_pos (n+1)).le hv.le)
      (den_norm_r (scale_pos n).le hv.le) (norm_nonneg v) (norm_nonneg ((scale (n+1) : ℂ)+v))
  calc
    _ ≤ scale n * ‖v‖ / (‖v‖ * ‖v‖) := by
      apply (div_le_div_iff₀ ((mul_pos hvl hvl).trans_le hd) (mul_pos hvl hvl)).2
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_self _ (scale_pos _).le) (norm_nonneg v))
        (mul_nonneg (norm_nonneg v) (norm_nonneg v))).trans
        (mul_le_mul_of_nonneg_left hd (mul_nonneg (scale_pos n).le (norm_nonneg v)))
    _ = _ := by field_simp
noncomputable def g (a r : ℝ) : ℝ := r / (a + r)
lemma bump_major (n : ℕ) (v : ℂ) (hv : 0 ≤ v.re) :
    ‖bump n v‖ ≤ 4 * (g (scale (n+1)) ‖v‖ - g (scale n) ‖v‖) := by
  rw [bump_formula n v hv, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (scale_le n))]
  have hD (a : ℝ) (ha : 0 < a) : a + ‖v‖ ≤ 2 * ‖(a : ℂ) + v‖ := by
    linarith [den_norm_r ha.le hv, den_norm_a (a := a) hv]
  have h1 : 0 < scale n + ‖v‖ := add_pos_of_pos_of_nonneg (scale_pos _) (norm_nonneg _)
  have h2 : 0 < scale (n+1) + ‖v‖ := add_pos_of_pos_of_nonneg (scale_pos _) (norm_nonneg _)
  have aux : g (scale (n+1)) ‖v‖ - g (scale n) ‖v‖ =
      (scale n - scale (n+1))*‖v‖ / ((scale (n+1)+‖v‖)*(scale n+‖v‖)) := by
    unfold g
    field_simp
    ring
  rw [aux, ← mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr (den_ne (scale_pos _) hv))
    (norm_pos_iff.mpr (den_ne (scale_pos _) hv))) (mul_pos h2 h1)).2
  have hm := mul_le_mul (hD _ (scale_pos (n+1))) (hD _ (scale_pos n)) h1.le (by positivity)
  have he := mul_le_mul_of_nonneg_left hm (mul_nonneg (sub_nonneg.mpr (scale_le n)) (norm_nonneg v))
  nlinarith only [he]

lemma radial_peak (n : ℕ) : (bump n (↑(scale n / 10) : ℂ)).re = 9/11 := by
  have h := scale_pos n
  rw [bump, scale_step]
  have e1 : G (scale n / 100) (↑(scale n / 10) : ℂ) = (10/11 : ℂ) := by
    unfold G
    have hn : ((↑(scale n / 100) : ℂ) + ↑(scale n / 10)) ≠ 0 := den_ne (by positivity) (by simp; positivity)
    apply (div_eq_iff hn).2
    push_cast
    ring
  have e2 : G (scale n) (↑(scale n / 10) : ℂ) = (1/11 : ℂ) := by
    unfold G
    have hn : ((↑(scale n) : ℂ) + ↑(scale n / 10)) ≠ 0 := den_ne h (by simp; positivity)
    apply (div_eq_iff hn).2
    push_cast
    ring
  rw [e1,e2]
  norm_num [Complex.div_re, Complex.normSq_apply]

noncomputable def term (S : Set ℕ) (n : ℕ) (v : ℂ) : ℂ := by
  classical
  exact if n ∈ S then bump n v else 0
noncomputable def H (S : Set ℕ) (v : ℂ) : ℂ := ∑' n, term S n v

lemma scale_summable : Summable scale := summable_geometric_of_lt_one (by norm_num) (by norm_num)
lemma term_norm_le (S : Set ℕ) (n : ℕ) (v : ℂ) : ‖term S n v‖ ≤ ‖bump n v‖ := by
  classical
  unfold term
  split_ifs <;> simp
lemma term_re_nonneg (S : Set ℕ) (n : ℕ) (v : ℂ) (hv : 0 ≤ v.re) : 0 ≤ (term S n v).re := by
  classical
  unfold term
  split_ifs <;> simp [bump_re_nonneg n v hv]
lemma norm_summable (S : Set ℕ) {v : ℂ} (hv : 0 < v.re) : Summable (fun n => ‖term S n v‖) := by
  apply (scale_summable.div_const ‖v‖).of_nonneg_of_le (fun _ => norm_nonneg _)
  exact fun n => (term_norm_le S n v).trans (bump_local n v hv)
lemma term_summable (S : Set ℕ) {v : ℂ} (hv : 0 < v.re) : Summable (fun n => term S n v) :=
  (norm_summable S hv).of_norm

lemma H_diff (S : Set ℕ) : DifferentiableOn ℂ (H S) {v | 0 < v.re} := by
  classical
  intro v hv
  have hv' : 0 < v.re := hv
  let δ := v.re / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hop : IsOpen {v : ℂ | δ < v.re} := isOpen_lt continuous_const Complex.continuous_re
  have hh : DifferentiableOn ℂ (H S) {v : ℂ | δ < v.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm (scale_summable.div_const δ) ?_ hop ?_
    · intro n
      have hG (a : ℝ) (ha : 0 < a) : DifferentiableOn ℂ (G a) {v : ℂ | δ < v.re} := by
        exact differentiableOn_id.div ((differentiableOn_const _).add differentiableOn_id)
          (fun w hw => den_ne ha (hδ.le.trans (le_of_lt hw)))
      by_cases hn : n ∈ S
      · have he : term S n = bump n := funext fun w => by rw [term, if_pos hn]
        rw [he]
        exact (hG _ (scale_pos (n+1))).sub (hG _ (scale_pos n))
      · have he : term S n = fun _ => 0 := funext fun w => by rw [term, if_neg hn]
        rw [he]
        exact differentiableOn_const _
    · intro n w hw
      have hw' : δ < w.re := hw
      exact (term_norm_le S n w).trans ((bump_local n w (hδ.trans hw')).trans
        (div_le_div_of_nonneg_left (scale_pos n).le hδ (hw'.le.trans (Complex.re_le_norm _))))
  have hmem : v ∈ {w : ℂ | δ < w.re} := by change δ < v.re; dsimp [δ]; linarith
  exact ((hh v hmem).differentiableAt (hop.mem_nhds hmem)).differentiableWithinAt

lemma H_bound (S : Set ℕ) {v : ℂ} (hv : 0 < v.re) : ‖H S v‖ ≤ 4 := by
  refine (norm_tsum_le_tsum_norm (norm_summable S hv)).trans ((norm_summable S hv).tsum_le_of_sum_range_le ?_)
  intro k
  calc
    _ ≤ ∑ n ∈ Finset.range k, 4 * (g (scale (n+1)) ‖v‖ - g (scale n) ‖v‖) :=
      Finset.sum_le_sum fun n _ => (term_norm_le S n v).trans (bump_major n v hv.le)
    _ = 4 * (g (scale k) ‖v‖ - g (scale 0) ‖v‖) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun n => g (scale n) ‖v‖)]
    _ ≤ _ := by
      have h : g (scale k) ‖v‖ ≤ 1 := (div_le_iff₀ (add_pos_of_pos_of_nonneg (scale_pos k) (norm_nonneg v))).2 (by linarith [scale_pos k])
      have hh : 0 ≤ g (scale 0) ‖v‖ := div_nonneg (norm_nonneg _) (add_nonneg (scale_pos 0).le (norm_nonneg _))
      linarith

lemma H_re (S : Set ℕ) {v : ℂ} (hv : 0 < v.re) : (H S v).re = ∑' n, (term S n v).re := by
  exact Complex.reCLM.map_tsum (term_summable S hv)
lemma re_summable (S : Set ℕ) {v : ℂ} (hv : 0 < v.re) : Summable (fun n => (term S n v).re) :=
  (term_summable S hv).map Complex.reCLM Complex.reCLM.continuous
lemma H_re_bound (S : Set ℕ) {v : ℂ} (hv : 0 < v.re) : (H S v).re ≤ 1 := by
  rw [H_re S hv]
  apply (re_summable S hv).tsum_le_of_sum_range_le
  intro k
  calc
    _ ≤ ∑ n ∈ Finset.range k, (bump n v).re := by
      apply Finset.sum_le_sum
      intro n _
      classical
      unfold term
      split_ifs <;> simp [bump_re_nonneg n v hv.le]
    _ = (G (scale k) v).re - (G (scale 0) v).re := by
      simp only [bump, Complex.sub_re]
      rw [Finset.sum_range_sub (fun n => (G (scale n) v).re)]
    _ ≤ _ := by linarith [(G_re_bounds (scale_pos k) hv.le).2, (G_re_bounds (scale_pos 0) hv.le).1]
lemma H_re_peak {S : Set ℕ} {n : ℕ} (hn : n ∈ S) : (9/11 : ℝ) ≤ (H S (↑(scale n / 10) : ℂ)).re := by
  classical
  have h := scale_pos n
  let v : ℂ := ↑(scale n / 10)
  have hv : 0 < v.re := by simp [v]; positivity
  rw [H_re S hv]
  have hs := (re_summable S hv).le_tsum n (fun k _ => term_re_nonneg S k v hv.le)
  have ht : (term S n v).re = 9/11 := by rw [term, if_pos hn]; exact radial_peak n
  rw [ht] at hs
  exact hs

noncomputable def F (z : ℂ) (hz : ‖z‖ = 1) (S : Set ℕ) : A :=
  mkA (fun w => H S (u z w)) ((H_diff S).comp (u_diff z).differentiableOn
    (fun _ hw => u_pos hz hw)) 4 (fun _ hw => H_bound S (u_pos hz hw))

@[simp] lemma F_apply (z : ℂ) (hz : ‖z‖ = 1) (S : Set ℕ) (w : Complex.UnitDisc) :
    (F z hz S).val w = H S (u z w) := rfl

lemma F_add (z : ℂ) (hz : ‖z‖ = 1) (S T : Set ℕ) :
    F z hz S + F z hz T = F z hz (S ∪ T) + F z hz (S ∩ T) := by
  classical
  apply Subtype.ext
  ext w
  let v := u z w
  have hv : 0 < v.re := u_pos hz (disc_mem w)
  change H S v + H T v = H (S ∪ T) v + H (S ∩ T) v
  unfold H
  rw [← (term_summable S hv).tsum_add (term_summable T hv),
    ← (term_summable (S ∪ T) hv).tsum_add (term_summable (S ∩ T) hv)]
  congr 1
  funext n
  by_cases hs : n ∈ S <;> by_cases ht : n ∈ T <;> simp [term, hs, ht]

noncomputable def invA (z : ℂ) (hz : ‖z‖ = 1) (a : ℝ) (ha : 0 < a) : A :=
  mkA (fun w => ((a : ℂ) + u z w)⁻¹)
    (((differentiableOn_const _).add (u_diff z).differentiableOn).inv
      (fun _ hw => den_ne ha (u_pos hz hw).le)) a⁻¹ (fun w hw => by
        rw [norm_inv]
        exact inv_anti₀ ha (den_norm_a (u_pos hz hw).le))

noncomputable def atom (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) : A :=
  (1 - algebraMap ℂ A (conj z) * coordinate) *
    (invA z hz (scale (n+1)) (scale_pos (n+1)) - invA z hz (scale n) (scale_pos n))

lemma atom_eval (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) (w : Complex.UnitDisc) :
    (atom z hz n).val w = bump n (u z w) := by
  change u z w * (((scale (n+1) : ℂ) + u z w)⁻¹ - ((scale n : ℂ) + u z w)⁻¹) = _
  simp [bump, G, div_eq_mul_inv, mul_sub]

lemma conj_mul_unit {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hz]
  norm_num

lemma F_finite (z : ℂ) (hz : ‖z‖ = 1) (S : Set ℕ) (x : fiber z) (hS : S.Finite) :
    x.val (F z hz S) = 0 := by
  classical
  let χ := WeakDual.CharacterSpace.toAlgHom x.val
  have hχ : χ coordinate = z := x.property
  have he : F z hz S = ∑ n ∈ hS.toFinset, atom z hz n := by
    apply Subtype.ext
    ext w
    let eval : A →+ ℂ := { toFun := fun a => a.val w, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change (F z hz S).val w = eval (∑ n ∈ hS.toFinset, atom z hz n)
    rw [F_apply, map_sum]
    rw [H, tsum_eq_sum (s := hS.toFinset) (fun n hn => by simp [term, (show n ∉ S by simpa using hn)])]
    exact Finset.sum_congr rfl fun n hn => by
      change term S n (u z w) = (atom z hz n).val w
      rw [term, if_pos (show n ∈ S by simpa using hn), atom_eval]
  change χ (F z hz S) = 0
  rw [he, map_sum]
  apply Finset.sum_eq_zero
  intro n _
  rw [atom, map_mul, map_sub, map_one, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply,
    hχ, conj_mul_unit hz, sub_self, zero_mul]

noncomputable def radial (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) : Complex.UnitDisc :=
  Complex.UnitDisc.mk ((↑(1-scale n/10) : ℂ) * z) (by
    have h0 : 0 < scale n := scale_pos n
    have h1 : 0 ≤ 1 - scale n/10 := by linarith [scale_le_one n]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1, hz, mul_one]
    linarith)
lemma u_radial (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) : u z (radial z hz n) = ↑(scale n / 10) := by
  change 1 - conj z * ((↑(1-scale n/10) : ℂ) * z) = _
  rw [mul_left_comm, conj_mul_unit hz, mul_one]
  push_cast
  ring
lemma radial_tendsto (z : ℂ) (hz : ‖z‖ = 1) : Tendsto (fun n => (radial z hz n : ℂ)) atTop (𝓝 z) := by
  have hs : Tendsto scale atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hs.div_const 10))
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp h).mul_const z
  simpa [Function.comp_def, radial] using ht

lemma nonempty_open (z : ℂ) (hz : ‖z‖ = 1) (S : Set ℕ) (hS : S.Infinite) :
    {x : fiber z | (1/2 : ℝ) < (x.val (F z hz S)).re}.Nonempty := by
  have hN : ∀ N : ℕ, ∃ n ∈ S, N ≤ n := by
    intro N
    by_contra! hc
    exact hS ((Set.finite_lt_nat N).subset hc)
  choose p hp hp' using hN
  have hpt : Tendsto p atTop atTop := tendsto_atTop.2 (fun N => (eventually_ge_atTop N).mono fun n hn => hn.trans (hp' n))
  let seq : ℕ → X := fun n => ev (radial z hz (p n))
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  obtain ⟨x, _, hx⟩ := (isCompact_univ (X := X)).ultrafilter_le_nhds (U.map seq) (by simp)
  have ht : Tendsto seq (U : Filter ℕ) (𝓝 x) := hx
  have hz' : Tendsto (fun n => seq n coordinate) (U : Filter ℕ) (𝓝 z) := by
    have h' := ((radial_tendsto z hz).comp hpt).mono_left Nat.hyperfilter_le_atTop
    simpa [seq, Function.comp_def, U] using h'
  have hxz := tendsto_nhds_unique ((char_cont coordinate).continuousAt.tendsto.comp ht) hz'
  refine ⟨⟨x,hxz⟩, ?_⟩
  have hlim : Tendsto (fun n => (seq n (F z hz S)).re) (U : Filter ℕ) (𝓝 ((x (F z hz S)).re)) :=
    (Complex.continuous_re.comp (char_cont (F z hz S))).continuousAt.tendsto.comp ht
  have hb : (9/11 : ℝ) ≤ (x (F z hz S)).re := ge_of_tendsto hlim (Eventually.of_forall fun n => by
    simpa [seq, u_radial] using H_re_peak (hp n))
  change (1/2 : ℝ) < (x (F z hz S)).re
  linarith

def code (x : ℕ → Bool) (n : ℕ) : ℕ := Encodable.encode (List.ofFn (fun i : Fin n => x i))
def indices (x : ℕ → Bool) : Set ℕ := Set.range (code x)
lemma code_length {x y : ℕ → Bool} {n m : ℕ} (h : code x n = code y m) : n = m := by
  have e := congrArg List.length (Encodable.encode_injective h)
  simpa using e
lemma code_prefix {x y : ℕ → Bool} {n : ℕ} (h : code x n = code y n) {i : ℕ} (hi : i < n) : x i = y i := by
  have e := Encodable.encode_injective h
  have e' := congrArg (fun l : List Bool => l[i]?) e
  simpa [List.getElem?_ofFn, hi] using e'
lemma indices_inf (x : ℕ → Bool) : (indices x).Infinite :=
  Set.infinite_range_of_injective (fun _ _ h => code_length h)
lemma indices_fin {x y : ℕ → Bool} (h : x ≠ y) : (indices x ∩ indices y).Finite := by
  have : ∃ i, x i ≠ y i := by contrapose! h; exact funext h
  obtain ⟨i, hi⟩ := this
  refine ((Set.finite_le_nat i).image (code x)).subset ?_
  rintro k ⟨⟨n,hn⟩,⟨m,hm⟩⟩
  have e : n = m := code_length (hn.trans hm.symm)
  subst m
  exact ⟨n, le_of_not_gt (fun hh => hi (code_prefix (hn.trans hm.symm) hh)), hn⟩
lemma bool_uncountable : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n,hn⟩ := hf (fun k => !(f k k))
  have e : f n n = !(f n n) := congrFun hn n
  cases h' : f n n <;> simp only [h', Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false] at e

lemma nonsep (z : ℂ) (hz : ‖z‖ = 1) : ¬ TopologicalSpace.SeparableSpace (fiber z) := by
  intro h
  let O : (ℕ → Bool) → Set (fiber z) := fun a => {x | (1/2 : ℝ) < (x.val (F z hz (indices a))).re}
  apply bool_uncountable
  refine Pairwise.countable_of_isOpen_disjoint (s := O) ?_ ?_ ?_
  · intro a b hab
    apply Set.disjoint_left.2
    intro x ha hb
    have e := congrArg (WeakDual.CharacterSpace.toAlgHom x.val) (F_add z hz (indices a) (indices b))
    rw [map_add, map_add] at e
    change x.val (F z hz (indices a)) + x.val (F z hz (indices b)) =
      x.val (F z hz (indices a ∪ indices b)) + x.val (F z hz (indices a ∩ indices b)) at e
    rw [F_finite z hz _ x (indices_fin hab), add_zero] at e
    have e' := congrArg Complex.re e
    rw [Complex.add_re] at e'
    have hle := char_re_le x.val (F z hz (indices a ∪ indices b)) 1
      (fun w => H_re_bound _ (u_pos hz (disc_mem w)))
    change (1/2 : ℝ) < (x.val (F z hz (indices a))).re at ha
    change (1/2 : ℝ) < (x.val (F z hz (indices b))).re at hb
    linarith
  · intro a
    exact isOpen_lt continuous_const (Complex.continuous_re.comp ((char_cont _).comp continuous_subtype_val))
  · intro a
    exact nonempty_open z hz _ (indices_inf a)
end OMA.FiberProof

theorem OMA.solution : type_of% @OMA.S_mo_417952.main := by
  intro z hz
  rw [frontier_ball (0 : ℂ) (show (1 : ℝ) ≠ 0 by norm_num), Metric.mem_sphere, dist_zero_right] at hz
  exact OMA.FiberProof.nonsep z hz
