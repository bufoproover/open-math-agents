import OMAStatements.S_mo_412017

namespace OMA412
open OMA.S_mo_412017
open MeasureTheory (volume)
open intervalIntegral Real Set

noncomputable def tay {K : Type*} [Field K] [CharZero K] (z : K) (m : ℕ) : K := z ^ m / m.factorial

lemma tayC (z : ℂ) : HasSum (tay z) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  change HasSum (fun m : ℕ => z ^ m / (m.factorial : ℂ)) _
  simpa [div_eq_mul_inv, mul_comm] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z)

lemma tayR (z : ℝ) : HasSum (tay z) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  change HasSum (fun m : ℕ => z ^ m / (m.factorial : ℝ)) _
  simpa [div_eq_mul_inv, mul_comm] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) z)

noncomputable def coeff (a : ℝ) (n m : ℕ) : ℝ := tay (a / 2) m * tay (a / 2) (m+n)

lemma coeff_summable (a : ℝ) : Summable (fun p : ℕ × ℕ => |coeff a p.1 p.2|) := by
  have t := (tayR |a/2|).summable
  have nn : 0 ≤ tay |a/2| := fun n => by dsimp [tay]; positivity
  have h := t.mul_of_nonneg t nn nn
  have hi : Function.Injective (fun p : ℕ × ℕ => (p.2,p.2+p.1)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  have h0 (m : ℕ) : |(m.factorial : ℝ)| = m.factorial := abs_of_nonneg (Nat.cast_nonneg _)
  simpa [Function.comp_def, coeff, tay, abs_mul, abs_div, abs_pow, h0] using h.comp_injective hi

lemma coeff_sum (a : ℝ) (n : ℕ) : HasSum (coeff a n) (besselI n a) := by
  have h : Summable (coeff a n) := summable_norm_iff.mp ((coeff_summable a).prod_factor n)
  convert h.hasSum using 1
  unfold besselI
  congr 1
  funext m
  unfold coeff tay
  rw [show 2*m+n = m+(m+n) by omega, pow_add, div_mul_div_comm]

lemma abs_bessel (a : ℝ) : Summable (fun n => |besselI n a|) := by
  have h : Summable (fun n : ℕ => ∑' m : ℕ, |coeff a n m|) := (coeff_summable a).prod
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) h
  have hh : Summable (fun m : ℕ => ‖coeff a n m‖) := (coeff_summable a).prod_factor n
  simpa only [Real.norm_eq_abs, (coeff_sum a n).tsum_eq] using norm_tsum_le_tsum_norm hh

def splitE : ((ℕ × ℕ) ⊕ (ℕ × ℕ)) ≃ (ℕ × ℕ) where
  toFun := Sum.elim (fun p => (p.2+p.1,p.2)) (fun p => (p.2,p.2+p.1+1))
  invFun := fun p => if p.2 ≤ p.1 then .inl (p.1-p.2,p.2) else .inr (p.2-p.1-1,p.1)
  left_inv := by rintro (⟨n,m⟩|⟨n,m⟩) <;> simp <;> omega
  right_inv := by rintro ⟨i,j⟩; dsimp; split <;> simp <;> omega

lemma pairF (a x : ℝ) : HasSum (fun p : ℕ × ℕ =>
    tay (a/2) p.1 * tay (a/2) p.2 * Real.cos (((p.1 : ℝ) - p.2) * x))
    (Real.exp (a * Real.cos x)) := by
  let z : ℂ := (x : ℂ) * Complex.I
  let c : ℂ := ((a/2 : ℝ) : ℂ)
  let u := c * Complex.exp z
  let v := c * Complex.exp (-z)
  have h := (tayC u).mul (tayC v) ?_
  · have ee : u + v = ((a * Real.cos x : ℝ) : ℂ) := by
      change c * Complex.exp z + c * Complex.exp (-z) = _
      rw [show -z = (↑(-x) : ℂ) * Complex.I by simp [z]]
      dsimp only [z, c]
      simp only [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
      push_cast
      ring
    rw [← Complex.exp_add, ee, ← Complex.ofReal_exp] at h
    have hh := Complex.reCLM.hasSum h
    refine (show HasSum _ (Real.exp (a * Real.cos x)) from hh).congr_fun ?_
    rintro ⟨i,j⟩
    have e : (i : ℂ) * z + (j : ℂ) * -z = (↑(((i : ℝ) - j) * x) : ℂ) * Complex.I := by
      push_cast
      dsimp [z]
      ring
    simp only [Complex.reCLM_apply, tay, u,v,mul_pow, ← Complex.exp_nat_mul]
    rw [show c^i * Complex.exp ((i:ℂ)*z) / (i.factorial:ℂ) *
          (c^j * Complex.exp ((j:ℂ)* -z) / (j.factorial:ℂ)) =
        (c^i / i.factorial * (c^j / j.factorial)) *
          (Complex.exp ((i:ℂ)*z) * Complex.exp ((j:ℂ)* -z)) by ring]
    rw [← Complex.exp_add, e]
    have hc : c^i / (i.factorial:ℂ) * (c^j / (j.factorial:ℂ)) =
        ↑((a/2)^i / (i.factorial:ℝ) * ((a/2)^j / (j.factorial:ℝ))) := by dsimp [c]; push_cast; rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  · apply summable_norm_iff.mp
    have h1 := summable_norm_iff.mpr (tayC u).summable
    have h2 := summable_norm_iff.mpr (tayC v).summable
    simpa only [norm_mul] using h1.mul_of_nonneg h2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

noncomputable def mode (k : ℕ) (x : ℝ) := cos (((k+1 : ℕ) : ℝ)*x)

lemma fourierF (a x : ℝ) : HasSum
    (fun k : ℕ => 2 * besselI (k+1) a * mode k x)
    (Real.exp (a * Real.cos x) - besselI 0 a) := by
  let F : ℕ × ℕ → ℝ := fun p => tay (a/2) p.1 * tay (a/2) p.2 * Real.cos (((p.1 : ℝ) - p.2) * x)
  have h := splitE.hasSum_iff.mpr (show HasSum F _ from pairF a x)
  let G : ℕ → ℝ := fun n => besselI n a * Real.cos ((n : ℝ) * x)
  have hL0 := (h.summable.comp_injective Sum.inl_injective).hasSum
  have hR0 := (h.summable.comp_injective Sum.inr_injective).hasSum
  have hL := hL0.prod_fiberwise (g := G) (fun n => by
      apply ((coeff_sum a n).mul_right (Real.cos ((n:ℝ)*x))).congr_fun
      intro m
      simp [F,splitE,coeff, Nat.cast_add, mul_comm (tay (a/2) (m+n))])
  have hR := hR0.prod_fiberwise (g := fun n => G (n+1)) (fun n => by
      apply ((coeff_sum a (n+1)).mul_right (Real.cos (((n+1:ℕ):ℝ)*x))).congr_fun
      intro m
      simp only [Function.comp_apply, splitE, Equiv.coe_fn_mk, Sum.elim_inr, F, coeff]
      rw [show (m:ℝ) - ((m+n+1:ℕ):ℝ) = -(((n+1:ℕ):ℝ)) by push_cast; ring, neg_mul, Real.cos_neg, Nat.add_assoc])
  have he := h.unique (hL0.sum hR0)
  rw [← hL.tsum_eq, ← hR.tsum_eq] at he
  have hs := hL.summable.sum_add_tsum_nat_add 1
  have hzero : G 0 = besselI 0 a := by simp [G]
  rw [Finset.sum_range_one, hzero] at hs
  have h2 := hR.summable.hasSum.mul_left (2:ℝ)
  have hh : Real.exp (a * Real.cos x) - besselI 0 a = 2 * ∑' k, G (k+1) := by linarith
  rw [hh]
  exact h2.congr_fun fun k => by dsimp [G,mode]; ring

lemma intZero {a b : ℝ} {f : ℝ → ℝ} (h : ∀ x ∈ uIcc a b, f x = 0) : (∫ x in a..b, f x) = 0 :=
  (integral_congr (g := fun _ => 0) h).trans integral_zero

lemma reduceKernel (f : ℝ → ℝ) (hf : Continuous f) (hs : ∀ x, f (2 * π - x) = f x) :
    (∫ y in (0:ℝ)..(2*π), ∫ x in (0:ℝ)..(2*π),
      min (x-y) (2*π-(x-y)) * f x * f y) =
      -2 * (∫ y in (0:ℝ)..π, (∫ x in (0:ℝ)..(π-y), (π-y-x)*f x) * f y) := by
  let T := 2 * π
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hPT : π ≤ T := by dsimp [T]; linarith [pi_pos]
  let J : ℝ → ℝ := fun y => (∫ x in (0:ℝ)..T, max (π-y-x) 0 * f x) * f y
  have hJ (y : ℝ) : Continuous (fun x : ℝ => max (π-y-x) 0 * f x) := by fun_prop
  have hrefl (y : ℝ) : (∫ x in (0:ℝ)..T, max (x-y-π) 0 * f x) * f y = J y := by
    unfold J
    congr 1
    calc
      _ = ∫ x in (0:ℝ)..T, (fun x => max (π-y-x) 0 * f x) (T-x) := by
        apply integral_congr
        intro x _
        dsimp
        rw [hs]
        congr 2
        dsimp [T]
        ring
      _ = _ := by rw [integral_comp_sub_left (fun x => max (π-y-x) 0 * f x) T]; simp
  have hlin (y : ℝ) : (∫ x in (0:ℝ)..T, x*f x-y*f x) =
      (∫ x in (0:ℝ)..T, x*f x) - y*(∫ x in (0:ℝ)..T, f x) := by
    rw [integral_sub, integral_const_mul] <;> exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hmoment : (∫ x in (0:ℝ)..T, x*f x) = π * (∫ x in (0:ℝ)..T, f x) := by
    have he : (∫ x in (0:ℝ)..T, (T-x)*f x) = (∫ x in (0:ℝ)..T, x*f x) := by
      calc
        _ = ∫ x in (0:ℝ)..T, (fun z => z*f z) (T-x) := by simp [T, hs]
        _ = _ := by rw [integral_comp_sub_left (fun z => z*f z) T]; simp
    simp_rw [sub_mul] at he
    rw [integral_sub, integral_const_mul] at he <;>
      try exact Continuous.intervalIntegrable (by fun_prop) _ _
    dsimp [T] at he ⊢
    linarith
  have hinner (y : ℝ) : (∫ x in (0:ℝ)..T, min (x-y) (T-(x-y))*f x*f y) =
      ((π-y)*f y) * (∫ x in (0:ℝ)..T, f x) - 2 * J y := by
    have hp (x : ℝ) : min (x-y) (T-(x-y)) = (x-y)-2*max (x-y-π) 0 := by
      dsimp [T]
      rcases le_total (x-y) π with h|h
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    simp_rw [hp]
    rw [integral_mul_const]
    simp_rw [sub_mul, mul_assoc (2:ℝ)]
    rw [integral_sub, integral_const_mul, hlin, hmoment]
    · rw [← hrefl]; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hJC : Continuous J := by
    dsimp [J]
    apply Continuous.mul _ hf
    rw [show (fun y => ∫ x in (0:ℝ)..T, max (π-y-x) 0 * f x) =
      (fun y => ∫ x in Icc 0 T, max (π-y-x) 0 * f x) by
      funext y; rw [integral_of_le hT, MeasureTheory.integral_Icc_eq_integral_Ioc]]
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    unfold Function.uncurry
    fun_prop
  have htrim : (∫ y in (0:ℝ)..T, J y) =
      ∫ y in (0:ℝ)..π, (∫ x in (0:ℝ)..(π-y), (π-y-x)*f x) * f y := by
    rw [← integral_add_adjacent_intervals (hJC.intervalIntegrable 0 π) (hJC.intervalIntegrable π T)]
    have hz : (∫ y in π..T, J y) = 0 := by
      apply intZero
      intro y hy
      rw [uIcc_of_le hPT] at hy
      unfold J
      suffices hh : (∫ x in (0:ℝ)..T, max (π-y-x) 0 * f x) = 0 by simp [hh]
      apply intZero
      intro x hx
      rw [uIcc_of_le hT] at hx
      rw [max_eq_right (by linarith [hy.1,hx.1]), zero_mul]
    rw [hz, add_zero]
    apply integral_congr
    intro y hy
    rw [uIcc_of_le pi_pos.le] at hy
    unfold J
    dsimp
    congr 1
    rw [← integral_add_adjacent_intervals ((hJ y).intervalIntegrable 0 (π-y))
      ((hJ y).intervalIntegrable (π-y) T)]
    have hz' : (∫ x in (π-y)..T, max (π-y-x) 0 * f x) = 0 := by
      apply intZero
      intro x hx
      rw [uIcc_of_le (by linarith [hy.1] : π-y ≤ T)] at hx
      rw [max_eq_right (by linarith [hx.1]),zero_mul]
    rw [hz',add_zero]
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith [hy.2] : 0 ≤ π-y)] at hx
    dsimp
    rw [max_eq_left (by linarith [hx.2])]
  change (∫ y in (0:ℝ)..T, ∫ x in (0:ℝ)..T, min (x-y) (T-(x-y))*f x*f y) = _
  simp_rw [hinner]
  rw [integral_sub, integral_mul_const, integral_const_mul, htrim]
  · have hz : (∫ y in (0:ℝ)..T, (π-y)*f y) = 0 := by
      simp_rw [sub_mul]
      rw [integral_sub, integral_const_mul, hmoment, sub_self] <;>
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [hz,zero_mul,zero_sub]; ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact (continuous_const.mul hJC).intervalIntegrable _ _

lemma cosIntegral (r : ℝ) (hr : r ≠ 0) (t : ℝ) :
    (∫ x in (0:ℝ)..t, cos (r*x)) = sin (r*t)/r := by
  have h (x : ℝ) : HasDerivAt (fun y => sin (r*y)/r) (cos (r*x)) x := by
    convert (((hasDerivAt_sin (r*x)).comp x ((hasDerivAt_id x).const_mul r)).div_const r) using 1 <;>
      first | rfl | simp [hr]
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

lemma weightConst (t : ℝ) : (∫ x in (0:ℝ)..t, t-x) = t^2/2 := by
  have h (x : ℝ) : HasDerivAt (fun y => t*y-y^2/2) (t-x) x := by
    convert (((hasDerivAt_id x).const_mul t).sub (((hasDerivAt_id x).pow 2).div_const 2)) using 1 <;> try rfl
    simp [id]
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

lemma weightCos (r : ℝ) (hr : r ≠ 0) (t : ℝ) :
    (∫ x in (0:ℝ)..t, (t-x)*cos (r*x)) = (1-cos (r*t))/r^2 := by
  have h (x : ℝ) : HasDerivAt (fun y => (t-y)*(sin (r*y)/r) - cos (r*y)/r^2)
      ((t-x)*cos (r*x)) x := by
    have h1 := ((hasDerivAt_const x t).sub (hasDerivAt_id x)).mul
      (((hasDerivAt_sin (r*x)).comp x ((hasDerivAt_id x).const_mul r)).div_const r)
    have h2 := (((hasDerivAt_cos (r*x)).comp x ((hasDerivAt_id x).const_mul r)).div_const (r^2))
    convert h1.sub h2 using 1 <;> try rfl
    simp [Pi.sub_apply, Function.comp_apply, id]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [sub_div]
  ring

lemma weightSq (t : ℝ) : (∫ x in (0:ℝ)..t, (t-x)^2) = t^3/3 := by
  have h (x : ℝ) : HasDerivAt (fun y => -(t-y)^3/3) ((t-x)^2) x := by
    convert ((((hasDerivAt_const x t).sub (hasDerivAt_id x)).pow 3).neg.div_const 3) using 1 <;> try rfl
    simp [Pi.sub_apply, id]
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

lemma weightSqCos (n : ℕ) (hn : n ≠ 0) :
    (∫ x in (0:ℝ)..π, (π-x)^2*cos ((n:ℝ)*x)) = 2*π/(n:ℝ)^2 := by
  let r : ℝ := n
  have hr : r ≠ 0 := by dsimp [r]; exact_mod_cast hn
  have h (x : ℝ) : HasDerivAt
      (fun y => ((π-y)^2-2/r^2)*(sin (r*y)/r) - (2*(π-y))*(cos (r*y)/r^2))
      ((π-x)^2*cos (r*x)) x := by
    have hh := (hasDerivAt_const x π).sub (hasDerivAt_id x)
    have hs := (((hasDerivAt_sin (r*x)).comp x ((hasDerivAt_id x).const_mul r)).div_const r)
    have hc := (((hasDerivAt_cos (r*x)).comp x ((hasDerivAt_id x).const_mul r)).div_const (r^2))
    convert (((hh.pow 2).sub (hasDerivAt_const x (2/r^2))).mul hs).sub ((hh.const_mul (2:ℝ)).mul hc) using 1 <;> try rfl
    simp [Pi.sub_apply, Pi.pow_apply, Function.comp_apply, id]
    field_simp
    ring
  change (∫ x in (0:ℝ)..π, (π-x)^2*cos (r*x)) = 2*π/r^2
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [show sin (r*π) = 0 from sin_nat_mul_pi n]
  simp
  ring

lemma cosOrth (m n : ℕ) (_hm : m ≠ 0) (hn : n ≠ 0) :
    (∫ x in (0:ℝ)..π, cos ((m:ℝ)*x)*cos ((n:ℝ)*x)) = if m=n then π/2 else 0 := by
  have h (z : ℤ) (hz : z ≠ 0) : (∫ x in (0:ℝ)..π, cos ((z:ℝ)*x)) = 0 := by
    rw [cosIntegral _ (by exact_mod_cast hz), sin_int_mul_pi, zero_div]
  have hp := h ((m:ℤ)+n) (by omega)
  have hsum : (∫ x in (0:ℝ)..π, cos (((m:ℝ)+n)*x)) = 0 := by exact_mod_cast hp
  simp_rw [show ∀ x : ℝ, cos ((m:ℝ)*x)*cos ((n:ℝ)*x) =
      (cos (((m:ℝ)+n)*x) + cos (((m:ℝ)-n)*x))/2 by
    intro x
    rw [add_mul, sub_mul, cos_add, cos_sub]
    ring]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_add, hsum, zero_add]
  · split_ifs with e
    · subst n
      simp [integral_const, smul_eq_mul]
    · have hd := h ((m:ℤ)-n) (by omega)
      have hdiff : (∫ x in (0:ℝ)..π, cos (((m:ℝ)-n)*x)) = 0 := by exact_mod_cast hd
      simp [hdiff]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma integralSeries {a b : ℝ} {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (M : ℕ → ℝ)
    (hM : Summable M) (hg : ∀ i, Continuous (g i))
    (hb : ∀ i x, x ∈ uIcc a b → ‖g i x‖ ≤ M i)
    (hs : ∀ x, x ∈ uIcc a b → HasSum (fun i => g i x) (f x)) :
    HasSum (fun i => ∫ x in a..b, g i x) (∫ x in a..b, f x) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => M i)
  · intro i
    exact (hg i).aestronglyMeasurable
  · intro i
    exact Filter.Eventually.of_forall fun x hx => hb i x (uIoc_subset_uIcc hx)
  · exact Filter.Eventually.of_forall fun _ _ => hM
  · exact continuous_const.intervalIntegrable _ _
  · exact Filter.Eventually.of_forall fun x hx => hs x (uIoc_subset_uIcc hx)

lemma continuousBound (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ) :
    ∃ B : ℝ, ∀ x ∈ uIcc 0 t, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_uIcc.image hf.abs).bddAbove
  exact ⟨B, fun x hx => hB (mem_image_of_mem _ hx)⟩

lemma weightedFourier {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} {b : ℕ → ℝ}
    (hb : Summable (fun k => |b k|))
    (hs : ∀ x, HasSum (fun k => 2 * b k * mode k x) (f x - c))
    (t : ℝ) (w : ℝ → ℝ) (hw : Continuous w) :
    HasSum (fun k => 2 * b k * (∫ x in (0:ℝ)..t, w x * mode k x))
    ((∫ x in (0:ℝ)..t, w x * f x) - c*(∫ x in (0:ℝ)..t, w x)) := by
  obtain ⟨B,hB⟩ := continuousBound w hw t
  have h := integralSeries (a := 0) (b := t) (g := fun k x => 2*b k*(w x*mode k x))
      (f := fun x => w x * (f x - c)) (fun k => (2*B)*|b k|) (hb.mul_left _)
      (fun k => by unfold mode; fun_prop) (fun k x hx => by
        simp only [Real.norm_eq_abs, abs_mul, show |(2:ℝ)| = 2 by norm_num]
        have h1 : |w x| * |mode k x| ≤ B :=
          (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hB x hx)
        nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (b k))])
      (fun x _ => ((hs x).mul_left (w x)).congr_fun fun k => by ring)
  simp_rw [integral_const_mul] at h
  simp_rw [mul_sub, mul_comm (w _) c] at h
  rw [integral_sub, integral_const_mul] at h
  · exact h
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

set_option maxHeartbeats 1000000 in
lemma triangular {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} {b : ℕ → ℝ}
    (hb : Summable (fun k => |b k|))
    (hs : ∀ x, HasSum (fun k => 2 * b k * mode k x) (f x - c)) :
    HasSum (fun k : ℕ => ((-1 : ℝ)^(k+1)*b k^2-2*c*b k)/(((k+1:ℕ):ℝ)^2))
     ((-2*(∫ y in (0:ℝ)..π, (∫ x in (0:ℝ)..(π-y), (π-y-x)*f x)*f y) + π^3*c^2/3)/(4*π)) := by
  let r : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  have hr1 (k : ℕ) : 1 ≤ r k := by dsimp [r]; exact_mod_cast Nat.succ_pos k
  have hr (k : ℕ) : r k ≠ 0 := by linarith [hr1 k]
  have hz (k : ℕ) : (∫ x in (0:ℝ)..π, mode k x) = 0 := by
    change (∫ x in (0:ℝ)..π, cos (r k*x)) = 0
    rw [cosIntegral _ (hr k), show sin (r k*π) = 0 from sin_nat_mul_pi (k+1), zero_div]
  have hMass : (∫ x in (0:ℝ)..π, f x) = π*c := by
    have H := weightedFourier hf hb hs π (fun _ => 1) continuous_const
    simp only [one_mul, hz, mul_zero, integral_const, sub_zero, smul_eq_mul, mul_one] at H
    have he := H.unique (show HasSum (fun _ : ℕ => (0:ℝ)) 0 from hasSum_zero)
    linarith
  have hMode (j : ℕ) : (∫ x in (0:ℝ)..π, mode j x * f x) = π*b j := by
    have H := weightedFourier hf hb hs π (mode j) (by unfold mode; fun_prop)
    simp only [hz, mul_zero, sub_zero] at H
    have H' : HasSum (fun k : ℕ => if k=j then π*b j else 0) (∫ x in (0:ℝ)..π, mode j x * f x) := by
      refine H.congr_fun fun k => ?_
      unfold mode
      rw [cosOrth _ _ (by omega) (by omega)]
      by_cases h : k=j
      · subst k; simp; ring
      · rw [if_neg h, if_neg (by omega), mul_zero]
    exact H'.unique ((hasSum_pi_single j (π*b j)).congr_fun fun k => by
      by_cases h : k = j
      · subst k; simp
      · simp [h])
  let W := ∫ x in (0:ℝ)..π, (π-x)^2 * f x
  have hW : HasSum (fun k => 2*b k*(2*π/r k^2)) (W - c*(π^3/3)) := by
    have H := weightedFourier hf hb hs π (fun x => (π-x)^2) (by fun_prop)
    simp only [mode, weightSq, weightSqCos _ (Nat.succ_ne_zero _)] at H
    exact H
  let J := fun y : ℝ => ∫ x in (0:ℝ)..(π-y), (π-y-x)*f x
  have hJ (y : ℝ) : HasSum (fun k => 2*b k*((1-cos (r k*(π-y)))/r k^2))
      (J y - c*((π-y)^2/2)) := by
    have H := weightedFourier hf hb hs (π-y) (fun x => π-y-x) (by fun_prop)
    change HasSum (fun k => 2*b k*(∫ x in (0:ℝ)..(π-y), (π-y-x)*cos (r k*x))) _ at H
    simp_rw [weightCos _ (hr _), weightConst] at H
    exact H
  obtain ⟨B,hB⟩ := continuousBound f hf π
  have hOut := integralSeries (a := 0) (b := π)
      (g := fun k y => (2*b k/r k^2)*(1-cos (r k*(π-y)))*f y)
      (f := fun y => (J y - c*((π-y)^2/2))*f y) (fun k => (4*B)*|b k|) (hb.mul_left _)
      (fun k => by fun_prop) (fun k y hy => by
        have hc : |1-cos (r k*(π-y))| ≤ 2 := by
          rw [abs_of_nonneg (by have := cos_le_one (r k*(π-y)); linarith)]
          linarith [neg_one_le_cos (r k*(π-y))]
        have hpos : 0 < r k ^ 2 := sq_pos_of_ne_zero (hr k)
        have hsq : 1 ≤ r k ^ 2 := by nlinarith [hr1 k]
        have hdiv : 2*|b k| / r k^2 ≤ 2*|b k| := div_le_self (by positivity) hsq
        simp only [Real.norm_eq_abs, abs_mul, abs_div, show |(2:ℝ)| = 2 by norm_num, abs_of_pos hpos]
        calc
          _ ≤ (2*|b k|)*2*|f y| := by gcongr
          _ ≤ (2*|b k|)*2*B := by gcongr <;> exact hB y hy
          _ = _ := by ring)
      (fun y _ => ((hJ y).mul_right (f y)).congr_fun fun k => by ring)
  have hJC : Continuous J := by
    have h := continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0)
      (f := fun (y x : ℝ) => (π-y-x)*f x) (by unfold Function.uncurry; fun_prop)
    exact h.comp (show Continuous (fun y : ℝ => (y,π-y)) by fun_prop)
  let Q := ∫ y in (0:ℝ)..π, J y * f y
  have hVal : (∫ y in (0:ℝ)..π, (J y - c*((π-y)^2/2))*f y) = Q - (c/2)*W := by
    simp_rw [sub_mul, show ∀ y : ℝ, c*((π-y)^2/2)*f y = (c/2)*((π-y)^2*f y) by intro y; ring]
    rw [integral_sub, integral_const_mul] <;> exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hVal] at hOut
  have hTerm (k : ℕ) : (∫ y in (0:ℝ)..π, (2*b k/r k^2)*(1-cos (r k*(π-y)))*f y) =
      (2*b k/r k^2)*(π*c - (-1 : ℝ)^(k+1)*(π*b k)) := by
    have hcos (y : ℝ) : cos (r k*(π-y)) = (-1 : ℝ)^(k+1)*mode k y := by
      rw [mul_sub, cos_sub, show cos (r k*π) = (-1:ℝ)^(k+1) from cos_nat_mul_pi (k+1),
        show sin (r k*π) = 0 from sin_nat_mul_pi (k+1), zero_mul, add_zero]
      rfl
    simp_rw [hcos, mul_assoc (2*b k/r k^2), sub_mul, one_mul, mul_assoc ((-1:ℝ)^(k+1))]
    rw [integral_const_mul, integral_sub, integral_const_mul, hMass, hMode]
    all_goals exact Continuous.intervalIntegrable (by first | exact hf | (unfold mode; fun_prop)) _ _
  simp_rw [hTerm] at hOut
  have hAll := (hOut.add (hW.mul_left (c/2))).mul_left (-1/(2*π))
  have hQ : (-2*Q + π^3*c^2/3)/(4*π) = -1/(2*π)*((Q-c/2*W)+c/2*(W-c*(π^3/3))) := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  change HasSum _ ((-2*Q + π^3*c^2/3)/(4*π))
  rw [hQ]
  refine hAll.congr_fun fun k => ?_
  change ((-1:ℝ)^(k+1)*b k^2-2*c*b k)/r k^2 =
    -1/(2*π)*((2*b k/r k^2)*(π*c-(-1:ℝ)^(k+1)*(π*b k)) + c/2*(2*b k*(2*π/r k^2)))
  field_simp [Real.pi_ne_zero, hr k]
  <;> ring

end OMA412

open OMA.S_mo_412017 Real

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_412017.main := by
  intro a
  dsimp only
  let f : ℝ → ℝ := fun x => Real.exp (a * Real.cos x)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hb : Summable (fun k : ℕ => |besselI (k+1) a|) := (summable_nat_add_iff 1).mpr (OMA412.abs_bessel a)
  have hs : ∀ x, HasSum (fun k : ℕ => 2 * besselI (k+1) a * OMA412.mode k x) (f x - besselI 0 a) :=
    OMA412.fourierF a
  have h := OMA412.triangular hf hb hs
  refine ⟨summable_norm_iff.mpr h.summable, ?_⟩
  change (∫ y in (0:ℝ)..(2*π), ∫ x in (0:ℝ)..(2*π), min (x-y) (2*π-(x-y))*f x*f y) = _
  rw [OMA412.reduceKernel f hf (fun x => by simp [f, cos_two_pi_sub]), h.tsum_eq]
  field_simp [Real.pi_ne_zero]
  <;> ring