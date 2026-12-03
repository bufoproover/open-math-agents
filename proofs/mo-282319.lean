import OMAStatements.S_mo_282319

namespace OMA.S_mo_282319
open Complex Filter Set
open scoped Topology

noncomputable def cf (s : ℂ) (j : ℕ) := (ascPochhammer ℂ j).eval s / (Nat.factorial j : ℂ)
noncomputable def cr (B : ℝ) (j : ℕ) := (ascPochhammer ℝ j).eval B / (Nat.factorial j : ℝ)

lemma cf_choose (s : ℂ) (j : ℕ) : Ring.choose (s + (j : ℂ) - 1) j = cf s j := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul, cf, div_eq_inv_mul]
  congr 2
  ring

lemma cf_binom (s x : ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun j => cf s j * x ^ j) (1 / (1 - x) ^ s) := by
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s).hasSum (y := x) (by
    rw [Metric.mem_eball, edist_zero_right]
    exact ENNReal.coe_lt_coe.mpr (show ‖x‖₊ < 1 from hx))
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, cf_choose] using h

lemma ap_prod {R : Type*} [CommSemiring R] (x : R) (j : ℕ) :
    (ascPochhammer R j).eval x = ∏ i ∈ Finset.range j, (x + (i : R)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [ascPochhammer_succ_right, Polynomial.eval_mul, Finset.prod_range_succ, ih]; simp

lemma cr_nonneg {B : ℝ} (hB : 0 ≤ B) (j : ℕ) : 0 ≤ cr B j := by
  rw [cr, ap_prod]
  exact div_nonneg (Finset.prod_nonneg fun i _ => by positivity) (by positivity)

lemma cf_le {s : ℂ} {B : ℝ} (hB : ‖s‖ ≤ B) (j : ℕ) : ‖cf s j‖ ≤ cr B j := by
  rw [cf, cr, norm_div, Complex.norm_natCast, ap_prod, ap_prod, norm_prod]
  gcongr with i hi
  exact (norm_add_le _ _).trans (by simpa using add_le_add_right hB (i : ℝ))

lemma cr_cast (B : ℝ) (j : ℕ) : (cr B j : ℂ) = cf (B : ℂ) j := by
  simp [cr, cf, ap_prod]

lemma cr_summable (B r : ℝ) (hr : |r| < 1) : Summable (fun j => cr B j * r ^ j) := by
  have h := (cf_binom (B : ℂ) (r : ℂ) (by simpa using hr)).map Complex.reCLM Complex.reCLM.continuous
  have hs : Summable (fun j => (cf (B : ℂ) j * (r : ℂ) ^ j).re) := h.summable
  simpa only [← cr_cast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using hs

lemma cr_shift (B r : ℝ) (hr : 0 < r) (hr' : r < 1) (N : ℕ) :
    Summable (fun j => cr B (j + N) * r ^ j) := by
  have h := (summable_nat_add_iff N).2 (cr_summable B r (by rwa [abs_of_pos hr]))
  have he : (fun j => cr B (j + N) * r ^ j) = (fun j => (cr B (j + N) * r ^ (j+N)) * (r^N)⁻¹) := by
    funext j
    rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hr.ne'), mul_one]
  rw [he]
  exact h.mul_right _

noncomputable def d (n : ℕ) (w : ℂ) := 1 / (n : ℂ) ^ w
noncomputable def tz (a : ℕ) (w : ℂ) := riemannZeta w - (Finset.range a).sum (fun k => d (k+1) w)
noncomputable def ww (j : ℕ) (s : ℂ) := 2 * s + 2 * (j : ℂ)
noncomputable def cc (a j : ℕ) (s : ℂ) := cf s j * (a : ℂ) ^ (2 * j : ℕ)
noncomputable def tr (a j : ℕ) (s : ℂ) := cc a j s * tz a (ww j s)
noncomputable def ff (a : ℕ) (s : ℂ) := ∑' j, tr a j s
noncomputable def xx (a n : ℕ) : ℂ := ((a : ℂ) / (n : ℂ)) ^ (2 : ℕ)
noncomputable def rr (a : ℕ) : ℝ := ((a : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ (2 : ℕ)
noncomputable def kk (a : ℕ) (s : ℂ) (j k : ℕ) := cc a j s * d (a+1+k) (ww j s)
noncomputable def orig (a k : ℕ) (s : ℂ) := 1 / (((a+1+k : ℕ) : ℂ)^ (2 : ℕ) - (a : ℂ) ^ (2 : ℕ)) ^ s
noncomputable def mt (a N : ℕ) (B : ℝ) (j : ℕ) := cr B (j+N) * rr a ^ j * (a : ℝ) ^ (2*N : ℕ)
noncomputable def md (a : ℕ) (c : ℝ) (k : ℕ) := ((a+1+k : ℕ) : ℝ)^(-c)
noncomputable def ft (a N : ℕ) (s : ℂ) := ∑' j, tr a (j+N) s

lemma tz_sum (a : ℕ) {w : ℂ} (hw : 1 < w.re) : HasSum (fun k : ℕ => d (a+1+k) w) (tz a w) := by
  have hs : Summable (fun k => d (k+1) w) := (summable_nat_add_iff 1).2 (summable_one_div_nat_cpow.2 hw)
  have ht := (summable_nat_add_iff a).2 hs
  have hz : riemannZeta w = ∑' k : ℕ, d (k+1) w := by
    simpa [d] using zeta_eq_tsum_one_div_nat_add_one_cpow hw
  have he : tz a w = ∑' k : ℕ, d (k+a+1) w := by
    unfold tz
    rw [hz, ← hs.sum_add_tsum_nat_add a, add_sub_cancel_left]
  rw [he]
  simpa only [Nat.add_comm (a+1), Nat.add_assoc] using ht.hasSum

lemma rr_pos {a : ℕ} (ha : 0 < a) : 0 < rr a := by
  unfold rr
  positivity

lemma rr_lt (a : ℕ) : rr a < 1 := by
  have h : (a : ℝ) / ((a+1 : ℕ) : ℝ) < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast Nat.lt_succ_self a)
  unfold rr
  exact pow_lt_one₀ (by positivity) h (by decide)

lemma xx_le {a n : ℕ} (hn : a+1 ≤ n) : ‖xx a n‖ ≤ rr a := by
  simp only [xx, rr, norm_pow, norm_div, Complex.norm_natCast]
  gcongr

lemma d_norm {n : ℕ} (hn : 0 < n) (w : ℂ) : ‖d n w‖ = (n : ℝ) ^ (-w.re) := by
  rw [d, norm_div, norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Real.rpow_neg (by positivity), one_div]

lemma d_bound {n : ℕ} (hn : 1 ≤ n) {w : ℂ} {c : ℝ} (hw : c ≤ w.re) :
    ‖d n w‖ ≤ (n : ℝ) ^ (-c) := by
  rw [d_norm (by omega)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

lemma ds_summable (a : ℕ) {c : ℝ} (hc : 1 < c) : Summable (md a c) := by
  have h := (summable_nat_add_iff (a+1)).2 (Real.summable_nat_rpow.2 (by linarith : -c < -1))
  change Summable (fun k : ℕ => ((a+1+k : ℕ) : ℝ)^(-c))
  simpa only [Nat.add_comm (a+1)] using h

lemma ww_re (j : ℕ) (s : ℂ) : (ww j s).re = 2 * s.re + 2 * (j : ℝ) := by
  simp [ww, Complex.mul_re]

lemma kk_split (a : ℕ) (s : ℂ) (N j k : ℕ) :
    kk a s (j+N) k = cf s (j+N) * xx a (a+1+k) ^ j * (a : ℂ) ^ (2*N : ℕ) * d (a+1+k) (ww N s) := by
  let n := a+1+k
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [n]; omega)
  have hw : ww (j+N) s = ww N s + ((2*j : ℕ) : ℂ) := by simp only [ww, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  change cf s (j+N) * (a : ℂ) ^ (2*(j+N) : ℕ) * d n (ww (j+N) s) = _
  change _ = cf s (j+N) * xx a n ^ j * (a : ℂ) ^ (2*N : ℕ) * d n (ww N s)
  rw [hw, d, cpow_add _ _ hn, cpow_natCast, xx, ← pow_mul, div_pow, Nat.mul_add, pow_add, d]
  field_simp [pow_ne_zero _ hn]

lemma kk_bound {a N : ℕ} {s : ℂ} {B c : ℝ} (hB : ‖s‖ ≤ B) (hc : c ≤ (ww N s).re) (j k : ℕ) :
    ‖kk a s (j+N) k‖ ≤ mt a N B j * md a c k := by
  rw [kk_split, mt, md]
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  have h1 := cf_le hB (j+N)
  have h2 : ‖xx a (a+1+k)‖ ≤ rr a := xx_le (by omega)
  have h3 := d_bound (n := a+1+k) (by omega) hc
  have h4 : 0 ≤ cr B (j+N) := (norm_nonneg _).trans h1
  have h5 : 0 ≤ rr a := by unfold rr; positivity
  gcongr

lemma kk_row (a : ℕ) (s : ℂ) (j : ℕ) (h : 1 < (ww j s).re) :
    HasSum (fun k => kk a s j k) (tr a j s) :=
  (tz_sum a h).mul_left _

lemma orig_factor {a n : ℕ} (hn : a < n) (s : ℂ) :
    1 / ((n : ℂ) ^ (2 : ℕ) - (a : ℂ) ^ (2 : ℕ)) ^ s = (1 / (1 - xx a n)^s) * d n (ww 0 s) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf : (n : ℂ) ^ (2 : ℕ) - (a : ℂ) ^ (2 : ℕ) = (n : ℂ) ^ (2 : ℕ) * (1 - xx a n) := by
    rw [xx]
    field_simp [hn0]
  let r : ℝ := ((a : ℝ) / (n : ℝ)) ^ (2 : ℕ)
  have hr : r ≤ 1 := by
    have hl : (a : ℝ) / (n : ℝ) < 1 := (div_lt_one (by exact_mod_cast (show 0 < n by omega))).2 (by exact_mod_cast hn)
    exact (pow_lt_one₀ (by positivity) hl (by decide : (2:ℕ) ≠ 0)).le
  have hx : xx a n = (r : ℂ) := by simp [r, xx]
  have h1 : (n : ℂ) ^ (2 : ℕ) = (((n : ℝ)^ (2 : ℕ) : ℝ) : ℂ) := by simp
  have h2 : 1 - xx a n = ((1-r : ℝ) : ℂ) := by simp [hx]
  have hm : ((n : ℂ) ^ (2 : ℕ) * (1 - xx a n)) ^ s = ((n : ℂ) ^ (2 : ℕ)) ^ s * (1 - xx a n) ^ s := by
    rw [h1, h2]
    exact Complex.mul_cpow_ofReal_nonneg (by positivity) (sub_nonneg.mpr hr) _
  rw [hf, hm, ← Complex.natCast_cpow_natCast_mul n 2 s, d, ww]
  simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_ofNat, one_div, mul_inv_rev]

lemma kk_column (a : ℕ) (s : ℂ) (k : ℕ) : HasSum (fun j => kk a s j k) (orig a k s) := by
  rw [orig, orig_factor (by omega)]
  have h := (cf_binom s (xx a (a+1+k)) ((xx_le (by omega)).trans_lt (rr_lt a))).mul_right (d (a+1+k) (ww 0 s))
  have he (j : ℕ) : kk a s j k = cf s j * xx a (a+1+k) ^ j * d (a+1+k) (ww 0 s) := by
    simpa only [Nat.add_zero, Nat.mul_zero, pow_zero, mul_one] using kk_split a s 0 j k
  simpa only [← he] using h

lemma d_diff {n : ℕ} (hn : 0 < n) : Differentiable ℂ (d n) := by
  intro s
  have hd : DifferentiableAt ℂ (fun _ : ℂ => (1:ℂ)) s := differentiableAt_const _
  exact hd.div (differentiableAt_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))) (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn.ne')))

lemma finite_diff (a : ℕ) : Differentiable ℂ (fun w => (Finset.range a).sum (fun k => d (k+1) w)) := by
  simpa only [← Finset.sum_apply] using (Differentiable.sum (u := Finset.range a) (A := fun i => d (i+1)) fun i _ => d_diff (by omega))

lemma ww_diff (j : ℕ) : Differentiable ℂ (ww j) := by
  unfold ww
  fun_prop

lemma cc_diff (a j : ℕ) : Differentiable ℂ (cc a j) := by
  unfold cc cf
  exact (((ascPochhammer ℂ j).differentiable).div_const _).mul_const _

lemma tr_diff (a j : ℕ) {s : ℂ} (h : ww j s ≠ 1) : DifferentiableAt ℂ (tr a j) s := by
  have hz : DifferentiableAt ℂ (tz a) (ww j s) := (differentiableAt_riemannZeta h).sub ((finite_diff a).differentiableAt)
  exact (cc_diff a j).differentiableAt.mul (hz.comp s (ww_diff j).differentiableAt)

lemma ww_eq (j : ℕ) (s : ℂ) : ww j s = 1 ↔ s = pole j := by
  unfold ww pole
  constructor <;> intro h
  · linear_combination h / 2
  · linear_combination 2 * h

lemma pole_inj : Function.Injective pole := by
  intro n m h
  apply Nat.cast_injective (R := ℂ)
  unfold pole at h
  linear_combination -h

lemma mt_sum {a : ℕ} (ha : 0 < a) (N : ℕ) (B : ℝ) : Summable (mt a N B) :=
  (cr_shift B (rr a) (rr_pos ha) (rr_lt a) N).mul_right _

lemma mt_nonneg {a N : ℕ} {B : ℝ} (hB : 0 ≤ B) : 0 ≤ mt a N B := by
  intro j
  unfold mt rr
  have h := cr_nonneg hB (j+N)
  positivity

lemma re_shift {s : ℂ} {N : ℕ} {c : ℝ} (h : c ≤ (ww N s).re) (j : ℕ) : c ≤ (ww (j+N) s).re := by
  simp only [ww_re, Nat.cast_add] at *
  linarith [Nat.cast_nonneg (α := ℝ) j]

lemma tr_bound {a N : ℕ} {B c : ℝ} {s : ℂ} (hc : 1 < c) (hw : c ≤ (ww N s).re) (hb : ‖s‖ ≤ B) (j : ℕ) :
    ‖tr a (j+N) s‖ ≤ mt a N B j * ∑' k, md a c k := by
  have h := kk_row a s (j+N) (hc.trans_le (re_shift hw j))
  have hg := ((ds_summable a hc).mul_left (mt a N B j)).hasSum
  rw [tsum_mul_left] at hg
  exact h.norm_le_of_bounded hg (kk_bound hb hw j)

lemma tr_summable {a : ℕ} (ha : 0 < a) {N : ℕ} {s : ℂ} (hw : 1 < (ww N s).re) : Summable (tr a · s) := by
  apply (summable_nat_add_iff N).1
  exact ((mt_sum ha N ‖s‖).mul_right (∑' k, md a (ww N s).re k)).of_norm_bounded (tr_bound hw le_rfl le_rfl)

lemma ft_analytic {a : ℕ} (ha : 0 < a) {N : ℕ} {s : ℂ} (hw : 1 < (ww N s).re) : AnalyticAt ℂ (ft a N) s := by
  let B := ‖s‖ + 1
  let c := (1 + (ww N s).re) / 2
  let U := {z : ℂ | ‖z‖ < B ∧ c < (ww N z).re}
  have hc : 1 < c := by dsimp [c]; linarith
  have hs : s ∈ U := by change ‖s‖ < B ∧ c < (ww N s).re; dsimp [B,c]; constructor <;> linarith
  have hU : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (Complex.continuous_re.comp (ww_diff N).continuous))
  have hdiff (j : ℕ) : DifferentiableOn ℂ (tr a (j+N)) U := by
    intro z hz
    have h : 1 < (ww (j+N) z).re := hc.trans_le (re_shift hz.2.le j)
    exact (tr_diff a (j+N) (by intro he; rw [he, Complex.one_re] at h; exact lt_irrefl _ h)).differentiableWithinAt
  apply (Complex.differentiableOn_tsum_of_summable_norm ((mt_sum ha N B).mul_right (∑' k, md a c k)) hdiff hU ?_).analyticAt (hU.mem_nhds hs)
  intro j z hz
  exact tr_bound hc hz.2.le hz.1.le j

lemma orig_sum {a : ℕ} (ha : 0 < a) {s : ℂ} (hs : 1/2 < s.re) : HasSum (fun k => orig a k s) (ff a s) := by
  let c := (ww 0 s).re
  have hc : 1 < c := by dsimp [c]; rw [ww_re]; norm_num; linarith
  have hp : Summable (fun p : ℕ × ℕ => kk a s p.1 p.2) := by
    have hmaj := (mt_sum ha 0 ‖s‖).mul_of_nonneg (ds_summable a hc) (mt_nonneg (norm_nonneg s)) (fun k => by unfold md; positivity)
    apply hmaj.of_norm_bounded
    rintro ⟨j,k⟩
    simpa only [Nat.add_zero] using kk_bound (a := a) (N := 0) (B := ‖s‖) (c := c) le_rfl le_rfl j k
  have hrows : HasSum (tr a · s) (∑' p : ℕ × ℕ, kk a s p.1 p.2) :=
    hp.hasSum.prod_fiberwise (fun j => kk_row a s j (hc.trans_le (by simpa only [Nat.add_zero] using re_shift (le_rfl : c ≤ (ww 0 s).re) j)))
  have hcols := hp.prod_symm.hasSum.prod_fiberwise (kk_column a s)
  have hswap : (∑' p : ℕ × ℕ, kk a s p.2 p.1) = ∑' p : ℕ × ℕ, kk a s p.1 p.2 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => kk a s p.1 p.2)
  change HasSum (fun k => orig a k s) (∑' p : ℕ × ℕ, kk a s p.2 p.1) at hcols
  rw [hswap, ← hrows.tsum_eq] at hcols
  exact hcols

lemma exists_tail (s : ℂ) : ∃ N : ℕ, 1 < (ww N s).re := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 - s.re)
  exact ⟨N, by rw [ww_re]; linarith⟩

lemma ff_split {a N : ℕ} {s : ℂ} (h : Summable (tr a · s)) :
    ff a s = (∑ j ∈ Finset.range N, tr a j s) + ft a N s :=
  (h.sum_add_tsum_nat_add N).symm

lemma tr_analytic (a j : ℕ) {s : ℂ} (h : s ≠ pole j) : AnalyticAt ℂ (tr a j) s := by
  have hd : DifferentiableOn ℂ (tr a j) ({pole j}ᶜ) := fun _ hv =>
    (tr_diff a j (fun he => hv ((ww_eq j _).mp he))).differentiableWithinAt
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds h)

noncomputable def zreg : ℂ → ℂ := Function.update (fun w => (w-1) * riemannZeta w) 1 1

lemma zreg_analytic : AnalyticAt ℂ zreg 1 := by
  classical
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin (a := (1:ℂ)) (s := ({1} : Set ℂ)ᶜ)] with w hw
    have hw' : w ≠ 1 := hw
    have hd : DifferentiableAt ℂ (fun v : ℂ => v-1) w := differentiableAt_id.sub_const 1
    refine (hd.mul (differentiableAt_riemannZeta hw')).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with v hv
    exact Function.update_of_ne (show v ≠ 1 from hv) _ _
  · exact continuousAt_update_same.mpr riemannZeta_residue_one

lemma analytic_fs {ι : Type*} (K : Finset ι) (f : ι → ℂ → ℂ) (s : ℂ)
    (h : ∀ i ∈ K, AnalyticAt ℂ (f i) s) : AnalyticAt ℂ (fun v => ∑ i ∈ K, f i v) s := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) s)
  | insert i K hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma simple_of_local {F G : ℂ → ℂ} {z : ℂ} (hG : AnalyticAt ℂ G z) (hn : G z ≠ 0)
    (he : F =ᶠ[𝓝[≠] z] (fun s => G s / (s-z))) :
    MeromorphicAt F z ∧ meromorphicOrderAt F z = ((-1 : ℤ) : WithTop ℤ) := by
  have hd : AnalyticAt ℂ (fun s : ℂ => s-z) z := analyticAt_id.sub analyticAt_const
  have hm : MeromorphicAt (fun s => G s / (s-z)) z := hG.meromorphicAt.div hd.meromorphicAt
  have hf : MeromorphicAt F z := hm.congr he.symm
  refine ⟨hf, (meromorphicOrderAt_eq_int_iff hf).mpr ⟨G,hG,hn,?_⟩⟩
  filter_upwards [he] with s hs
  simpa only [zpow_neg_one, smul_eq_mul, div_eq_mul_inv, mul_comm] using hs

noncomputable def treg (a m : ℕ) (s : ℂ) := cc a m s / 2 * (zreg (ww m s) -
    (ww m s - 1) * ∑ k ∈ Finset.range a, d (k+1) (ww m s))

lemma treg_analytic (a m : ℕ) : AnalyticAt ℂ (treg a m) (pole m) := by
  have hw : AnalyticAt ℂ (ww m) (pole m) := (ww_diff m).analyticAt _
  have hz : AnalyticAt ℂ zreg (ww m (pole m)) := by rw [(ww_eq m _).mpr rfl]; exact zreg_analytic
  have hd : AnalyticAt ℂ (fun w => ∑ k ∈ Finset.range a, d (k+1) w) (ww m (pole m)) := (finite_diff a).analyticAt _
  have hc : AnalyticAt ℂ (fun s => cc a m s / 2) (pole m) := (cc_diff a m).analyticAt _ |>.div_const
  exact hc.mul ((hz.comp hw).sub ((hw.sub analyticAt_const).mul (hd.comp hw)))

lemma treg_eq (a m : ℕ) {s : ℂ} (hs : s ≠ pole m) : treg a m s = (s-pole m) * tr a m s := by
  have hw : ww m s - 1 = 2 * (s-pole m) := by unfold ww pole; ring
  rw [treg, zreg, Function.update_of_ne (fun h => hs ((ww_eq m s).mp h))]
  rw [tr, tz, hw]
  ring

lemma treg_ne {a : ℕ} (ha : 0 < a) (m : ℕ) : treg a m (pole m) ≠ 0 := by
  rw [treg, (ww_eq m _).mpr rfl]
  simp only [zreg, Function.update_self, sub_self, zero_mul, sub_zero, mul_one]
  have hcf : (ascPochhammer ℂ m).eval (pole m) ≠ 0 := by
    rw [ap_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi he
    have hre := congrArg Complex.re he
    simp [pole] at hre
    have hil : i+1 ≤ m := by have := Finset.mem_range.mp hi; omega
    have hreal : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hil
    linarith
  exact div_ne_zero (mul_ne_zero (div_ne_zero hcf (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) (pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne'))) (by norm_num)

lemma ff_pole {a : ℕ} (ha : 0 < a) (m : ℕ) :
    MeromorphicAt (ff a) (pole m) ∧ meromorphicOrderAt (ff a) (pole m) = ((-1 : ℤ) : WithTop ℤ) := by
  let z := pole m
  obtain ⟨N,hN⟩ := exists_tail z
  have hwm : ww m z = 1 := (ww_eq m _).mpr rfl
  have hmN : m ∈ Finset.range N := by
    apply Finset.mem_range.mpr
    by_contra! h
    have hle : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    have hr := congrArg Complex.re hwm
    rw [ww_re, Complex.one_re] at hr
    rw [ww_re] at hN
    linarith
  let H : ℂ → ℂ := fun s => (∑ j ∈ (Finset.range N).erase m, tr a j s) + ft a N s
  have hH : AnalyticAt ℂ H z := by
    apply (analytic_fs _ (tr a) _ ?_).add (ft_analytic ha hN)
    intro j hj
    exact tr_analytic a j (fun he => (Finset.mem_erase.mp hj).1 (pole_inj he.symm))
  let G : ℂ → ℂ := fun s => treg a m s + (s-z) * H s
  have hG : AnalyticAt ℂ G z :=
    (treg_analytic a m).add ((analyticAt_id.sub analyticAt_const).mul hH)
  have hn : G z ≠ 0 := by simpa [G, z] using treg_ne ha m
  refine simple_of_local hG hn ?_
  have hcont : Continuous (fun s => (ww N s).re) := Complex.continuous_re.comp (ww_diff N).continuous
  have he : ∀ᶠ s in 𝓝[≠] z, 1 < (ww N s).re :=
    (isOpen_lt continuous_const hcont).eventually_mem (show z ∈ {s | 1 < (ww N s).re} from hN) |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [he, self_mem_nhdsWithin (a := z) (s := ({z} : Set ℂ)ᶜ)] with s hs hsz
  have hne : s - z ≠ 0 := sub_ne_zero.mpr (show s ≠ z from hsz)
  have hf := ff_split (N := N) (tr_summable ha hs)
  rw [← Finset.sum_erase_add _ _ hmN] at hf
  change ff a s = (treg a m s + (s-z) * ((∑ j ∈ (Finset.range N).erase m, tr a j s) + ft a N s)) / (s-z)
  rw [hf, treg_eq a m (show s ≠ pole m from hsz)]
  dsimp [z] at hne ⊢
  field_simp [hne]
  ring

lemma ff_regular {a : ℕ} (ha : 0 < a) {s : ℂ} (hs : s ∉ Set.range pole) : AnalyticAt ℂ (ff a) s := by
  obtain ⟨N,hN⟩ := exists_tail s
  have h : AnalyticAt ℂ (fun z => (∑ j ∈ Finset.range N, tr a j z) + ft a N z) s :=
    (analytic_fs _ (tr a) s (fun j _ => tr_analytic a j (fun he => hs ⟨j,he.symm⟩))).add (ft_analytic ha hN)
  apply h.congr
  have hc : Continuous (fun z => (ww N z).re) := Complex.continuous_re.comp (ww_diff N).continuous
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (show s ∈ {z | 1 < (ww N z).re} from hN)] with z hz
  exact (ff_split (tr_summable ha hz)).symm

end OMA.S_mo_282319

open OMA.S_mo_282319

theorem OMA.solution : type_of% @OMA.S_mo_282319.main := by
  intro a ha
  refine ⟨ff a, ?_, ?_, ?_, fun m => (ff_pole ha m).2⟩
  · intro s
    by_cases hs : s ∈ Set.range pole
    · obtain ⟨m,rfl⟩ := hs
      exact (ff_pole ha m).1
    · exact (ff_regular ha hs).meromorphicAt
  · intro s hs
    exact orig_sum ha hs
  · intro s _
    obtain ⟨N,hN⟩ := exists_tail s
    have h : HasSum (fun j => tr a j s) (ff a s) := (tr_summable ha hN).hasSum
    simpa only [tr, cc, cf, tz, ww, d, Complex.cpow_eq_pow, div_mul_eq_mul_div] using h
