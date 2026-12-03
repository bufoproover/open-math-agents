import OMAStatements.S_mo_456388

open Filter
open scoped Topology BigOperators

namespace OMA.S_mo_456388

lemma weak_test {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] {s : ℕ → E} :
    Tendsto (fun n => toWeakSpace ℂ E (s n)) atTop (𝓝 0) ↔
    ∀ f : StrongDual ℂ E, Tendsto (fun n => f (s n)) atTop (𝓝 0) := by
  let W := toWeakSpace ℂ E
  let P (x : WeakSpace ℂ E) (f : StrongDual ℂ E) := f (W.symm x)
  have hi : Topology.IsInducing P := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff, tendsto_pi_nhds]
  change (∀ f : StrongDual ℂ E, Tendsto (fun n => f (W.symm (W (s n)))) atTop (𝓝 (f (W.symm 0)))) ↔ _
  simp only [LinearEquiv.symm_apply_apply, map_zero]

lemma wstar_test {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] {s : ℕ → StrongDual ℂ E}
    (hs : Tendsto (fun n => StrongDual.toWeakDual (s n)) atTop (𝓝 0)) (f : E) :
    Tendsto (fun n => s n f) atTop (𝓝 0) := by
  change Tendsto ((fun x : WeakDual ℂ E => x f) ∘ fun n => StrongDual.toWeakDual (s n)) atTop (𝓝 ((0 : WeakDual ℂ E) f))
  exact (WeakDual.eval_continuous (𝕜 := ℂ) f).continuousAt.tendsto.comp hs

lemma bound_probe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {s : ℕ → StrongDual ℂ E} (hs : ∀ f : E, Tendsto (fun n => s n f) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ‖s n‖ ≤ C := by
  obtain ⟨M, hM⟩ := banach_steinhaus (g := s) (fun f => by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hs f) 1 zero_lt_one
    refine ⟨1 + ∑ n ∈ Finset.range N, ‖s n f‖, fun n => ?_⟩
    by_cases hn : N ≤ n
    · have hnn : ‖s n f‖ < 1 := by simpa using hN n hn
      linarith [Finset.sum_nonneg (s := Finset.range N) (fun i _ => norm_nonneg (s i f))]
    · have hh : ‖s n f‖ ≤ ∑ i ∈ Finset.range N, ‖s i f‖ :=
        Finset.single_le_sum (fun i _ => norm_nonneg (s i f)) (Finset.mem_range.mpr (lt_of_not_ge hn))
      linarith)
  exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), fun n => (hM n).trans (le_max_left ..)⟩

lemma real_probe (u : ℕ → ℝ) (C : ℝ) (h : ∀ t : Finset ℕ, |∑ n ∈ t, u n| ≤ C) :
    Tendsto u atTop (𝓝 0) := by
  classical
  have hb (s : Finset ℕ) : ∑ n ∈ s, |u n| ≤ 2*C := by
    have he : (∑ n ∈ s, |u n|) = (∑ n ∈ s.filter (fun n => 0 ≤ u n), u n) - (∑ n ∈ s.filter (fun n => ¬ 0 ≤ u n), u n) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun n => 0 ≤ u n) (fun n => |u n|)]
      rw [Finset.sum_congr rfl (g := u) (fun n hn => abs_of_nonneg (Finset.mem_filter.mp hn).2)]
      rw [Finset.sum_congr rfl (g := fun n => - u n) (fun n hn => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hn).2)), Finset.sum_neg_distrib]
      abel
    rw [he]
    linarith [(abs_le.mp (h (s.filter (fun n => 0 ≤ u n)))).2, (abs_le.mp (h (s.filter (fun n => ¬ 0 ≤ u n)))).1]
  have hs : Summable (fun n => |u n|) := summable_of_sum_le (fun _ => abs_nonneg _) hb
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hs.tendsto_atTop_zero)

lemma complex_probe (u : ℕ → ℂ) (C : ℝ) (h : ∀ t : Finset ℕ, ‖∑ n ∈ t, u n‖ ≤ C) :
    Tendsto u atTop (𝓝 0) := by
  have hr := real_probe (fun n => (u n).re) C (fun t => by
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans (h t))
  have hi := real_probe (fun n => (u n).im) C (fun t => by
    rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans (h t))
  have hh := (Complex.continuous_ofReal.tendsto 0).comp hr |>.add (((Complex.continuous_ofReal.tendsto 0).comp hi).mul_const Complex.I)
  simpa [Function.comp_def, Complex.re_add_im] using hh

variable {A : Type*} [NonUnitalCStarAlgebra A]

noncomputable def pre (T : A →L[ℂ] A) : StrongDual ℂ A →L[ℂ] StrongDual ℂ A :=
  (ContinuousLinearMap.compL ℂ A A ℂ).flip T

noncomputable abbrev leftM (e : A) := ContinuousLinearMap.mul ℂ A e
noncomputable abbrev rightM (e : A) := (ContinuousLinearMap.mul ℂ A).flip e
noncomputable def tail (e : A) : A →L[ℂ] A :=
  ContinuousLinearMap.id ℂ A - leftM e - rightM e + (leftM e).comp (rightM e)

lemma tail_apply (e a : A) : tail e a = a-e*a-a*e+e*a*e := by
  change a - e*a - a*e + e*(a*e) = _
  rw [mul_assoc]

lemma pre_tail (e : A) (f : StrongDual ℂ A) :
    pre (tail e) f = f - pre (leftM e) f - pre (rightM e) f + pre ((leftM e).comp (rightM e)) f := by
  ext a
  change f (a - e*a - a*e + e*(a*e)) = f a - f (e*a) - f (a*e) + f (e*(a*e))
  simp only [map_add, map_sub]

lemma cut_mem (x : ↥(multiplierSet A)) (a : A) :
    (∃ b : A, ∀ f : StrongDual ℂ A, f b = x.val (pre (leftM a) f)) ∧
    (∃ b : A, ∀ f : StrongDual ℂ A, f b = x.val (pre (rightM a) f)) ∧
    (∃ b : A, ∀ f : StrongDual ℂ A, f b = x.val (pre ((leftM a).comp (rightM a)) f)) := by
  rcases x.property a with ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
  have hright (f : StrongDual ℂ A) : f c = x.val (pre (rightM a) f) :=
    congrArg (fun g : StrongDual ℂ (StrongDual ℂ A) => g f) hc
  exact ⟨⟨b, fun f => congrArg (fun g : StrongDual ℂ (StrongDual ℂ A) => g f) hb⟩,
    ⟨c, hright⟩, ⟨a*c, fun f => hright (pre (leftM a) f)⟩⟩

lemma cut_probe (h : DunfordPettisProperty (StrongDual ℂ A)) (y : ℕ → StrongDual ℂ A)
    (x : ℕ → ↥(multiplierSet A))
    (hy : Tendsto (fun n => toWeakSpace ℂ (StrongDual ℂ A) (y n)) atTop (𝓝 0))
    (hx : ∀ f : StrongDual ℂ A, Tendsto (fun n => (x n).val f) atTop (𝓝 0))
    (T : A →L[ℂ] A)
    (hT : ∀ n, ∃ b : A, ∀ f : StrongDual ℂ A, f b = (x n).val (pre T f)) :
    Tendsto (fun n => (x n).val (pre T (y n))) atTop (𝓝 0) := by
  choose b hb using hT
  let j := NormedSpace.inclusionInDoubleDual ℂ A
  have hh : Tendsto (fun n => toWeakSpace ℂ (StrongDual ℂ (StrongDual ℂ A)) (j (b n))) atTop (𝓝 0) := by
    refine (weak_test (s := fun n => j (b n))).mpr ?_
    intro f
    have hfb := hx (pre T (f.comp j))
    convert hfb using 1
    ext n
    exact hb n (f.comp j)
  have hd := h y (fun n => j (b n)) hy hh
  convert hd using 1
  ext n
  exact (hb n (y n)).symm

lemma remainder_id (u : StrongDual ℂ (StrongDual ℂ A)) (e : A) (f : StrongDual ℂ A) :
    u f - u (pre (tail e) f) = (u (pre (leftM e) f) + u (pre (rightM e) f)) - u (pre ((leftM e).comp (rightM e)) f) := by
  rw [pre_tail]
  simp only [map_add, map_sub]
  abel

section
variable [PartialOrder A]

lemma select_probe (y : ℕ → StrongDual ℂ A) (r : ℝ)
    (step : ∀ (e : A), 0 ≤ e → ‖e‖ < 1 → ∀ k : ℕ,
      ∃ (b : A) (n : ℕ) (z : A), e ≤ b ∧ ‖b‖ < 1 ∧ k ≤ n ∧ 0 ≤ z ∧ z ≤ b-e ∧ r < ‖y n z‖) :
    ∃ (e z : ℕ → A) (n : ℕ → ℕ),
      (∀ k, 0 ≤ e k) ∧ (∀ k, ‖e k‖ ≤ 1) ∧ (∀ k, 0 ≤ z k) ∧
      (∀ k, z k ≤ e (k+1) - e k) ∧ (∀ k, k ≤ n k) ∧ (∀ k, r < ‖y (n k) (z k)‖) := by
  classical
  let P := {e : A // 0 ≤ e ∧ ‖e‖ < 1}
  have hstep (e : P) (k : ℕ) : ∃ (b : P) (n : ℕ) (z : A),
      e.val ≤ b.val ∧ k ≤ n ∧ 0 ≤ z ∧ z ≤ b.val-e.val ∧ r < ‖y n z‖ := by
    obtain ⟨b, n, z, hbe, hb, hn, hz, hzb, hf⟩ := step e.val e.property.1 e.property.2 k
    exact ⟨⟨b, e.property.1.trans hbe, hb⟩, n, z, hbe, hn, hz, hzb, hf⟩
  choose b n z hb hn hz hzb hf using hstep
  let E : ℕ → P := fun k => Nat.rec ⟨0, by simp⟩ (fun i e => b e i) k
  exact ⟨fun k => (E k).val, fun k => z (E k) k, fun k => n (E k) k,
    fun k => (E k).property.1, fun k => (E k).property.2.le, fun k => hz (E k) k,
    fun k => hzb (E k) k, fun k => hn (E k) k, fun k => hf (E k) k⟩

variable [StarOrderedRing A]

lemma order_probe (d a : A) (hd : 0 ≤ d) (hd' : ‖d‖ ≤ 1) (ha : 0 ≤ a) (ha' : ‖a‖ ≤ 1) :
    0 ≤ d*a*d ∧ d*a*d ≤ d := by
  have hstar := hd.star_eq
  refine ⟨?_, ?_⟩
  · simpa only [hstar] using star_left_conjugate_nonneg ha d
  have hdd : 0 ≤ d*d := by simpa only [hstar] using star_mul_self_nonneg d
  have ht : d*a*d ≤ d*d := calc
    _ ≤ ‖a‖ • (d*d) := by simpa only [hstar] using CStarAlgebra.star_left_conjugate_le_norm_smul (a := d) ha.isSelfAdjoint
    _ ≤ d*d := by
      nth_rw 2 [← one_smul ℝ (d*d)]
      exact smul_le_smul_of_nonneg_right ha' hdd
  refine ht.trans ((Unitization.inr_le_iff _ _ hdd.isSelfAdjoint hd.isSelfAdjoint).mp ?_)
  rw [Unitization.inr_mul, ← sq]
  have hdU := CStarAlgebra.inr_mem_Icc_iff_norm_le.mpr ⟨hd, hd'⟩
  simpa using CStarAlgebra.pow_antitone hdU.1 hdU.2 (one_le_two : 1 ≤ (2 : ℕ))

lemma next_probe (e a : A) (he : 0 ≤ e) (he' : ‖e‖ < 1) (f : StrongDual ℂ A) (r : ℝ)
    (hr : r < ‖f (a - e*a - a*e + e*a*e)‖) :
    ∃ b : A, e ≤ b ∧ ‖b‖ < 1 ∧ r < ‖f ((b-e)*a*(b-e))‖ := by
  let l := CStarAlgebra.approximateUnit A
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit A
  have hba : Tendsto (fun b : A => b*a) l (𝓝 a) := hl.tendsto_mul_right a
  have hab : Tendsto (fun b : A => a*b) l (𝓝 a) := hl.tendsto_mul_left a
  have hn : Tendsto (fun b : A => (b-e)*a*(b-e)) l (𝓝 (a - e*a - a*e + e*a*e)) := by
    have h2 : Tendsto (fun b : A => (b*a)*b - (e*a)*b - (b*a)*e + e*a*e) l
        (𝓝 (a - e*a - a*e + e*a*e)) := by
      have hbb : Tendsto (fun b : A => b*(a*b)) l (𝓝 a) := by
        have hd : Tendsto (fun b : A => b*(a*b-a)) l (𝓝 0) := by
          have hlim : Tendsto (fun b : A => ‖a*b-a‖) l (𝓝 0) := by
            simpa using (hab.sub (tendsto_const_nhds (x := a))).norm
          refine squeeze_zero_norm' ?_ hlim
          filter_upwards [hl.eventually_norm] with b hb
          exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
        simpa only [mul_sub, sub_add_cancel, zero_add] using hd.add hba
      simpa only [mul_assoc] using (((hbb.sub (hl.tendsto_mul_left (e*a))).sub (hba.mul_const e)).add (tendsto_const_nhds (x := e*a*e)))
    convert h2 using 1
    ext b
    noncomm_ring
  have hv : ∀ᶠ b in l, r < ‖f ((b-e)*a*(b-e))‖ := ((f.continuous.tendsto _).comp hn).norm.eventually (lt_mem_nhds hr)
  have hevent : ∀ᶠ b in l, e ≤ b := (CStarAlgebra.hasBasis_approximateUnit A).eventually_iff.mpr ⟨e, ⟨he, he'⟩, fun {_} hb => hb.1⟩
  obtain ⟨b, hb, hbe⟩ := (CStarAlgebra.hasBasis_approximateUnit A).eventually_iff.mp (hv.and hevent)
  have hmem : b ∈ {x : A | b ≤ x} ∩ Metric.closedBall 0 1 := ⟨le_rfl, by simpa using hb.2.le⟩
  exact ⟨b, (hbe hmem).2, hb.2, (hbe hmem).1⟩

lemma positive_probe (g : StrongDual ℂ A) (r : ℝ) (hr : 0 < r) (hg : 4*r < ‖g‖) :
    ∃ a : A, 0 ≤ a ∧ ‖a‖ ≤ 1 ∧ r < ‖g a‖ := by
  by_contra! hh
  apply (not_le_of_gt hg)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro a ha
  obtain ⟨p, hp, hpn, he⟩ := CStarAlgebra.exists_sum_four_nonneg a
  rw [he, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 4, r := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [map_smul, norm_smul, norm_pow] using hh (p i) (hp i) ((hpn i).trans ha.le)
    _ = 4*r := by norm_num

lemma sums_probe (e z : ℕ → A) (he : ∀ n, 0 ≤ e n) (he' : ∀ n, ‖e n‖ ≤ 1)
    (hz : ∀ n, 0 ≤ z n) (hz' : ∀ n, z n ≤ e (n+1) - e n) (s : Finset ℕ) : ‖∑ i ∈ s, z i‖ ≤ 1 := by
  have hh (n : ℕ) : ∑ i ∈ Finset.range n, z i ≤ e n := by
    induction n with
    | zero => simpa using he 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        _ ≤ e n + (e (n+1) - e n) := add_le_add ih (hz' n)
        _ = e (n+1) := by abel
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.range N := fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hz i)).trans (hh N)
  exact (CStarAlgebra.norm_le_norm_of_nonneg_of_le (Finset.sum_nonneg (fun i _ => hz i)) hle).trans (he' N)

end
end OMA.S_mo_456388

open OMA.S_mo_456388

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_456388.main := by
  intro A _ h y x hy hx
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hx' : ∀ f : StrongDual ℂ A, Tendsto (fun n => (x n).val f) atTop (𝓝 0) :=
    fun f => wstar_test (s := fun n => (x n).val) hx f
  obtain ⟨C, hC, hCx⟩ := bound_probe (s := fun n => (x n).val) hx'
  have hcut (e : A) : Tendsto (fun n => (x n).val (y n) - (x n).val (pre (tail e) (y n))) atTop (𝓝 0) := by
    have hL := cut_probe h y x hy hx' (leftM e) (fun n => (cut_mem (x n) e).1)
    have hR := cut_probe h y x hy hx' (rightM e) (fun n => (cut_mem (x n) e).2.1)
    have hLR := cut_probe h y x hy hx' ((leftM e).comp (rightM e)) (fun n => (cut_mem (x n) e).2.2)
    simpa only [remainder_id, add_zero, sub_zero] using (hL.add hR).sub hLR
  by_contra hnot
  have hbad : ¬ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ‖(x n).val (y n)‖ < ε := by
    simpa only [Metric.tendsto_atTop, dist_zero_right] using hnot
  push Not at hbad
  obtain ⟨ε, hε, hbad⟩ := hbad
  let r := ε / (8*C)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrC : C * (4*r) = ε/2 := by dsimp [r]; field_simp; ring
  have step (e : A) (he : 0 ≤ e) (he' : ‖e‖ < 1) (k : ℕ) :
      ∃ (b : A) (n : ℕ) (z : A), e ≤ b ∧ ‖b‖ < 1 ∧ k ≤ n ∧ 0 ≤ z ∧ z ≤ b-e ∧ r < ‖y n z‖ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcut e) (ε/2) (by positivity)
    obtain ⟨n, hn, hxn⟩ := hbad (max N k)
    have hsmall : ‖(x n).val (y n) - (x n).val (pre (tail e) (y n))‖ < ε/2 := by
      simpa only [dist_zero_right] using hN n ((le_max_left N k).trans hn)
    let g := pre (tail e) (y n)
    have hnorm : ‖(x n).val g‖ ≤ C * ‖g‖ :=
      ((x n).val.le_opNorm g).trans (mul_le_mul_of_nonneg_right (hCx n) (norm_nonneg _))
    have hbig : ε/2 < ‖(x n).val g‖ := by
      have hh := norm_le_norm_sub_add ((x n).val (y n)) ((x n).val g)
      change ‖(x n).val (y n) - (x n).val g‖ < ε/2 at hsmall
      linarith
    have hgn : 4*r < ‖g‖ := lt_of_mul_lt_mul_left (hrC ▸ hbig.trans_le hnorm) hC.le
    obtain ⟨a, ha, ha', hga⟩ := positive_probe g r hr hgn
    change r < ‖y n (tail e a)‖ at hga
    rw [tail_apply] at hga
    obtain ⟨b, hbe, hb, htest⟩ := next_probe e a he he' (y n) r hga
    have hd : 0 ≤ b-e := sub_nonneg.mpr hbe
    have hd' : ‖b-e‖ ≤ 1 := (CStarAlgebra.norm_le_norm_of_nonneg_of_le hd (sub_le_self _ he)).trans hb.le
    obtain ⟨hz, hzb⟩ := order_probe (b-e) a hd hd' ha ha'
    exact ⟨b, n, (b-e)*a*(b-e), hbe, hb, (le_max_right N k).trans hn, hz, hzb, htest⟩
  obtain ⟨e, z, n, he, he', hz, hz', hn, htest⟩ := select_probe y r step
  have hnlim : Tendsto n atTop atTop := tendsto_atTop.mpr (fun k => eventually_atTop.mpr ⟨k, fun i hi => hi.trans (hn i)⟩)
  let j := NormedSpace.inclusionInDoubleDual ℂ A
  have hzlim : Tendsto (fun k => toWeakSpace ℂ (StrongDual ℂ (StrongDual ℂ A)) (j (z k))) atTop (𝓝 0) := by
    refine (weak_test (s := fun k => j (z k))).mpr (fun f => ?_)
    apply complex_probe _ ‖f.comp j‖
    intro s
    change ‖∑ k ∈ s, (f.comp j) (z k)‖ ≤ ‖f.comp j‖
    rw [← map_sum]
    exact ((f.comp j).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left (sums_probe e z he he' hz hz' s) (norm_nonneg (f.comp j)))
  have hp := h (fun k => y (n k)) (fun k => j (z k)) (hy.comp hnlim) hzlim
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hp r hr
  have hh : ‖y (n K) (z K)‖ < r := by
    simpa only [dist_zero_right, j, NormedSpace.dual_def] using hK K le_rfl
  exact (not_lt_of_ge hh.le) (htest K)
