import OMAStatements.S_mo_462839

open Set Filter MeasureTheory
open scoped Topology NNReal BigOperators

namespace Annulus

abbrev I := Icc (0 : ℝ) 1

lemma smallDeriv (n : ℕ) {f : ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (hf : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) J)
    {d : ℝ} (hd : 0 < d) (A a : ℝ) (x : ℕ → ℝ)
    (hx : ∀ i < 2^n, x i ∈ J ∧ |f (x i) - a| ≤ A * (d/2)^n)
    (hgap : ∀ i j, i < j → j < 2^n → d ≤ x j - x i) :
    ∃ y ∈ J, |iteratedDeriv n f y - (if n = 0 then a else 0)| ≤ A := by
  induction n generalizing f a x with
  | zero =>
    obtain ⟨hm,hb⟩ := hx 0 (by simp)
    exact ⟨x 0, hm, by simpa using hb⟩
  | succ n ih =>
    have he : 2^(n+1) = 2^n * 2 := pow_succ _ _
    have hy : ∀ i < 2^n, ∃ y ∈ Ioo (x (2*i)) (x (2*i+1)),
        y ∈ J ∧ |deriv f y - 0| ≤ A * (d/2)^n := by
      intro i hi
      have hi' : 2*i+1 < 2^(n+1) := by rw [he]; omega
      have hl := hx (2*i) (by omega)
      have hr := hx (2*i+1) hi'
      have hg := hgap (2*i) (2*i+1) (by omega) hi'
      have hlt : x (2*i) < x (2*i+1) := by linarith
      have hsub := hJ.ordConnected.out hl.1 hr.1
      have hdiff : DifferentiableOn ℝ f J := by simpa using hf 0 (by omega)
      obtain ⟨y, hym, hye⟩ := exists_deriv_eq_slope f hlt
        (hdiff.continuousOn.mono hsub) (hdiff.mono (Ioo_subset_Icc_self.trans hsub))
      refine ⟨y, hym, hsub (Ioo_subset_Icc_self hym), ?_⟩
      rw [sub_zero, hye, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)]
      have hb : 0 ≤ A * (d/2)^n := by
        have hh := (abs_nonneg _).trans hl.2
        rw [pow_succ, ← mul_assoc] at hh
        exact nonneg_of_mul_nonneg_left hh (by positivity)
      have hm : |f (x (2*i+1)) - f (x (2*i))| ≤ 2 * (A * (d/2)^(n+1)) := by
        rw [abs_le] at hl hr ⊢
        constructor <;> linarith [hl.2.1, hl.2.2, hr.2.1, hr.2.2]
      rw [pow_succ, ← mul_assoc] at hm
      nlinarith [mul_le_mul_of_nonneg_left hg hb]
    let y (i : ℕ) : ℝ := if hi : i < 2^n then (hy i hi).choose else 0
    have hm (i : ℕ) (hi : i < 2^n) : y i ∈ Ioo (x (2*i)) (x (2*i+1)) ∧
        y i ∈ J ∧ |deriv f (y i) - 0| ≤ A * (d/2)^n := by
      simpa only [y, dif_pos hi] using (hy i hi).choose_spec
    obtain ⟨u, hu, hub⟩ := ih (f := deriv f) (a := 0) (x := y) (by
      intro k hk
      rw [← iteratedDeriv_succ']
      exact hf (k+1) (by omega)) (fun i hi => (hm i hi).2) (by
      intro i j hij hj
      have hp := (hm i (hij.trans hj)).1.2
      have hq := (hm j hj).1.1
      have hh := hgap (2*i+1) (2*j) (by omega) (by rw [he]; omega)
      linarith)
    exact ⟨u, hu, by simpa [iteratedDeriv_succ'] using hub⟩

lemma orderedPoints {d : ℝ} (hd : 0 < d) (k : ℕ) {s : Set ℝ}
    (hs : BddBelow s) (hv : ENNReal.ofReal ((k : ℝ) * (2*d)) < volume s) :
    ∃ x : ℕ → ℝ, (∀ i < k, x i ∈ s) ∧
      (∀ i j, i < j → j < k → d ≤ x j - x i) := by
  induction k generalizing s with
  | zero => exact ⟨fun _ => 0, by omega, by omega⟩
  | succ k ih =>
    have hsne : s.Nonempty := by
      contrapose! hv
      rw [hv, measure_empty]
      exact bot_le
    obtain ⟨p, hp, hpl⟩ := exists_lt_of_csInf_lt hsne (show sInf s < sInf s + d by linarith)
    let t := s ∩ Ici (p+d)
    have hsub : s ⊆ Icc (p-d) (p+d) ∪ t := by
      intro y hy
      have hl := csInf_le hs hy
      by_cases hy' : p+d ≤ y
      · exact Or.inr ⟨hy, hy'⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    have ht : ENNReal.ofReal ((k : ℝ) * (2*d)) < volume t := by
      by_contra! hh
      have hle := (measure_mono hsub).trans (measure_union_le (μ := volume) (Icc (p-d) (p+d)) t)
      rw [Real.volume_Icc, show p+d-(p-d) = 2*d by ring] at hle
      have hb := hle.trans (add_le_add_right hh (ENNReal.ofReal (2*d)))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hb
      apply (not_le_of_gt hv)
      convert hb using 2 <;> push_cast <;> ring
    obtain ⟨x, hx, hgap⟩ := ih (hs.mono inter_subset_left) ht
    let y : ℕ → ℝ | 0 => p | i+1 => x i
    refine ⟨y, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hp
      | succ i => exact (hx i (by omega)).1
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero =>
          have hh : p+d ≤ x j := (hx j (by omega)).2
          change d ≤ x j - p
          linarith
        | succ i => exact hgap i j (by omega) (by omega)

lemma localBound (n : ℕ) (hn : 0 < n) {g : ℝ → ℝ} {J : Set ℝ} (hsub : J ⊆ I)
    (hJ : Convex ℝ J) (hf : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k g) J)
    {A e : ℝ} (he : 0 < e) (hb : ∀ x ∈ J, A < |iteratedDeriv n g x|) (a : ℝ) :
    volume {x ∈ J | |g x - a| ≤ A * e^n} ≤ ENNReal.ofReal ((2:ℝ)^n * (4*e)) := by
  let S := {x ∈ J | |g x - a| ≤ A * e^n}
  have hS : BddBelow S := ⟨0, fun x (hx : x ∈ S) => (hsub hx.1).1⟩
  by_contra! hh
  have hv : ENNReal.ofReal ((↑((2:ℕ)^n) : ℝ) * (2*(2*e))) < volume S := by
    convert hh using 2 <;> push_cast <;> ring
  obtain ⟨x, hx, hgap⟩ := orderedPoints (d := 2*e) (by positivity) (2^n) hS hv
  obtain ⟨y, hy, hy'⟩ := smallDeriv n hJ hf (show 0 < 2*e by positivity) A a x
    (by
      intro i hi
      have hhx : x i ∈ J ∧ |g (x i) - a| ≤ A * e^n := hx i hi
      simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hhx) hgap
  exact (not_le_of_gt (hb y hy)) (by simpa [hn.ne'] using hy')

lemma uniform {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℝ → ℝ}
    (hf : ∀ z, ∀ k, DifferentiableOn ℝ (iteratedDeriv k (f z)) I)
    (hc : ∀ n, ContinuousOn (fun p : ℂ × ℝ => iteratedDeriv n (f p.1) p.2) (K ×ˢ I))
    (hn : ∀ z ∈ K, ∀ x ∈ I, ∃ n : ℕ, 0 < n ∧ iteratedDeriv n (f z) x ≠ 0) :
    ∃ (N : ℕ) (c M : ℝ), 0 < N ∧ 0 < c ∧ 1 ≤ M ∧
      ∀ z ∈ K, ∀ a e : ℝ, 0 < e → e ≤ 1 →
        volume {x ∈ I | |f z x - a| ≤ c * e^N} ≤ ENNReal.ofReal (M*e) := by
  classical
  let P := K ×ˢ I
  have hloc (p : P) : ∃ (n : ℕ) (A η : ℝ), 0 < n ∧ 0 < A ∧ 0 < η ∧
      ∀ q : ℂ × ℝ, q ∈ P → q ∈ Metric.ball p.val η → A < |iteratedDeriv n (f q.1) q.2| := by
    obtain ⟨n, hn0, hne⟩ := hn p.val.1 p.prop.1 p.val.2 p.prop.2
    let A := |iteratedDeriv n (f p.val.1) p.val.2| / 2
    have hA : 0 < A := half_pos (abs_pos.mpr hne)
    obtain ⟨η, hη, hη'⟩ := Metric.continuousWithinAt_iff.mp ((hc n) p.val p.prop) A hA
    refine ⟨n, A, η, hn0, hA, hη, fun q hq hb => ?_⟩
    have hb' := hη' hq hb
    rw [Real.dist_eq] at hb'
    have hh := abs_sub_abs_le_abs_sub (iteratedDeriv n (f p.val.1) p.val.2) (iteratedDeriv n (f q.1) q.2)
    rw [abs_sub_comm] at hh
    dsimp [A] at *
    linarith
  choose n A η hn0 hA hη hb using hloc
  obtain ⟨s, hs⟩ := (hK.prod (isCompact_Icc : IsCompact I)).elim_finite_subcover
    (fun p : P => Metric.ball p.val (η p)) (fun _ => Metric.isOpen_ball) (by
      intro q hq
      exact mem_iUnion.mpr ⟨⟨q,hq⟩, Metric.mem_ball_self (hη ⟨q,hq⟩)⟩)
  let N := s.sup n + 1
  let c := (1 + ∑ i ∈ s, (A i)⁻¹)⁻¹
  have hS : 0 ≤ ∑ i ∈ s, (A i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (hA i)).le
  have hcp : 0 < 1 + ∑ i ∈ s, (A i)⁻¹ := by linarith
  have hcle (i : P) (hi : i ∈ s) : c ≤ A i := by
    have hle := Finset.single_le_sum (f := fun j => (A j)⁻¹) (fun j _ => (inv_pos.mpr (hA j)).le) hi
    dsimp [c]
    rw [← inv_inv (A i)]
    apply (inv_le_inv₀ hcp (inv_pos.mpr (hA i))).2
    linarith
  let M : ℝ := (s.card : ℝ) * ((2:ℝ)^N * 4) + 1
  have hM : 1 ≤ M := by
    have hh : 0 ≤ (s.card : ℝ) * ((2:ℝ)^N * 4) := by positivity
    dsimp only [M]
    linarith
  refine ⟨N, c, M, by omega, inv_pos.mpr hcp, hM, ?_⟩
  intro z hz a e he he1
  let T := {x ∈ I | |f z x - a| ≤ c * e^N}
  let J (i : P) := I ∩ Metric.ball i.val.2 (η i)
  let V (i : P) := if dist z i.val.1 < η i then T ∩ J i else ∅
  have hsub : T ⊆ ⋃ i ∈ s, V i := by
    intro x hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (hs (show (z,x) ∈ P from ⟨hz,hx.1⟩))
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hm
    refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    change x ∈ (if dist z i.val.1 < η i then T ∩ J i else ∅)
    rw [if_pos hm.1]
    exact ⟨hx, hx.1, hm.2⟩
  have hv (i : P) (hi : i ∈ s) : volume (V i) ≤ ENNReal.ofReal ((2:ℝ)^N * (4*e)) := by
    change volume (if dist z i.val.1 < η i then T ∩ J i else ∅) ≤ _
    by_cases hz' : dist z i.val.1 < η i
    · have hin : n i ≤ N := (Finset.le_sup hi).trans (Nat.le_succ _)
      have hwidth : c * e^N ≤ A i * e^(n i) :=
        mul_le_mul (hcle i hi) (pow_le_pow_of_le_one he.le he1 hin) (by positivity) (hA i).le
      have hb' (x : ℝ) (hx : x ∈ J i) : A i < |iteratedDeriv (n i) (f z) x| := by
        apply hb i (z,x) ⟨hz,hx.1⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hz',hx.2⟩
      have hl := localBound (n i) (hn0 i) (g := f z) (J := J i)
        inter_subset_left ((convex_Icc _ _).inter (convex_ball _ _))
        (fun k _ => (hf z k).mono inter_subset_left) he hb' a
      rw [if_pos hz']
      have hsub' : T ∩ J i ⊆ {x ∈ J i | |f z x - a| ≤ A i * e^(n i)} :=
        fun x hx => ⟨hx.2, hx.1.2.trans hwidth⟩
      refine (measure_mono hsub').trans (hl.trans ?_)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hin) (by positivity))
    · rw [if_neg hz', measure_empty]
      exact bot_le
  calc
    volume T ≤ volume (⋃ i ∈ s, V i) := measure_mono hsub
    _ ≤ ∑ i ∈ s, volume (V i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal ((2:ℝ)^N * (4*e)) := Finset.sum_le_sum hv
    _ ≤ ENNReal.ofReal (M*e) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      simp only [Finset.sum_const, nsmul_eq_mul, M]
      nlinarith

noncomputable def profile (g : ℝ → ℂ) (z : ℂ) (x : ℝ) : ℝ :=
  Complex.normSq (g x) - 2*z.re*(g x).re - 2*z.im*(g x).im

lemma nonconst {Ω : Set ℂ} {F : ℂ → ℂ} (hΩ : IsOpen Ω)
    (hseg : ∀ t ∈ I, (t : ℂ) ∈ Ω) (hF : DifferentiableOn ℂ F Ω)
    (hne : ∀ w ∈ Ω, deriv F w ≠ 0) :
    ¬ ∃ a : ℂ, EqOn (fun t : ℝ => F (t : ℂ)) (fun _ => a) I := by
  rintro ⟨a, ha⟩
  have h0 : (0 : ℝ) ∈ I := by norm_num [I]
  have hmem := hseg 0 h0
  have hf := (hF _ hmem).differentiableAt (hΩ.mem_nhds hmem)
  have hcomp := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ)
    Complex.ofRealCLM.hasDerivAt
  change HasDerivAt (fun t : ℝ => F (t : ℂ)) ((fderiv ℂ F (↑(0 : ℝ))) (↑(1 : ℝ))) 0 at hcomp
  rw [Complex.ofReal_one, ← deriv] at hcomp
  have hc : HasDerivWithinAt (fun t : ℝ => F (t : ℂ)) 0 I 0 :=
    (hasDerivWithinAt_const 0 I a).congr ha (ha h0)
  have hu : UniqueDiffWithinAt ℝ I 0 := uniqueDiffOn_Icc zero_lt_one _ h0
  exact hne _ hmem ((hcomp.hasDerivWithinAt.derivWithin hu).symm.trans (hc.derivWithin hu))

lemma profile_eq (g : ℝ → ℂ) (z : ℂ) (x : ℝ) :
    profile g z x = dist (g x) z ^ 2 - Complex.normSq z := by
  rw [dist_eq_norm, Complex.sq_norm]
  simp only [profile, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

lemma analytic_derivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : AnalyticOnNhd ℝ f I) (n : ℕ) :
    AnalyticOnNhd ℝ (iteratedDeriv n f) I := by
  intro x hx
  rw [iteratedDeriv_eq_iterate]
  exact (hf x hx).iterated_deriv n

lemma analyticProfile {g : ℝ → ℂ} (hg : AnalyticOnNhd ℝ g I) :
    (∀ z, AnalyticOnNhd ℝ (profile g z) I) ∧
    ∀ (K : Set ℂ) n, ContinuousOn (fun p : ℂ × ℝ => iteratedDeriv n (profile g p.1) p.2) (K ×ˢ I) := by
  let u : ℝ → ℝ := fun x => (g x).re
  let v : ℝ → ℝ := fun x => (g x).im
  let w : ℝ → ℝ := fun x => Complex.normSq (g x)
  have hu : AnalyticOnNhd ℝ u I := fun x hx => (Complex.reCLM.analyticAt (g x)).comp (hg x hx)
  have hv : AnalyticOnNhd ℝ v I := fun x hx => (Complex.imCLM.analyticAt (g x)).comp (hg x hx)
  have hw : AnalyticOnNhd ℝ w I := by
    intro x hx
    change AnalyticAt ℝ (fun t => u t * u t + v t * v t) x
    exact ((hu x hx).fun_mul (hu x hx)).fun_add ((hv x hx).fun_mul (hv x hx))
  refine ⟨?_, ?_⟩
  · intro z x hx
    exact ((hw x hx).sub (analyticAt_const.mul (hu x hx))).sub (analyticAt_const.mul (hv x hx))
  · intro K n
    have hc (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f I) :
        ContinuousOn (fun p : ℂ × ℝ => iteratedDeriv n f p.2) (K ×ˢ I) :=
      (analytic_derivs hf n).continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2)
    have hcr : ContinuousOn (fun p : ℂ × ℝ => 2*p.1.re) (K ×ˢ I) :=
      (continuous_const.mul (Complex.continuous_re.comp continuous_fst)).continuousOn
    have hci : ContinuousOn (fun p : ℂ × ℝ => 2*p.1.im) (K ×ˢ I) :=
      (continuous_const.mul (Complex.continuous_im.comp continuous_fst)).continuousOn
    refine (((hc w hw).sub (hcr.mul (hc u hu))).sub (hci.mul (hc v hv))).congr ?_
    rintro ⟨z,x⟩ hx
    change iteratedDeriv n (fun t => w t - (2*z.re)*u t - (2*z.im)*v t) x =
      iteratedDeriv n w x - (2*z.re)*iteratedDeriv n u x - (2*z.im)*iteratedDeriv n v x
    have hU : AnalyticAt ℝ (fun t => (2*z.re)*u t) x := analyticAt_const.fun_mul (hu x hx.2)
    have hV : AnalyticAt ℝ (fun t => (2*z.im)*v t) x := analyticAt_const.fun_mul (hv x hx.2)
    have hw' := hw x hx.2
    rw [iteratedDeriv_fun_sub (n := n) (hw'.fun_sub hU).contDiffAt hV.contDiffAt,
      iteratedDeriv_fun_sub (n := n) hw'.contDiffAt hU.contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

lemma exists_positive_order {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f I)
    (hn : ¬ ∃ a : ℝ, EqOn f (fun _ => a) I) {x : ℝ} (hx : x ∈ I) :
    ∃ n : ℕ, 0 < n ∧ iteratedDeriv n f x ≠ 0 := by
  let h := fun t => f t - f x
  have hh : AnalyticOnNhd ℝ h I := fun t ht => (hf t ht).sub analyticAt_const
  have hne : analyticOrderAt h x ≠ ⊤ := by
    intro he
    have hz : h =ᶠ[𝓝 x] 0 := analyticOrderAt_eq_top.mp he
    have hZ := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      ((convex_Icc (0 : ℝ) 1).isPreconnected) hx hz
    exact hn ⟨f x, fun t ht => sub_eq_zero.mp (hZ ht)⟩
  let n := analyticOrderNatAt h x
  have ho : analyticOrderAt h x = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt hne).symm
  have hnz := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hh x hx)).mp ho).2
  have hn0 : 0 < n := by
    by_contra! hn0
    have he : n = 0 := by omega
    rw [he, iteratedDeriv_zero] at hnz
    exact hnz (show h x = 0 from sub_self _)
  refine ⟨n, hn0, ?_⟩
  have he := iteratedDeriv_fun_sub (n := n) (hf x hx).contDiffAt
    (analyticAt_const (v := f x) (x := x)).contDiffAt
  rw [iteratedDeriv_const, if_neg hn0.ne', sub_zero] at he
  exact fun hz => hnz (he.trans hz)

lemma profile_nonconstant {g : ℝ → ℂ} (hg : ¬ ∃ a : ℂ, EqOn g (fun _ => a) I)
    {z : ℂ} (hz : z ∈ g '' I) : ¬ ∃ a : ℝ, EqOn (profile g z) (fun _ => a) I := by
  rintro ⟨a, ha⟩
  obtain ⟨t, ht, rfl⟩ := hz
  apply hg
  refine ⟨g t, ?_⟩
  intro u hu
  have h1 := ha ht
  have h2 := ha hu
  rw [profile_eq, dist_self, zero_pow (by norm_num : (2:ℕ) ≠ 0)] at h1
  rw [profile_eq] at h2
  change (0 : ℝ) - Complex.normSq (g t) = a at h1
  change dist (g u) (g t) ^ 2 - Complex.normSq (g t) = a at h2
  have he : dist (g u) (g t) ^ 2 = 0 := by linarith
  exact dist_eq_zero.mp (mul_self_eq_zero.mp (by simpa [pow_two] using he))

lemma lip {g : ℝ → ℂ} (hg : AnalyticOnNhd ℝ g I) :
    ∃ L : ℝ≥0, 0 < (L : ℝ) ∧ LipschitzOnWith L g I := by
  have hc : ContinuousOn (deriv g) I := fun x hx => (hg x hx).deriv.continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact I).exists_bound_of_continuousOn hc
  let L : ℝ≥0 := ⟨max 1 B, le_trans zero_le_one (le_max_left ..)⟩
  refine ⟨L, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun x hx => (hg x hx).differentiableAt) _ (convex_Icc _ _)
  intro x hx
  exact (hB x hx).trans (le_max_right ..)

lemma bandMeasure {g : ℝ → ℂ} {L : ℝ≥0} (hg : LipschitzOnWith L g I)
    (hL : 0 < (L : ℝ)) {N : ℕ} {c M : ℝ} (hN : 0 < N) (hc : 0 < c) (hM : 1 ≤ M)
    (hvol : ∀ z ∈ g '' I, ∀ a e : ℝ, 0 < e → e ≤ 1 →
        volume {x ∈ I | |profile g z x - a| ≤ c * e^N} ≤ ENNReal.ofReal (M*e)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ z ∈ g '' I, ∀ (r ρ : ℝ), 0 < r → 0 < ρ →
        Measure.hausdorffMeasure (1 : ℝ)
          ((g '' I) ∩ (Metric.ball z (r + ρ) \ Metric.ball z (r - ρ))) ≤
          ENNReal.ofReal (C * Real.rpow ρ δ) := by
  let B : ℝ := 2*L + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let s : ℝ := min 1 (c/B)
  have hs : 0 < s := lt_min (by norm_num) (div_pos hc hB)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsB : s * B ≤ c := (le_div_iff₀ hB).mp (min_le_right _ _)
  let δ : ℝ := (N : ℝ)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsδ : 0 < s ^ δ := Real.rpow_pos_of_pos hs _
  let C : ℝ := (L : ℝ) * M / s^δ
  have hM0 : 0 < M := by linarith
  refine ⟨C, δ, div_pos (mul_pos hL hM0) hsδ, hδ, ?_⟩
  intro z hz r ρ hr hρ
  let U := Metric.ball z (r+ρ) \ Metric.ball z (r-ρ)
  let S := I ∩ g ⁻¹' U
  have hS : (g '' I) ∩ U = g '' S := by
    apply Subset.antisymm
    · rintro y ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,hy⟩,rfl⟩
    · rintro y ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hy⟩
  change Measure.hausdorffMeasure 1 ((g '' I) ∩ U) ≤ ENNReal.ofReal (C * ρ^δ)
  rw [hS]
  have hl := (hg.mono (show S ⊆ I from inter_subset_left)).hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [ENNReal.rpow_one, hausdorffMeasure_real] at hl
  apply hl.trans
  by_cases hρs : ρ ≤ s
  · let e : ℝ := (ρ/s)^δ
    have he : 0 < e := Real.rpow_pos_of_pos (div_pos hρ hs) _
    have he1 : e ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hs).mpr hρs) hδ.le
    have heN : e^N = ρ/s := Real.rpow_inv_natCast_pow (div_nonneg hρ.le hs.le) hN.ne'
    have hwidth : B*ρ ≤ c*e^N := by
      rw [heN, ← mul_div_assoc, le_div_iff₀ hs]
      calc
        B * ρ * s = (s*B)*ρ := by ring
        _ ≤ c*ρ := mul_le_mul_of_nonneg_right hsB hρ.le
    have hsub : S ⊆ {x ∈ I | |profile g z x - (r^2 - Complex.normSq z)| ≤ c * e^N} := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      obtain ⟨y,hy,rfl⟩ := hz
      have hd := hg.dist_le_mul x hx.1 y hy
      have hxy : dist x y ≤ 1 := by
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [hx.1.1, hy.2], by linarith [hx.1.2, hy.1]⟩
      have hd' : dist (g x) (g y) ≤ L := hd.trans (by simpa using mul_le_mul_of_nonneg_left hxy hL.le)
      have h1 : dist (g x) (g y) < r+ρ := hx.2.1
      have h2 : r-ρ ≤ dist (g x) (g y) := le_of_not_gt hx.2.2
      have habs : |dist (g x) (g y)-r| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsum : dist (g x) (g y)+r ≤ B := by dsimp [B]; linarith [hρs.trans hs1]
      rw [profile_eq]
      rw [show dist (g x) (g y)^2 - Complex.normSq (g y) - (r^2 - Complex.normSq (g y)) =
        (dist (g x) (g y)-r)*(dist (g x) (g y)+r) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ dist (g x) (g y)+r)]
      exact (mul_le_mul habs hsum (by positivity) hρ.le).trans (by simpa only [mul_comm ρ B] using hwidth)
    have hv := (measure_mono hsub).trans (hvol z hz _ e he he1)
    calc
      (L : ENNReal) * volume S ≤ (L : ENNReal) * ENNReal.ofReal (M*e) := by gcongr
      _ = ENNReal.ofReal (C * ρ^δ) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hL.le]
        congr 1
        dsimp only [C, e]
        rw [Real.div_rpow hρ.le hs.le]
        ring
  · have hv : volume S ≤ 1 := (measure_mono (show S ⊆ I from inter_subset_left)).trans (by norm_num [I, Real.volume_Icc])
    calc
      (L : ENNReal) * volume S ≤ (L : ENNReal) * 1 := by gcongr
      _ ≤ ENNReal.ofReal (C * ρ^δ) := by
        rw [mul_one, ← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        have hh : s^δ ≤ ρ^δ := Real.rpow_le_rpow hs.le (le_of_not_ge hρs) hδ.le
        calc
          (L : ℝ) ≤ L * M := by simpa using mul_le_mul_of_nonneg_left hM hL.le
          _ = C * s^δ := by dsimp only [C]; rw [div_mul_cancel₀ _ hsδ.ne']
          _ ≤ C * ρ^δ := mul_le_mul_of_nonneg_left hh (div_pos (mul_pos hL hM0) hsδ).le

end Annulus

open Annulus

theorem OMA.solution : type_of% @OMA.S_mo_462839.main := by
  intro Ω F hΩ _ hseg hF hne
  let g : ℝ → ℂ := fun t => F (t : ℂ)
  have hfa : AnalyticOnNhd ℂ F Ω := hF.analyticOnNhd hΩ
  have hg : AnalyticOnNhd ℝ g I := by
    intro x hx
    exact ((hfa _ (hseg x hx)).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x)
  have hgc : ¬ ∃ a : ℂ, EqOn g (fun _ => a) I := nonconst hΩ hseg hF hne
  obtain ⟨L, hL, hLip⟩ := lip hg
  obtain ⟨ha, hcont⟩ := analyticProfile hg
  obtain ⟨N,c,M,hN,hc,hM,hvol⟩ := uniform (f := profile g)
    ((isCompact_Icc : IsCompact I).image_of_continuousOn hg.continuousOn)
    (fun z n x hx => ((analytic_derivs (ha z) n) x hx).differentiableAt.differentiableWithinAt)
    (hcont (g '' I))
    (fun z hz x hx => exists_positive_order (ha z) (profile_nonconstant hgc hz) hx)
  exact bandMeasure hLip hL hN hc hM hvol
