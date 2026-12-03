import OMAStatements.S_mo_208155

open MeasureTheory Set Filter Function ContinuousLinearMap Metric
open scoped Convolution BigOperators Topology

namespace OMA

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma bump_square {n : ℕ} (r : ℝ) (hr : 0 < r) :
    ∃ q : Eucl n → ℝ, ContDiff ℝ 2 q ∧ HasCompactSupport q ∧
      (∀ x, q (-x) = q x) ∧ (∫ x, q x ^ 2) = 1 ∧
      support (fun x => q x ^ 2) ⊆ ball 0 r := by
  let φ : ContDiffBump (0 : Eucl n) := ⟨r / 2, r, by positivity, by linarith⟩
  let I : ℝ := ∫ x, φ x ^ 2
  have hφ : HasCompactSupport (φ : Eucl n → ℝ) := φ.hasCompactSupport
  have hI : 0 < I := by
    have hcont : Continuous (fun x => φ x ^ 2) := φ.continuous.pow 2
    have hc : HasCompactSupport (fun x => φ x ^ 2) := hφ.comp_left (g := fun t => t ^ 2) (by simp)
    dsimp only [I]
    rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (φ x))
      (hcont.integrable_of_hasCompactSupport hc)]
    rw [show support (fun x => φ x ^ 2) = ball 0 r by
      rw [← φ.support_eq]; ext x; simp [mem_support]]
    exact measure_ball_pos _ _ hr
  refine ⟨fun x => φ x / Real.sqrt I, φ.contDiff.div_const _,
    hφ.comp_left (g := fun t => t / Real.sqrt I) (zero_div _),
    fun x => congrArg (fun t => t / Real.sqrt I) (φ.neg x), ?_, ?_⟩
  · simp_rw [div_pow, Real.sq_sqrt hI.le, integral_div]
    exact div_self hI.ne'
  · rw [← φ.support_eq]
    intro x hx
    simp only [mem_support] at hx ⊢
    intro h0
    simp [h0] at hx

lemma convolution_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddLeftInvariant] [SFinite μ]
    {f g : E → ℝ} (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (x : E) (v : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (f ⋆[lsmul ℝ ℝ, μ] g) x v =
      ∫ y, f y * iteratedFDeriv ℝ 2 g (x - y) v ∂μ := by
  have h1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hfg : fderiv ℝ (f ⋆[lsmul ℝ ℝ, μ] g) =
      f ⋆[(lsmul ℝ ℝ).precompR E, μ] fderiv ℝ g :=
    funext fun z => (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf h1 z).fderiv
  simp only [iteratedFDeriv_two_apply, hfg]
  rw [((hc.fderiv ℝ).hasFDerivAt_convolution_right ((lsmul ℝ ℝ).precompR E) hf h2 x).fderiv]
  rw [convolution_precompR_apply _ hf ((hc.fderiv ℝ).fderiv ℝ)
    (h2.continuous_fderiv one_ne_zero)]
  have hc' : HasCompactSupport (fun a => fderiv ℝ (fderiv ℝ g) a (v 0)) :=
    ((hc.fderiv ℝ).fderiv ℝ).comp_left (g := fun L : E →L[ℝ] E →L[ℝ] ℝ => L (v 0)) rfl
  have ht' : Continuous (fun a => fderiv ℝ (fderiv ℝ g) a (v 0)) :=
    (h2.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [convolution_precompR_apply (lsmul ℝ ℝ) hf hc' ht']
  rfl

lemma hess_even_mul {n : ℕ} {g : Eucl n → ℝ} (hg : ContDiff ℝ 2 g)
    (he : ∀ z, g (-z) = g z) (c : ℝ) (x y u v : Eucl n) :
    iteratedFDeriv ℝ 2 (fun z => c * g (z - x)) y ![u,v] =
      c * iteratedFDeriv ℝ 2 g (x - y) ![u,v] := by
  let L := -(ContinuousLinearMap.id ℝ (Eucl n))
  have hL : g ∘ L = g := funext he
  have hneg := L.iteratedFDeriv_comp_right hg (x - y) (i := 2) (by norm_num)
  rw [hL] at hneg
  have hn := congrArg (fun m : (Eucl n) [×2]→L[ℝ] ℝ => m ![u,v]) hneg
  have heq : (fun i : Fin 2 => L (![u,v] i)) = ![-u,-v] := by
    ext i
    fin_cases i <;> rfl
  change iteratedFDeriv ℝ 2 g (x - y) ![u,v] =
    iteratedFDeriv ℝ 2 g (-(x - y)) (fun i => L (![u,v] i)) at hn
  simp only [heq, neg_sub, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_neg, neg_apply, neg_neg] at hn
  rw [iteratedFDeriv_comp_sub (f := fun z => c * g z)]
  change iteratedFDeriv ℝ 2 ((lsmul ℝ ℝ c) ∘ g) (y - x) ![u,v] = _
  rw [(lsmul ℝ ℝ c).iteratedFDeriv_comp_left hg.contDiffAt (by norm_num)]
  change c * iteratedFDeriv ℝ 2 g (y - x) ![u,v] = _
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simpa using congrArg (c * ·) hn.symm

lemma test_hessian {n : ℕ} {f q G : Eucl n → ℝ} {lam : ℝ}
    (hq : ContDiff ℝ 2 q) (hc : HasCompactSupport q)
    (hI : (∫ z, q z ^ 2) = 1)
    (H : ∀ ψ : Fin n → Eucl n → ℝ,
      (∀ i, ContDiff ℝ 2 (ψ i) ∧ HasCompactSupport (ψ i)) →
      (∑ i : Fin n, ∑ j : Fin n, ∫ z, f z * iteratedFDeriv ℝ 2
        (fun w => ψ i w * ψ j w) z ![EuclideanSpace.basisFun (Fin n) ℝ i,
          EuclideanSpace.basisFun (Fin n) ℝ j]) ≤
        lam * ∑ i : Fin n, ∫ z, |ψ i z| ^ 2)
    (hconv : ∀ x m, iteratedFDeriv ℝ 2 G x m =
      ∫ y, f y * iteratedFDeriv ℝ 2 (fun z => q z ^ 2) (x-y) m)
    (hshift : ∀ (c : ℝ) (x y u v : Eucl n),
      iteratedFDeriv ℝ 2 (fun z => c * q (z - x) ^ 2) y ![u,v] =
        c * iteratedFDeriv ℝ 2 (fun z => q z ^ 2) (x - y) ![u,v])
    (x v : Eucl n) : iteratedFDeriv ℝ 2 G x ![v,v] ≤ lam * ‖v‖ ^ 2 := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  let c (i : Fin n) : ℝ := v.ofLp i
  let ψ (i : Fin n) (z : Eucl n) := c i * q (z - x)
  have hs : HasCompactSupport (fun z => q (z - x)) := by
    simpa [Function.comp_def, sub_eq_add_neg] using hc.comp_homeomorph (Homeomorph.addRight (-x))
  have h := H ψ (fun i => ⟨contDiff_const.mul (hq.comp (by fun_prop)),
    hs.comp_left (g := fun t => c i * t) (mul_zero _)⟩)
  have hp (i j : Fin n) : (fun z => ψ i z * ψ j z) = fun z => (c i * c j) * q (z - x) ^ 2 := by
    funext z
    dsimp [ψ]
    ring
  have hleft (i j : Fin n) :
      (∫ z, f z * iteratedFDeriv ℝ 2 (fun w => ψ i w * ψ j w) z ![B i, B j]) =
        (c i * c j) * iteratedFDeriv ℝ 2 G x ![B i, B j] := by
    rw [hp, hconv]
    simp_rw [hshift, mul_left_comm (f _), integral_const_mul]
  have hright (i : Fin n) : (∫ z, |ψ i z| ^ 2) = c i ^ 2 := by
    simp_rw [sq_abs, ψ, mul_pow, integral_const_mul]
    rw [integral_sub_right_eq_self (fun z => q z ^ 2) x, hI, mul_one]
  change (∑ i, ∑ j, ∫ z, f z * iteratedFDeriv ℝ 2 (fun w => ψ i w * ψ j w) z ![B i, B j]) ≤ _ at h
  simp_rw [hleft, hright] at h
  have hn : (∑ i, c i ^ 2) = ‖v‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq v).symm
  rw [hn] at h
  convert h using 1
  have hv : ∑ i, c i • B i = v := by
    simpa [B, c] using B.sum_repr v
  let D := fderiv ℝ (fderiv ℝ G) x
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change D v v = ∑ i, ∑ j, (c i * c j) * D (B i) (B j)
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma concave_of_hessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → ℝ} {lam : ℝ} (hg : ContDiff ℝ 2 g)
    (hh : ∀ x v, iteratedFDeriv ℝ 2 g x ![v, v] ≤ lam * ‖v‖ ^ 2) :
    ConcaveOn ℝ univ (fun x => g x - (lam / 2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let v := y - x
  let p : ℝ → E := fun t => x + t • v
  let k : ℝ → ℝ := fun t => g (p t) - (lam / 2) * ‖p t‖ ^ 2
  let ip : ℝ := @inner ℝ E _ x v
  have hp (t : ℝ) : HasDerivAt p v t := by
    simpa [p] using ((hasDerivAt_id t).smul_const v).const_add x
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hk0 : k = fun t => g (p t) - (lam / 2) *
      (‖x‖ ^ 2 + 2 * t * ip + t ^ 2 * ‖v‖ ^ 2) := by
    funext t
    dsimp only [k, p, ip]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hk1 (t : ℝ) : HasDerivAt k
      (fderiv ℝ g (p t) v - (lam / 2) * (2 * ip + 2 * t * ‖v‖ ^ 2)) t := by
    have hd := (hg1 (p t)).hasFDerivAt.comp_hasDerivAt t (hp t)
    have hq := ((hasDerivAt_const t (‖x‖ ^ 2)).add
      (((hasDerivAt_id t).const_mul 2).mul_const ip)).add
      (((hasDerivAt_id t).pow 2).mul_const (‖v‖ ^ 2))
    rw [hk0]
    convert hd.sub (hq.const_mul (lam / 2)) using 1 <;> try rfl
    norm_num [id]
  have hk2 (t : ℝ) : HasDerivAt (deriv k)
      (iteratedFDeriv ℝ 2 g (p t) ![v,v] - lam * ‖v‖ ^ 2) t := by
    rw [show deriv k = fun s => fderiv ℝ g (p s) v -
        (lam / 2) * (2 * ip + 2 * s * ‖v‖ ^ 2) from
      funext fun s => (hk1 s).deriv]
    have hd := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      ((hg2 (p t)).hasFDerivAt.comp_hasDerivAt t (hp t))
    have hq := (((hasDerivAt_id t).const_mul 2).mul_const (‖v‖ ^ 2)).const_add (2 * ip)
    convert hd.sub (hq.const_mul (lam / 2)) using 1 <;> try rfl
    simp [iteratedFDeriv_two_apply]
    ring
  have H := concaveOn_univ_of_deriv2_nonpos (fun t => (hk1 t).differentiableAt)
    (fun t => (hk2 t).differentiableAt) (fun t => by
      simpa [(hk2 t).deriv] using hh (p t) v)
  have H' := H.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  have e0 : p 0 = x := by simp [p]
  have e1 : p 1 = y := by simp [p, v]
  have eb : p b = a • x + b • y := by
    have he : a = 1 - b := by linarith
    simp [p, v, he, sub_smul, smul_sub]
    abel
  simpa [k, e0, e1, eb] using H'

lemma concave_limit {n : ℕ} {f : Eucl n → ℝ} {lam : ℝ} (hf : Continuous f)
    (h : ∀ r > 0, ∃ g : Eucl n → ℝ, (∀ y, 0 ≤ g y) ∧ (∫ y, g y) = 1 ∧
      support g ⊆ ball 0 r ∧
      ConcaveOn ℝ univ (fun x => (f ⋆[lsmul ℝ ℝ, volume] g) x - (lam / 2) * ‖x‖ ^ 2)) :
    ConcaveOn ℝ univ (fun x => f x - (lam / 2) * ‖x‖ ^ 2) := by
  let r (k : ℕ) : ℝ := 1 / (↑k + 1)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g gn gI gs gC using fun k => h (r k) (hr k)
  have happ (x : Eucl n) : Tendsto (fun k => (f ⋆[lsmul ℝ ℝ, volume] g k) x) atTop (𝓝 (f x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hdf⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε / 2) (by positivity)
    filter_upwards [hr0.eventually (gt_mem_nhds hδ)] with k hk
    have hb : ∀ y ∈ ball x (r k), dist (f y) (f x) ≤ ε / 2 := by
      intro y hy
      exact (hdf (hy.trans hk)).le
    have hd := dist_convolution_le (μ := (volume : Measure (Eucl n))) (by positivity)
      (gs k) (gn k) (gI k) hf.aestronglyMeasurable hb
    have he : (f ⋆[lsmul ℝ ℝ, volume] g k) x = (g k ⋆[lsmul ℝ ℝ, volume] f) x := by
      rw [convolution_lsmul_swap]
      simp_rw [convolution_def, lsmul_apply, smul_eq_mul, mul_comm]
    rw [he]
    exact hd.trans_lt (half_lt_self hε)
  have ht (x : Eucl n) := (happ x).sub (tendsto_const_nhds (x := (lam / 2) * ‖x‖ ^ 2))
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul (ht x)).add (tendsto_const_nhds.mul (ht y)))
    (ht (a • x + b • y)) (Eventually.of_forall fun k => by
      simpa only [smul_eq_mul] using (gC k).2 hx hy ha hb hab)

end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_208155.main := by
  intro n f lam hf _ h
  have hc : Continuous f := by
    have := hf.continuousOn_interior
    simpa using this
  refine OMA.concave_limit (n := n) (f := f) (lam := lam) hc ?_
  intro r hr
  obtain ⟨q, hq, hqc, hqe, hI, hs⟩ := OMA.bump_square (n := n) r hr
  let g : OMA.Eucl n → ℝ := fun x => q x ^ 2
  have hg : ContDiff ℝ 2 g := hq.pow 2
  have hgC : HasCompactSupport g := hqc.comp_left (g := fun t => t ^ 2) (by simp)
  have hfI : LocallyIntegrable f volume := hc.locallyIntegrable
  let G := f ⋆[lsmul ℝ ℝ, (volume : Measure (OMA.Eucl n))] g
  have hG : ContDiff ℝ 2 G := hgC.contDiff_convolution_right (lsmul ℝ ℝ) hfI hg
  have hge : ∀ z, g (-z) = g z := fun z => by simp only [g, hqe]
  have hd := OMA.convolution_hessian (E := OMA.Eucl n) (f := f) (g := g) (μ := volume) hfI hg hgC
  have he := OMA.hess_even_mul (n := n) (g := g) hg hge
  have hb := OMA.test_hessian (n := n) (f := f) (q := q) (G := G) (lam := lam) hq hqc hI h hd he
  refine ⟨g, fun x => sq_nonneg (q x), hI, hs, ?_⟩
  exact OMA.concave_of_hessian (E := OMA.Eucl n) (g := G) (lam := lam) hG hb