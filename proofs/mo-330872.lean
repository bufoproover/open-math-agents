import OMAStatements.S_mo_330872

namespace OMA.S_mo_330872

open scoped BigOperators ContDiff Matrix.Norms.Elementwise
open Matrix Set

noncomputable def entry {n : ℕ} (i j : Fin n) : FiberMatrix n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : Coord n →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : FiberMatrix n →L[ℝ] Coord n)

@[local simp] lemma entry_apply {n : ℕ} (i j : Fin n) (A : FiberMatrix n) : entry i j A = A i j := rfl

lemma derivEntry {m n : ℕ} {g : Coord m → FiberMatrix n} {x : Coord m}
    (hg : DifferentiableAt ℝ g x) (i j : Fin n) (s : Coord m) :
    (fderiv ℝ (fun y => g y i j) x) s = (fderiv ℝ g x) s i j := by
  exact congrArg (fun L : Coord m →L[ℝ] ℝ => L s)
    (((entry i j).hasFDerivAt.comp x hg.hasFDerivAt).fderiv)

lemma mvSmooth {m n : ℕ} {W : Set (Coord m)} {g : Coord m → FiberMatrix n}
    {v : Coord m → Coord n} (hg : ContDiffOn ℝ ∞ g W) (hv : ContDiffOn ℝ ∞ v W) :
    ContDiffOn ℝ ∞ (fun y => g y *ᵥ v y) W := by
  apply contDiffOn_pi.mpr
  intro i
  simp only [mulVec, dotProduct]
  apply ContDiffOn.sum
  intro j hj
  exact ((contDiffOn_pi.mp (contDiffOn_pi.mp hg i)) j).mul (contDiffOn_pi.mp hv j)

lemma mvDeriv {m n : ℕ} {x : Coord m} {g : Coord m → FiberMatrix n}
    {v : Coord m → Coord n} (hg : DifferentiableAt ℝ g x) (hv : DifferentiableAt ℝ v x)
    (s : Coord m) :
    (fderiv ℝ (fun y => g y *ᵥ v y) x) s =
      ((fderiv ℝ g x) s) *ᵥ v x + g x *ᵥ ((fderiv ℝ v x) s) := by
  have hd : DifferentiableAt ℝ (fun y => g y *ᵥ v y) x := by
    apply differentiableAt_pi.mpr
    intro i
    simp only [mulVec, dotProduct]
    apply DifferentiableAt.fun_sum
    intro j hj
    exact ((differentiableAt_pi.mp (differentiableAt_pi.mp hg i)) j).mul (differentiableAt_pi.mp hv j)
  funext i
  have hi := (ContinuousLinearMap.proj i : Coord n →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt
  have ha (j : Fin n) := (entry i j).hasFDerivAt.comp x hg.hasFDerivAt
  have hb (j : Fin n) := (ContinuousLinearMap.proj j : Coord n →L[ℝ] ℝ).hasFDerivAt.comp x hv.hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => (ha j).mul (hb j))
  have hh := congrArg (fun L : Coord m →L[ℝ] ℝ => L s) (hi.unique hs)
  simp [mulVec, dotProduct, Finset.sum_add_distrib, add_comm, mul_comm] at hh ⊢
  exact hh

lemma gaugeDerivative {m n : ℕ} {U W : Set (Coord m)} {form : ConnectionForm m n}
    {v : Coord m → Coord n} {g : Coord m → FiberMatrix n}
    (hW : IsOpen W) (hWU : W ⊆ U) (hg : ContDiffOn ℝ ∞ g W) (hv : ContDiffOn ℝ ∞ v U)
    (he : ∀ y ∈ W, ∀ s : Coord m,
        (g y * formValue form y s - (fderiv ℝ g y) s) *ᵥ v y = 0)
    {y : Coord m} (hy : y ∈ W) (s : Coord m) :
    (fderiv ℝ (fun z => g z *ᵥ v z) y) s = g y *ᵥ covariantDifferential form v y s := by
  have e := he y hy s
  rw [Matrix.sub_mulVec, sub_eq_zero] at e
  rw [mvDeriv ((hg.differentiableOn (by simp)) y hy |>.differentiableAt (hW.mem_nhds hy))
      (((hv.mono hWU).differentiableOn (by simp)) y hy |>.differentiableAt (hW.mem_nhds hy)),
    ← e, covariantDifferential, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_comm]

lemma invertible_zero {n : ℕ} {A : FiberMatrix n} (hA : IsUnit A) {w : Coord n}
    (hz : A *ᵥ w = 0) : w = 0 := by
  obtain ⟨u, hu⟩ := hA
  rw [← hu] at hz
  have hh := congrArg (fun w => (↑(u⁻¹) : FiberMatrix n) *ᵥ w) hz
  simpa [Matrix.mulVec_mulVec] using hh

lemma necessary {m n : ℕ} {U : Set (Coord m)} {x : Coord m}
    {form : ConnectionForm m n} {v : Coord m → Coord n} (h : Admissible U x form v) :
    (HasLocalGauge U x form v → HasLocalDifferentialKernel U x form v) ∧
    (LocallyParallel U x form v → HasLocalDifferentialKernel U x form v) := by
  constructor
  · rintro ⟨W, g, ho, hx, hWU, hg, hu, he⟩
    refine ⟨W, (fun y => g y *ᵥ v y), ho, hx, hWU, mvSmooth hg (h.2.2.2.1.mono hWU), ?_⟩
    intro y hy s
    rw [gaugeDerivative ho hWU hg h.2.2.2.1 he hy s]
    exact ⟨invertible_zero (hu y hy), fun hz => by simp [hz]⟩
  · rintro ⟨W, ho, hx, hs, hzero⟩
    exact ⟨W, (fun _ => 0), ho, hx, hs, contDiffOn_const, fun y hy s => by simp [hzero y hy s]⟩

lemma strictExample : ∃ (m n : ℕ) (U : Set (Coord m)) (x : Coord m)
        (form : ConnectionForm m n) (v : Coord m → Coord n),
      Admissible U x form v ∧ HasLocalDifferentialKernel U x form v ∧
        ¬ LocallyParallel U x form v := by
  refine ⟨1, 1, univ, 0, (fun _ _ => 0), id, ?_, ?_, ?_⟩
  · refine ⟨isOpen_univ, mem_univ _, fun _ => contDiffOn_const, contDiff_id.contDiffOn, ?_⟩
    intro y hy s t
    simp [curvature, formValue]
  · refine ⟨univ, id, isOpen_univ, mem_univ _, Subset.rfl, contDiff_id.contDiffOn, ?_⟩
    intro y hy s
    simp [covariantDifferential, formValue]
  · rintro ⟨W, ho, hx, hs, hz⟩
    have he := congrFun (hz 0 hx (fun _ => 1)) 0
    simp [covariantDifferential, formValue] at he

noncomputable def cross (y s : Coord 2) : ℝ := y 0 * s 1 - y 1 * s 0
noncomputable def rad2 (y : Coord 2) : ℝ := y 0 ^ 2 + y 1 ^ 2
noncomputable def alpha (y s : Coord 2) : ℝ := y 0 * s 0 + y 1 * s 1 + rad2 y * cross y s
noncomputable def lower (a b : ℝ) : FiberMatrix 2 := !![0, 0; a, b]
noncomputable def cxForm : ConnectionForm 2 2 := fun y i =>
  if i = 0 then lower (y 0 - rad2 y * y 1) (-4 * y 1)
  else lower (y 1 + rad2 y * y 0) (4 * y 0)
noncomputable def cxV : Coord 2 → Coord 2 := fun _ => ![1, 0]

lemma lowerSmooth {a b : Coord 2 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun y => lower (a y) (b y)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [lower] <;> first | exact ha | exact hb | exact contDiff_const

lemma cxFormSmooth (i : Fin 2) : ContDiff ℝ ∞ (fun y : Coord 2 => cxForm y i) := by
  unfold cxForm
  split <;> apply lowerSmooth <;> (try simp only [rad2]) <;> fun_prop

lemma cxValue (y s : Coord 2) : formValue cxForm y s = lower (alpha y s) (4 * cross y s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [formValue, Fin.sum_univ_two, cxForm, lower, alpha, cross, smul_eq_mul] <;> ring

lemma cxValueSmooth (s : Coord 2) : ContDiff ℝ ∞ (fun y => formValue cxForm y s) := by
  simp only [cxValue]
  apply lowerSmooth <;> simp only [alpha, rad2, cross] <;> fun_prop

lemma alphaDeriv (y s t : Coord 2) :
    (fderiv ℝ (fun z => alpha z t) y) s =
    s 0 * t 0 + s 1 * t 1 +
      (2 * y 0 * s 0 + 2 * y 1 * s 1) * cross y t + rad2 y * cross s t := by
  let p (i : Fin 2) : Coord 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h0 : HasFDerivAt (fun z : Coord 2 => z 0) (p 0) y := (p 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : Coord 2 => z 1) (p 1) y := (p 1).hasFDerivAt
  have h := ((h0.mul_const (t 0)).add (h1.mul_const (t 1))).add
    (((h0.pow 2).add (h1.pow 2)).mul ((h0.mul_const (t 1)).sub (h1.mul_const (t 0))))
  refine (congrArg (fun L : Coord 2 →L[ℝ] ℝ => L s) h.fderiv).trans ?_
  simp [p, rad2, cross]
  ring

lemma cxAdmissible : Admissible univ (0 : Coord 2) cxForm cxV := by
  refine ⟨isOpen_univ, mem_univ _, fun i => (cxFormSmooth i).contDiffOn, contDiffOn_const, ?_⟩
  intro y hy s t
  have hD (u w : Coord 2) (i : Fin 2) :=
    derivEntry ((cxValueSmooth w).differentiable (by simp) y) i 0 u
  have hzero (u w : Coord 2) : (fderiv ℝ (fun z => formValue cxForm z w) y) u 0 0 = 0 := by
    rw [← hD u w 0]
    simp [cxValue, lower]
  have hone (u w : Coord 2) : (fderiv ℝ (fun z => formValue cxForm z w) y) u 1 0 =
      (fderiv ℝ (fun z => alpha z w) y) u := by
    rw [← hD u w 1]
    simp [cxValue, lower]
  have hc (M : FiberMatrix 2) (i : Fin 2) : (M *ᵥ cxV y) i = M i 0 := by
    simp [cxV, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  funext i
  rw [hc]
  change (fderiv ℝ (fun z => formValue cxForm z t) y) s i 0 -
      (fderiv ℝ (fun z => formValue cxForm z s) y) t i 0 +
      (formValue cxForm y s * formValue cxForm y t) i 0 -
      (formValue cxForm y t * formValue cxForm y s) i 0 = 0
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
  · rw [hzero, hzero]
    simp [cxValue, lower]
  · rw [hone, hone, alphaDeriv, alphaDeriv]
    simp [cxValue, lower, alpha, cross, rad2]
    ring

noncomputable def circ (r u : ℝ) : Coord 2 := ![r * Real.cos u, r * Real.sin u]
noncomputable def tangent (r u : ℝ) : Coord 2 := ![-(r * Real.sin u), r * Real.cos u]

lemma circDeriv (r u : ℝ) : HasDerivAt (circ r) (tangent r u) u := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [circ, tangent, mul_neg] using (Real.hasDerivAt_cos u).const_mul r
  · simpa [circ, tangent] using (Real.hasDerivAt_sin u).const_mul r

lemma circAlpha (r u : ℝ) : alpha (circ r u) (tangent r u) = r ^ 4 := by
  have h : r * Real.cos u * (r * Real.cos u) - r * Real.sin u * -(r * Real.sin u) = r ^ 2 := by
    calc
      _ = r ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  simp only [alpha, rad2, cross, circ, tangent, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h]
  have h' : (r * Real.cos u) ^ 2 + (r * Real.sin u) ^ 2 = r ^ 2 := by nlinarith only [h]
  rw [h']
  ring

lemma circInBall {e : ℝ} (he : 0 < e) (u : ℝ) : circ (e / 2) u ∈ Metric.ball 0 e := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff he]
  intro i
  have hhalf : |e / 2| = e / 2 := abs_of_pos (by positivity)
  have h (x : ℝ) (hx : |x| ≤ 1) : ‖e / 2 * x‖ < e := by
    rw [Real.norm_eq_abs, abs_mul, hhalf]
    calc
      _ ≤ e / 2 * 1 := mul_le_mul_of_nonneg_left hx (by positivity)
      _ < e := by linarith
  fin_cases i
  · exact h _ (Real.abs_cos_le_one u)
  · exact h _ (Real.abs_sin_le_one u)

lemma cxNoGauge : ¬ HasLocalGauge univ (0 : Coord 2) cxForm cxV := by
  rintro ⟨W, g, ho, hx, hWU, hg, hu, he⟩
  have hcol : ∃ i : Fin 2, g 0 i 1 ≠ 0 := by
    by_contra! hc
    have hn : g 0 *ᵥ (![0, 1] : Coord 2) = 0 := by
      funext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc i]
    have hz := congrFun (invertible_zero (hu 0 hx) hn) 1
    norm_num at hz
  obtain ⟨i, hi⟩ := hcol
  have hcont : ContinuousOn (fun y => g y i 1) W :=
    (entry i 1).continuous.comp_continuousOn hg.continuousOn
  have hopen : IsOpen (W ∩ (fun y => g y i 1) ⁻¹' ({0}ᶜ : Set ℝ)) :=
    hcont.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl
  obtain ⟨e, hep, heb⟩ := Metric.isOpen_iff.mp hopen 0 ⟨hx, by simpa using hi⟩
  let r := e / 2
  have hr : r ≠ 0 := ne_of_gt (by dsimp [r]; positivity)
  have hm (u : ℝ) : circ r u ∈ W ∩ (fun y => g y i 1) ⁻¹' ({0}ᶜ : Set ℝ) :=
    heb (circInBall hep u)
  let f (u : ℝ) := g (circ r u) i 0
  have hd (u : ℝ) : HasDerivAt f (g (circ r u) i 1 * r ^ 4) u := by
    have hgm := (hg.differentiableOn (by simp) _ (hm u).1).differentiableAt (ho.mem_nhds (hm u).1)
    have hentry := (entry i 0).hasFDerivAt.comp _ hgm.hasFDerivAt
    have h := hentry.comp_hasDerivAt u (circDeriv r u)
    have hh := congrFun (he _ (hm u).1 (tangent r u)) i
    have hh' : g (circ r u) i 1 * r ^ 4 - (fderiv ℝ g (circ r u)) (tangent r u) i 0 = 0 := by
      simpa [cxValue, cxV, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        lower, circAlpha] using hh
    have heq : (fderiv ℝ g (circ r u)) (tangent r u) i 0 = g (circ r u) i 1 * r ^ 4 :=
      (sub_eq_zero.mp hh').symm
    exact h.congr_deriv heq
  have hper : f 0 = f (2 * Real.pi) := by
    simp [f, circ, Real.cos_two_pi, Real.sin_two_pi]
  obtain ⟨u, _, hzero⟩ := exists_hasDerivAt_eq_zero (by positivity : 0 < 2 * Real.pi)
    (fun u _ => (hd u).continuousAt.continuousWithinAt) hper (fun u _ => hd u)
  have hne : g (circ r u) i 1 ≠ 0 := by simpa using (hm u).2
  exact (mul_ne_zero hne (pow_ne_zero _ hr)) hzero

end OMA.S_mo_330872

open OMA.S_mo_330872

theorem OMA.solution : type_of% @OMA.S_mo_330872.main := by
  exact ⟨⟨2, 2, Set.univ, 0, cxForm, cxV, cxAdmissible, cxNoGauge⟩,
    fun _ _ _ _ _ _ => necessary, strictExample⟩
