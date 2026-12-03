import OMAStatements.S_mo_396391

namespace OMA.S_mo_396391
open scoped BigOperators ContDiff
variable {n : ℕ}

@[simp] lemma sh_same (k : Fin (n + 1)) (u : Coordinates n) : homogeneous k u k = 1 := by
  simp [homogeneous, Fin.insertNth_apply_same]

@[simp] lemma sh_above (k : Fin (n + 1)) (u : Coordinates n) (j : Fin n) :
    homogeneous k u (k.succAbove j) = u j := by
  simp [homogeneous, Fin.insertNth_apply_succAbove]

noncomputable def snorm (z : Fin (n + 1) → ℂ) : ℂ := ∑ j, star (z j) * z j

lemma snorm_ne (k : Fin (n + 1)) (u : Coordinates n) : snorm (homogeneous k u) ≠ 0 := by
  have e : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z => (mul_comm _ _).trans (Complex.mul_conj z)
  intro h
  have h' : (∑ j, Complex.normSq (homogeneous k u j)) = 0 := by
    simpa only [snorm, e, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] using h
  have hk := Finset.single_le_sum (f := fun j => Complex.normSq (homogeneous k u j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ k)
  rw [h', sh_same, Complex.normSq_one] at hk
  norm_num at hk

lemma sh_smooth (k j : Fin (n + 1)) : ContDiff ℝ ∞ (fun u : Coordinates n => homogeneous k u j) := by
  refine Fin.succAboveCases k ?_ (fun i => ?_) j
  · simp only [sh_same]; exact contDiff_const
  · simp only [sh_above]; fun_prop

lemma star_smooth : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff

lemma sdiv_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (h : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => f y / g y) x := by
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (g x) := contDiffAt_inv ℝ h
  simpa only [div_eq_mul_inv, Function.comp_def] using hf.mul (hi.comp x hg)

lemma snorm_smooth (k : Fin (n + 1)) : ContDiff ℝ ∞ (fun u : Coordinates n => snorm (homogeneous k u)) := by
  unfold snorm
  exact ContDiff.sum (fun j _ => (star_smooth.comp (sh_smooth k j)).mul (sh_smooth k j))

lemma sp_smooth (k : Fin (n + 1)) (a : DualIndex n) : ContDiff ℝ ∞ (projectorComponent k a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h := sdiv_smooth ((sh_smooth k a.1).mul (star_smooth.comp (sh_smooth k a.2.1))).contDiffAt
    (snorm_smooth k).contDiffAt (snorm_ne k x)
  unfold projectorComponent
  split
  · exact Complex.imCLM.contDiff.contDiffAt.comp x h
  · exact Complex.reCLM.contDiff.contDiffAt.comp x h

lemma sv_smooth (k : Fin (n + 1)) (a : DualIndex n) : ContDiff ℝ ∞ (dualVector k a) := by
  have hw (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun u : Coordinates n => (generator a).mulVec (homogeneous k u) i) := by
    unfold Matrix.mulVec dotProduct
    exact ContDiff.sum (fun j _ => contDiff_const.mul (sh_smooth k j))
  apply contDiff_pi.mpr
  intro j
  exact (hw (k.succAbove j)).sub ((sh_smooth k (k.succAbove j)).mul (hw k))

lemma sf_smooth (k : Fin (n + 1)) (a : DualIndex n) : ContDiff ℝ ∞ (dualForm k a) := by
  exact (sp_smooth k a).fderiv_right (by simp)

noncomputable def slift (k : Fin (n + 1)) (i : Fin (n + 1)) : Coordinates n →L[ℝ] ℂ :=
  Fin.succAboveCases k 0 (fun j => ContinuousLinearMap.proj (R := ℝ) j) i

lemma sh_deriv (k i : Fin (n + 1)) (u : Coordinates n) :
    HasFDerivAt (fun x => homogeneous k x i) (slift k i) u := by
  refine Fin.succAboveCases k ?_ (fun j => ?_) i
  · simpa [slift] using (hasFDerivAt_const (𝕜 := ℝ) (c := (1 : ℂ)) (x := u))
  · rw [show slift k (k.succAbove j) = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j by simp [slift]]
    simp only [sh_above]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt

lemma slift_vec (k : Fin (n + 1)) (u : Coordinates n) (a : DualIndex n) (i : Fin (n + 1)) :
    slift k i (dualVector k a u) = (generator a).mulVec (homogeneous k u) i -
      homogeneous k u i * (generator a).mulVec (homogeneous k u) k := by
  refine Fin.succAboveCases k ?_ (fun j => ?_) i
  · simp [slift]
  · simp [slift, dualVector]

lemma s_chart_norm (k l : Fin (n + 1)) (x : Coordinates n) (h : homogeneous k x l ≠ 0) :
    homogeneous k x l • homogeneous l (changeChart k l x) = homogeneous k x := by
  funext i
  refine Fin.succAboveCases l ?_ (fun j => ?_) i
  · simp
  · simp only [Pi.smul_apply, sh_above, changeChart, smul_eq_mul]
    field_simp

lemma s_chart_overlap (k l : Fin (n + 1)) (u v : Coordinates n)
    (h : chartPoint k u = chartPoint l v) :
    homogeneous k u l ≠ 0 ∧ changeChart k l u = v ∧
      homogeneous k u l • homogeneous l v = homogeneous k u := by
  unfold chartPoint at h
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have hcl : c = homogeneous k u l := by simpa using congrFun hc l
  subst c
  have hn : homogeneous k u l ≠ 0 := by
    intro hz
    simpa [hz] using congrFun hc k
  refine ⟨hn, ?_, hc⟩
  funext j
  have e := congrFun hc (l.succAbove j)
  simp only [Pi.smul_apply, sh_above, smul_eq_mul] at e
  change homogeneous k u (l.succAbove j) / homogeneous k u l = v j
  rw [← e, mul_comm, mul_div_cancel_right₀ _ hn]

lemma s_chart_diff (k l : Fin (n + 1)) (u : Coordinates n) (h : homogeneous k u l ≠ 0) :
    DifferentiableAt ℝ (changeChart k l) u := by
  apply differentiableAt_pi.mpr
  intro j
  exact (sdiv_smooth (sh_smooth k (l.succAbove j)).contDiffAt (sh_smooth k l).contDiffAt h).differentiableAt (by simp)

lemma s_chart_vec (k l : Fin (n + 1)) (u v : Coordinates n) (a : DualIndex n)
    (h : chartPoint k u = chartPoint l v) :
    fderiv ℝ (changeChart k l) u (dualVector k a u) = dualVector l a v := by
  obtain ⟨hn, hv, hz⟩ := s_chart_overlap k l u v h
  have ev : ∀ᶠ x in nhds u, homogeneous k x l ≠ 0 :=
    (sh_smooth k l).continuous.continuousAt.eventually_ne hn
  have hw := congrArg ((generator a).mulVec) hz
  rw [Matrix.mulVec_smul] at hw
  funext j
  have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt).comp u
    (s_chart_diff k l u hn).hasFDerivAt
  have he := (sh_deriv k l u).fun_mul hd
  have heq : (fun x => homogeneous k x l * changeChart k l x j) =ᶠ[nhds u]
      (fun x => homogeneous k x (l.succAbove j)) :=
    ev.mono (fun x hx => by simpa only [Pi.smul_apply, sh_above, smul_eq_mul] using congrFun (s_chart_norm k l x hx) (l.succAbove j))
  have hlinear := congrArg (fun A : Coordinates n →L[ℝ] ℂ => A (dualVector k a u))
    ((he.congr_of_eventuallyEq heq.symm).unique (sh_deriv k (l.succAbove j) u))
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hv, slift_vec] at hlinear
  have hze := congrFun hz (l.succAbove j)
  have hwi := congrFun hw (l.succAbove j)
  have hwl := congrFun hw l
  simp only [Pi.smul_apply, smul_eq_mul, sh_above] at hze hwi hwl
  rw [← hze, ← hwi, ← hwl] at hlinear
  apply mul_left_cancel₀ hn
  change homogeneous k u l * (fderiv ℝ (changeChart k l) u (dualVector k a u) j) =
    homogeneous k u l * ((generator a).mulVec (homogeneous l v) (l.succAbove j) -
      homogeneous l v (l.succAbove j) * (generator a).mulVec (homogeneous l v) l)
  rw [sh_above]
  linear_combination hlinear

noncomputable def smat (z : Fin (n + 1) → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => z i * star (z j) / snorm z

lemma smat_smul (c : ℂ) (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) : smat (c • z) = smat z := by
  have hnorm : snorm (c • z) = (c * star c) * snorm z := by
    simp only [snorm, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  ext i j
  simp only [smat, hnorm, Pi.smul_apply, smul_eq_mul, star_mul]
  rw [show c * z i * (star (z j) * star c) = (c * star c) * (z i * star (z j)) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero hc (star_ne_zero.mpr hc))

lemma s_chart_form (k l : Fin (n + 1)) (u v : Coordinates n) (a : DualIndex n)
    (h : chartPoint k u = chartPoint l v) :
    (dualForm l a v).comp (fderiv ℝ (changeChart k l) u) = dualForm k a u := by
  obtain ⟨hn, hv, _⟩ := s_chart_overlap k l u v h
  have ev : ∀ᶠ x in nhds u, homogeneous k x l ≠ 0 :=
    (sh_smooth k l).continuous.continuousAt.eventually_ne hn
  have he : (projectorComponent l a ∘ changeChart k l) =ᶠ[nhds u] projectorComponent k a := by
    filter_upwards [ev] with x hx
    have hm := (smat_smul _ hx (homogeneous l (changeChart k l x))).symm
    rw [s_chart_norm k l x hx] at hm
    exact congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ =>
      if a.2.2 then (M a.1 a.2.1).im else (M a.1 a.2.1).re) hm
  have hp := ((sp_smooth l a).differentiable (by simp)) (changeChart k l u)
  have hcomp := hp.hasFDerivAt.comp u (s_chart_diff k l u hn).hasFDerivAt
  rw [hv] at hcomp
  exact (hcomp.congr_of_eventuallyEq he.symm).fderiv.symm

lemma smat_star (z : Fin (n + 1) → ℂ) (i j : Fin (n + 1)) : star (smat z i j) = smat z j i := by
  have h : star (snorm z) = snorm z := by
    rw [snorm, star_sum]
    simp only [star_mul, star_star]
  simp only [smat, star_div₀, star_mul, star_star, h]

lemma s_generator_pair (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hP : ∀ i j, star (P i j) = P j i) (i j : Fin (n + 1)) :
    (P i j).im • generator (i,j,true) + (P i j).re • generator (i,j,false) =
      Matrix.single i j (P i j / 2) + Matrix.single j i (P j i / 2) := by
  have hp : (P i j).re + (P i j).im * Complex.I = P i j := Complex.re_add_im _
  have hq : ((P i j).re : ℂ) - (P i j).im * Complex.I = P j i := by
    rw [← hP]
    apply Complex.ext <;> simp
  ext r s
  simp only [generator, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.single_apply, smul_eq_mul, Bool.false_eq_true, if_true, if_false]
  by_cases hi : i = r ∧ j = s <;> by_cases hj : j = r ∧ i = s
  · simp only [if_pos hi, if_pos hj]; linear_combination (hp + hq) / 2
  · simp only [if_pos hi, if_neg hj]; linear_combination hp / 2
  · simp only [if_neg hi, if_pos hj]; linear_combination hq / 2
  · simp only [if_neg hi, if_neg hj]; ring

lemma smat_expand (k : Fin (n + 1)) (x : Coordinates n) :
    (∑ a : DualIndex n, projectorComponent k a x • generator a) = smat (homogeneous k x) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ i, ∑ j, ((smat (homogeneous k x) i j).im • generator (i,j,true) +
    (smat (homogeneous k x) i j).re • generator (i,j,false))) = _
  simp only [s_generator_pair _ (smat_star _), Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => Matrix.single j i (smat (homogeneous k x) j i / 2))]
  ext r s
  simp [Matrix.single_apply, Matrix.sum_apply, ite_and, Finset.sum_ite_irrel]

noncomputable def scoeff (k : Fin (n + 1)) (u x : Coordinates n) : ℂ :=
  (∑ t, star (homogeneous k x t) * homogeneous k u t) / snorm (homogeneous k x)

noncomputable def stangent (k : Fin (n + 1)) (u : Coordinates n) : (Fin (n + 1) → ℂ) →L[ℝ] Coordinates n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (k.succAbove j) - u j • ContinuousLinearMap.proj (R := ℝ) k

@[simp] lemma stangent_apply (k : Fin (n + 1)) (u : Coordinates n) (w : Fin (n + 1) → ℂ) (j : Fin n) :
    stangent k u w j = w (k.succAbove j) - u j * w k := rfl

lemma sbasis_function (k : Fin (n + 1)) (u x : Coordinates n) :
    (∑ a : DualIndex n, projectorComponent k a x • dualVector k a u) = scoeff k u x • (x - u) := by
  have hv (a : DualIndex n) : dualVector k a u = stangent k u ((generator a).mulVec (homogeneous k u)) := by
    funext j
    simp [dualVector]
  simp only [hv, ← map_smul, ← map_sum, ← Matrix.smul_mulVec, ← Matrix.sum_mulVec, smat_expand]
  have hw (i : Fin (n + 1)) : (smat (homogeneous k x)).mulVec (homogeneous k u) i = scoeff k u x * homogeneous k x i := by
    simp only [Matrix.mulVec, dotProduct, smat, scoeff, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  funext j
  simp only [stangent_apply, hw, sh_same, sh_above, mul_one, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

lemma sbasis (k : Fin (n + 1)) (u : Coordinates n) (β : Covector n) :
    β = ∑ a : DualIndex n, (β (dualVector k a u)) • dualForm k a u := by
  have hnum : ContDiff ℝ ∞ (fun x : Coordinates n => ∑ t, star (homogeneous k x t) * homogeneous k u t) :=
    ContDiff.sum (fun t _ => (star_smooth.comp (sh_smooth k t)).mul contDiff_const)
  have hc : DifferentiableAt ℝ (scoeff k u) u :=
    (sdiv_smooth hnum.contDiffAt (snorm_smooth k).contDiffAt (snorm_ne k u)).differentiableAt (by simp)
  have hc1 : scoeff k u u = 1 := div_self (snorm_ne k u)
  have hi : HasFDerivAt (fun x : Coordinates n => x - u) (ContinuousLinearMap.id ℝ _) u :=
    (hasFDerivAt_id u).sub_const u
  have hF : HasFDerivAt (fun x => ∑ a : DualIndex n, projectorComponent k a x • dualVector k a u)
      (ContinuousLinearMap.id ℝ _) u := by
    simp_rw [sbasis_function]
    simpa [hc1] using hc.hasFDerivAt.fun_smul hi
  have hd (a : DualIndex n) : HasFDerivAt (fun x => projectorComponent k a x • dualVector k a u)
      ((dualForm k a u).smulRight (dualVector k a u)) u :=
    (((sp_smooth k a).differentiable (by simp)) u).hasFDerivAt.smul_const _
  have hS : HasFDerivAt (fun x => ∑ a : DualIndex n, projectorComponent k a x • dualVector k a u)
      (∑ a : DualIndex n, (dualForm k a u).smulRight (dualVector k a u)) u := by
    have hh := HasFDerivAt.sum (u := Finset.univ) (fun a _ => hd a)
    have heq : (∑ a : DualIndex n, fun x => projectorComponent k a x • dualVector k a u) =
        (fun x => ∑ a : DualIndex n, projectorComponent k a x • dualVector k a u) := by
      funext x
      exact Finset.sum_apply _ _ _
    rwa [heq] at hh
  ext y
  have hy := congrArg (fun A : Coordinates n →L[ℝ] Coordinates n => A y) (hF.unique hS)
  simp only [ContinuousLinearMap.id_apply, sum_apply, ContinuousLinearMap.smulRight_apply] at hy
  simpa only [sum_apply, smul_apply, smul_eq_mul, map_sum, map_smul, mul_comm] using congrArg β hy
end OMA.S_mo_396391

open OMA.S_mo_396391 in
theorem OMA.solution : type_of% @OMA.S_mo_396391.main := by
  intro n
  refine ⟨fun a k => ⟨sf_smooth k a, sv_smooth k a⟩, ?_, sbasis⟩
  intro a k l u v h
  exact ⟨s_chart_vec k l u v a h, s_chart_form k l u v a h⟩
