import OMAStatements.S_mo_344237

open OMA.S_mo_344237
open Filter Set
open scoped Topology Matrix.Norms.Elementwise

noncomputable def hitchinScalar : Matrix (Fin 1) (Fin 1) ℂ :=
  (-Complex.I) • 1

lemma hitchinScalar_roots : hitchinScalar.charpoly.roots.Nodup := by
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp [Matrix.charmatrix, hitchinScalar]

lemma hitchinScalar_skew : hitchinScalar ∈ skewAdjoint (Matrix (Fin 1) (Fin 1) ℂ) := by
  change star hitchinScalar = -hitchinScalar
  simp [hitchinScalar, star_smul]

lemma hitchinScalar_toLin (a : ℂ) (v : Fin 1 → ℂ) :
    Matrix.toLin' (a • (1 : Matrix (Fin 1) (Fin 1) ℂ)) v 0 = a * v 0 := by
  simp

lemma hitchinScalar_curve (x : odeSolutions 1 hitchinScalar 0) :
    ∃ c : ℂ, ∀ t ∈ Ioo (0 : ℝ) 1, x.val t 0 = (t : ℂ) * c := by
  let y : ℝ → ℂ := fun t => x.val t 0
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt y ((t : ℂ)⁻¹ * y t) t := by
    have hx : HasDerivWithinAt x.val (odeCoefficient hitchinScalar 0 t (x.val t)) (Ioo 0 1) t := x.property.2 t ht
    have h := (hasDerivAt_pi.mp (hx.hasDerivAt (isOpen_Ioo.mem_nhds ht))) (0 : Fin 1)
    have hcoeff : odeCoefficient hitchinScalar 0 t (x.val t) 0 = (t : ℂ)⁻¹ * y t := by
      simp only [odeCoefficient, Pi.zero_apply, smul_zero, add_zero, hitchinScalar, smul_smul, hitchinScalar_toLin]
      calc
        _ = (t : ℂ)⁻¹ * (-(Complex.I * Complex.I)) * y t := by rw [div_eq_mul_inv]; dsimp [y]; ring
        _ = _ := by rw [Complex.I_mul_I, neg_neg, mul_one]
    rw [hcoeff] at h
    exact h
  let z : ℝ → ℂ := fun t => y t / (t : ℂ)
  have hz (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt z 0 t := by
    have htn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hcast : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h := (hd t ht).fun_div hcast htn
    have hderiv : (((t : ℂ)⁻¹ * y t) * (t : ℂ) - y t * 1) / (t : ℂ)^2 = 0 := by
      field_simp
      <;> ring
    rw [hderiv] at h
    exact h
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    ((convex_Ioo (0 : ℝ) 1).isPreconnected)
    (fun t ht => (hz t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hz t ht).deriv)
  refine ⟨c, fun t ht => ?_⟩
  have he := hc t ht
  change y t / (t : ℂ) = c at he
  rw [mul_comm]
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr ht.1.ne')).mp he

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344237.main) := by
  intro h
  obtain ⟨x, v, lam, hv⟩ := h 1 1 zero_lt_one hitchinScalar hitchinScalar_skew hitchinScalar_roots
    0 (by simp) (by exact analyticOnNhd_const)
  have hv0 : v 0 0 ≠ 0 := by
    intro he
    apply v.ne_zero 0
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi] using he
  obtain ⟨he, hl⟩ := hv 0
  have hm := congrFun (Module.End.mem_eigenspace_iff.mp he.1) (0 : Fin 1)
  change Matrix.toLin' ((-Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (v 0) 0 = lam 0 * v 0 0 at hm
  rw [hitchinScalar_toLin] at hm
  have hlam : lam 0 = -Complex.I := (mul_right_cancel₀ hv0 hm).symm
  have hlim : Tendsto (fun t : ℝ => ‖Complex.exp (Complex.I * (Real.log t : ℂ)) * (x 0).val t 0‖)
      (nhdsWithin (0 : ℝ) (Ioo 0 1)) (nhds ‖v 0 0‖) := by
    rw [hlam, neg_neg] at hl
    exact ((continuous_apply (0 : Fin 1)).continuousAt.tendsto.comp hl).norm
  obtain ⟨c, hc⟩ := hitchinScalar_curve (x 0)
  have hzero : Tendsto (fun t : ℝ => ‖(t : ℂ) * c‖)
      (nhdsWithin (0 : ℝ) (Ioo 0 1)) (nhds 0) := by
    simpa using ((Complex.continuous_ofReal.mul continuous_const).continuousAt (x := (0 : ℝ))).tendsto.norm.mono_left nhdsWithin_le_nhds
  have heq : (fun t : ℝ => ‖Complex.exp (Complex.I * (Real.log t : ℂ)) * (x 0).val t 0‖)
      =ᶠ[nhdsWithin (0 : ℝ) (Ioo 0 1)] (fun t : ℝ => ‖(t : ℂ) * c‖) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hc t ht, norm_mul, Complex.norm_exp]
    simp [Complex.mul_re]
  have : NeBot (nhdsWithin (0 : ℝ) (Ioo 0 1)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  exact hv0 (norm_eq_zero.mp (tendsto_nhds_unique (hlim.congr' heq) hzero))
