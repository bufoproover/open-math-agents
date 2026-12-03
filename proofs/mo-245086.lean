import OMAStatements.S_mo_245086

open Filter

namespace OMA

lemma complete_norm (A K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [NontriviallyNormedField K] [Algebra A K] [IsFractionRing A K]
    (hv : ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ a : A, algebraMap A K a = x) : CompleteSpace K := by
  let f := algebraMap A K
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hi : Function.Injective f := IsFractionRing.injective A K
  have hne : f π ≠ 0 := (map_ne_zero_iff f hi).2 hπ.ne_zero
  have hp : 0 < ‖f π‖ := norm_pos_iff.mpr hne
  have hp' : ‖f π‖ < 1 := by
    by_contra! hn
    have hn' : ‖(f π)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hn
    obtain ⟨a, ha⟩ := (hv _).mp hn'
    change f a = (f π)⁻¹ at ha
    apply hπ.not_isUnit
    refine isUnit_iff_dvd_one.mpr ⟨a, hi ?_⟩
    rw [map_mul, ha, mul_inv_cancel₀ hne, map_one]
  have hpow (n : ℕ) (a : A) : a ∈ IsLocalRing.maximalIdeal A ^ n ↔ ‖f a‖ ≤ ‖f π‖ ^ n := by
    have hnp : f (π ^ n) ≠ 0 := by simpa only [map_pow] using pow_ne_zero n hne
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rw [← norm_pow, ← map_pow, ← div_le_one (norm_pos_iff.mpr hnp), ← norm_div, hv]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨b, ?_⟩
      change f b = f (π ^ n * b) / f (π ^ n)
      rw [map_mul, mul_comm, mul_div_cancel_right₀ _ hnp]
    · rintro ⟨b, hb⟩
      refine ⟨b, hi ?_⟩
      rw [map_mul, mul_comm]
      exact ((eq_div_iff hnp).mp hb).symm
  letI : WithIdeal A := ⟨IsLocalRing.maximalIdeal A⟩
  have hc : CompleteSpace A := (IsAdic.isPrecomplete_iff (I := IsLocalRing.maximalIdeal A) rfl).mp inferInstance
  have ha := (show IsAdic (IsLocalRing.maximalIdeal A) from rfl).hasBasis_nhds_zero
  have hk := (Metric.nhds_basis_ball (x := (0 : K))).comap f
  have he : nhds (0 : A) = Filter.comap f (nhds (0 : K)) := by
    apply ha.ext hk
    · intro n _
      refine ⟨‖f π‖ ^ n, pow_pos hp _, ?_⟩
      intro a h
      have hh : dist (f a) 0 < ‖f π‖ ^ n := h
      exact (hpow _ _).2 (dist_zero_right (f a) ▸ hh.le)
    · intro r hr
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hp'
      refine ⟨n, trivial, ?_⟩
      intro a h
      exact Metric.mem_ball.mpr (by rw [dist_zero_right]; exact ((hpow _ _).1 h).trans_lt hn)
  have hf : IsUniformInducing f := by
    refine ⟨?_⟩
    rw [uniformity_eq_comap_nhds_zero A, uniformity_eq_comap_nhds_zero K, he]
    simp only [Filter.comap_comap, Function.comp_def, map_sub]
  apply NormedField.completeSpace_iff_isComplete_closedBall.mpr
  have heq : Metric.closedBall (0 : K) 1 = Set.range f := by
    ext x
    simpa [f, Metric.mem_closedBall, dist_zero_right] using hv x
  rw [heq]
  exact hf.isComplete_range

lemma integral_fg (A K L : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    (hv : ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ a : A, algebraMap A K a = x) :
    (integralClosure A L).toSubmodule.FG := by
  classical
  letI := spectralNorm.normedField K L
  letI := spectralNorm.normedAlgebra K L
  have hB (x : L) (hx : IsIntegral A x) : ‖x‖ ≤ 1 := by
    change spectralValue (minpoly K x) ≤ 1
    rw [spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) x))]
    intro n
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hx, Polynomial.coeff_map]
    exact (hv _).2 ⟨_, rfl⟩
  let ι := Fin (Module.finrank K L)
  let b : Module.Basis ι K L := Module.finBasis K L
  let e := b.equivFunL
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm K ‖e.toContinuousLinearMap‖
  have hc0 : 0 < ‖c‖ := (norm_nonneg _).trans_lt hc
  let g : (ι → A) →ₗ[A] (ι → K) := LinearMap.pi fun i => (Algebra.linearMap A K).comp (LinearMap.proj i)
  let f : (ι → A) →ₗ[A] L :=
    (b.equivFun.symm.toLinearMap.restrictScalars A).comp (c • g)
  apply Submodule.FG.of_le_of_isNoetherian (T := f.range)
  intro x hx
  have hx1 := hB x hx
  have hcoord (i : ι) : ‖c⁻¹ * e x i‖ ≤ 1 := by
    rw [norm_mul, norm_inv, ← div_eq_inv_mul, div_le_one hc0]
    calc
      ‖e x i‖ ≤ ‖e x‖ := norm_le_pi_norm _ _
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖x‖ := e.toContinuousLinearMap.le_opNorm x
      _ ≤ ‖e.toContinuousLinearMap‖ := mul_le_of_le_one_right (norm_nonneg _) hx1
      _ ≤ ‖c‖ := hc.le
  choose a ha using fun i => (hv _).mp (hcoord i)
  refine ⟨a, ?_⟩
  apply b.equivFun.injective
  change b.equivFun (b.equivFun.symm (c • g a)) = b.equivFun x
  rw [LinearEquiv.apply_symm_apply]
  funext i
  change c * algebraMap A K (a i) = e x i
  rw [ha i, ← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mp hc0), one_mul]

lemma basis_of_fg (A K L : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    (h : (integralClosure A L).toSubmodule.FG) :
    Nonempty (Module.Basis (Fin (Module.finrank K L)) A ↥(integralClosure A L)) := by
  let M := (integralClosure A L).toSubmodule
  have : Submodule.IsLattice K M := by
    refine ⟨h, ?_⟩
    obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A K L
    apply top_unique
    rw [← b.span_eq]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact hb i)
  have hr := congrArg Cardinal.toNat (Submodule.IsLattice.rank' K M)
  change Module.finrank A M = Module.finrank K L at hr
  rw [← hr]
  exact ⟨Module.finBasis A M⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  apply OMA.basis_of_fg A K L
  let p := IsDiscreteValuationRing.maximalIdeal A
  letI : Valued K (WithZero (Multiplicative ℤ)) := p.adicValued
  letI : (Valued.v (R := K) (Γ₀ := WithZero (Multiplicative ℤ))).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne (p.valuation K) (e := 2) (by norm_num)
  letI := Valued.toNontriviallyNormedField K (WithZero (Multiplicative ℤ))
  have hv (x : K) : ‖x‖ ≤ 1 ↔ ∃ a : A, algebraMap A K a = x := by
    rw [Valued.toNormedField.norm_le_one_iff]
    exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one, by rintro ⟨a, rfl⟩; exact p.valuation_le_one a⟩
  have : CompleteSpace K := OMA.complete_norm A K hv
  exact OMA.integral_fg A K L hv
