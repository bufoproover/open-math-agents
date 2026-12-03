import OMAStatements.S_mo_293982

open Matrix OMA.S_mo_293982
namespace OMA.Mo293982
open scoped MatrixGroups TensorProduct

noncomputable def diag {R : Type*} [CommRing R] (u : Rˣ) : GL (Fin 2) R where
  val := Matrix.diagonal ![(u : R), 1]
  inv := Matrix.diagonal ![((u⁻¹ : Rˣ) : R), 1]
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; apply congrArg Matrix.diagonal; funext i; fin_cases i <;> simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; apply congrArg Matrix.diagonal; funext i; fin_cases i <;> simp

@[simp] theorem det_diag {R : Type*} [CommRing R] (u : Rˣ) :
    GeneralLinearGroup.det (diag u) = u := by
  apply Units.ext
  change (Matrix.diagonal ![(u : R), 1]).det = ↑u
  simp [Fin.prod_univ_two]

@[simp] theorem map_diag {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : Rˣ) :
    GeneralLinearGroup.map f (diag u) = diag (Units.map f.toMonoidHom u) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, GeneralLinearGroup.map]

@[simp] theorem diag_one {R : Type*} [CommRing R] : diag (1 : Rˣ) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem det_natural {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : GL (Fin 2) R) :
    GeneralLinearGroup.det (GeneralLinearGroup.map f A) = Units.map f.toMonoidHom (GeneralLinearGroup.det A) := by
  apply Units.ext
  exact (RingHom.map_det f (A : Matrix (Fin 2) (Fin 2) R)).symm

noncomputable def diagHom {R : Type*} [CommRing R] : Rˣ →* GL (Fin 2) R where
  toFun := diag
  map_one' := diag_one
  map_mul' u v := by
    apply Units.ext
    change Matrix.diagonal ![(↑(u * v) : R), 1] = Matrix.diagonal ![(u : R), 1] * Matrix.diagonal ![(v : R), 1]
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i <;> simp

theorem factor {F : Type*} [Field F] [CharZero F] (ψ : ProjGenLinGroup (Fin 2) F →* ℂˣ) :
    ∃! χ : Fˣ →* ℂˣ, isDeterminantPullback F ψ χ := by
  let f := ψ.comp (project F)
  let d := GeneralLinearGroup.det (n := Fin 2) (R := F)
  have hk : d.ker ≤ f.ker := by
    intro A hA
    let a : SpecialLinearGroup (Fin 2) F := ⟨↑A, congrArg Units.val (MonoidHom.mem_ker.mp hA)⟩
    have ha : SpecialLinearGroup.toGL a = A := Units.ext rfl
    have htop : commutator (SpecialLinearGroup (Fin 2) F) = ⊤ :=
      Matrix.SL2.commutator_eq_top (a := (2 : F)) (by norm_num) (by norm_num)
    have hle : commutator (SpecialLinearGroup (Fin 2) F) ≤
        (f.comp SpecialLinearGroup.toGL).ker := Abelianization.commutator_subset_ker _
    rw [htop] at hle
    simpa [ha, MonoidHom.mem_ker] using hle (show a ∈ (⊤ : Subgroup (SpecialLinearGroup (Fin 2) F)) from trivial)
  let χ := f.comp diagHom
  have hχ : isDeterminantPullback F ψ χ := by
    apply MonoidHom.ext
    intro A
    have he : A / diag (d A) ∈ d.ker := by
      simp [MonoidHom.mem_ker, d]
    have hf := MonoidHom.mem_ker.mp (hk he)
    rw [map_div, div_eq_one] at hf
    exact hf
  refine ⟨χ, hχ, ?_⟩
  intro η hη
  apply MonoidHom.ext
  intro u
  simpa using (DFunLike.congr_fun hη (diag u)).symm.trans (DFunLike.congr_fun hχ (diag u))

theorem det_scalar {R : Type*} [CommRing R] (u : Rˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) u) = u ^ 2 := by
  apply Units.ext
  change (Matrix.diagonal (fun _ : Fin 2 => (u : R))).det = _
  simp [pow_two]

theorem descent {F : Type*} [Field F] (χ : Fˣ →* ℂˣ) : squares F ≤ χ.ker ↔
    ∃ ψ : ProjGenLinGroup (Fin 2) F →* ℂˣ, isDeterminantPullback F ψ χ := by
  have h : Subgroup.center (GL (Fin 2) F) ≤ (χ.comp GeneralLinearGroup.det).ker ↔ squares F ≤ χ.ker := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    constructor
    · rintro h _ ⟨u, rfl⟩
      have hu : GeneralLinearGroup.scalar (Fin 2) u ∈ (GeneralLinearGroup.scalar (Fin 2)).range := ⟨u, rfl⟩
      simpa [MonoidHom.mem_ker, det_scalar] using h hu
    · rintro h _ ⟨u, rfl⟩
      have hu : u ^ 2 ∈ squares F := ⟨u, rfl⟩
      simpa [MonoidHom.mem_ker, det_scalar] using h hu
  constructor
  · intro hs
    exact ⟨QuotientGroup.lift _ _ (h.mpr hs), rfl⟩
  · rintro ⟨ψ, hψ⟩
    apply h.mp
    rw [← hψ]
    intro A hA
    have he : project F A = 1 := (QuotientGroup.eq_one_iff A).mpr hA
    simp [MonoidHom.mem_ker, he]

section
variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra ℚ_[p] F]

theorem levelEquiv {ψ : ProjGenLinGroup (Fin 2) F →* ℂˣ} {χ : Fˣ →* ℂˣ}
    (h : isDeterminantPullback F ψ χ) (r : ℕ) :
    unitLevel p F r ≤ χ.ker ↔ projectiveLevel p F r ≤ ψ.ker := by
  have he (A : GL (Fin 2) F) : ψ (project F A) = χ (GeneralLinearGroup.det A) := DFunLike.congr_fun h A
  let f := (ringOfIntegers p F).subtype
  cases r with
  | zero =>
    constructor
    · rintro hU _ ⟨A, -, rfl⟩
      exact MonoidHom.mem_ker.mpr (by
        change ψ (project F (GeneralLinearGroup.map f A)) = 1
        rw [he, det_natural]
        exact hU ⟨GeneralLinearGroup.det A, trivial, rfl⟩)
    · rintro hK _ ⟨u, -, rfl⟩
      have hh := MonoidHom.mem_ker.mp (hK ⟨diag u, trivial, rfl⟩)
      change ψ (project F (GeneralLinearGroup.map f (diag u))) = 1 at hh
      simpa [he] using hh
  | succ n =>
    let q := Ideal.Quotient.mk (maximalIdeal p F ^ (n + 1))
    constructor
    · rintro hU _ ⟨A, hA, rfl⟩
      exact MonoidHom.mem_ker.mpr (by
        change ψ (project F (GeneralLinearGroup.map f A)) = 1
        rw [he, det_natural]
        apply hU
        refine ⟨GeneralLinearGroup.det A, ?_, rfl⟩
        change Units.map q.toMonoidHom (GeneralLinearGroup.det A) = 1
        rw [← det_natural, show GeneralLinearGroup.map q A = 1 from hA, map_one])
    · rintro hK _ ⟨u, hu, rfl⟩
      have hh := MonoidHom.mem_ker.mp (hK ⟨diag u, by
        change GeneralLinearGroup.map q (diag u) = 1
        rw [map_diag, show Units.map q.toMonoidHom u = 1 from hu, diag_one], rfl⟩)
      change ψ (project F (GeneralLinearGroup.map f (diag u))) = 1 at hh
      simpa [he] using hh

theorem levelsAnti : Antitone (unitLevel p F) := by
  intro m n hmn
  cases m with
  | zero =>
    cases n <;> exact Subgroup.map_mono le_top
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      apply Subgroup.map_mono
      intro u hu
      change Units.map (Ideal.Quotient.mk _).toMonoidHom u = 1 at hu ⊢
      apply Units.ext
      change Ideal.Quotient.mk _ (u : ringOfIntegers p F) = 1
      have h := congrArg Units.val hu
      change Ideal.Quotient.mk _ (u : ringOfIntegers p F) = 1 at h
      rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at h ⊢
      exact Ideal.pow_le_pow_right hmn h
end

universe u

theorem finiteCompleteAux {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    [IsAdicComplete I R] (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete I M := by
  rw [← AdicCompletion.of_bijective_iff]
  let e1 : M ≃ₗ[R] R ⊗[R] M := (TensorProduct.lid R M).symm
  let e2 : R ⊗[R] M ≃ₗ[R] AdicCompletion I R ⊗[R] M :=
    LinearEquiv.rTensor M (AdicCompletion.ofLinearEquiv I R)
  let e3 : AdicCompletion I R ⊗[R] M ≃ₗ[R] AdicCompletion I M :=
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).restrictScalars R
  have h1 : AdicCompletion.of I R (1 : R) = 1 := by
    have h := (AdicCompletion.algebraMap_apply (S := R) (I := I) (1 : R)).symm
    rw [map_one] at h
    simpa using h
  have he : (AdicCompletion.of I M : M → _) = e3 ∘ e2 ∘ e1 := by
    funext x
    simp [e1, e2, e3, h1]
  rw [he]
  exact e3.bijective.comp (e2.bijective.comp e1.bijective)

theorem freeComplete {R : Type*} [CommRing R] [IsNoetherianRing R] [StrongRankCondition R]
    (I : Ideal R) [IsAdicComplete I R] (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] : IsAdicComplete I M := by
  let b := (Module.finBasis R M).equivFun.symm
  let N := Fin (Module.finrank R M) → R
  have : IsAdicComplete I N := finiteCompleteAux I N
  rw [← AdicCompletion.of_bijective_iff]
  have he : (AdicCompletion.of I M : M → _) = (AdicCompletion.congr I b) ∘ (AdicCompletion.of I N) ∘ b.symm := by
    funext x
    change AdicCompletion.of I M x = AdicCompletion.map I (b : N →ₗ[R] M) (AdicCompletion.of I N (b.symm x))
    rw [AdicCompletion.map_of, LinearEquiv.coe_coe, b.apply_symm_apply]
  rw [he]
  exact (AdicCompletion.congr I b).bijective.comp ((AdicCompletion.of_bijective I N).comp b.symm.bijective)

theorem henselSquare {B : Type*} [CommRing B] (I : Ideal B) [HenselianRing B I]
    (a : B) (ha : a ∈ I) : ∃ b : B, b ^ 2 = 1 + 4 * a := by
  let f : Polynomial B := Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C a)
  have hm : f.Monic := by
    have hd : (Polynomial.X - Polynomial.C a : Polynomial B).degree < (2 : ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_X_sub_C_le a) (by norm_num)
    exact Polynomial.monic_X_pow_add hd
  obtain ⟨z, hz, _⟩ := HenselianRing.is_henselian f hm 0 (by simpa [f] using I.neg_mem ha) (by simp [f])
  refine ⟨1 + 2 * z, ?_⟩
  have hh : z ^ 2 + (z - a) = 0 := by simpa [Polynomial.IsRoot, f] using hz
  linear_combination 4 * hh

set_option maxHeartbeats 700000 in
theorem localSquare (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] : ∃ n, unitLevel p F n ≤ squares F := by
  letI : Algebra ℤ_[p] F := ((algebraMap ℚ_[p] F).comp (PadicInt.subring p).subtype).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := integralClosure ℤ_[p] F
  have : Module.IsTorsionFree ℤ_[p] F := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap ℚ_[p] F).injective.comp (PadicInt.subring p).subtype_injective)
  have : Module.Finite ℤ_[p] B := IsIntegralClosure.finite ℤ_[p] ℚ_[p] F B
  have : Module.Free ℤ_[p] B := IsIntegralClosure.module_free ℤ_[p] ℚ_[p] F B
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  let J := I.map (algebraMap ℤ_[p] B)
  have : IsAdicComplete J B := (IsAdicComplete.map_algebraMap_iff I B).mpr (freeComplete I B)
  have : IsArtinianRing (B ⧸ J) := by
    letI : Field (ℤ_[p] ⧸ I) := Ideal.Quotient.field _
    have : Module.Finite (ℤ_[p] ⧸ I) (B ⧸ J) := Module.Finite.of_restrictScalars_finite ℤ_[p] _ _
    exact IsArtinianRing.of_finite (ℤ_[p] ⧸ I) _
  let Q := Ideal.Quotient.mk J
  let M : Ideal B := (⊥ : Ideal B).jacobson
  have hmap : M.map Q ≤ (⊥ : Ideal (B ⧸ J)).jacobson := by
    have hJ : J ≤ M := IsAdicComplete.le_jacobson_bot J
    have hj : J.jacobson = M := le_antisymm (by
      simpa only [M, Ideal.jacobson_idem] using Ideal.jacobson_mono hJ) (Ideal.jacobson_mono bot_le)
    rw [← hj, Ideal.map_jacobson_of_surjective Ideal.Quotient.mk_surjective] <;> simp
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := B ⧸ J)
  have hMJ : M ^ m ≤ J := by
    have h := Ideal.pow_right_mono hmap m
    rw [hm, ← Ideal.map_pow] at h
    exact (Ideal.map_le_iff_le_comap.mp (show (M ^ m).map Q ≤ ⊥ from h)).trans_eq Ideal.mk_ker
  have hnon : Ideal.span {(4 * (p : ℤ_[p]))} ≠ ⊥ := by
    intro h
    have he : (4 * (p : ℤ_[p])) ∈ (⊥ : Ideal ℤ_[p]) := h ▸ Ideal.subset_span (Set.mem_singleton _)
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (Ideal.mem_bot.mp he)
  obtain ⟨k, hk⟩ := PadicInt.ideal_eq_span_pow_p hnon
  have hi : J ^ k = Ideal.span {(4 * algebraMap ℤ_[p] B p)} := by
    change (I.map (algebraMap ℤ_[p] B)) ^ k = _
    rw [← Ideal.map_pow, show I = Ideal.span {(p : ℤ_[p])} from PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow, ← hk]
    simp [Ideal.map_span, map_ofNat]
  have hsub : M ^ (m * k + 1) ≤ Ideal.span {(4 * algebraMap ℤ_[p] B p)} := by
    rw [← hi]
    calc
      M ^ (m * k + 1) ≤ M ^ (m * k) := Ideal.pow_le_pow_right (Nat.le_succ _)
      _ = (M ^ m) ^ k := pow_mul _ _ _
      _ ≤ J ^ k := Ideal.pow_right_mono hMJ _
  refine ⟨m * k + 1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  change Bˣ at u
  change Units.map (Ideal.Quotient.mk (M ^ (m * k + 1))).toMonoidHom u = 1 at hu
  have he := congrArg Units.val hu
  change Ideal.Quotient.mk (M ^ (m * k + 1)) (u : B) = 1 at he
  rw [← map_one (Ideal.Quotient.mk (M ^ (m * k + 1))), Ideal.Quotient.eq] at he
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hsub he)
  have hpJ : algebraMap ℤ_[p] B p ∈ J := Ideal.mem_map_of_mem _ PadicInt.p_nonunit
  obtain ⟨y, hy⟩ := henselSquare J (algebraMap ℤ_[p] B p * b) (J.mul_mem_right b hpJ)
  have hyu : y ^ 2 = (u : B) := by
    rw [hy]
    linear_combination -hb
  let f := (ringOfIntegers p F).subtype
  have hyF : f y ^ 2 = f (u : B) := by
    change B.val y ^ 2 = B.val (u : B)
    rw [← map_pow, hyu]
  have hyn : f y ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hyF
    exact (Units.ne_zero (Units.map f.toMonoidHom u)) hyF.symm
  refine ⟨Units.mk0 (f y) hyn, ?_⟩
  apply Units.ext
  exact hyF

end OMA.Mo293982

open OMA.Mo293982 in
theorem OMA.solution : type_of% @OMA.S_mo_293982.main := by
  classical
  intro p hp F hF hAF hFD
  have : CharZero F := (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  have conduct (ψ : ProjGenLinGroup (Fin 2) F →* ℂˣ) (χ : Fˣ →* ℂˣ)
      (h : isDeterminantPullback F ψ χ) :
      ∃ n, hasConductor (unitLevel p F) χ n ∧ hasConductor (projectiveLevel p F) ψ n := by
    obtain ⟨r, hr⟩ := localSquare p F
    have hex : ∃ r, unitLevel p F r ≤ χ.ker := ⟨r, hr.trans ((descent χ).mpr ⟨ψ, h⟩)⟩
    have hs := Nat.find_spec hex
    refine ⟨Nat.find hex, ⟨hs, ?_⟩, ⟨(levelEquiv p F h _).mp hs, ?_⟩⟩
    · intro k hk
      exact Nat.find_min' hex hk
    · intro k hk
      exact Nat.find_min' hex ((levelEquiv p F h k).mpr hk)
  have bounded (r : ℕ) (χ : Fˣ →* ℂˣ) : (squares F ⊔ unitLevel p F r) ≤ χ.ker ↔
      ∃ (ψ : ProjGenLinGroup (Fin 2) F →* ℂˣ) (n : ℕ),
        isDeterminantPullback F ψ χ ∧ hasConductor (projectiveLevel p F) ψ n ∧ n ≤ r := by
    rw [sup_le_iff]
    constructor
    · rintro ⟨hs, hu⟩
      obtain ⟨ψ, hψ⟩ := (descent χ).mp hs
      obtain ⟨n, hn, hp⟩ := conduct ψ χ hψ
      exact ⟨ψ, n, hψ, hp, hn.2 (show r ∈ {k | unitLevel p F k ≤ χ.ker} from hu)⟩
    · rintro ⟨ψ, n, hψ, hn, hnr⟩
      exact ⟨(descent χ).mpr ⟨ψ, hψ⟩, (levelsAnti p F hnr).trans ((levelEquiv p F hψ n).mpr hn.1)⟩
  refine ⟨factor, descent, conduct, bounded, ?_⟩
  intro r χ hr
  rw [bounded]
  constructor
  · rintro ⟨ψ, n, hψ, hn, hnr⟩
    exact ⟨ψ, n, hψ, hn, by omega⟩
  · rintro ⟨ψ, n, hψ, hn, hnr⟩
    exact ⟨ψ, n, hψ, hn, by omega⟩
