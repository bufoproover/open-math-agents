import OMAStatements.S_mo_426031

namespace OMA.S_mo_426031

universe u

noncomputable instance exampleInner : InnerProductSpace ℝ (ULift.{u} ℂ) :=
  InnerProductSpace.induced (ULift.moduleEquiv (R := ℝ) (M := ℂ)).toLinearMap

instance exampleFinite : FiniteDimensional ℝ (ULift.{u} ℂ) :=
  (ULift.moduleEquiv (R := ℝ) (M := ℂ)).symm.finiteDimensional

noncomputable def exampleLift : ULift.{u} ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.ulift ℝ ℂ

noncomputable def exampleJ : Module.End ℝ (ULift.{u} ℂ) :=
  exampleLift.symm.toLinearEquiv.toLinearMap.comp
    ((LinearMap.mulLeft ℝ Complex.I).comp exampleLift.toLinearEquiv.toLinearMap)

noncomputable def exampleA : ULift.{u} ℂ ≃ₗᵢ[ℝ] ULift.{u} ℂ :=
  (exampleLift.trans Complex.conjLIE).trans exampleLift.symm

noncomputable def exampleNeg : ULift.{u} ℂ ≃ₗᵢ[ℝ] ULift.{u} ℂ :=
  ⟨LinearEquiv.neg ℝ, norm_neg⟩

lemma example_square : (exampleJ.{u} * exampleJ.{u}) = -1 := by
  ext z : 1
  apply ULift.ext
  change Complex.I * (Complex.I * z.down) = -z.down
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

lemma example_sandwich :
    let a := exampleA.{u}.toLinearEquiv.toLinearMap
    exampleJ * a * exampleJ = a := by
  dsimp only
  ext z : 1
  apply ULift.ext
  change Complex.I * (starRingEnd ℂ) (Complex.I * z.down) = (starRingEnd ℂ) z.down
  simp [map_mul, ← mul_assoc, Complex.I_mul_I]

lemma example_full_iso (K : Submodule ℝ (ULift.{u} ℂ)) (hK : K = ⊤) :
    ∃ L : ℂ ≃ₗᵢ[ℝ] K, ∀ z, (L z : ULift ℂ).down = z := by
  let f : ℂ →ₗᵢ[ℝ] K :=
    { toLinearMap := exampleLift.symm.toLinearEquiv.toLinearMap.codRestrict K
        (fun z => by simp [hK])
      norm_map' := fun _ => rfl }
  refine ⟨LinearIsometryEquiv.ofSurjective f ?_, fun _ => rfl⟩
  intro z
  exact ⟨(z : ULift ℂ).down, Subtype.ext (ULift.ext _ _ rfl)⟩

lemma example_orthogonal (z : ULift.{u} ℂ)
    (h₁ : Inner.inner ℝ z (ULift.up (1 : ℂ)) = 0)
    (h₂ : Inner.inner ℝ z (ULift.up Complex.I) = 0) : z = 0 := by
  apply ULift.ext
  change z.down = 0
  change Inner.inner ℝ z.down (1 : ℂ) = 0 at h₁
  change Inner.inner ℝ z.down Complex.I = 0 at h₂
  apply Complex.ext
  · simpa [Complex.inner] using h₁
  · simpa [Complex.inner, Complex.mul_re] using h₂

lemma example_data (K : Submodule ℝ (ULift.{u} ℂ)) (hK : K = ⊤) (n : ℕ) (hn : n = 2) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ K) (r : Fin n → Module.End ℝ (ULift.{u} ℂ)),
      (∀ j : Fin n,
        let ej : ULift.{u} ℂ := ↑(e j)
        r j ej = -(exampleJ ej) ∧ r j (exampleJ ej) = -ej ∧
        (∀ v : ULift.{u} ℂ, Inner.inner ℝ v ej = 0 →
          Inner.inner ℝ v (exampleJ ej) = 0 → r j v = v)) ∧
      exampleNeg.toLinearEquiv.toLinearMap = (List.ofFn r).prod := by
  subst n
  obtain ⟨L, hL⟩ := example_full_iso K hK
  let e := Complex.orthonormalBasisOneI.map L
  let a := exampleA.{u}.toLinearEquiv.toLinearMap
  let s : Fin 2 → Module.End ℝ (ULift.{u} ℂ) := ![-(exampleJ * a), exampleJ * a]
  have he₀ : (e 0 : ULift ℂ) = ULift.up 1 := by
    apply ULift.ext
    simp [e, hL, Complex.coe_orthonormalBasisOneI]
  have he₁ : (e 1 : ULift ℂ) = ULift.up Complex.I := by
    apply ULift.ext
    simp [e, hL, Complex.coe_orthonormalBasisOneI]
  have hs₀ (z : ULift.{u} ℂ) : (s 0 z).down = -(Complex.I * (starRingEnd ℂ) z.down) := rfl
  have hs₁ (z : ULift.{u} ℂ) : (s 1 z).down = Complex.I * (starRingEnd ℂ) z.down := rfl
  have hJ₀ : exampleJ.{u} (ULift.up 1) = ULift.up Complex.I := by
    apply ULift.ext
    change Complex.I * 1 = Complex.I
    exact mul_one _
  have hJ₁ : exampleJ.{u} (ULift.up Complex.I) = ULift.up (-1) := by
    apply ULift.ext
    exact Complex.I_mul_I
  let hstep (j : Fin 2) (w : ULift.{u} ℂ) : Prop :=
    s j w = -(exampleJ w) ∧ s j (exampleJ w) = -w ∧
      (∀ v : ULift.{u} ℂ, Inner.inner ℝ v w = 0 →
        Inner.inner ℝ v (exampleJ w) = 0 → s j v = v)
  refine ⟨e, s, ?_, ?_⟩
  · intro j
    change hstep j (e j : ULift ℂ)
    fin_cases j
    · change hstep 0 (e 0 : ULift ℂ)
      rw [he₀]
      dsimp only [hstep]
      rw [hJ₀]
      refine ⟨ULift.ext _ _ (by simp [hs₀]), ULift.ext _ _ (by simp [hs₀, Complex.I_mul_I]), ?_⟩
      intro v h₁ h₂
      rw [example_orthogonal v h₁ h₂, map_zero]
    · change hstep 1 (e 1 : ULift ℂ)
      rw [he₁]
      dsimp only [hstep]
      rw [hJ₁]
      refine ⟨ULift.ext _ _ (by simp [hs₁, Complex.I_mul_I]), ULift.ext _ _ (by simp [hs₁]), ?_⟩
      intro v h₂ h₁
      have hv : v = 0 := example_orthogonal v (by
        change Inner.inner ℝ v.down (1 : ℂ) = 0
        change Inner.inner ℝ v.down (-1 : ℂ) = 0 at h₁
        simpa using h₁) h₂
      rw [hv, map_zero]
  · have hlist : List.ofFn s = [s 0, s 1] := by simp [List.ofFn_succ]
    rw [hlist]
    ext z : 1
    apply ULift.ext
    change -z.down = (s 0 (s 1 z)).down
    simp [hs₀, hs₁, map_mul, ← mul_assoc, Complex.I_mul_I]

end OMA.S_mo_426031

open OMA.S_mo_426031

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426031.main) := by
  intro h
  have h' := h (V := ULift ℂ)
  let J := exampleJ
  let A := exampleA
  let a : Module.End ℝ (ULift ℂ) := A.toLinearEquiv.toLinearMap
  let K := LinearMap.ker (LinearMap.adjoint (P J a))
  let n := Module.finrank ℝ (LinearMap.ker (P J a))
  have hJ : J * J = -1 := example_square
  have hJA : J * a * J = a := example_sandwich
  have hP : P J a = 0 := by simp [P, hJA]
  have hn : n = 2 := by
    change Module.finrank ℝ ↥(LinearMap.ker (P J a)) = 2
    rw [hP, LinearMap.ker_zero, finrank_top, exampleLift.toLinearEquiv.finrank_eq,
      Complex.finrank_real_complex]
  have hK : K = ⊤ := by simp [K, hP]
  obtain ⟨e, r, hr, hR⟩ := example_data K hK n hn
  have hB : (A.trans exampleNeg).toLinearEquiv.toLinearMap = -a := by rfl
  have hBzero : P J ((A.trans exampleNeg).toLinearEquiv.toLinearMap) = 0 := by
    have hs : J * (-a) * J = -(J * a * J) := by
      ext z : 1
      change J (-a (J z)) = -J (a (J z))
      exact map_neg J _
    rw [hB]
    simp only [P, hs, hJA, sub_self, smul_zero]
  have hunit := (h' J hJ A e r hr exampleNeg hR).2
  rw [hBzero] at hunit
  exact not_isUnit_zero hunit
