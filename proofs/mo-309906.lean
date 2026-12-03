import OMAStatements.S_mo_309906

namespace OMA.Mo309906Proof

open S_mo_309906
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma correction_zero (P : Submodule ℝ E) (b : OrthonormalBasis (Fin 2) ℝ P)
    (v : E) : planeRotationCorrection P b 0 v = 0 := by
  simp [planeRotationCorrection, Orientation.rotation_zero]

lemma block_zero {k : ℕ} (P : Fin k → Submodule ℝ E)
    (b : ∀ i, OrthonormalBasis (Fin 2) ℝ (P i)) (v : E) :
    blockRotation P b (fun _ => 0) v = v := by
  simp [blockRotation, LinearMap.sum_apply, correction_zero]

lemma block_single {k : ℕ} (P : Fin k → Submodule ℝ E)
    (b : ∀ i, OrthonormalBasis (Fin 2) ℝ (P i)) (i : Fin k) (t : ℝ) (v : E) :
    blockRotation P b (fun j => if j = i then t else 0) v =
      v + planeRotationCorrection (P i) (b i) t v := by
  simp only [blockRotation, LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, correction_zero]
  · simp

lemma quarter_forces (P : Submodule ℝ E) (b : OrthonormalBasis (Fin 2) ℝ P)
    (v : E) (μ : ℝ)
    (h : (v + planeRotationCorrection P b (Real.pi / 2) v) + v = μ • v) :
    v ∈ P.orthogonal := by
  letI : Fact (Module.finrank ℝ P = 2) :=
    ⟨by simpa using Module.finrank_eq_card_basis b.toBasis⟩
  let x := P.orthogonalProjectionOnto v
  let R := b.toBasis.orientation.rotation ((Real.pi / 2 : ℝ) : Real.Angle)
  have hc : planeRotationCorrection P b (Real.pi / 2) v = ((R x - x : P) : E) := rfl
  have hh : (x + (R x - x)) + x = μ • x := by
    rw [hc] at h
    simpa only [map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      using congrArg (fun w : E => P.orthogonalProjectionOnto w) h
  have he : x + (R x - x) = R x := by abel
  rw [he] at hh
  have ho : inner ℝ (R x) x = 0 := b.toBasis.orientation.inner_rotation_pi_div_two_left x
  have hz := congrArg (fun y : P => inner ℝ (R x) y) hh
  simp only [inner_add_right, real_inner_smul_right, ho, add_zero, mul_zero] at hz
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
  change x = 0
  apply R.injective
  rw [map_zero]
  exact inner_self_eq_zero.mp hz

lemma block_fixed {k : ℕ} (P : Fin k → Submodule ℝ E)
    (b : ∀ i, OrthonormalBasis (Fin 2) ℝ (P i)) (θ : Fin k → ℝ)
    (v : E) (hv : ∀ i, v ∈ (P i).orthogonal) : blockRotation P b θ v = v := by
  have hc (i : Fin k) : planeRotationCorrection (P i) (b i) (θ i) v = 0 := by
    have hp := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (hv i)
    simp [planeRotationCorrection, hp]
  simp [blockRotation, LinearMap.sum_apply, hc]

lemma block_forces {k : ℕ} (P : Fin k → Submodule ℝ E)
    (b : ∀ i, OrthonormalBasis (Fin 2) ℝ (P i)) (v : E)
    (hv : ∀ θ, ∃ μ : ℝ, blockRotation P b θ v + v = μ • v) :
    ∀ i, v ∈ (P i).orthogonal := by
  intro i
  obtain ⟨μ, hμ⟩ := hv (fun j => if j = i then Real.pi / 2 else 0)
  rw [block_single] at hμ
  exact quarter_forces (P i) (b i) v μ hμ

end OMA.Mo309906Proof

open OMA.S_mo_309906 OMA.Mo309906Proof

theorem OMA.solution : type_of% @OMA.S_mo_309906.main := by
  intro E _ _ _ k l P Q bP bQ _ _
  rw [Submodule.ne_bot_iff]
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    LinearMap.add_apply]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, ⟨block_forces P bP v ?_, block_forces Q bQ v ?_⟩, hv⟩
    · intro α
      simpa only [block_zero] using h α (fun _ => 0)
    · intro β
      simpa only [block_zero, add_comm v] using h (fun _ => 0) β
  · rintro ⟨v, ⟨hP, hQ⟩, hv⟩
    refine ⟨v, hv, fun α β => ⟨2, ?_⟩⟩
    rw [block_fixed P bP α v hP, block_fixed Q bQ β v hQ, two_smul]
