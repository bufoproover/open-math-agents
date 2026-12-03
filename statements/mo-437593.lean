import Mathlib

/-!
# Flatness of tensor products of analytic germs

Source: https://mathoverflow.net/questions/437593
Credit: @bufoproover

Let `𝒪(ℂⁿ)₀` denote the local ring of germs at the origin of holomorphic functions
on `ℂⁿ`. Is the canonical map
`𝒪(ℂⁿ)₀ ⊗[ℂ] 𝒪(ℂᵐ)₀ → 𝒪(ℂⁿ⁺ᵐ)₀`
flat as a map of commutative complex algebras?

The dimensions `n` and `m` range over the natural numbers, including zero.
Coordinates in `ℂⁿ` are indexed by `Fin n`, and the target space is modeled as
`ℂⁿ × ℂᵐ`, with the coordinate blocks in that order. Two functions define
the same germ if they agree on a neighborhood of zero. A holomorphic germ
is a germ with a representative analytic at zero. The tensor product is
algebraic, and the canonical map sends `[f] ⊗ [g]` to the germ of
`(x, y) ↦ f x * g y`. The affirmative statement asserts that for every
`n` and `m` the target is flat as a module over the source via this map.
-/

namespace OMA.S_mo_437593

open scoped Topology TensorProduct

abbrev GermZero (E : Type) [NormedAddCommGroup E] :=
  (𝓝 (0 : E)).Germ ℂ

noncomputable def germAlgebra (E : Type) [NormedAddCommGroup E] :
    Algebra ℂ (GermZero E) :=
  (show ℂ →+* GermZero E from
    { toFun := fun c => ((fun _ : E => c) : GermZero E)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }).toAlgebra

noncomputable def holomorphicGerms (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E] :
    @Subalgebra ℂ (GermZero E) _ _ (germAlgebra E) := by
  letI : Algebra ℂ (GermZero E) := germAlgebra E
  exact
    { carrier := {g | ∃ f : E → ℂ, AnalyticAt ℂ f 0 ∧ (f : GermZero E) = g}
      zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
      one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
      add_mem' := by
        rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨fun x => f x + g x, hf.add hg, rfl⟩
      mul_mem' := by
        rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨fun x => f x * g x, hf.mul hg, rfl⟩
      algebraMap_mem' := by
        intro c
        exact ⟨fun _ => c, analyticAt_const, rfl⟩ }

abbrev HolomorphicGerm (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  ↥(holomorphicGerms E)

noncomputable def pullback {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) :
    HolomorphicGerm F →ₐ[ℂ] HolomorphicGerm E := by
  have hL : Filter.Tendsto (⇑L) (𝓝 (0 : E)) (𝓝 (0 : F)) := by
    have h : ContinuousAt (⇑L) (0 : E) := L.continuous.continuousAt
    change Filter.Tendsto (⇑L) (𝓝 (0 : E)) (𝓝 (L 0)) at h
    simpa only [map_zero] using h
  let p : GermZero F → GermZero E := fun g => g.compTendsto (⇑L) hL
  have rep (g : HolomorphicGerm F) :
      ∃ f : F → ℂ, AnalyticAt ℂ f 0 ∧ (f : GermZero F) = g.val := by
    have hg := g.property
    change ∃ f : F → ℂ, AnalyticAt ℂ f 0 ∧ (f : GermZero F) = g.val at hg
    exact hg
  have hp (g : HolomorphicGerm F) : p g.val ∈ holomorphicGerms E := by
    change ∃ f : E → ℂ, AnalyticAt ℂ f 0 ∧ (f : GermZero E) = p g.val
    obtain ⟨f, hf, hfg⟩ := rep g
    have hfL : AnalyticAt ℂ f (L 0) := by
      simpa only [map_zero] using hf
    refine ⟨fun x => f (L x), hfL.comp (L.analyticAt 0), ?_⟩
    rw [← hfg] <;> rfl
  exact
    { toFun := fun g => ⟨p g.val, hp g⟩
      map_zero' := by apply Subtype.ext; rfl
      map_one' := by apply Subtype.ext; rfl
      map_add' := by
        intro g h
        apply Subtype.ext
        change p (g.val + h.val) = p g.val + p h.val
        obtain ⟨f, _, hf⟩ := rep g
        obtain ⟨k, _, hk⟩ := rep h
        rw [← hf, ← hk] <;> rfl
      map_mul' := by
        intro g h
        apply Subtype.ext
        change p (g.val * h.val) = p g.val * p h.val
        obtain ⟨f, _, hf⟩ := rep g
        obtain ⟨k, _, hk⟩ := rep h
        rw [← hf, ← hk] <;> rfl
      commutes' := by
        intro c
        apply Subtype.ext
        change p ((fun _ : F => c) : GermZero F) = ((fun _ : E => c) : GermZero E)
        rfl }

abbrev GermTensor (n m : ℕ) :=
  HolomorphicGerm (Fin n → ℂ) ⊗[ℂ] HolomorphicGerm (Fin m → ℂ)

noncomputable def comparison (n m : ℕ) :
    GermTensor n m →ₐ[ℂ] HolomorphicGerm ((Fin n → ℂ) × (Fin m → ℂ)) :=
  Algebra.TensorProduct.lift
    (pullback (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin m → ℂ)))
    (pullback (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin m → ℂ)))
    (by intro a b; exact mul_comm _ _)

theorem main : ∀ n m : ℕ,
    @RingHom.Flat (GermTensor n m) (HolomorphicGerm ((Fin n → ℂ) × (Fin m → ℂ)))
      inferInstance inferInstance (by exact (comparison n m).toRingHom) := by
  sorry

end OMA.S_mo_437593
