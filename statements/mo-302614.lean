import Mathlib

/-!
# Singularities of quotient of a vector bundle by a lattice

Source: https://mathoverflow.net/questions/302614
Credit: @bufoproover

Let Δ be the open unit disc in ℂ, centered at 0, and let Δ* be Δ with 0
removed. Let V be a holomorphic complex vector bundle of rank g over Δ and
H an integral local system of rank 2g over Δ. The model fibers are ℂ^g and
ℤ^(2g), with coordinates indexed by `Fin g` and `Fin (2 * g)`, respectively.
The integral model fiber has the discrete topology.

Suppose f : H → V is a morphism over Δ: it is additive on each fiber and
sends local flat sections of H to holomorphic sections of V. Assume that
f is injective on every fiber over Δ*, that its kernel on H₀ is isomorphic
to ℤ as an additive group, that f(Hₜ) is a lattice in Vₜ for every t ≠ 0,
and that f(H₀) spans V₀ over ℂ. Here a lattice is a discrete subgroup spanning
the underlying real vector space.

What kind of singularities does V/f(H) have? Can it be smooth? The quotient
is the orbit space for fiberwise translations by f(Hₜ), with the quotient
topology. The statement is that no point over 0 has a Hausdorff open
neighborhood, so the quotient cannot be a smooth complex manifold.
-/

namespace OMA.S_mo_302614

open scoped ContDiff

def unitDisk : TopologicalSpace.Opens ℂ :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

abbrev Disk := ↥unitDisk

def diskZero : Disk :=
  ⟨0, show (0 : ℂ) ∈ Metric.ball 0 1 from Metric.mem_ball_self (by norm_num)⟩

abbrev ComplexFiber (g : ℕ) := Fin g → ℂ

abbrev IntegralFiber (g : ℕ) := Fin (2 * g) → ℤ

def IsIntegralLocalSystem (g : ℕ) (H : Disk → Type*)
    [∀ t, AddCommGroup (H t)]
    [TopologicalSpace (Bundle.TotalSpace (IntegralFiber g) H)] : Prop :=
  ∀ t : Disk, ∃ U : Set Disk, IsOpen U ∧ t ∈ U ∧
    ∃ e : (∀ u : ↥U, H u.val ≃+ IntegralFiber g),
      ∃ φ : {x : Bundle.TotalSpace (IntegralFiber g) H // x.proj ∈ U}
          ≃ₜ (↥U × IntegralFiber g),
        ∀ x, φ x = (⟨x.val.proj, x.property⟩, e ⟨x.val.proj, x.property⟩ x.val.snd)

noncomputable def orbitSetoid {g : ℕ} {H V : Disk → Type*}
    [∀ t, AddCommGroup (H t)] [∀ t, AddCommGroup (V t)]
    (f : ∀ t, H t →ₗ[ℤ] V t) : Setoid (Bundle.TotalSpace (ComplexFiber g) V) :=
  Setoid.ker fun x : Bundle.TotalSpace (ComplexFiber g) V =>
    (⟨x.proj, (LinearMap.range (f x.proj)).mkQ x.snd⟩ :
      Σ t : Disk, V t ⧸ LinearMap.range (f t))

theorem main :
    ∀ (g : ℕ) (V : Disk → Type*)
      [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℂ (V t)]
      [∀ t, NormedSpace ℝ (V t)] [∀ t, IsScalarTower ℝ ℂ (V t)]
      [TopologicalSpace (Bundle.TotalSpace (ComplexFiber g) V)]
      [FiberBundle (ComplexFiber g) V] [VectorBundle ℂ (ComplexFiber g) V]
      [ContMDiffVectorBundle ω (ComplexFiber g) V (modelWithCornersSelf ℂ ℂ)]
      (H : Disk → Type*) [∀ t, AddCommGroup (H t)]
      [TopologicalSpace (Bundle.TotalSpace (IntegralFiber g) H)]
      (hH : IsIntegralLocalSystem g H) (f : ∀ t, H t →ₗ[ℤ] V t)
      (hf : ∀ (U : Set Disk) (s : ∀ t, H t), IsOpen U →
        ContinuousOn (fun t => (⟨t, s t⟩ : Bundle.TotalSpace (IntegralFiber g) H)) U →
        ContMDiffOn (modelWithCornersSelf ℂ ℂ)
          ((modelWithCornersSelf ℂ ℂ).prod (modelWithCornersSelf ℂ (ComplexFiber g))) ω
          (fun t => (⟨t, f t (s t)⟩ : Bundle.TotalSpace (ComplexFiber g) V)) U)
      (hInjective : ∀ t ≠ diskZero, Function.Injective (f t))
      (hKernel : Nonempty (↥(LinearMap.ker (f diskZero)) ≃+ ℤ))
      (hLattice : ∀ t ≠ diskZero,
        ∃ h : DiscreteTopology ↥(LinearMap.range (f t)),
          letI := h
          IsZLattice ℝ (LinearMap.range (f t)))
      (hSpan : Submodule.span ℂ (Set.range (f diskZero)) = ⊤),
      ∀ (v : V diskZero) (U : Set (Quotient (orbitSetoid (g := g) f))),
        IsOpen U → Quotient.mk (orbitSetoid (g := g) f) ⟨diskZero, v⟩ ∈ U → ¬ T2Space ↥U := by
  sorry

end OMA.S_mo_302614
