import Mathlib

/-!
# Compatible reductions of the structure group of a principal fiber bundle

Source: https://mathoverflow.net/questions/255593
Credit: @bufoproover

Let `P` be a principal `G`-bundle over a manifold `M`, where `G` is a Lie
group. Suppose `P` has two distinct topological reductions `Q₁` and `Q₂`:
for `a = 1, 2`, the bundle `Qₐ` is principal for `Hₐ`, and extension along
`ρₐ : Hₐ → G` identifies `Qₐ ×_{ρₐ} G` with `P`.

1. What natural compatibility condition can be imposed on the given
   reductions, stated entirely in terms of principal bundles? The source
   illustrates this with the frame bundle of an orientable, almost-complex
   `2n`-manifold. The reductions to `SL(2n, ℝ)`, `O(2n, ℝ)`, `GL(n, ℂ)`,
   and `Sp(2n, ℝ)` come from orientability, a Riemannian metric, an
   almost-complex structure, and a nondegenerate two-form, respectively.
   Their intersection is `U(n)` in the standard realization. The source
   asks how to express compatibility such as `g(v, w) = ω(Jv, w)` in
   principal-bundle terms.
2. Does the mere existence of `Q₁` and `Q₂` imply that `P` has a topological
   reduction to `ρ₁(H₁) ∩ ρ₂(H₂)`, not necessarily inducing the given
   reductions? The answer is negative in general.

Manifolds are finite-dimensional, Hausdorff, second-countable smooth real
manifolds without boundary. The bundles and their trivializations are
topological. Right actions are written as left actions of the opposite
group. An identification of an extension with `P` is encoded by its
continuous equivariant map `Qₐ → P` over `M`. Reductions are distinct if
they are not isomorphic by a group isomorphism over `G` and an equivariant
bundle isomorphism commuting with the maps to `P`. Image subgroups and
subbundles use subspace topologies.

For part 1, compatibility means that the two prescribed images in `P`
come from a common reduction to the intersection subgroup. The criterion
is that every base point have an open neighborhood on which `P` has a
continuous section lying in both images. The intersection of the images
is then itself the common principal subbundle. For part 2, an intersection
reduction may be any principal subbundle of `P` for that subgroup.
-/

namespace OMA.S_mo_255593

open scoped Manifold ContDiff

def HasPrincipalCharts {M E G H : Type*}
    [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace H]
    [Group G] [Group H] [MulAction Gᵐᵒᵖ E]
    (ρ : H →* G) (π : E → M) (A : Set E) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ e : (↥U × H) ≃ₜ {p : E // p ∈ A ∧ π p ∈ U},
      ∀ (y : ↥U) (h : H),
        π (e (y, h)).val = y.val ∧
        (e (y, h)).val = MulOpposite.op (ρ h) • (e (y, 1)).val

def IsPrincipal {M E G : Type*}
    [TopologicalSpace M] [TopologicalSpace E] [Group G] [TopologicalSpace G]
    [MulAction Gᵐᵒᵖ E] (π : E → M) : Prop :=
  IsTopologicalGroup G ∧ Continuous π ∧ ContinuousSMul Gᵐᵒᵖ E ∧
    HasPrincipalCharts (MonoidHom.id G) π Set.univ

def IsReductionAlong {M P Q G H : Type*}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Q]
    [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [MulAction Gᵐᵒᵖ P] [MulAction Hᵐᵒᵖ Q]
    (π : P → M) (ρ : H →* G) (q : Q → M) (f : Q → P) : Prop :=
  IsPrincipal (G := H) q ∧ Continuous ρ ∧ Continuous f ∧
    (∀ z : Q, π (f z) = q z) ∧
    ∀ (z : Q) (h : H), f (MulOpposite.op h • z) = MulOpposite.op (ρ h) • f z

def ForReductionPairs
    (C : ∀ {M G P : Type} [TopologicalSpace M] [TopologicalSpace P]
      [Group G] [TopologicalSpace G] [MulAction Gᵐᵒᵖ P],
      (P → M) → Subgroup G → Subgroup G → Set P → Set P → Prop) : Prop :=
  ∀ (m g : ℕ) (M G P H₁ H₂ Q₁ Q₂ : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (EuclideanSpace ℝ (Fin g)) G] [LieGroup (𝓡 g) ∞ G]
    [TopologicalSpace P] [MulAction Gᵐᵒᵖ P]
    [Group H₁] [Group H₂] [TopologicalSpace H₁] [TopologicalSpace H₂]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂]
    [MulAction H₁ᵐᵒᵖ Q₁] [MulAction H₂ᵐᵒᵖ Q₂]
    (π : P → M) (ρ₁ : H₁ →* G) (ρ₂ : H₂ →* G)
    (q₁ : Q₁ → M) (q₂ : Q₂ → M) (f₁ : Q₁ → P) (f₂ : Q₂ → P),
    IsPrincipal (G := G) π →
    IsReductionAlong π ρ₁ q₁ f₁ →
    IsReductionAlong π ρ₂ q₂ f₂ →
    (¬ ∃ (eH : H₁ ≃* H₂) (eQ : Q₁ ≃ₜ Q₂),
      Continuous eH ∧ Continuous eH.symm ∧
      (∀ h : H₁, ρ₂ (eH h) = ρ₁ h) ∧
      (∀ z : Q₁, f₂ (eQ z) = f₁ z) ∧
      (∀ (z : Q₁) (h : H₁),
        eQ (MulOpposite.op h • z) = MulOpposite.op (eH h) • eQ z)) →
    C π ρ₁.range ρ₂.range (Set.range f₁) (Set.range f₂)

theorem main :
    ForReductionPairs (fun π K₁ K₂ A₁ A₂ =>
      (∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧
        ∃ s : ↥U → _, Continuous s ∧
          ∀ y : ↥U, π (s y) = y.val ∧ s y ∈ A₁ ∩ A₂) ↔
      HasPrincipalCharts (K₁ ⊓ K₂).subtype π (A₁ ∩ A₂)) ∧
    ¬ ForReductionPairs (fun π K₁ K₂ _ _ =>
      ∃ A, HasPrincipalCharts (K₁ ⊓ K₂).subtype π A) := by
  sorry

end OMA.S_mo_255593
