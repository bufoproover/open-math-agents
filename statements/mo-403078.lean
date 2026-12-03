import Mathlib

/-!
# Composition of holomorphic maps and normal bundle

Source: https://mathoverflow.net/questions/403078
Credit: @bufoproover

Let `X`, `Y`, and `Z` be smooth manifolds with composable embeddings
`f : X → Y` and `g : Y → Z`. In the smooth category the normal bundle of
`g ∘ f` is isomorphic over `X` to the direct sum of the normal bundle of `f`
and the pullback along `f` of the normal bundle of `g`. To what extent does
this formula hold holomorphically? In particular, does it hold for the
diagonal `x ↦ (x, x)` and its iterations, such as `id × Δ`?

The holomorphic manifolds are finite-dimensional, Hausdorff, second-countable
complex manifolds without boundary. A normal fiber is the ambient tangent
space modulo the range of the differential of the embedding. The pulled-back
normal fiber at `x` is the normal fiber of `g` at `f x`. The isomorphism must
be complex-linear on fibers and holomorphic over the identity on `X`; it
need not respect any specified maps of the normal sequence. Holomorphicity
is expressed by local holomorphic linear lifts in tangent coordinates, using
the differentials of fixed charts to identify the ambient tangent fibers
with their model spaces. A fiberwise invertible holomorphic bundle map has
holomorphic inverse.

The formula fails in general but holds for every pair of composable
nonempty diagonal iterations. The factors of a power are indexed starting
at zero. An iteration from `a` factors to `b` factors duplicates coordinates
in their original order: a monotone surjection `p : Fin b → Fin a` gives
the map `x ↦ x ∘ p`. Thus a pair of iterations uses `0 < a < b < c` and
the usual product complex structures.
-/

namespace OMA.S_mo_403078

open Manifold Filter TopologicalSpace
open scoped Manifold ContDiff Topology

variable {E F G H₁ H₂ H₃ X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  [TopologicalSpace X] [ChartedSpace H₁ X]
  [TopologicalSpace Y] [ChartedSpace H₂ Y]
  [TopologicalSpace Z] [ChartedSpace H₃ Z]

noncomputable def tangentImage
    (I : ModelWithCorners ℂ E H₁) (J : ModelWithCorners ℂ F H₂)
    (f : X → Y) (x : X) : Submodule ℂ (TangentSpace J (f x)) :=
  (mfderiv I J f x).toLinearMap.range

noncomputable def chartDifferential
    (I : ModelWithCorners ℂ E H₁) (x₀ x : X) :
    TangentSpace I x →L[ℂ] E :=
  mfderiv I (modelWithCornersSelf ℂ E) (fun y : X => extChartAt I x₀ y) x

def HolomorphicNormalSum
    (I : ModelWithCorners ℂ E H₁) (J : ModelWithCorners ℂ F H₂)
    (K : ModelWithCorners ℂ G H₃)
    (f : X → Y) (g : Y → Z) : Prop :=
  ∃ e : ∀ x : X,
      (TangentSpace K (g (f x)) ⧸ tangentImage I K (g ∘ f) x) ≃ₗ[ℂ]
        ((TangentSpace J (f x) ⧸ tangentImage I J f x) ×
          (TangentSpace K (g (f x)) ⧸ tangentImage J K g (f x))),
    ∀ x₀ : X,
      ∃ (A : X → (G →L[ℂ] F)) (B : X → (G →L[ℂ] G)),
        ContMDiffAt I (modelWithCornersSelf ℂ (G →L[ℂ] F)) ω A x₀ ∧
        ContMDiffAt I (modelWithCornersSelf ℂ (G →L[ℂ] G)) ω B x₀ ∧
        (∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace K (g (f x)),
          let D := chartDifferential K (g (f x₀)) (g (f x))
          let C := chartDifferential J (f x₀) (f x)
          e x ((tangentImage I K (g ∘ f) x).mkQ v) =
            ((tangentImage I J f x).mkQ (C.inverse (A x (D v))),
              (tangentImage J K g (f x)).mkQ (D.inverse (B x (D v)))))

theorem main :
    (¬ (∀ (E₁ E₂ E₃ X₁ X₂ X₃ : Type)
      [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
      [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [FiniteDimensional ℂ E₃]
      [TopologicalSpace X₁] [T2Space X₁] [SecondCountableTopology X₁]
      [TopologicalSpace X₂] [T2Space X₂] [SecondCountableTopology X₂]
      [TopologicalSpace X₃] [T2Space X₃] [SecondCountableTopology X₃]
      [ChartedSpace E₁ X₁] [IsManifold (modelWithCornersSelf ℂ E₁) ω X₁]
      [ChartedSpace E₂ X₂] [IsManifold (modelWithCornersSelf ℂ E₂) ω X₂]
      [ChartedSpace E₃ X₃] [IsManifold (modelWithCornersSelf ℂ E₃) ω X₃]
      (f : X₁ → X₂) (g : X₂ → X₃),
      IsSmoothEmbedding (modelWithCornersSelf ℂ E₁) (modelWithCornersSelf ℂ E₂) ω f →
      IsSmoothEmbedding (modelWithCornersSelf ℂ E₂) (modelWithCornersSelf ℂ E₃) ω g →
      HolomorphicNormalSum (modelWithCornersSelf ℂ E₁)
        (modelWithCornersSelf ℂ E₂) (modelWithCornersSelf ℂ E₃) f g)) ∧
    (∀ (V M : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace V M] [IsManifold (modelWithCornersSelf ℂ V) ω M]
      (a b c : ℕ) (p : Fin b → Fin a) (q : Fin c → Fin b),
      0 < a → a < b → b < c →
      Monotone p → Function.Surjective p → Monotone q → Function.Surjective q →
      HolomorphicNormalSum
        (ModelWithCorners.pi (fun _ : Fin a => modelWithCornersSelf ℂ V))
        (ModelWithCorners.pi (fun _ : Fin b => modelWithCornersSelf ℂ V))
        (ModelWithCorners.pi (fun _ : Fin c => modelWithCornersSelf ℂ V))
        (fun (x : Fin a → M) (i : Fin b) => x (p i))
        (fun (x : Fin b → M) (i : Fin c) => x (q i))) := by
  sorry

end OMA.S_mo_403078
