import Mathlib

/-!
# Global decomposition of reductive spaces

Source: https://mathoverflow.net/questions/215549
Credit: @bufoproover

Does there exist a compact reductive homogeneous space `M = G/H`, with Lie
algebra decomposition `𝔤 = 𝔪 ⊕ 𝔥`, whose canonical connection has nonzero
curvature and for which the local diffeomorphism `(exp X, h) ↦ (exp X) h`
is global? The source offers the condition that `exp 𝔪` is not a subgroup
of `G` as an equivalent replacement for the curvature condition. The
statement uses that replacement. The source also notes that any example
must be non-symmetric and an H-space.

Here `G` is a finite-dimensional real Lie group without boundary, `H` is a
closed embedded Lie subgroup, and `G/H` consists of left cosets `gH` with
the quotient topology and the smooth structure for which the projection
is a submersion. Compactness is required of `G/H`, not of `G`. The
complement `𝔪` is invariant under the differential at the identity of
conjugation by every `h ∈ H`. The Lie exponential of `X` is the value at
time `1` of the smooth one-parameter subgroup with velocity `X` at time `0`.
The domain of the global diffeomorphism is the entire embedded image
`exp 𝔪` times `H`, not `𝔪` times `H`; two vectors with the same exponential
give the same point of the image. The target is all of `G`.
-/

namespace OMA.S_mo_215549

open Manifold
open scoped Manifold

def IsLieExponential {G : Type*} [Group G] [TopologicalSpace G]
    {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
    (e : GroupLieAlgebra (𝓡 n) G → G) : Prop :=
  ∀ X, ∃ γ : Multiplicative ℝ →* G,
    let c : ℝ → G := fun t => γ (Multiplicative.ofAdd t)
    ContMDiff (modelWithCornersSelf ℝ ℝ) (𝓡 n) (↑(⊤ : ℕ∞)) c ∧
      ((mfderiv (modelWithCornersSelf ℝ ℝ) (𝓡 n) c 0) (1 : ℝ) :
        EuclideanSpace ℝ (Fin n)) = (X : EuclideanSpace ℝ (Fin n)) ∧
      e X = c 1

theorem main :
    ∃ (G : Type) (grp : Group G) (top : TopologicalSpace G),
      letI := grp
      letI := top
      ∃ (n : ℕ) (chartsG : ChartedSpace (EuclideanSpace ℝ (Fin n)) G),
        letI := chartsG
        T2Space G ∧ SecondCountableTopology G ∧
        LieGroup (𝓡 n) (↑(⊤ : ℕ∞)) G ∧
        ∃ (H : Subgroup G) (k : ℕ)
          (chartsH : ChartedSpace (EuclideanSpace ℝ (Fin k)) ↥H),
          letI := chartsH
          IsClosed (H : Set G) ∧
          LieGroup (𝓡 k) (↑(⊤ : ℕ∞)) ↥H ∧
          IsSmoothEmbedding (𝓡 k) (𝓡 n) (↑(⊤ : ℕ∞)) (fun h : ↥H => (h : G)) ∧
          CompactSpace (G ⧸ H) ∧
          (∃ (q : ℕ) (chartsQ : ChartedSpace (EuclideanSpace ℝ (Fin q)) (G ⧸ H)),
            letI := chartsQ
            IsManifold (𝓡 q) (↑(⊤ : ℕ∞)) (G ⧸ H) ∧
              IsSubmersion (𝓡 n) (𝓡 q) (↑(⊤ : ℕ∞)) (fun g : G => (g : G ⧸ H))) ∧
          ∃ (m : Submodule ℝ (GroupLieAlgebra (𝓡 n) G))
            (e : GroupLieAlgebra (𝓡 n) G → G),
            let hAlg : Submodule ℝ (GroupLieAlgebra (𝓡 n) G) :=
              (mfderiv (𝓡 k) (𝓡 n) (fun h : ↥H => (h : G)) (1 : ↥H)).toLinearMap.range
            let S : Set G := Set.range (fun X : ↥m => e X)
            IsCompl m hAlg ∧
            (∀ (h : ↥H) (X : GroupLieAlgebra (𝓡 n) G), X ∈ m →
              let A : GroupLieAlgebra (𝓡 n) G →L[ℝ] GroupLieAlgebra (𝓡 n) G :=
                mfderiv (𝓡 n) (𝓡 n) (fun g : G => (h : G) * g * (h : G)⁻¹) (1 : G)
              A X ∈ m) ∧
            IsLieExponential e ∧
            (¬ ∃ K : Subgroup G, (K : Set G) = S) ∧
            ∃ (s : ℕ) (chartsS : ChartedSpace (EuclideanSpace ℝ (Fin s)) ↥S),
              letI := chartsS
              IsManifold (𝓡 s) (↑(⊤ : ℕ∞)) ↥S ∧
              IsSmoothEmbedding (𝓡 s) (𝓡 n) (↑(⊤ : ℕ∞)) (fun a : ↥S => (a : G)) ∧
              ∃ F : Diffeomorph ((𝓡 s).prod (𝓡 k)) (𝓡 n) (↥S × ↥H) G (↑(⊤ : ℕ∞)),
                ∀ p : ↥S × ↥H, F p = (p.1 : G) * (p.2 : G) := by
  sorry

end OMA.S_mo_215549
