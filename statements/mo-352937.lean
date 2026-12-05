import Mathlib

/-!
# Is a $G$-bundle over $\mathbb{R}$ a $G$-fibre bundle?

Source: https://mathoverflow.net/questions/352937
Credit: @bufoproover

Let $G$ be a Lie group acting smoothly and nontransitively on a connected
manifold $M$, and let $f : M \to \mathbb{R}$ be smooth and $G$-invariant.
Manifolds are finite-dimensional, real, Hausdorff, second-countable, and
without boundary. Neither $G$ nor $M$ is assumed compact.

Suppose that for every pair of open intervals $I,J \subseteq \mathbb{R}$,
the restrictions of $f$ over $I$ and $J$ are isomorphic. An open interval
means a nonempty open order-convex set, including unbounded intervals and
the whole line. The intervals and their preimages have the inherited open
submanifold structures. Taking isomorphic in the smooth sense, there are
diffeomorphisms $\Phi_{I,J} : f^{-1}(I) \to f^{-1}(J)$ and
$\phi_{I,J} : I \to J$ with $\Phi_{I,J}$ equivariant and
$f \circ \Phi_{I,J} = \phi_{I,J} \circ f$ on $f^{-1}(I)$.
The displayed smooth maps in the source are thus required to have smooth
inverses; no compatibility between choices for different pairs is required.

Is $M \xrightarrow{f} \mathbb{R}$ isomorphic over $\mathbb{R}$ to the trivial
$G$-bundle $\mathbb{R} \times f^{-1}(0)$? The affirmative statement asks for
an equivariant diffeomorphism whose first coordinate is $f$. The product
action fixes the real coordinate and restricts the given action to the zero
fibre. The zero fibre has the subspace topology; its embedded smooth
manifold structure is part of the conclusion, not a hypothesis.
The alternative equation in the source, $f \circ \Phi = 1_{\mathbb{R}}$
for $\Phi : M \to f^{-1}(0)$, is not a well-typed section equation:
the composite has domain $M$ and is identically zero. It is not a separate
clause of the statement.
-/

namespace OMA.S_mo_352937

open Manifold
open scoped Manifold ContDiff

abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem main : ∀ {G : Type*} {M : Type*} {m n : ℕ}
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (Eucl m) G] [LieGroup 𝓘(ℝ, Eucl m) ∞ G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Eucl n) M] [IsManifold 𝓘(ℝ, Eucl n) ∞ M]
    [ConnectedSpace M] [MulAction G M]
    [ContMDiffSMul 𝓘(ℝ, Eucl m) 𝓘(ℝ, Eucl n) ∞ G M]
    (_hNontransitive : ¬ MulAction.IsPretransitive G M)
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ, ℝ) ∞ f)
    (hInvariant : ∀ (g : G) (x : M), f (g • x) = f x)
    (_hIntervals :
      ∀ (I J : TopologicalSpace.Opens ℝ),
        (I : Set ℝ).Nonempty → (I : Set ℝ).OrdConnected →
        (J : Set ℝ).Nonempty → (J : Set ℝ).OrdConnected →
        let U : TopologicalSpace.Opens M :=
          ⟨f ⁻¹' (I : Set ℝ), I.is_open'.preimage hf.continuous⟩
        let V : TopologicalSpace.Opens M :=
          ⟨f ⁻¹' (J : Set ℝ), J.is_open'.preimage hf.continuous⟩
        ∃ (Φ : Diffeomorph 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl n) ↥U ↥V ∞)
          (φ : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ↥I ↥J ∞),
          (∀ (g : G) (x : ↥U),
            (Φ ⟨g • x.val, by
              change f (g • x.val) ∈ (I : Set ℝ)
              rw [hInvariant g x.val]
              exact x.property⟩).val = g • (Φ x).val) ∧
          (∀ x : ↥U, f (Φ x).val = (φ ⟨f x.val, x.property⟩).val)),
    let Z : Set M := {x | f x = 0}
    ∃ (d : ℕ) (charts : ChartedSpace (Eucl d) ↥Z),
      letI := charts
      ∃ hZ : IsManifold 𝓘(ℝ, Eucl d) ∞ ↥Z,
        letI := hZ
        IsSmoothEmbedding 𝓘(ℝ, Eucl d) 𝓘(ℝ, Eucl n) ∞
          (fun z : ↥Z => z.val) ∧
        ∃ e : Diffeomorph 𝓘(ℝ, Eucl n) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Eucl d))
            M (ℝ × ↥Z) ∞,
          (∀ x : M, (e x).1 = f x) ∧
          (∀ (g : G) (x : M), (e (g • x)).2.val = g • (e x).2.val) := by
  sorry

end OMA.S_mo_352937
