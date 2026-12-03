import Mathlib

/-!
# Weakly null sequences in projective tensor products

Source: https://mathoverflow.net/questions/439122
Credit: @bufoproover

Let E be a Banach space, and let E∗ denote its continuous dual. Let (uₙ)
be a weakly null sequence in the completed projective tensor product of E
and E∗. Let (xₙ) be a sequence in B(E∗) that is bounded in operator norm.
Suppose that xₙ converges to zero in the strong operator topology on E∗
and that its dual operator xₙ∗ converges to zero in the strong operator
topology on E∗∗. Question 2 asks whether the scalar pairings ⟨uₙ, xₙ⟩
converge to zero. The theorem states the affirmative assertion.

The scalar field may be real or complex, and the sequences are indexed
by the natural numbers starting at zero. Strong operator convergence
means norm convergence at each fixed vector of the operator domain. The
dual operator acts by precomposition, without complex conjugation.

The canonical identification of the continuous dual of the completed
projective tensor product with B(E∗) pairs e ⊗ φ with T by (T φ) e.
Under the canonical isometric embedding into the bidual, the completed
projective tensor product is the norm-closed linear span in B(E∗)∗ of
these elementary evaluation functionals. The pairing in this realization
is evaluation. Testing against every T in B(E∗) therefore tests against
every continuous linear functional on the completed tensor product,
as required for weak nullity.
-/

namespace OMA.S_mo_439122

open Filter Topology

abbrev DualOperators (𝕜 : Type*) (E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :=
  StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E

noncomputable def projectiveTensor (𝕜 : Type*) (E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Submodule 𝕜 (StrongDual 𝕜 (DualOperators 𝕜 E)) :=
  (Submodule.span 𝕜 (Set.range fun p : E × StrongDual 𝕜 E =>
    (ContinuousLinearMap.apply 𝕜 𝕜 p.1).comp
      (ContinuousLinearMap.apply 𝕜 (StrongDual 𝕜 E) p.2))).topologicalClosure

theorem main :
    ∀ (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E]
      [NormedSpace 𝕜 E] [CompleteSpace E]
      (u : ℕ → ↥(projectiveTensor 𝕜 E)) (x : ℕ → DualOperators 𝕜 E),
      (∀ T : DualOperators 𝕜 E,
        Tendsto (fun n => (u n).val T) atTop (𝓝 0)) →
      (∃ C : ℝ, ∀ n : ℕ, ‖x n‖ ≤ C) →
      (∀ φ : StrongDual 𝕜 E, Tendsto (fun n => x n φ) atTop (𝓝 0)) →
      (∀ g : StrongDual 𝕜 (StrongDual 𝕜 E),
        Tendsto (fun n => g.comp (x n)) atTop (𝓝 0)) →
      Tendsto (fun n => (u n).val (x n)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_439122
