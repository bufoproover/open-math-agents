import Mathlib

/-!
# Deleting weak homeomorphism in a Hilbert space

Source: https://mathoverflow.net/questions/133843
Credit: @bufoproover

In the norm topology, an infinite-dimensional Hilbert space `H` is
homeomorphic to `H` with its zero vector removed. Does every such `H`
also admit a bijection to its punctured space that is continuous in both
directions for the weak topologies?

Here `H` is a complete inner product space over the real or complex
numbers, with no separability assumption. Infinite-dimensional means
not finite-dimensional over the scalar field. The weak topology is the
coarsest topology making all norm-continuous linear functionals
continuous, and the punctured space carries its induced subspace
topology. The statement below is the affirmative form of the question.
-/

namespace OMA.S_mo_133843

def Claim : Prop :=
    ∀ (𝕜 : Type) [RCLike 𝕜] (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace 𝕜 H] [CompleteSpace H],
      ¬ FiniteDimensional 𝕜 H →
        Nonempty (Homeomorph (WeakSpace 𝕜 H)
          {x : WeakSpace 𝕜 H // x ≠ toWeakSpace 𝕜 H (0 : H)})


theorem main : Claim := by
  sorry

end OMA.S_mo_133843
