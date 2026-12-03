import Mathlib

/-!
# Weaker version of the Borel lemma for vector-valued functions

Source: https://mathoverflow.net/questions/379467
Credit: @bufoproover

Borel's lemma for Fréchet spaces gives property (i): for every sequence
`v : ℕ → V`, there is a smooth function `f : ℝ → V` whose `j`th derivative
at zero is `v j` for every `j`. This property can fail for general locally
convex spaces.

Property (ii) asks instead that for every such sequence there be a single
function `f : ℝ → V` such that, for every `N : ℕ`,
`f(t) = ∑_{j=0}^N (t^j / j!) • v j + o(|t^N|)` as `t` tends to zero.
The sum includes both endpoints, and `ℕ` includes zero. The little-o
condition means that the remainder, scaled by `|t^N|⁻¹`, tends to zero in
`V` along the punctured neighborhood of zero. It imposes no separate
condition on the value of the witness at zero.

Here `V` is a Hausdorff locally convex real topological vector space, with
no completeness or metrizability assumption. In (i), smoothness means
that the successive derivatives exist at every real point as limits of
vector-valued difference quotients. The zeroth derivative is `f` itself.

Can (ii) hold for a space for which (i) fails? The negative answer is that
(ii) implies (i).
-/

namespace OMA.S_mo_379467

open Filter
open scoped BigOperators Topology

def SmoothBorelProperty (V : Type*) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] : Prop :=
  ∀ v : ℕ → V, ∃ (f : ℝ → V) (D : ℕ → ℝ → V),
    D 0 = f ∧
      (∀ (j : ℕ) (x : ℝ),
        Tendsto (slope (D j) x) (𝓝[≠] x) (𝓝 (D (j + 1) x))) ∧
      (∀ j : ℕ, D j 0 = v j)

def PeanoBorelProperty (V : Type*) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] : Prop :=
  ∀ v : ℕ → V, ∃ f : ℝ → V, ∀ N : ℕ,
    Asymptotics.IsLittleOTVS ℝ (𝓝[≠] (0 : ℝ))
      (fun t : ℝ =>
        f t - ∑ j ∈ Finset.range (N + 1), (t ^ j / (Nat.factorial j : ℝ)) • v j)
      (fun t : ℝ => |t ^ N|)

theorem main :
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
      [T2Space V], PeanoBorelProperty V → SmoothBorelProperty V := by
  sorry

end OMA.S_mo_379467
