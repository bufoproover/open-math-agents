import Mathlib

/-!
# Ekeland's standardness-property inheritable?

Source: https://mathoverflow.net/questions/389110
Credit: @bufoproover

Let `F` be a Fréchet space over the real or complex numbers: a complete
metrizable locally convex topological vector space, with completeness taken
for the additive uniformity. Its grading is a specified nondecreasing family
of seminorms `p k` that generates its topology.

The graded space is standard if for every `x ∈ F` there is a sequence
`xₙ → x` in `F`, a positive real constant `C` depending on `x`, and a
positive real number `c n` for each `n`, such that for all `k` and `n`,
`p k (xₙ n) ≤ C * p k x` and `p k (xₙ n) ≤ (c n)^k`. The numbers `c n`
may depend on `x` and `n` but not on `k`. Both indices start at zero, so
the right-hand side of the second inequality is `1` when `k = 0`.

If `F` is standard and `F₀` is a closed linear subspace of `F`, must `F₀`
also be standard? The subspace has its induced topology and the restrictions
of the specified seminorms, and its approximating sequences must lie in `F₀`.
The statement gives the negative answer.
-/

namespace OMA.S_mo_389110

open Filter Topology

def IsStandard {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] (p : SeminormFamily 𝕜 F ℕ) : Prop :=
  ∀ x : F, ∃ (xₙ : ℕ → F) (C : ℝ) (c : ℕ → ℝ),
    Tendsto xₙ atTop (𝓝 x) ∧ 0 < C ∧ (∀ n, 0 < c n) ∧
      ∀ k n : ℕ, p k (xₙ n) ≤ C * p k x ∧ p k (xₙ n) ≤ (c n) ^ k

theorem main :
    ¬ (∀ (𝕜 F : Type*) [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
        [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
        [TopologicalSpace.MetrizableSpace F] [ContinuousSMul 𝕜 F]
        (p : SeminormFamily 𝕜 F ℕ),
      Monotone p → WithSeminorms p → IsStandard p →
        ∀ F₀ : ClosedSubmodule 𝕜 F,
          IsStandard (fun k => (p k).comp F₀.toSubmodule.subtype)) := by
  sorry

end OMA.S_mo_389110
