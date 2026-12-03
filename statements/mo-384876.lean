import Mathlib

/-!
# Inducing maps between Martin boundaries

Source: https://mathoverflow.net/questions/384876
Credit: @bufoproover

Given two countable discrete metric spaces X₁ and X₂, each with an irreducible
transient random walk specified by a transition function p₁ or p₂, under what
conditions does a function f : X₁ → X₂ induce a continuous map from the Martin
boundary of X₁ to the Martin boundary of X₂?

On each state space X all subsets are measurable. The n-step probability
pₙ(x,y) is the mass of {y} under the n-th power of the Markov kernel at x.
Thus p₀(x,y) is the Kronecker delta, p₁(x,y) is the one-step probability,
and for n ≥ 2 the recursion sums pₙ₋₁(x,z) p₁(z,y) over all z in X.
The Green function g(x,y) sums pₙ(x,y) over all n ≥ 0. Transience means
g(x,y) < ∞ for every x and y. Irreducibility with respect to counting
measure means that for each x and y there is some n ≥ 0 with pₙ(x,y) > 0.

For an arbitrary reference state o, realize the Martin compactification as
the closure of the image of y under the coordinates g(x,y) / g(o,y) and
the singleton indicators of y = x, indexed by x in X, with the product
topology. The indicators keep the original states isolated. The Martin
boundary is the full complement of the embedded states, not just the
minimal boundary. An induced map is the restriction of a continuous
extension of f to the two compactifications that sends boundary to boundary.

The criterion is that f have finite fibers and be uniformly continuous for
the uniformities pulled back from these product coordinates, equivalently
for metrics compatible with the Martin compactifications. The original
discrete metrics are not used for this uniform continuity condition.
-/

namespace OMA.S_mo_384876

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

abbrev DiscreteKernel (X : Type*) := @Kernel X X ⊤ ⊤

noncomputable def stepProbability {X : Type*} (p : DiscreteKernel X)
    (n : ℕ) (x y : X) : ℝ≥0∞ :=
  (p ^ n) x {y}

noncomputable def green {X : Type*} (p : DiscreteKernel X) (x y : X) : ℝ≥0∞ :=
  ∑' n : ℕ, stepProbability p n x y

noncomputable def martinPoint {X : Type*} (p : DiscreteKernel X) (o y : X) :
    X → ℝ × ℝ := by
  classical
  exact fun x => ((green p x y).toReal / (green p o y).toReal, if y = x then 1 else 0)

abbrev MartinCompactification {X : Type*} (p : DiscreteKernel X) (o : X) :=
  {k : X → ℝ × ℝ // k ∈ closure (Set.range (martinPoint p o))}

noncomputable def martinEmbedding {X : Type*} (p : DiscreteKernel X) (o y : X) :
    MartinCompactification p o :=
  ⟨martinPoint p o y, subset_closure (Set.mem_range_self y)⟩

def martinBoundary {X : Type*} (p : DiscreteKernel X) (o : X) :
    Set (MartinCompactification p o) :=
  (Set.range (martinEmbedding p o))ᶜ

noncomputable def martinUniformSpace {X : Type*} (p : DiscreteKernel X) (o : X) :
    UniformSpace X :=
  UniformSpace.comap (martinPoint p o) inferInstance

theorem main :
    ∀ {X₁ X₂ : Type*}
      [MetricSpace X₁] [DiscreteTopology X₁] [Countable X₁]
      [MetricSpace X₂] [DiscreteTopology X₂] [Countable X₂]
      (p₁ : DiscreteKernel X₁) (p₂ : DiscreteKernel X₂)
      (hp₁ : IsMarkovKernel p₁) (hp₂ : IsMarkovKernel p₂)
      (hi₁ : Kernel.IsIrreducible (@Measure.count X₁ ⊤) p₁)
      (hi₂ : Kernel.IsIrreducible (@Measure.count X₂ ⊤) p₂)
      (ht₁ : ∀ x y, green p₁ x y < ⊤)
      (ht₂ : ∀ x y, green p₂ x y < ⊤)
      (o₁ : X₁) (o₂ : X₂) (f : X₁ → X₂),
      (∃ F : MartinCompactification p₁ o₁ → MartinCompactification p₂ o₂,
        Continuous F ∧
        (∀ x, F (martinEmbedding p₁ o₁ x) = martinEmbedding p₂ o₂ (f x)) ∧
        Set.MapsTo F (martinBoundary p₁ o₁) (martinBoundary p₂ o₂)) ↔
      (letI : UniformSpace X₁ := martinUniformSpace p₁ o₁
       letI : UniformSpace X₂ := martinUniformSpace p₂ o₂
       UniformContinuous f) ∧
      (∀ y : X₂, (f ⁻¹' {y}).Finite) := by
  sorry

end OMA.S_mo_384876
