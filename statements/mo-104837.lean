import Mathlib

/-!
# Regarding a proof in Bourbaki's Topological Vector Spaces

Source: https://mathoverflow.net/questions/104837
Credit: @bufoproover

Let K be either ℝ or ℂ, let X be a compact Hausdorff space, and let D be a
dense subset of X. Let A be a nonempty subset of the continuous K-valued
functions on X with the topology of pointwise convergence. Take the closure
of A in the product space K^X, not in the subspace of continuous functions.

(a) For each x in X, the supremum of |f(x)| over f in A is finite.
(b) For every sequence f in A and every sequence x in D, if both iterated
limits of f_m(x_n) exist, they agree. The sequences are indexed by ℕ starting
at zero and may repeat terms. In the first order, the inner limit is taken
over n for every m, and then the outer limit is taken over m. In the second
order, the inner limit is taken over m for every n, and then the outer limit
is taken over n. All inner and outer limits are finite limits in K.
(c) Every function in the product-space closure of A is continuous on X.

The stated implication is that (a) and (b) imply (c). The source asks why
the proof by contradiction treats u(X) as compact for a hypothetical
discontinuous u in the closure, noting that boundedness of the constructed
sequence of values u(x_n) would suffice.
-/

namespace OMA.S_mo_104837

open Filter Topology

def PointwiseClosureClaim (K : Type) [RCLike K] (X : Type*)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] : Prop :=
  ∀ (D : Set X), Dense D →
    ∀ (A : Set (ContinuousMap X K)), A.Nonempty →
      (∀ x : X, BddAbove ((fun f : ContinuousMap X K => ‖f x‖) '' A)) →
      (∀ (f : ℕ → ContinuousMap X K) (x : ℕ → X),
        (∀ m, f m ∈ A) → (∀ n, x n ∈ D) →
        ∀ (r c : ℕ → K) (δ γ : K),
          (∀ m, Tendsto (fun n => f m (x n)) atTop (𝓝 (r m))) →
          Tendsto r atTop (𝓝 δ) →
          (∀ n, Tendsto (fun m => f m (x n)) atTop (𝓝 (c n))) →
          Tendsto c atTop (𝓝 γ) →
          δ = γ) →
      ∀ u ∈ closure ((fun f : ContinuousMap X K => (f : X → K)) '' A),
        Continuous u

def Claim : Prop :=
    ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      PointwiseClosureClaim ℝ X ∧ PointwiseClosureClaim ℂ X


theorem main : Claim := by
  sorry

end OMA.S_mo_104837
