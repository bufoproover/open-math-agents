import Mathlib

/-!
# Uniform versus non-uniform group stability

Source: https://mathoverflow.net/questions/325574
Credit: @bufoproover

Let Γ be a group and let Gₙ, for n = 1, 2, …, be groups with metrics dₙ
invariant under both left and right multiplication. An asymptotic
homomorphism is a sequence of maps φₙ : Γ → Gₙ whose multiplicative
defect dₙ(φₙ(xy), φₙ(x)φₙ(y)) tends to zero for each fixed x and y.
Pointwise stability asks for homomorphisms ψₙ : Γ → Gₙ with
dₙ(ψₙ(x), φₙ(x)) tending to zero for each fixed x.

In uniform stability, the defect must tend to zero uniformly over all
x and y, and the approximation by the homomorphisms ψₙ must tend to
zero uniformly over all x. In each case this means that for every
ε > 0 there is a single positive integer K such that the corresponding
distance is less than ε for all n ≥ K and all the indicated inputs.
The metrics need not be bounded.

Let P be the full direct product of the Gₙ and let N be the normal
subgroup of sequences g for which dₙ(gₙ, 1) tends to zero in the
ordinary sense. The definition below uses normal closure, which leaves
this set unchanged by bi-invariance. Write q : P → P/N for the
quotient map, interpreted as a map of ordinary groups.

The question is whether uniform stability has a quotient-lifting
characterization analogous to the one for pointwise stability. The
direct analogue stated here uses the full group of positive-integer
sequences in Γ, with pointwise multiplication. It says that Γ is
uniformly stable with respect to the given family exactly when every
homomorphism f from that sequence group to P/N admits a homomorphism
L from the same sequence group to P with q ∘ L = f. Neither f nor L
is required to be given by coordinatewise maps.
-/

namespace OMA.S_mo_325574

variable (G : PNat → Type*) [∀ n, Group (G n)] [∀ n, MetricSpace (G n)]

abbrev vanishingSubgroup : Subgroup (∀ n : PNat, G n) :=
  Subgroup.normalClosure
    {g | ∀ ε : ℝ, 0 < ε → ∃ K : PNat, ∀ n ≥ K, dist (g n) 1 < ε}

def UniformlyStable (Γ : Type*) [Group Γ] : Prop :=
  ∀ φ : ∀ n : PNat, Γ → G n,
    (∀ ε : ℝ, 0 < ε → ∃ K : PNat, ∀ n ≥ K, ∀ x y : Γ,
      dist (φ n (x * y)) (φ n x * φ n y) < ε) →
    ∃ ψ : ∀ n : PNat, Γ →* G n,
      ∀ ε : ℝ, 0 < ε → ∃ K : PNat, ∀ n ≥ K, ∀ x : Γ,
        dist (ψ n x) (φ n x) < ε

theorem main :
    ∀ (Γ : Type*) [Group Γ] (G : PNat → Type*)
      [∀ n, Group (G n)] [∀ n, MetricSpace (G n)],
      (∀ (n : PNat) (a : G n), Isometry (fun x : G n => a * x)) →
      (∀ (n : PNat) (a : G n), Isometry (fun x : G n => x * a)) →
      let q := QuotientGroup.mk' (vanishingSubgroup G)
      UniformlyStable G Γ ↔
        ∀ f : (PNat → Γ) →* ((∀ n : PNat, G n) ⧸ vanishingSubgroup G),
          ∃ L : (PNat → Γ) →* (∀ n : PNat, G n), q.comp L = f := by
  sorry

end OMA.S_mo_325574
