import Mathlib

/-!
# Construct Lyapunov-Foster function given invariant distribution

Source: https://mathoverflow.net/questions/272622
Credit: @bufoproover

Consider an irreducible, aperiodic, discrete-time Markov chain on a countable
state space with a known invariant distribution π. The chain is positive
recurrent, and π is its unique invariant distribution and its limiting
distribution from any initial law. Suppose the chain is also geometrically
ergodic. Can a Lyapunov-Foster function be chosen from π alone, perhaps as
a decreasing function of the stationary mass of each state? Detailed balance
may be assumed. The motivation is to use a Lyapunov-Foster function for the
unperturbed chain to study the stability of a perturbation.

The distribution-only question is formalized in the negative: there is a
countable state space and a probability mass function π positive at every
state such that every finite real-valued candidate V ≥ 1 fails for some
irreducible, aperiodic, geometrically ergodic kernel that leaves π invariant
and satisfies detailed balance with respect to π. The same π is fixed before
V is chosen, but the kernel may depend on V.

Every subset of the state space is measurable. Time is indexed by the
natural numbers, with P^0 the identity kernel. Irreducibility means that
every state is reachable from every starting state with positive probability;
aperiodicity means that the positive return times at each state have greatest
common divisor one. Geometric ergodicity means that one rate 0 < ρ < 1 works
for every starting state x, with a finite constant M(x) > 0 such that the
total variation distance from π is at most M(x)ρ^n for every n ≥ 0. We use
the full total variation norm, which for probability measures is twice the
supremum of the absolute difference of their probabilities over all
measurable sets.

A set C is small if there are an integer m ≥ 1, a constant 0 < ε ≤ 1, and
a probability measure ν such that P^m(x, ·) dominates ε ν for every x in C.
A candidate V is a Lyapunov-Foster function if for some such C and finite
constants 0 < λ < 1 and b ≥ 0, the one-step expectation PV(x) is at most
λ V(x) + b 1_C(x) at every state x. The expectation is taken in the extended
nonnegative reals, so an infinite expectation cannot satisfy this bound.
-/

namespace OMA.S_mo_272622

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S]

def Aperiodic (P : Kernel S S) : Prop :=
  ∀ (x : S) (d : ℕ),
    (∀ n : ℕ, 0 < n → 0 < (P ^ n) x ({x} : Set S) → d ∣ n) → d = 1

def GeometricallyErgodic (P : Kernel S S) (μ : Measure S) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ x : S, ∃ M : ℝ, 0 < M ∧
      ∀ (n : ℕ) (A : Set S), MeasurableSet A →
        2 * abs (((P ^ n) x A).toReal - (μ A).toReal) ≤ M * ρ ^ n

def SmallSet (P : Kernel S S) (C : Set S) : Prop :=
  ∃ (m : ℕ) (ε : ENNReal) (ν : Measure S),
    0 < m ∧ 0 < ε ∧ ε ≤ 1 ∧ IsProbabilityMeasure ν ∧
      ∀ x ∈ C, ε • ν ≤ (P ^ m) x

def GeometricDrift (P : Kernel S S) (V : S → ℝ) : Prop :=
  ∃ (C : Set S) (a b : ℝ),
    SmallSet P C ∧ 0 < a ∧ a < 1 ∧ 0 ≤ b ∧
      ∀ x : S, lintegral (P x) (fun y => ENNReal.ofReal (V y)) ≤
        ENNReal.ofReal (a * V x + C.indicator (fun _ => b) x)

theorem main :
    ∃ (X : Type) (π : PMF X),
      letI : MeasurableSpace X := ⊤
      Countable X ∧ π.support = Set.univ ∧
        ∀ V : X → ℝ, (∀ x, 1 ≤ V x) →
          ∃ P : Kernel X X,
            IsMarkovKernel P ∧
            Kernel.IsIrreducible π.toMeasure P ∧
            Aperiodic P ∧
            P.Invariant π.toMeasure ∧
            P.IsReversible π.toMeasure ∧
            GeometricallyErgodic P π.toMeasure ∧
            ¬ GeometricDrift P V := by
  sorry

end OMA.S_mo_272622
