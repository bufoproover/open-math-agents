import Mathlib

/-!
# Order statistic of Markov chain sample path and related probabilities

Source: https://mathoverflow.net/questions/228385
Credit: @bufoproover

Consider a sample path X(1), …, X(N) of a discrete-time, time-homogeneous Markov
chain with ordered states 1, …, m, transition matrix P, and initial occupation
vector p₀. Take p₀ to be the law of X(1), and P(a,b) to be the probability of
moving from a to b in one step. No irreducibility or aperiodicity is required.
The order statistic X_(j) is the j-th entry of the nondecreasing rearrangement
of the path, with repeated observations retained.

1. For each state i and each rank j, compute Pr(X_(j) = i).
2. For each observation time t and each rank j, compute Pr(X(t) = X_(j)).
   The sum over states can use joint probabilities directly, so no conditional
   probability given a zero-mass event is needed.

State labels range from 1 to m, while times and ranks range from 1 to N.
In particular, j is interpreted as a path rank, despite the state-space bound
printed for it in Problem 1. In Lean, N = n + 1, and each `Fin` index represents
its value plus one. The weights defining the path law are the initial mass
times the product of the n successive transition probabilities.

An exact finite coefficient formula in terms of the given data counts as a
solution. For a fixed i, let D mark states below i by u, states equal to i by v,
and states above i by 1. For Problem 1, use the polynomial
p₀ D (P D)^(N − 1) 1, with the final 1 denoting the all-ones column. Sum the
coefficients of u^a v^b with a < j ≤ a + b. For Problem 2, insert the diagonal
projector onto i after the factor marking observation t, take the same
coefficient sum, and then sum over i.
-/

namespace OMA.S_mo_228385

open scoped BigOperators Matrix

def orderStatistic {m n : ℕ} (x : Fin (n + 1) → Fin m)
    (j : Fin (n + 1)) : Fin m :=
  ((List.ofFn x).mergeSort (fun a b => decide (a ≤ b))).getD j.val (x j)

noncomputable def pathProbability {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (p₀ : Fin m → ℝ) (event : (Fin (n + 1) → Fin m) → Prop) : ℝ := by
  classical
  exact ∑ x : Fin (n + 1) → Fin m,
    if event x then p₀ (x 0) * (∏ k : Fin n, P (x k.castSucc) (x k.succ)) else 0

abbrev CountPoly := MvPolynomial (Fin 2) ℝ

noncomputable def countMarker {m : ℕ} (i : Fin m) :
    Matrix (Fin m) (Fin m) CountPoly :=
  Matrix.diagonal fun k =>
    if k < i then MvPolynomial.X 0
    else if k = i then MvPolynomial.X 1 else 1

noncomputable def stateProjector {m : ℕ} (i : Fin m) :
    Matrix (Fin m) (Fin m) CountPoly :=
  Matrix.diagonal fun k => if k = i then 1 else 0

noncomputable def rankMass {n : ℕ} (j : Fin (n + 1)) (f : CountPoly) : ℝ :=
  ∑ a ∈ Finset.range (n + 2), ∑ b ∈ Finset.range (n + 2),
    if a < j.val + 1 ∧ j.val + 1 ≤ a + b then
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) f
    else 0

theorem main :
    ∀ (m n : ℕ) (p₀ : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ),
      p₀ ∈ stdSimplex ℝ (Fin m) →
      P ∈ Matrix.rowStochastic ℝ (Fin m) →
      let q : Fin m → CountPoly := fun i => MvPolynomial.C (p₀ i)
      let Q : Matrix (Fin m) (Fin m) CountPoly :=
        Matrix.of fun a b => MvPolynomial.C (P a b)
      ∀ j : Fin (n + 1),
        (∀ i : Fin m,
          let D := countMarker i
          pathProbability P p₀ (fun x => orderStatistic x j = i) =
            rankMass j ((q ᵥ* (D * (Q * D) ^ n)) ⬝ᵥ 1)) ∧
        (∀ t : Fin (n + 1),
          pathProbability P p₀ (fun x => x t = orderStatistic x j) =
            ∑ i : Fin m,
              let D := countMarker i
              let A := Q * D
              rankMass j
                ((q ᵥ* (D * A ^ t.val * stateProjector i * A ^ (n - t.val))) ⬝ᵥ 1)) := by
  sorry

end OMA.S_mo_228385
