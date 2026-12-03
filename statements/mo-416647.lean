import Mathlib

/-!
# The most pseudorandom subgraph of a dense graph

Source: https://mathoverflow.net/questions/416647
Credit: @bufoproover

A bipartite graph with parts `A` and `B` is `(p, β)`-jumbled if, for every
`A' ⊆ A` and `B' ⊆ B`, including empty subsets, the absolute difference
between the number of edges from `A'` to `B'` and `p * |A'| * |B'|` is at
most `β * sqrt (|A'| * |B'|)`. The starting point is the regularity-lemma
guarantee of a balanced bipartite graph of linear size with error `o(n)`.

The first question is whether a dense graph contains a balanced bipartite
graph on `Ω(n)` vertices with `β = O(n^(1 - ε))` for some `ε > 0`.
If the linear-size guarantee fails, the post asks whether a dense graph
contains a balanced bipartite graph on `m = Ω(n^ε)` vertices that is
`(p, m^(1 - γ))`-jumbled for some `ε > 0` and `γ > 0`.

The argument of `main` selects the question. Its `true` instance states
the affirmative linear-size guarantee; its `false` instance states the
affirmative polynomial-size guarantee. Each instance can be proved or
refuted on its own. In particular, failure of the first guarantee motivates
the fallback but is not a hypothesis of the polynomial-size instance.

The host is a simple graph on `Fin n`, indexed from `0` to `n - 1`.
For each fixed `d > 0`, each guarantee applies to all sufficiently large
`n` and all hosts with at least `d * n^2` edges. The constants, exponents,
and thresholds may depend on `d` and may differ between the guarantees.
The parts are disjoint and have equal cardinality. The size `m` is the
total cardinality of the chosen parts, including isolated vertices.
On the intended regularity-pair reading, all host edges across the parts
are retained and edges within either part are ignored. A crossing edge is
counted once, with its first endpoint in the first part. The real parameter
`p` can vary with the pair but must be at least a positive constant `p₀`
independent of `n` and of the host.
-/

namespace OMA.S_mo_416647

noncomputable def Jumbled {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (p β : ℝ) : Prop := by
  letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  exact ∀ A' ⊆ A, ∀ B' ⊆ B,
    abs (((G.interedges A' B').card : ℝ) -
      p * (A'.card : ℝ) * (B'.card : ℝ)) ≤
        β * Real.sqrt ((A'.card : ℝ) * (B'.card : ℝ))

def HasBalancedJumbledPair {n : ℕ} (G : SimpleGraph (Fin n))
    (m : ℕ) (p₀ β : ℝ) : Prop :=
  ∃ (A B : Finset (Fin n)) (p : ℝ),
    Disjoint A B ∧ A.card = B.card ∧ A.card + B.card = m ∧
      p₀ ≤ p ∧ Jumbled G A B p β

def LinearSizeGuarantee : Prop :=
  ∀ d : ℝ, 0 < d →
    ∃ (c C ε p₀ : ℝ) (N : ℕ),
      0 < c ∧ 0 < C ∧ 0 < ε ∧ 0 < p₀ ∧ 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
        d * (n : ℝ)^2 ≤ (Nat.card ↥(G.edgeSet) : ℝ) →
        ∃ (m : ℕ) (β : ℝ),
          c * (n : ℝ) ≤ (m : ℝ) ∧
          β ≤ C * Real.rpow (n : ℝ) (1 - ε) ∧
          HasBalancedJumbledPair G m p₀ β

def PolynomialSizeGuarantee : Prop :=
  ∀ d : ℝ, 0 < d →
    ∃ (c ε γ p₀ : ℝ) (N : ℕ),
      0 < c ∧ 0 < ε ∧ 0 < γ ∧ 0 < p₀ ∧ 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
        d * (n : ℝ)^2 ≤ (Nat.card ↥(G.edgeSet) : ℝ) →
        ∃ m : ℕ,
          c * Real.rpow (n : ℝ) ε ≤ (m : ℝ) ∧
          HasBalancedJumbledPair G m p₀ (Real.rpow (m : ℝ) (1 - γ))

variable (linear : Bool)

theorem main :
    (match linear with
    | true => LinearSizeGuarantee
    | false => PolynomialSizeGuarantee) := by
  sorry

end OMA.S_mo_416647
