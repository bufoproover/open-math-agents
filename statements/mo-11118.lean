import Mathlib

/-!
# How to estimate the growth of the probability that $G(n, M)$ contains a $k$-clique

Source: https://mathoverflow.net/questions/11118
Credit: @bufoproover

Fix an integer $k \ge 3$. Let $t_k(M)$ be the probability that $G(n,M)$
contains a $k$-clique. The graph $G(n,M)$ is chosen uniformly from the
simple undirected graphs on the labeled vertices $0,\ldots,n-1$ with
exactly $M$ edges. A $k$-clique is a set of $k$ distinct pairwise adjacent
vertices. Each graph is counted once, regardless of how many cliques it has.

The question asks how $t_k(M)$ grows with $M$. For very small $M$ the
consecutive probabilities are both zero, and for sufficiently large
feasible $M$ they are both one by Turán’s theorem. Fix a real constant
$1<c<2$ and consider all integer edge counts
$k(k+1)/2 \le M \le n^c$, with both endpoints included. The upper
cutoff uses real exponentiation, and the lower endpoint is an integer.

Is there a real polynomial $p$, positive for all sufficiently large $n$,
such that for every sufficiently large $n$ and every $M$ in this interval,
either $t_k(M+1)-t_k(M) \ge 1/p(n)$ or
$t_k(M+1)/t_k(M) \ge 1+1/p(n)$? The polynomial and the threshold for $n$
may depend on $k$ and $c$, but not on $M$. The threshold may be taken large
enough that $n \ge k$ and both edge counts are feasible throughout the
interval, so $t_k(M)$ is positive there. The theorem states the affirmative
assertion asked about.
-/

namespace OMA.S_mo_11118

noncomputable def cliqueProbability (k n M : ℕ) : ℝ := by
  classical
  let samples := Finset.powersetCard M (⊤ : SimpleGraph (Fin n)).edgeFinset
  let favorable := samples.filter (fun E =>
    ∃ s : Finset (Fin n), (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsNClique k s)
  exact (favorable.card : ℝ) / (samples.card : ℝ)

def Claim : Prop :=
    ∀ (k : ℕ) (c : ℝ), 3 ≤ k → 1 < c → c < 2 →
      ∃ (p : Polynomial ℝ) (N : ℕ), k ≤ N ∧
        ∀ n : ℕ, N ≤ n → 0 < p.eval (n : ℝ) ∧
          ∀ M : ℕ, k * (k + 1) / 2 ≤ M → (M : ℝ) ≤ Real.rpow (n : ℝ) c →
            (1 / p.eval (n : ℝ) ≤ cliqueProbability k n (M + 1) - cliqueProbability k n M) ∨
            (1 + 1 / p.eval (n : ℝ) ≤ cliqueProbability k n (M + 1) / cliqueProbability k n M)


theorem main : Claim := by
  sorry

end OMA.S_mo_11118
