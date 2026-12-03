import Mathlib

/-!
# Is any operator from $l_{p}$ to a quotient of $l_{r}$($1\leq r<p<\infty$) compact?

Source: https://mathoverflow.net/questions/218553
Credit: @bufoproover

For finite real exponents $1 \le r < p < \infty$, must every operator from
$\ell_p$ to a quotient of $\ell_r$ be compact?

Here $\ell_s$ is the space of real sequences indexed by $0,1,2,\ldots$ with
summable $s$-th powers of their absolute values, equipped with the usual
$\ell_s$ norm. A quotient is taken by a closed linear subspace and carries
the quotient norm. An operator is a bounded linear map, and it is compact
if the image of the closed unit ball has compact closure in the quotient.
The theorem states the negative answer to the universal question, retaining
the full range of exponents, including $r = 1$.
-/

namespace OMA.S_mo_218553

theorem main :
    ¬ (∀ (r p : ENNReal) (hr : 1 ≤ r) (hrp : r < p) (_hp : p < ⊤),
        letI : Fact (1 ≤ r) := ⟨hr⟩
        letI : Fact (1 ≤ p) := ⟨le_trans hr (le_of_lt hrp)⟩
        ∀ (S : Submodule ℝ (lp (fun _ : ℕ => ℝ) r)),
          IsClosed (S : Set (lp (fun _ : ℕ => ℝ) r)) →
          ∀ (T : lp (fun _ : ℕ => ℝ) p →L[ℝ] (lp (fun _ : ℕ => ℝ) r ⧸ S)),
            IsCompactOperator ⇑T) := by
  sorry

end OMA.S_mo_218553
