import Mathlib

/-!
# Truncation on $H^\infty(\mathbb{D})$ vs $H^\infty(\mathbb{D}^2)$

Source: https://mathoverflow.net/questions/396080
Credit: @bufoproover

Let $\mathbb{D}$ be the open unit disc centered at zero and let
$\mathbb{D}^2 = \mathbb{D} \times \mathbb{D}$ be the open bidisc.
On each domain, $H^\infty$ consists of the bounded complex-valued analytic
functions, with the supremum norm on that domain. On the bidisc, analyticity
is joint in the two complex variables.

All Taylor coefficients are taken at the origin, and all indices start at zero.
For real $x > 0$, the truncation $T_x$ retains precisely the terms $c_n z^n$
with $n \le x$. For real $a,b \ge 1$ and the same $x$, the truncation
$T_{a,b,x}$ retains precisely the terms $c_{n,m} z^n w^m$ with $an+bm \le x$.
Both cutoffs include equality. The coefficients are the corresponding complex
derivatives divided by $n!$ and by $n!m!$, respectively.

Do there exist real $a,b \ge 1$ and $x > 0$ for which
$\|T_{a,b,x}\| > \|T_x\|$? The statement is the affirmative answer.
Each operator norm is the real supremum of the moduli of the truncated
values over analytic inputs of supremum norm at most one and evaluation
points in the corresponding open domain. Inputs are represented by functions
on the ambient complex space, with no conditions outside the domain.
-/

namespace OMA.S_mo_396080

open scoped BigOperators

def disc : Set ℂ := Metric.ball 0 1

def bidisc : Set (ℂ × ℂ) := Set.prod disc disc

noncomputable def discTrunc (x : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (Nat.floor x + 1),
    (iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n

noncomputable def bidiscTrunc (a b x : ℝ) (f : ℂ × ℂ → ℂ)
    (p : ℂ × ℂ) : ℂ := by
  classical
  let indices := Finset.range (Nat.floor x + 1)
  exact ∑ nm ∈ (indices.product indices).filter
    (fun nm => a * (nm.1 : ℝ) + b * (nm.2 : ℝ) ≤ x),
      (iteratedDeriv nm.1
        (fun z : ℂ => iteratedDeriv nm.2 (fun w : ℂ => f (z, w)) 0) 0 /
        ((nm.1.factorial : ℂ) * (nm.2.factorial : ℂ))) * p.1 ^ nm.1 * p.2 ^ nm.2

noncomputable def truncationNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Set E) (T : (E → ℂ) → E → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ f : E → ℂ,
    AnalyticOnNhd ℂ f s ∧ (∀ p ∈ s, ‖f p‖ ≤ 1) ∧
      ∃ p ∈ s, r = ‖T f p‖}

theorem main :
    ∃ a b x : ℝ, 1 ≤ a ∧ 1 ≤ b ∧ 0 < x ∧
      truncationNorm bidisc (bidiscTrunc a b x) >
        truncationNorm disc (discTrunc x) := by
  sorry

end OMA.S_mo_396080
