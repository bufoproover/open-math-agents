import Mathlib

/-!
# If $\frac{\partial f}{\partial t}(x,t)$ exists a.e and $\frac{\partial^2 f}{\partial t \,\partial x }$ is continuous, can we improve a.e existence?

Source: https://mathoverflow.net/questions/447313
Credit: @bufoproover

Let $f(t,x)$ be real-valued on the closed square $[0,1]^2$. For each fixed
$t \in [0,1]$, assume that $x \mapsto f(t,x)$ is $C^\infty$ on $[0,1]$.
For each fixed $x \in [0,1]$ and each positive integer $n$, assume that
$t \mapsto \partial_x^n f(t,x)$ is absolutely continuous on $[0,1]$.
This does not assume absolute continuity in time of $f$ itself.

Assume that $\partial_t\partial_x f$, obtained by differentiating first in
$x$ and then in $t$, has a continuous representative on the whole square.
Assume also that
$\partial_t f(t,x) = -\partial_x^2 f(t,x) + 3 f(x,t)\partial_x f(t,x)$
holds almost everywhere on the square. The spatial Laplacian is the
second spatial derivative, and $f(x,t)$ uses the arguments in reversed
order.

All almost-everywhere assertions use product Lebesgue measure restricted
to the square. A continuous representative must agree almost everywhere
with the actual derivative, which must exist there. Derivatives at
endpoints are taken within the interval. Smoothness is taken on the
specified closed interval or square, with no conditions on ambient
values outside the domain.

The source asks two questions: must $\partial_t f$ have a continuous
representative on the whole square, and can one further iterate the
regularity improvement to conclude that $(t,x) \mapsto f(x,t)$ is
jointly $C^\infty$ on the square? The two affirmative claims are named
separately. The theorem states the first claim and the negation of the
second: a function that is one at time $1/2$ and zero at all other times,
independently of $x$, satisfies the hypotheses but is not jointly continuous.
-/

namespace OMA.S_mo_447313

open MeasureTheory unitInterval
open scoped ContDiff

abbrev unitSquare : Set (ℝ × ℝ) := Set.prod I I

noncomputable def squareMeasure : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict unitSquare

def Hypotheses (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, ContDiffOn ℝ ∞ (f t) I) ∧
  (∀ (n : ℕ), 0 < n → ∀ x ∈ I,
    AbsolutelyContinuousOnInterval
      (fun t => iteratedDerivWithin n (f t) I x) 0 1) ∧
  (∃ g : ℝ × ℝ → ℝ, ContinuousOn g unitSquare ∧
    (∀ᵐ p ∂squareMeasure,
      HasDerivWithinAt
        (fun t => iteratedDerivWithin 1 (f t) I p.2) (g p) I p.1)) ∧
  (∀ᵐ p ∂squareMeasure,
    HasDerivWithinAt (fun t => f t p.2)
      (-(iteratedDerivWithin 2 (f p.1) I p.2) +
        3 * f p.2 p.1 * iteratedDerivWithin 1 (f p.1) I p.2) I p.1)

def continuousRepresentativeClaim : Prop :=
  ∀ (f : ℝ → ℝ → ℝ), Hypotheses f →
    ∃ h : ℝ × ℝ → ℝ, ContinuousOn h unitSquare ∧
      (∀ᵐ p ∂squareMeasure,
        HasDerivWithinAt (fun t => f t p.2) (h p) I p.1)

def jointSmoothnessClaim : Prop :=
  ∀ (f : ℝ → ℝ → ℝ), Hypotheses f →
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.2 p.1) unitSquare

theorem main : continuousRepresentativeClaim ∧ ¬ jointSmoothnessClaim := by
  sorry

end OMA.S_mo_447313
