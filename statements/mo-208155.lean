import Mathlib

/-!
# convex function with distributional Hessian $D^2 f \leqslant \lambda$, $\lambda$-concave?

Source: https://mathoverflow.net/questions/208155
Credit: @bufoproover

Let $f : \mathbb R^n \to \mathbb R$ be convex on all of $\mathbb R^n$, with no
$C^1$ assumption. Fix $\lambda > 0$ and suppose that for every tuple
$\psi = (\psi_1,\ldots,\psi_n)$ of real-valued, twice continuously differentiable,
compactly supported functions on $\mathbb R^n$,
\[
\sum_{i,j=1}^n \int_{\mathbb R^n}
 f(x)\,\partial_i\partial_j(\psi_i\psi_j)(x)\,dx
 \le \lambda\sum_{i=1}^n \int_{\mathbb R^n} |\psi_i(x)|^2\,dx.
\]
All integrals are with respect to Lebesgue measure. In Lean the coordinates
are indexed by `Fin n`, so index `i` represents coordinate `i + 1` in the
source. The mixed partial is the second Fréchet derivative of the pointwise
product evaluated on the corresponding standard coordinate vectors.

Is $f$ $\lambda$-concave? The source also phrases this as asking whether
$\lambda$-concavity follows when the Hessian measure has no singular part
in its Lebesgue decomposition and $D^2 f(x) \le \lambda I$ at every point
of second differentiability, in the positive semidefinite order.
The theorem states the affirmative answer in the integral formulation:
$x \mapsto f(x) - (\lambda/2)\|x\|_2^2$ is concave on all of $\mathbb R^n$.
-/

namespace OMA.S_mo_208155

open MeasureTheory
open scoped BigOperators

theorem main :
    ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ),
      ConvexOn ℝ Set.univ f →
      0 < lam →
      (∀ ψ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ i, ContDiff ℝ 2 (ψ i) ∧ HasCompactSupport (ψ i)) →
        (∑ i : Fin n, ∑ j : Fin n,
          (∫ x, (f x * iteratedFDeriv ℝ 2 (fun y => ψ i y * ψ j y) x
            ![EuclideanSpace.basisFun (Fin n) ℝ i,
              EuclideanSpace.basisFun (Fin n) ℝ j]) ∂volume)) ≤
          lam * (∑ i : Fin n, (∫ x, |ψ i x| ^ 2 ∂volume))) →
      ConcaveOn ℝ Set.univ (fun x => f x - (lam / 2) * ‖x‖ ^ 2) := by
  sorry

end OMA.S_mo_208155
