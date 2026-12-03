import Mathlib

/-!
# Decay of solutions to the wave equation $\ddot\phi(t,x)+\frac{np}{t}\dot\phi(t,x)-t^{-2p}\Delta\phi(t,x)=0$

Source: https://mathoverflow.net/questions/406523
Credit: @bufoproover

Let $n\in\mathbb N$, let $0<p<1$, and let $\hat M$ be either $\mathbb R^n$
or $(\mathbb R/\mathbb Z)^n$. Let $\phi:(0,\infty)\times\hat M\to\mathbb R$
be smooth, choosing the smooth regularity allowed by the source, and suppose
that at every positive time and every spatial point it satisfies
$\partial_t^2\phi+(np/t)\partial_t\phi-t^{-2p}\Delta_x\phi=0$.
No initial data or spatial growth conditions are imposed. The conjecture is
that $\|\partial_t\phi(t,\cdot)\|_{L^\infty(\hat M)}\lesssim t^{-p(n+1)/2}$.
The source singles out $n=3$ and $p=2/3$, but the statement retains the full
ranges and both spatial domains.

Coordinates are indexed by `Fin n`, from zero through $n-1$, with the
zero-dimensional case included. On the torus, smoothness and the equation
are expressed on the periodic lift along the coordinatewise quotient map.
In both cases $\Delta_x$ is the sum of the second derivatives in the standard
spatial coordinates, at fixed time. Values at nonpositive times are
unconstrained and do not affect the statement.

The decay is as $t\to+\infty$: for each solution there is a constant and a
time threshold such that the bound holds at every spatial point for all
times beyond the threshold. For the continuous time derivative this uniform
pointwise bound is equivalent to the essential supremum bound for Lebesgue
measure on Euclidean space or Haar measure on the torus.
-/

namespace OMA.S_mo_406523

open scoped ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def IsWaveSolution {n : ℕ} (p : ℝ) (φ : ℝ → Space n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × Space n => φ z.1 z.2)
    {z : ℝ × Space n | 0 < z.1} ∧
  ∀ (t : ℝ), 0 < t → ∀ x : Space n,
    iteratedDeriv 2 (fun s => φ s x) t +
        ((n : ℝ) * p / t) * deriv (fun s => φ s x) t -
        Real.rpow t (-(2 * p)) * Laplacian.laplacian (φ t) x = 0

def HasDecay {n : ℕ} (p : ℝ) (φ : ℝ → Space n → ℝ) : Prop :=
  Asymptotics.IsBigO
    (Filter.comap (Prod.fst : ℝ × Space n → ℝ) Filter.atTop)
    (fun z : ℝ × Space n => deriv (fun s => φ s z.2) z.1)
    (fun z : ℝ × Space n => Real.rpow z.1 (-(p * ((n : ℝ) + 1) / 2)))

theorem main :
    ∀ (n : ℕ) (p : ℝ), p ∈ Set.Ioo 0 1 →
      (∀ φ : ℝ → Space n → ℝ, IsWaveSolution p φ → HasDecay p φ) ∧
      (∀ φ : ℝ → (Fin n → AddCircle (1 : ℝ)) → ℝ,
        let u : ℝ → Space n → ℝ := fun t x => φ t (fun i => (x i : AddCircle (1 : ℝ)))
        IsWaveSolution p u → HasDecay p u) := by
  sorry

end OMA.S_mo_406523
