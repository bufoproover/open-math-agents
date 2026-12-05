import Mathlib

/-!
# What kinds of gradient-flows on $\mathbb R^d$ preserve the log-concavity of the distribution $\mu_0$ of starting point $x_0$

Source: https://mathoverflow.net/questions/377724
Credit: @bufoproover

Let $f : \mathbb R^d \to \mathbb R$ be $C^2$, with coordinates indexed by
`Fin d` for any natural number $d$. Draw $x_0$ with probability law $\mu_0$,
whose Lebesgue density is $e^{-U}$ for a $C^2$ function $U$ with
$\operatorname{Hess} U(x)[v,v] \ge c\|v\|^2$ for all $x,v$ and some $c>0$.
Sampling from $\mu_0$ means having law $\mu_0$, not having constant density.

Let $X(s,x_0)$ solve $\dot x(s)=-\nabla f(x(s))$ with $x(0)=x_0$.
For the specified forward time $t\ge 0$, let $D$ be the set of all initial
points for which a solution exists on $[0,t]$, with derivatives taken within
that interval. Require $D$ to have full $\mu_0$ measure so that the law
$\mu_t$ is defined. No existence beyond $t$ is required. The law $\mu_t$ is
the pushforward of $\mu_0$ by $X(t,\cdot)$; values assigned outside $D$ do
not affect it. A probability law is log-concave if it admits a nonnegative
measurable Lebesgue density whose positive set is convex and whose logarithm
is concave on that set.

The question asks under what conditions on $f$ the evolved law is
log-concave. For the given initial law and time, the criterion is as follows.
Let $A=X(t,D)$ and put
$W(x)=U(x)-\int_0^t \Delta f(X(s,x))\,ds$, where $\Delta f$ is the Euclidean
Laplacian. Then $\mu_t$ is log-concave exactly when $\overline A\setminus A$
is Lebesgue-null and the closure of the set of pairs $(X(t,x),r)$ with
$x\in D$ and $r\ge W(x)$ is convex. The criterion concerns the law and does
not require a particular density representative on a null set. The
suggested Riemannian analogue is not part of the statement.
-/

namespace OMA.S_mo_377724

open MeasureTheory

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsGradientTrajectory {d : ℕ} (f : E d → ℝ) (t : ℝ)
    (x : E d) (γ : ℝ → E d) : Prop :=
  γ 0 = x ∧
    IsIntegralCurveOn γ (fun _ y => -(gradient f y)) (Set.Icc 0 t)

def flowDomain {d : ℕ} (f : E d → ℝ) (t : ℝ) : Set (E d) :=
  {x | ∃ γ : ℝ → E d, IsGradientTrajectory f t x γ}

def IsLogConcaveLaw {d : ℕ} (μ : Measure (E d)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ p : E d → ℝ,
      Measurable p ∧
      (∀ x, 0 ≤ p x) ∧
      ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x)) ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (p x))

theorem main : ∀ (d : ℕ) (f U : E d → ℝ) (μ₀ : Measure (E d))
    (t : ℝ) (X : ℝ → E d → E d)
    (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x v : E d,
      c * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 U x (fun _ : Fin 2 => v))
    (hprob : IsProbabilityMeasure μ₀)
    (hdensity : μ₀ = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-(U x)))))
    (ht : 0 ≤ t)
    (hdom : μ₀ (Set.univ \ flowDomain f t) = 0)
    (hX : ∀ x ∈ flowDomain f t, IsGradientTrajectory f t x (fun s => X s x)),
    let D := flowDomain f t
    let A := (X t) '' D
    let W : E d → ℝ := fun x =>
      U x - (∫ s in 0..t, Laplacian.laplacian f (X s x))
    IsLogConcaveLaw (Measure.map (X t) μ₀) ↔
      volume (closure A \ A) = 0 ∧
        Convex ℝ (closure {z : E d × ℝ |
          ∃ x ∈ D, z.1 = X t x ∧ W x ≤ z.2}) := by
  sorry

end OMA.S_mo_377724
