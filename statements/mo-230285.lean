import Mathlib

/-!
# Normed space between $H^{0+}$ and $L^2$

Source: https://mathoverflow.net/questions/230285
Credit: @bufoproover

For $f \in L^2(\mathbb{R}^3)$, consider the condition
\[
(*) \qquad \int_{\mathbb{R}^3}
  \frac{|\widehat f(\xi)|}{1+|\xi|^{3/2}}\,d\xi < +\infty.
\]
The question notes that this holds if $f \in H^s(\mathbb{R}^3)$ for some
$s>0$. Is there a Banach space $X \subset L^2(\mathbb{R}^3)$ such that:

1. Every $f \in X$ satisfies $(*)$.
2. $H^s(\mathbb{R}^3) \subset X$ for every real $s>0$.
3. One can interpolate between $X$ and $L^1(\mathbb{R}^3)$.

The coordinates of $\mathbb{R}^3$ are indexed by `Fin 3`, and $|\xi|$
is the Euclidean norm. The Lebesgue spaces consist of complex-valued
functions modulo Lebesgue-almost-everywhere equality. The Fourier
transform is the $L^2$ Fourier transform with the negative $2\pi i$
phase convention. Condition $(*)$ means that its nonnegative integrand
is Lebesgue integrable. The space $H^s$ is the inhomogeneous Sobolev
space of exponent $2$, with Fourier weight $(1+|\xi|^2)^{s/2}$.

An injective complex-linear map identifies $X$ with a subspace of $L^2$.
The inclusions do not assert properness, and $X$ carries its own Banach
norm. Interpolation in (3) means that $X$ and $L^1$ form a compatible
couple: they admit continuous injective complex-linear maps into a
common Hausdorff topological vector space, where their images agree
exactly for functions that agree almost everywhere.
-/

namespace OMA.S_mo_230285

open MeasureTheory

abbrev R3 := EuclideanSpace ℝ (Fin 3)

abbrev LOne : Type := Lp ℂ 1 (volume : Measure R3)

abbrev LTwo : Type := Lp ℂ 2 (volume : Measure R3)

def FourierCondition (f : LTwo) : Prop :=
  let fhat : LTwo := Lp.fourierTransformₗᵢ R3 ℂ f
  Integrable (fun ξ : R3 => ‖fhat ξ‖ / (1 + Real.rpow ‖ξ‖ (3 / 2 : ℝ)))
    (volume : Measure R3)

def InterpolationCompatible {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (i : X →ₗ[ℂ] LTwo) : Prop :=
  ∃ (V : Type) (t : TopologicalSpace V) (a : AddCommGroup V),
    letI : TopologicalSpace V := t
    letI : AddCommGroup V := a
    ∃ m : Module ℂ V,
      letI : Module ℂ V := m
      T2Space V ∧ IsTopologicalAddGroup V ∧ ContinuousSMul ℂ V ∧
        ∃ (j : X →L[ℂ] V) (k : LOne →L[ℂ] V),
          Function.Injective j ∧ Function.Injective k ∧
            ∀ (x : X) (g : LOne),
              j x = k g ↔
                Filter.EventuallyEq (ae (volume : Measure R3))
                  (fun ξ => i x ξ) (fun ξ => g ξ)

theorem main :
    ∃ (X : Type) (n : NormedAddCommGroup X),
      letI : NormedAddCommGroup X := n
      ∃ m : NormedSpace ℂ X,
        letI : NormedSpace ℂ X := m
        CompleteSpace X ∧
          ∃ i : X →ₗ[ℂ] LTwo,
            Function.Injective i ∧
              (∀ x : X, FourierCondition (i x)) ∧
              (∀ s : ℝ, 0 < s → ∀ f : LTwo,
                TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution f) →
                  f ∈ Set.range i) ∧
              InterpolationCompatible i := by
  sorry

end OMA.S_mo_230285
