import Mathlib

/-!
# Nature of function as $x\rightarrow\infty$

Source: https://mathoverflow.net/questions/412913
Credit: @bufoproover

In the study of Abel–Plana summation, let Γ be the complex gamma function
and Γ′ its complex derivative. On the right half-plane define
$F(z) = \sin^2(\Gamma(z))\Gamma'(z)/\exp(\sin^2(\Gamma(z)))$.
For real $x > 0$, let $I(x)$ be $-i$ times the improper integral from
$0$ to $\infty$ of $(F(x+iy)-F(x-iy))/(\exp(2\pi y)-1)$ with respect to $y$.

What is the behavior of $I(x)$ as $x$ tends to $+\infty$? In particular,
does $I(x)$ tend to zero, and can this be decided analytically? The theorem
states the affirmative answer to this specific limit question.

The integral is represented by the complex-valued Lebesgue integral over
$y>0$, which agrees with the improper integral by absolute convergence for
each $x>0$. The limit is in ℂ as $x$ tends to $+\infty$ through real values;
the values of the Lean definition at $x\le 0$ do not affect it.
-/

namespace OMA.S_mo_412913

open MeasureTheory

noncomputable def F (z : ℂ) : ℂ :=
  let s := Complex.sin (Complex.Gamma z) ^ 2
  s * deriv Complex.Gamma z / Complex.exp s

noncomputable def integrand (x y : ℝ) : ℂ :=
  (F ((x : ℂ) + (y : ℂ) * Complex.I) -
    F ((x : ℂ) - (y : ℂ) * Complex.I)) /
    Complex.ofReal (Real.exp (2 * Real.pi * y) - 1)

noncomputable def I (x : ℝ) : ℂ :=
  -Complex.I * (∫ y in Set.Ioi (0 : ℝ), integrand x y ∂volume)

theorem main : Filter.Tendsto I Filter.atTop (nhds (0 : ℂ)) := by
  sorry

end OMA.S_mo_412913
