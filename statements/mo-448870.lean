import Mathlib

/-!
# Zeta function associated with a function $f$

Source: https://mathoverflow.net/questions/448870
Credit: @bufoproover

For a real parameter $0<a<1$, let $f(t)=\cos(at)$ and define
\[
\zeta(z,f)=\frac{1}{\Gamma(z)}
\int_0^{+\infty}\frac{t^{z-1}\cos(at)}{e^t-1}\,dt.
\]
Is there a general formula for $\zeta(2n,f)$ in terms of $n$, $a$, and the
Bernoulli numbers, for every positive integer $n$?

The affirmative answer is given by a convergent real series:
\[
\zeta(2n,f)=\frac{(-1)^{n+1}(2\pi)^{2n}}{2(2n-1)!}
\sum_{k=0}^{\infty}\frac{B_{2n+2k}(2\pi a)^{2k}}{(2k)!(2n+2k)}.
\]
At these arguments the integral is the real integral over $(0,\infty)$
with respect to Lebesgue measure, and $\Gamma(2n)=(2n-1)!$.
The sum starts at $k=0$ and uses Mathlib's Bernoulli numbers
(with $B_1=-1/2$), cast to the reals.
-/

namespace OMA.S_mo_448870

open MeasureTheory

theorem main :
    ∀ (a : ℝ), 0 < a → a < 1 → ∀ (n : ℕ), 0 < n →
      let g : ℝ → ℝ := fun t =>
        t ^ (2 * n - 1 : ℕ) * Real.cos (a * t) / (Real.exp t - 1)
      let b : ℕ → ℝ := fun k =>
        (bernoulli (2 * n + 2 * k) : ℝ) * (2 * Real.pi * a) ^ (2 * k : ℕ) /
          ((Nat.factorial (2 * k) : ℝ) * ((2 * n + 2 * k : ℕ) : ℝ))
      IntegrableOn g (Set.Ioi (0 : ℝ)) ∧
        Summable b ∧
          (∫ t in Set.Ioi (0 : ℝ), g t) / (Nat.factorial (2 * n - 1) : ℝ) =
            ((-1 : ℝ) ^ (n + 1 : ℕ) * (2 * Real.pi) ^ (2 * n : ℕ) /
              (2 * (Nat.factorial (2 * n - 1) : ℝ))) * (∑' k : ℕ, b k) := by
  sorry

end OMA.S_mo_448870
