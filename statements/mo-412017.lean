import Mathlib

/-!
# Integration of $\int\limits_0^{2\pi} \int\limits_0^{2\pi} \min \{ x-y, 2\pi- (x-y) \} e^{a\cos(x)} e^{a\cos(y)} \, dx \, dy$

Source: https://mathoverflow.net/questions/412017
Credit: @bufoproover

Find the value of the displayed integral for every real $a$. Both integrals
are with respect to Lebesgue measure on $[0,2\pi]$, with $x$ integrated first.
The difference $x-y$ is signed, with no absolute value or reduction modulo
$2\pi$.

The evaluation is
$-\pi^3 I_0(a)^2/3 + 4\pi \sum_{n\ge 1}
\bigl((-1)^n I_n(a)^2 - 2 I_0(a) I_n(a)\bigr)/n^2$,
where the outer series is absolutely convergent. For each natural order
$n\ge 0$, define $I_n(a)$ by the power series
$\sum_{m\ge 0} (a/2)^{2m+n}/(m!(m+n)!)$, with natural powers and
$0^0=1$. The outer series is indexed in Lean by $k\ge 0$ with $n=k+1$.
-/

namespace OMA.S_mo_412017

open MeasureTheory

noncomputable def besselI (n : ℕ) (a : ℝ) : ℝ :=
  ∑' m : ℕ, (a / 2) ^ (2 * m + n) /
    ((Nat.factorial m : ℝ) * (Nat.factorial (m + n) : ℝ))

theorem main : ∀ a : ℝ,
    let term : ℕ → ℝ := fun k =>
      let n := k + 1
      (((-1 : ℝ) ^ n * besselI n a ^ 2 - 2 * besselI 0 a * besselI n a) /
        (n : ℝ) ^ 2)
    Summable (fun k => |term k|) ∧
      (∫ y in (0 : ℝ)..(2 * Real.pi),
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          min (x - y) (2 * Real.pi - (x - y)) *
            Real.exp (a * Real.cos x) * Real.exp (a * Real.cos y))) =
        -(Real.pi ^ 3 * besselI 0 a ^ 2) / 3 +
          4 * Real.pi * (∑' k : ℕ, term k) := by
  sorry

end OMA.S_mo_412017
