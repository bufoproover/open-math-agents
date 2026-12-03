import Mathlib

/-!
# Reading off the Fourier coefficients whether a function is everywhere locally bounded except for finitely many points

Source: https://mathoverflow.net/questions/260502
Credit: @bufoproover

Given a nonnegative square-integrable function f on [0,1], how can one tell
from its Fourier coefficients whether it is bounded almost everywhere by a
rational function? The motivation is local boundedness away from finitely many
points, with growth control at those points. The source also welcomes other
growth estimates and gives 1/(x - 1/2) and -log(x) as examples. The statement
below characterizes the rational-majorant condition, not pointwise local
boundedness of an arbitrary representative.

The function is represented by an extension to ℝ, with no conditions outside
[0,1]. Square integrability and almost-everywhere inequalities use Lebesgue
measure restricted to [0,1]. A rational majorant is p(x)/q(x) for real
polynomials p and q with q not the zero polynomial; zeros of q are ignored.

For every integer n, the Fourier coefficient of g is the integral of
g(x) exp(-2πinx) over [0,1]. The criterion is that there exists a nonzero real
polynomial q such that, writing a and d for the Fourier coefficients of f and
of x ↦ q(x)^2 respectively, the sum b(n) = ∑ₖ d(k) a(n-k) over all integers k
converges absolutely for every integer n, and the complex matrices with
entries b(j-k), with both indices running from 0 through N, have Euclidean
operator norms bounded by one real constant for all natural numbers N,
including zero.
-/

namespace OMA.S_mo_260502

open MeasureTheory

theorem main :
    ∀ f : ℝ → ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) →
      MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →
      ((∃ p q : Polynomial ℝ, q ≠ 0 ∧
          ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
            q.eval x ≠ 0 ∧ f x ≤ p.eval x / q.eval x) ↔
        (∃ q : Polynomial ℝ, q ≠ 0 ∧
          (let a : ℤ → ℂ := fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one)
              (fun x : ℝ => Complex.ofReal (f x))
           let d : ℤ → ℂ := fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one)
              (fun x : ℝ => Complex.ofReal ((q.eval x) ^ 2))
           let w : ℤ → ℤ → ℂ := fun n k => d k * a (n - k)
           let b : ℤ → ℂ := fun n => tsum (w n)
           (∀ n : ℤ, Summable (fun k : ℤ => ‖w n k‖)) ∧
             ∃ C : ℝ, ∀ N : ℕ,
               ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (N + 1)))
                 (Matrix.of (fun (j k : Fin (N + 1)) =>
                   b (Int.ofNat j.val - Int.ofNat k.val)))‖ ≤ C))) := by
  sorry

end OMA.S_mo_260502
