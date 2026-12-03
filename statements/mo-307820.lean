import Mathlib

/-!
# On a real part of a series with complex numbers

Source: https://mathoverflow.net/questions/307820
Credit: @bufoproover

Let `P(z) = ∑_{m=0}^n a_m z^m` be a complex polynomial of degree exactly
`n`, with every zero in the closed unit disk. Put `r = |a_0|` and let
`w_1, …, w_n` be the roots of `X^n + r`, in any order and counted with
multiplicity. In particular, if `r = 0`, zero occurs `n` times. The sum
is empty when `n = 0`.

Find the greatest real `L` such that
`Re(∑_{k=1}^n P(z w_k) w_k / (w_k - 1)^2) ≥ L` for every `|z| = 1`.
The bound is for the fixed polynomial `P`, not uniform over all such
polynomials.

Put `Q(X) = n P(X) - (1 + r) X P′(X)`. Let `M` be the supremum of
`Re(Q(z))` at points on the unit circle where `Im(z Q′(z)) = 0`.
The proposed value `-n r M / (1 + r)^2` must be a lower bound on the
entire circle, and every real lower bound must be at most this value.
-/

namespace OMA.S_mo_307820

theorem main :
    ∀ (n : ℕ) (P : Polynomial ℂ),
      P.degree = (n : WithBot ℕ) →
      (∀ z : ℂ, P.IsRoot z → ‖z‖ ≤ 1) →
      let r : ℝ := ‖P.coeff 0‖
      let W : Multiset ℂ := (Polynomial.X ^ n + Polynomial.C (r : ℂ)).roots
      let Q : Polynomial ℂ :=
        Polynomial.C (n : ℂ) * P -
          Polynomial.C (1 + (r : ℂ)) * Polynomial.X * P.derivative
      let M : ℝ := sSup {x : ℝ | ∃ z : ℂ,
        ‖z‖ = 1 ∧ (z * Q.derivative.eval z).im = 0 ∧ x = (Q.eval z).re}
      IsGreatest
        {L : ℝ | ∀ z : ℂ, ‖z‖ = 1 →
          L ≤ Complex.re (W.map (fun w => P.eval (z * w) * (w / (w - 1) ^ 2))).sum}
        (-(n : ℝ) * r * M / (1 + r) ^ 2) := by
  sorry

end OMA.S_mo_307820
