import Mathlib

/-!
# When are Green's functions causal convolution kernels

Source: https://mathoverflow.net/questions/287943
Credit: @bufoproover

Let L be a linear differential operator acting on scalar distributions on ℝ.
Use the convention L = ∑_{j=0}^n a_j(t) ∂_t^j, where n is any natural
number, the coefficients are smooth real-valued functions, and a coefficient
multiplies after differentiation. The index n is an upper bound on the
order, so the top coefficient may vanish.

A Green's function satisfies L acting in t on G(t,s) = δ(t−s).
This is a distributional identity on ℝ × ℝ: against every smooth compactly
supported test function φ, the left side pairs G with the formal adjoint of
L applied to φ in the first variable, and the right side is the Lebesgue
integral of φ(s,s) over ℝ. A kernel is causal if G(t,s) = 0 whenever s > t.
It is a convolution kernel if G(t,s) = g(t−s) for a function g. Here g is
an ordinary locally Lebesgue integrable real-valued function, not an
arbitrary distribution, and G acts by integration against product
Lebesgue measure. Both t and s range over all of ℝ, with no extra initial
condition or prescribed value on the diagonal.

The question asks for necessary and sufficient conditions on L for such
a kernel to exist. The criterion stated here is that every coefficient
is constant and at least one coefficient of a positive-order derivative
is nonzero.
-/

namespace OMA.S_mo_287943

open MeasureTheory
open scoped BigOperators ContDiff

def HasCausalConvolutionGreen {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ,
    LocallyIntegrable g volume ∧
    (∀ t s : ℝ, s > t → g (t - s) = 0) ∧
    ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      (∫ p : ℝ × ℝ,
        g (p.1 - p.2) *
          (∑ j : Fin (n + 1), (-1 : ℝ) ^ j.val *
            iteratedDeriv j.val (fun t : ℝ => a j t * φ (t, p.2)) p.1)
        ∂((volume : Measure ℝ).prod volume)) =
      (∫ s : ℝ, φ (s, s))

theorem main :
    ∀ (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ),
      (∀ j, ContDiff ℝ ∞ (a j)) →
      (HasCausalConvolutionGreen a ↔
        (∀ (j : Fin (n + 1)) (t : ℝ), a j t = a j 0) ∧
        (∃ j : Fin (n + 1), 0 < j.val ∧ a j 0 ≠ 0)) := by
  sorry

end OMA.S_mo_287943
