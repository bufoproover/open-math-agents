import Mathlib

/-!
# A two dimensional integral equation

Source: https://mathoverflow.net/questions/152319
Credit: @bufoproover

Let \(a,b>1\) be real constants and let
\(\Delta=\{(x,y)\in[0,1]^2:y\le x\}\). A solution is a real-valued
function \(\phi\) on \(\Delta\) that is continuously differentiable on
the closed triangle and satisfies \(\phi(x,x)=0\) for every \(x\in[0,1]\).
At every \((x,y)\in\Delta\) with \(y<x\), it must satisfy
\[
\phi(x,y)=\frac{a}{x-y}\int_y^x\phi(s,y)\,ds+
          \frac{b}{x-y}\int_y^x\phi(x,s)\,ds.
\]
The integrals from \(y\) to \(x\) are Lebesgue integrals over \((y,x]\);
including the left endpoint does not change their values. On the diagonal
only the separate zero condition applies. The function is represented by
a function on \(\mathbb R^2\) with `ContDiffOn` on \(\Delta\), with no
condition imposed outside \(\Delta\).

The known family is \(\phi(x,y)=C(x-y)^{a+b-1}\), using real powers,
and is nontrivial when \(C\ne 0\). For every such \(a,b\), is there a
solution that is not identically zero on \(\Delta\) and does not agree
on \(\Delta\) with any member of this family?
-/

namespace OMA.S_mo_152319

def triangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ≤ p.1}

def Claim : Prop :=
    ∀ a b : ℝ, 1 < a → 1 < b →
      ∃ φ : ℝ × ℝ → ℝ,
        ContDiffOn ℝ 1 φ triangle ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, φ (x, x) = 0) ∧
        (∀ p ∈ triangle, p.2 < p.1 →
          φ p =
            a / (p.1 - p.2) *
              MeasureTheory.integral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc p.2 p.1))
                (fun s : ℝ => φ (s, p.2)) +
            b / (p.1 - p.2) *
              MeasureTheory.integral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc p.2 p.1))
                (fun s : ℝ => φ (p.1, s))) ∧
        (∃ p ∈ triangle, φ p ≠ 0) ∧
        ¬ (∃ C : ℝ, ∀ p ∈ triangle,
          φ p = C * Real.rpow (p.1 - p.2) (a + b - 1))


theorem main : Claim := by
  sorry

end OMA.S_mo_152319
