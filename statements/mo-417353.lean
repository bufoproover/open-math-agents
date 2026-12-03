import Mathlib

/-!
# Majorizing $|\{\alpha\}-1/2|$ by trigonometric polynomials

Source: https://mathoverflow.net/questions/417353
Credit: @bufoproover

Let \(f(\alpha)=|\{\alpha\}-1/2|\), where \(\{\alpha\}=\alpha-\lfloor\alpha\rfloor\),
so the fractional part is zero at integers. For each nonnegative integer \(N\),
which trigonometric polynomial \(F_N\) with frequencies \(-N,\ldots,N\) in the
basis \(e(r)=\exp(2\pi i r)\) majorizes \(f\) at every point of \([0,1]\) and
has the least integral from \(0\) to \(1\) among all such majorants?

The frequency bound allows the highest coefficients to vanish. The ordered
values are real, so the real-valued members of the complex exponential
family are written in the equivalent real sine and cosine basis. Coefficient
\(2n\) multiplies \(\cos(2\pi n\alpha)\) for \(0\le n\le N\), and coefficient
\(2n-1\) multiplies \(\sin(2\pi n\alpha)\) for \(1\le n\le N\). The source
notes a related result of Vaaler for the expression without the absolute value.

The answer tested here is an exact limit formula. At stage \(m\), enumerate
coefficient vectors with entries \(q_i/(m+1)-2\), where
\(0\le q_i\le 4(m+1)\) are integers. Keep the vectors whose polynomials
majorize \(f\) at \(j/(m+1)\) for \(0\le j\le m+1\), and take their weighted
average with weights \(2^{-q_0}\). The coefficients of \(F_N\) are the
coordinatewise limits inferior of these averages. The grids define the
candidate only; the majorization and minimum in the theorem are over the
full interval and the full class of competitors, respectively.
-/

namespace OMA.S_mo_417353

open MeasureTheory

noncomputable def target (x : ℝ) : ℝ :=
  |Int.fract x - 1 / 2|

noncomputable def trig (N : ℕ) (c : Fin (2 * N + 1) → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin (2 * N + 1) =>
    c i * (if i.val % 2 = 0 then
      Real.cos (2 * Real.pi * ((i.val / 2 : ℕ) : ℝ) * x)
    else
      Real.sin (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * x)))

def majorants (N : ℕ) : Set (ℝ → ℝ) :=
  {F | (∃ c : Fin (2 * N + 1) → ℝ, F = trig N c) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, target x ≤ F x}

noncomputable def gridAverage (N m : ℕ) (i : Fin (2 * N + 1)) : ℝ := by
  classical
  let coeff (q : Fin (2 * N + 1) → Fin (4 * (m + 1) + 1))
      (k : Fin (2 * N + 1)) : ℝ :=
    ((q k).val : ℝ) / ((m : ℝ) + 1) - 2
  let retained : Finset (Fin (2 * N + 1) → Fin (4 * (m + 1) + 1)) :=
    Finset.univ.filter (fun q =>
      ∀ j ∈ Finset.range (m + 2),
        target ((j : ℝ) / ((m : ℝ) + 1)) ≤
          trig N (coeff q) ((j : ℝ) / ((m : ℝ) + 1)))
  let weight (q : Fin (2 * N + 1) → Fin (4 * (m + 1) + 1)) : ℝ :=
    (1 / 2 : ℝ) ^ (q 0).val
  exact retained.sum (fun q => weight q * coeff q i) / retained.sum weight

noncomputable def extremal (N : ℕ) : ℝ → ℝ :=
  trig N (fun i => Filter.liminf (fun m : ℕ => gridAverage N m i) Filter.atTop)

theorem main : ∀ N : ℕ,
    extremal N ∈ majorants N ∧
      IsMinOn (fun G : ℝ → ℝ => ∫ x in (0 : ℝ)..1, G x)
        (majorants N) (extremal N) := by
  sorry

end OMA.S_mo_417353
