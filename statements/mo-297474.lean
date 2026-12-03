import Mathlib

/-!
# Logarithm of $L^p$ space

Source: https://mathoverflow.net/questions/297474
Credit: @bufoproover

Let $I=(l,r)$ be an open bounded interval with $l<r$, and let $\mu$ be
Lebesgue measure restricted to $I$. For $0<p\leq\infty$ and a strictly positive
real base $m$, let $S_m^p$ consist of the measurable functions $f:I\to\mathbb R$
such that $m^f\in L^p(I)$, where $m^{f(x)}=\exp((\log m)f(x))$. Measurability
is with respect to the Lebesgue completion, expressed by `AEMeasurable` for
real-valued functions. Membership in $L^p$ is tested on the function itself
using `MemLp`, not by taking a quotient. The notation $S_m^p$ is ad hoc.

Is there another characterization of $S_m^p$? What about
$S^p=\bigcap_{m>0}S_m^p$?

The source notes that $S_1^p$ is large and that $S_m^p$ is not generally a
vector space: multiplying $f$ by a real scalar $\alpha$ changes the base
from $m$ to $m^\alpha$, and adding two measurable functions requires
testing the product $m^f m^g$ for $L^p$ membership. It also observes that
$S^\infty=L^\infty$ by using a base above one and a positive base below one.
It suggests the inclusions $S_{m_2}^p\subseteq S_{m_1}^p$ when
$1\leq m_1\leq m_2$ or $0<m_2\leq m_1\leq1$, and
$S_m^{p_2}\subseteq S_m^{p_1}$ when $p_1\leq p_2$.

The characterizations to establish are as follows.
* For $m=1$, every measurable function belongs to $S_1^p$.
* For finite $p$ and $m\ne1$, set $a=p|\log m|$ and
  $g(x)=\max(0,\operatorname{sgn}(\log m)f(x))$. A measurable $f$ belongs
  to $S_m^p$ exactly when the nonnegative Lebesgue integral of
  $e^{at}\mu\{x\in I:g(x)>t\}$ over $0<t<\infty$ is finite.
* For $p=\infty$, membership for a measurable $f$ means having an almost
  everywhere upper bound if $m>1$, and an almost everywhere lower bound
  if $0<m<1$. Both bounds are real constants, and almost everywhere is
  with respect to $\mu$.
* For finite $p$, $S^p$ is the exponential Orlicz heart for
  $\Phi(u)=e^{|u|}-1$: a measurable $f$ belongs exactly when the
  nonnegative integral of $\Phi(cf)$ on $I$ is finite for every real
  $c>0$. For $p=\infty$, the intersection is $L^\infty(I)$.
-/

namespace OMA.S_mo_297474

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

def Sm (μ : Measure α) (p : ℝ≥0∞) (m : ℝ) (f : α → ℝ) : Prop :=
  AEMeasurable f μ ∧ MemLp (fun x => Real.exp (Real.log m * f x)) p μ

noncomputable def signedTailIntegral
    (μ : Measure α) (p : ℝ≥0∞) (m : ℝ) (f : α → ℝ) : ℝ≥0∞ :=
  lintegral ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) fun t =>
    ENNReal.ofReal (Real.exp (p.toReal * |Real.log m| * t)) *
      μ {x | t < max 0 (Real.sign (Real.log m) * f x)}

theorem main :
    ∀ (l r : ℝ), l < r → ∀ (p : ℝ≥0∞), 0 < p →
      let μ : Measure (Set.Ioo l r) :=
        Measure.comap (Subtype.val : Set.Ioo l r → ℝ) (volume : Measure ℝ)
      ∀ f : Set.Ioo l r → ℝ,
        (∀ m : ℝ, 0 < m →
          (Sm μ p m f ↔
            AEMeasurable f μ ∧
              (m = 1 ∨
                (p ≠ ⊤ ∧ m ≠ 1 ∧ signedTailIntegral μ p m f < ⊤) ∨
                (p = ⊤ ∧ 1 < m ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, f x ≤ C)) ∨
                (p = ⊤ ∧ m < 1 ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, C ≤ f x))))) ∧
        (p ≠ ⊤ →
          ((∀ m : ℝ, 0 < m → Sm μ p m f) ↔
            AEMeasurable f μ ∧
              (∀ c : ℝ, 0 < c →
                lintegral μ
                  (fun x => ENNReal.ofReal (Real.exp (c * |f x|) - 1)) < ⊤))) ∧
        (p = ⊤ →
          ((∀ m : ℝ, 0 < m → Sm μ p m f) ↔ MemLp f ⊤ μ)) := by
  sorry

end OMA.S_mo_297474
