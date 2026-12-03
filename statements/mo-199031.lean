import Mathlib

/-!
# Trigonometric multiple integral identity

Source: https://mathoverflow.net/questions/199031
Credit: @bufoproover

For every positive integer n, prove that the two iterated integrals in the
question exist and have the same value. In both integrals the variables are
real: s₁ runs from −∞ to +∞, and sⱼ runs from −∞ to sⱼ₋₁ for 2 ≤ j ≤ 2n.
The first integrand is the product, for k from 1 through n, of
cos(s₂ₖ₋₁² − s₂ₖ²). The second is the cosine of the sum, over the same pairs,
of s₂ₖ₋₁² − s₂ₖ². In Lean, coordinate 0 represents s₁ and pair 0 represents
the pair (s₁, s₂).

The improper integrals are taken from the innermost variable outwards. At each
inner step the earlier variables are fixed and the finite lower endpoint tends
to −∞. The outer integral is split at 0, and its two tails must converge
separately; the value is their sum, not a principal value. Every bounded
interval integral used in these limits must be Lebesgue integrable.
-/

namespace OMA.S_mo_199031

open Filter MeasureTheory
open scoped BigOperators Topology

def IsIteratedFromNegInf :
    (m : ℕ) → ((Fin m → ℝ) → ℝ) → ℝ → ℝ → Prop
  | 0, f, _, v => v = f (fun i => Fin.elim0 i)
  | m + 1, f, b, v =>
      ∃ g : ℝ → ℝ,
        (∀ x : ℝ, IsIteratedFromNegInf m (fun s => f (Fin.cons x s)) x (g x)) ∧
        (∀ a : ℝ, a ≤ b → IntervalIntegrable g volume a b) ∧
        Tendsto (fun a : ℝ => ∫ x in a..b, g x) atBot (𝓝 v)

def IsOrderedImproperIntegral {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ)
    (v : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (l r : ℝ),
    (∀ x : ℝ, IsIteratedFromNegInf m (fun s => f (Fin.cons x s)) x (g x)) ∧
    (∀ a b : ℝ, IntervalIntegrable g volume a b) ∧
    Tendsto (fun a : ℝ => ∫ x in a..0, g x) atBot (𝓝 l) ∧
    Tendsto (fun b : ℝ => ∫ x in 0..b, g x) atTop (𝓝 r) ∧
    v = l + r

noncomputable def pairPhase {n : ℕ} (hn : 0 < n)
    (s : Fin (2 * n - 1 + 1) → ℝ) (j : Fin n) : ℝ :=
  (s ⟨2 * j.val, by have hj := j.isLt; omega⟩) ^ 2 -
    (s ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩) ^ 2

theorem main :
    ∀ (n : ℕ) (hn : 0 < n), ∃ v : ℝ,
      IsOrderedImproperIntegral (m := 2 * n - 1)
        (fun s => ∏ j : Fin n, Real.cos (pairPhase hn s j)) v ∧
      IsOrderedImproperIntegral (m := 2 * n - 1)
        (fun s => Real.cos (∑ j : Fin n, pairPhase hn s j)) v := by
  sorry

end OMA.S_mo_199031
