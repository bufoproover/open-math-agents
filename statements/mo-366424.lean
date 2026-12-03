import Mathlib

/-!
# Convex hull of prefix sum of $n$ ordered random points

Source: https://mathoverflow.net/questions/366424
Credit: @bufoproover

For positive integers $n$ and $d$, draw $p_1,\ldots,p_n$ independently and
uniformly from $[0,1]^d$, keeping them in draw order. Form the prefix sums
$S_i=\sum_{j=1}^i p_j$ for $1\le i\le n$. What is the probability that every
$S_i$ is an extreme point of the convex hull of these $n$ prefix sums?

The joint law is normalized Lebesgue measure on the product cube. Lean uses
zero-based indices, so index zero denotes the first draw or the first nonempty
prefix. The empty prefix is not included, and the event tests extremeness at
every index without imposing a separate distinctness condition.

The value is given by a supremum of finite rational counts. For each
nonnegative integer $m$, divide each sample coordinate into $m+1$ equal
intervals. Label each cell by the integer array obtained by multiplying its
lower corner by $m+1$. Count the cell if, for each prefix of that array, some
integer linear functional with coefficients in $[-m,m]$ scores that prefix
above every other prefix by more than $n$ times the sum of the absolute
values of its coefficients. Take the supremum, over $m$, of the fraction of
cells counted.
-/

namespace OMA.S_mo_366424

open MeasureTheory
open scoped BigOperators

def prefixSums {A : Type} [AddCommMonoid A] {n : ℕ}
    (p : Fin n → A) (i : Fin n) : A :=
  (Finset.Iic i).sum p

noncomputable def cubeLaw (n d : ℕ) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi fun _ : Fin n =>
    Measure.pi fun _ : Fin d =>
      ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc 0 1)

def allExtremeEvent (n d : ℕ) : Set (Fin n → Fin d → ℝ) :=
  {p | ∀ i : Fin n, prefixSums p i ∈
    Set.extremePoints ℝ (convexHull ℝ (Set.range (prefixSums p)))}

def certifiedCell {n d m : ℕ} (g : Fin n → Fin d → Fin (m + 1)) : Prop :=
  let q : Fin n → Fin d → ℤ := prefixSums (fun i k => ((g i k).val : ℤ))
  ∀ i : Fin n, ∃ a : Fin d → Fin (2 * m + 1),
    let c : Fin d → ℤ := fun k => ((a k).val : ℤ) - (m : ℤ)
    ∀ j : Fin n, j ≠ i →
      (n : ℤ) * (∑ k : Fin d, |c k|) <
        ∑ k : Fin d, c k * (q i k - q j k)

noncomputable def gridFraction (n d m : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter
    (fun g : Fin n → Fin d → Fin (m + 1) => certifiedCell g)).card : ℝ) /
      ((m : ℝ) + 1) ^ (n * d)

theorem main : ∀ n d : ℕ, 0 < n → 0 < d →
    (cubeLaw n d).real (allExtremeEvent n d) =
      sSup (Set.range (gridFraction n d)) := by
  sorry

end OMA.S_mo_366424
