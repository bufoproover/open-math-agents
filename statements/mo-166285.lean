import Mathlib

/-!
# An apparently simple question (behaviour at infinity of a power series)

Source: https://mathoverflow.net/questions/166285
Credit: @bufoproover

Let `(a_n)` be a sequence of real numbers indexed from zero, and suppose that
the power series `S(x) = ∑_{k=0}^∞ a_k x^k` converges for every real `x`.
Suppose that `S(x)` tends to a finite real limit `L` as `x` tends to positive
infinity. Can `L` be obtained as the limit of a real sequence `(c_n)` built
from the coefficients?

The reasonable construction requested in the question is understood in the
prefix-only sense: for each natural number `n`, a map `C_n` takes the ordered
prefix `(a_0, …, a_n)` and returns `c_n`. The same family of maps must work
for every admissible coefficient sequence, without using its unknown limit
as input. The resulting `c_n` must tend to `L` as `n` tends to infinity.
-/

namespace OMA.S_mo_166285

open scoped Topology

def Claim : Prop :=
    ∃ C : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ,
      ∀ (a : ℕ → ℝ) (S : ℝ → ℝ) (L : ℝ),
        (∀ x : ℝ, HasSum (fun k : ℕ => a k * x ^ k) (S x)) →
        Filter.Tendsto S Filter.atTop (𝓝 L) →
        Filter.Tendsto (fun n : ℕ => C n (fun k : Fin (n + 1) => a k.val))
          Filter.atTop (𝓝 L)


theorem main : Claim := by
  sorry

end OMA.S_mo_166285
