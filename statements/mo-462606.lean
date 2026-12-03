import Mathlib

/-!
# If the operators $B_i'$ satisfy an inequality, prove that $B_1'+\dotsb+ B_n'$ also satisfies the same inequality

Source: https://mathoverflow.net/questions/462606
Credit: @bufoproover

Let `n` be a positive integer. For each `i = 1, …, n`, let `Bᵢ'` be a
real linear operator on real-valued functions on `{-1, 1}`, with each
point having probability `1/2`. Suppose that for every nonzero
nonnegative function `f` on this space,
\[
  \int f^2 \bigl(\log(f/\|f\|_2)\bigr)^2\,d\mu
  \le \langle B_i' f, f\rangle.
\]
Prove that the sum of the coordinate lifts of the `Bᵢ'` satisfies the
same inequality for every nonzero nonnegative function on the
`n`-fold product with its uniform product probability measure.

The two points are represented by `false` and `true`, and coordinate
`i` in the source is represented by the element of `Fin n` with value
`i - 1`. At a vertex `x`, the lift in coordinate `i` applies `Bᵢ'` to
the two-point slice obtained by varying only that coordinate, then
evaluates the result at `x i`. Integrals are uniform finite averages,
the `L²` norm is the square root of the average of `f²`, and the inner
product is the average of the pointwise product. The logarithm is
natural, and the integrand is defined to be zero wherever `f` is zero.
The requested conclusion is the inequality on the product itself;
hypercontractivity is a proposed proof route, not a hypothesis.
-/

namespace OMA.S_mo_462606

noncomputable def uniformL2Norm {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  Real.sqrt (Finset.expect Finset.univ (fun x => (f x) ^ 2))

def SatisfiesLogSquare {α : Type} [Fintype α]
    (B : (α → ℝ) →ₗ[ℝ] (α → ℝ)) : Prop := by
  classical
  exact ∀ (f : α → ℝ), f ≠ 0 → (∀ x, 0 ≤ f x) →
    Finset.expect Finset.univ (fun x =>
      if f x = 0 then 0 else (f x) ^ 2 * (Real.log (f x / uniformL2Norm f)) ^ 2) ≤
    Finset.expect Finset.univ (fun x => B f x * f x)

def coordinateLift {n : ℕ} (i : Fin n)
    (B : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)) :
    ((Fin n → Bool) → ℝ) →ₗ[ℝ] ((Fin n → Bool) → ℝ) :=
  LinearMap.pi fun x : Fin n → Bool =>
    let slice : ((Fin n → Bool) → ℝ) →ₗ[ℝ] (Bool → ℝ) :=
      LinearMap.pi fun b : Bool => LinearMap.proj (Function.update x i b)
    (LinearMap.proj (x i) : (Bool → ℝ) →ₗ[ℝ] ℝ).comp (B.comp slice)

theorem main :
    ∀ (n : ℕ), 0 < n →
      ∀ (B : Fin n → ((Bool → ℝ) →ₗ[ℝ] (Bool → ℝ))),
        (∀ i, SatisfiesLogSquare (B i)) →
          SatisfiesLogSquare (Finset.sum Finset.univ (fun i => coordinateLift i (B i))) := by
  sorry

end OMA.S_mo_462606
