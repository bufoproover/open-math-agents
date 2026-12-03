import Mathlib

/-!
# Forcing $A_1x,\dotsc,A_Kx$ to lie in a proper subspace

Source: https://mathoverflow.net/questions/295723
Credit: @bufoproover

Let $m,n$ be positive integers and let $J$ be the $m$ by $n$ all-one
matrix. Suppose $J=A_1+\cdots+A_K$, where each $A_k$ has entries in
$\{0,1\}$ and at most one entry equal to $1$ in each row and in each
column. The zero matrix is allowed as a summand. These conditions force
$K\ge\max\{m,n\}$.

At $K=m+n-1$ the desired property can fail. Is $m+n-2$ the threshold:
whenever $K\le m+n-2$, must there exist a nonzero $x\in\mathbb C^n$ such
that all $A_kx$ lie in one proper complex linear subspace of
$\mathbb C^m$? Proper means strictly smaller than the whole space.
Equivalently, a solution consists of nonzero vectors $x\in\mathbb C^n$
and $y\in\mathbb C^m$ such that $y^tA_kx=0$ for every summand, where
$y^t$ is the ordinary transpose, without conjugation.

In Lean, the rows, columns, and summands are indexed from zero by
`Fin m`, `Fin n`, and `Fin K`, respectively, and $K$ is a natural number.
-/

namespace OMA.S_mo_295723

open scoped BigOperators

theorem main :
    ∀ (m n K : ℕ), 0 < m → 0 < n → K ≤ m + n - 2 →
      ∀ (A : Fin K → Matrix (Fin m) (Fin n) ℂ),
        (∑ k : Fin K, A k) = Matrix.of (fun _ _ => (1 : ℂ)) →
        (∀ k i j, A k i j = 0 ∨ A k i j = 1) →
        (∀ k i j₁ j₂, A k i j₁ = 1 → A k i j₂ = 1 → j₁ = j₂) →
        (∀ k j i₁ i₂, A k i₁ j = 1 → A k i₂ j = 1 → i₁ = i₂) →
        ∃ (x : Fin n → ℂ) (y : Fin m → ℂ),
          x ≠ 0 ∧ y ≠ 0 ∧ ∀ k : Fin K, dotProduct y (Matrix.mulVec (A k) x) = 0 := by
  sorry

end OMA.S_mo_295723
