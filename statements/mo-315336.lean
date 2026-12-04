import Mathlib

/-!
# Does there exist a continuous path between two sets of oriented basis for a vector space out of a collection of subspaces?

Source: https://mathoverflow.net/questions/315336
Credit: @bufoproover

Let `n` and `m` be natural numbers with `2 ≤ m < n`, and let
`V₁, …, Vₙ` be subspaces of `ℝⁿ`, each of dimension `m`. Assume that
for every choice of exactly `⌈n/m⌉` distinct indices, the corresponding
subspaces sum to `ℝⁿ`. The ceiling is taken after real division.
We represent `ℝⁿ` by `Fin n → ℝ`, with the index of value `k` in
`Fin n` corresponding to source index `k + 1`.

Let `U = (u₁, …, uₙ)` and `W = (w₁, …, wₙ)` be ordered bases of `ℝⁿ`
with `uⱼ, wⱼ ∈ Vⱼ` for every `j`. Assume they have the same orientation:
the determinants of the matrices with the basis vectors as columns
in index order have the same sign. A tuple is a basis exactly when
this determinant is nonzero.

The question, stated affirmatively, is whether there are continuous
paths `γⱼ : [0,1] → Vⱼ` with `γⱼ(0) = uⱼ` and `γⱼ(1) = wⱼ` such that
`(γ₁(t), …, γₙ(t))` is a basis for every `t ∈ [0,1]`. This is expressed
by `JoinedIn` in the product of the prescribed subspaces, each with
its subspace topology.
-/

namespace OMA.S_mo_315336

noncomputable def columnDet {n : ℕ}
    (V : Fin n → Submodule ℝ (Fin n → ℝ))
    (x : (j : Fin n) → ↥(V j)) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n => (↑(x j) : Fin n → ℝ) i)

theorem main :
    ∀ (n m : ℕ), 2 ≤ m → m < n →
      ∀ (V : Fin n → Submodule ℝ (Fin n → ℝ)),
        (∀ j, Module.finrank ℝ ↥(V j) = m) →
        (∀ J : Finset (Fin n), J.card = Nat.ceil ((n : ℝ) / (m : ℝ)) →
          J.sup V = ⊤) →
        ∀ (u w : (j : Fin n) → ↥(V j)),
          columnDet V u ≠ 0 →
          columnDet V w ≠ 0 →
          (0 < columnDet V u ↔ 0 < columnDet V w) →
          JoinedIn {x : (j : Fin n) → ↥(V j) | columnDet V x ≠ 0} u w := by
  sorry

end OMA.S_mo_315336
