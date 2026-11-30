import Mathlib

/-!
# Is there such a matrix in SO(n)?

Source: https://mathoverflow.net/questions/162130
Credit: @bufoproover

Given two real symmetric positive definite `n × n` matrices `A'` and `B'`,
does there exist a matrix `O` in `SO(n)` such that, for `A = O * A'` and
`B = O * B'`, the following equality holds for every `i, j` in `{1, …, n}`?

`Aᵢⱼ / √(Aᵢᵢ * Aⱼⱼ) = Bᵢⱼ / √(Bᵢᵢ * Bⱼⱼ)`.

The source conjectures an affirmative answer. The dimension `n` is a positive
integer, and the source index `k` is represented by `k - 1` in `Fin n`. All
ordered pairs are tested, including `i = j`. Membership in `SO(n)` means
`O * O.transpose = 1` and `O.det = 1`. Both real square roots must be nonzero
for each pair, so an undefined quotient does not count as a solution.

The source motivates the equation by asking whether the same special orthogonal
change applied to two affine coordinate systems can make their corresponding
pairwise angles equal. The statement below uses the displayed matrix equation
with left multiplication, not conjugation of Gram matrices.
-/

namespace OMA.S_mo_162130

def Claim : Prop :=
    ∀ (n : ℕ), 0 < n →
      ∀ (A' B' : Matrix (Fin n) (Fin n) ℝ),
        A'.PosDef → B'.PosDef →
          ∃ O : Matrix (Fin n) (Fin n) ℝ,
            O * O.transpose = 1 ∧ O.det = 1 ∧
              (let A := O * A'
               let B := O * B'
               ∀ i j : Fin n,
                 Real.sqrt (A i i * A j j) ≠ 0 ∧
                 Real.sqrt (B i i * B j j) ≠ 0 ∧
                 A i j / Real.sqrt (A i i * A j j) =
                   B i j / Real.sqrt (B i i * B j j))


theorem main : Claim := by
  sorry

end OMA.S_mo_162130
