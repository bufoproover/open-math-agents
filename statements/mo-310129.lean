import Mathlib

/-!
# Piece rank probability in this Stratego-like game

Source: https://mathoverflow.net/questions/310129
Credit: @bufoproover

Two players take turns moving pieces on a 9-by-8 board. The pieces have ranks
1 through 21. A player can see the positions of the opposing pieces but not
their ranks. When two pieces land on the same square, an arbiter removes the
lower-ranked piece, or both pieces if their ranks are equal. Thus, for example,
if a rank-2 piece loses a challenge, the opposing piece cannot have rank 1 or 2.
How can one calculate the probability of each rank for each opposing piece,
accounting for the effect of these constraints on the other pieces as well?

In the reduced constraint problem, each piece has a set of allowed ranks.
A solution assigns an allowed rank to each piece and uses each rank exactly
once. In the four-piece example the allowed sets, in piece order, are
{1, 2, 3}, {2, 3}, {1, 2}, and {2, 3, 4}. The solutions, written as tuples
in piece order, are (1, 3, 2, 4), (3, 2, 1, 4), and (2, 3, 1, 4).
As in the example, assume there is at least one solution and give all
solutions equal weight. In particular, each of ranks 1, 2, and 3 has
probability 1/3 for the first piece.

For n + 1 pieces, both the pieces and the ranks are numbered from 1 to n + 1
in words and represented by `Fin (n + 1)` in Lean, with index k representing
label k + 1. Let A be the matrix with pieces as rows and ranks as columns,
whose entry is 1 for an allowed pair and 0 otherwise. The probability
that piece i has rank r is A(i,r) times the permanent of the matrix obtained
by deleting row i and column r, divided by the permanent of A.
-/

namespace OMA.S_mo_310129

noncomputable def feasible {n : ℕ} (allowed : Fin n → Finset (Fin n)) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ∈ allowed i)

noncomputable def rankProbability {n : ℕ} (allowed : Fin n → Finset (Fin n))
    (i r : Fin n) : ℚ := by
  classical
  exact ((feasible allowed).filter (fun σ => σ i = r)).card /
    ((feasible allowed).card : ℚ)

def allowedMatrix {n : ℕ} (allowed : Fin n → Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of (fun i r => if r ∈ allowed i then 1 else 0)

theorem main :
    ∀ (n : ℕ) (allowed : Fin (n + 1) → Finset (Fin (n + 1))),
      (feasible allowed).Nonempty →
      ∀ i r : Fin (n + 1),
        let A := allowedMatrix allowed
        rankProbability allowed i r =
          A i r * (A.submatrix i.succAbove r.succAbove).permanent / A.permanent := by
  sorry

end OMA.S_mo_310129
