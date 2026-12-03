import Mathlib

/-!
# Number of trivializations of a trivial word in the free group

Source: https://mathoverflow.net/questions/200762
Credit: @bufoproover

Let `M` be the free monoid on the `2n` letters `x₁, X₁, …, xₙ, Xₙ`.
Let `T` consist of the words that map to the identity under the homomorphism
to the free group on `x₁, …, xₙ` sending `xᵢ` to the corresponding generator
and `Xᵢ` to its inverse. Words are lists of signed letters: index `i : Fin n`
represents generator number `i + 1`, with `true` for the lowercase letter
and `false` for the uppercase letter.

Write `bar w` for the word obtained by reversing `w` and interchanging
each `xᵢ` with `Xᵢ`. A trivialization of `t ∈ T` is an equality in the
free monoid expressing `t` as the concatenation of `w₁, bar w₁, …,
wₖ, bar wₖ`, where each `wᵢ` is nonempty. Trivializations are counted
by their ordered lists of first halves, not by reduction sequences.
The empty list of first halves is allowed and trivializes only the
empty word. For example, `(xYyX)³` has trivializations with first halves
`[xYyXxY]` and `[xY, xYyX]`.

Let `τ(t)` count the trivializations of `t`. Find a formula or generating
function for the number `τ_{N,m}` of words in `T` of length `2N` with
`τ(t) = m`, or at least describe the distribution at large lengths.
Here `n`, `N`, and `m` are natural numbers, including zero. In particular,
`m = 0` still counts only words in `T`.

The exact formula below sums over subsets `S` of the compositions of `N`,
including the empty composition of zero. A part of size `a` specifies a
block of `2a` letters. For nonempty `S`, join reflected positions within
each block of each composition in `S`, using positions numbered from
zero. If the resulting graph has `c` connected components, its weight is
`(2n)^c`: flipping the sign at every other position turns the reflection
constraints into equalities. For empty `S` the weight instead counts all
words of length `2N` in `T`. It is computed by summing over compositions
of the half-length into successive excursions from the identity: each
part `a` contributes one initial choice among `2n` letters, `a - 1`
outward choices among `2n - 1` letters, and a Catalan factor of index
`a - 1`. In the formula for multiplicity `m`, each weight is multiplied
by `(-1)^(|S| - m)` times the binomial coefficient choosing `m` from `|S|`;
the summand is zero when `m > |S|`.
-/

namespace OMA.S_mo_200762

open scoped BigOperators

abbrev Word (n : ℕ) := List (Fin n × Bool)

def bar {n : ℕ} (w : Word n) : Word n :=
  w.reverse.map (fun a => (a.1, Bool.not a.2))

noncomputable def tau {n : ℕ} (t : Word n) : ℕ :=
  Nat.card {ws : List (Word n) //
    (∀ w ∈ ws, w ≠ []) ∧ t = ws.flatMap (fun w => w ++ bar w)}

noncomputable def distribution (n N m : ℕ) : ℕ :=
  Nat.card {t : Word n // FreeGroup.mk t = 1 ∧ t.length = 2 * N ∧ tau t = m}

def reflectionGraph {N : ℕ} (S : Finset (Composition N)) :
    SimpleGraph (Fin (2 * N)) :=
  SimpleGraph.fromRel fun i j =>
    ∃ c ∈ S, ∃ b : Fin c.length,
      let lo := 2 * c.sizeUpTo b.val
      let hi := 2 * c.sizeUpTo (b.val + 1)
      lo ≤ i.val ∧ i.val < hi ∧ lo ≤ j.val ∧ j.val < hi ∧
        i.val + j.val + 1 = lo + hi

noncomputable def returnCount (n N : ℕ) : ℕ :=
  ∑ c : Composition N,
    (2 * n) ^ c.length * (2 * n - 1) ^ (N - c.length) *
      (c.blocks.map (fun a => catalan (a - 1))).prod

noncomputable def intersectionCount (n : ℕ) {N : ℕ}
    (S : Finset (Composition N)) : ℕ :=
  if S = ∅ then returnCount n N
  else (2 * n) ^ Nat.card (reflectionGraph S).ConnectedComponent

theorem main : ∀ n N m : ℕ,
    (distribution n N m : ℤ) =
      ∑ S ∈ (Finset.univ : Finset (Composition N)).powerset,
        (-1 : ℤ) ^ (S.card - m) * (Nat.choose S.card m : ℤ) *
          (intersectionCount n S : ℤ) := by
  sorry

end OMA.S_mo_200762
