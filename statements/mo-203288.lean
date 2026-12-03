import Mathlib

/-!
# A Result of Anders Bjorner: Matchings in countably infinite geometric lattices of finite height

Source: https://mathoverflow.net/questions/203288
Credit: @bufoproover

Let `L` be a countably infinite geometric lattice of finite height `r ≥ 3`.
Here `r` is a natural number. The lattice is atomistic and upper semimodular,
and every chain maximal under inclusion has exactly `r + 1` elements,
including the bottom and the top. Atomistic means that every element is a
join of atoms, with the empty join giving the bottom. The complete lattice
structure used to express these joins is available in any finite-height
lattice.

Ranks start at `0` at the bottom and end at `r` at the top. Let `A` be the
set of rank `1` elements, namely the atoms covering the bottom. Choose
`a` in `A` and let `B` be `A` with `a` removed. Let `H` be the set of rank
`r - 1` elements, namely the coatoms or hyperplanes covered by the top.

Assume there is an injective map `m` from `B` to `H` with `b ≤ m(b)` for
each `b` in `B`, and that every injective map `n` from `B` to `H` with
`b ≤ n(b)` for each `b` in `B` is surjective onto `H`. These are the two
conditions for `(B, H, ≤)` to be a critical society.

Show that these assumptions cannot hold simultaneously. The requested
proof must not use Björner's results from his offprint *Some Combinatorial
Properties of Infinite Geometric Lattices*. This is a restriction on the
proof, not an additional hypothesis of the proposition.
-/

namespace OMA.S_mo_203288

theorem main :
    ∀ (L : Type*) [CompleteLattice L] [Countable L] [Infinite L]
      [IsAtomistic L] [IsUpperModularLattice L] (r : ℕ),
      3 ≤ r →
      (∀ C : Set L, IsMaxChain (fun x y : L => x ≤ y) C →
        C.encard = ↑(r + 1 : ℕ)) →
      let A := {x : L // IsAtom x}
      ∀ a : A,
        let B := {b : L // IsAtom b ∧ b ≠ a.val}
        let H := {h : L // IsCoatom h}
        (∃ m : B ↪ H, ∀ b : B, b.val ≤ (m b).val) →
        (∀ n : B ↪ H, (∀ b : B, b.val ≤ (n b).val) → Function.Surjective n) →
        False := by
  sorry

end OMA.S_mo_203288
